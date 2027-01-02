"""Standalone ON2 v1/v2 codec, reader, verifier, query, repack and evidence bundler.

Logical format ``ontopsy.on2/1`` with physical version 1 (raw or zlib blocks)
and physical version 2 (raw or RFC 8878 single-frame Zstandard blocks via Python
3.14+ ``compression.zstd``). Zero runtime dependency on Ontopsy.

Only Ontopsy computes the two native semantic digests pinned in
``graph/ontology.on2.json``. Integrity verification never certifies a design,
proof, or completeness claim (Constitution A1.1/A7.3).
"""
from __future__ import annotations

from collections import OrderedDict, defaultdict
from collections.abc import Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from graphlib import TopologicalSorter
from hashlib import sha256
import importlib
import json
from operator import itemgetter
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory
from types import MappingProxyType
from typing import Any, BinaryIO
from urllib.parse import quote
import zlib

import catalog
from ontology import _class_members
import ontology_ir
from primitives import parse_json


_LOCK = catalog.GRAPH / "ontology.on2.json"
_HEADER = struct.Struct("<4sHHII32s")
_PHYSICAL = struct.Struct("<BI")
_WORD = struct.Struct("<I")
_PAIR = struct.Struct("<II")
_DOMAIN = b"ontopsy.on2/1\0"
_BLOCK = 256 * 1024
_OBJECT = 64 * 1024 * 1024
_TOTAL = 1024 * 1024 * 1024
_INDEX = 8 * 1024 * 1024
_COUNT = 65536
_MAX_EDGES_STATEMENTS = 2_000_000
_ZSTD_WINDOW_LOG = _BLOCK.bit_length() - 1
_KINDS = ("ontology", "graph", "evidence", "proof", "blob")
_NATIVE_KINDS = ("graph", "ontology")
_HEX = re.compile(r"[0-9a-f]{64}")
_CONTROL = re.compile(r"[\x00-\x1f\x7f-\x9f]")
_INDEX_TOKEN = re.compile(rb'\\.|["\[\]{}]')
_JSON = json.JSONEncoder(ensure_ascii=False, allow_nan=False, separators=(",", ":"))
COMPRESSIONS = ("zlib", "zstd", "raw")
_DATASET_FORMAT = "ontopsy.on2.dataset/1"
_DATASET_MAX_SEGMENTS = 262_144
_DATASET_MAX_DEPS = 1_048_576
_DATASET_TABLES = frozenset(("concepts", "relations", "nodes", "edges", "evidences", "src", "dst"))


@dataclass(frozen=True, slots=True)
class On2Spec:
    """Caller-supplied entry payload for packing an ON2 archive."""

    kind: str
    data: bytes | bytearray
    dependencies: tuple[str, ...] = ()
    semantic_sha256: str | None = None
    adjacency: bytes | bytearray = b""


@dataclass(frozen=True, slots=True)
class On2Entry:
    """Sealed ON2 index metadata. Opening an archive does not verify payloads."""

    name: str
    kind: str
    size: int
    sha256: str
    semantic_sha256: str | None
    dependencies: tuple[str, ...]
    blocks: tuple[int, ...]
    adjacency: tuple[int, ...]


def encode(ir_doc: dict) -> bytes:
    """Compact, LF-terminated UTF-8 shared by JSON views and ON2 entries."""
    return (_JSON.encode(ir_doc) + "\n").encode("utf-8")


def _check_size(size: int, label: str) -> None:
    if size > _OBJECT:
        raise ValueError(f"{label} exceeds the ON2 v1 limit of 64 MiB")


def _digest(value: object, label: str = "ON2 SHA-256 digest") -> str:
    if not isinstance(value, str) or not _HEX.fullmatch(value):
        raise ValueError(f"Expected a lowercase hexadecimal {label}")
    return value


def _check_name(value: object) -> str:
    if (
        not isinstance(value, str)
        or not 1 <= len(value) <= 256
        or len(value.encode("utf-8")) > 256
        or value.isspace()
        or _CONTROL.search(value)
    ):
        raise ValueError(f"Invalid .on2 object name: {value!r}")
    return value


def _check_kind(value: object) -> str:
    if not isinstance(value, str) or value not in _KINDS:
        raise ValueError(f"Invalid .on2 object kind: {value!r}")
    return value


def _check_dependencies(names: Sequence[str], total: int, *, ordered: bool) -> int:
    total += len(names)
    if total > _COUNT:
        raise ValueError("Too many .on2 dependencies")
    if ordered:
        previous = ""
        for name in names:
            if _check_name(name) <= previous:
                raise ValueError("Expected strictly increasing .on2 dependencies")
            previous = name
    elif names and len(set(map(_check_name, names))) != len(names):
        raise ValueError("Duplicate .on2 dependency")
    return total


def _check_dag(items: Mapping[str, Any]) -> None:
    sorter: TopologicalSorter[str] = TopologicalSorter()
    for name, item in items.items():
        if item.dependencies:
            if any(dep not in items for dep in item.dependencies):
                raise ValueError(f"Unknown .on2 dependency of {name!r}")
            sorter.add(name, *item.dependencies)
    sorter.prepare()


def _load_zstd() -> Any:
    unavailable = "ON2 zstd requires Python 3.14 or newer with compression.zstd"
    if sys.version_info < (3, 14):
        raise ValueError(unavailable)
    try:
        return importlib.import_module("compression.zstd")
    except ImportError as exc:
        raise ValueError(unavailable) from exc


def _normalize_compression(compression: str | bool) -> str:
    if isinstance(compression, bool):
        return "zlib" if compression else "raw"
    if not isinstance(compression, str) or compression not in COMPRESSIONS:
        raise ValueError(f"ON2 compression must be one of: {', '.join(COMPRESSIONS)}")
    if compression == "zstd":
        _load_zstd()
    return compression


def validate_compression(compression: str | bool) -> str:
    """Validate and normalize an ON2 compression mode, checking zstd availability."""
    return _normalize_compression(compression)


def _encode_block(
    block: bytes | bytearray | memoryview,
    compression: str,
    zstd_mod: Any = None,
    zstd_compressor: Any = None,
) -> tuple[int, bytes]:
    raw = bytes(block) if not isinstance(block, bytes) else block
    if compression == "raw":
        return 0, raw
    if compression == "zstd":
        try:
            encoded = zstd_compressor.compress(raw, mode=zstd_compressor.FLUSH_FRAME)
        except zstd_mod.ZstdError as exc:
            raise ValueError("Cannot compress .on2 zstd block") from exc
        if len(encoded) < len(raw):
            return 2, encoded
        return 0, raw
    encoded = zlib.compress(raw)
    if len(encoded) < len(raw):
        return 1, encoded
    return 0, raw


def _decode_block(data: bytes, size: int, digest: str, block_id: int, *, version: int) -> bytes:
    if len(data) < size:
        if version == 2:
            zstd = _load_zstd()
            if (
                len(data) < 6
                or not data.startswith(b"\x28\xb5\x2f\xfd")
                or (data[4] & 0x03)
                or (not (data[4] & 0x20) and data[5] > 0x40)
            ):
                raise ValueError(f"Invalid .on2 zstd header in block {block_id}")
            try:
                if (data[4] & 0xE0) and zstd.get_frame_info(data).decompressed_size != size:
                    raise ValueError(f"Invalid .on2 zstd frame size in block {block_id}")
                frame = zstd.ZstdDecompressor(
                    options={zstd.DecompressionParameter.window_log_max: _ZSTD_WINDOW_LOG}
                )
                data = frame.decompress(data, max_length=size)
            except zstd.ZstdError as exc:
                raise ValueError(f"Corrupt .on2 zstd block {block_id}") from exc
            complete = frame.eof and not frame.unused_data
        else:
            decoder = zlib.decompressobj()
            try:
                data = decoder.decompress(data, size + 1)
            except zlib.error as exc:
                raise ValueError(f"Corrupt .on2 block {block_id}") from exc
            complete = decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
        if not complete:
            raise ValueError(f"Invalid .on2 compressed stream in block {block_id}")
    if len(data) != size:
        raise ValueError(f"Invalid .on2 block {block_id} length")
    if sha256(data).hexdigest() != digest:
        raise ValueError(f".on2 block {block_id} digest mismatch")
    return data


def _index_int(token: str) -> int:
    if len(token) > 10 or not token.isdecimal():
        raise ValueError("Invalid .on2 index integer")
    return int(token)


def _index_text(data: bytes) -> str:
    quoted = False
    depth = arrays = 0
    for match in _INDEX_TOKEN.finditer(data):
        token = match[0]
        if token == b'"':
            quoted = not quoted
        elif not quoted:
            if token == b"[":
                depth += 1
                arrays += 1
                if depth > 4 or arrays > 3 + 5 * _COUNT:
                    raise ValueError("Excessive .on2 index structure")
            elif token == b"]":
                depth -= 1
            else:
                raise ValueError("Expected only arrays in .on2 index")
    return data.decode("utf-8")


def _decode_index(data: bytes, block_count: int) -> tuple[list[tuple[int, str]], dict[str, On2Entry]]:
    if type(block_count) is not int or not 0 <= block_count <= _COUNT:
        raise ValueError("Invalid .on2 block count")
    if not 0 < len(data) <= _INDEX:
        raise ValueError("Invalid .on2 index extent")
    text = _index_text(data)
    index = json.loads(text, parse_int=_index_int, parse_float=_index_int)
    if not isinstance(index, list) or len(index) != 2:
        raise ValueError("Invalid .on2 index")
    table, rows = index
    if not isinstance(table, list) or len(table) != block_count:
        raise ValueError("Invalid .on2 block table")
    if not isinstance(rows, list) or not 1 <= len(rows) <= _COUNT:
        raise ValueError("Invalid .on2 entry count")

    blocks: list[tuple[int, str]] = []
    digests: set[str] = set()
    for row in table:
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError("Invalid .on2 block record")
        length, digest = row
        if type(length) is not int or not 1 <= length <= _BLOCK:
            raise ValueError("Invalid .on2 block size")
        if _digest(digest, ".on2 block digest") in digests:
            raise ValueError("Duplicate .on2 block")
        digests.add(digest)
        blocks.append((length, digest))

    next_block = total = 0

    def chunks(ids: object) -> tuple[int, ...]:
        nonlocal next_block, total
        if not isinstance(ids, list):
            raise ValueError("Expected .on2 block references")
        start = total
        for i, number in enumerate(ids):
            if type(number) is not int or not 0 <= number < block_count or number > next_block:
                raise ValueError("Invalid .on2 block number or first-use order")
            if number == next_block:
                next_block += 1
            size = blocks[number][0]
            if i + 1 < len(ids) and size != _BLOCK:
                raise ValueError("Short nonterminal .on2 block")
            total += size
            if total - start > _OBJECT or total > _TOTAL:
                raise ValueError("Excessive .on2 logical size")
        return tuple(ids)

    entries: dict[str, On2Entry] = {}
    previous = ""
    deps_total = 0
    for row in rows:
        if not isinstance(row, list) or len(row) != 8:
            raise ValueError("Invalid .on2 entry")
        name, kind, size, raw_hash, semantic, deps, refs, adj = row
        if _check_name(name) <= previous:
            raise ValueError("Expected strictly increasing .on2 object names")
        previous = name
        if _check_kind(kind) in _NATIVE_KINDS:
            _digest(semantic, ".on2 semantic digest")
        elif semantic is not None:
            raise ValueError("Unexpected .on2 semantic digest")
        if not isinstance(deps, list):
            raise ValueError("Invalid .on2 dependency list")
        deps_total = _check_dependencies(deps, deps_total, ordered=True)
        start = total
        payload_refs = chunks(refs)
        if type(size) is not int or size != total - start:
            raise ValueError("Invalid .on2 object size")
        adj_refs = chunks(adj)
        if bool(adj_refs) != (kind == "graph"):
            raise ValueError("Only .on2 graphs require adjacency blocks")
        entries[name] = On2Entry(
            name, kind, size, _digest(raw_hash, ".on2 object digest"), semantic,
            tuple(deps), payload_refs, adj_refs,
        )

    if next_block != block_count or _JSON.encode(index) != text:
        raise ValueError("Unused .on2 block or noncanonical index")
    _check_dag(entries)
    return blocks, entries


def _offsets(table: bytes, payload_end: int, blocks: Sequence[tuple[int, str]], version: int) -> tuple[int, ...]:
    offsets = [_HEADER.size]
    for (codec, stored), (size, _) in zip(_PHYSICAL.iter_unpack(table), blocks, strict=True):
        if not ((codec == 0 and stored == size) or (codec == version and 0 < stored < size)):
            raise ValueError("Invalid .on2 block encoding or length")
        offsets.append(offsets[-1] + stored)
    if offsets[-1] != payload_end:
        raise ValueError("Invalid .on2 payload extent")
    return tuple(offsets)


def _index_digest(index: bytes) -> bytes:
    logical = sha256(_DOMAIN)
    logical.update(index)
    return logical.digest()


def _affected(changed: set[str], dependents: Mapping[str, Sequence[str]]) -> tuple[str, ...]:
    pending = list(changed)
    while pending:
        for name in dependents.get(pending.pop(), ()):
            if name not in changed:
                changed.add(name)
                pending.append(name)
    return tuple(sorted(changed))


def _place_new(source: str | Path, destination: Path) -> bool:
    if os.name == "nt":
        os.rename(source, destination)
        return True
    os.link(source, destination)
    return False


@contextmanager
def _publish_new(destination: Path) -> Iterator[BinaryIO]:
    destination.parent.mkdir(parents=True, exist_ok=True)
    tmp = NamedTemporaryFile(mode="wb", dir=destination.parent, delete=False)
    moved = False
    try:
        with tmp as stream:
            yield stream
            stream.flush()
            os.fsync(stream.fileno())
        moved = _place_new(tmp.name, destination)
    finally:
        if not moved and os.path.exists(tmp.name):
            os.unlink(tmp.name)


def _adjacency(edges: list[dict]) -> bytearray:
    """ON2 ordinals refer to the native edge order, not endpoint order."""
    postings: defaultdict[str, tuple[bytearray, bytearray]] = defaultdict(
        lambda: (bytearray(), bytearray())
    )
    previous = ""
    for ordinal, edge in enumerate(edges):
        eid = edge["id"]
        if eid <= previous:
            raise ValueError("Expected graph edges in strictly increasing native ID order")
        previous = eid
        word = _WORD.pack(ordinal)
        postings[edge["src"]][0].extend(word)
        postings[edge["dst"]][1].extend(word)
    endpoints = sorted(postings)

    def fields():
        for edge in edges:
            yield edge["id"].encode("utf-8")
        for endpoint in endpoints:
            yield endpoint.encode("utf-8")
        for endpoint in endpoints:
            yield from postings[endpoint]

    start = 4 * (3 + len(edges) + 3 * len(endpoints))
    _check_size(start + 8 * len(edges), "Graph adjacency")
    data = bytearray(start)
    _PAIR.pack_into(data, 0, len(edges), len(endpoints))
    for i, field in enumerate(fields(), 2):
        _check_size(len(data) + len(field), "Graph adjacency")
        _WORD.pack_into(data, 4 * i, len(data))
        data.extend(field)
    _WORD.pack_into(data, start - 4, len(data))
    return data


def _graph_nodes(ont_data: dict) -> tuple[dict, list]:
    entities = ont_data["entities"]
    fields = {
        "Caveat": (ont_data["caveats"], ("description", "unmask_action")),
        "CheckMethod": (entities["checks"], ("definition", "name")),
        "Decision": (entities["decisions"], ("intent", "priority", "remedy", "symptom")),
        "Element": (entities["elements"], ("definition", "name")),
        "EpistemicTier": (ont_data["raw_vocabularies"]["tiers"], ("label", "override_when")),
        "EvidenceSource": (entities["evidence_sources"], ("cite", "claim", "kind", "scope", "verify")),
        "FailureMechanism": (ont_data["mechanisms"], ("discriminating_test", "name", "remedy", "summary")),
        "Look": (entities["looks"], ("beware", "means", "name")),
        "Principle": (entities["principles"], ("definition", "name")),
        "Rule": (entities["rules"], ("level", "title")),
    }
    labels = {
        "AxiomFamily": entities["axioms"],
        "EvidenceKind": entities["evidence_kinds"],
        "ProofCeiling": entities["proof_ceilings"],
        "VerificationCalculus": entities["verification_calculi"],
    }
    nodes = {}
    evidences = []
    for kind, keys in _class_members(ont_data, ont_data["tbox_engine"]).items():
        for key in keys:
            node = {}
            if kind in fields:
                records, names = fields[kind]
                record = records[key.removeprefix("caveat:") if kind == "Caveat" else key]
                node["attrs"] = {name: record[name] for name in names if name in record}
            elif kind in labels:
                node["attrs"] = {"label": labels[kind][key]}
            if kind == "EvidenceSource":
                eid = f"evidence:{key}"
                evidences.append({
                    "authority": "hypothesis",
                    "id": eid,
                    "locator": {"file": "graph/evidence.yaml", "kind": "span"},
                    "origin": "declared",
                    "record_id": key,
                    "revision": "original",
                    "status": "observed",
                })
                node["evidence_ids"] = [eid]
            node["id"] = key if kind == "Rule" else f"{kind}:{key}"
            node["kind"] = kind
            nodes[kind, key] = node
    return nodes, evidences


def build_graph(ont_data: dict, ontology_sha256: str) -> dict:
    """Bind the loaded rulebook facts to the native ontology's semantic digest."""
    nodes, evidences = _graph_nodes(ont_data)
    relations = ont_data["tbox_engine"].relations
    roles = {
        (mid, rid): role
        for mid, mechanism in ont_data["mechanisms"].items()
        for role in ("primary", "secondary", "necessary")
        for rid in mechanism[role]
    }
    edges = []
    for src, kind, dst in set(ont_data["triples"]):
        relation = relations[kind]
        target = nodes[relation["range"], dst]
        edge = {}
        if kind == "manifests_as":
            edge["attrs"] = {"role": roles[src, dst]}
        elif kind == "entails_prerequisite":
            edge["attrs"] = {"reason": ont_data["prerequisites"]["reasons"][src, dst]}
        edge["dst"] = target["id"]
        if kind == "cited_by":
            edge["evidence_ids"] = target["evidence_ids"]
        edge["id"] = f"{kind}/{quote(src, safe=':')}/{quote(dst, safe=':')}"
        edge["kind"] = kind
        edge["src"] = nodes[relation["domain"], src]["id"]
        edges.append(edge)

    by_id = itemgetter("id")
    edges.sort(key=by_id)
    evidences.sort(key=by_id)
    return {
        "edges": edges,
        "evidences": evidences,
        "graph_id": "foliopsy.rulebook",
        "nodes": sorted(nodes.values(), key=by_id),
        "ontology_sha256": ontology_sha256,
    }


def _graph_streams(ont_data: dict, semantic: str) -> tuple[bytes, bytearray]:
    graph = build_graph(ont_data, semantic)
    if graph.get("ontology_sha256") != semantic:
        raise ValueError("Graph does not reference the ontology's semantic digest")
    raw = encode(graph)
    _check_size(len(raw), "Graph")
    return raw, _adjacency(graph["edges"])


def pack_entries(
    items: Mapping[str, On2Spec],
    *,
    compression: str | bool = "zlib",
    expected_root: str | None = None,
) -> tuple[bytes, str]:
    """Pack named typed entries into an ON2 v1/v2 archive and return (bytes, root)."""
    comp = _normalize_compression(compression)
    if not isinstance(items, Mapping) or not 1 <= len(items) <= _COUNT:
        raise ValueError("Invalid .on2 item count")
    if expected_root is not None:
        _digest(expected_root, "expected ON2 root")

    version = 2 if comp == "zstd" else 1
    zstd_mod = _load_zstd() if version == 2 else None
    zstd_compressor = (
        zstd_mod.ZstdCompressor(options={zstd_mod.CompressionParameter.window_log: _ZSTD_WINDOW_LOG})
        if version == 2 else None
    )

    deps_total = total_logical = 0
    for name, spec in items.items():
        _check_name(name)
        if not isinstance(spec, On2Spec) or not isinstance(spec.dependencies, tuple):
            raise ValueError(f"Expected an On2Spec with tuple dependencies for {name!r}")
        kind = _check_kind(spec.kind)
        if kind in _NATIVE_KINDS:
            _digest(spec.semantic_sha256, f"semantic digest for {kind} {name!r}")
        elif spec.semantic_sha256 is not None:
            raise ValueError(f"Unexpected semantic digest for {spec.kind} {name!r}")
        if kind == "graph" and not spec.adjacency:
            raise ValueError(f"Graph entry {name!r} requires an adjacency stream")
        if kind != "graph" and spec.adjacency:
            raise ValueError(f"Only graph entries may carry adjacency ({name!r})")
        _check_size(len(spec.data), f"ON2 entry {name!r}")
        _check_size(len(spec.adjacency), f"ON2 adjacency {name!r}")
        total_logical += len(spec.data) + len(spec.adjacency)
        if total_logical > _TOTAL:
            raise ValueError("ON2 archive exceeds the 1 GiB logical byte limit")
        deps_total = _check_dependencies(spec.dependencies, deps_total, ordered=False)
    _check_dag(items)

    blocks: list[tuple[int, str]] = []
    numbers: dict[str, int] = {}
    chunks: list[bytes] = []
    table = bytearray()

    def add(data: bytes | bytearray, whole: str | None = None) -> list[int]:
        if not data:
            return []
        view = memoryview(data)
        order: list[int] = []
        for start in range(0, len(view), _BLOCK):
            block = view[start:start + _BLOCK]
            digest = whole if whole and len(block) == len(view) else sha256(block).hexdigest()
            number = numbers.get(digest)
            if number is None:
                number = len(blocks)
                if number >= _COUNT:
                    raise ValueError("ON2 archive exceeds the physical block limit")
                numbers[digest] = number
                blocks.append((len(block), digest))
                codec, stored = _encode_block(block, comp, zstd_mod, zstd_compressor)
                chunks.append(stored)
                table.extend(_PHYSICAL.pack(codec, len(stored)))
            order.append(number)
        return order

    entries_final = []
    for name in sorted(items):
        spec = items[name]
        data = bytes(spec.data) if not isinstance(spec.data, bytes) else spec.data
        raw_hash = sha256(data).hexdigest()
        obj_refs = add(data, raw_hash)
        adj_refs = add(spec.adjacency) if spec.adjacency else []
        entries_final.append((
            name, spec.kind, len(data), raw_hash, spec.semantic_sha256,
            sorted(spec.dependencies), obj_refs, adj_refs,
        ))

    index = _JSON.encode((blocks, entries_final)).encode("utf-8")
    if len(index) > _INDEX:
        raise ValueError("Oversized .on2 logical index")
    _decode_index(index, len(blocks))
    raw_root = _index_digest(index)
    root_hex = raw_root.hex()
    if expected_root is not None and root_hex != expected_root:
        raise ValueError(f"ON2 root {root_hex} does not match expected {expected_root}")

    header = _HEADER.pack(b"ON2\0", version, 0, len(blocks), len(index), raw_root)
    return b"".join((header, *chunks, table, index)), root_hex


class _AdjacencyWindow:
    """Checked random access to one decoded graph adjacency stream."""

    def __init__(self, archive: On2Archive, blocks: tuple[int, ...]) -> None:
        self._archive = archive
        self._blocks = blocks
        self.size = (len(blocks) - 1) * _BLOCK + archive._blocks[blocks[-1]][0] if blocks else 0
        self._cache: OrderedDict[int, bytes] = OrderedDict()

    def _cached(self, block_id: int) -> bytes:
        data = self._cache.get(block_id)
        if data is None:
            if len(self._cache) == 8:
                self._cache.popitem(last=False)
            data = self._cache[block_id] = self._archive._read_block(block_id)
        else:
            self._cache.move_to_end(block_id)
        return data

    def read(self, start: int, stop: int) -> bytes:
        if type(start) is not int or type(stop) is not int or not 0 <= start <= stop <= self.size:
            raise ValueError("Invalid .on2 adjacency window range")
        if start == stop:
            return b""
        first, left = divmod(start, _BLOCK)
        last, right = divmod(stop - 1, _BLOCK)
        if first == last:
            return self._cached(self._blocks[first])[left:right + 1]
        parts: list[bytes | memoryview] = []
        for i in range(first, last + 1):
            data = self._cached(self._blocks[i])
            if i == first and left:
                parts.append(memoryview(data)[left:])
            elif i == last and right + 1 < len(data):
                parts.append(memoryview(data)[:right + 1])
            else:
                parts.append(data)
        return b"".join(parts)


class _AdjacencyIndex:
    """Checked binary search over an ON2 graph adjacency stream."""

    def __init__(self, window: _AdjacencyWindow) -> None:
        self._window = window
        if not 12 <= window.size <= _OBJECT:
            raise ValueError("Invalid graph adjacency size")
        edges, nodes, first = struct.unpack("<III", window.read(0, 12))
        fields = edges + 3 * nodes
        postings = window.size - 8 * edges
        if (
            2 + 5 * edges > _MAX_EDGES_STATEMENTS
            or bool(edges) != bool(nodes)
            or nodes > 2 * edges
            or first != 4 * (3 + fields)
            or first > postings
            or self._offset(edges + nodes) != postings
            or self._offset(fields) != window.size
        ):
            raise ValueError("Invalid graph adjacency layout")
        self._node_start = self._offset(edges)
        if not first + edges <= self._node_start <= postings - max(0, nodes - 1):
            raise ValueError("Invalid graph adjacency label bounds")
        self._edges = edges
        self._nodes = nodes
        self._edge_start = first
        self._postings = postings

    def _offset(self, index: int) -> int:
        pos = 8 + 4 * index
        return _WORD.unpack(self._window.read(pos, pos + 4))[0]

    def _label(
        self, index: int, left: int, right: int, lower: str | None, upper: str | None
    ) -> tuple[int, int, str]:
        pos = 8 + 4 * index
        start, stop = _PAIR.unpack(self._window.read(pos, pos + 8))
        if not left <= start <= stop <= right or (start == stop and index != self._edges):
            raise ValueError("Invalid graph adjacency offset")
        label = self._window.read(start, stop).decode("utf-8")
        if (lower is not None and label <= lower) or (upper is not None and label >= upper):
            raise ValueError("Unsorted or duplicate graph adjacency ID")
        return start, stop, label

    def _endpoint(self, node: str) -> int | None:
        lo, hi = 0, self._nodes
        left, right = self._node_start, self._postings
        lower: str | None = None
        upper: str | None = None
        while lo < hi:
            mid = (lo + hi) // 2
            index = self._edges + mid
            floor = left + max(0, mid - max(lo, 1))
            ceiling = right - (hi - mid - 1)
            start, stop, label = self._label(index, floor, ceiling, lower, upper)
            if label < node:
                lo, left, lower = mid + 1, stop, label
            elif label > node:
                hi, right, upper = mid, start, label
            else:
                if lo < mid:
                    self._label(index - 1, max(left, floor - 1), start, lower, label)
                if mid + 1 < hi:
                    self._label(index + 1, stop, ceiling + 1, label, upper)
                return mid
        return None

    def _resolve(self, ordinals: bytes) -> Iterator[str]:
        last, cursor, previous = -1, self._edge_start, ""
        for (ordinal,) in _WORD.iter_unpack(ordinals):
            if not last < ordinal < self._edges:
                raise ValueError("Invalid graph adjacency ordinal")
            left = cursor + ordinal - last - 1
            right = self._node_start - (self._edges - ordinal - 1)
            _, cursor, previous = self._label(ordinal, left, right, previous, None)
            last = ordinal
            yield previous

    def edges(self, node: str, incoming: bool) -> tuple[str, ...]:
        pos = self._endpoint(node)
        if pos is None:
            return ()
        offset = 8 + 4 * (self._edges + self._nodes + 2 * pos)
        start, split, stop = struct.unpack("<III", self._window.read(offset, offset + 12))
        left = self._postings + 4 * pos
        right = self._window.size - 4 * (self._nodes - pos - 1)
        if (
            not left <= start < stop <= right
            or not start <= split <= stop
            or (start - self._postings) % 4
            or (split - start) % 4
            or (stop - split) % 4
            or max(split - start, stop - split) > 4 * self._edges
        ):
            raise ValueError("Invalid graph adjacency posting offsets")
        data = self._window.read(split, stop) if incoming else self._window.read(start, split)
        return tuple(self._resolve(data))


class On2Archive:
    """Standalone ON2 v1/v2 reader, verifier, extractor, adjacency index and repacker."""

    def __init__(
        self,
        source: str | Path | bytes | bytearray | memoryview,
        *,
        expected_sha256: str | None = None,
    ) -> None:
        if expected_sha256 is not None:
            _digest(expected_sha256, "expected ON2 SHA-256")
        self._file: BinaryIO | None = None
        self._buffer: bytes | None = None
        if isinstance(source, (bytes, bytearray, memoryview)):
            self._buffer = bytes(source)
            self._size = len(self._buffer)
        else:
            path = Path(source)
            self._file = open(path, "rb", buffering=0)
            try:
                info = os.fstat(self._file.fileno())
                if not stat.S_ISREG(info.st_mode):
                    raise ValueError("Expected a regular .on2 file")
                self._size = info.st_size
            except BaseException:
                self._file.close()
                self._file = None
                raise
        try:
            index, table, end, self._sha256, self._version = self._metadata(expected_sha256)
            blocks, entries = _decode_index(index, len(table) // _PHYSICAL.size)
            self._offsets = _offsets(table, end, blocks, self._version)
            self._blocks = tuple(blocks)
            self._entries = MappingProxyType(entries)
            dependents: defaultdict[str, list[str]] = defaultdict(list)
            for entry in entries.values():
                for dep in entry.dependencies:
                    dependents[dep].append(entry.name)
            self._dependents = {key: tuple(names) for key, names in dependents.items()}
        except BaseException:
            self.close()
            raise

    def _raw_read(self, offset: int, length: int) -> bytes:
        if self._buffer is not None:
            return self._buffer[offset:offset + length]
        if self._file is None or self._file.closed:
            raise ValueError("Closed .on2 archive")
        self._file.seek(offset)
        return self._file.read(length)

    def _metadata(self, expected: str | None) -> tuple[bytes, bytes, int, str, int]:
        if self._file is not None:
            if self._file.closed:
                raise ValueError("Closed .on2 archive")
            info = os.fstat(self._file.fileno())
            if not stat.S_ISREG(info.st_mode):
                raise ValueError("Expected a regular .on2 file")
            size = info.st_size
        else:
            size = self._size
        if size < _HEADER.size:
            raise ValueError("Truncated .on2 header")
        header = self._raw_read(0, _HEADER.size)
        if len(header) != _HEADER.size:
            raise ValueError("Truncated .on2 header")
        magic, version, flags, count, length, root = _HEADER.unpack(header)
        if magic != b"ON2\0" or version not in (1, 2) or flags != 0:
            raise ValueError("Unsupported .on2 header")
        table_size = count * _PHYSICAL.size
        end = size - length - table_size
        if (
            count > _COUNT
            or not 0 < length <= _INDEX
            or not count <= end - _HEADER.size <= min(_TOTAL, count * _BLOCK)
        ):
            raise ValueError("Invalid .on2 archive dimensions")
        table = self._raw_read(end, table_size)
        if len(table) != table_size:
            raise ValueError("Truncated .on2 physical table")
        index = self._raw_read(end + table_size, length)
        if len(index) != length:
            raise ValueError("Truncated .on2 logical index")
        actual = _index_digest(index)
        if actual != root:
            raise ValueError(".on2 logical index digest mismatch")
        root_hex = actual.hex()
        if expected is not None and root_hex != expected:
            raise ValueError(".on2 snapshot does not match expected SHA-256")
        return index, table, end, root_hex, version

    @property
    def sha256(self) -> str:
        return self._sha256

    @property
    def version(self) -> int:
        return self._version

    @property
    def block_count(self) -> int:
        return len(self._blocks)

    @property
    def entries(self) -> Mapping[str, On2Entry]:
        return self._entries

    def close(self) -> None:
        if self._file is not None and not self._file.closed:
            self._file.close()

    def __enter__(self) -> On2Archive:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _read_block(self, block_id: int) -> bytes:
        start = self._offsets[block_id]
        stored = self._offsets[block_id + 1] - start
        size, digest = self._blocks[block_id]
        data = self._raw_read(start, stored)
        if len(data) != stored:
            raise ValueError(f"Truncated .on2 block {block_id}")
        return _decode_block(data, size, digest, block_id, version=self._version)

    def _read_stream(self, block_ids: tuple[int, ...]) -> bytes:
        if not block_ids:
            return b""
        parts: list[bytes] = []
        last_id = -1
        last_data = b""
        for bid in block_ids:
            if bid != last_id:
                last_data = self._read_block(bid)
                last_id = bid
            parts.append(last_data)
        return parts[0] if len(parts) == 1 else b"".join(parts)

    def list_report(self) -> dict[str, Any]:
        return {
            "certified": False,
            "sha256": self._sha256,
            "version": self._version,
            "block_count": len(self._blocks),
            "entries": [
                {
                    "name": entry.name,
                    "kind": entry.kind,
                    "size": entry.size,
                    "sha256": entry.sha256,
                    "semantic_sha256": entry.semantic_sha256,
                    "dependencies": list(entry.dependencies),
                }
                for entry in self._entries.values()
            ],
        }

    def read(self, name: str, *, offset: int = 0, size: int | None = None) -> bytes:
        entry = self._entries[name]
        if type(offset) is not int or not 0 <= offset <= entry.size:
            raise ValueError("Invalid .on2 read offset")
        if size is None:
            size = entry.size - offset
        elif type(size) is not int or not 0 <= size <= entry.size - offset:
            raise ValueError("Invalid .on2 read size")
        if size == 0:
            if offset == 0 and entry.size == 0 and sha256(b"").hexdigest() != entry.sha256:
                raise ValueError(f".on2 object digest mismatch for {entry.name!r}")
            return b""
        first, left = divmod(offset, _BLOCK)
        last, right = divmod(offset + size - 1, _BLOCK)
        if first == last:
            data = self._read_block(entry.blocks[first])[left:right + 1]
        else:
            parts: list[bytes | memoryview] = []
            for i in range(first, last + 1):
                chunk = self._read_block(entry.blocks[i])
                if i == first and left:
                    parts.append(memoryview(chunk)[left:])
                elif i == last and right + 1 < len(chunk):
                    parts.append(memoryview(chunk)[:right + 1])
                else:
                    parts.append(chunk)
            data = b"".join(parts)
        if size == entry.size:
            actual = (
                self._blocks[entry.blocks[0]][1]
                if len(entry.blocks) == 1
                else sha256(data).hexdigest()
            )
            if actual != entry.sha256:
                raise ValueError(f".on2 object digest mismatch for {entry.name!r}")
        return data

    def extract(self, name: str, output: str | Path) -> str:
        entry = self._entries[name]
        data = self.read(name)
        with _publish_new(Path(output)) as stream:
            stream.write(data)
        return entry.sha256

    def edge_ids(self, name: str, node: str, *, incoming: bool = False) -> tuple[str, ...]:
        entry = self._entries[name]
        if entry.kind != "graph":
            raise ValueError(f"Expected a .on2 graph at {name!r}")
        if not isinstance(node, str) or type(incoming) is not bool:
            raise ValueError("Expected a node ID string and boolean direction")
        return _AdjacencyIndex(_AdjacencyWindow(self, entry.adjacency)).edges(str.__str__(node), incoming)

    def affected(self, changed: Iterable[str]) -> tuple[str, ...]:
        seen: set[str] = set()
        for name in changed:
            if name not in self._entries:
                raise KeyError(name)
            seen.add(name)
        return _affected(seen, self._dependents)

    def verify(self) -> dict[str, Any]:
        """Verify header, table, index, all payloads, JSON structure and graph adjacency."""
        _, table, end, _, version = self._metadata(self._sha256)
        if version != self._version or _offsets(table, end, self._blocks, version) != self._offsets:
            raise ValueError(".on2 physical layout changed")
        verified: dict[tuple[str, tuple[int, ...]], On2Entry] = {}
        for entry in self._entries.values():
            key = (entry.kind, entry.blocks)
            prior = verified.get(key)
            if prior is not None:
                if entry.sha256 != prior.sha256:
                    raise ValueError(f".on2 object digest mismatch for {entry.name!r}")
                if entry.semantic_sha256 != prior.semantic_sha256:
                    raise ValueError(f".on2 semantic digest mismatch for {entry.name!r}")
                if entry.adjacency != prior.adjacency:
                    raise ValueError(f".on2 adjacency mismatch for {entry.name!r}")
                continue
            raw = self.read(entry.name)
            if entry.kind == "ontology":
                doc = parse_json(raw)
                if not isinstance(doc, dict):
                    raise ValueError(f".on2 ontology {entry.name!r} is not a JSON object")
            elif entry.kind == "graph":
                doc = parse_json(raw)
                if not isinstance(doc, dict) or not isinstance(doc.get("edges"), list):
                    raise ValueError(f".on2 graph {entry.name!r} is missing its edges list")
                expected_adj = _adjacency(doc["edges"])
                stored_adj = self._read_stream(entry.adjacency)
                if stored_adj != expected_adj:
                    raise ValueError(f".on2 adjacency mismatch for {entry.name!r}")
            verified[key] = entry
        return {
            "certified": False,
            "sha256": self._sha256,
            "version": self._version,
            "integrity": True,
            "entries_checked": len(self._entries),
            "block_count": len(self._blocks),
        }

    def repack(self, *, compression: str | bool = "zlib") -> tuple[bytes, str]:
        """Verify and re-encode this archive under a different physical codec, preserving root."""
        comp = _normalize_compression(compression)
        self.verify()
        specs = {
            entry.name: On2Spec(
                kind=entry.kind,
                data=self.read(entry.name),
                dependencies=entry.dependencies,
                semantic_sha256=entry.semantic_sha256,
                adjacency=self._read_stream(entry.adjacency) if entry.kind == "graph" else b"",
            )
            for entry in self._entries.values()
        }
        return pack_entries(specs, compression=comp, expected_root=self._sha256)


def inspect_dataset_manifest(
    source: str | Path | bytes | bytearray | memoryview,
    *,
    expected_sha256: str | None = None,
) -> dict[str, Any]:
    """Validate and inspect an ``ontopsy.on2.dataset/1`` manifest archive."""
    with On2Archive(source, expected_sha256=expected_sha256) as arc:
        if "manifest" not in arc.entries:
            raise ValueError("Expected a 'manifest' blob entry in dataset archive")
        entry = arc.entries["manifest"]
        if entry.kind != "blob":
            raise ValueError("Dataset 'manifest' entry must have kind 'blob'")
        doc = parse_json(arc.read("manifest"))
        if not isinstance(doc, list) or len(doc) != 3 or doc[0] != _DATASET_FORMAT:
            raise ValueError(f"Expected a {_DATASET_FORMAT} manifest array")
        parent, raw_segments = doc[1], doc[2]
        if parent is not None:
            _digest(parent, "dataset parent root")
        if not isinstance(raw_segments, list) or len(raw_segments) > _DATASET_MAX_SEGMENTS:
            raise ValueError("Invalid dataset segments list")

        segments: list[dict[str, Any]] = []
        by_name: dict[str, dict[str, Any]] = {}
        previous = ""
        deps_total = 0
        for item in raw_segments:
            if not isinstance(item, list) or len(item) != 5:
                raise ValueError("Invalid dataset segment descriptor")
            name, kind, seg_root, deps, ranges = item
            if _check_name(name) <= previous:
                raise ValueError("Expected strictly increasing dataset segment names")
            previous = name
            _check_kind(kind)
            _digest(seg_root, f"segment root for {name!r}")
            if not isinstance(deps, list):
                raise ValueError(f"Invalid dependencies list for segment {name!r}")
            deps_total += len(deps)
            if deps_total > _DATASET_MAX_DEPS:
                raise ValueError("Too many dataset segment dependency references")
            prev_dep = ""
            for dep in deps:
                if _check_name(dep) <= prev_dep:
                    raise ValueError(f"Expected strictly increasing dependencies for segment {name!r}")
                prev_dep = dep
            if not isinstance(ranges, list):
                raise ValueError(f"Invalid ranges list for segment {name!r}")
            prev_table = ""
            parsed_ranges = []
            for r in ranges:
                if not isinstance(r, list) or len(r) != 3:
                    raise ValueError(f"Invalid range tuple in segment {name!r}")
                table, first, last = r
                if not isinstance(table, str) or table not in _DATASET_TABLES:
                    raise ValueError(f"Invalid dataset table {table!r} in segment {name!r}")
                if table <= prev_table:
                    raise ValueError(f"Expected strictly ordered range tables in segment {name!r}")
                prev_table = table
                if not isinstance(first, str) or not isinstance(last, str) or first > last:
                    raise ValueError(f"Invalid range bounds for {table!r} in segment {name!r}")
                parsed_ranges.append({"table": table, "first": first, "last": last})
            seg_obj = {
                "name": name,
                "kind": kind,
                "root": seg_root,
                "dependencies": list(deps),
                "ranges": parsed_ranges,
            }
            segments.append(seg_obj)
            by_name[name] = seg_obj

        sorter: TopologicalSorter[str] = TopologicalSorter()
        for seg in segments:
            for dep in seg["dependencies"]:
                if dep not in by_name:
                    raise ValueError(f"Unknown dataset dependency {dep!r} of {seg['name']!r}")
            if seg["dependencies"]:
                sorter.add(seg["name"], *seg["dependencies"])
        sorter.prepare()

        return {
            "certified": False,
            "format": _DATASET_FORMAT,
            "sha256": arc.sha256,
            "version": arc.version,
            "parent": parent,
            "segment_count": len(segments),
            "segments": segments,
        }


def _load_lock() -> dict[str, str]:
    binding = parse_json(_LOCK.read_bytes())
    if not isinstance(binding, dict) or binding.keys() != {"sha256", "semantic_sha256", "graph_semantic_sha256"}:
        raise ValueError("Expected the ON2 root and both native semantic digests")
    for value in binding.values():
        _digest(value)
    return binding


def _completeness_bytes(ont_data: dict, completeness: dict | None = None) -> bytes:
    report = completeness if completeness is not None else ontology_ir.audit_completeness(ont_data)
    raw = encode(report)
    _check_size(len(raw), "Completeness evidence")
    return raw


def _rulebook_specs(
    payload: bytes,
    ont_data: dict,
    binding: dict[str, str],
    *,
    completeness: dict | None = None,
) -> dict[str, On2Spec]:
    graph, adjacency = _graph_streams(ont_data, binding["semantic_sha256"])
    comp_bytes = _completeness_bytes(ont_data, completeness)
    return {
        "completeness": On2Spec(
            kind="evidence",
            data=comp_bytes,
            dependencies=("graph", "ontology"),
        ),
        "graph": On2Spec(
            kind="graph",
            data=graph,
            dependencies=("ontology",),
            semantic_sha256=binding["graph_semantic_sha256"],
            adjacency=adjacency,
        ),
        "ontology": On2Spec(
            kind="ontology",
            data=payload,
            dependencies=(),
            semantic_sha256=binding["semantic_sha256"],
        ),
    }


def snapshot(
    payload: bytes,
    ont_data: dict,
    *,
    completeness: dict | None = None,
    compression: str | bool = "zlib",
) -> tuple[bytes, str]:
    """Return the 3-entry ON2 archive and its pinned logical SHA-256."""
    _check_size(len(payload), "Ontology")
    comp = _normalize_compression(compression)
    try:
        binding = _load_lock()
        specs = _rulebook_specs(payload, ont_data, binding, completeness=completeness)
        archive, root = pack_entries(specs, compression=comp, expected_root=binding["sha256"])
    except (FileNotFoundError, ValueError) as exc:
        raise ValueError(
            f"Missing, invalid or stale graph/{_LOCK.name} ({exc}); "
            "run uv run tools/build.py --strict --ontopsy-on2 PATH_TO_EXE"
        ) from exc
    return archive, root


def _native(executable: Path, command: str, archive: Path, *args: str) -> dict:
    result = subprocess.run([executable, command, archive.name, *args], cwd=archive.parent, capture_output=True)
    if result.returncode:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"ontopsy-on2 {command} failed ({result.returncode}): {detail}")
    try:
        report = parse_json(result.stdout)
    except ValueError as exc:
        raise ValueError(f"Invalid JSON from ontopsy-on2 {command}: {exc}") from exc
    if not isinstance(report, dict) or report.get("certified") is not False:
        raise ValueError(f"Invalid report from ontopsy-on2 {command}")
    return report


def _pack_native(exe: Path, archive: Path, *items: str, compression: str = "raw") -> tuple[str, list]:
    flags = ["--raw"] if compression == "raw" else (["--zstd"] if compression == "zstd" else [])
    packed = _native(exe, "pack", archive, *flags, *items)
    root = _digest(packed.get("sha256"))
    listing = _native(exe, "list", archive, "--expect", root)
    if listing.get("sha256") != root or not isinstance(listing.get("entries"), list):
        raise ValueError("ontopsy-on2 did not list the packed archive at the expected root")
    return root, listing["entries"]


def _refresh(
    exe: Path,
    directory: Path,
    payload: bytes,
    ont_data: dict,
    *,
    completeness: dict | None = None,
    compression: str = "zlib",
) -> tuple[bytes, dict[str, str]]:
    source = directory / "ontology.ontopsy.json"
    source.write_bytes(payload)
    item = ("--item", "ontology", "ontology", source.name)
    _, entries = _pack_native(exe, directory / "model.on2", *item, compression="raw")
    match entries:
        case [{"name": "ontology", "kind": "ontology", "dependencies": [], "semantic_sha256": value} as model]:
            semantic = _digest(value)
        case _:
            raise ValueError("Expected exactly one native ON2 ontology named 'ontology'")

    graph, adjacency = _graph_streams(ont_data, semantic)
    graph_path = directory / "graph.json"
    graph_path.write_bytes(graph)
    comp_bytes = _completeness_bytes(ont_data, completeness)
    comp_path = directory / "completeness.json"
    comp_path.write_bytes(comp_bytes)

    archive_path = directory / "ontology.on2"
    root, entries = _pack_native(
        exe, archive_path,
        *item,
        "--item", "graph", "graph", graph_path.name,
        "--depends", "graph", "ontology",
        "--item", "evidence", "completeness", comp_path.name,
        "--depends", "completeness", "graph",
        "--depends", "completeness", "ontology",
        compression=compression,
    )
    match entries:
        case [
            {"name": "completeness", "kind": "evidence", "dependencies": ["graph", "ontology"], "semantic_sha256": None},
            {"name": "graph", "kind": "graph", "dependencies": ["ontology"], "semantic_sha256": value},
            ontology,
        ] if ontology == model:
            graph_semantic = _digest(value)
        case _:
            raise ValueError("Expected native ON2 entries: completeness, graph, and ontology")

    checked = _native(exe, "check", archive_path, "--expect", root)
    if checked.get("sha256") != root or checked.get("integrity") is not True:
        raise ValueError("ontopsy-on2 did not verify the packed archive root and integrity")

    binding = {"sha256": root, "semantic_sha256": semantic, "graph_semantic_sha256": graph_semantic}
    specs = {
        "completeness": On2Spec(kind="evidence", data=comp_bytes, dependencies=("graph", "ontology")),
        "graph": On2Spec(
            kind="graph", data=graph, dependencies=("ontology",),
            semantic_sha256=graph_semantic, adjacency=adjacency,
        ),
        "ontology": On2Spec(kind="ontology", data=payload, dependencies=(), semantic_sha256=semantic),
    }
    archive, built_root = pack_entries(specs, compression=compression, expected_root=root)
    native_bytes = archive_path.read_bytes()
    if compression == "raw":
        if archive != native_bytes:
            raise ValueError("Foliopsy ON2 (raw) bytes differ from ontopsy-on2 pack --raw")
    else:
        # Different zlib/zstd builds may emit different compressed bytes for the
        # exact same logical index and root; require cross-tool verification both ways.
        ours_path = directory / "ours.on2"
        ours_path.write_bytes(archive)
        ours_checked = _native(exe, "check", ours_path, "--expect", built_root)
        if ours_checked.get("sha256") != built_root or ours_checked.get("integrity") is not True:
            raise ValueError(f"ontopsy-on2 failed to verify Foliopsy ON2 ({compression}) archive")
        with On2Archive(native_bytes, expected_sha256=root) as native_arc:
            native_arc.verify()
    with On2Archive(archive, expected_sha256=built_root) as arc:
        arc.verify()
    return archive, binding


@contextmanager
def build_snapshot(
    payload: bytes,
    ont_data: dict,
    executable: str | None = None,
    *,
    completeness: dict | None = None,
    compression: str | bool = "zlib",
) -> Iterator[bytes]:
    """Yield the verified archive and replace the lock only if all build writes succeed."""
    comp = _normalize_compression(compression)
    if executable is None:
        archive, root = snapshot(payload, ont_data, completeness=completeness, compression=comp)
        with On2Archive(archive, expected_sha256=root) as arc:
            arc.verify()
        yield archive
        return
    _check_size(len(payload), "Ontology")
    exe = Path(executable).resolve(strict=True)
    with TemporaryDirectory(dir=_LOCK.parent) as tmp:
        archive, binding = _refresh(
            exe, Path(tmp), payload, ont_data, completeness=completeness, compression=comp,
        )
        staged = Path(tmp) / _LOCK.name
        staged.write_text(json.dumps(binding, indent=2) + "\n", encoding="utf-8", newline="\n")
        yield archive
        staged.replace(_LOCK)


def pack_report_bundle(
    ont_data: dict,
    *,
    primary_name: str,
    primary_report: dict,
    extra_evidence: Mapping[str, dict | bytes] = (),
    compression: str | bool = "zlib",
    ir_doc: dict | None = None,
) -> tuple[bytes, str]:
    """Bundle a Foliopsy report with the pinned rulebook ontology & graph as an ON2 archive."""
    comp = _normalize_compression(compression)
    doc = ir_doc if ir_doc is not None else ontology_ir.build_ontopsy_ir(ont_data)
    payload = encode(doc)
    # Confirm the local rulebook matches the Ontopsy-verified lock before embedding digests.
    binding = _load_lock()
    snapshot(payload, ont_data, compression=comp)

    graph, adjacency = _graph_streams(ont_data, binding["semantic_sha256"])
    specs: dict[str, On2Spec] = {
        "ontology": On2Spec(
            kind="ontology", data=payload, dependencies=(), semantic_sha256=binding["semantic_sha256"],
        ),
        "graph": On2Spec(
            kind="graph", data=graph, dependencies=("ontology",),
            semantic_sha256=binding["graph_semantic_sha256"], adjacency=adjacency,
        ),
    }
    extra_map = dict(extra_evidence) if extra_evidence else {}
    for name, value in extra_map.items():
        if name in specs or name == primary_name:
            raise ValueError(f"Duplicate ON2 bundle entry name: {name!r}")
        raw = value if isinstance(value, (bytes, bytearray)) else encode(value)
        specs[name] = On2Spec(kind="evidence", data=raw, dependencies=("graph", "ontology"))
    deps = tuple(sorted(("graph", "ontology", *extra_map.keys())))
    specs[primary_name] = On2Spec(kind="evidence", data=encode(primary_report), dependencies=deps)
    return pack_entries(specs, compression=comp)


def load_report_evidence(
    path: str | Path,
    preferred_names: Sequence[str],
    *,
    expected_sha256: str | None = None,
) -> dict[str, Any]:
    """Verify an ON2 archive and load the first matching JSON evidence entry."""
    with On2Archive(path, expected_sha256=expected_sha256) as arc:
        arc.verify()
        for name in preferred_names:
            entry = arc.entries.get(name)
            if entry is not None and entry.kind == "evidence":
                data = parse_json(arc.read(name))
                if not isinstance(data, dict):
                    raise ValueError(f"ON2 evidence entry {name!r} is not a JSON object")
                return data
    wanted = ", ".join(preferred_names)
    raise ValueError(f"{path}: no matching ON2 evidence entry ({wanted})")


def diff_on2(
    old_source: str | Path | bytes | bytearray | memoryview,
    new_ont_data: dict[str, Any],
    *,
    expected_sha256: str | None = None,
) -> dict[str, Any]:
    """Verify a prior ON2 archive and diff both its ontology IR and rulebook graph."""
    with On2Archive(old_source, expected_sha256=expected_sha256) as arc:
        arc.verify()
        if "ontology" not in arc.entries or arc.entries["ontology"].kind != "ontology":
            raise ValueError("ON2 archive is missing an 'ontology' entry to diff")
        old_ir = parse_json(arc.read("ontology"))
        diff = ontology_ir.diff_ontology_ir(old_ir, new_ont_data)
        diff["old_on2_sha256"] = arc.sha256
        diff["old_on2_version"] = arc.version
        try:
            binding = _load_lock()
            diff["new_on2_sha256"] = binding["sha256"]
        except (FileNotFoundError, ValueError):
            binding = None
        if "graph" in arc.entries and arc.entries["graph"].kind == "graph":
            old_graph = parse_json(arc.read("graph"))
            new_sem = binding["semantic_sha256"] if binding else old_graph.get("ontology_sha256", "")
            new_graph = build_graph(new_ont_data, new_sem)
            old_nodes = {n["id"]: n for n in old_graph.get("nodes") or ()}
            new_nodes = {n["id"]: n for n in new_graph["nodes"]}
            old_edges = {e["id"]: e for e in old_graph.get("edges") or ()}
            new_edges = {e["id"]: e for e in new_graph["edges"]}
            old_evs = {ev["id"]: ev for ev in old_graph.get("evidences") or ()}
            new_evs = {ev["id"]: ev for ev in new_graph["evidences"]}
            diff["graph_diff"] = {
                "old_graph_semantic_sha256": arc.entries["graph"].semantic_sha256,
                "new_graph_semantic_sha256": binding["graph_semantic_sha256"] if binding else None,
                "nodes_added": sorted(set(new_nodes) - set(old_nodes)),
                "nodes_removed": sorted(set(old_nodes) - set(new_nodes)),
                "nodes_changed": sorted(
                    nid for nid in (set(old_nodes) & set(new_nodes)) if old_nodes[nid] != new_nodes[nid]
                ),
                "edges_added": sorted(set(new_edges) - set(old_edges)),
                "edges_removed": sorted(set(old_edges) - set(new_edges)),
                "evidences_added": sorted(set(new_evs) - set(old_evs)),
                "evidences_removed": sorted(set(old_evs) - set(new_evs)),
            }
        return diff
