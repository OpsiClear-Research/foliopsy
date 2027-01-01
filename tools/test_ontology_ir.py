"""Pure-Python tests for ontology IR exports, 13x8 completeness atlas, diff, and DOT/Mermaid serialization."""
from __future__ import annotations

from base64 import b64decode
from collections import defaultdict
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import BytesIO, StringIO, TextIOWrapper
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import zlib

import catalog
import cli
import mcp_server
import ontology
import ontology_ir
import ontology_on2


class OntologyIRTests(unittest.TestCase):
    def test_art_reference_matrix_complete_and_valid(self):
        report = ontology_ir.audit_completeness()
        self.assertEqual(report["engine"], "python")
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["primitives_count"], 13)
        self.assertEqual(report["operators_count"], 8)
        self.assertEqual(report["cells_total"], 104)
        self.assertEqual(report["uncovered_cells"], [])
        self.assertEqual(report["unmapped_rules"], [])
        self.assertEqual(report["unserved_principles"], [])
        self.assertEqual(report["lineages_count"], 25)

    def test_ontopsy_ir_and_dsl_generation(self):
        import ui_model

        book = ontology.load_ontology()
        ui = ui_model.load_ui_ontology()
        ir_doc = ontology_ir.build_ontopsy_ir(book, ui)
        self.assertEqual(ir_doc["ir"], "ontopsy-ir/0.1")
        for key in ("meta", "tbox", "epistemic", "logic", "alignments"):
            self.assertIn(key, ir_doc)
        self.assertIn("ArtPrimitive", ir_doc["tbox"]["concepts"])
        self.assertIn("FailureOperator", ir_doc["tbox"]["concepts"])
        self.assertEqual(ir_doc["meta"]["version"], catalog.package_version())
        dsl = ontology_ir.export_ontopsy_dsl(ir_doc)
        self.assertIn("ontology <", dsl)
        self.assertIn("concept ArtPrimitive", dsl)
        self.assertIn("relation constrains_primitive", dsl)
        self.assertIn("disjoint ui-vs-rule : Rule | UIEntity", dsl)

        rules = ir_doc["epistemic"]["rules"]
        self.assertEqual(
            {rid: rule["requires"] for rid, rule in rules.items() if rule.get("requires")},
            {rid: sorted(set(reqs)) for rid, reqs in book["prerequisites"]["reverse"].items()},
        )
        logic = ir_doc["logic"]
        self.assertIn('served_principle(P) :- edge("serves", R, P).', logic["datalog"])
        self.assertIn('covered_rule(R) :- edge("manifests_as", M, R).', logic["datalog"])
        self.assertIn('forall p:Principle : exists r:Rule : edge("serves", r, p)', logic["axioms"])
        self.assertIn('forall r:Rule : exists m:FailureMechanism : edge("manifests_as", m, r)', logic["axioms"])

    def test_exported_views_match_source(self):
        for removed in ("ontology.ontopsy.json", "ontology.ontopsy", "ontology-ir.json"):
            self.assertFalse((catalog.VIEWS / removed).exists(), f"views/{removed} should be removed")
        ir = ontology_ir.build_ontopsy_ir()
        with ontology_on2.On2Archive(catalog.VIEWS / "ontology.on2") as arc:
            self.assertEqual(arc.read("ontology"), ontology_on2.encode(ir))
        self.assertIn("concept ArtPrimitive", ontology_ir.export_ontopsy_dsl(ir))

    def test_on2_contains_the_published_ontology_and_its_rule_graph(self):
        archive = (catalog.VIEWS / "ontology.on2").read_bytes()
        binding = json.loads((catalog.GRAPH / "ontology.on2.json").read_bytes())
        magic, version, flags, count, length, root = struct.unpack_from("<4sHHII32s", archive)
        self.assertEqual((magic, version, flags), (b"ON2\0", 1, 0))
        index = archive[-length:]
        self.assertEqual(root, sha256(b"ontopsy.on2/1\0" + index).digest())
        self.assertEqual(root.hex(), binding["sha256"])
        blocks, entries = json.loads(index)
        self.assertEqual(index, json.dumps([blocks, entries], separators=(",", ":")).encode())
        comp_entry, graph_entry, model_entry = entries

        # Read the compressed v1 block table independently of the exporter, in physical order.
        table = len(archive) - length - 5 * count
        self.assertEqual(len(blocks), count)
        self.assertEqual(len({digest for _, digest in blocks}), count)
        chunks = []
        offset = 48
        block_size = 256 * 1024
        for i, (decoded_size, block_digest) in enumerate(blocks):
            self.assertTrue(0 < decoded_size <= block_size)
            codec, stored = struct.unpack_from("<BI", archive, table + 5 * i)
            self.assertIn(codec, (0, 1))
            raw_chunk = bytes(memoryview(archive)[offset:offset + stored])
            if codec == 1:
                self.assertLess(stored, decoded_size)
                chunk = zlib.decompress(raw_chunk)
            else:
                self.assertEqual(stored, decoded_size)
                chunk = raw_chunk
            self.assertEqual(len(chunk), decoded_size)
            self.assertEqual(sha256(chunk).hexdigest(), block_digest)
            chunks.append(chunk)
            offset += stored
        self.assertEqual(offset, table)
        order = []
        file_digest = sha256(archive).hexdigest()

        def stream(ids):
            order.extend(ids)
            for block_id in ids[:-1]:
                self.assertEqual(len(chunks[block_id]), block_size)
            return b"".join(chunks[i] for i in ids)

        def read_entry(entry, expected_name, expected_kind, dependencies, pinned):
            name, kind, size, digest, semantic, deps, ids, adjacency = entry
            self.assertEqual((name, kind, deps), (expected_name, expected_kind, dependencies))
            payload = stream(ids)
            self.assertEqual((size, digest), (len(payload), sha256(payload).hexdigest()))
            if pinned is None:
                self.assertIsNone(semantic)
            else:
                self.assertRegex(semantic, r"^[0-9a-f]{64}\Z")
                self.assertNotIn(semantic, (digest, file_digest))
                self.assertEqual(semantic, pinned)
            self.assertTrue(payload.endswith(b"}\n"))
            return payload, stream(adjacency)

        comp_raw, comp_adj = read_entry(comp_entry, "completeness", "evidence", ["graph", "ontology"], None)
        raw, adjacency = read_entry(graph_entry, "graph", "graph", ["ontology"], binding["graph_semantic_sha256"])
        model, empty = read_entry(model_entry, "ontology", "ontology", [], binding["semantic_sha256"])
        self.assertEqual((comp_adj, empty), (b"", b""))
        self.assertEqual(list(dict.fromkeys(order)), list(range(count)))
        self.assertEqual(model, ontology_on2.encode(ontology_ir.build_ontopsy_ir()))
        comp_doc = json.loads(comp_raw)
        self.assertTrue(comp_doc["ok"])
        self.assertEqual(comp_doc["cells_total"], 104)
        graph = json.loads(raw)
        self.assertEqual(graph["graph_id"], "foliopsy.rulebook")
        self.assertEqual(graph["ontology_sha256"], binding["semantic_sha256"])
        self.assertNotEqual(graph["ontology_sha256"], binding["graph_semantic_sha256"])
        for name in ("nodes", "edges", "evidences"):
            ids = [item["id"] for item in graph[name]]
            self.assertEqual(ids, sorted(set(ids)), name)
        self._assert_adjacency(adjacency, graph["edges"])
        self._assert_rule_graph(graph, json.loads(model))

    def _assert_adjacency(self, data, edges):
        # Resolve every endpoint's outgoing and incoming ordinals from the ON2 query index.
        links = defaultdict(lambda: ([], []))
        for ordinal, edge in enumerate(edges):
            links[edge["src"]][0].append(ordinal)
            links[edge["dst"]][1].append(ordinal)
        e, n = struct.unpack_from("<II", data)
        self.assertEqual((e, n), (len(edges), len(links)))
        fields = e + 3 * n
        offsets = struct.unpack_from(f"<{fields + 1}I", data, 8)
        self.assertEqual((offsets[0], offsets[-1]), (4 * (fields + 3), len(data)))

        def field(i):
            self.assertLessEqual(offsets[i], offsets[i + 1])
            return data[offsets[i]:offsets[i + 1]]

        for i, edge in enumerate(edges):
            self.assertEqual(field(i), edge["id"].encode())
        for i, node in enumerate(sorted(links)):
            self.assertEqual(field(e + i), node.encode())
            for direction, expected in enumerate(links[node]):
                raw = field(e + n + 2 * i + direction)
                self.assertEqual([v for v, in struct.iter_unpack("<I", raw)], expected, node)

    def _assert_rule_graph(self, graph, model):
        book = ontology.load_ontology()
        nodes = {node["id"]: node for node in graph["nodes"]}
        self.assertEqual({key for key, node in nodes.items() if node["kind"] == "Rule"},
                         set(book["entities"]["rules"]))
        records = {record["id"]: record for record in graph["evidences"]}
        sources = book["entities"]["evidence_sources"]
        self.assertEqual(set(records), {f"evidence:{key}" for key in sources})
        for source_id, source in sources.items():
            node = nodes[f"EvidenceSource:{source_id}"]
            self.assertEqual(node["kind"], "EvidenceSource")
            for attr in ("kind", "claim", "cite", "scope", "verify"):
                self.assertEqual(node["attrs"].get(attr), source.get(attr), source_id)
            self.assertEqual(node["evidence_ids"], [f"evidence:{source_id}"])
            record = records[node["evidence_ids"][0]]
            self.assertEqual(record["record_id"], source_id)
            self.assertEqual(record["locator"]["file"], "graph/evidence.yaml")
            self.assertEqual((record["origin"], record["authority"]), ("declared", "hypothesis"))

        # Use the published relation signatures to recover the complete asserted graph, not closure.
        edges = {(edge["src"], edge["kind"], edge["dst"]): edge for edge in graph["edges"]}
        triples = set(book["triples"])
        self.assertEqual(len(graph["edges"]), len(triples))
        self.assertIn(("state-keyboard", "entails_prerequisite", "state-focus-visible"), edges)
        for source, kind, target in triples:
            relation = model["tbox"]["relations"][kind]
            domain, = relation["from"]
            codomain, = relation["to"]
            src = source if domain == "Rule" else f"{domain}:{source}"
            dst = target if codomain == "Rule" else f"{codomain}:{target}"
            edge = edges[src, kind, dst]
            self.assertEqual((nodes[src]["kind"], nodes[dst]["kind"]), (domain, codomain))
            if kind == "cited_by":
                self.assertEqual(edge["evidence_ids"], nodes[dst]["evidence_ids"])
            elif kind == "entails_prerequisite":
                self.assertEqual(edge["attrs"]["reason"], book["prerequisites"]["reasons"][source, target])
            elif kind == "manifests_as":
                mechanism = book["mechanisms"][source]
                role = next(role for role in ("necessary", "primary", "secondary") if target in mechanism[role])
                self.assertEqual(edge["attrs"]["role"], role)

    def test_on2_rejects_stale_native_binding(self):
        book = ontology.load_ontology()
        payload = ontology_on2.encode(ontology_ir.build_ontopsy_ir(book))
        ir = json.loads(payload)
        ir["meta"]["version"] += "-draft"
        with self.assertRaises(ValueError):
            ontology_on2.snapshot(ontology_on2.encode(ir), book)

        # A changed citation must invalidate the snapshot even with byte-identical schema.
        cited = next(dst for _, kind, dst in book["triples"] if kind == "cited_by")
        book["entities"]["evidence_sources"][cited]["cite"] += " (revised)"
        with self.assertRaises(ValueError):
            ontology_on2.snapshot(payload, book)

    def test_on2_binary_and_json_delivery(self):
        archive = (catalog.VIEWS / "ontology.on2").read_bytes()
        root = archive[16:48].hex()
        with ontology_on2.On2Archive(archive, expected_sha256=root) as published:
            published_raw, published_raw_root = published.repack(compression="raw")
        self.assertEqual(published_raw_root, root)
        argv = ["ontology", "--format", "on2"]
        with TemporaryDirectory() as directory, redirect_stdout(StringIO()):
            path = Path(directory) / "export.on2"
            self.assertEqual(cli.main([*argv, "--output", str(path)]), 0)
            emitted = path.read_bytes()
            raw_path = Path(directory) / "export-raw.on2"
            self.assertEqual(cli.main([*argv, "--compression", "raw", "--output", str(raw_path)]), 0)
            self.assertEqual(raw_path.read_bytes(), published_raw)
        # Across Python builds (e.g. zlib 1.2.x vs zlib-ng 1.3.x), compressed bytes
        # may differ while the logical root and decoded canonical archive match.
        with ontology_on2.On2Archive(emitted, expected_sha256=root) as arc:
            rep = arc.verify()
            self.assertTrue(rep["integrity"])
            self.assertIs(rep["certified"], False)
            self.assertEqual(arc.version, 1)
            self.assertLess(len(emitted), len(published_raw))
            _, _, _, blk_count, idx_len, _ = struct.unpack_from("<4sHHII32s", emitted)
            table_off = len(emitted) - idx_len - 5 * blk_count
            codecs = {struct.unpack_from("<BI", emitted, table_off + 5 * i)[0] for i in range(blk_count)}
            self.assertTrue(codecs <= {0, 1} and 1 in codecs, codecs)
            emitted_raw, emitted_raw_root = arc.repack(compression="raw")
        self.assertEqual((emitted_raw_root, emitted_raw), (root, published_raw))
        with TextIOWrapper(BytesIO(), write_through=True) as stream, redirect_stdout(stream):
            self.assertEqual(cli.main(argv), 0)
            self.assertEqual(stream.buffer.getvalue(), emitted)
        with redirect_stdout(StringIO()) as output:
            self.assertEqual(cli.main([*argv, "--json"]), 0)
        result = mcp_server.handle_request({
            "jsonrpc": "2.0", "id": 1, "method": "tools/call",
            "params": {"name": "query_ontology", "arguments": {"format": "on2"}},
        })["result"]
        self.assertFalse(result["isError"], result["content"][0]["text"])
        for envelope in (json.loads(output.getvalue()), json.loads(result["content"][0]["text"])):
            self.assertEqual(b64decode(envelope.pop("data"), validate=True), emitted)
            self.assertIs(envelope.pop("certified"), False)
            self.assertEqual(envelope, {"format": "on2", "encoding": "base64", "sha256": root})

    def test_on2_codecs_verify_repack_query_dataset_and_diff(self):
        book = ontology.load_ontology()
        payload = ontology_on2.encode(ontology_ir.build_ontopsy_ir(book))
        raw_arc, raw_root = ontology_on2.snapshot(payload, book, compression="raw")
        zlib_arc, zlib_root = ontology_on2.snapshot(payload, book, compression="zlib")
        self.assertEqual(raw_root, zlib_root)
        self.assertLess(len(zlib_arc), len(raw_arc))
        self.assertEqual(struct.unpack_from("<H", raw_arc, 4)[0], 1)
        self.assertEqual(struct.unpack_from("<H", zlib_arc, 4)[0], 1)

        has_zstd = sys.version_info >= (3, 14)
        if has_zstd:
            zstd_arc, zstd_root = ontology_on2.snapshot(payload, book, compression="zstd")
            # All physical codecs share the exact same logical root.
            self.assertEqual(zstd_root, raw_root)
            self.assertLess(len(zstd_arc), len(raw_arc))
            self.assertEqual(struct.unpack_from("<H", zstd_arc, 4)[0], 2)
            active_arc, active_root = zstd_arc, zstd_root
            active_codec, active_version = "zstd", 2
        else:
            with self.assertRaises(ValueError):
                ontology_on2.snapshot(payload, book, compression="zstd")
            # A v2 archive containing a compressed block must also fail cleanly on < 3.14.
            sample_v1, sample_root = ontology_on2.pack_entries(
                {"doc": ontology_on2.On2Spec(kind="blob", data=b"foliopsy-on2 " * 64)},
                compression="zlib",
            )
            sample_v2 = bytearray(sample_v1)
            struct.pack_into("<H", sample_v2, 4, 2)
            _, _, _, sample_blocks, sample_idx_len, _ = struct.unpack_from("<4sHHII32s", sample_v2)
            sample_table = len(sample_v2) - sample_idx_len - 5 * sample_blocks
            sample_v2[sample_table] = 2
            with ontology_on2.On2Archive(bytes(sample_v2), expected_sha256=sample_root) as v2_arc:
                self.assertEqual(v2_arc.version, 2)
                with self.assertRaisesRegex(ValueError, "zstd"):
                    v2_arc.verify()
            active_arc, active_root = zlib_arc, zlib_root
            active_codec, active_version = "zlib", 1

        with ontology_on2.On2Archive(active_arc, expected_sha256=active_root) as arc:
            rep = arc.verify()
            self.assertIs(rep["certified"], False)
            self.assertTrue(rep["integrity"])
            self.assertEqual(rep["entries_checked"], 3)
            self.assertEqual(arc.affected(["ontology"]), ("completeness", "graph", "ontology"))
            self.assertEqual(arc.affected(["completeness"]), ("completeness",))
            out_edges = arc.edge_ids("graph", "state-keyboard")
            in_edges = arc.edge_ids("graph", "state-focus-visible", incoming=True)
            self.assertIn("entails_prerequisite/state-keyboard/state-focus-visible", out_edges)
            self.assertIn("entails_prerequisite/state-keyboard/state-focus-visible", in_edges)
            self.assertEqual(arc.edge_ids("graph", "no-such-node"), ())
            repacked, repacked_root = arc.repack(compression="raw")
            self.assertEqual(repacked_root, raw_root)
            self.assertEqual(repacked, raw_arc)

        # Corruption detection: wrong expected root, tampered payload, bad compressed header, cycle.
        with self.assertRaises(ValueError):
            ontology_on2.On2Archive(zlib_arc, expected_sha256="0" * 64)
        bad_raw = bytearray(raw_arc)
        bad_raw[60] ^= 0xFF
        with ontology_on2.On2Archive(bytes(bad_raw)) as arc:
            with self.assertRaises(ValueError):
                arc.verify()
        compressed_samples = (zlib_arc, active_arc) if has_zstd else (zlib_arc,)
        for sample_arc in compressed_samples:
            bad_compressed = bytearray(sample_arc)
            bad_compressed[48] ^= 0xFF
            with ontology_on2.On2Archive(bytes(bad_compressed)) as arc:
                with self.assertRaises(ValueError):
                    arc.verify()
        with self.assertRaises(ValueError):
            ontology_on2.pack_entries({
                "a": ontology_on2.On2Spec(kind="blob", data=b"x", dependencies=("b",)),
                "b": ontology_on2.On2Spec(kind="blob", data=b"y", dependencies=("a",)),
            })

        # Dataset manifest inspection (valid + invalid cycle).
        manifest_bytes = ontology_on2.encode([
            "ontopsy.on2.dataset/1",
            None,
            [
                ["base", "ontology", "a" * 64, [], [["concepts", "A", "Z"]]],
                ["edges", "graph", "b" * 64, ["base"], [["edges", "e1", "e9"]]],
            ],
        ])
        ds_arc, ds_root = ontology_on2.pack_entries(
            {"manifest": ontology_on2.On2Spec(kind="blob", data=manifest_bytes)},
            compression="zlib",
        )
        ds_info = ontology_on2.inspect_dataset_manifest(ds_arc, expected_sha256=ds_root)
        self.assertEqual(ds_info["format"], "ontopsy.on2.dataset/1")
        self.assertEqual(ds_info["segment_count"], 2)
        self.assertIs(ds_info["certified"], False)

        bad_ds = ontology_on2.encode([
            "ontopsy.on2.dataset/1",
            None,
            [
                ["a", "ontology", "a" * 64, ["b"], []],
                ["b", "graph", "b" * 64, ["a"], []],
            ],
        ])
        bad_ds_arc, _ = ontology_on2.pack_entries(
            {"manifest": ontology_on2.On2Spec(kind="blob", data=bad_ds)},
        )
        with self.assertRaises(ValueError):
            ontology_on2.inspect_dataset_manifest(bad_ds_arc)

        # Direct ON2 diff (ontology IR + graph).
        diff = ontology_on2.diff_on2(catalog.VIEWS / "ontology.on2", book, expected_sha256=zlib_root)
        self.assertFalse(diff["has_breaking_changes"])
        self.assertEqual(diff["old_on2_sha256"], zlib_root)
        self.assertEqual(diff["graph_diff"]["nodes_added"], [])
        self.assertEqual(diff["graph_diff"]["edges_added"], [])

        # CLI `foliopsy on2` + MCP `inspect_on2` + `extract` no-overwrite + `--export-on2` / `--from *.on2`.
        with TemporaryDirectory() as tmp:
            td = Path(tmp)
            repacked_path = td / f"{active_codec}.on2"
            extracted = td / "graph.json"
            on2_path = str(catalog.VIEWS / "ontology.on2")
            for argv, pred in (
                (["on2", "list", on2_path, "--expect", zlib_root, "--json"], lambda p: len(p["entries"]) == 3),
                (["on2", "check", on2_path, "--expect", zlib_root, "--json"], lambda p: p["integrity"] is True and p["certified"] is False),
                (["on2", "edges", on2_path, "graph", "state-keyboard", "--json"], lambda p: "entails_prerequisite/state-keyboard/state-focus-visible" in p["edges"]),
                (["on2", "affected", on2_path, "ontology", "--json"], lambda p: p["affected"] == ["completeness", "graph", "ontology"]),
                (["on2", "repack", on2_path, str(repacked_path), "--compression", active_codec, "--json"], lambda p: p["sha256"] == active_root and p["version"] == active_version),
                (["on2", "get", str(repacked_path), "graph", str(extracted), "--json"], lambda p: extracted.is_file() and p["certified"] is False),
                (["ontology", "--diff", str(repacked_path), "--expect", active_root, "--json"], lambda p: not p["has_breaking_changes"] and p["graph_diff"]["edges_removed"] == []),
            ):
                buf = StringIO()
                with redirect_stdout(buf):
                    self.assertEqual(cli.main(argv), 0, argv)
                self.assertTrue(pred(json.loads(buf.getvalue())), argv)

            # Dataset CLI check
            ds_path = td / "ds.on2"
            ds_path.write_bytes(ds_arc)
            buf = StringIO()
            with redirect_stdout(buf):
                self.assertEqual(cli.main(["on2", "dataset", str(ds_path), "--expect", ds_root, "--json"]), 0)
            self.assertEqual(json.loads(buf.getvalue())["segment_count"], 2)

            # Refuses overwriting existing extracted output.
            with redirect_stderr(StringIO()):
                self.assertEqual(cli.main(["on2", "get", str(repacked_path), "graph", str(extracted)]), 2)

            # MCP inspect_on2
            state = mcp_server.ServerState()
            for action, extra in (
                ("list", {}),
                ("check", {}),
                ("edges", {"graph_name": "graph", "node": "state-keyboard"}),
                ("affected", {"names": ["ontology"]}),
            ):
                resp = mcp_server.handle_request({
                    "jsonrpc": "2.0", "id": 10, "method": "tools/call",
                    "params": {"name": "inspect_on2", "arguments": {"action": action, "archive_path": str(repacked_path), "expected_sha256": active_root, **extra}},
                }, state)
                self.assertFalse(resp["result"]["isError"], resp["result"]["content"][0]["text"])
                self.assertIs(json.loads(resp["result"]["content"][0]["text"])["certified"], False)

            # UI report `--export-on2` and `--from *.on2` round-trip (offline, zero Chrome).
            snap = {
                "schema_version": "ui-snapshot/1",
                "state_id": "state:demo",
                "framework": "web",
                "provenance": "observed",
                "root_id": "root",
                "nodes": [
                    {"id": "root", "kind": "UISurface", "parent_id": None, "order": 0, "semantics": {"role": "document", "name": "Demo", "states": {}}, "visual": {"visible": True}, "affordance": {}},
                    {"id": "btn", "kind": "UIControl", "parent_id": "root", "order": 1, "semantics": {"role": "button", "name": "Save", "visible_text": "Save", "states": {}}, "visual": {"visible": True}, "affordance": {"focusable": True, "keyboard_activatable": True, "pointer_activatable": True}},
                ],
                "edges": [],
            }
            snap_path = td / "snap.json"
            snap_path.write_text(json.dumps(snap), encoding="utf-8")
            bundle_path = td / "ui.on2"
            buf = StringIO()
            with redirect_stdout(buf):
                code = cli.main(["ui", "--from", str(snap_path), "--export-on2", str(bundle_path), "--on2-compression", active_codec, "--json"])
            self.assertIn(code, (0, 1, 2))
            exported = json.loads(buf.getvalue())
            self.assertEqual(exported["on2"]["version"], active_version)
            self.assertIn("ui-audit", exported["on2"]["entries"])
            self.assertIn("ui-snapshot", exported["on2"]["entries"])
            buf2 = StringIO()
            with redirect_stdout(buf2):
                code2 = cli.main(["ui", "--from", str(bundle_path), "--json"])
            self.assertEqual(code2, code)
            loaded = ontology_on2.load_report_evidence(bundle_path, ("ui-audit",), expected_sha256=exported["on2"]["sha256"])
            self.assertEqual(loaded["schema_version"], "ui-audit/1")

            # Refuses overwriting an existing --export-on2 target before writing side outputs.
            existing_dump = td / "should-not-exist-existing.json"
            with redirect_stderr(StringIO()):
                self.assertEqual(
                    cli.main(["ui", "--from", str(snap_path), "--dump-snapshot", str(existing_dump), "--export-on2", str(bundle_path)]),
                    2,
                )
            self.assertFalse(existing_dump.exists())

            if not has_zstd:
                zstd_out = td / "rejected-zstd.on2"
                zstd_dump = td / "should-not-exist-zstd.json"
                for argv in (
                    ["on2", "repack", on2_path, str(zstd_out), "--compression", "zstd"],
                    ["ontology", "--format", "on2", "--compression", "zstd", "--output", str(zstd_out)],
                    ["ui", "--from", str(snap_path), "--dump-snapshot", str(zstd_dump), "--export-on2", str(zstd_out), "--on2-compression", "zstd"],
                ):
                    err = StringIO()
                    with redirect_stderr(err):
                        self.assertEqual(cli.main(argv), 2, argv)
                    self.assertIn("zstd", err.getvalue().lower())
                    self.assertFalse(zstd_out.exists(), argv)
                self.assertFalse(zstd_dump.exists())
                resp = mcp_server.handle_request({
                    "jsonrpc": "2.0", "id": 11, "method": "tools/call",
                    "params": {"name": "query_ontology", "arguments": {"format": "on2", "compression": "zstd"}},
                }, state)
                self.assertTrue(resp["result"]["isError"])
                self.assertIn("zstd", resp["result"]["content"][0]["text"].lower())

    def test_incomplete_on2_pipe_is_not_a_successful_export(self):
        reader, writer = os.pipe()
        os.close(reader)
        with os.fdopen(writer, "wb") as pipe:
            result = subprocess.run(
                [sys.executable, "-B", cli.__file__, "ontology", "--format", "on2"],
                stdout=pipe, stderr=subprocess.PIPE,
            )
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(b"ON2", result.stderr)
        self.assertIn(b"pipe", result.stderr)

    def test_on2_rejects_scoped_or_conflicting_requests(self):
        prior = str(catalog.VIEWS / "ontology.on2")
        argv = ["ontology", "--format", "on2"]
        with TemporaryDirectory() as directory, redirect_stderr(StringIO()), redirect_stdout(StringIO()) as output:
            path = Path(directory) / "forbidden.on2"
            for flags in (["--ui"], ["--diff", prior], ["--json", "--output", str(path)]):
                with self.subTest(flags=flags):
                    with self.assertRaises(SystemExit) as exc:
                        cli.main([*argv, *flags])
                    self.assertEqual(exc.exception.code, 2)
            self.assertEqual(cli.main(argv), 2)  # Text-only stdout cannot carry a binary archive.
            self.assertEqual(output.getvalue(), "")
            state = mcp_server.ServerState()
            for options in ({"ui": True}, {"diff_path": prior}, {"output": str(path)}):
                report, failed = mcp_server.call_tool("query_ontology", {"format": "on2", **options}, state)
                self.assertTrue(failed, options)
                self.assertIn("error", report)
            self.assertFalse(path.exists())

    def test_diff_ontology_ir_detects_breaking_changes(self):
        ont_data = ontology.load_ontology()
        current_ir = ontology_ir.build_ontopsy_ir(ont_data)

        with TemporaryDirectory() as directory:
            prior = Path(directory) / "prior.json"
            prior.write_bytes(ontology_on2.encode(current_ir))
            same = ontology_ir.diff_ontology_ir(prior, ont_data)
        self.assertEqual(same["engine"], "python")
        self.assertFalse(same["has_breaking_changes"])
        self.assertEqual(same["invalidated_rule_ids"], [])

        old_ir = deepcopy(current_ir)
        old_ir["epistemic"]["rules"]["legacy-removed-rule"] = {"title": "Removed", "level": "must"}
        changed = ontology_ir.diff_ontology_ir(old_ir, ont_data)
        self.assertTrue(changed["has_breaking_changes"])
        self.assertIn("legacy-removed-rule", changed["invalidated_rule_ids"])

    def test_export_ontology_graph_dot_and_mermaid(self):
        ont_data = ontology.load_ontology()
        for fmt, marker in (("dot", "digraph Ontology"), ("mermaid", "graph LR")):
            unified = ontology_ir.export_ontology_graph(fmt, ont_data, ui_only=False)
            self.assertEqual(unified["engine"], "python")
            self.assertEqual(unified["scope"], "unified")
            self.assertIn(marker, unified["text"])
            self.assertIn("Rule", unified["text"])

            ui = ontology_ir.export_ontology_graph(fmt, ont_data, ui_only=True)
            self.assertEqual(ui["scope"], "ui")
            self.assertIn(marker, ui["text"])
            self.assertIn("UINode", ui["text"])

    def test_cli_and_mcp_ontology_ir_endpoints(self):
        with TemporaryDirectory() as directory:
            prior = Path(directory) / "prior.json"
            prior.write_bytes(ontology_on2.encode(ontology_ir.build_ontopsy_ir()))
            for argv, check in (
                (["ontology", "--completeness", "--json"], lambda p: p["ok"] and p["cells_total"] == 104),
                (["ontology", "--format", "ontopsy-ir", "--json"], lambda p: p["ir"] == "ontopsy-ir/0.1"),
                (["ontology", "--format", "ontopsy-ir"], lambda p: p["ir"] == "ontopsy-ir/0.1"),
                (["ontology", "--format", "jsonld"], lambda p: "@graph" in p and "@context" in p),
                (["ontology", "--format", "umlxx-overlay"], lambda p: p["schema_version"] == 1 and p["concepts"]),
                (["ontology", "--format", "ontopsy-dsl", "--json"], lambda p: p["format"] == "ontopsy-dsl" and "concept ArtPrimitive" in p["text"]),
                (["ontology", "--format", "dot", "--json"], lambda p: p["format"] == "dot" and "digraph Ontology" in p["text"]),
                (["ontology", "--format", "mermaid", "--json"], lambda p: p["format"] == "mermaid" and "graph LR" in p["text"]),
                (["ontology", "--diff", str(prior), "--json"], lambda p: not p["has_breaking_changes"]),
            ):
                buf = StringIO()
                with redirect_stdout(buf):
                    code = cli.main(argv)
                self.assertEqual(code, 0, argv)
                self.assertTrue(check(json.loads(buf.getvalue())), argv)

            state = mcp_server.ServerState()
            for call_id, arguments, check in (
                (1, {"completeness": True}, lambda p: p["ok"] and p["cells_total"] == 104),
                (2, {"format": "ontopsy-ir"}, lambda p: p["ir"] == "ontopsy-ir/0.1"),
                (3, {"format": "ontopsy-dsl"}, lambda p: p["format"] == "ontopsy-dsl"),
                (4, {"format": "dot"}, lambda p: "digraph Ontology" in p["text"]),
                (5, {"format": "mermaid"}, lambda p: "graph LR" in p["text"]),
                (6, {"diff_path": str(prior)}, lambda p: not p["has_breaking_changes"]),
            ):
                resp = mcp_server.handle_request({
                    "jsonrpc": "2.0", "id": call_id, "method": "tools/call",
                    "params": {"name": "query_ontology", "arguments": arguments},
                }, state)
                self.assertFalse(resp["result"]["isError"], resp["result"]["content"][0]["text"])
                self.assertTrue(check(json.loads(resp["result"]["content"][0]["text"])), arguments)


if __name__ == "__main__":
    unittest.main()
