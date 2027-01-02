"""Layer-0 pure IO, JSON/YAML, numeric, statistical, and state-comparison primitives (0 internal imports)."""
from __future__ import annotations

from decimal import Decimal, InvalidOperation
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
from unicodedata import normalize

import yaml


YAML_LIMIT = 1024 * 1024
MEASURE_NAMES = frozenset({"proximity", "contrast", "feedback", "forgiveness", "legibility", "predictability"})
_MISSING = object()


class UniqueLoader(yaml.SafeLoader):
    def compose_node(self, parent, index):
        # Nested aliases let a few hundred bytes stand for billions of values.
        if self.check_event(yaml.events.AliasEvent):
            raise yaml.composer.ComposerError(None, None, "aliases are not supported", self.peek_event().start_mark)
        return super().compose_node(parent, index)

    def construct_object(self, node, deep=False):
        try:
            value = super().construct_object(node, deep)
            if type(value) is float:
                return _decimal_float(self.construct_scalar(node), value)
            return value
        except (AttributeError, IndexError, KeyError, OverflowError, ValueError) as exc:
            # Explicit tags can bypass PyYAML's normal scalar syntax checks.
            if not isinstance(node, yaml.ScalarNode):
                raise
            kind = node.tag.rsplit(":", 1)[-1]
            raise yaml.constructor.ConstructorError(None, None, f"invalid {kind} value", node.start_mark) from exc

    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        if len(mapping) != len(node.value):
            raise yaml.constructor.ConstructorError(None, None, "duplicate mapping key", node.start_mark)
        return mapping


def load_yaml(path: Path, loader=UniqueLoader):
    with path.open(encoding="utf-8") as stream:
        text = stream.read(YAML_LIMIT + 1)
    if len(text) > YAML_LIMIT:
        raise ValueError("YAML file larger than 1 MiB")
    source = loader(text)
    source.name = path.name  # so that an error says which file
    return source.get_single_data()


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def number(value, field, *, positive=False):
    try:
        if type(value) in (int, float) and math.isfinite(value) and (not positive or value > 0):
            return value
    except OverflowError:
        pass
    raise ValueError(f"{field} must be a finite {'positive ' if positive else ''}number")


def _decimal_float(text, value):
    """Keep ordinary floats, but never let distinct submitted decimals collapse onto one."""
    number(value, "float")
    printed = str(value)
    if text != printed:
        try:
            original = Decimal(text)
        except InvalidOperation as exc:
            raise ValueError("invalid decimal") from exc
        if original != Decimal(printed):
            raise ValueError("decimal must round-trip through float without changing value")
    return value


def json_float(text):
    return _decimal_float(text, float(text))


def exact(value):
    """Recover an already validated number's decimal value; keep integer arithmetic cheap."""
    return Fraction(str(value)) if type(value) is float else value


def parse_json(data: bytes):
    try:
        return json.loads(data.decode("utf-8-sig"), object_pairs_hook=unique_object,
                          parse_float=json_float, parse_constant=json_float)
    except (RecursionError, OverflowError) as exc:
        raise ValueError("JSON exceeds nesting or numeric limits") from exc


def nonblank(value):
    return isinstance(value, str) and value.strip() != ""


def array(obj, key):
    rows = obj.get(key, [])
    if not isinstance(rows, list):
        raise ValueError(f"{key} must be an array")
    return rows


def records(layout, key, flags=()):
    rows = array(layout, key)
    ids = set()
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"{key}[{i}] must be an object")
        if "id" in row:
            if not nonblank(row["id"]) or row["id"] in ids:
                raise ValueError(f"{key}[{i}].id must be a unique non-blank string")
            ids.add(row["id"])
        for flag in flags:
            if flag in row and not isinstance(row[flag], bool):
                raise ValueError(f"{key}[{i}].{flag} must be a boolean")
    return rows


def milliseconds(row, key, where):
    ms = number(row.get(key), f"{where}.{key}")
    if ms < 0:
        raise ValueError(f"{where}.{key} must not be negative")
    return ms


def profile_number(profile, path):
    node = profile
    for key in path.split("."):
        if not isinstance(node, dict) or key not in node:
            return None
        node = node[key]
    return number(node, path, positive=True)


def px_deg(profile):
    """Visual angle of one CSS px at the profile's viewing distance, in degrees."""
    density = profile_number(profile, "viewing.css_px_per_inch")
    distance = profile_number(profile, "viewing.distance_cm")
    if density is None or distance is None:
        return None
    return math.degrees(2 * math.atan((2.54 / density) / (2 * distance)))


def wilson(k, n, z=1.96):
    p = k / n
    centre = (p + z * z / (2 * n)) / (1 + z * z / n)
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / (1 + z * z / n)
    return max(0.0, centre - half), min(1.0, centre + half)


def _difference(a, b):
    """First mismatch only. Build its path while unwinding, not for every matching field."""
    if type(a) is type(b):
        if isinstance(a, dict):
            for key, value in a.items():
                if diff := _difference(value, b.get(key, _MISSING)):
                    diff[0].append(key)
                    return diff
            if len(a) == len(b):
                return None
            key = next(k for k in b if k not in a)
            return [key], _MISSING, b[key]
        if isinstance(a, list):
            if len(a) == len(b):
                for index, (x, y) in enumerate(zip(a, b)):
                    if diff := _difference(x, y):
                        diff[0].append(index)
                        return diff
                return None
        elif a == b:
            return None
    return [], a, b


def same_state(a, b):
    """JSON object order is immaterial, but true is not the number 1."""
    return _difference(a, b) is None


def printable(line):
    """Do not let supplied goals, IDs or parser errors inject terminal controls or status lines."""
    return line if line.isprintable() else "".join(c if c.isprintable() else ascii(c)[1:-1] for c in line)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def record(obj, label, text, other=""):
    fields = text.split()
    require(isinstance(obj, dict) and obj.keys() == {*fields, *other.split()}
            and all(nonblank(obj[k]) for k in fields),
            f"{label}: expected nonblank {text}" + (f" and fields {other}" if other else "")
            if text else f"{label}: expected fields {other}")


def digest(obj):
    try:
        canonical = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    except (TypeError, RecursionError) as exc:
        raise ValueError(f"cannot represent as canonical JSON: {exc}") from exc
    return sha256(canonical.encode()).hexdigest()


def names(values, label):
    require(isinstance(values, list) and values and all(map(nonblank, values)),
            f"{label}: expected a nonempty list of nonblank strings")
    unique = set(values)
    require(len(unique) == len(values), f"{label}: duplicate entry")
    return unique


def identity(value, role):
    require(nonblank(value), f"expected a nonblank {role} identity")
    return "".join(normalize("NFKC", value).split()).casefold()
