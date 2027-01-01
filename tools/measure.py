"""Core contrast, bounding-box, layout-validation, feedback, and undo helpers."""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import math
import re
import sys
from typing import NamedTuple

from policy import LIMITS, contrast as colour_contrast
from primitives import (
    array, exact, milliseconds, nonblank,
    number, profile_number, records, same_state, wilson,
)


def contrast_floor(item, index):
    if "text_px" in item:
        number(item["text_px"], f"items[{index}].text_px", positive=True)
    if "weight" in item and not 1 <= number(item["weight"], f"items[{index}].weight") <= 1000:
        raise ValueError(f"items[{index}].weight must be between 1 and 1000")
    size = item.get("text_px", 0)
    large = (size >= LIMITS["large_pt"] * 4 / 3 or
             size >= LIMITS["bold_pt"] * 4 / 3 and item.get("weight", 0) >= LIMITS["bold_weight"])
    if "large" in item and item["large"] is not large:
        raise ValueError(f"items[{index}].large contradicts text_px and weight")
    return LIMITS["ui_ratio" if large or "text_px" not in item else "text_ratio"]


def over(colour, base):
    """Source-over in sRGB channel units; do not quantise intermediate layers."""
    raw = bytes.fromhex(colour[1:])
    if len(raw) == 3 or raw[3] == 255:
        return tuple(raw[:3])
    return tuple(b + (c - b) * raw[3] / 255 for c, b in zip(raw, base))


def composited_contrast(foreground, layers):
    background = None
    for layer in layers:
        background = over(layer, background)
    return colour_contrast(over(foreground, background), background)


def item_contrast(item):
    def colour(value):
        return isinstance(value, str) and re.fullmatch(r"#[0-9a-fA-F]{6}(?:[0-9a-fA-F]{2})?", value)

    if "contrast" in item:
        raise ValueError("supply foreground and background colours, not a contrast ratio")
    foreground = item.get("foreground")
    layers = item.get("background")
    if "foreground" in item and not colour(foreground):
        raise ValueError("foreground must be #RRGGBB or #RRGGBBAA")
    if "background" in item:
        if not (isinstance(layers, list) and layers and all(map(colour, layers))):
            raise ValueError("background must list #RRGGBB or #RRGGBBAA layers back to front")
        if len(layers[0]) == 9 and layers[0][-2:].lower() != "ff":
            raise ValueError("the first background layer must be opaque")
    if foreground is None or layers is None:
        return None
    return composited_contrast(foreground, tuple(layers))


def _rect_fields(rect, where):
    for key in ("x", "y", "w", "h"):
        number(rect.get(key), f"{where}.{key}", positive=key in ("w", "h"))


def validate_layout(layout, *, inspect_item=None, inspect_label=None):
    """Validate geometry and colours; optionally inspect each pair and declared label once."""
    if not isinstance(layout, dict):
        raise ValueError("expected a layout object")
    if layout.get("direction", "ltr") not in ("ltr", "rtl"):
        raise ValueError("direction must be ltr or rtl")
    if "viewport" in layout:
        view = layout["viewport"]
        if not isinstance(view, dict):
            raise ValueError("viewport must be an object")
        for key in ("w", "h"):
            number(view.get(key), f"viewport.{key}", positive=True)
    items = records(layout, "items", ("caps", "large", "interactive"))
    for i, item in enumerate(items):
        where = f"items[{i}]"
        if "label_bounds" in item:
            alignment = label_alignment(item, where=where)
            if inspect_label is not None:
                inspect_label(i, item, alignment)
        else:
            _rect_fields(item, where)
        for key in ("rank", "order"):
            if key in item:
                number(item[key], f"{where}.{key}")
        floor = contrast_floor(item, i)
        ratio = item_contrast(item)
        if "group" in item and not nonblank(item["group"]):
            raise ValueError(f"items[{i}].group must be a non-blank string")
        if "text_px" not in item and item.get("caps"):
            raise ValueError(f"items[{i}] needs text_px for caps")
        if inspect_item is not None:
            inspect_item(i, item, floor, ratio)
    edges = array(layout, "edges")
    if edges:
        ids = {it["id"] for it in items if "id" in it}
        for i, edge in enumerate(edges):
            if not (isinstance(edge, list) and len(edge) == 2 and edge[0] != edge[1]
                    and all(isinstance(end, str) and end in ids for end in edge)):
                raise ValueError(f"edges[{i}] must name two distinct items")


class Box(NamedTuple):
    left: int | Fraction
    top: int | Fraction
    right: int | Fraction
    bottom: int | Fraction

    @classmethod
    def from_rect(cls, x, y, w, h):
        x, y = exact(x), exact(y)
        return cls(x, y, x + exact(w), y + exact(h))

    @classmethod
    def from_item(cls, item):
        return cls.from_rect(item["x"], item["y"], item["w"], item["h"])

    def contains(self, other):
        return (self.left <= other.left and self.top <= other.top
                and self.right >= other.right and self.bottom >= other.bottom)

    def gaps(self, other):
        return (max(other.left - self.right, self.left - other.right, 0),
                max(other.top - self.bottom, self.top - other.bottom, 0))


def label_offsets(control, label, size):
    """Exact signed gaps and offset; positive offset is above, as for type-optical-centre."""
    top, bottom = label.top - control.top, control.bottom - label.bottom
    return top, bottom, Fraction(bottom - top, 2), max(1, Fraction(size, 8))


def _label_px(value, where):
    if abs(value) > sys.float_info.max:
        raise ValueError(f"{where} distance must be finite")
    if value.denominator == 1:
        return value.numerator
    shown = float(value)
    if not shown:
        raise ValueError(f"{where} distance is too small to represent")
    return shown


def label_alignment(item, *, where="item"):
    """Inspect an explicitly supplied single-line label rectangle, not inferred glyph ink."""
    bounds = item.get("label_bounds")
    if not isinstance(bounds, dict) or bounds.keys() != {"x", "y", "w", "h"}:
        raise ValueError(f"{where}.label_bounds requires exactly x, y, w and h")
    _rect_fields(item, where)
    _rect_fields(bounds, f"{where}.label_bounds")
    size = number(item.get("text_px", bounds["h"]), f"{where}.text_px", positive=True)
    control, label = Box.from_item(item), Box.from_item(bounds)
    if max(control.right, control.bottom, label.right, label.bottom) > sys.float_info.max:
        raise ValueError(f"{where} control and label_bounds edges must be finite")

    top, bottom, offset, tolerance = label_offsets(control, label, exact(size))
    contained = control.contains(label)
    displaced = abs(offset) > tolerance
    status = "review" if displaced or not contained else "within"
    offset_px, tolerance_px = _label_px(offset, where), _label_px(tolerance, where)
    actual = f"label centre offset {offset_px:+} CSS px (positive above)"
    if displaced:
        actual += ", too high" if offset > 0 else ", too low"
    if not contained:
        actual += "; label extends outside control (check clipping)"
    return dict(rule="type-optical-centre", grade="heuristic", status=status, contained=contained,
                top_gap_px=_label_px(top, where), bottom_gap_px=_label_px(bottom, where),
                offset_px=offset_px, tolerance_px=tolerance_px, actual=actual,
                expected=f"label inside control and vertical centre offset within ±{tolerance_px} CSS px")


def gap(a, b):
    """Edge-to-edge distance in CSS px; compare squared distances before rounding."""
    return math.hypot(*Box.from_item(a).gaps(Box.from_item(b)))


def _wilson_text(hits, total):
    """Keep each bound distinct from the other and from any endpoint it excludes."""
    lo, hi = wilson(hits, total)
    gap = hi - lo
    if 0 < hits < total:
        gap = min(gap, lo, 1 - hi)
    places = max(2, math.ceil(-math.log10(gap)))
    return f"Wilson 95% interval {lo:.{places}f}-{hi:.{places}f}"


_EVENT_KINDS = ("command", "frame", "input")


def event_series(layout, profile, command_misses, *, kinds=None, expected_ids=None):
    """Count once per event. A kind without a usable budget has a total but no hit count."""
    ids = defaultdict(set)
    frame_ms = None
    hits, totals = Counter(), Counter()
    failed = unfinished = 0
    for i, event in enumerate(array(layout, "events")):
        if (not isinstance(event, dict) or event.get("kind") not in _EVENT_KINDS
                or not event.keys() <= {"id", "kind", "ms", "outcome"}):
            raise ValueError(f"events[{i}] needs kind (command, frame or input), ms, optional id and outcome only for commands")
        kind = event["kind"]
        if kind == "command":
            outcome = event.get("outcome")
            if outcome not in ("completed", "failed", "unfinished"):
                raise ValueError(f"events[{i}].outcome must be completed, failed or unfinished")
        elif "outcome" in event:
            raise ValueError(f"events[{i}].outcome is only valid for commands")
        if expected_ids is not None or "id" in event:
            name = event.get("id")
            if not nonblank(name) or name in ids[kind]:
                raise ValueError(f"events[{i}].id must be nonblank and unique within {kind}")
            ids[kind].add(name)
        ms = milliseconds(event, "ms", f"events[{i}]")
        if kinds is not None and kind not in kinds:
            continue
        if kind == "frame":
            if kind not in totals:
                hz = profile_number(profile, "display.refresh_hz")
                if hz is not None:
                    frame_ms = number(1000 / hz, "frame period", positive=True)
            if frame_ms is not None:
                hits[kind] += ms <= frame_ms
        elif kind == "input":
            hits[kind] += ms < LIMITS["lag_ms"]
        else:
            hits[kind] += outcome == "completed" and ms <= LIMITS["command_ms"]
            failed += outcome == "failed"
            unfinished += outcome == "unfinished"
        totals[kind] += 1
    if expected_ids is not None:
        for kind, observed in ids.items():
            if observed != set(expected_ids.get(kind, ())):
                raise ValueError(f"{kind} events do not match the approved IDs")
    if command_misses is not None and "command" in totals:
        late = totals["command"] - hits["command"] - failed - unfinished
        command_misses.update(late=late, failed=failed, unfinished=unfinished)
    counts = None
    if totals and (not kinds or kinds <= totals.keys()) and totals.keys() == hits.keys():
        counts = hits.total(), totals.total()
    return counts, hits, totals


def command_summary(misses):
    return (f"command misses: late completions {misses['late']}, failed {misses['failed']}, "
            f"unfinished {misses['unfinished']}")


def feedback(layout, profile):
    misses = {}
    counts, hits, totals = event_series(layout, profile, misses)
    if not totals:
        return None, "needs logged events"
    summary = f"; {command_summary(misses)}" if misses else ""
    if counts is not None and len(totals) == 1:
        kind = next(iter(totals))
        passed, total = counts
        return passed / total, (f"{passed} of {total} {kind} events on time; "
                                f"{_wilson_text(passed, total)}{summary}")

    details = []
    for kind in _EVENT_KINDS:
        if kind not in totals:
            details.append(f"{kind}: n/a")
        elif kind not in hits:
            details.append(f"{kind}: n/a ({totals[kind]} logged; needs display.refresh_hz)")
        else:
            details.append(f"{kind}: {hits[kind]}/{totals[kind]}")
    breakdown = "; ".join(details) + summary
    if counts is None:
        return None, f"events on time by kind: {breakdown}"
    passed, total = counts
    return passed / total, f"{passed} of {total} events on time ({breakdown})"


def _undo_field(before, after, concurrent):
    """The atomic endpoint rule only. It cannot establish write independence."""
    if same_state(before, after):
        return concurrent,
    if same_state(after, concurrent):
        return before,
    return None
