"""Closed checks of the target recommendation and one capped row, not a whole layout."""
import math

from lean_emit import _bool, _rat
from policy import LIMITS, target_minimum


def _floors(targets):
    pointer, touch = LIMITS["pointer_px"], LIMITS["touch_px"]
    policy = f"({_rat(pointer)}, {_rat(touch)})"
    # A missing local setting adds no constraint beyond the corresponding policy.
    local = policy if targets is None else (
        f"({_rat(targets.get('pointer_min', pointer))}, {_rat(targets.get('touch_min', touch))})")
    return f"{policy} {local}"


def _option(value):
    return "none" if value is None else f"(some {_rat(value)})"


def minimum_case(targets, *, touch, minimum):
    return f"targetMinimum {_floors(targets)} {_bool(touch)}", _rat(minimum)


def cases(profile):
    """Check both effective minima and the exact fit boundary of the selected profile."""
    targets = profile.get("targets")
    for touch in (False, True):
        minimum = target_minimum(targets, touch=touch)
        yield minimum_case(targets, touch=touch, minimum=minimum)
        term = f"targetRow {_floors(targets)} {_bool(touch)}"
        for cap in (minimum, math.nextafter(minimum, 0)):
            yield f"{term} {_rat(cap)}", _option(minimum if minimum <= cap else None)
