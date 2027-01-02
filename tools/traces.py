"""Bind planned samples to their observations using only registered projection checks."""
from itertools import pairwise

from lean_emit import _bool, _rat, _rational, _term, example, id_term
from policy import LIMITS
from primitives import array, names, nonblank, record, require


# These models compare complete, already eligible inventories. Other rules
# deliberately project a subset, e.g. a filtered selection or a safe draft.
KEEP_ALL = {"time-motion", "space-soft-keyboard", "state-no-focus-stealing"}
VISIBLE_ALL = {
    "type-spacing-override", "type-qualified-names", "type-error-wrap", "type-scripts",
    "color-not-alone", "color-forced-colors", "space-device-orientation",
    "shape-identity-cue", "depth-effects", "state-consistency", "state-label-in-name",
    "state-accelerators", "state-contextual-help", "state-input-normalization",
}

# Only fixed count limits constrain the approved interval. Prose line length
# depends on the available space, unlike a default one-line pill. A flat design
# allows no drawn depth; a dense one sets a floor, not a ceiling.
COUNT_BOUNDS = {
    "type-card-tiers": (0, LIMITS["card_tiers"]),
    "type-measure": (0, None),
    "type-pill-labels": (1, 1),
    "color-accent-budget": (0, LIMITS["accent_limit"]),
    "shape-single-divider": (0, 1),
    "depth-flat-claim": (0, 0),
    "space-dense-claim": (LIMITS["dense_things"], None),
}
UNSIGNED_RANGES = {"type-tabular-numerals", "shape-radius-stroke"}


# ------------------------------------------------------------------ timing
def _flashing(plan, observed):
    record(plan, "flash plan", "", "start_s")
    record(observed, "flash window", "", "start_s end_s general red peak_union_sr")
    start = _rational(plan["start_s"])
    require(start >= 0 and _rational(observed["start_s"]) == start and _rational(observed["end_s"]) == start + 1,
            "expected the approved rolling one-second window from a nonnegative start_s")
    general, red = observed["general"], observed["red"]
    require(type(general) is int and general >= 0 and type(red) is int and red >= 0,
            "general and red must be nonnegative integer flash counts")
    peak = _rational(observed["peak_union_sr"])
    require(peak >= 0, "peak_union_sr must not be negative")

    count, area = LIMITS["flash_count"], _rational(LIMITS["flash_area_sr"])
    term = (f"(sampleRangeOK 0 {_rat(count)} [{_rat(general)}, {_rat(red)}] || "
            f"sampleRangeOK 0 {_rat(area)} [{_rat(peak)}])")
    return term, (general <= count and red <= count) or peak <= area


def _limits(plan, observed):
    record(plan, "extension plan", "simple_action")
    record(observed, "extension trial", "simple_action", "extensions")
    require(observed["simple_action"] == plan["simple_action"], "expected the approved simple_action")
    rows = array(observed, "extensions")
    needed, seconds = LIMITS["extensions"], _rational(LIMITS["extend_s"])
    floor = _rat(seconds)
    passed = len(rows) >= needed
    checks = []
    for i, row in enumerate(rows):
        require(isinstance(row, list) and len(row) == 4 and type(row[3]) is bool,
                f"extensions[{i}]: expected [expiry_s, usable_from_s, usable_until_s, extended boolean]")
        expiry, start, stop = _rational(row[0]), _rational(row[1]), _rational(row[2])
        require(0 <= start <= stop <= expiry,
                f"extensions[{i}]: usable interval must lie between warning (0) and expiry")
        # A later refusal cannot undo ten extensions, nor can later successes replace a shortfall.
        if i < needed:
            extended = row[3]
            passed &= extended and stop - start >= seconds
            checks.append(f"({_bool(extended)} && sampleRangeOK 0 ({_rat(stop)} - {_rat(start)}) [{floor}])")
    return f"(List.count true [{', '.join(checks)}] == {_rat(needed)})", passed


TIMING_CHECKS = {"time-flashing": _flashing, "time-limits": _limits}


# -------------------------------------------------------------------- sets
def _group(row, key):
    # Some groups can be empty, but repeated IDs must never disappear into a set.
    return set() if row[key] == [] else names(row[key], key)


def _projection(plan, observed):
    record(plan, "plan", "", "source hidden")
    record(observed, "observation", "", "visible")
    source = names(plan["source"], "source")
    hidden = _group(plan, "hidden")
    require(hidden <= source, "hidden must be a subset of source")
    passed = _group(observed, "visible") == source - hidden
    return id_term("projectionOK", plan["source"], plan["hidden"], observed["visible"]), passed


def _order(plan, observed):
    record(plan, "plan", "", "before")
    record(observed, "observation", "", "after")
    before = names(plan["before"], "before")
    require(len(before) >= 2, "before needs at least two IDs")
    after = _group(observed, "after")
    shared = [x for x in plan["before"] if x in after]
    passed = len(shared) >= 2 and shared == [x for x in observed["after"] if x in before]
    return id_term("sharedOrderOK", plan["before"], observed["after"]), passed


def help_pairs(plan, observed):
    """Compare each repeated mechanism with every other shared item, once per pair."""
    record(plan, "help plan", "", "before help")
    record(observed, "help observation", "", "after")
    help_ids = names(plan["help"], "help")
    require(help_ids < names(plan["before"], "before"),
            "before must include every help ID and other content")
    after = _group(observed, "after")
    require(help_ids <= after, "after must include every planned repeated help ID")
    before_pos = {k: i for i, k in enumerate(plan["before"]) if k in after}
    require(len(before_pos) > len(help_ids), "need shared content other than the help mechanisms")
    after_pos = {k: i for i, k in enumerate(observed["after"]) if k in before_pos}

    # The reference positions are stable anonymous IDs across all pairs in this sample.
    for mechanism in plan["help"]:
        i = before_pos[mechanism]
        for other, j in before_pos.items():
            if other in help_ids and j <= i:
                continue
            prior = [i, j] if i < j else [j, i]
            current = [i, j] if after_pos[mechanism] < after_pos[other] else [j, i]
            yield f"sharedOrderOK {prior} {current}", prior == current


def _partition(plan, observed):
    fields = "success skipped failed retry"
    record(plan, "plan", "", "affected")
    record(observed, "observation", "", fields)
    affected = names(plan["affected"], "affected")
    success, skipped, failed, retry = (_group(observed, key) for key in fields.split())
    passed = (len(affected) == len(success) + len(skipped) + len(failed)
              and affected == success | skipped | failed and retry <= failed)
    return id_term("bulkPartitionOK", plan["affected"], *(observed[k] for k in fields.split())), passed


def _preserve(plan, observed):
    record(plan, "plan", "", "before keep omit")
    record(observed, "observation", "", "after")
    before, after = plan["before"], observed["after"]
    for label, entries in (("before", before), ("after", after)):
        require(isinstance(entries, dict) and all(nonblank(k) and nonblank(v) for k, v in entries.items()),
                f"{label} must map nonblank keys to nonblank values")
    keep, omit = _group(plan, "keep"), _group(plan, "omit")
    require(before and keep.isdisjoint(omit) and keep | omit == before.keys(),
            "keep and omit must partition the nonempty before map")
    passed = keep == after.keys() and all(before[k] == after[k] for k in keep)
    return id_term("preservationOK", before, plan["keep"], plan["omit"], after), passed


SET_CHECKS = {
    "projection": ("projection_exact", _projection),
    "order": ("shared_order_exact", _order),
    "partition": ("bulk_partition_exact", _partition),
    "preserve": ("preservation_exact", _preserve),
}


# ------------------------------------------------------------------- steps
def _series(row, key):
    items = array(row, key)
    require(items, f"{key} must not be empty")
    return items


def _transition(plan, observed):
    record(plan, "transition plan", "", "start end edges events")
    record(observed, "transition observation", "", "steps")
    ids = {}

    def ordinal(name):
        require(nonblank(name), "state and event IDs must be nonblank strings")
        return ids.setdefault(name, len(ids))

    def triples(row, key):
        result = []
        for edge in _series(row, key):
            require(isinstance(edge, list) and len(edge) == 3, f"{key} requires [from, event, to] triples")
            result.append(tuple(map(ordinal, edge)))
        return result

    state, end = ordinal(plan["start"]), ordinal(plan["end"])
    edges = triples(plan, "edges")
    events = list(map(ordinal, _series(plan, "events")))
    steps = triples(observed, "steps")
    term = f"traceStepsOK {edges} {state} {end} {events} {steps}"
    if len(events) != len(steps):
        return term, False
    allowed = set(edges)
    for event, step in zip(events, steps):
        if step[0] != state or step[1] != event or step not in allowed:
            return term, False
        state = step[2]
    return term, state == end


def _edit(plan, observed):
    record(plan, "edit plan", "", "text boundaries start stop")
    record(observed, "edit observation", "", "result")
    text, result = plan["text"], observed["result"]
    require(isinstance(text, str) and isinstance(result, str), "text and result must be strings")
    bounds = _series(plan, "boundaries")
    require(all(type(i) is int for i in bounds) and bounds[0] == 0 and bounds[-1] == len(text)
            and all(a < b for a, b in pairwise(bounds)),
            "boundaries must increase strictly from zero to the code-point count")
    start, stop = plan["start"], plan["stop"]
    require(type(start) is int and type(stop) is int and (start, stop) in pairwise(bounds),
            "start and stop must be consecutive cluster boundaries")

    # Preserve code-point equality, including whitespace, without exporting the text.
    ids = {}

    def points(s):
        return [ids.setdefault(c, len(ids)) for c in s]

    term = f"clusterEditOK {points(text)} {bounds} {start} {stop} {points(result)}"
    return term, result == text[:start] + text[stop:]


def _rationals(row, key):
    return list(map(_rational, _series(row, key)))


def _list_term(values):
    return "[" + ", ".join(map(_rat, values)) + "]"


def _range(plan, observed, *, rule=None):
    record(plan, "range plan", "", "min max")
    record(observed, "range observation", "", "values")
    lo, hi = _rational(plan["min"]), _rational(plan["max"])
    require(lo <= hi, "min must not exceed max")
    values = _rationals(observed, "values")
    if rule in COUNT_BOUNDS:
        minimum, maximum = COUNT_BOUNDS[rule]
        require(lo.denominator == hi.denominator == 1 and lo >= minimum and (maximum is None or hi <= maximum),
                "count bounds must be whole and within the rule's limits")
        require(all(x.denominator == 1 and x >= 0 for x in values), "counts must be nonnegative whole numbers")
    elif rule in UNSIGNED_RANGES:
        require(lo >= 0 and all(x >= 0 for x in values), "spreads and absolute deviations must be nonnegative")
    return f"{_term('sampleRangeOK', lo, hi)} {_list_term(values)}", all(lo <= x <= hi for x in values)


def _scale(plan, observed):
    record(plan, "scale plan", "", "source factor")
    record(observed, "scale observation", "", "marks")
    factor = _rational(plan["factor"])
    require(factor > 0, "factor must be positive")
    source, marks = _rationals(plan, "source"), _rationals(observed, "marks")
    term = f"scaleOK {_rat(factor)} {_list_term(source)} {_list_term(marks)}"
    return term, len(source) == len(marks) and all(x * factor == y for x, y in zip(source, marks))


STEP_CHECKS = {
    "transition": ("trace_steps_sound", _transition),
    "edit": ("cluster_edit_exact", _edit),
    "range": ("sample_range_exact", _range),
    "scale": ("scale_exact", _scale),
}


# ---------------------------------------------------------------- dispatch
CHECKS = SET_CHECKS | STEP_CHECKS
THEOREMS = {via: proof for via, (proof, _) in CHECKS.items()}


def _comparisons(rid, via, plan, observed):
    """Bind the rule's prerequisites before using its general Lean predicate."""
    if rid in TIMING_CHECKS:
        require(via == "range", "safety timing traces require the range model")
        yield TIMING_CHECKS[rid](plan, observed)
    elif rid == "state-consistent-help":
        require(via == "order", "consistent help requires the order model")
        yield from help_pairs(plan, observed)
    elif rid in COUNT_BOUNDS or rid in UNSIGNED_RANGES:
        require(via == "range", "this quantity requires the range model")
        yield CHECKS[via][1](plan, observed, rule=rid)
    else:
        if rid in KEEP_ALL:
            require(via == "preserve" and plan.get("omit") == [],
                    "preserve every reference key; omit must be empty")
        if rid in VISIBLE_ALL:
            require(via == "projection" and plan.get("hidden") == [],
                    "project the entire eligible inventory; hidden must be empty")
        yield CHECKS[via][1](plan, observed)


def check_detailed(rid, via, plan, observed, certificates):
    """A shortfall is a checked negative result with failing sample IDs; malformed rows are input errors."""
    if not nonblank(rid) or not nonblank(via) or via not in CHECKS:
        raise ValueError(f"{rid!r}: unsupported trace kind {via!r}")
    if not isinstance(plan, dict) or not plan or not all(map(nonblank, plan)):
        raise ValueError(f"{rid}: expected a nonempty trace plan keyed by nonblank sample IDs")
    if not isinstance(observed, dict) or observed.keys() != plan.keys():
        raise ValueError(f"{rid}: observed sample IDs must match the plan exactly")

    examples = [] if certificates is not None else None
    failed_samples = []
    for sample, expected in plan.items():
        actual = observed[sample]
        try:
            if not isinstance(expected, dict) or not isinstance(actual, dict):
                raise ValueError("expected plan and observation objects")
            # Check every pair and sample, even after a miss. Commit examples only on valid input.
            sample_ok = True
            for term, passed in _comparisons(rid, via, expected, actual):
                sample_ok &= bool(passed)
                if examples is not None:
                    examples.append(example(term, passed))
            if not sample_ok:
                failed_samples.append(sample)
        except (ArithmeticError, LookupError, TypeError, ValueError) as exc:
            raise ValueError(f"{rid} sample {sample!r}: {exc}") from exc
    if examples is not None:
        certificates.extend(examples)
    return not failed_samples, failed_samples


def check(rid, via, plan, observed, certificates):
    """A shortfall is a checked negative result; malformed or missing rows are input errors."""
    return check_detailed(rid, via, plan, observed, certificates)[0]
