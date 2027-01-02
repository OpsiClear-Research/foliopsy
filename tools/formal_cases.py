"""Finite Python/Lean agreement checks, not proofs of Python, perception or submitted evidence."""
from fractions import Fraction
from itertools import chain, combinations, pairwise, product
from math import comb, nextafter

from primitives import _MISSING, nonblank as text, px_deg
import profile_checks
import calculus
import formal_graph
import graphcheck
import measure
import policy
import traces
from decisions import _CONTEXT, _STYLES, context_from, look_of, select
from lean_emit import _bool, _examples, _rat, _rational, _term, example


# Bind the model to adopted rules, not to an arbitrary catalog of the same size.
_BINDINGS = {
    "space-grid": ("should", "auto", None),
    "space-no-overlap": ("must", "auto", None),
    "type-box-height": ("must", "auto", None),
    "color-contrast": ("must", "auto", None),
    "shape-anchor-inset": ("should", "auto", "graph"),
    "state-undo-over-confirm": ("must", "review", None),
    "time-command-speed": ("should", "auto", None),
    "state-keyboard": ("must", "review", None),
    "state-focus-visible": ("must", "visual", None),
    "type-stem-floor": ("must", "auto", None),
    "space-soft-keyboard": ("must", "visual", None),
    "space-zones": ("should", "review", "platform:desktop"),
    "type-families": ("should", "review", "style:utility"),
    "type-mono-scale": ("should", "auto", "style:utility"),
    "type-role-count": ("should", "review", "style:utility"),
    "type-card-tiers": ("should", "review", "style:utility"),
    "color-accent-budget": ("should", "visual", "style:utility"),
    "color-glass-backdrops": ("must", "visual", "look:glass"),
    "color-one-hue": ("should", "auto", "look:monochrome"),
    "color-dark-paint": ("should", "visual", "look:dark"),
    "shape-soft-edges": ("must", "visual", "look:soft"),
    "space-minimal-account": ("should", "review", "look:minimal"),
    "depth-flat-claim": ("should", "auto", "look:flat"),
    "space-column-claim": ("should", "auto", "look:grid"),
    "space-dense-claim": ("should", "auto", "look:dense"),
}


def _partition(rules, decisions):
    ids = sorted(rid for rid, rule in rules.items() if profile_checks.adopted(rule))
    if not ids or not decisions:
        raise ValueError("expected a nonempty catalog and decision partition")
    keys = {rid: n for n, rid in enumerate(ids)}
    owned = []
    for row in decisions:
        refs = row.get("rules") if isinstance(row, dict) else None
        if not isinstance(refs, list) or not refs:
            raise ValueError("expected a nonempty list of adopted decision rules")
        if len(owned) + len(refs) > len(ids):
            raise ValueError("more decision references than adopted rules")
        for rid in refs:
            if not text(rid) or rid not in keys:
                raise ValueError("unknown or unadopted decision rule")
            owned.append(keys[rid])
    # The graph loader requires a partition. Independently check all references
    # in Lean, before the selector dictionary can hide duplicate owners.
    owned.sort()
    yield f"partitionOK {list(keys.values())} {owned}", "true"


def _selection(rules, decisions):
    def scopes(rows):
        return {rid: d.get("when") for d in rows for rid in d["rules"]}

    owners = scopes(decisions)
    for rid, binding in _BINDINGS.items():
        rule = rules.get(rid, {})
        if (not profile_checks.adopted(rule) or rid not in owners
                or (rule.get("level"), rule.get("check"), owners[rid]) != binding):
            raise ValueError(f"{rid}: expected adopted (level, check, scope) {binding}")

    # Only the closed selector vocabulary supplies Lean literals, never authored text.
    platforms = _CONTEXT["platform"]
    terms = {None: ".universal"}
    for field, names in (("platform", platforms), ("style", _STYLES)):
        for name in names:
            terms[f"{field}:{name}"] = f'(.{field} "{name}")'
    base = dict(platform=platforms[0], product="reader", density="regular", audience="general",
                input=["keyboard"], theme="light")

    def rows(**changes):
        context = context_from({"context": base | changes}, decisions)
        selected = select(context, decisions)
        if scopes(selected) != owners:
            raise ValueError("selection changed the rule partition or selectors")
        if any(row["status"] not in ("active", "conditional", "outside") for row in selected):
            raise ValueError("unmodeled selection status")
        return context, selected

    for platform, style in product(platforms, (None, *_STYLES)):
        _, selected = rows(platform=platform, **({} if style is None else {"style": style}))
        option = "none" if style is None else f'(some "{style}")'
        for row in selected:
            when = row.get("when")
            # Feature and input selectors aren't modeled. Looks get their own cases below.
            if look_of(when) or when is not None and ":" not in when:
                continue
            if when not in terms:
                raise ValueError("unmodeled platform/style selection")
            yield f'selectScope {terms[when]} "{platform}" {option} []', "." + row["status"]

    # The loader keeps look names to lowercase letters, so they are safe as Lean literals.
    looks = {name: row.get("set_by") for row in decisions if (name := look_of(row.get("when")))}
    claims = [name for name, switch in looks.items() if not switch]
    switches = [dict([switch.split(":")]) for switch in looks.values() if switch]
    for changes in ({}, {"look": claims}, *({"look": [name]} for name in claims), *switches):
        context, selected = rows(**changes)
        found = {look_of(row.get("when")): row["status"] for row in selected}
        listed = ", ".join(f'"{name}"' for name in context["look"])
        yield (f'[{", ".join(f"Scope.look {chr(34)}{name}{chr(34)}" for name in looks)}].map '
               f'(selectScope · "{platforms[0]}" none [{listed}])',
               f'[{", ".join("." + found[name] for name in looks)}]')


def _brief_policy(rules):
    for rid in ("space-grid", "shape-anchor-inset"):
        level = rules[rid]["level"]
        for status, issue in (("FAIL", True), ("UNKNOWN", True), ("PASS", False), ("REVIEW", False)):
            yield f"blocksBrief .{level} {_bool(issue)}", _bool(policy.blocks_brief(level, status))


def _grid(unit, scale):
    # Isolate device integrality from token alignment. For fractional units,
    # absorb the unit denominator into the reduced scale passed to onGrid.
    step, scale = _rational(unit), _rational(scale)
    factor = _rational(scale / step.denominator)
    ok = profile_checks.whole_device_step(step, scale)
    return f"onGrid {step.numerator} {factor.numerator} {factor.denominator}", _bool(ok)


def _band(fg, lo, hi):
    # Closest background, including an interior match. Preserve the exact
    # binary luminances returned by policy, not their displayed precision.
    nearest = min(hi, max(lo, fg))
    ok = (0 <= fg <= 1 and 0 <= lo <= hi <= 1
          and policy.luminance_ratio(fg, nearest) >= policy.LIMITS["text_ratio"])
    return _term("contrastBand", Fraction(fg), Fraction(lo), Fraction(hi)), _bool(ok)


def _inside(width, height, rect):
    width, height = _rational(width), _rational(height)
    rect = tuple(map(_rational, rect))
    ok = measure.Box(0, 0, width, height).contains(measure.Box.from_rect(*rect))
    return _term("insideBox", width, height, *rect), _bool(ok)


def _overlap(peer_id, boxes):
    intersections = excluded = 0
    for a, b in combinations(boxes, 2):
        if a.right <= b.left or b.right <= a.left or a.bottom <= b.top or b.bottom <= a.top:
            continue
        if a != b and (a.contains(b) or b.contains(a)):
            excluded += 1
        else:
            intersections += 1
    eligible = comb(len(boxes), 2) - excluded
    result = (f"{intersections}/{eligible} non-contained box pairs overlap" if eligible else
              "overlap unavailable (no non-contained box pairs)")
    return dict(rule="space-no-overlap", peer_id=peer_id, eligible_pairs=eligible, excluded_pairs=excluded,
                intersections=intersections if eligible else None, fraction=intersections / eligible if eligible else None,
                detail=f"{peer_id!r}: {result}; nested pairs excluded: {excluded}.")


def _peers(a, b):
    a, b = tuple(map(_rational, a)), tuple(map(_rational, b))
    result = _overlap("pair", (measure.Box.from_rect(*a), measure.Box.from_rect(*b)))
    if result["intersections"] is not None:  # Nested pairs are excluded, not disjoint.
        yield _term("peerOverlap", *a, *b), _bool(result["intersections"])


def _profile(profile):
    unit = profile_checks.need(profile, "grid.unit")
    for scale in profile_checks.grid_factors(profile):
        yield _grid(unit, scale)

    for theme in ("dark", "light"):
        palette = profile_checks.palette(profile, theme)
        fg = policy.luminance(palette["ink"])
        for surface in palette["surfaces"].values():
            bg = policy.luminance(surface)
            yield _band(fg, bg, bg)  # Discrete surfaces do not declare a gradient.

    # Probe the exact minimum and the box obtained by omitting descent.
    # Neither establishes actual glyph clearance or assigns a face to a role.
    lo = _rational(profile_checks.need(profile, "spacing.inner_pad", profile_checks.interval)[0])
    sizes = sorted({_rational(role["size"]) for _, role in profile_checks.type_roles(profile)})
    for family in ("sans", "mono"):
        face = profile_checks.need(profile, f"fonts.{family}", profile_checks.mapping)
        if family == "mono" and "ascent" not in face and "descent" not in face:
            continue  # A mono x-height alone cannot supply a line box.
        ascent, descent = (_rational(profile_checks.need(face, key)) for key in ("ascent", "descent"))
        for size in sizes:
            short = size * ascent + 2 * lo
            yield _term("fitsLine", size, ascent, descent, lo, short + size * descent), "true"
            yield _term("fitsLine", size, ascent, descent, lo, short), "false"

    # A single grid square: coincident, touching, crossing and nested.
    step = _rational(unit)
    square = (0, 0, step, step)
    for rect in (square, (step, 0, step, step), (step / 2, 0, step, step), (0, 0, step / 2, step / 2)):
        yield _inside(step, step, rect)
        yield from _peers(square, rect)


def _quantities():
    # Dyadic sample shares are exact in Python. No observations is not a zero score.
    on_time = dict(kind="command", outcome="completed", ms=policy.LIMITS["command_ms"])
    misses = (dict(on_time, ms=on_time["ms"] + 1), dict(on_time, outcome="failed", ms=50),
              dict(on_time, outcome="unfinished"))
    for total in (0, 1, 2, 4):
        for hits in range(total + 1):
            events = [on_time if i < hits else misses[(i - hits) % len(misses)] for i in range(total)]
            score, _ = measure.feedback({"events": events}, {})
            value = "none"
            if score is not None:
                n, d = score.as_integer_ratio()
                value = f"some ({n} / {d})"
            yield f"share {hits} {total}", value

    # Normalized luminances only. The last pairs straddle and include 4.5:1.
    for a, b, d in ((0, 1, 1), (1, 1, 1), (0, 179, 1024), (0, 180, 1024),
                    (187, 1024, 1024), (188, 1024, 1024), (3999, 500, 10000),
                    (4000, 500, 10000), (4001, 500, 10000), (500, 4000, 10000)):
        ok = policy.luminance_ratio(a / d, b / d) >= policy.LIMITS["text_ratio"]
        yield f"contrastAA ({a} / {d}) ({b} / {d})", _bool(ok)

    # Both endpoints pass for 23/128, but the continuous band contains the ink.
    for fg, lo, hi in ((0, 1/4, 1), (1, 0, 1/8), (23/128, 0, 1), (0, 1, 0),
                       (-1, 0, 1), (1, -1, 0), (0, 1, 2)):
        yield _band(fg, lo, hi)

    for unit, scale in chain(product((1, 2, 4), (1, 1.5, 1.25)), ((0.8, 1.25), (1.2, 1.6666666666666667))):
        yield _grid(unit, scale)


def _undo():
    # The theorem covers atomic endpoints, not approval, history or resolution.
    states = (_MISSING, None, 1)
    for b, a, c in product(range(len(states)), repeat=3):
        choice = measure._undo_field(states[b], states[a], states[c])
        result = "none" if choice is None else f"some {states.index(choice[0])}"
        yield f"undoField ({b} : Nat) {a} {c}", result


def _time_limits(rules):
    plan = {"trial": {"simple_action": "stay"}}
    via = rules["time-limits"]["model"]["via"]
    needed, expiry = policy.LIMITS["extensions"], policy.LIMITS["extend_s"] + 1
    ready = [expiry, 1, expiry, True]
    # A one-step delay in availability costs usable time; a later success cannot replace it.
    short = [expiry, nextafter(1, expiry), expiry, True]
    for tail, expected in (([ready], True), ([short, ready], False)):
        observed = {"trial": dict(plan["trial"], extensions=[ready] * (needed - 1) + tail)}
        certificates = []
        if traces.check("time-limits", via, plan, observed, certificates) is not expected:
            raise ValueError(f"time-limits: expected extension sequence result {expected}")
        certificate, = certificates
        yield certificate


def _move_examples():
    """Exercise the release projection even when no editor trace was supplied."""
    def snapshot(x):
        def node(parent, box, collapsed=False):
            return dict(parent=parent, box=box, collapsed=collapsed, ports=[])

        return dict(nodes=dict(panel=node(None, [0, 0, x + 4, 4]),
                               group=node("panel", [x, 0, 4, 4]),
                               fold=node("group", [x + 1, 1, 2, 2], True),
                               leaf=node("fold", [x + 1, 1, 1, 1]),
                               peer=node(None, [8, 0, 1, 1])), edges={})

    step = dict(id="drag", kind="move", selection=["group", "fold"], delta=[2, 0])
    row = dict(id="drag", ms=1, before=snapshot(0), after=snapshot(2))
    graphcheck.validate(step)
    certificates = []
    graphcheck.verify(step, row, issued=None, certificates=certificates)
    accepted, = certificates
    yield accepted

    old = graphcheck._Graph(row["before"])
    selected = set(step["selection"])
    moved = old.expand(selected)

    def rejected():
        new = graphcheck._Graph(row["after"])
        return example(formal_graph._move_term(old, new, selected, moved, step["delta"], {"panel"}), False)

    row["after"]["nodes"]["peer"]["box"][0] += 1
    yield rejected()
    del row["after"]["nodes"]["peer"]
    yield rejected()


def _calculi():
    names = {"PASS": ".pass", "UNKNOWN": ".unknown", "FAIL": ".fail", "CONFLICT": ".conflict"}
    for a in calculus.TRUTHS:
        for b in calculus.TRUTHS:
            yield f"truthAnd {names[a]} {names[b]}", names[calculus.truth_and(a, b)]
            yield f"truthCombine {names[a]} {names[b]}", names[calculus.truth_combine(a, b)]
        for masked in (False, True):
            yield f"truthMask {names[a]} {_bool(masked)}", names[calculus.truth_mask(a, masked)]
    yield "aggregateTruth []", ".unknown"
    yield "aggregateTruth [.pass, .unknown]", ".unknown"
    yield "aggregateTruth [.pass, .fail, .unknown]", ".fail"
    yield "pessimisticBound 0 0", "0"
    yield "pessimisticBound 3 4", "3 / 4"
    yield "pessimisticBound 4 4", "1"
    yield "isHittingSet [[0, 1], [0], [1]] [0] [0, 1]", "true"
    yield "isMinimalHittingSet [[0, 1], [0], [1]] [0] [0, 1]", "true"
    yield "isMinimalHittingSet [[0, 1], [0], [1]] [0, 1] [0, 1]", "false"
    yield "mechanismConsistent [0, 1] [2]", "true"
    yield "mechanismConsistent [0, 1] [1, 2]", "false"
    yield "compromisedDownstream [(0, 1), (1, 2)] [0] 1", "true"
    yield "compromisedDownstream [(0, 1), (1, 2)] [2] 1", "false"
    yield "mechanismDisjunctConsistent [0, 1] [0, 1, 2]", "false"
    yield "mechanismDisjunctConsistent [0, 1] [0, 2]", "true"
    yield "actorRoleValid \"alice\" \"bob\"", "true"
    yield "actorRoleValid \"alice\" \"alice\"", "false"
    yield "truthAnd .pass reviewStatus", ".unknown"
    yield "truthCombine autoNoFault .unknown", ".unknown"
    yield "analogicalProbe", ".unknown"
    yield "contentAccessible 10 20 false", "false"
    yield "contentAccessible 10 20 true", "true"
    yield "contentAccessible 20 10 false", "true"
    yield "controlHasEffect false false", "false"
    yield "controlHasEffect true false", "true"
    yield "controlHasEffect false true", "true"
    yield "scrollKeyboardReachable true 0", "false"
    yield "scrollKeyboardReachable true 1", "true"
    yield "scrollKeyboardReachable false 0", "true"
    yield "pairOrderPreserved 1 2", "true"
    yield "pairOrderPreserved 2 1", "false"


def _ids(values, ids):
    return [ids.setdefault(value, len(ids)) for value in values]


def _weights(face, requested):
    def keys(field):
        table = face.get(field)
        return [(type(w), w) for w in table] if isinstance(table, dict) else []

    used = [(type(w), w) for w in requested]
    assets, stems = keys("assets"), keys("stem")
    available = set(assets)
    ok = bool(available) and available == set(stems) and available.issuperset(used)
    ids = {}
    return f"weightDomain {_ids(used, ids)} {_ids(assets, ids)} {_ids(stems, ids)}", _bool(ok)


def _profile_cases(profile):
    def numbers(values):
        return "[" + ", ".join(map(_rat, values)) + "]"

    limits = policy.LIMITS
    roles = profile_checks.need(profile, "type_roles", profile_checks.mapping)
    sans = profile_checks.need(profile, "fonts.sans", profile_checks.mapping)
    mono = profile_checks.need(profile, "fonts.mono", profile_checks.mapping)
    deg = px_deg(profile)
    for caps, metric in ((False, "x_height"), (True, "cap_height")):
        status, _ = profile_checks.size_floor(profile, caps)
        sizes = (r["size"] for name, r in roles.items() if (r.get("case") == "upper" if caps else name == "body"))
        floor = _term("angularFloor", limits["angle_deg"], Fraction(deg), sans[metric])
        yield f"{floor} {numbers(sizes)}", _bool(status == "PASS")

    lo, hi = limits["roles_min"], limits["roles_max"]
    status, _ = profile_checks.role_count(profile)
    yield f"{_term('roleCountOK', lo, hi)} {_ids(roles, {})}", _bool(status == "PASS")

    status, _ = profile_checks.stem_floor(profile)
    stems = ", ".join(f"({_rat(r['size'])}, {_rat(sans['stem'][r['weight']])})" for r in roles.values())
    stem = _term("stemFloor", limits["stem_px"], profile["display"]["dpr_min"])
    yield f"{stem} [{stems}]", _bool(status == "PASS")
    yield _weights(sans, (r["weight"] for r in roles.values()))
    yield _weights(mono, ())

    x, m = _rational(sans["x_height"]), _rational(profile_checks.need(mono, "x_height"))
    cap, ascent, descent = (_rational(profile_checks.need(sans, key)) for key in ("cap_height", "ascent", "descent"))
    factor = x / m
    offset = (cap - ascent + descent) / 2
    floors = profile_checks.zoom_floors(profile)
    slots = numbers(profile["zoom"]["slots"])
    for name, role in roles.items():
        size = _rational(role["size"])
        yield _term("inlineMono", size, x, m), _rat(size * factor)
        yield _term("capOffset", size, cap, ascent, descent), _rat(size * offset)
        slot = floors[name]
        yield f"firstAdequate {_rat(size)} {slots}", "none" if slot is None else f"some {_rat(slot)}"

    status, _ = profile_checks.polarity(profile)
    ink = Fraction(policy.luminance(profile["color"]["dark"]["ink"]))
    band = _rat(limits["ink_min"]), _rat(limits["ink_max"])
    yield f"withinBounds ({band[0]}, {band[1]}) {_rat(ink)}", _bool(status == "PASS")
    for theme in ("dark", "light"):
        surfaces = profile_checks.palette(profile, theme)["surfaces"]
        levels = (Fraction(policy.luminance(surfaces[key])) for key in profile_checks.SURFACE_LEVELS)
        for a, b in pairwise(levels):
            yield _term("axisGap", a, b), _rat(abs(a - b))

    status, _ = profile_checks.card_height(profile)
    cards = ", ".join(map(numbers, profile["card"]["anatomy"].values()))
    yield f"cardGrid {_rat(profile['grid']['unit'])} [{cards}]", _bool(status == "PASS")

    status, _ = profile_checks.z_order(profile)
    ids = {}
    required = _ids(profile_checks.Z_ORDER, ids)
    yield f"layerOrderOK {required} {_ids(profile['depth']['z_order'], ids)}", _bool(status == "PASS")

    status, _ = profile_checks.shortcuts(profile)
    keys = map(profile_checks.shortcut_key, profile["shortcuts"].values())
    yield f"distinctKeys {_ids(keys, {})}", _bool(status == "REVIEW")


def _floors(targets):
    pointer, touch = policy.LIMITS["pointer_px"], policy.LIMITS["touch_px"]
    pol = f"({_rat(pointer)}, {_rat(touch)})"
    local = pol if targets is None else (
        f"({_rat(targets.get('pointer_min', pointer))}, {_rat(targets.get('touch_min', touch))})")
    return f"{pol} {local}"


def _option(value):
    return "none" if value is None else f"(some {_rat(value)})"


def _target_cases(profile):
    targets = profile.get("targets")
    for touch in (False, True):
        minimum = policy.target_minimum(targets, touch=touch)
        yield f"targetMinimum {_floors(targets)} {_bool(touch)}", _rat(minimum)
        term = f"targetRow {_floors(targets)} {_bool(touch)}"
        for cap in (minimum, nextafter(minimum, 0)):
            yield f"{term} {_rat(cap)}", _option(minimum if minimum <= cap else None)


def cases(rules, decisions, profile):
    yield from _examples(chain(_partition(rules, decisions), _selection(rules, decisions),
                               _brief_policy(rules), _profile(profile), _target_cases(profile),
                               _profile_cases(profile), _quantities(), _undo(), _calculi()))
    yield from _move_examples()
    yield from _time_limits(rules)
