"""Score frozen field observations and gate a separate offline Chrome replay of their specimens."""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from hashlib import sha256
from html import escape
import json
from math import isclose
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from playwright.async_api import Error, async_playwright

import chrome
import field_capture
import measure
import pagecheck
import policy
from primitives import nonblank, number, parse_json


_FIELD = Path(__file__).resolve().parents[1] / "field"
_DOCUMENT = {key: probe[0] for key, probe in field_capture._DOCUMENT.items()}
_FACTS = (*_DOCUMENT, "scripts", "user_scalable", "maximum_scale")
_STYLE = ("id", "where", "fg", "bg", "px", "weight", "tag", "context")
_ELEMENTS = {
    "text": ("span", ""), "link": ("a", ' href="/"'), "button": ("button", ""),
    "disabled": ("button", " disabled"), "aria-disabled": ("button", ' aria-disabled="true"'),
    "decorative": ("span", ' aria-hidden="true"'),
}
_COUNTS = tuple(k for k in field_capture._COUNT_KEYS if k != "complete")
_STATUSES = ("FAIL", "CLEAR", "REVIEW", "UNKNOWN")
_LABELS = ("fault", "clear", "exempt", "review", "unknown")
_READING = {"method", "match", "reason", "dv", "disposition"}
_MEASURED = _READING | {"background", "foreground", "text_px", "weight", "ratio", "limit"}
_READING_FIELDS = {"none": _READING | {"nonrendered_text"}, "css": _MEASURED | {"icon_ligature"},
                   "pixel": _MEASURED | {"mode", "partial", "css_background", "samples_n", "ink_witness"}}


def _digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()


def _text_status(dv, disposition):
    # An exemption is positive evidence from a particular REVIEW, not a measured negative.
    if dv == "REVIEW" and disposition == "exempt":
        return "EXEMPT"
    if ((dv == "FAIL" and disposition == "violation") or (dv == "CLEAR" and disposition is None)
            or (dv == "REVIEW" and disposition == "unresolved")
            or (dv == "UNKNOWN" and disposition in (None, "unresolved"))):
        return dv
    raise ValueError(f"Conflicting contrast result: {dv!r}, {disposition!r}")


def _check_visit(sid, visit):
    if not isinstance(visit, dict):
        raise ValueError(f"{sid}: missing field visit")
    counts, gaps, decisions = visit.get("counts"), visit.get("gaps"), visit.get("document_dv")
    if (not isinstance(counts, dict) or type(counts.get("complete")) is not bool
            or any(type(counts.get(k)) is not int or counts[k] < 0 for k in _COUNTS)
            or counts["complete"] != (not any(counts[k] for k in ("text_unmeasured", "targets_unmeasured", "UNKNOWN")))
            or not isinstance(gaps, list) or not all(map(nonblank, gaps)) or len(set(gaps)) != len(gaps)
            or not isinstance(decisions, dict) or decisions.keys() != _DOCUMENT.keys()
            or any(v not in _STATUSES for v in decisions.values())):
        raise ValueError(f"{sid}: missing or invalid capture coverage")
    if "asset_digest" in visit or "asset_counts" in visit:
        assets = visit.get("asset_counts")
        required = {"granted", "stylesheets", "images", "sized", "failed", "unused"}
        optional = {"fonts", "redirects"}
        if (not nonblank(visit.get("asset_digest")) or not re.fullmatch("[0-9a-f]{64}", visit["asset_digest"])
                or not isinstance(assets, dict) or not required <= assets.keys() <= required | optional
                or any(type(v) is not int or v < 0 or k in optional and not v for k, v in assets.items())
                or assets.get("redirects", 0) > assets["stylesheets"]
                or assets["granted"] != sum(v for k, v in assets.items() if k != "granted")):
            raise ValueError(f"{sid}: invalid asset provenance")


def _check_reading(case, sample, reading, decision, gaps):
    if not isinstance(reading, dict) or not {"dv", "disposition"} <= decision.keys():
        raise ValueError(f"{case}: missing contrast evidence")
    status = _text_status(decision["dv"], decision["disposition"])
    method, ratio, limit = reading.get("method"), reading.get("ratio"), reading.get("limit")
    if (not nonblank(reading.get("reason")) or method not in ("none", "css", "pixel")
            or not reading.keys() <= _READING_FIELDS[method]
            or reading is not decision and ("dv" in reading or "disposition" in reading)):
        raise ValueError(f"{case}: invalid contrast method or evidence")
    if method == "none":
        if status in ("FAIL", "CLEAR"):
            raise ValueError(f"{case}: decision without a measurement")
        if "nonrendered_text" in reading and (
                status != "REVIEW" or reading["reason"] != "skipped" or "styles" in gaps
                or not field_capture._nonrendered(reading["nonrendered_text"], sample["where"])):
            raise ValueError(f"{case}: conflicting nonrendered text evidence")
    else:
        layers = reading.get("background")
        if (not isinstance(layers, list) or not layers
                or any(not nonblank(c) or not re.fullmatch("#[a-f0-9]{6}(?:[a-f0-9]{2})?", c)
                       for c in (reading.get("foreground"), *layers))
                or not 1 <= number(reading.get("weight"), "weight") <= 1000
                or number(reading.get("text_px"), "text_px") <= 0 or number(ratio, "ratio") < 1
                or limit is not None and number(limit, "limit") <= 0
                or status in ("FAIL", "CLEAR") and (limit is None or (status == "FAIL") != (ratio < limit))):
            raise ValueError(f"{case}: invalid contrast measurement")
        witnessed = "ink_witness" in reading
        if witnessed and (status != "FAIL" or not field_capture._ink_witness(reading)):
            raise ValueError(f"{case}: conflicting ink witness")
        if "partial" in reading or "css_background" in reading or "samples_n" in reading and not witnessed:
            if status != "FAIL" or not field_capture._partial_ink(reading, layers):
                raise ValueError(f"{case}: conflicting partial pixel evidence")
        glyph = "icon_ligature" in reading
        if glyph and (status != "REVIEW" or reading["reason"] != "symbol"
                      or not field_capture._icon_ligature(reading["icon_ligature"])):
            raise ValueError(f"{case}: conflicting custom glyph evidence")
        if status in ("FAIL", "CLEAR") or glyph:
            # Recheck the recorded paint and typography, never the blind flat pair.
            # Allow JS arithmetic drift, but not a change of side at the threshold.
            actual = measure.item_contrast(reading)
            text_floor = measure.contrast_floor(reading, case)
            floor = policy.LIMITS["ui_ratio"] if glyph else text_floor
            if ("styles" in gaps or limit != floor or not isclose(ratio, actual, rel_tol=1e-9)
                    or (ratio < floor) != (actual < floor)
                    or glyph and (ratio >= text_floor or actual >= text_floor)
                    or not glyph and reading["reason"] != ("below-limit" if status == "FAIL" else "meets-limit")
                    or method == "pixel" and (reading.get("mode") != "bg_sample" or len(layers) != 1)):
                raise ValueError(f"{case}: conflicting direct contrast or glyph evidence")
    if reading.get("match") != field_capture._match(sample, reading):
        raise ValueError(f"{case}: stale flat-pair comparison")


def _blind_site(site, obs):
    sid = site["id"]
    collected = obs.get("collected")
    if (not nonblank(collected) or "T" not in collected
            or datetime.fromisoformat(collected.replace("Z", "+00:00")).utcoffset() != timedelta(0)
            or not nonblank(obs.get("browser")) or type(obs.get("css_count")) is not int or obs["css_count"] < 0
            or any(not nonblank(obs.get(k)) or not re.fullmatch("[0-9a-f]{64}", obs[k])
                   for k in ("source_sha256", "css_sha256"))
            or type(obs.get("eligible_styles")) is not int or "asset_digest" in obs or "asset_counts" in obs):
        raise ValueError(f"{sid}: invalid capture provenance")
    _check_visit(sid, obs)
    _check_visit(sid, obs.get("assisted"))
    doc = obs.get("document")
    if (not isinstance(doc, dict) or not doc.keys() >= set(_FACTS)
            or any(type(doc[k]) is not bool for k in ("title", "scripts"))
            or not (doc["zoom_locked"] is None or type(doc["zoom_locked"]) is bool)
            or any(doc[k] is not None and (not isinstance(doc[k], str) or not re.fullmatch(pattern, doc[k]))
                   for k, pattern in (("lang", r"[A-Za-z0-9_-]{0,35}|!"), ("user_scalable", r"yes|no|-?[0-9]{1,5}"),
                                      ("maximum_scale", r"[0-9]{1,5}(?:\.[0-9]{1,5})?")))):
        raise ValueError(f"{sid}: invalid document probes")
    samples = field_capture._index(obs.get("samples"), sid)
    if not samples or len(samples) != min(obs["eligible_styles"], 12):
        raise ValueError(f"{sid}: incomplete style selection")
    paths, styles, clean = set(), set(), []
    for i, (key, s) in enumerate(samples.items(), 1):
        if (key != f"t{i:02d}" or not s.keys() >= {*_STYLE, "dv", "disposition"}
                or not nonblank(s["where"]) or not re.fullmatch(r"html(?: > :nth-child\([1-9]\d*\))+ \[childNodes\[\d+\]\]", s["where"])
                or not policy.colour(s["fg"]) or not policy.colour(s["bg"])
                or not nonblank(s["tag"]) or not re.fullmatch(field_capture._TAGS, s["tag"])
                or not nonblank(s["context"]) or s["context"] not in _ELEMENTS
                or not 1 <= number(s["weight"], "weight") <= 1000 or number(s["px"], "px") <= 0):
            raise ValueError(f"{sid}/{key}: invalid contrast sample")
        style = (s["fg"].lower(), s["bg"].lower(), s["px"], s["weight"], s["context"])
        if s["where"] in paths or style in styles:
            raise ValueError(f"{sid}/{key}: duplicate location or style")
        paths.add(s["where"])
        styles.add(style)
        _check_reading(f"{sid}/{key}", s, s.get("reading"), s, obs["gaps"])
        _check_reading(f"{sid}/{key}", s, s.get("assisted"), s.get("assisted"), obs["assisted"]["gaps"])
        if s["reading"]["method"] == "pixel":
            raise ValueError(f"{sid}/{key}: pixel measurement in the direct visit")
        specimen = {k: s[k] for k in _STYLE}
        if "control" in s or s["context"] == "disabled":
            if s.get("control") != "button:disabled" or s["context"] != "disabled":
                raise ValueError(f"{sid}/{key}: conflicting native control evidence")
            specimen["control"] = s["control"]
        clean.append(specimen)
    for key, visit in (("reading", obs), ("assisted", obs["assisted"])):
        counts = visit["counts"]
        if sum(s[key]["method"] != "none" for s in samples.values()) > counts["text_runs"]:
            raise ValueError(f"{sid}: more contrast measurements than measured runs")
        # One grouped REVIEW can account for several hidden text nodes.
        hidden = sum("nonrendered_text" in s[key] for s in samples.values())
        if (hidden > counts["text_skipped"]
                or sum("icon_ligature" in s[key] for s in samples.values()) + bool(hidden) > counts["REVIEW"]
                or sum("partial" in s[key] or "ink_witness" in s[key] for s in samples.values()) > counts["FAIL"]):
            raise ValueError(f"{sid}: more contrast evidence than captured runs or findings")
    # Commit to the complete capture (including provenance and results), but never show
    # the reviewer findings, dispositions, coverage, ratios or detector-selected subsets.
    return {"id": sid, "evidence_sha256": _digest([site, obs]),
            "document": {k: doc[k] for k in _FACTS}, "samples": clean}


def _inputs(root):
    sites = field_capture._roster(root)
    observations = field_capture._index(parse_json((root / "observations.json").read_bytes()), "observations.json")
    if sites.keys() != observations.keys():
        raise ValueError("Expected one observation per roster site")
    blind = {sid: _blind_site(site, observations[sid]) for sid, site in sites.items()}
    field_capture._distinct_sources(observations.values())
    return observations, blind


def _labels(blind, reviews):
    if reviews.keys() != blind.keys():
        raise ValueError("Review must cover exactly the captured sites")
    result = {}
    for sid, site in blind.items():
        review = reviews[sid]
        if review.get("evidence_sha256") != site["evidence_sha256"]:
            raise ValueError(f"{sid}: stale review; review the current --blind evidence")
        labels = review.get("labels")
        contexts = {s["id"]: s["context"] for s in site["samples"]}
        if not isinstance(labels, dict) or labels.keys() != contexts.keys() | _DOCUMENT.keys():
            raise ValueError(f"{sid}: missing or unexpected review cases")
        for key, label in labels.items():
            if (label not in _LABELS or (label == "exempt" and contexts.get(key) != "disabled")
                    or (key == "zoom_locked" and site["document"][key] is None and label != "unknown")):
                raise ValueError(f"{sid}/{key}: unsupported or conflicting label {label!r}")
            result[f"{sid}/{key}"] = label
    return result


def _nested_caption(sample):
    return sample.get("control") == "button:disabled" and sample["tag"] != "button"


def _markup(obs):
    """Rebuild only the reviewed facts. No original text, scripts, IDs, selectors or URLs."""
    doc = obs["document"]
    lang = '' if doc["lang"] is None else f' lang="{escape(doc["lang"])}"'
    viewport = "width=device-width, initial-scale=1"
    for key in ("user_scalable", "maximum_scale"):
        if doc[key] is not None:
            viewport += f", {key.replace('_', '-')}={escape(doc[key])}"
    if doc["zoom_locked"] is None:
        # The capture stores ambiguity, not the original malformed or repeated directive.
        # Exercise the real parser with ambiguous input; never force its result below.
        viewport += ", maximum-scale=invalid"
    parts = [f'<!doctype html><html{lang}><head><meta name="viewport" content="{viewport}">',
             "<title>Account</title>" if doc["title"] else "",
             "<script>document.title='Generated';document.documentElement.lang='en'</script>" if doc["scripts"] else "",
             "<style>body>*{display:block;appearance:none;margin:4px;padding:4px;border:0;"
             "line-height:1.5;font-family:sans-serif}</style></head><body>"]
    for s in obs["samples"]:
        tag, attrs = _ELEMENTS[s["context"]]
        caption = "<span>Account</span>" if _nested_caption(s) else "Account"
        parts.append(f'<{tag}{attrs} style="color:{s["fg"]};background:{s["bg"]};'
                     f'font-size:{s["px"]}px;font-weight:{s["weight"]}">{caption}</{tag}>')
    return "".join(parts) + "</body></html>"


def _outcomes(obs, replay=None, *, assisted=False):
    sid = obs["id"]
    if replay is None:
        decisions = (obs["assisted"] if assisted else obs)["document_dv"]
    else:
        decisions = {key: field_capture.document_status(replay, key) for key in _DOCUMENT}
        page = replay["observations"].get("page", {})
        if (any(type(page.get(k)) is not bool for k in ("title", "language")) or "zoom_locked" not in page
                or type(page["zoom_locked"]) is not bool and not (
                    obs["document"]["zoom_locked"] is None and page["zoom_locked"] is None and
                    any(f.get("audit") == "meta-viewport" and f["status"] == "UNKNOWN" for f in replay["findings"]))):
            raise ValueError(f"{sid}: missing document evidence in offline replay")
        paths = {}
        for i, s in enumerate(obs["samples"], 1):
            child = " > :nth-child(1)" if _nested_caption(s) else ""
            paths[s["id"]] = f"html > :nth-child(2) > :nth-child({i}){child} [childNodes[0]]"
        readings = field_capture._readings(replay, set(paths.values()))
    results = {f"{sid}/{key}": value for key, value in decisions.items()}
    for s in obs["samples"]:
        case = f'{sid}/{s["id"]}'
        if replay is None:
            decision = s["assisted"] if assisted else s
            reading = s["assisted"] if assisted else s["reading"]
        else:
            decision = reading = readings[paths[s["id"]]]
            # Replay must recover the specimen's own CSS, not a partial field witness.
            if reading["method"] == "pixel":
                raise ValueError(f"{case}: pixel measurement in the offline specimen")
            # A hidden label can yield the same REVIEW as measured ambiguous text.
            if reading["method"] == "none" and s["context"] != "disabled":
                raise ValueError(f"{case}: offline specimen lost its text measurement")
        outcome = _text_status(decision["dv"], decision["disposition"])
        if field_capture._match(s, reading) in ("style", "pixel"):
            if replay is not None:
                raise ValueError(f"{case}: rendered style does not match the specimen")
            outcome = "UNKNOWN"
        results[case] = outcome
    return results


async def _replay(observations, browser=None):
    playwright = None
    results = {}
    try:
        if browser is None:
            playwright = await async_playwright().start()
            browser = await chrome.launch(playwright, offline=True)
        bounds = pagecheck.limits(None)
        with TemporaryDirectory(prefix="fp-field-") as tmp:
            path = Path(tmp) / "specimens.html"
            for obs in observations:
                path.write_text(_markup(obs), encoding="utf-8")
                report = await asyncio.wait_for(pagecheck._inspect(browser, pagecheck._source(str(path)), bounds),
                                                timeout=pagecheck._SECONDS)
                results.update(_outcomes(obs, report))
    finally:
        if playwright is not None:
            await chrome.close_async(browser, playwright)
    return results


def _rate(n, total):
    return {"numerator": n, "denominator": total, "value": n / total if total else None}


def _metrics(ids, labels, results, sites):
    pairs, support, outcomes = Counter(), Counter(), Counter()
    for case in ids:
        label, result = labels[case], results[case]
        pairs[label, result] += 1
        support[label] += 1
        outcomes[result] += 1
    tp, tn = pairs["fault", "FAIL"], pairs["clear", "CLEAR"]
    fp = pairs["clear", "FAIL"] + pairs["exempt", "FAIL"]
    # A fault left to REVIEW or UNKNOWN is still a miss, never a clean bill of health.
    fn = support["fault"] - tp
    # Only binary reference labels support a direct comparison. A wrong
    # exemption is neither a direct decision nor an abstention.
    binary = support["fault"] + support["clear"]
    direct = tp + tn + pairs["fault", "CLEAR"] + pairs["clear", "FAIL"]
    abstentions = sum(pairs[label, result] for label in ("fault", "clear") for result in ("REVIEW", "UNKNOWN"))
    confirmed = pairs["exempt", "EXEMPT"]
    return {
        "sites": sites, "count": len(ids), "labels": dict(support), "outcomes": dict(outcomes),
        "tp": tp, "fp": fp, "fn": fn, "tn": tn,
        "direct": direct, "abstentions": abstentions, "unscored": support["review"] + support["unknown"],
        "exemptions": {"labelled": support["exempt"], "confirmed": confirmed,
                       "missed": support["exempt"] - confirmed, "wrong": outcomes["EXEMPT"] - confirmed},
        "missed": {outcome: pairs["fault", outcome] for outcome in ("CLEAR", "REVIEW", "UNKNOWN", "EXEMPT")},
        "rates": {
            "recall": _rate(tp, support["fault"]), "miss_rate": _rate(fn, support["fault"]),
            "precision": _rate(tp, tp + fp),
            "false_positive_rate": _rate(fp, fp + tn),
            "false_alarm_exposure": _rate(fp, support["clear"] + support["exempt"]),
            "direct_coverage": _rate(direct, binary), "abstention_rate": _rate(abstentions, binary),
            "exemptions": _rate(confirmed, support["exempt"]),
        },
    }


def _score(labels, results):
    if results.keys() != labels.keys() or any(v not in (*_STATUSES, "EXEMPT") for v in results.values()):
        raise ValueError("Missing, unexpected or unsupported benchmark outcomes")
    by_site, by_rule = defaultdict(list), defaultdict(list)
    rule_sites = defaultdict(set)
    ids = {k: [] for k in ("fp", "fn", "review", "unknown", "unscored", "missed_exemption", "wrong_exemption")}
    for case, label in labels.items():
        sid, key = case.split("/")
        by_site[sid].append(case)
        rule = _DOCUMENT.get(key, "color-contrast")
        by_rule[rule].append(case)
        rule_sites[rule].add(sid)
        result = results[case]
        if label == "fault" and result != "FAIL":
            ids["fn"].append(case)
        if label in ("clear", "exempt") and result == "FAIL":
            ids["fp"].append(case)
        if label in ("review", "unknown"):
            ids["unscored"].append(case)
        if result in ("REVIEW", "UNKNOWN"):
            ids[result.lower()].append(case)
        if (label == "exempt") != (result == "EXEMPT"):
            ids["missed_exemption" if label == "exempt" else "wrong_exemption"].append(case)
    return {"aggregate": _metrics(labels, labels, results, len(by_site)), "ids": ids,
            "per_rule": {k: _metrics(v, labels, results, len(rule_sites[k])) for k, v in by_rule.items()},
            "per_site": {k: _metrics(v, labels, results, 1) for k, v in by_site.items()}}


def _assisted_misses(ids, cases):
    """Partition scored misses only; different paint or typography cannot rescue a flat label."""
    rendered = {k: [] for k in ("pixel_low", "pixel_clear", "changed_css_low", "changed_css_clear")}
    nonrendered = {"display_none": [], "zero_font_size": []}
    glyph = {"below_ui": [], "at_or_above_ui": []}
    incomplete = {k: [] for k in ("missing_styles", "missing_media", "overlap", "other")}
    decisions = {"clear": [], "exempt": []}
    for case in ids:
        outcome = cases[case]["assisted"]
        reading = cases[case].get("assisted_reading", {})  # Document probes have no text reading.
        status, reason = reading.get("dv"), reading.get("reason")
        if outcome in ("CLEAR", "EXEMPT"):
            decisions[outcome.lower()].append(case)
        elif reading.get("match") in ("pixel", "style") and status in ("FAIL", "CLEAR"):
            method = "pixel" if reading["method"] == "pixel" else "changed_css"
            rendered[method + ("_low" if status == "FAIL" else "_clear")].append(case)
        elif status == "REVIEW" and "nonrendered_text" in reading:
            nonrendered[reading["nonrendered_text"]["reason"].replace("-", "_")].append(case)
        elif status == "REVIEW" and "icon_ligature" in reading:
            glyph["below_ui" if reading["ratio"] < reading["limit"] else "at_or_above_ui"].append(case)
        elif status in ("REVIEW", "UNKNOWN") and reason == "styles":
            incomplete["missing_styles"].append(case)
        elif status == "UNKNOWN" and reason in ("media", "overlap"):
            incomplete["missing_media" if reason == "media" else "overlap"].append(case)
        else:
            incomplete["other"].append(case)
    return {name: {"count": sum(map(len, groups.values())), "ids": groups}
            for name, groups in (("different_rendering", rendered), ("nonrendered", nonrendered),
                                 ("custom_glyph", glyph), ("incomplete", incomplete), ("other_decisions", decisions))}


def _add_readings(observations, cases):
    """Attach readings and index direct assisted failures before flat-pair exclusions."""
    exact, other, references = [], [], {}
    for sid, obs in observations.items():
        for s in obs["samples"]:
            case = f'{sid}/{s["id"]}'
            reading = s["assisted"]
            cases[case].update(field_reading=dict(s["reading"], dv=s["dv"], disposition=s["disposition"]),
                               assisted_reading=reading)
            # Validation requires a direct CSS or background measurement for FAIL.
            if reading["dv"] == "FAIL":
                group = exact if reading["match"] == "exact" else other
                group.append(case)
                references[case] = {k: s[k] for k in _STYLE if k != "id"}
    return {"count": len(references), "references": references,
            "exact": {"count": len(exact), "ids": exact}, "not_comparable": {"count": len(other), "ids": other}}


def _capture_coverage(observations, *, assisted=False):
    visits = {k: o["assisted"] for k, o in observations.items()} if assisted else observations
    counts = {k: sum(o["counts"][k] for o in visits.values()) for k in _COUNTS}
    return {
        "counts": counts, "complete_sites": sum(o["counts"]["complete"] for o in visits.values()),
        "style_selection": _rate(sum(len(o["samples"]) for o in observations.values()),
                                 sum(o["eligible_styles"] for o in observations.values())),
        "text_coverage": _rate(counts["text_runs"], counts["text_runs"] + counts["text_unmeasured"]),
        "target_coverage": _rate(counts["targets"], counts["targets"] + counts["targets_unmeasured"]),
        "sites_with_gap": dict(Counter(g for o in visits.values() for g in o["gaps"])),
        "per_site": {k: {"eligible_styles": observations[k]["eligible_styles"],
                         **{f: o[f] for f in ("counts", "gaps", "asset_digest", "asset_counts") if f in o}}
                     for k, o in visits.items()},
    }


def _baseline(blind, reviews, results):
    # Bind every reviewed case, not just totals. No changes to the corpus, labels or
    # approved per-case outcomes can be absorbed into an ordinary gate invocation.
    evidence = {k: site["evidence_sha256"] for k, site in blind.items()}
    return {"schema_version": "field-baseline/1", "sha256": _digest([evidence, reviews, results]), "replay": results}


def _regressions(labels, approved, actual):
    # A correct definite resolution can improve the floor, but another case cannot
    # compensate for a lost detection, an abstention or an incorrect exemption.
    correct = {"fault": "FAIL", "clear": "CLEAR", "exempt": "EXEMPT"}
    return {k: {"approved": approved[k], "actual": actual[k]} for k, label in labels.items()
            if actual[k] != approved[k] and actual[k] != correct.get(label)}


def _gate(root, observations, blind, write_baseline):
    reviews = field_capture._index(parse_json((root / "review.json").read_bytes()), "review.json")
    labels = _labels(blind, reviews)
    path = root / "baseline.json"
    if not write_baseline:
        baseline = parse_json(path.read_bytes())
        approved = baseline.get("replay") if isinstance(baseline, dict) else None
        if not isinstance(approved, dict) or baseline != _baseline(blind, reviews, approved):
            raise ValueError("Stale or changed field inputs, review or baseline")
        approved_metrics = _score(labels, approved)["aggregate"]
    elif path.exists():
        raise ValueError("Will not overwrite an approved field baseline")
    original, assisted = {}, {}
    for obs in observations.values():
        original.update(_outcomes(obs))
        assisted.update(_outcomes(obs, assisted=True))
    field, enhanced = _score(labels, original), _score(labels, assisted)
    with chrome.wait_for_turn():
        actual = asyncio.run(_replay(observations.values()))
    replay = _score(labels, actual)
    if write_baseline:
        approved, approved_metrics = actual, replay["aggregate"]
    errors = []
    for name, score in (("field", field), ("assisted", enhanced), ("replay", replay)):
        contrast = score["per_rule"]["color-contrast"]
        for rule, metrics in score["per_rule"].items():
            if not metrics["rates"]["direct_coverage"]["numerator"]:
                errors.append(f"{name}: no measured labelled cases for {rule}")
        if not contrast["tp"] or not contrast["tn"] or not contrast["rates"]["exemptions"]["numerator"]:
            errors.append(f"{name}: require measured contrast faults, negatives and confirmed native exemptions")
        if score["ids"]["wrong_exemption"] or score["ids"]["missed_exemption"]:
            errors.append(f"{name}: incorrect exemption handling")
    regressions = _regressions(labels, approved, actual)
    passed = not errors and not regressions
    if passed and write_baseline:
        with path.open("x", encoding="utf-8", newline="\n") as output:
            json.dump(_baseline(blind, reviews, actual), output, indent=2, sort_keys=True)
            output.write("\n")
    cases = {k: {"field": original[k], "assisted": assisted[k], "replay": actual[k], "label": labels[k]} for k in labels}
    rendered = _add_readings(observations, cases)
    return {"schema_version": "field-benchmark/2", "passed": passed, "sites": len(blind),
            "field": field, "capture_coverage": _capture_coverage(observations), "replay": replay,
            "assisted": enhanced, "assisted_coverage": _capture_coverage(observations, assisted=True),
            "assisted_misses": _assisted_misses(enhanced["ids"]["fn"], cases),
            "rendered_failures": rendered,
            "status_agreement": _rate(sum(actual[k] == original[k] for k in labels), len(labels)),
            "cases": cases,
            "gate": {"approved": approved_metrics, "regressions": regressions, "errors": errors}}


def _rendered_summary(failures, cases):
    from pixelcheck import shown_ratio

    other = failures["not_comparable"]
    print(f'Assisted rendered contrast FAILs on sampled nodes: {failures["count"]} '
          f'({failures["exact"]["count"]} exact, {other["count"]} not comparable). '
          'Not extra flat-pair detections or an accuracy measure.')
    print('  See --json rendered_failures.references for text paths; cases[id].assisted_reading for measurements '
          'and any ink_witness.')
    if other["count"]:
        print("  Not comparable to the reference:")
    for case in other["ids"][:10]:
        reading = cases[case]["assisted_reading"]
        ref = failures["references"][case]
        actual = f'{reading["foreground"]} on {", ".join(reading["background"])}'
        reference = ref["bg"] if reading["foreground"] == ref["fg"].lower() else f'{ref["fg"]} on {ref["bg"]}'
        if reading["text_px"] != ref["px"] or reading["weight"] != ref["weight"]:
            actual += f' {reading["text_px"]}px/{reading["weight"]}'
            reference += f' {ref["px"]}px/{ref["weight"]}'
        ratio = shown_ratio(reading["ratio"], policy.LIMITS)
        detail = ""
        if ink := reading.get("ink_witness"):
            detail = (f'; solid ink {shown_ratio(ink["ratio"], policy.LIMITS)} on {ink["background"]} '
                      f'at viewport pixel ({ink["x"]}, {ink["y"]})')
            if ink["scroll_x"] or ink["scroll_y"]:
                detail += f', scroll ({ink["scroll_x"]}, {ink["scroll_y"]}) CSS px'
        print(f'    {case} ({reading["method"]}): min {ratio} (limit {reading["limit"]:g}:1) {actual} '
              f'vs reference {reference} ({cases[case]["label"]}){detail}')
    if other["count"] > 10:
        print(f'  {other["count"] - 10} more not comparable (see --json)')


def _summary(report):
    print(f'{report["sites"]} sites; cases are selected static probes, not whole-site verdicts.')
    for key, title in (("field", "Frozen source pages"), ("assisted", "Assisted pages (same flat pairs only)"),
                       ("replay", "Offline specimens")):
        section = report[key]
        print(title)
        for name, m in (("all", section["aggregate"]), *section["per_rule"].items()):
            counts = " ".join(f"{k.upper()}={m[k]}" for k in ("tp", "fp", "fn", "tn"))
            rates = " ".join(f'{k}={r["numerator"]}/{r["denominator"]}' if r["denominator"] else f"{k}=n/a"
                             for k, r in m["rates"].items())
            print(f'  {name}: sites={m["sites"]} probes={m["count"]} direct={m["direct"]} '
                  f'abstentions={m["abstentions"]} unscored={m["unscored"]} {counts}')
            print(f'    missed={m["missed"]} exemptions={m["exemptions"]}')
            print(f'    {rates}')
        for name, ids in section["ids"].items():
            if ids:
                print(f'  {name}:', ", ".join(ids) if len(ids) <= 10 else f"{len(ids)} cases (see --json)")
    print("Assisted misses (different paint or typography earns no flat-pair credit; IDs in --json):")
    print('  Nonrendered text and custom glyphs are not text detections. Glyphs are compared with '
          f'{policy.LIMITS["ui_ratio"]}:1; their role still needs review.')
    for name, group in report["assisted_misses"].items():
        counts = ", ".join(f'{key.replace("_", " ")}={len(ids)}' for key, ids in group["ids"].items())
        print(f'  {name.replace("_", " ")}={group["count"]}: {counts}')
    _rendered_summary(report["rendered_failures"], report["cases"])
    print("Source-page coverage:", report["capture_coverage"]["counts"])
    print("Assisted coverage:", report["assisted_coverage"]["counts"])
    print("Sites with gaps:", report["capture_coverage"]["sites_with_gap"])
    for error in report["gate"]["errors"]:
        print(error)
    for key, change in report["gate"]["regressions"].items():
        print(f'{key}: {change["approved"]} -> {change["actual"]}')
    print("Field regression gate:", "passed" if report["passed"] else "failed")


_STRUCTURAL_RULES = field_capture.STRUCTURAL_RULES


def _structural_markup(probe):
    """Build an isolated, anonymized standalone HTML specimen for one structural probe."""
    rule = probe["rule"]
    facts = probe["facts"]
    head = (
        '<!doctype html><html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        '<title>Structural Probe</title>'
        '<style>body{margin:0;background:#fff;color:#111;font:16px/1.5 Arial,sans-serif;padding:24px}</style>'
        '</head><body><main><h1>Probe</h1>'
    )
    tail = "</main></body></html>"
    if rule == "state-accessible-names":
        kind = facts.get("kind")
        body = {
            "button-name": "<button></button>",
            "input-button-name": '<input type="button">',
            "input-image-alt": '<input type="image" src="data:image/gif;base64,R0lGODlhAQABAIAAAAAAAP///ywAAAAAAQABAAACAUwAOw==">',
            "link-name": '<a href="/x"></a>',
            "aria-command-name": '<div role="button" tabindex="0"></div>',
            "aria-required-attr": '<div role="checkbox" tabindex="0">Agree</div>',
            "aria-hidden-focus": '<div aria-hidden="true"><button type="button">Go</button></div>',
            "aria-roles": '<div role="buton">Go</div>',
            "aria-valid-attr": '<button type="button" aria-bogus="true">Go</button>',
            "generic-aria-label": '<button type="button" aria-label="button">Open</button>',
            "named-button": '<button type="button">Save changes</button>',
        }.get(kind, '<button type="button">Save changes</button>')
    elif rule == "state-forms":
        kind = facts.get("kind")
        body = {
            "label": '<input type="text">',
            "select-name": '<select><option>One</option></select>',
            "placeholder-only": '<input type="text" placeholder="Email">',
            "aria-input-field-name": '<div role="textbox" contenteditable="true" tabindex="0"></div>',
            "aria-toggle-field-name": '<div role="checkbox" aria-checked="true" tabindex="0"></div>',
            "autocomplete-missing": '<label for="f">Email</label><input id="f" type="email">',
            "autocomplete-valid": '<label for="f">Email</label><input id="f" type="email" autocomplete="tel">',
            "labelled-input": '<label for="f">Email</label><input id="f" type="text">',
        }.get(kind, '<label for="f">Email</label><input id="f" type="text">')
    elif rule == "state-aria-reference-integrity":
        n = facts.get("idref_targets", 1)
        if n == 0:
            body = '<input type="text" aria-label="Email" aria-describedby="missing">'
        elif n >= 2:
            body = '<p id="d">One</p><p id="d">Two</p><input type="text" aria-label="Email" aria-describedby="d">'
        else:
            body = '<p id="d">Hint</p><input type="text" aria-label="Email" aria-describedby="d">'
    elif rule == "state-target-size":
        w = max(1, float(facts.get("w", 44)))
        h = max(1, float(facts.get("h", 44)))
        if facts.get("hit") is False:
            body = (
                f'<div style="position:relative;width:120px;height:60px">'
                f'<button type="button" style="position:absolute;left:0;top:0;width:{w}px;height:{h}px;padding:0">A</button>'
                f'<div style="position:absolute;inset:0;background:#fff;z-index:2">Cover</div>'
                f'</div>'
            )
        elif facts.get("sentence"):
            body = '<p>Read the <a href="/guide">guide</a> before proceeding.</p>'
        elif facts.get("crowded"):
            body = (
                f'<div style="display:flex;gap:2px">'
                f'<button type="button" aria-label="One" style="width:{w}px;height:{h}px;padding:0;border:1px solid #111">A</button>'
                f'<button type="button" aria-label="Two" style="width:{w}px;height:{h}px;padding:0;border:1px solid #111">B</button>'
                f'</div>'
            )
        else:
            body = f'<button type="button" style="width:{w}px;height:{h}px;padding:0;border:1px solid #111">A</button>'
    elif rule == "space-no-overlap":
        if facts.get("blocked"):
            body = (
                '<div style="position:relative;height:80px">'
                '<button type="button" style="position:absolute;left:20px;top:20px;width:80px;height:44px">One</button>'
                '<button type="button" style="position:absolute;left:20px;top:20px;width:80px;height:44px;z-index:2">Two</button>'
                '</div>'
            )
        elif facts.get("inset"):
            body = (
                '<form role="search" style="position:relative;width:240px">'
                '<label for="q">Search</label>'
                '<input id="q" type="search" style="width:240px;height:44px;padding-right:48px;box-sizing:border-box">'
                '<button type="submit" style="position:absolute;right:0;bottom:0;width:44px;height:44px">Go</button>'
                '</form>'
            )
        else:
            body = '<button type="button">One</button> <button type="button">Two</button>'
    elif rule == "state-dead-controls":
        hk = facts.get("href_kind")
        if hk == "javascript":
            body = '<a href="javascript:void(0)">Action</a>'
        elif hk == "empty-hash":
            body = '<a href="#">Action</a>'
        elif facts.get("stub"):
            body = '<button type="button" onclick="console.log(1)">Action</button>'
        else:
            body = '<a href="/next">Action</a>'
    elif rule == "state-label-in-name":
        ov = facts.get("name_overlap")
        if ov == "disjoint":
            body = '<button type="button" aria-label="Archive">Delete item</button>'
        elif ov == "partial":
            body = '<button type="button" aria-label="Delete now">Delete item</button>'
        else:
            body = '<button type="button" aria-label="Delete item now">Delete item</button>'
    elif rule == "color-protan-contrast":
        fg = escape(str(facts.get("fg", "#111111")))
        bg_list = facts.get("bg") or ["#ffffff"]
        layers = bg_list if isinstance(bg_list, list) else [bg_list]
        px = float(facts.get("px", 16))
        weight = int(facts.get("weight", 400))
        inner = f'<p style="margin:0;color:{fg};font-size:{px}px;font-weight:{weight};padding:8px">Alert</p>'
        for layer in reversed(layers):
            inner = f'<div style="background:{escape(str(layer))}">{inner}</div>'
        body = inner
    else:
        raise ValueError(f"Unsupported structural rule: {rule!r}")
    return head + body + tail


def _structural_inputs(root):
    obs_list = field_capture._index(parse_json((root / "observations.json").read_bytes()), "observations.json")
    blind = {}
    for sid, obs in obs_list.items():
        probes = obs.get("probes")
        if not isinstance(probes, list) or not probes:
            raise ValueError(f"{sid}: missing or empty structural probes")
        clean = []
        seen = set()
        for p in probes:
            if not isinstance(p, dict) or not {"id", "rule", "facts", "dv"} <= p.keys():
                raise ValueError(f"{sid}: invalid structural probe entry")
            pid, rule, dv = p["id"], p["rule"], p["dv"]
            if (not nonblank(pid) or pid in seen or rule not in _STRUCTURAL_RULES
                    or not isinstance(p["facts"], dict) or dv not in _STATUSES):
                raise ValueError(f"{sid}/{pid}: unsupported structural probe")
            seen.add(pid)
            clean.append({"id": pid, "rule": rule, "facts": p["facts"]})
        blind[sid] = {
            "id": sid,
            "evidence_sha256": _digest([sid, clean, [{k: p.get(k) for k in ("id", "rule", "dv", "disposition")} for p in probes]]),
            "probes": clean,
        }
    return obs_list, blind


def _structural_labels(blind, reviews):
    if reviews.keys() != blind.keys():
        raise ValueError("Structural review must cover exactly the captured sites")
    result = {}
    rule_of = {}
    for sid, entry in blind.items():
        review = reviews[sid]
        if review.get("evidence_sha256") != entry["evidence_sha256"]:
            raise ValueError(f"{sid}: stale structural review; review the current --structural --blind evidence")
        labels = review.get("labels")
        expected = {p["id"]: p["rule"] for p in entry["probes"]}
        if not isinstance(labels, dict) or labels.keys() != expected.keys():
            raise ValueError(f"{sid}: missing or unexpected structural review cases")
        for pid, label in labels.items():
            if label not in _LABELS:
                raise ValueError(f"{sid}/{pid}: unsupported label {label!r}")
            key = f"{sid}/{pid}"
            result[key] = label
            rule_of[key] = expected[pid]
    return result, rule_of


async def _replay_structural(obs_list, browser=None):
    playwright = None
    results = {}
    try:
        if browser is None:
            playwright = await async_playwright().start()
            browser = await chrome.launch(playwright, offline=True)
        bounds = pagecheck.limits(None)
        with TemporaryDirectory(prefix="fp-structural-") as tmp:
            path = Path(tmp) / "probe.html"
            for sid, obs in obs_list.items():
                for probe in obs["probes"]:
                    path.write_text(_structural_markup(probe), encoding="utf-8")
                    report = await asyncio.wait_for(
                        pagecheck._inspect(browser, pagecheck._source(str(path)), bounds),
                        timeout=pagecheck._SECONDS,
                    )
                    hits = [f for f in report["findings"] if f.get("rule") == probe["rule"]]
                    if any(f["status"] == "FAIL" for f in hits):
                        outcome = "FAIL"
                    elif any(f["status"] == "REVIEW" for f in hits):
                        outcome = "REVIEW"
                    elif any(f["status"] == "UNKNOWN" for f in hits):
                        outcome = "UNKNOWN"
                    else:
                        outcome = "CLEAR"
                    results[f"{sid}/{probe['id']}"] = outcome
    finally:
        if playwright is not None:
            await chrome.close_async(browser, playwright)
    return results


def _score_structural(labels, rule_of, results):
    if results.keys() != labels.keys():
        raise ValueError("Missing or unexpected structural benchmark outcomes")
    by_rule, by_site = defaultdict(list), defaultdict(list)
    rule_sites = defaultdict(set)
    ids = {k: [] for k in ("fp", "fn", "review", "unknown", "unscored")}
    for case, label in labels.items():
        sid, _ = case.split("/")
        rule = rule_of[case]
        by_rule[rule].append(case)
        by_site[sid].append(case)
        rule_sites[rule].add(sid)
        res = results[case]
        if label == "fault" and res != "FAIL":
            ids["fn"].append(case)
        if label in ("clear", "exempt") and res == "FAIL":
            ids["fp"].append(case)
        if label in ("review", "unknown"):
            ids["unscored"].append(case)
        if res in ("REVIEW", "UNKNOWN"):
            ids[res.lower()].append(case)
    return {
        "aggregate": _metrics(labels, labels, results, len(by_site)),
        "ids": ids,
        "per_rule": {k: _metrics(v, labels, results, len(rule_sites[k])) for k, v in sorted(by_rule.items())},
        "per_site": {k: _metrics(v, labels, results, 1) for k, v in sorted(by_site.items())},
    }


def _structural_gate(root, obs_list, blind, write_baseline):
    reviews = field_capture._index(parse_json((root / "review.json").read_bytes()), "review.json")
    labels, rule_of = _structural_labels(blind, reviews)
    path = root / "baseline.json"
    if not write_baseline:
        baseline = parse_json(path.read_bytes())
        approved = baseline.get("replay") if isinstance(baseline, dict) else None
        if not isinstance(approved, dict) or baseline != _baseline(blind, reviews, approved):
            raise ValueError("Stale or changed structural inputs, review or baseline")
        approved_metrics = _score_structural(labels, rule_of, approved)["aggregate"]
    elif path.exists():
        raise ValueError("Will not overwrite an approved structural baseline")
    field_outcomes = {f"{sid}/{p['id']}": p["dv"] for sid, obs in obs_list.items() for p in obs["probes"]}
    field_score = _score_structural(labels, rule_of, field_outcomes)
    with chrome.wait_for_turn():
        actual = asyncio.run(_replay_structural(obs_list))
    replay_score = _score_structural(labels, rule_of, actual)
    if write_baseline:
        approved, approved_metrics = actual, replay_score["aggregate"]
    regressions = _regressions(labels, approved, actual)
    passed = not regressions
    if passed and write_baseline:
        with path.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(_baseline(blind, reviews, actual), out, indent=2, sort_keys=True)
            out.write("\n")
    return {
        "schema_version": "field-structural-benchmark/1",
        "passed": passed,
        "sites": len(blind),
        "field": field_score,
        "replay": replay_score,
        "cases": {k: {"rule": rule_of[k], "field": field_outcomes[k], "replay": actual[k], "label": labels[k]} for k in labels},
        "gate": {"approved": approved_metrics, "regressions": regressions},
    }


def _structural_summary(report):
    print(f'{report["sites"]} sites; multi-rule structural probes (8-rule panel).')
    for key, title in (("field", "Frozen source structural probes"), ("replay", "Offline structural specimens")):
        section = report[key]
        print(title)
        for name, m in (("all", section["aggregate"]), *section["per_rule"].items()):
            print(f'  {name}: sites={m["sites"]} probes={m["count"]} TP={m["tp"]} FP={m["fp"]} FN={m["fn"]} TN={m["tn"]} abstentions={m["abstentions"]}')
    for key, change in report["gate"]["regressions"].items():
        print(f'{key}: {change["approved"]} -> {change["actual"]}')
    print("Structural regression gate:", "passed" if report["passed"] else "failed")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--blind", action="store_true", help="emit pseudonymous JSON for review before scoring")
    mode.add_argument("--write-baseline", action="store_true", help="create baseline.json once for explicit review")
    parser.add_argument("--structural", type=Path, metavar="DIR",
                        help="run the additive 8-rule structural benchmark against DIR instead of field/")
    parser.add_argument("--json", action="store_true", help="emit metrics, errors and per-site denominators as JSON")
    args = parser.parse_args(argv)
    try:
        if args.structural is not None:
            obs_list, blind = _structural_inputs(args.structural)
            if args.blind:
                rows = sorted(blind.values(), key=lambda row: row["evidence_sha256"])
                print(json.dumps([dict(row, id="case-" + row["evidence_sha256"][:16]) for row in rows]))
                return 0
            report = _structural_gate(args.structural, obs_list, blind, args.write_baseline)
            if args.json:
                print(json.dumps(report))
            else:
                _structural_summary(report)
            return 0 if report["passed"] else 1
        observations, blind = _inputs(_FIELD)
        if args.blind:
            # Don't disclose the roster order either. Join decisions back to
            # the original IDs by full evidence digest, not position or alias.
            rows = sorted(blind.values(), key=lambda row: row["evidence_sha256"])
            print(json.dumps([dict(row, id="case-" + row["evidence_sha256"][:16]) for row in rows]))
            return 0
        report = _gate(_FIELD, observations, blind, args.write_baseline)
    except (ValueError, OSError, asyncio.TimeoutError, Error) as exc:
        message = str(exc) or "Offline specimen measurement timed out"
        if args.blind:
            message = "Invalid field evidence; inspect inputs outside blind review"
        print(json.dumps({"passed": False, "error": message}) if args.json or args.blind else message)
        return 2
    if args.json:
        print(json.dumps(report))
    else:
        _summary(report)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
