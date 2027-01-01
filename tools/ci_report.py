"""CI/CD reporting helpers: baseline diffing, SARIF 2.1.0 export, and annotated HTML reports."""
from __future__ import annotations

import base64
from collections import Counter
from collections.abc import Iterable
from html import escape
import math
import re
import struct

import intent
import measurement


_NODE_SUFFIX = re.compile(r"\s+\[childNodes\[\d+\]\]$")
_SARIF_LEVEL = {"FAIL": "error", "REVIEW": "warning", "UNKNOWN": "note"}
_OPEN_STATUSES = ("failed", "unverified")


def _base_where(where: str | None) -> str:
    if not where:
        return ""
    return _NODE_SUFFIX.sub("", str(where)).strip()


def finding_fingerprint(row: dict, where: str | None = None) -> tuple[str, ...]:
    """CI follows the containing element even if its text nodes move."""
    return intent.finding_key(row, where=_base_where(row.get("where") if where is None else where))


def _places(row: dict):
    return row.get("places") or (row.get("where"),)


def _baseline_keys(doc: dict):
    if isinstance(doc.get("findings"), list):
        groups = ((None, doc),)
    else:
        groups = ((r["status"], r) for r in _ledger_rules(doc) if r.get("status") in _OPEN_STATUSES)
    for status, group in groups:
        if status and not group.get("findings"):
            yield status, str(group.get("id") or "")
        for row in _measurements(group):
            if row.get("rule"):
                for place in _places(row):
                    yield status, finding_fingerprint(row, place)


def apply_baseline(report: dict, baseline_doc: dict) -> dict:
    """Consume each previous occurrence once. Never recalculate the audit verdict."""
    if not isinstance(baseline_doc, dict):
        raise ValueError("Baseline JSON must be an object.")
    remaining = Counter(_baseline_keys(baseline_doc))
    total = remaining.total()
    suppressed = new = 0

    def novel(key):
        nonlocal suppressed, new
        if remaining[key]:
            remaining[key] -= 1
            suppressed += 1
            return False
        new += 1
        return True

    def findings(group, status=None):
        kept = []
        for row in _measurements(group):
            places = _places(row)
            left = [p for p in places if novel((status, finding_fingerprint(row, p)))]
            if not left:
                continue
            if len(left) < len(places):
                # Keep the probe's aggregate observation; only the locations are filtered.
                row = dict(row, where=left[0], places=left)
                if "where_label" in row:
                    row["where_label"] = report.get("names", {}).get(left[0], _base_where(left[0]))
            kept.append(row)
        return kept

    if isinstance(report.get("findings"), list):
        report["findings"] = findings(report)
        tally = Counter(row["status"] for row in report["findings"])
        report.setdefault("counts", {}).update((status, tally[status]) for status in _SARIF_LEVEL)
    elif isinstance(report.get("rules"), list):
        for section in ("rules", "outside_failures"):
            if not report.get(section):
                continue
            kept = []
            for rule in report[section]:
                status = rule.get("status")
                if status not in _OPEN_STATUSES:
                    kept.append(rule)
                elif rule.get("findings"):
                    if rows := findings(rule, status):
                        kept.append(dict(rule, findings=rows))
                elif novel((status, str(rule.get("id") or ""))):
                    kept.append(rule)
            report[section] = kept
    else:
        return report
    report["baseline"] = dict(previous_total=total, suppressed=suppressed, new_count=new, resolved_count=total - suppressed)
    return report


def _ledger_rules(report: dict):
    """Full and section-filtered audits keep measurements under their ledger rules."""
    if isinstance(report.get("findings"), list):
        return
    sections = ("rules", "outside_failures") if isinstance(report.get("rules"), list) else report.get("only", ())
    for key in sections:
        if key in ("rules", "outside_failures", "failed", "unverified", "outside"):
            yield from (rule for rule in report.get(key, ()) if isinstance(rule, dict))


def _measurements(rule: dict):
    for row in rule.get("findings") or ():
        if isinstance(row, dict):
            yield row if row.get("rule") else dict(row, rule=rule.get("id"))


def _assessment(row: dict) -> dict:
    return {"disposition": intent.disposition(row), "disposition_reason": intent.explain(row)}


def _iter_sarif_items(report: dict, rules_meta: dict | None):
    meta_map = rules_meta if isinstance(rules_meta, dict) else (report.get("rules") if isinstance(report.get("rules"), dict) else {})
    if isinstance(report.get("findings"), list):
        for row in report["findings"]:
            if not isinstance(row, dict):
                continue
            rid = row.get("rule", "")
            meta = meta_map.get(rid) or (report.get("rules") if isinstance(report.get("rules"), dict) else {}).get(rid) or {}
            if not isinstance(meta, dict):
                meta = {}
            level = _SARIF_LEVEL.get(row.get("status", "REVIEW"), "note")
            yield rid, level, row.get("observed", ""), row.get("where", ""), meta, row.get("next", ""), _assessment(row)
        return

    # Keep rule-level diagnostics separate from their measurements. For example, a
    # recorded failure can stand even when every measured item is a REVIEW.
    for rule in _ledger_rules(report):
        status = rule.get("status")
        props = {"ledger_status": status}
        # Keep text evidence, not arbitrary probe payloads (e.g. non-finite coordinates).
        measured = [
            {key: str(row[key]) for key in ("rule", "status", "audit", "reason", "where", "state",
                                             "scheme", "observed", "expected", "next") if row.get(key) is not None}
            | _assessment(row)
            for row in _measurements(rule)
        ]
        if measured:
            props["findings"] = measured
        elif status not in _OPEN_STATUSES:
            continue
        level = {"failed": "error", "unverified": "note"}.get(status, "none")
        rid = rule.get("id", "")
        yield rid, level, rule.get("title", ""), rid, rule, rule.get("remedy", ""), props


def to_sarif(report: dict, target: str, *, version: str = "unknown", rules_meta: dict | None = None) -> dict:
    """Convert a Foliopsy check or audit report to strict SARIF 2.1.0 JSON."""
    driver_rules: dict[str, dict] = {}
    results: list[dict] = []

    for rid, level, observed, where, meta, fix, properties in _iter_sarif_items(report, rules_meta):
        if not rid:
            continue
        if rid not in driver_rules:
            props = {}
            for k in ("level", "tier", "axiom", "proof_ceiling"):
                v = meta.get(k)
                if v is None:
                    continue
                if isinstance(v, float) and not math.isfinite(v):
                    continue
                props[k] = v
            entry = {
                "id": rid,
                "name": rid,
                "shortDescription": {"text": str(meta.get("title") or rid)},
                "properties": props,
            }
            if meta.get("url"):
                entry["helpUri"] = meta["url"]
            if fix:
                entry["help"] = {"text": str(fix)}
            driver_rules[rid] = entry

        msg = str(observed or meta.get("title") or rid)
        if where:
            msg = f"{msg} (at {where})"
        results.append({
            "ruleId": rid,
            "level": level,
            **({"kind": "informational"} if level == "none" else {}),
            "properties": properties,
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": str(target)},
                },
                "logicalLocations": [{"fullyQualifiedName": str(where or "document"), "kind": "element"}],
            }],
        })

    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "Foliopsy",
                    "version": str(version),
                    "informationUri": "https://opsiclear-research.github.io/foliopsy/",
                    "rules": [driver_rules[k] for k in sorted(driver_rules)],
                },
            },
            "results": results,
        }],
    }


def _finite_number(value) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def _image_dimensions(b64_data: str | None, fallback: tuple[int, int] = (1280, 800)) -> tuple[int, int]:
    """Decode PNG IHDR or WebP VP8/VP8L/VP8X dimensions safely without external image libs."""
    if not b64_data or not isinstance(b64_data, str):
        return fallback
    try:
        raw = base64.b64decode(b64_data[:128], validate=False)
    except Exception:
        return fallback
    if len(raw) >= 24 and raw[:8] == b"\x89PNG\r\n\x1a\n" and raw[12:16] == b"IHDR":
        w, h = struct.unpack(">II", raw[16:24])
        if 0 < w <= 20000 and 0 < h <= 20000:
            return int(w), int(h)
    if len(raw) >= 30 and raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        chunk = raw[12:16]
        if chunk == b"VP8X" and len(raw) >= 30:
            w = 1 + int.from_bytes(raw[24:27], "little")
            h = 1 + int.from_bytes(raw[27:30], "little")
            if 0 < w <= 20000 and 0 < h <= 20000:
                return w, h
        if chunk == b"VP8L" and len(raw) >= 25 and raw[20] == 0x2F:
            bits = int.from_bytes(raw[21:25], "little")
            w = 1 + (bits & 0x3FFF)
            h = 1 + ((bits >> 14) & 0x3FFF)
            if 0 < w <= 20000 and 0 < h <= 20000:
                return w, h
        if chunk == b"VP8 " and len(raw) >= 30 and raw[23:26] == b"\x9d\x01\x2a":
            w, h = struct.unpack("<HH", raw[26:30])
            w, h = w & 0x3FFF, h & 0x3FFF
            if 0 < w <= 20000 and 0 < h <= 20000:
                return w, h
    return fallback


def _box_index(report: dict) -> dict[str, dict]:
    obs = report.get("observations") or {}
    if not isinstance(obs, dict):
        return {}
    boxes: dict[str, dict] = {}
    for bucket in ("text_runs", "targets", "pixel_runs"):
        for item in obs.get(bucket) or ():
            if not isinstance(item, dict):
                continue
            where = item.get("where") or item.get("id")
            if where and all(_finite_number(item.get(k)) for k in ("x", "y", "w", "h")):
                boxes.setdefault(where, item)
                boxes.setdefault(_base_where(where), item)
    elem_boxes = obs.get("element_boxes")
    if isinstance(elem_boxes, dict):
        for where, item in elem_boxes.items():
            if where and isinstance(item, dict) and all(_finite_number(item.get(k)) for k in ("x", "y", "w", "h")):
                boxes.setdefault(where, item)
                boxes.setdefault(_base_where(where), item)
    return boxes


def _build_overlays(
    findings: Iterable[dict], boxes: dict[str, dict], view_w: int, view_h: int,
) -> dict[int, str]:
    overlays = {}
    color_map = {"FAIL": "#b91c1c", "REVIEW": "#b45309", "UNKNOWN": "#475569"}
    slot_offsets: dict[tuple[int, int], float] = {}
    for idx, row in enumerate(findings, 1):
        status = str(row.get("status") or "UNKNOWN")
        where = str(row.get("where") or "document")
        stroke = color_map.get(status, "#475569")
        box = boxes.get(where) or boxes.get(_base_where(where))
        if not (box and 0 <= box["x"] < view_w and 0 <= box["y"] < view_h and box["w"] > 0 and box["h"] > 0):
            continue
        x, y = max(0.0, float(box["x"])), max(0.0, float(box["y"]))
        w, h = min(float(view_w) - x, float(box["w"])), min(float(view_h) - y, float(box["h"]))
        badge_y = max(0.0, y - 18.0)
        pill_w = max(22.0, len(str(idx)) * 7.5 + 8.0)
        slot = (round(x / 8.0), round(badge_y / 8.0))
        offset = slot_offsets.get(slot, 0.0)
        bx = min(float(view_w) - pill_w, x + offset)
        slot_offsets[slot] = offset + pill_w + 2.0
        st_cls = status.lower() if status in color_map else "unknown"
        fill_tint = {"FAIL": "rgba(185,28,28,0.08)", "REVIEW": "rgba(180,83,9,0.07)", "UNKNOWN": "rgba(71,85,105,0.06)"}.get(status, "none")
        overlays[idx] = (
            f'<g class="ann-group ann-{st_cls}" data-status="{st_cls}" data-idx="{idx}">'
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" '
            f'fill="{fill_tint}" stroke="{stroke}" stroke-width="2.5"/>'
            f'<rect x="{bx:.1f}" y="{badge_y:.1f}" width="{pill_w:.1f}" height="18" fill="{stroke}"/>'
            f'<text x="{bx + pill_w / 2.0:.1f}" y="{badge_y + 13.0:.1f}" fill="#fff" '
            f'font-size="11" font-weight="700" text-anchor="middle">{idx}</text>'
            f'</g>'
        )
    return overlays


def _normalize_findings(report: dict | None) -> list[dict]:
    if not isinstance(report, dict):
        return []
    if isinstance(report.get("findings"), list):
        return [r for r in report["findings"] if isinstance(r, dict)]
    return [row for rule in _ledger_rules(report) for row in _measurements(rule)]


def _ledger_summary(report: dict) -> str:
    """Report evidence gaps without manufacturing findings or dispositions for them."""
    rows = []
    counts = Counter()
    for rule in _ledger_rules(report):
        status = rule.get("status")
        if status not in _OPEN_STATUSES:
            continue
        counts[status] += 1
        rows.append(
            f'<tr><td>{status}</td><td><code>{escape(str(rule.get("id", "")))}</code>'
            f'<br><small>{escape(str(rule.get("tier") or ""))} {escape(str(rule.get("axiom") or ""))}</small></td>'
            f'<td>{escape(str(rule.get("title") or ""))}</td><td>{escape(str(rule.get("remedy") or ""))}</td></tr>'
        )
    if not rows:
        return ""
    return (
        '<details class="card"><summary><strong>Evidence ledger: '
        f'{counts["failed"]} failed, {counts["unverified"]} unverified</strong></summary>'
        '<div style="overflow-x:auto"><table><thead><tr><th>Status</th><th>Rule</th>'
        '<th>Requirement</th><th>Remedy</th></tr></thead>'
        f'<tbody>{"".join(rows)}</tbody></table></div></details>'
    )


def _finding_counts(report: dict, findings: list[dict]) -> tuple:
    counts = report.get("counts") or {}
    if not all(status in counts for status in _SARIF_LEVEL) and (findings or isinstance(report.get("findings"), list)):
        tally = Counter(r.get("status") for r in findings)
        return tuple(int(counts.get(status, tally[status])) for status in _SARIF_LEVEL)
    return tuple(int(counts[status]) if status in counts else "not recorded" for status in _SARIF_LEVEL)


def _coverage(sample: dict, measured: str, missing: str) -> str:
    done, lost = sample.get(measured), sample.get(missing)
    if done is None or lost is None:
        return "not recorded"
    return f"{int(done)}/{int(done) + int(lost)}" if done or lost else "none eligible"


def _sample_scope(report: dict) -> str:
    """Show page evidence separately from the regression filter and audit ledger."""
    if report.get("measurement"):
        original = report["measurement"]
    elif isinstance(report.get("findings"), list) and not report.get("baseline"):
        original = measurement.summarize(report, findings=(
            row for row in report["findings"] if isinstance(row, dict) and row.get("status") in _SARIF_LEVEL
        ))
    else:
        original = None
    if not original:
        if report.get("baseline") and isinstance(report.get("findings"), list):
            return '<p class="meta">Full sample before filtering: not recorded.</p>'
        return ""
    live = (original.get("settings") or {}).get("live")
    mode = "Live capture" if live else "Static capture without page scripts" if live is False else "Capture"
    lines = [f'<p class="meta"><strong>{mode}.</strong> Measured / eligible; skipped text is separate.</p>']
    if report.get("baseline") or not isinstance(report.get("findings"), list):
        totals = " · ".join(f"{key} {int(original['counts'][key])}" for key in _SARIF_LEVEL)
        title = "Full sample before filtering" if report.get("baseline") else "Full sample"
        lines.append(f'<p class="meta"><strong>{title}:</strong> {totals}</p>')
    if all(original.get(key) is None for key in ("text_runs", "targets", "text_skipped")):
        lines.append('<p class="meta">Sample: coverage not recorded.</p>')
    else:
        evidence = "No recorded gaps" if original["complete"] else "Incomplete evidence"
        skipped = original.get("text_skipped")
        lines.append(
            f'<p class="meta"><strong>Sample: {evidence}</strong>'
            f' · Text runs {_coverage(original, "text_runs", "text_unmeasured")}'
            f' · Controls {_coverage(original, "targets", "targets_unmeasured")}'
            f' · Text skipped {int(skipped) if skipped is not None else "not recorded"}</p>'
        )
    gaps = [
        escape(str(gap["reason"])) + (f' ({int(gap["count"])})' if gap["count"] > 1 else "")
        for gap in original.get("gaps", ())
    ]
    if gaps:
        lines.append(f'<p class="meta"><strong>Evidence gaps:</strong> {", ".join(gaps)}</p>')
    reviews = [f'{escape(label)}: {int(n)}' for label, n in original.get("reviews", {}).items() if n]
    if reviews:
        lines.append(f'<p class="meta"><strong>REVIEW:</strong> {" · ".join(reviews)}</p>')
    return "".join(lines)


def _finding_cells(row: dict, names: dict, meta_map: dict) -> tuple[str, ...]:
    status = str(row.get("status") or "UNKNOWN")
    status_cls = status.lower() if status in _SARIF_LEVEL else "unknown"
    rid = str(row.get("rule") or "")
    where = str(row.get("where") or "document")
    meta = meta_map.get(rid)
    if not isinstance(meta, dict):
        meta = row
    label = row.get("where_label") or names.get(where, where)
    check = row.get("audit") or row.get("reason")
    context = " · ".join(escape(str(value)) for value in (check, row.get("scheme"), row.get("state")) if value)
    observed = str(row.get("observed") or "")
    expected = str(row.get("expected") or "").strip()
    det_parts = [observed] if observed else []
    if expected and expected.lower() not in observed.lower():
        det_parts.append(f"(limit: {expected})")
    fg, bg = row.get("foreground"), row.get("background")
    if worst := row.get("worst_bg"):
        det_parts.append(f"[{fg} on sampled worst background {worst}]" if fg else f"[sampled worst background {worst}]")
    elif fg and bg:
        bg_text = ", ".join(str(c) for c in bg) if isinstance(bg, list) else str(bg)
        det_parts.append(f"[{fg} on {bg_text}]")
    elif fg:
        det_parts.append(f"[foreground {fg}]")
    places = row.get("places") or ()
    group = f'<br><small>{len(places)} locations</small>' if len(places) > 1 else ""
    disposition = intent.disposition(row)
    assessment = f'<strong>{escape(disposition)}</strong>'
    preserve = disposition in ("intentional", "exempt")
    # Ordinary failures and gaps already show the observation and limit in Detection.
    if preserve or row.get("review") or not observed:
        assessment += f'<br>{escape(intent.explain(row))}'
    next_step = row.get("next") or ("Preserve." if preserve else meta.get("remedy"))
    return (
        f'<span class="badge b-{status_cls}">{escape(status)}</span>',
        f'<code>{escape(rid)}</code><br><small>{escape(str(meta.get("tier") or ""))} {escape(str(meta.get("axiom") or ""))}</small>'
        + (f'<br><small>{context}</small>' if context else ""),
        f'<code class="el-label">{escape(str(label))}</code>{group}',
        escape(" ".join(det_parts)),
        assessment,
        escape(str(next_step or "")),
    )


def render_html_report(
    report: dict,
    target: str,
    *,
    screenshot_b64: str | None = None,
    screenshot_size: tuple[int, int] | None = None,
    screenshot_mime: str = "image/png",
    rules_meta: dict | None = None,
) -> str:
    """Render a self-contained, offline, XSS-safe annotated HTML report."""
    meta_map = rules_meta if isinstance(rules_meta, dict) else (report.get("rules") if isinstance(report.get("rules"), dict) else {})
    findings = _normalize_findings(report)
    names = report.get("names") or {}
    shot_w, shot_h = screenshot_size if screenshot_size else _image_dimensions(screenshot_b64)
    safe_mime = screenshot_mime if screenshot_mime in ("image/png", "image/webp") else "image/png"
    overlays = _build_overlays(findings, _box_index(report), shot_w, shot_h) if screenshot_b64 else {}
    counts = _finding_counts(report, findings)
    fail_rules = {str(r.get("rule") or "") for r in findings if r.get("status") == "FAIL" and r.get("rule")}

    rows_html = []
    for idx, row in enumerate(findings, 1):
        status = str(row.get("status") or "UNKNOWN")
        st_cls = status.lower() if status in _SARIF_LEVEL else "unknown"
        idx_cell = str(idx)
        if idx in overlays:
            idx_cell += (
                f'<br><button type="button" class="idx-btn" data-jump-idx="{idx}" '
                f'data-status="{st_cls}" aria-label="Highlight finding {idx}">Show</button>'
            )
        cells = _finding_cells(row, names, meta_map)
        rows_html.append(
            f'<tr data-finding-row="{idx}" data-row-status="{st_cls}">'
            f'<td>{idx_cell}</td>'
            + "".join(f"<td>{cell}</td>" for cell in cells)
            + '</tr>'
        )

    corr_html = ""
    abd = (report.get("diagnosis") or {}).get("abduction") if isinstance(report.get("diagnosis"), dict) else None
    if isinstance(abd, dict):
        hyps = abd.get("hypotheses") or []
        top_hyp = hyps[0] if hyps and isinstance(hyps[0], dict) else None
        cand_map = {
            str(m.get("id")): m
            for m in (abd.get("candidate_mechanisms") or ())
            if isinstance(m, dict) and m.get("id")
        }
        corr_entries = []
        candidates = {
            str(row["rule"]) for row in findings
            if row.get("rule") and intent.disposition(row) not in ("exempt", "intentional")
        }
        if top_hyp and candidates:
            mech_ids = [str(mid) for mid in (top_hyp.get("mechanisms") or ())]
            labels = list(top_hyp.get("labels") or ())
            remedies = list(top_hyp.get("remedies") or ())
            for i, mid in enumerate(mech_ids):
                m = cand_map.get(mid)
                if m:
                    covered = [str(r) for r in (m.get("covered") or ()) if str(r) in candidates]
                    if not covered:
                        continue
                    corr_entries.append({
                        "name": str(m.get("name") or mid),
                        "rules": covered,
                        "remedy": str(m.get("remedy") or ""),
                        "verify": str(m.get("discriminating_test") or ""),
                        "has_fail": bool(fail_rules & set(covered)),
                    })
                else:
                    corr_entries.append({
                        "name": str(labels[i] if i < len(labels) else mid),
                        "rules": [],
                        "remedy": str(remedies[i] if i < len(remedies) else ""),
                        "verify": "",
                        "has_fail": False,
                    })
        corr_entries.sort(key=lambda e: (not e["has_fail"], e["name"]))
        if corr_entries:
            crows = []
            for e in corr_entries:
                rules_html = " ".join(f"<code>{escape(r)}</code>" for r in e["rules"]) or "—"
                crows.append(
                    f'<tr>'
                    f'<td><strong>{escape(e["name"])}</strong></td>'
                    f'<td>{rules_html}</td>'
                    f'<td>{escape(e["remedy"])}</td>'
                    f'<td>{escape(e["verify"] or "—")}</td>'
                    f'</tr>'
                )
            corr_html = (
                '<section class="card">'
                '<h2>Detection &amp; proposed corrections (advisory)</h2>'
                '<div style="overflow-x:auto"><table>'
                '<thead><tr><th>Mechanism</th><th>Detected rules</th><th>Proposed correction</th><th>How to verify</th></tr></thead>'
                f'<tbody>{"".join(crows)}</tbody>'
                '</table></div>'
                '<p class="meta">These hypotheses do not apply to exempt or intentional findings. Confirm the cause independently and re-run Foliopsy after editing.</p>'
                '</section>'
            )

    sample_html = _sample_scope(report)
    filtered = '<strong>New findings only</strong>' if report.get("baseline") else ""
    stats_html = (
        f'<div class="stats">{filtered}'
        + "".join(f'<span class="stat">{status}: {n}</span>' for status, n in zip(_SARIF_LEVEL, counts))
        + '</div>'
    ) if findings or isinstance(report.get("findings"), list) else ""

    labels_button = (
        '<button type="button" class="toggle-btn" id="labels-toggle" aria-pressed="true">Labels</button>'
        if overlays else ""
    )
    shot_html = ""
    if screenshot_b64:
        shot_html = (
            f'<section class="card" id="visual-comparison"><div class="sec-head"><h2>Viewport annotations ({shot_w} × {shot_h})</h2>{labels_button}</div>'
            '<div class="shot-wrap">'
            f'<img src="data:{safe_mime};base64,{escape(screenshot_b64)}" alt="Rendered viewport screenshot" width="{shot_w}" height="{shot_h}">'
            f'<svg class="ov" viewBox="0 0 {shot_w} {shot_h}" preserveAspectRatio="none" aria-hidden="true">'
            f'{"".join(overlays.values())}</svg>'
            '</div></section>'
        )

    ax_html = ""
    ax = (report.get("observations") or {}).get("ax_tree")
    if isinstance(ax, dict) and ax.get("available"):
        ax_html = (
            f'<p class="meta">Accessibility tree: {int(ax.get("nodes", 0))} nodes, '
            f'{int(ax.get("interactive", 0))} interactive ({int(ax.get("unnamed_interactive", 0))} unnamed), '
            f'{int(ax.get("headings", 0))} headings ({int(ax.get("empty_headings", 0))} empty), '
            f'{int(ax.get("landmarks", 0))} landmarks.</p>'
        )

    base_html = ""
    if binfo := report.get("baseline"):
        base_html = (
            f'<p class="meta">Baseline diff: {int(binfo["suppressed"])} suppressed, '
            f'{int(binfo["new_count"])} new, {int(binfo["resolved_count"])} no longer listed '
            f'(previous total: {int(binfo["previous_total"])}).</p>'
        )

    scope_text = str(report.get("scope") or "").strip()
    scope_body = ax_html + (f'<p class="meta">{escape(scope_text)}</p>' if scope_text else "")
    scope_html = (
        f'<details class="scope-details"><summary>Scope &amp; advisory limits</summary>{scope_body}</details>'
        if scope_body else ""
    )

    if rows_html:
        tbody = f'<tbody>{"".join(rows_html)}</tbody>'
    else:
        empty = "No new findings after baseline filtering." if base_html else "No measured findings in this report."
        tbody = f'<tbody><tr><td colspan="7">{empty}</td></tr></tbody>'

    overlay_script = ""
    if labels_button:
        overlay_script = """<script>
(() => {
  const labelsBtn = document.getElementById('labels-toggle');
  if (labelsBtn) {
    labelsBtn.addEventListener('click', () => {
      const off = document.body.classList.toggle('ov-off');
      labelsBtn.setAttribute('aria-pressed', String(!off));
    });
  }
  document.querySelectorAll('[data-jump-idx]').forEach(btn => {
    btn.addEventListener('click', () => {
      const idx = btn.dataset.jumpIdx;
      if (document.body.classList.contains('ov-off')) {
        document.body.classList.remove('ov-off');
        if (labelsBtn) labelsBtn.setAttribute('aria-pressed', 'true');
      }
      document.querySelectorAll('.ann-group.is-active').forEach(g => g.classList.remove('is-active'));
      const g = document.querySelector(`.ann-group[data-idx="${idx}"]`);
      if (g) {
        g.parentNode.appendChild(g);
        g.classList.add('is-active');
        const reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
        g.scrollIntoView({block: 'center', behavior: reduced ? 'auto' : 'smooth'});
      }
    });
  });
})();
</script>"""

    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>Foliopsy Report — {escape(str(target))}</title>
<noscript><style>.idx-btn, .toggle-btn {{ display: none !important; }}</style></noscript>
<style>
  *, *::before, *::after {{ box-sizing: border-box; }}
  body {{ font: 14px/1.45 system-ui, -apple-system, sans-serif; margin: 0; padding: 16px; color: #0f172a; background: #f8fafc; }}
  .wrap {{ max-width: 1160px; margin: 0 auto; }}
  h1 {{ font-size: 20px; line-height: 1.2; margin: 0; letter-spacing: -0.015em; }}
  h2 {{ font-size: 15px; line-height: 1.3; margin: 0; }}
  .meta {{ color: #475569; margin: 6px 0 0; font-size: 13px; }}
  .card {{ background: #fff; border: 1px solid #e2e8f0; border-radius: 6px; padding: 14px 16px; margin-bottom: 14px; overflow-wrap: anywhere; }}
  .report-head {{ display: flex; flex-wrap: wrap; align-items: baseline; justify-content: space-between; gap: 6px 14px; }}
  .target-path {{ color: #475569; font-size: 12px; overflow-wrap: anywhere; }}
  .stats {{ display: flex; gap: 8px; flex-wrap: wrap; align-items: center; margin-top: 10px; }}
  .stat {{ padding: 4px 10px; border: 1px solid #cbd5e1; border-radius: 999px; font-weight: 700; font-size: 12px; background: #f8fafc; color: #0f172a; }}
  .scope-details {{ margin-top: 10px; border-top: 1px solid #e2e8f0; padding-top: 8px; }}
  .scope-details summary, details.card > summary {{ cursor: pointer; padding: 5px 0; line-height: 18px; min-height: 28px; }}
  .scope-details summary {{ font-size: 12px; font-weight: 600; color: #475569; }}
  .scope-details summary:hover {{ color: #0f172a; }}
  .sec-head {{ display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 8px 12px; margin-bottom: 10px; }}
  .toggle-btn {{ font: inherit; font-weight: 600; font-size: 12px; padding: 4px 10px; border: 1px solid #cbd5e1; border-radius: 5px; background: #f8fafc; color: #334155; cursor: pointer; }}
  .toggle-btn:hover {{ background: #e2e8f0; color: #0f172a; }}
  .toggle-btn[aria-pressed="true"] {{ background: #0f172a; color: #e2e8f0; border-color: #0f172a; }}
  .idx-btn {{ font: inherit; font-weight: 600; font-size: 12px; min-width: 26px; padding: 3px 6px; border: 1px solid #cbd5e1; border-radius: 4px; background: #f8fafc; color: #0f172a; cursor: pointer; white-space: nowrap; }}
  .idx-btn:hover {{ background: #e2e8f0; }}
  .toggle-btn:focus-visible, .idx-btn:focus-visible, .scope-details summary:focus-visible, details.card > summary:focus-visible {{ outline: 2px solid #0f172a; outline-offset: 2px; }}
  .shot-wrap {{ position: relative; display: inline-block; max-width: 100%; line-height: 0; border: 1px solid #94a3b8; }}
  .shot-wrap img {{ display: block; max-width: 100%; height: auto; }}
  .shot-wrap svg {{ position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; }}
  .ov-off .ov {{ display: none; }}
  .ann-group.is-active rect:first-child {{ stroke-width: 5; fill: rgba(29,78,216,0.16); }}
  table {{ width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums; }}
  th, td {{ text-align: left; vertical-align: top; border-bottom: 1px solid #e2e8f0; padding: 8px; }}
  td {{ overflow-wrap: anywhere; }}
  th {{ background: #f8fafc; font-size: 11px; text-transform: uppercase; letter-spacing: .04em; color: #475569; }}
  .badge {{ display: inline-block; padding: 2px 6px; border-radius: 3px; color: #fff; font-size: 11px; font-weight: 700; white-space: nowrap; }}
  .b-fail {{ background: #b91c1c; }}
  .b-review {{ background: #b45309; }}
  .b-unknown {{ background: #475569; }}
  code {{ font-family: ui-monospace, monospace; font-size: 12px; }}
  @media (max-width: 760px) {{
    body {{ padding: 10px; }}
    .card {{ padding: 12px; }}
    .toggle-btn, .idx-btn {{ min-height: 36px; }}
    #findings thead {{ position: absolute; clip-path: inset(50%); width: 1px; height: 1px; overflow: hidden; }}
    #findings table, #findings tbody, #findings tr, #findings th, #findings td {{ display: block; }}
    #findings tr[data-finding-row] {{ padding: 10px 0; border-bottom: 1px solid #cbd5e1; }}
    #findings td {{ border: 0; padding: 3px 0; }}
    #findings td:first-child br {{ display: none; }}
    #findings td:first-child button {{ margin-left: 6px; }}
    #findings td::before {{ font-weight: bold; }}
    #findings td:first-child:not([colspan])::before {{ content: "Finding "; }}
    #findings td:nth-child(3)::before {{ content: "Rule: "; }}
    #findings td:nth-child(4)::before {{ content: "Element: "; }}
    #findings td:nth-child(5)::before {{ content: "Detection: "; }}
    #findings td:nth-child(6)::before {{ content: "Disposition: "; }}
    #findings td:nth-child(7)::before {{ content: "Next step: "; }}
  }}
  @media (prefers-reduced-motion: reduce) {{ * {{ scroll-behavior: auto !important; transition: none !important; }} }}
</style>
</head>
<body>
<main class="wrap">
<header class="card">
  <div class="report-head">
    <h1>Foliopsy Report</h1>
    <code class="target-path">{escape(str(target))}</code>
  </div>
  {stats_html}
  {base_html}
  {sample_html}
  {scope_html}
</header>
{_ledger_summary(report)}
{shot_html}
{corr_html}
<section class="card" id="findings">
  <div class="sec-head">
    <h2>Findings ({len(rows_html)})</h2>
  </div>
  <p class="meta">Dispositions explain the evidence. They neither change measured statuses and counts nor certify the design.</p>
  <div style="overflow-x:auto" role="region" aria-label="Finding details" tabindex="0">
  <table aria-label="Measured findings">
    <thead><tr><th>#</th><th>Status</th><th>Rule</th><th>Element</th><th>Detection</th><th>Disposition</th><th>Next step</th></tr></thead>
    {tbody}
  </table>
  </div>
</section>
</main>
{overlay_script}
</body>
</html>
"""


def render_compare_report(report: dict, *, screenshots: dict[str, str] | None = None) -> str:
    """Render a self-contained, offline, XSS-safe HTML side-by-side variant comparison report."""
    variants = list(report.get("variants") or ())
    eligible = {
        v["label"] for v in variants
        if v.get("complete") and (v.get("measurement") or v).get("complete")
        and not (v.get("counts") or {}).get("UNKNOWN")
        and not v.get("text_unmeasured") and not v.get("targets_unmeasured")
    }
    pareto = [label for label in (report.get("pareto_frontier") or ()) if label in eligible]
    matrix = list(report.get("rule_matrix") or ())
    brief_path = report.get("brief")
    boundary = str(report.get("epistemic_boundary") or "")
    shots = screenshots if isinstance(screenshots, dict) else {}

    def review_detail(reviews):
        detail = ", ".join(f"{int(n)} {escape(key)}" for key, n in reviews.items() if n)
        return f'<br><span class="muted">{detail}</span>' if detail else ""

    summary_rows = []
    for v in variants:
        label = str(v.get("label") or "")
        counts = v.get("counts") or {}
        slop_n = int(v.get("ai_slop_findings", 0))
        adverse = int(v.get("adverse_ai_slop_findings", slop_n))
        slop_detail = f'<br><span class="muted">{adverse} adverse</span>' if adverse != slop_n else ""
        sample = v.get("measurement") or v
        skipped = sample.get("text_skipped")
        if label not in eligible:
            p_badge = '<span class="badge b-unknown">Ineligible</span><br>Incomplete measurements'
        elif label in pareto:
            p_badge = '<span class="badge b-pareto">Non-dominated</span>'
        else:
            p_badge = "Dominated"
        summary_rows.append(
            "<tr>"
            f"<td><strong>{escape(label)}</strong><br><code class='path'>{escape(str(v.get('target') or ''))}</code></td>"
            f"<td>{int(counts.get('FAIL', 0))}</td>"
            f"<td>{int(counts.get('REVIEW', 0))}{review_detail(sample.get('reviews', {}))}</td>"
            f"<td>{int(counts.get('UNKNOWN', 0))}</td>"
            f"<td>{slop_n}{slop_detail}</td>"
            f'<td>{_coverage(sample, "text_runs", "text_unmeasured")}'
            + (f'<br>Skipped: {int(skipped)}' if skipped is not None else "")
            + '</td>'
            f'<td>{_coverage(sample, "targets", "targets_unmeasured")}</td>'
            f"<td>{p_badge}</td>"
            "</tr>"
        )

    shots_html = ""
    if any(shots.get(str(v.get("label") or "")) for v in variants):
        cards = []
        for v in variants:
            label = str(v.get("label") or "")
            b64 = shots.get(label)
            if not b64:
                continue
            counts = v.get("counts") or {}
            slop_n = int(v.get("ai_slop_findings", 0))
            cards.append(
                '<figure class="variant-card">'
                f'<figcaption><strong>{escape(label)}</strong> '
                f'<span class="pill">FAIL {int(counts.get("FAIL", 0))}</span> '
                f'<span class="pill">REVIEW {int(counts.get("REVIEW", 0))}</span> '
                f'<span class="pill">UNKNOWN {int(counts.get("UNKNOWN", 0))}</span> '
                f'<span class="pill">AI-slop {slop_n}</span></figcaption>'
                f'<img src="data:image/png;base64,{escape(b64)}" alt="Screenshot of {escape(label)}">'
                '</figure>'
            )
        if cards:
            shots_html = (
                '<section class="card">'
                '<h2>Side-by-side previews</h2>'
                f'<div class="variant-grid">{"".join(cards)}</div>'
                '</section>'
            )

    matrix_html = ""
    if matrix:
        head_cells = "".join(f"<th>{escape(str(v.get('label') or ''))}</th>" for v in variants)
        mrows = []
        for row in matrix:
            rid = str(row.get("rule") or "")
            differs = bool(row.get("differs"))
            statuses = row.get("statuses") or {}
            rcounts = row.get("counts") or {}
            reviews = row.get("reviews") or {}
            cells = []
            for v in variants:
                lbl = str(v.get("label") or "")
                st = statuses.get(lbl)
                if (st == "no_fault_observed" and lbl in eligible
                        and ("sampled_rules" not in v or rid in v["sampled_rules"])):
                    cells.append('<td class="muted">No fault observed</td>')
                else:
                    if st not in _SARIF_LEVEL:
                        st = "UNKNOWN"
                    count = f" ({int(rcounts[lbl])})" if rcounts.get(lbl) else ""
                    detail = review_detail(reviews.get(lbl, {}))
                    cells.append(f'<td><span class="badge b-{st.lower()}">{st}{count}</span>{detail}</td>')
            tr_cls = ' class="diff-row"' if differs else ""
            mrows.append(f'<tr{tr_cls}><td><code>{escape(rid)}</code></td>{"".join(cells)}</tr>')
        matrix_html = (
            '<section class="card">'
            '<h2>Rule comparison matrix</h2>'
            '<p class="meta">Highlighted rows differ in status or review breakdown. Counts include all findings for the rule. '
            'UNKNOWN without a count means '
            'there is no comparable measurement for that cell.</p>'
            '<div style="overflow-x:auto" role="region" aria-label="Rule matrix" tabindex="0"><table>'
            f'<thead><tr><th>Rule</th>{head_cells}</tr></thead>'
            f'<tbody>{"".join(mrows)}</tbody>'
            '</table></div></section>'
        )

    brief_html = f'<p class="meta">Brief scope: <code>{escape(str(brief_path))}</code></p>' if brief_path else ""
    pareto_text = ", ".join(escape(lbl) for lbl in pareto) or "none"

    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:,">
<title>Foliopsy Variant Comparison</title>
<style>
  *, *::before, *::after {{ box-sizing: border-box; }}
  body {{ font: 14px/1.45 system-ui, -apple-system, sans-serif; margin: 0; padding: 16px; color: #0f172a; background: #f8fafc; }}
  .wrap {{ max-width: 1200px; margin: 0 auto; }}
  h1 {{ font-size: 20px; line-height: 1.25; margin: 0; }}
  h2 {{ font-size: 15px; line-height: 1.3; margin: 0 0 8px; }}
  .meta {{ color: #475569; margin: 6px 0 0; font-size: 13px; }}
  .card {{ background: #fff; border: 1px solid #cbd5e1; border-radius: 6px; padding: 14px 16px; margin-bottom: 14px; }}
  table {{ width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums; }}
  th, td {{ text-align: left; vertical-align: top; border-bottom: 1px solid #e2e8f0; padding: 8px; }}
  th {{ background: #f8fafc; font-size: 11px; text-transform: uppercase; letter-spacing: .04em; color: #475569; }}
  .diff-row td {{ background: #fefce8; }}
  .muted {{ color: #475569; font-size: 12px; }}
  .path {{ font-size: 11px; color: #475569; overflow-wrap: anywhere; }}
  .badge {{ display: inline-block; padding: 2px 7px; border-radius: 3px; font-size: 11px; font-weight: 700; white-space: nowrap; color: #e2e8f0; }}
  .b-fail {{ background: #991b1b; }}
  .b-review {{ background: #92400e; }}
  .b-unknown {{ background: #475569; }}
  .b-pareto {{ background: #166534; }}
  .pill {{ display: inline-block; padding: 1px 6px; border: 1px solid #cbd5e1; border-radius: 999px; font-size: 11px; font-weight: 600; color: #0f172a; background: #f8fafc; white-space: nowrap; }}
  .variant-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(min(320px, 100%), 1fr)); gap: 14px; margin-top: 10px; }}
  .variant-card {{ margin: 0; border: 1px solid #cbd5e1; border-radius: 6px; overflow: hidden; background: #fff; }}
  .variant-card figcaption {{ padding: 8px 10px; border-bottom: 1px solid #e2e8f0; display: flex; flex-wrap: wrap; align-items: center; gap: 6px; font-size: 13px; }}
  .variant-card img {{ display: block; width: 100%; height: auto; }}
  code {{ font-family: ui-monospace, monospace; font-size: 12px; }}
</style>
</head>
<body>
<main class="wrap">
  <header class="card">
    <h1>Foliopsy Variant Comparison</h1>
    {brief_html}
    <p class="meta">Automated Pareto frontier (FAIL, adverse AI-slop, unresolved REVIEW): <strong>{pareto_text}</strong>.
    Only complete samples without UNKNOWN findings or unmeasured text or controls are eligible.</p>
    <p class="meta">{escape(boundary)}</p>
  </header>
  <section class="card">
    <h2>Variant summary ({len(variants)})</h2>
    <div style="overflow-x:auto" role="region" aria-label="Variant summary" tabindex="0">
    <table>
      <thead><tr><th>Variant</th><th>FAIL</th><th>REVIEW</th><th>UNKNOWN</th><th>AI-slop</th><th>Text measured</th><th>Targets measured</th><th>Pareto (auto)</th></tr></thead>
      <tbody>{"".join(summary_rows) or '<tr><td colspan="8">No variants compared.</td></tr>'}</tbody>
    </table>
    </div>
  </section>
  {shots_html}
  {matrix_html}
</main>
</body>
</html>
"""
