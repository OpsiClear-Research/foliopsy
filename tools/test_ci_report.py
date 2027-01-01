"""Unit and integration tests for ci_report.py (SARIF 2.1.0, baseline diffing, HTML reports) and axcheck.py."""
import asyncio
import base64
import contextlib
import io
import json
from pathlib import Path
import struct
import tempfile
import unittest
from unittest import mock
import zlib

import axcheck
import ci_report
import cli
import cli_analysis
import pagecheck


class CIReportTests(unittest.TestCase):
    def _sample_report(self):
        return {
            "scope": "Test scope",
            "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
            "rules": {
                "color-contrast": {"title": "Contrast", "level": "must", "tier": "tier1", "axiom": "A3", "url": "https://example.invalid/cc"},
                "space-silent-truncation": {"title": "Truncation", "level": "must", "tier": "tier0", "axiom": "A2"},
            },
            "observations": {
                "text_runs": [{"where": "p.bad [childNodes[0]]", "x": 10, "y": 20, "w": 120, "h": 24}],
                "ax_tree": {"available": True, "nodes": 12, "interactive": 2, "unnamed_interactive": 1, "headings": 1, "empty_headings": 0, "landmarks": 1},
            },
            "findings": [
                {"status": "FAIL", "rule": "color-contrast", "where": "p.bad [childNodes[0]]", "observed": "2.1:1", "next": "Darken text."},
                {"status": "REVIEW", "rule": "space-silent-truncation", "audit": "silent-truncation", "where": "div.clip", "observed": "<script>alert(1)</script>", "next": "Wrap text."},
            ],
        }

    def test_sarif_export_structure_and_levels(self):
        sarif = ci_report.to_sarif(self._sample_report(), "index.html", version="1.3.0")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertIn("sarif-2.1.0.json", sarif["$schema"])
        run = sarif["runs"][0]
        self.assertEqual(run["tool"]["driver"]["name"], "Foliopsy")
        self.assertEqual(run["tool"]["driver"]["version"], "1.3.0")
        levels = {r["ruleId"]: r["level"] for r in run["results"]}
        self.assertEqual(levels, {"color-contrast": "error", "space-silent-truncation": "warning"})
        json.dumps(sarif, allow_nan=False)

    def test_baseline_suppresses_known_findings_and_tracks_new_and_resolved(self):
        base = self._sample_report()
        current = self._sample_report()
        current["findings"] = [
            current["findings"][0],
            {"status": "FAIL", "rule": "state-dead-controls", "audit": "dead-control", "where": "a.dead", "observed": "javascript:"},
        ]
        ci_report.apply_baseline(current, base)
        self.assertEqual(len(current["findings"]), 1)
        self.assertEqual(current["findings"][0]["rule"], "state-dead-controls")
        self.assertEqual(current["counts"], {"FAIL": 1, "REVIEW": 0, "UNKNOWN": 0})
        self.assertEqual(current["baseline"], {"previous_total": 2, "suppressed": 1, "new_count": 1, "resolved_count": 1})

    def test_baseline_consumes_identical_occurrences_once(self):
        row = self._sample_report()["findings"][0]
        for old, now in ((1, 2), (2, 1)):
            current = {"findings": [row] * now}
            ci_report.apply_baseline(current, {"findings": [row] * old})
            self.assertEqual(current["findings"], [row] * (now - 1))
            self.assertEqual(current["counts"]["FAIL"], now - 1)
            self.assertEqual(current["baseline"], dict(previous_total=old, suppressed=1, new_count=now - 1, resolved_count=old - 1))

    def test_compact_baseline_tracks_places_without_pinning_text_node_indices(self):
        row = dict(rule="state-accessible-names", audit="button-name", status="FAIL", where="button.a",
                   places=["button.a", "button.b [childNodes[0]]"], state="cart")
        base = cli_analysis.summarize_check_report({"findings": [row]})
        current = {"names": {"button.c": "Save"}, "findings": [
            dict(row, places=["button.a", "button.c", "button.b [childNodes[1]]"], where_label="Add")
        ]}
        ci_report.apply_baseline(current, base)
        self.assertEqual(current["findings"], [dict(row, where="button.c", places=["button.c"], where_label="Save")])
        self.assertEqual(current["baseline"], dict(previous_total=2, suppressed=2, new_count=1, resolved_count=0))

    def test_baseline_distinguishes_live_states_and_supported_exceptions(self):
        review = dict(status="REVIEW", rule="color-contrast", reason="skipped", where="button", state="edit")
        exempt = dict(review, disposition="exempt", disposition_reason="Disabled.")
        new = [review, dict(exempt, state="submit"), dict(exempt, disposition="intentional")]
        current = {"findings": [*new, exempt]}
        ci_report.apply_baseline(current, {"findings": [exempt]})
        self.assertEqual(current["findings"], new)
        self.assertEqual(current["counts"]["REVIEW"], 3)

    def test_html_report_escapes_untrusted_text_and_draws_svg_annotations(self):
        report = self._sample_report()
        html_out = ci_report.render_html_report(report, "page.html", screenshot_b64="AAAA")
        self.assertNotIn("<script>alert(1)</script>", html_out)
        self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", html_out)
        self.assertIn('data:image/png;base64,AAAA', html_out)
        self.assertIn('<rect x="10.0" y="20.0"', html_out)
        self.assertIn("Accessibility tree: 12 nodes", html_out)
        self.assertIn("violation", html_out)
        self.assertIn("unresolved", html_out)

    def test_html_report_renders_detection_and_advisory_corrections_escaped(self):
        report = {
            "scope": "Diagnosis test",
            "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
            "rules": {
                "color-contrast": {"title": "Contrast", "level": "must", "tier": "tier1", "axiom": "A3"},
                "state-target-size": {"title": "Target", "level": "must", "tier": "tier1", "axiom": "A5"},
            },
            "findings": [
                {
                    "status": "FAIL",
                    "rule": "color-contrast",
                    "where": "p.bad",
                    "where_label": 'span.rank “1.”',
                    "observed": "3.54:1",
                    "expected": "at least 4.5:1",
                    "foreground": "#828282",
                    "background": ["#f6f6ef"],
                    "next": "Darken text.",
                },
                {"status": "REVIEW", "rule": "state-target-size", "where": "a.tiny", "observed": "16 px"},
            ],
            "diagnosis": {
                "abduction": {
                    "hypotheses": [
                        {
                            "mechanisms": ["crowded-pointer-targets", "low-contrast-palette"],
                            "labels": ["Crowded targets", "Low contrast"],
                            "remedies": ["Enlarge targets.", "Darken ink."],
                        }
                    ],
                    "candidate_mechanisms": [
                        {
                            "id": "crowded-pointer-targets",
                            "name": "Crowded targets",
                            "covered": ["state-target-size"],
                            "remedy": "Enlarge targets.",
                            "discriminating_test": "Measure hit boxes.",
                        },
                        {
                            "id": "low-contrast-palette",
                            "name": "Low <script>alert(1)</script> contrast",
                            "covered": ["color-contrast"],
                            "remedy": "Darken ink to >= 4.5:1.",
                            "discriminating_test": "Remeasure luminance ratios.",
                        },
                    ],
                }
            },
        }
        html_out = ci_report.render_html_report(report, "diag.html")
        self.assertIn("Detection &amp; proposed corrections (advisory)", html_out)
        self.assertIn("span.rank “1.”", html_out)
        self.assertIn("3.54:1 (limit: at least 4.5:1) [#828282 on #f6f6ef]", html_out)
        self.assertNotIn("<script>alert(1)</script>", html_out)
        self.assertIn("Low &lt;script&gt;alert(1)&lt;/script&gt; contrast", html_out)
        # Mechanism covering FAIL rule sorts before REVIEW-only mechanism.
        self.assertLess(html_out.index("Darken ink to &gt;= 4.5:1."), html_out.index("Enlarge targets."))

    def test_diagnosis_does_not_propose_corrections_for_protected_findings(self):
        report = {
            "findings": [
                {"status": "REVIEW", "rule": "color-contrast", "observed": "2:1",
                 "disposition": "exempt", "disposition_reason": "The button is disabled."},
                {"status": "FAIL", "rule": "state-forms", "observed": "Missing label"},
            ],
            "diagnosis": {"abduction": {
                "hypotheses": [{"mechanisms": ["palette", "labelling"]}],
                "candidate_mechanisms": [
                    {"id": "palette", "covered": ["color-contrast"], "remedy": "Darken the button."},
                    {"id": "labelling", "covered": ["state-forms"], "remedy": "Add a visible label."},
                ],
            }},
        }
        html = ci_report.render_html_report(report, "form.html")
        self.assertNotIn("Darken the button.", html)
        self.assertIn("Add a visible label.", html)
        self.assertIn("The button is disabled.", html)

    def test_axcheck_summary_and_deduplicated_merge(self):
        raw_nodes = [
            {"ignored": False, "role": {"value": "main"}, "name": {"value": "Main"}, "properties": []},
            {"ignored": False, "role": {"value": "button"}, "name": {"value": ""}, "backendDOMNodeId": 42, "properties": [{"name": "focusable", "value": {"value": True}}]},
            {"ignored": False, "role": {"value": "heading"}, "name": {"value": ""}, "backendDOMNodeId": 43, "properties": []},
            {"ignored": True, "role": {"value": "button"}, "name": {"value": ""}, "properties": [{"name": "focusable", "value": {"value": True}}]},
        ]
        summary = axcheck.summarize_ax_nodes(raw_nodes)
        self.assertEqual(summary["nodes"], 3)
        self.assertEqual(summary["interactive"], 1)
        self.assertEqual(summary["landmarks"], 1)
        self.assertEqual(len(summary["unnamed_interactive"]), 1)
        self.assertEqual(len(summary["empty_headings"]), 1)

        report = {"findings": [], "counts": {"FAIL": 0, "REVIEW": 0, "UNKNOWN": 0}, "observations": {}}
        axcheck.merge_ax_findings(report, summary)
        self.assertEqual(report["counts"]["REVIEW"], 2)
        self.assertEqual(report["observations"]["ax_tree"]["unnamed_interactive"], 1)
        # Re-merging should not duplicate ax-* findings.
        axcheck.merge_ax_findings(report, summary)
        self.assertEqual(len(report["findings"]), 2)

    def test_cli_check_sarif_baseline_and_report_end_to_end(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            page = root / "index.html"
            page.write_text("<!doctype html><html lang='en'><title>Test</title><p>Hello</p></html>", encoding="utf-8")
            base_file = root / "baseline.json"
            base_file.write_text(json.dumps({
                "findings": [
                    {"status": "FAIL", "rule": "color-contrast", "where": "p.bad [childNodes[0]]", "observed": "2.1:1"},
                ]
            }), encoding="utf-8")
            out_html = root / "report.html"

            def fake_inspect(*_args, **_kwargs):
                return {
                    "scope": "Synthetic test scope",
                    "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
                    "looks": [],
                    "names": {},
                    "observations": {
                        "text_runs": [
                            {"where": "p.bad [childNodes[0]]", "x": 10, "y": 20, "w": 120, "h": 24},
                            {"where": "div.clip", "x": 30, "y": 60, "w": 200, "h": 32},
                        ],
                    },
                    "findings": [
                        {"status": "FAIL", "rule": "color-contrast", "where": "p.bad [childNodes[0]]", "observed": "2.1:1"},
                        {"status": "REVIEW", "rule": "space-silent-truncation", "audit": "silent-truncation", "where": "div.clip", "observed": "clipped"},
                    ],
                    "_screenshot": "AAAA",
                }

            with mock.patch.object(pagecheck, "inspect_page", side_effect=fake_inspect):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    code = cli.main(["check", str(page), "--sarif"])
                self.assertEqual(code, 1)
                sarif = json.loads(buf.getvalue())
                self.assertEqual(sarif["version"], "2.1.0")
                self.assertEqual(len(sarif["runs"][0]["results"]), 2)

                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    code2 = cli.main(["check", str(page), "--json", "--baseline", str(base_file), "--report", str(out_html)])
                self.assertEqual(code2, 0)
                payload = json.loads(buf2.getvalue())
                self.assertNotIn("_screenshot", payload)
                self.assertEqual(payload["baseline"]["suppressed"], 1)
                self.assertEqual(payload["baseline"]["new_count"], 1)
                self.assertTrue(out_html.exists())
                html_text = out_html.read_text(encoding="utf-8")
                self.assertIn("data:image/png;base64,AAAA", html_text)
                self.assertIn("<rect ", html_text)

    def test_audit_shape_sarif_baseline_and_html_report(self):
        audit_doc = {
            "rules": [
                {"id": "color-contrast", "status": "failed", "title": "Contrast", "remedy": "Darken text", "tier": "tier1", "axiom": "A3"},
                {"id": "type-line-height", "status": "unverified", "title": "Line height", "remedy": "Increase leading"},
            ],
            "counts": {"failed": 1, "unverified": 1},
        }
        sarif = ci_report.to_sarif(audit_doc, "page.html", rules_meta=audit_doc["rules"])
        self.assertEqual(sarif["version"], "2.1.0")
        levels = {r["ruleId"]: r["level"] for r in sarif["runs"][0]["results"]}
        self.assertEqual(levels, {"color-contrast": "error", "type-line-height": "note"})

        html_out = ci_report.render_html_report(audit_doc, "page.html", rules_meta=audit_doc["rules"])
        self.assertIn("color-contrast", html_out)
        self.assertIn("type-line-height", html_out)
        self.assertIn("1 failed, 1 unverified", html_out)
        self.assertIn("No measured findings in this report.", html_out)
        self.assertNotIn("violation", html_out)
        self.assertIn("Darken text", html_out)
        self.assertIn("tier1 A3", html_out)

        prior_audit_doc = {
            "rules": [
                {"id": "color-contrast", "status": "failed", "title": "Contrast"},
            ]
        }
        ci_report.apply_baseline(audit_doc, prior_audit_doc)
        self.assertEqual(len(audit_doc["rules"]), 1)
        self.assertEqual(audit_doc["rules"][0]["id"], "type-line-height")
        self.assertEqual(audit_doc["baseline"], {"previous_total": 1, "suppressed": 1, "new_count": 1, "resolved_count": 0})

    def test_baseline_keeps_new_measurements_under_failed_rules_and_preserves_verdict(self):
        old, new = self._sample_report()["findings"][0], dict(status="FAIL", where="p.new")
        rule = dict(id=old["rule"], status="failed", findings=[old])
        outside = dict(id="state-forms", status="failed")
        current = dict(verdict="failed", rules=[dict(rule, findings=[old, new])], outside_failures=[outside])
        ci_report.apply_baseline(current, dict(rules=[rule], outside_failures=[outside]))
        self.assertEqual(current["rules"][0]["findings"], [dict(new, rule=old["rule"])])
        self.assertEqual(current["outside_failures"], [])
        self.assertEqual(current["verdict"], "failed")
        self.assertEqual(current["baseline"], dict(previous_total=2, suppressed=2, new_count=1, resolved_count=0))

    def test_ledger_failure_does_not_reclassify_nested_measurements(self):
        finding = {
            "rule": "color-contrast", "where": "button", "status": "REVIEW", "observed": "2.1:1",
            "disposition": "exempt", "disposition_reason": "Native <button> is disabled.",
        }
        audit = {"rules": [{"id": "color-contrast", "status": "failed", "findings": [dict(finding, x=float("nan"))]}]}
        html = ci_report.render_html_report(audit, "review.html")
        self.assertIn("1 failed", html)
        self.assertIn("REVIEW: 1", html)
        self.assertIn("Native &lt;button&gt; is disabled.", html)
        self.assertNotIn("violation", html)
        result, = ci_report.to_sarif(audit, "review.html")["runs"][0]["results"]
        self.assertEqual(result["level"], "error")
        self.assertNotIn("disposition", result["properties"])
        self.assertEqual(result["properties"]["findings"], [finding])
        json.dumps(result, allow_nan=False)

    def test_xss_svg_unicode_and_nonfinite_coords_hardened(self):
        payload = '</script><img src=x onerror=alert(1)> " onmouseover="x <svg onload=alert(1)> \u202e中文🚀'
        report = {
            "scope": payload,
            "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
            "rules": {
                "color-contrast": {"title": payload, "level": "must", "tier": "tier1", "axiom": "A3", "url": "https://example.invalid"},
            },
            "observations": {
                "text_runs": [
                    {"where": "p.nan", "x": float("nan"), "y": 10, "w": 50, "h": 20},
                    {"where": "p.inf", "x": float("inf"), "y": 10, "w": 50, "h": 20},
                    {"where": "p.ninf", "x": float("-inf"), "y": 10, "w": 50, "h": 20},
                    {"where": "p.bool", "x": True, "y": False, "w": 50, "h": 20},
                    {"where": "p.neg", "x": -10, "y": -5, "w": 50, "h": 20},
                    {"where": "p.oob", "x": 5000, "y": 9000, "w": 50, "h": 20},
                ],
            },
            "findings": [
                {"status": "FAIL", "rule": "color-contrast", "where": payload, "observed": payload, "next": payload},
                "not-a-dict",
                {"status": "REVIEW", "rule": "color-contrast", "where": "p.nan", "observed": "NaN box"},
            ],
        }
        html_out = ci_report.render_html_report(report, payload, screenshot_b64='AAAA" onerror="alert(1)')
        lowered = html_out.lower()
        self.assertNotIn("<script", lowered)
        self.assertNotIn("<img src=x", lowered)
        self.assertNotIn('onmouseover="', lowered)
        self.assertNotIn("<svg onload", lowered)
        self.assertNotIn('" onerror="', lowered)
        self.assertIn("&lt;img src=x onerror=alert(1)&gt;", html_out)
        self.assertIn('data:image/png;base64,AAAA&quot; onerror=&quot;alert(1)', html_out)
        self.assertNotIn("NaN", html_out.split("<svg ")[1].split("</svg>")[0])
        self.assertNotIn("Infinity", html_out.split("<svg ")[1].split("</svg>")[0])
        self.assertIn("中文🚀", html_out)
        json.dumps(ci_report.to_sarif(report, payload, version="1.3.0"), allow_nan=False)

    def test_cli_bad_baseline_and_existing_report_exit_2(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            page = root / "index.html"
            page.write_text("<!doctype html><html lang='en'><title>T</title><p>Hi</p></html>", encoding="utf-8")
            fake = {
                "scope": "s", "counts": {"FAIL": 0, "REVIEW": 0, "UNKNOWN": 0},
                "looks": [], "names": {}, "observations": {}, "findings": [],
            }
            for idx, body in enumerate(("{bad", "[1, 2]", "null")):
                bad_base = root / f"bad-{idx}.json"
                bad_base.write_text(body, encoding="utf-8")
                with mock.patch.object(pagecheck, "inspect_page", return_value=dict(fake)):
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        code = cli.main(["check", str(page), "--baseline", str(bad_base), "--json"])
                    self.assertEqual(code, 2, f"baseline body {body!r} returned {code}")

            existing = root / "exists.html"
            existing.write_text("old", encoding="utf-8")
            with mock.patch.object(pagecheck, "inspect_page", return_value=dict(fake)):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    code = cli.main(["check", str(page), "--report", str(existing), "--json"])
                self.assertEqual(code, 2)
            self.assertEqual(existing.read_text(encoding="utf-8"), "old")

    def test_malformed_ax_tree_degrades_gracefully(self):
        for bad_nodes in (None, "bad", 123, [], [{}], [{"ignored": True, "role": {"value": "button"}}],
                          [{"role": {"value": 42}}], [{"role": {"value": " "}}],
                          [None, "x", {"role": 42, "name": [], "properties": ["bad", {"name": "focusable", "value": "no"}]}]):
            summary = axcheck.summarize_ax_nodes(bad_nodes)
            self.assertFalse(summary["available"])
            self.assertEqual(summary["unnamed_interactive"], [])

        async def _check_all():
            async def send_none(_method, _params=None):
                return None

            async def send_str(_method, _params=None):
                return "not-a-dict"

            async def send_boom(_method, _params=None):
                raise RuntimeError("CDP disconnected")

            async def send_empty(_method, _params=None):
                return {"nodes": []}

            async def send_odd_attrs(method, _params=None):
                if method == "Accessibility.getFullAXTree":
                    return {"nodes": [{"ignored": False, "role": {"value": "button"}, "name": {"value": ""}, "backendDOMNodeId": 7, "properties": [{"name": "focusable", "value": {"value": True}}]}]}
                return {"node": {"localName": "button", "attributes": ["id"]}}

            for fn in (send_none, send_str, send_boom, send_empty):
                res = await axcheck.inspect_ax_tree(fn)
                self.assertFalse(res["available"])

            res_odd = await axcheck.inspect_ax_tree(send_odd_attrs)
            self.assertTrue(res_odd["available"])
            self.assertEqual(len(res_odd["unnamed_interactive"]), 1)
            self.assertIn("button [ax:button:7]", res_odd["unnamed_interactive"][0]["where"])

        asyncio.run(_check_all())

    def test_axcheck_gap_preserves_dom_fault_and_independent_ax_observations(self):
        import measurement

        dom = dict(status="FAIL", rule="state-accessible-names", audit="button-name", where="button")
        report = dict(findings=[dom], counts=dict(FAIL=1, REVIEW=0, UNKNOWN=0, complete=True,
                                                  text_runs=1, text_unmeasured=0, targets=1, targets_unmeasured=0))
        axcheck.merge_ax_findings(report, None)
        self.assertTrue(measurement.summarize(report)["complete"])
        partial = axcheck.summarize_ax_nodes([{}, {"role": {"value": "heading"}, "name": {"value": ""}}])
        axcheck.merge_ax_findings(report, partial)
        axcheck.merge_ax_findings(report, partial)
        summary = measurement.summarize(report)
        self.assertFalse(report["counts"]["complete"])
        self.assertEqual(report["counts"]["UNKNOWN"], 1)
        self.assertEqual(summary["counts"], dict(FAIL=1, REVIEW=1, UNKNOWN=1))
        self.assertEqual(summary["gaps"], [dict(reason="ax-unavailable", count=1, states=[])])
        self.assertIn(dom, report["findings"])
        self.assertIn("ax-empty-heading", {row["audit"] for row in report["findings"]})
        gap, = [row for row in report["findings"] if row["status"] == "UNKNOWN"]
        self.assertEqual(gap["rule"], "state-accessible-names")
        self.assertNotIn("reason", gap)
        self.assertIn("Chrome", gap["next"])

    def test_axcheck_empty_tree_leaves_ui_capture_incomplete(self):
        import ui_extract
        import ui_model

        raw = dict(root_id="root", nodes=[dict(id="root", kind="UISurface")], edges=[])
        snapshot, *_ = ui_extract._snapshot_from_raw(raw, "checkout", ax_summary=axcheck.summarize_ax_nodes([]))
        report = ui_model.audit_ui_model([snapshot], adopted_rules=ui_model.UI_MODEL_RULES)
        self.assertFalse(report["counts"]["complete"])
        self.assertEqual(report["counts"]["UNKNOWN"], 1)
        gap, = [row for row in report["findings"] if row["status"] == "UNKNOWN"]
        self.assertEqual((gap["state"], gap["audit"]), ("checkout", "ax-unavailable"))
        self.assertNotIn("reason", gap)

    @staticmethod
    def _solid_png_b64(w, h, pixel=b"\xff\xff\xff", *, changed=None):
        def _png_chunk(tag: bytes, data: bytes) -> bytes:
            crc = zlib.crc32(tag + data) & 0xFFFFFFFF
            return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)

        ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
        raw = (b"\x00" + pixel * w) * h
        if changed is not None:
            x, y = changed
            raw = bytearray(raw)
            raw[y * (1 + 3 * w) + 1 + 3 * x] ^= 1
        png = b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", ihdr) + _png_chunk(b"IDAT", zlib.compress(raw, 1)) + _png_chunk(b"IEND", b"")
        return base64.b64encode(png).decode("ascii")

    def test_html_report_svg_overlay_aligns_and_separates_colocated_badges(self):
        shot_b64 = self._solid_png_b64(1280, 800)

        report = {
            "scope": "Overlay alignment check",
            "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
            "rules": {
                "color-contrast": {"title": "Contrast", "level": "must", "tier": "tier1", "axiom": "A3"},
                "state-target-size": {"title": "Target size", "level": "must", "tier": "tier1", "axiom": "A5"},
            },
            "observations": {
                "text_runs": [
                    {"where": "header > nav > a.item", "x": 100, "y": 60, "w": 180, "h": 40},
                ],
            },
            "findings": [
                {"status": "FAIL", "rule": "color-contrast", "where": "header > nav > a.item", "observed": "2.1:1"},
                {"status": "REVIEW", "rule": "state-target-size", "where": "header > nav > a.item", "observed": "16 px tall"},
            ],
        }
        # Also verify 3-digit badge width expands beyond 22 px.
        many = {
            "scope": "Badge width",
            "counts": {"FAIL": 105, "REVIEW": 0, "UNKNOWN": 0},
            "observations": {"text_runs": [{"where": "p.last", "x": 40, "y": 40, "w": 100, "h": 20}]},
            "findings": [{"status": "FAIL", "rule": "color-contrast", "where": f"p.r{i}", "observed": "2:1"} for i in range(104)]
            + [{"status": "FAIL", "rule": "color-contrast", "where": "p.last", "observed": "2:1"}],
        }
        many_html = ci_report.render_html_report(many, "many.html", screenshot_b64=shot_b64)
        self.assertIn('width="30.5" height="18"', many_html)
        self.assertIn(">105</text>", many_html)

        html_out = ci_report.render_html_report(report, "align.html", screenshot_b64=shot_b64)
        self.assertIn('preserveAspectRatio="none"', html_out)

        from playwright.sync_api import sync_playwright

        with tempfile.TemporaryDirectory() as tmp:
            page_path = Path(tmp) / "report.html"
            page_path.write_text(html_out, encoding="utf-8")
            with sync_playwright() as p:
                browser = p.chromium.launch(channel="chrome", chromium_sandbox=True)
                try:
                    for vw, vh in ((1920, 1000), (390, 844)):
                        page = browser.new_page(viewport={"width": vw, "height": vh})
                        try:
                            page.goto(page_path.as_uri())
                            metrics = page.evaluate("""() => {
                                const img = document.querySelector('.shot-wrap img').getBoundingClientRect();
                                const svg = document.querySelector('.shot-wrap svg').getBoundingClientRect();
                                const rects = [...document.querySelectorAll('.shot-wrap svg rect')].map(r => {
                                    const b = r.getBoundingClientRect();
                                    return {x: b.x, y: b.y, w: b.width, h: b.height, attrX: Number(r.getAttribute('x'))};
                                });
                                return {
                                    img: {x: img.x, y: img.y, w: img.width, h: img.height},
                                    svg: {x: svg.x, y: svg.y, w: svg.width, h: svg.height},
                                    rects,
                                };
                            }""")
                            for key in ("x", "y", "w", "h"):
                                self.assertAlmostEqual(
                                    metrics["img"][key], metrics["svg"][key], delta=1.5,
                                    msg=f"viewport {vw}x{vh} {key}: img={metrics['img']} svg={metrics['svg']}",
                                )
                            scale_x = metrics["img"]["w"] / 1280.0
                            scale_y = metrics["img"]["h"] / 800.0
                            first = metrics["rects"][0]
                            self.assertAlmostEqual(first["x"] - metrics["img"]["x"], 100.0 * scale_x, delta=2.0)
                            self.assertAlmostEqual(first["y"] - metrics["img"]["y"], 60.0 * scale_y, delta=2.0)
                            self.assertAlmostEqual(first["w"], 180.0 * scale_x, delta=2.0)
                            self.assertAlmostEqual(first["h"], 40.0 * scale_y, delta=2.0)
                            # Co-located badges (rects[1] and rects[3]) must not share the same x.
                            self.assertGreater(metrics["rects"][3]["attrX"], metrics["rects"][1]["attrX"])
                        finally:
                            page.close()
                finally:
                    browser.close()

    def test_full_page_dimensions_and_element_boxes_rendering(self):
        # Craft minimal PNG header 1280x2400.
        png_ihdr = b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR" + struct.pack(">IIBBBBB", 1280, 2400, 8, 2, 0, 0, 0) + struct.pack(">I", 0)
        b64_png = base64.b64encode(png_ihdr).decode("ascii")
        self.assertEqual(ci_report._image_dimensions(b64_png), (1280, 2400))

        # Craft minimal WebP VP8X header 1280x1600.
        vp8x = b"RIFF" + struct.pack("<I", 22) + b"WEBPVP8X" + struct.pack("<I", 10) + b"\x00\x00\x00\x00" + (1279).to_bytes(3, "little") + (1599).to_bytes(3, "little")
        b64_webp = base64.b64encode(vp8x).decode("ascii")
        self.assertEqual(ci_report._image_dimensions(b64_webp), (1280, 1600))

        report = {
            "scope": "Static check.",
            "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
            "observations": {
                "element_boxes": {
                    "html > body > input": {"x": 20, "y": 1400, "w": 240, "h": 40},
                },
            },
            "findings": [
                {"status": "FAIL", "rule": "color-contrast", "where": "html > body > input", "observed": "2.1:1", "next": "Darken."},
                {"status": "REVIEW", "rule": "state-forms", "where": "html > body > input", "observed": "No label", "next": "Add label."},
            ],
        }
        html_out = ci_report.render_html_report(
            report,
            "specimen.html",
            screenshot_b64=b64_webp,
            screenshot_size=(1280, 1600),
            screenshot_mime="image/webp",
        )
        self.assertIn('id="labels-toggle"', html_out)
        self.assertIn('class="el-label"', html_out)
        self.assertIn("Scope &amp; advisory limits", html_out)
        self.assertIn('y="1400.0"', html_out)
        self.assertIn("data:image/webp;base64,", html_out)
        self.assertIn("white-space: nowrap;", html_out)
        self.assertNotIn('id="curtain-handle"', html_out)
        self.assertNotIn('role="slider"', html_out)

    def test_baseline_suppression_cannot_turn_incomplete_measurements_into_no_fault(self):
        report = self._sample_report()
        report["findings"].append(dict(status="UNKNOWN", rule="color-contrast", where="document", reason="media"))
        report["counts"].update(UNKNOWN=1, complete=False, text_runs=2, text_unmeasured=1, text_skipped=0,
                                targets=2, targets_unmeasured=0)
        report["measurement"] = {
            "counts": dict(FAIL=1, REVIEW=1, UNKNOWN=1), "complete": False, "status": "failed",
            "gaps": [{"reason": "media", "count": 1, "states": []}],
            "text_runs": 2, "text_unmeasured": 1, "text_skipped": 0, "targets": 2, "targets_unmeasured": 0,
        }
        ci_report.apply_baseline(report, {"findings": report["findings"]})
        html = ci_report.render_html_report(report, "page")
        self.assertIn("Full sample before filtering:</strong> FAIL 1 · REVIEW 1 · UNKNOWN 1", html)
        self.assertIn("Incomplete evidence", html)
        self.assertIn("Evidence gaps:</strong> media", html)
        self.assertIn("New findings only", html)
        self.assertIn("3 suppressed", html)
        self.assertIn("No new findings after baseline filtering.", html)
        self.assertNotIn("No measured findings in this report.", html)

    @staticmethod
    def _reviewed_step():
        image = {"size": [20, 10], "sha256": "a" * 64}
        light = dict(before=image, after=image, different_pixels=0, compared_pixels=200)
        dark = dict(light, after={"size": [20, 12], "sha256": "b" * 64}, different_pixels=3)
        return dict(before=dict(FAIL=2, REVIEW=1, UNKNOWN=1), after=dict(FAIL=1, REVIEW=1, UNKNOWN=1),
                    visuals=dict(light=light, dark=dark), regressions=[])

    def test_render_compare_report_marks_unknown_and_incomplete_variants_ineligible(self):
        variants = [
            {"label": "missing", "complete": False, "counts": {"FAIL": 0, "UNKNOWN": 1}},
            {"label": "text", "complete": False, "counts": {"FAIL": 0}, "text_unmeasured": 1},
            {"label": "targets", "complete": False, "counts": {"FAIL": 0}, "targets_unmeasured": 1},
        ]
        report = {
            "variants": variants,
            "pareto_frontier": [],
            "rule_matrix": [{
                "rule": "color-contrast", "statuses": {"missing": "UNKNOWN", "text": "UNKNOWN", "targets": "no_fault_observed"},
                "counts": {"missing": 1, "text": 1, "targets": 0}, "differs": True,
            }],
        }
        html = ci_report.render_compare_report(report)
        self.assertEqual(html.count(">Ineligible</span>"), 3)
        self.assertEqual(html.count(">UNKNOWN (1)</span>"), 2)
        self.assertNotIn("No fault observed", html)
        self.assertIn(">UNKNOWN</span>", html)
        self.assertNotIn("UNKNOWN (0)", html)
        self.assertIn("not recorded", html)
        self.assertIn("<strong>none</strong>", html)
        self.assertNotIn("Non-dominated", html)

    def test_compare_does_not_turn_an_unsampled_rule_into_no_fault(self):
        report = {
            "variants": [
                {"label": "sampled", "complete": True, "sampled_rules": ["state-focus-order"]},
                {"label": "not sampled", "complete": True, "sampled_rules": []},
            ],
            "rule_matrix": [{
                "rule": "state-focus-order",
                "statuses": {"sampled": "no_fault_observed", "not sampled": "no_fault_observed"},
                "counts": {"sampled": 0, "not sampled": 0},
            }],
        }
        html = ci_report.render_compare_report(report)
        self.assertEqual(html.count("No fault observed"), 1)
        self.assertEqual(html.count(">UNKNOWN</span>"), 1)
        self.assertNotIn("UNKNOWN (0)", html)

    def test_render_compare_report_escapes_and_highlights_diffs(self):
        rep = {
            "brief": "brief.yaml",
            "pareto_frontier": ["a.html"],
            "epistemic_boundary": "Advisory only.",
            "variants": [
                {
                    "label": "a.html",
                    "target": "a.html",
                    "complete": True,
                    "counts": {"FAIL": 0, "REVIEW": 0, "UNKNOWN": 0},
                    "ai_slop_findings": 0,
                    "text_runs": 4,
                    "text_unmeasured": 0,
                    "targets": 2,
                    "targets_unmeasured": 0,
                },
                {
                    "label": "<script>b</script>",
                    "target": "b.html",
                    "complete": True,
                    "counts": {"FAIL": 1, "REVIEW": 1, "UNKNOWN": 0},
                    "ai_slop_findings": 1,
                    "text_runs": 4,
                    "text_unmeasured": 0,
                    "targets": 2,
                    "targets_unmeasured": 0,
                },
            ],
            "rule_matrix": [
                {
                    "rule": "state-placeholder-content",
                    "statuses": {"a.html": "no_fault_observed", "<script>b</script>": "FAIL"},
                    "counts": {"a.html": 0, "<script>b</script>": 1},
                    "differs": True,
                }
            ],
        }
        html_out = ci_report.render_compare_report(rep, screenshots={"a.html": "AAAA"})
        self.assertNotIn("<script>b</script>", html_out)
        self.assertIn("&lt;script&gt;b&lt;/script&gt;", html_out)
        self.assertIn("Non-dominated", html_out)
        self.assertIn('class="diff-row"', html_out)
        self.assertIn("data:image/png;base64,AAAA", html_out)
        self.assertIn("white-space: nowrap;", html_out)

    def test_axcheck_shadow_dom_controls_and_headings_bypass_light_dom_dedup(self):
        # Light-DOM unnamed control stays deduplicated when link-name is already reported.
        light_only = {
            "available": True, "nodes": 5, "interactive": 1, "landmarks": 0, "headings": 1,
            "unnamed_interactive": [{"role": "link", "where": "a [ax:link:10]", "backend_id": 10}],
            "empty_headings": [{"role": "heading", "where": "h2 [ax:heading:11]", "backend_id": 11}],
        }
        report_light = {
            "findings": [
                {"status": "FAIL", "rule": "state-accessible-names", "audit": "link-name", "where": "a"},
                {"status": "FAIL", "rule": "state-semantic-structure", "audit": "empty-heading", "where": "h2"},
            ],
            "counts": {"FAIL": 2, "REVIEW": 0, "UNKNOWN": 0},
            "observations": {},
        }
        axcheck.merge_ax_findings(report_light, light_only)
        audits_light = {f.get("audit") for f in report_light["findings"]}
        self.assertNotIn("ax-unnamed-control", audits_light)
        self.assertNotIn("ax-empty-heading", audits_light)
        self.assertEqual(report_light["counts"]["REVIEW"], 0)

        # Shadow DOM unnamed control & empty heading must STILL surface alongside light-DOM audits.
        mixed = {
            "available": True, "nodes": 8, "interactive": 2, "landmarks": 0, "headings": 2,
            "unnamed_interactive": [
                {"role": "link", "where": "a [ax:link:10]", "backend_id": 10},
                {"role": "button", "where": "button [ax:button:20]", "backend_id": 20, "in_shadow": True},
            ],
            "empty_headings": [
                {"role": "heading", "where": "h2 [ax:heading:11]", "backend_id": 11},
                {"role": "heading", "where": "h3 [ax:heading:21]", "backend_id": 21, "in_shadow": True},
            ],
        }
        report_mixed = {
            "findings": [
                {"status": "FAIL", "rule": "state-accessible-names", "audit": "link-name", "where": "a"},
                {"status": "FAIL", "rule": "state-semantic-structure", "audit": "empty-heading", "where": "h2"},
            ],
            "counts": {"FAIL": 2, "REVIEW": 0, "UNKNOWN": 0},
            "observations": {},
        }
        axcheck.merge_ax_findings(report_mixed, mixed)
        by_audit = {f.get("audit"): f for f in report_mixed["findings"]}
        self.assertIn("ax-unnamed-control", by_audit)
        self.assertEqual(by_audit["ax-unnamed-control"]["count"], 1)
        self.assertEqual(by_audit["ax-unnamed-control"]["places"], ["button [ax:button:20]"])
        self.assertIn("shadow DOM", by_audit["ax-unnamed-control"]["observed"])
        self.assertIn("ax-empty-heading", by_audit)
        self.assertEqual(by_audit["ax-empty-heading"]["count"], 1)
        self.assertEqual(by_audit["ax-empty-heading"]["places"], ["h3 [ax:heading:21]"])
        self.assertIn("shadow DOM", by_audit["ax-empty-heading"]["observed"])
        self.assertEqual(report_mixed["counts"]["REVIEW"], 2)

    def test_axcheck_chrome_detects_declarative_shadow_dom_without_double_counting_light_dom(self):
        from test_pagecheck import shared_chrome

        wait, browser = shared_chrome()
        ctx = wait(browser.new_context(offline=True, java_script_enabled=False))
        try:
            page = wait(ctx.new_page())
            send = wait(ctx.new_cdp_session(page)).send
            wait(page.set_content(
                '<!doctype html><html lang="en"><body>'
                '<a href="#x"></a>'
                '<h2></h2>'
                '<div id="host"><template shadowrootmode="open">'
                '<button id="shadow-btn"></button>'
                '<h3 id="shadow-h"></h3>'
                '</template></div>'
                '</body></html>'
            ))
            summary = wait(axcheck.inspect_ax_tree(send))
            self.assertTrue(summary["available"])
            shadow_btns = [x for x in summary["unnamed_interactive"] if x.get("in_shadow")]
            light_links = [x for x in summary["unnamed_interactive"] if not x.get("in_shadow")]
            shadow_hs = [x for x in summary["empty_headings"] if x.get("in_shadow")]
            self.assertTrue(shadow_btns, f"expected shadow button in {summary['unnamed_interactive']}")
            self.assertTrue(light_links, f"expected light link in {summary['unnamed_interactive']}")
            self.assertTrue(shadow_hs, f"expected shadow heading in {summary['empty_headings']}")

            report = {
                "findings": [
                    {"status": "FAIL", "rule": "state-accessible-names", "audit": "link-name", "where": "a"},
                    {"status": "FAIL", "rule": "state-semantic-structure", "audit": "empty-heading", "where": "h2"},
                ],
                "counts": {"FAIL": 2, "REVIEW": 0, "UNKNOWN": 0},
                "observations": {},
            }
            axcheck.merge_ax_findings(report, summary)
            by_audit = {f.get("audit"): f for f in report["findings"]}
            self.assertIn("ax-unnamed-control", by_audit)
            self.assertIn("shadow DOM", by_audit["ax-unnamed-control"]["observed"])
            self.assertEqual(by_audit["ax-unnamed-control"]["count"], len(shadow_btns))
            self.assertIn("ax-empty-heading", by_audit)
            self.assertEqual(by_audit["ax-empty-heading"]["count"], len(shadow_hs))
        finally:
            wait(ctx.close())


if __name__ == "__main__":
    unittest.main()
