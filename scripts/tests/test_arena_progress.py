import importlib.util
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET

SPEC = importlib.util.spec_from_file_location("arena_progress", Path(__file__).resolve().parents[1] / "arena_progress.py")
progress = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(progress)


class ArenaProgress(unittest.TestCase):
    def data(self, raw=False, supplemental=()):
        rows = [dict(row=i, rule=f"rule {i}", section="Bool" if i < 3 else "BV") for i in range(1, 4)]
        rounds = [dict(round="first", timestamp="one", revision="1234567890", checked_rows=[1]),
                  dict(round="second", timestamp="two", revision="abcdef1234", checked_rows=[1, 2],
                       producer_certified_rows=[2], producer_partial_rows=[])]
        artifacts = {key: key for key in (".proof", ".source.smt2", ".actual.smt2", ".expected.smt2")}
        cases = [dict(row=r["row"], rule=r["rule"], status="PASS",
                      pulse="ACCEPT" if r["row"] < 3 else "PARTIAL",
                      pending=0 if r["row"] < 3 else 2, artifacts_sha256=artifacts) for r in rows]
        external = dict(matrix_sha256=progress.matrix_identity(rows, external=True), timestamp="outside",
                        cases=[dict(row=1, native_sha256=artifacts, carcara=dict(outcome="SUCCESS"),
                                    sea=dict(outcome="FAILURE")),
                               dict(row=2, native_sha256={".proof": "different"}, carcara=dict(outcome="SUCCESS"))])
        history = dict(matrix_sha256=progress.matrix_identity(rows), rounds=rounds)
        results = dict(pulse_timestamp="two", cases=cases)
        if raw:
            return rows, history, results, external
        return progress.build_data(rows, history, results, external, supplemental=supplemental)

    def supplemental(self):
        return progress.supplemental_rows(
            "| Evidence ID | Guarded rewrite / proof case | Native evidence |\n"
            "|---|---|---|\n"
            "| FP-N01 | IEEE conversion | `fp_to_fp_ieee` |\n"
            "| FACTOR-N01 | Common factor | `factor_rules` |\n\n"
            "| Evidence ID | Guarded rewrite / proof case | F* semantic evidence |\n"
            "|---|---|---|\n"
            "| ARITH-S01 | Left-fold division | `Z3.Arith.NaryDivision` |\n")

    def test_supplemental_evidence_does_not_inflate_measured_coverage(self):
        data = self.data(supplemental=self.supplemental())
        self.assertEqual(len(data["nodes"]), 3)
        self.assertEqual(data["rounds"][-1]["checked_rows"], [1, 2])
        self.assertEqual([item["id"] for item in data["supplemental"]],
                         ["FP-N01", "FACTOR-N01", "ARITH-S01"])
        self.assertEqual(progress.supplemental_state(data["supplemental"][0], True), "NATIVE")
        self.assertEqual(progress.supplemental_state(data["supplemental"][2], True), "SEMANTIC")
        self.assertEqual(progress.supplemental_state(data["supplemental"][0], False), "UNKNOWN")
        self.assertIn("2 native proof cases", progress.supplemental_summary(data, True))
        self.assertIn("1 semantic foundation", progress.supplemental_summary(data, True))
        self.assertIn("not recorded", progress.supplemental_summary(data, False))
        svg = ET.fromstring(progress.render_svg(data))
        evidence = svg.findall(".//{http://www.w3.org/2000/svg}g[@data-evidence]")
        self.assertEqual([node.attrib["data-evidence"] for node in evidence],
                         ["FP-N01", "FACTOR-N01", "ARITH-S01"])
        self.assertIn("ARITH-S01", progress.render_html(data))
        self.assertNotEqual(progress.COLORS["NATIVE"], progress.COLORS["ACCEPT"])
        self.assertNotEqual(progress.COLORS["SEMANTIC"], progress.COLORS["producer"])

    def test_supplemental_inventory_rejects_duplicate_or_malformed_rows(self):
        header = "| Evidence ID | Guarded rewrite / proof case | Native evidence |\n"
        row = "| FP-N01 | IEEE conversion | native proof |\n"
        with self.assertRaisesRegex(ValueError, "Duplicate supplemental"):
            progress.supplemental_rows(header + row + row)
        with self.assertRaisesRegex(ValueError, "supplemental.*shape"):
            progress.supplemental_rows(header + "| FP-N01 | missing evidence |\n")

    def test_supplemental_rules_join_their_existing_theory_cluster(self):
        rows, history, results, external = self.data(raw=True)
        theory = "Arithmetic / polynomial rewrites"
        rows[2]["section"] = theory
        supplemental = [dict(id="ARITH-S02", rule="Equality isolation", evidence="checker unit proof",
                             status="SEMANTIC", theory_name=theory)]
        data = progress.build_data(rows, history, results, external, supplemental=supplemental)
        item = data["supplemental"][0]
        group = data["theories"].index(theory)
        self.assertEqual(item["theory"], group)
        cx, cy = 195 + group % 4 * 365, 302 + group // 4 * 220
        self.assertLess(((item["x"] - cx) / 160) ** 2 + ((item["y"] - cy) / 83) ** 2, 1)
        self.assertNotIn((item["x"], item["y"]), [(n["x"], n["y"]) for n in data["nodes"]])
        self.assertEqual(data["height"], self.data()["height"])
        self.assertEqual(data["rounds"][-1]["checked_rows"], [1, 2])
        svg = progress.render_svg(data)
        self.assertNotIn("Supplemental rule evidence - separate", svg)
        self.assertIn('data-evidence="ARITH-S02"', svg)
        self.assertIn("In-cluster evidence", progress.render_html(data))

    def test_bv_semantic_evidence_stays_outside_replay_counts(self):
        supplemental = progress.supplemental_rows(
            "| Evidence ID | Guarded rewrite / proof case | F* semantic evidence |\n"
            "|---|---|---|\n"
            "| BV-S01 | Left-fold subtraction | `Z3.Bv.NarySubtraction` |\n")
        data = self.data(supplemental=supplemental)
        self.assertEqual(len(data["nodes"]), 3)
        self.assertEqual(data["rounds"][-1]["checked_rows"], [1, 2])
        self.assertEqual(data["supplemental"][0]["theory_name"], "Bit-vector rewrites")
        self.assertEqual(progress.supplemental_state(data["supplemental"][0], True), "SEMANTIC")
        self.assertEqual(progress.supplemental_state(data["supplemental"][0], False), "UNKNOWN")
        self.assertIn("BV-S01", progress.render_html(data))

    def test_bv_native_rules_are_not_semantic_foundations_or_replay_accepts(self):
        supplemental = progress.supplemental_rows(
            "| Evidence ID | Guarded rewrite / proof case | Native evidence |\n"
            "|---|---|---|\n"
            "| BV-N01 | Modular equality collection | `prioritized_bv_gaps` |\n"
            "| BV-N02 | Disjoint field packing | `prioritized_bv_gaps` |\n")
        data = self.data(supplemental=supplemental)
        self.assertEqual(len(data["nodes"]), 3)
        self.assertEqual(data["rounds"][-1]["checked_rows"], [1, 2])
        self.assertTrue(all(n["status"] == "NATIVE" for n in data["supplemental"]))
        self.assertTrue(all(progress.supplemental_state(n, False) == "UNKNOWN"
                            for n in data["supplemental"]))
        self.assertIn("2 native proof cases", progress.supplemental_summary(data, True))
        svg = ET.fromstring(progress.render_svg(data))
        self.assertEqual(len(svg.findall(".//{http://www.w3.org/2000/svg}g[@data-evidence]")), 2)

    def test_inconsistent_measurements_are_rejected(self):
        rows, history, results, external = self.data(raw=True)
        results["cases"][1]["pending"] = 1
        with self.assertRaisesRegex(ValueError, "checked rows disagree"):
            progress.build_data(rows, history, results, external)
        results["cases"][1]["pending"] = 0
        history["rounds"][0]["checked_rows"].append(99)
        with self.assertRaisesRegex(ValueError, "Unknown matrix rows"):
            progress.build_data(rows, history, results, external)

    def test_only_recorded_history_is_replayed(self):
        data = self.data()
        node = data["nodes"][2]
        self.assertEqual(progress.node_state(node, data["rounds"][0], False), ("UNKNOWN", "unknown"))
        self.assertEqual(progress.node_state(node, data["rounds"][-1], True), ("PARTIAL", "none"))
        self.assertEqual(progress.node_state(data["nodes"][1], data["rounds"][-1], True), ("ACCEPT", "full"))
        data["rounds"][-1]["producer_partial_rows"] = None
        self.assertEqual(progress.node_state(node, data["rounds"][-1], True), ("PARTIAL", "unknown"))
        self.assertEqual(progress.node_state(data["nodes"][1], data["rounds"][-1], True), ("ACCEPT", "full"))

    def test_implementation_and_checker_gains_are_distinct(self):
        data = self.data()
        data["rounds"][0].update(producer_certified_rows=[], producer_partial_rows=[2])
        summary = progress.certification_summary(data, 1)
        self.assertIn("implementations: 1 (+1/-0) full, 0 (+0/-1) partial", summary)
        self.assertIn("Checker ACCEPT: 2 (+1/-0)", summary)
        self.assertIn(summary, progress.render_svg(data))
        del data["rounds"][0]["producer_certified_rows"]
        self.assertIn("implementations: unrecorded", progress.certification_summary(data, 0))

    def test_arithmetic_history_is_bound_to_measured_rows(self):
        rows, history, results, external = self.data(raw=True)
        rows[2]["section"] = "Arithmetic / polynomial rewrites"
        latest = history["rounds"][-1]
        latest.update(arithmetic_checked_rows=[], arithmetic_partial=1, arithmetic_unavailable=0)
        data = progress.build_data(rows, history, results, external)
        self.assertEqual(data["rounds"][-1]["arithmetic_partial"], 1)
        self.assertIsNone(data["rounds"][0]["arithmetic_partial"])
        latest["arithmetic_checked_rows"] = [3]
        with self.assertRaisesRegex(ValueError, "Arithmetic checked rows"):
            progress.build_data(rows, history, results, external)
        latest["arithmetic_checked_rows"] = []
        latest["arithmetic_partial"] = 0
        with self.assertRaisesRegex(ValueError, "arithmetic_partial disagrees"):
            progress.build_data(rows, history, results, external)

    def test_producer_snapshot_retains_the_dated_replay(self):
        rows, history, results, external = self.data(raw=True)
        history["rounds"].append(dict(round="producer", timestamp="three", replay_timestamp="two",
                                     revision="new", checked_rows=[1, 2],
                                     producer_certified_rows=[2, 3], producer_partial_rows=[]))
        data = progress.build_data(rows, history, results, external)
        self.assertEqual(progress.node_state(data["nodes"][2], data["rounds"][-1], True), ("PARTIAL", "full"))
        self.assertIn("Producer three; F* replay two", progress.render_svg(data))
        self.assertIn("replay_timestamp", progress.render_html(data))
        self.assertEqual(history["rounds"][-2]["producer_certified_rows"], [2])
        history["rounds"][-1]["replay_timestamp"] = "unmeasured"
        with self.assertRaisesRegex(ValueError, "Latest result snapshot"):
            progress.build_data(rows, history, results, external)

    def test_stale_external_artifacts_do_not_earn_colored_rings(self):
        first, stale = self.data()["nodes"][:2]
        self.assertTrue(first["external_fresh"])
        self.assertFalse(stale["external_fresh"])
        self.assertEqual(first["lean"], "FAILURE")
        self.assertEqual(progress.arc_color(first, "carcara"), progress.COLORS["carcara"])
        self.assertEqual(progress.arc_color(stale, "carcara"), progress.COLORS["UNKNOWN"])

    def test_scoped_replay_has_bound_provenance_and_accurate_dates(self):
        rows, history, results, external = self.data(raw=True)
        receipt = dict(cases=[dict(row=2)], replay_scope="finite-set", pulse_timestamp="scoped-time")
        latest = history["rounds"][-1]
        latest.update(timestamp="scoped-time", replay_timestamp="two", replay_scope="finite-set",
                      scoped_replay_rows=[2],
                      scope_provenance_sha256=hashlib.sha256(json.dumps(receipt, sort_keys=True).encode()).hexdigest())
        results["scoped_replays"] = [dict(round=latest["round"], replay=receipt)]
        results["cases"][1]["pulse_timestamp"] = "scoped-time"
        data = progress.build_data(rows, history, results, external)
        self.assertEqual(data["nodes"][0]["pulse_timestamp"], "two")
        self.assertEqual(data["nodes"][1]["pulse_timestamp"], "scoped-time")
        self.assertIn("Scoped finite-set replay scoped-time; other rows retained from two",
                      progress.render_svg(data))
        receipt["cases"][0]["row"] = 3
        with self.assertRaisesRegex(ValueError, "provenance disagrees"):
            progress.build_data(rows, history, results, external)

    def test_layout_is_deterministic_and_rendered_rules_are_complete(self):
        data = self.data()
        self.assertEqual(data, self.data())
        svg = ET.fromstring(progress.render_svg(data))
        nodes = svg.findall(".//{http://www.w3.org/2000/svg}g[@data-row]")
        self.assertEqual([int(node.attrib["data-row"]) for node in nodes], [1, 2, 3])
        for node in data["nodes"]:
            self.assertTrue(0 < node["x"] < data["width"])
            self.assertTrue(0 < node["y"] < data["height"])

    def test_html_escapes_embedded_rule_text(self):
        data = self.data()
        data["nodes"][0]["rule"] = "</script><script>bad()</script>"
        page = progress.render_html(data)
        self.assertEqual(page.count("<script>"), 1)
        self.assertEqual(page.count("</script>"), 1)
        self.assertIn(r"\u003c/script>", page)
        self.assertNotRegex(page, r'<script[^>]+src=')

    def test_gif_has_every_recorded_round(self):
        try:
            from PIL import Image
        except ImportError:
            self.skipTest("Install scripts/requirements-arena-progress.txt for GIF validation")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "progress.gif"
            progress.render_gif(self.data(), path)
            with Image.open(path) as image:
                self.assertEqual(image.n_frames, 2)
                self.assertEqual(image.size, (progress.WIDTH, progress.HEIGHT))
                image.seek(1)
                self.assertEqual(image.info["duration"], 5000)

    def test_gif_supplemental_evidence_is_not_backdated(self):
        try:
            from PIL import Image, ImageColor
        except ImportError:
            self.skipTest("Install scripts/requirements-arena-progress.txt for GIF validation")
        data = self.data(supplemental=self.supplemental())
        node = data["supplemental"][0]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "progress.gif"
            progress.render_gif(data, path)
            with Image.open(path) as image:
                self.assertEqual(image.n_frames, 2)
                self.assertEqual(image.size, (data["width"], data["height"]))
                pixel = (node["x"], node["y"])
                self.assertEqual(image.convert("RGB").getpixel(pixel),
                                 ImageColor.getrgb(progress.COLORS["UNKNOWN"]))
                image.seek(1)
                self.assertEqual(image.convert("RGB").getpixel(pixel),
                                 ImageColor.getrgb(progress.COLORS["NATIVE"]))

    def test_reorganization_preserves_sections_and_is_idempotent(self):
        matrix = ("## Per-rule implementation and certification matrix\n\n"
                  "### Bool\n\n| A rule | \u2713 | \u2014 | \u2014 | \u2014 |\n")
        report = ("# Report\n\nIntroduction.\n\n## Table of contents\n\n- Old\n\n" + matrix +
                  "\n<!-- arena-unit-tests:start -->\n## Measured rewrite unit tests\n\nMeasurement.\n"
                  "### Certification progress by round\n\nRounds.\n<!-- arena-unit-tests:end -->\n"
                  "\n## Integration with master's sort-indexed checker\n\nIntegration evidence.\n"
                  "\n## Trust boundary\n\nTrust evidence.\n"
                  "\n<!-- arena-external:start -->\n### Measured external replay\n"
                  "\nExternal evidence.\n<!-- arena-external:end -->\n"
                  "\n<!-- arena-lean:start -->\n### In-repository Lean proof replay\n"
                  "\nLean evidence.\n<!-- arena-lean:end -->\n")
        organized = progress.organize_document(report)
        self.assertEqual(progress.organize_document(organized), organized)
        self.assertIn("| A rule | \u2713 | \u2014 | \u2014 | \u2014 |", organized)
        self.assertIn("Integration evidence.", organized)
        self.assertIn("Trust evidence.", organized)
        self.assertLess(organized.index("### Measured rewrite unit tests\n"), organized.index(matrix.splitlines()[0]))
        self.assertIn("  - [Measured rewrite unit tests]", organized)
        self.assertIn("    - [Certification progress by round]", organized)
        self.assertNotIn("- Old", organized)
        self.assertEqual(organized.count("<!-- arena-rule-matrix:start -->"), 1)
        self.assertEqual(organized.count("<!-- arena-lean:start -->"), 1)
        self.assertLess(organized.index("## External proof-checker evidence\n"),
                        organized.index("### In-repository Lean proof replay\n"))
        self.assertIn("Lean evidence.", organized)

    def test_code_fences_are_not_toc_headings(self):
        text = "## Topic\n\n```text\n### Not a heading\n```\n\n### Subtopic\n"
        toc = progress.table_of_contents(text)
        self.assertNotIn("Not a heading", toc)
        self.assertIn("  - [Subtopic](#subtopic)", toc)

    def test_browser_replay_controls(self):
        try:
            from playwright.sync_api import sync_playwright
        except ImportError:
            self.skipTest("Install scripts/requirements-arena-progress-test.txt for browser validation")
        os.environ.setdefault("PLAYWRIGHT_BROWSERS_PATH", str(progress.ROOT / "build" / "arena-progress-browsers"))
        data = self.data(supplemental=self.supplemental())
        with sync_playwright() as playwright:
            if not Path(playwright.chromium.executable_path).is_file():
                self.skipTest("Install Playwright Chromium in PLAYWRIGHT_BROWSERS_PATH")
            browser = playwright.chromium.launch(args=["--disable-background-networking"])
            try:
                page = browser.new_page()
                errors = []
                page.on("pageerror", lambda error: errors.append(str(error)))
                page.route("**/*", lambda route: route.abort())
                page.set_content(progress.render_html(data))
                page.locator("#previous").click()
                self.assertIn("first", page.locator("#summary").inner_text())
                page.locator("#next").click()
                self.assertIn("second", page.locator("#summary").inner_text())
                page.locator("#play").click()
                self.assertEqual(page.locator("#play").inner_text(), "Pause")
                page.locator("#play").click()
                self.assertEqual(page.locator("#play").inner_text(), "Play")
                page.locator("#round").evaluate("(e)=>{e.value=e.max;e.dispatchEvent(new Event('input'))}")
                page.locator("#theory").select_option("1")
                page.locator("#search").fill("rule 3")
                box = page.locator("#cloud").bounding_box()
                node = data["nodes"][2]
                page.mouse.click(box["x"] + node["x"] / data["width"] * box["width"],
                                 box["y"] + node["y"] / data["height"] * box["height"])
                self.assertIn("Row 3", page.locator("#details").inner_text())
                self.assertIn("PARTIAL", page.locator("#details").inner_text())
                page.locator("#theory").select_option("supplemental")
                page.locator("#search").fill("ARITH-S01")
                node = data["supplemental"][2]
                page.evaluate("window.scrollTo(0,document.body.scrollHeight)")
                box = page.locator("#cloud").bounding_box()
                page.mouse.click(box["x"] + node["x"] / data["width"] * box["width"],
                                 box["y"] + node["y"] / data["height"] * box["height"])
                self.assertIn("ARITH-S01", page.locator("#details").inner_text())
                self.assertIn("F* semantics verified", page.locator("#details").inner_text())
                page.locator("#previous").click()
                self.assertIn("not recorded", page.locator("#supplemental-summary").inner_text())
                self.assertIn("UNKNOWN", page.locator("#details").inner_text())
                rows, history, results, external = self.data(raw=True)
                theory = "Arithmetic / polynomial rewrites"
                rows[2]["section"] = theory
                supplemental = [dict(id="ARITH-S02", rule="Equality isolation", evidence="checker unit proof",
                                     status="SEMANTIC", theory_name=theory)]
                clustered = progress.build_data(rows, history, results, external, supplemental=supplemental)
                clustered["supplemental"][0].update(x=clustered["nodes"][2]["x"] + 6,
                                                    y=clustered["nodes"][2]["y"])
                page.goto("about:blank")
                page.set_content(progress.render_html(clustered))
                page.locator("#theory").select_option(str(clustered["theories"].index(theory)))
                box = page.locator("#cloud").bounding_box()
                node = clustered["supplemental"][0]
                page.mouse.click(box["x"] + node["x"] / clustered["width"] * box["width"],
                                 box["y"] + node["y"] / clustered["height"] * box["height"])
                self.assertIn("ARITH-S02", page.locator("#details").inner_text())
                node = clustered["nodes"][2]
                page.mouse.click(box["x"] + node["x"] / clustered["width"] * box["width"],
                                 box["y"] + node["y"] / clustered["height"] * box["height"])
                self.assertIn("Row 3", page.locator("#details").inner_text())
                self.assertEqual(errors, [])
            finally:
                browser.close()


if __name__ == "__main__":
    unittest.main()
