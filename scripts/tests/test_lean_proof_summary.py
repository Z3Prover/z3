############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Dependency-free tests for the Markdown summary of scripts/ci_lean_proofs.sh.
############################################
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / "scripts"))
import lean_proof_summary  # noqa: E402
from lean_proof_checker_history import changes  # noqa: E402
from lean_proof_checker_page import gaps, page, rule_graphic, ONE_ROUTE, REJECTED, UNTESTED  # noqa: E402

_UNITTEST_LOG = """\
test_a (test_proof_to_lean_uf.TestUF.test_a) ... ok
test_b (test_proof_to_lean_uf.TestUF.test_b)
Docstring on its own line. ... ok
test_c (test_proof_to_lean_lia.TestLIA.test_c) ... skipped 'requires the pinned Lean toolchain'
test_d (test_proof_to_lean_lia.TestLIA.test_d) ... FAIL
test_e (test_proof_to_lean_lia.TestLIA.test_e) ... ERROR
input.smt2   logic_unknown smt-clause-log-nopp  lean-verified   0.00s
test_f (test_proof_to_lean_lia.TestLIA.test_f) ... skipped 'requires the pinned Lean toolchain'

----------------------------------------------------------------------
Ran 6 tests in 1.0s
"""


def record(benchmark, cell, status, logic="QF_LIA", **fields):
    return dict({"benchmark": benchmark, "cell": cell, "status": status, "logic": logic}, **fields)


class TestLeanProofSummary(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        self.corpus = self.root / "corpus"
        (self.corpus / "QF_LIA").mkdir(parents=True)
        self.log = self.root / "unittest.log"
        self.log.write_text(_UNITTEST_LOG)

    def write_jsonl(self, name, records):
        path = self.root / name
        path.write_text("".join(json.dumps(r) + "\n" for r in records))
        return path

    def summarize(self, checks, gate=(), probe=None, proof_checker=None):
        tsv = self.root / "checks.tsv"
        tsv.write_text("".join("\t".join(str(field) for field in check) + "\n" for check in checks))
        command = [sys.executable, str(_ROOT / "scripts" / "lean_proof_summary.py"), "--checks", str(tsv),
                   "--source", str(_ROOT), "--z3test", str(self.root), "--gate",
                   str(self.write_jsonl("gate.jsonl", gate)), "--context", "z3 abc123"]
        if probe is not None:
            command += ["--probe", str(self.write_jsonl("probe.jsonl", probe)), "--probe-timeout", "10",
                        "--probe-lean-timeout", "120", "--corpus", "z3test sample=%s" % self.corpus]
        if proof_checker is not None:
            command += ["--proof-checker", str(self.write_jsonl("proof_checker.jsonl", proof_checker))]
        return subprocess.run(command, capture_output=True, text=True, check=True).stdout

    def test_unittest_log_is_counted_by_module_with_skip_reasons(self):
        modules, skips = lean_proof_summary.parse_unittest_log(_UNITTEST_LOG)
        self.assertEqual(dict(modules["test_proof_to_lean_uf"]), {"passed": 2})
        self.assertEqual(dict(modules["test_proof_to_lean_lia"]), {"skipped": 2, "failed": 2})
        self.assertEqual(dict(skips), {"requires the pinned Lean toolchain": 2})

    def test_supported_fragments_are_read_from_the_reconstructor(self):
        self.assertIn("propositional", lean_proof_summary.supported_fragments(_ROOT))
        self.assertEqual(lean_proof_summary.supported_fragments(self.root), [])

    def test_reasons_drop_instance_names_and_numbers(self):
        classify = lean_proof_summary.classify
        first = record("a.smt2", "smt-clause-log-nopp", "unsupported",
                       error="unsupported arithmetic declaration: x at node 12")
        second = record("b.smt2", "smt-clause-log-nopp", "unsupported",
                        error="unsupported arithmetic declaration: y_7 at node 3")
        self.assertEqual(classify(first), classify(second))
        self.assertEqual(classify(record("c.smt2", "legacy-proof-object", "unsupported",
                                         error="unsupported sort: Array(Index, Element)"))[1],
                         "unsupported sort: Array(Index, Element)")
        self.assertEqual(classify(record("c.smt2", "smt-clause-log-nopp", "not-applicable", result="unknown")),
                         ("not-applicable", "z3 did not report unsat (result: unknown)", False))

    def test_lean_resource_limits_are_not_reported_as_defects(self):
        classify = lean_proof_summary.classify
        heartbeats = ("Build completed successfully (4 jobs).\nChecking /tmp/a/proof.lean\n/tmp/a/proof.lean:2102:2: "
                      "error: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (1000000) has "
                      "been reached")
        self.assertEqual(classify(record("a.smt2", "smt-clause-log-nopp", "checker-rejected", error=heartbeats)),
                         ("Lean limit", "Lean heartbeat limit (maxHeartbeats) reached", False))
        memory = "/tmp/x/p.lean:50179:4: error: (kernel) excessive memory consumption detected"
        self.assertEqual(classify(record("a.smt2", "legacy-proof-object", "checker-rejected", error=memory))[0],
                         "Lean limit")
        steps = "/tmp/x/p.lean:6467:7: error: `simp` failed: maximum number of steps exceeded"
        self.assertEqual(classify(record("a.smt2", "legacy-proof-object", "checker-rejected", error=steps)),
                         ("Lean limit", "simp step limit (maxSteps) reached", False))
        status, reason, defect = classify(record("a.smt2", "legacy-proof-object", "checker-rejected",
                                                 error="Lean worker exited with code -9"))
        self.assertIn("out-of-memory killer", reason)
        self.assertTrue(defect)
        rejected = ("Build completed successfully (4 jobs).\nChecking /tmp/b/proof.lean\n/tmp/b/proof.lean:12:16: "
                    "error: type mismatch\n  h_17\nhas type False")
        self.assertEqual(classify(record("b.smt2", "legacy-proof-object", "checker-rejected", error=rejected)),
                         ("checker-rejected", "type mismatch", True))
        unknown = ("/tmp/c/p.lean:47489:16: error: (kernel) unknown constant '_private._stdin.0.Z3Proofs."
                   "NativeCertificate.p606121f90916e6540451514ec29647983735408277ddc06577b2e3d9d3737e4d.th_lemma_19094'")
        status, reason, defect = classify(record("c.smt2", "smt-clause-log-nopp", "checker-rejected", error=unknown))
        self.assertEqual(reason, "(kernel) unknown constant 'th_lemma_N' "
                                 "(follows an earlier failed lemma; see the artifact)")
        self.assertTrue(defect)

    def test_gate_failure_is_reported_with_tests_and_benchmarks(self):
        gate = [record("/x/lra_farkas.smt2", "smt-clause-log-nopp", "lean-verified", logic="QF_LRA",
                       fragment="qf_lra", solve_time=0.1, check_time=2.0, proof_size=1234,
                       rules={"th-lemma": 3, "unit-resolution": 5}),
                record("/x/boolean_rewrite.smt2", "legacy-proof-object", "checker-rejected",
                       logic="logic_unknown", error="Lean rejected step 4")]
        text = self.summarize([("Lean reconstruction tests", "unittest", "gate", 1, 75, self.log),
                               ("Boolean matrix", "matrix", "gate", 1, 3, "")], gate=gate)
        self.assertIn("## Lean proof checks: **FAILED**", text)
        self.assertIn("z3 abc123", text)
        self.assertIn("| Lean reconstruction tests | yes | **FAIL** (exit 1) | 1m15s |", text)
        self.assertIn("**Trusted:**", text)
        self.assertIn("`test_proof_to_lean_uf`", text)
        self.assertIn("Tests for the QF_UF slice of the Lean reconstruction", text)
        self.assertIn("requires the pinned Lean toolchain (2)", text)
        self.assertIn("unit-resolution 5, th-lemma 3", text)
        self.assertIn("- `boolean_rewrite.smt2` (legacy proof object): Lean rejected step N", text)
        self.assertNotIn("Boundary probe", text)

    def test_proof_checker_leads_with_rule_coverage_separate_from_case_failures(self):
        proof_checker = [
            dict(key="rewrite", slug="rewrite", group="Legacy proof object", status="PARTIAL", verified="N/A",
                 tests=[dict(name="known-gap", problems=[]),
                        dict(name="regression", problems=["regression: expected ACCEPT, got FAIL"])]),
            dict(key="log bv", slug="log-bv", group="Clause log (sat.smt)", status="UNSUPPORTED", verified="UNSUPPORTED",
                 tests=[dict(name="known-unsupported", problems=[])]),
            dict(key="log rup", slug="log-rup", group="Clause log (sat.smt)", status="NO CASE", verified="NO CASE",
                 tests=[]),
        ]
        text = self.summarize([("Lean Proof Checker inference rule tests", "proof_checker", "gate", 1, 21, ""),
                               ("Lean reconstruction tests", "unittest", "gate", 0, 5, self.log)], proof_checker=proof_checker)
        self.assertIn("## Lean proof checks: **FAILED**", text)
        self.assertLess(text.index("coverage by inference rule"), text.index("### Lean reconstruction tests"))
        self.assertIn("**3 cases** target **2 of 3 inference rules**", text)
        self.assertIn("| `rewrite` | Legacy proof object | 1/2 | PARTIAL | N/A |", text)
        self.assertIn("| `bv` | Clause log (sat.smt) | 1/1 | UNSUPPORTED | UNSUPPORTED |", text)
        self.assertIn("| `rup` | Clause log (sat.smt) | 0/0 | NO CASE | NO CASE |", text)
        self.assertIn("| `rewrite/regression` | regression: expected ACCEPT, got FAIL |", text)

    def test_proof_checker_setup_failure_does_not_report_unmeasured_coverage(self):
        text = self.summarize([("Lean Proof Checker inference rule tests", "proof_checker", "gate", 1, 1, "")])
        self.assertIn("No per-rule results found (test exit 1)", text)
        self.assertNotIn("| Inference rule |", text)

    def test_public_page_keeps_gaps_and_failed_cases_without_private_details(self):
        records = [
            dict(key="rewrite <x>", slug="rewrite-x", group="Legacy", status="PARTIAL", verified="N/A",
                 tests=[dict(name="case-name", problems=["internal case detail"],
                             observed=dict(scripts={"a": "ACCEPT", "b": "FAIL"}))]),
            dict(key="log rup", slug="log-rup", group="Clause log (sat.smt)", status="NO CASE", verified="NO CASE", tests=[]),
            dict(key="th-lemma arith farkas", group="Theory lemmas", status="NO CASE", verified="N/A", tests=[]),
        ]
        html = page({"timestamp": "2026-12-16T21:00:00.5-05:00", "rows": records}, "abc123")
        self.assertIn("Each of the other 1 has", html)
        self.assertIn("<code>rewrite &lt;x&gt;</code>", html)
        self.assertIn("Measured 2026-12-17 02:00 UTC", html)
        self.assertIn('"https://github.com/Z3Prover/z3/blob/abc123/lean/proof_checker/results.json"', html)
        self.assertLess(html.index('<figure class="coverage"'), html.index("<h1>"))
        self.assertLess(html.index("</figure>"), html.index("Each disk is one inference rule"))
        self.assertLess(html.index("</figure>"), html.index("<table>"))
        self.assertIn('data-rule="rewrite &lt;x&gt;"', html)
        self.assertIn("Lean scripts PARTIAL, verified checker N/A", html)
        self.assertIn("Case 1 (case-name), Lean scripts: FAIL; expectations not met", html)
        figure, table = html.split("</figure>", 1)
        results = table[table.index("Results by rule"):]
        for key in ("log rup", "th-lemma arith farkas"):  # without a unit test: only named, as a gap
            self.assertNotIn(key, figure + results)
            self.assertIn(f"<code>{key}</code>", table)
        self.assertIn("unit tests of 1 of the 3 inference rules", html)
        for group in ("Legacy", "Clause log (sat.smt)", "Theory lemmas"):  # the page has no topics
            self.assertNotIn(group, html)
        rule = "https://github.com/Z3Prover/z3/tree/abc123/lean/python/data/proof_checker/rules/rewrite-x"
        case = "Case 1 (case-name), Lean scripts: FAIL; expectations not met"
        self.assertIn(f'<a href="{rule}/case-name" aria-label="{case}"><g data-case="rewrite-x/case-name" data-route="scripts" data-status="FAIL"><title>{case}</title>', figure)
        self.assertIn(f'<a href="{rule}" aria-label="Tests of rewrite &lt;x&gt;"><path', figure)
        self.assertIn(f'<a href="{rule}"><code>', figure)  # the disk's label
        self.assertNotIn('role="img"', figure)  # it would hide the links from screen readers
        self.assertIn(f'<td><a href="{rule}">0/1</a></td>', table)
        self.assertNotIn("rules/log-rup", html)  # no directory without a test
        self.assertNotIn("internal case detail", html)
        with self.assertRaisesRegex(ValueError, "have no rules"):
            page({"timestamp": "2026-12-17T02:00:00+00:00", "rows": []}, "abc123")

    def test_public_page_counts_what_lean_accepts_apart_from_expectations(self):
        observed = [dict(scripts={"a": "ACCEPT"}, verified={"a": "ACCEPT"}), dict(scripts={"a": "ACCEPT"}),
                    dict(scripts={"a": "UNSUPPORTED"}, verified={"a": "ACCEPT"}),
                    dict(scripts={"a": "ACCEPT", "b": "FAIL"}), dict(scripts={"a": "UNSUPPORTED"}), {}]
        rule = dict(key="mp", slug="mp", group="Legacy", status="PARTIAL", verified="PARTIAL",
                    tests=[dict(name=f"t{i}", problems=[], observed=o) for i, o in enumerate(observed)])
        html = page({"timestamp": "2026-12-17T02:00:00+00:00", "rows": [rule]}, "abc123")
        self.assertIn("<strong>2 of 6 cases accepted by Lean</strong>", html)
        self.assertIn("Each of the other 4 has a step that Lean cannot check yet", html)
        table = html[html.index("<table>"):]
        self.assertLess(table.index("Accepted by Lean</th>"), table.index("as expected"))
        self.assertIn("<td>2/6</td><td><a ", table)

    def test_public_page_shows_missed_expectations_only_if_there_are_any(self):
        def html(*problems):
            tests = [dict(name=f"t{i}", problems=p, observed=dict(scripts={"step": "ACCEPT"}))
                     for i, p in enumerate(problems)]
            return page({"timestamp": "2026-12-17T02:00:00+00:00", "rows": [
                dict(key="a<b", slug="a", group="Legacy", status="ACCEPT", verified="N/A", tests=tests)]}, "abc123")

        fine = html([], [])
        for text in ('class="missed"', "red ring", "#ef4444"):
            self.assertNotIn(text, fine)
        missed = html([], ["internal detail"])
        self.assertIn("<strong>1 case missed expectations</strong>", missed)
        self.assertIn("a&lt;b: t1</a>", missed)
        self.assertNotIn("a&lt;b: t0</a>", missed)
        self.assertNotIn("internal detail", missed)
        self.assertIn("A red ring marks", missed)
        self.assertEqual(missed.count('stroke="#ef4444"'), 1)
        self.assertLess(missed.index('class="missed"'), missed.index('class="coverage"'))

    def test_public_page_details_what_stopped_a_test(self):
        steps = [dict(test="t", conclusion="c", outcome="ACCEPTED", verified=dict(outcome="ACCEPTED")),
                 dict(test="t", conclusion="c", outcome="UNSUPPORTED", detail="quantified formulas: only",
                      explanation=dict(claim="Or(p, q)", given=["</script>"]), verified=dict(outcome="ACCEPTED")),
                 dict(test="t", conclusion="later", outcome="REJECTED", detail="other reason"),
                 dict(test="another", conclusion="x", outcome="REJECTED")]
        rule = dict(key="quant-inst", slug="quant-inst", description="instantiates", group="Quantifiers", status="PARTIAL",
                    verified="ACCEPT", instances=steps, tests=[dict(
                        name="t", description="d", problems=[],
                        observed=dict(scripts={"a": "PARTIAL"}, verified={"a": "ACCEPT"}))])
        html = page({"timestamp": "2026-12-17T02:00:00+00:00", "rows": [rule]}, "abc123")
        self.assertIn('data-case="quant-inst/t" data-route="verified" data-status="ACCEPT"', html)
        self.assertIn("Lean scripts: UNSUPPORTED", html)
        data = json.loads(html.split('id="case-data">', 1)[1].split("</script>", 1)[0])
        stuck = data["quant-inst/t"]["stuck"]
        self.assertIsNone(stuck["verified"])
        self.assertEqual((stuck["scripts"]["outcome"], stuck["scripts"]["claim"], stuck["scripts"]["given"]),
                         ("UNSUPPORTED", "Or(p, q)", ["</script>"]))
        self.assertIn("Quantified formulas", stuck["scripts"]["reason"])

    def test_public_page_shows_the_progress_by_pull_request(self):
        def results(verified, **tests):
            return {"timestamp": "2026-12-17T02:00:00+00:00", "rows": [
                dict(key="mp", slug="mp", group="Legacy", status="PARTIAL", verified=verified, tests=[
                    dict(name=name, problems=[], observed=dict(scripts={"a": status})) for name, status in tests.items()])]}

        versions = [("Start (#1)", "2026-12-18", results("PARTIAL", a="ACCEPT", b="FAIL")),
                    ("direct push", "2026-12-19", results("PARTIAL", a="ACCEPT", b="FAIL", c="ACCEPT")),
                    ("Improve <b> (#2)", "2026-12-20", results("ACCEPT", a="FAIL", b="ACCEPT", c="ACCEPT", d="FAIL"))]
        history = changes(versions)
        self.assertEqual([(entry["pr"], entry["accepted"], entry["total"]) for entry in history], [(1, 1, 2), (2, 2, 4)])
        self.assertEqual(history[1]["change"], dict(newly_accepted=1, lost=["mp: a"], added=2, added_accepted=1,
                                                    removed=0, rules_gained=["mp"], rules_lost=[]))
        html = page(versions[-1][2], "abc123", history=history)
        self.assertLess(html.index("/pull/2"), html.index("/pull/1"))
        self.assertIn("Improve &lt;b&gt;", html)
        self.assertIn("no longer accepted: mp: a", html)
        self.assertIn('aria-label="2 accepted, 2 not accepted"', html)
        self.assertNotIn("<details>", html)
        self.assertIn("2 older pull requests</summary>", page(versions[-1][2], "abc123", history=history * 6))
        self.assertNotIn('id="progress"', page(versions[-1][2], "abc123"))

    def test_public_page_draws_the_verified_benchmarks(self):
        family = dict(total=2, verified=1, rules={"log rup": 1}, benchmarks=[
            ["a.smt2", "lean-verified", {"log rup": 3}, ""], ["b.smt2", "timeout", None, "</script><b>"]])
        benchmarks = dict(timestamp="2026-12-30T02:07:12+00:00", revision="0123456789abcdef", lean_limit=20, labels={"log rup": ["RUP", "why"]}, formats=[
            dict(key="log", title="Clause log", families={"QF_UF": family},
                 layout=dict(nodes={"QF_UF": [0, 0], "log rup": [9, 9]}, edges=[["QF_UF", "log rup", "M0 0L9 9"]]))])
        results = {"timestamp": "2026-12-17T02:00:00+00:00", "rows": [
            dict(key="log rup", slug="log-rup", group="Legacy", status="ACCEPT", verified="ACCEPT",
                 tests=[dict(name="t", problems=[], observed={})])]}
        html = page(results, "abc123", benchmarks)
        self.assertIn("Clause log: 1 of 2 benchmarks verified", html)
        self.assertIn("with 20 seconds for each Lean check", html)
        self.assertIn('id="graph-log"', html)
        data = html.split('id="graph-data">', 1)[1].split("</script>", 1)[0]
        self.assertEqual(json.loads(data)["formats"], benchmarks["formats"])
        self.assertEqual(json.loads(data)["labels"], benchmarks["labels"])
        self.assertTrue(json.loads(data)["tests"]["log rup"].endswith("/abc123/lean/python/data/proof_checker/rules/log-rup"))
        self.assertNotIn("graph-data", page(results, "abc123"))

    def test_public_page_groups_the_gaps_by_their_reason(self):
        def rule(key, status, verified, *steps):
            return dict(key=key, slug=key, group="Legacy", status=status, verified=verified, instances=list(steps),
                        tests=[dict(name="t", problems=[], observed={})] if steps else [])

        accepted, rejected = dict(outcome="ACCEPTED"), dict(outcome="REJECTED", detail="bad premises at node 7")
        quantified = dict(outcome="UNSUPPORTED", detail="quantified formulas: the Lean checker states others only")
        unknown = dict(outcome="UNSUPPORTED", detail="something <new>")
        records = [rule("mp", "PARTIAL", "N/A", accepted, quantified), rule("der", "UNSUPPORTED", "N/A", quantified),
                   rule("trans", "PARTIAL", "N/A", accepted, rejected), rule("goal", "NO CASE", "N/A"),
                   rule("log bv", "UNSUPPORTED", "ACCEPT", dict(quantified, verified=accepted)),  # one route is enough
                   rule("log x", "UNSUPPORTED", "UNSUPPORTED", dict(quantified, verified=unknown))]
        found = {reason: ([r["key"] for r in none], [r["key"] for r in some]) for reason, none, some in gaps(records)}
        self.assertEqual(found.pop("something <new>"), (["log x"], []))
        self.assertEqual(found.pop(REJECTED), ([], ["trans"]))
        self.assertEqual(found.pop(ONE_ROUTE), ([], ["mp", "trans"]))
        self.assertEqual(found.pop(UNTESTED), (["goal"], []))
        (reason, rules), = found.items()
        self.assertIn("Quantified formulas", reason)
        self.assertEqual(rules, (["der"], ["mp"]))
        html = page({"timestamp": "2026-12-17T02:00:00+00:00", "rows": records}, "abc123")
        self.assertIn("something &lt;new&gt;", html)
        self.assertLess(html.index("What Lean cannot check yet"), html.index("Results by rule"))

    def test_public_page_is_rendered_from_the_recorded_results(self):
        results = _ROOT / "lean/proof_checker/results.json"
        run = subprocess.run([sys.executable, str(_ROOT / "scripts/lean_proof_checker_page.py"), str(results), "--revision", "abc123"],
                             capture_output=True, text=True, check=True)
        for rule in json.loads(results.read_text(encoding="utf-8"))["rows"]:
            for test in rule["tests"]:
                self.assertIn(f"/{rule['slug']}/{test['name']}\"", run.stdout)

    def test_no_click_target_of_a_proof_checker_dot_covers_another_dot(self):
        observed = {route: {"c": "ACCEPT"} for route in ("scripts", "verified")}
        for count in (1, 7, 18, 30):
            rule = {"key": "rewrite", "slug": "rewrite", "group": "Rewriting", "status": "ACCEPT", "verified": "ACCEPT",
                    "tests": [{"name": f"t{i}", "observed": observed, "problems": []} for i in range(count)]}
            targets = [tuple(map(float, found)) for found in re.findall(
                r'<circle cx="([\d.]+)" cy="([\d.]+)" r="([\d.]+)" fill-opacity="0"/>', rule_graphic(rule, "abc123"))]
            with self.subTest(count=count):
                self.assertEqual(len(targets), 2 * count)
                for i, (x, y, radius) in enumerate(targets):
                    self.assertLess(radius, min(math.dist((x, y), other[:2])
                                                for j, other in enumerate(targets) if j != i))

    def test_uncertified_probe_inputs_do_not_fail_the_run_but_defects_are_listed(self):
        bench = str(self.corpus / "QF_LIA" / "%s.smt2")
        probe = [record(bench % "a", "reference", "reference", result="unsat"),
                 record(bench % "a", "legacy-proof-object", "lean-verified"),
                 record(bench % "a", "smt-clause-log-nopp", "timeout", error="Lean checking timed out"),
                 record(bench % "b", "reference", "timeout", result=None),
                 record(bench % "b", "legacy-proof-object", "unsupported",
                        error="only quantifier-free expressions are supported"),
                 record(bench % "b", "smt-clause-log-nopp", "checker-rejected", error="step 7 does not follow")]
        text = self.summarize([("Lean reconstruction tests", "unittest", "gate", 0, 5, self.log),
                               ("Boundary probe", "probe", "probe", 1, 600, "")], probe=probe)
        self.assertIn("## Lean proof checks: passed", text)
        self.assertIn("| Boundary probe | no (informational) | done | 10m00s |", text)
        self.assertIn("**1 of 2** benchmarks were lean-verified", text)
        self.assertIn("| z3test sample | QF_LIA | 2 | 1 | 1 | 1 lean-verified, 1 unsupported | "
                      "1 timeout, **1 checker-rejected** |", text)
        self.assertIn("only quantifier-free expressions are supported", text)
        self.assertIn("- `b.smt2` (clause log, checker-rejected): step 7 does not follow", text)

    def test_probe_only_run_is_titled_by_corpus_and_skips_the_scope(self):
        bench = str(self.corpus / "QF_LIA" / "a.smt2")
        probe = [record(bench, "reference", "reference", result="unsat"),
                 record(bench, "legacy-proof-object", "lean-verified")]
        text = self.summarize([("Boundary probe", "probe", "probe", 0, 60, "")], probe=probe)
        self.assertIn("## Lean boundary probe: z3test sample: done", text)
        self.assertNotIn("**Trusted:**", text)
        self.assertIn("**1 of 1** benchmarks were lean-verified", text)

    def test_probe_harness_error_fails_the_run(self):
        text = self.summarize([("Boundary probe", "probe", "probe", 2, 1, "")], probe=[])
        self.assertIn("## Lean boundary probe: z3test sample: **FAILED**", text)
        self.assertIn("| Boundary probe | no (informational) | **FAIL** (exit 2) | 1s |", text)


if __name__ == "__main__":
    unittest.main()
