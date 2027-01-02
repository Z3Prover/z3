"""Lean Proof Checker in the reconstruction suite: the tests of lean_proof_checker_tests.py under a module name
that `python3 -m unittest discover -s lean/python -p 'test_proof_*.py'` finds.

lean_proof_checker_tests.py holds the tests: one unittest per unit test directory rules/SLUG/TEST of
lean_proof_checker.DATA_DIR (here data/proof_checker/, unless Z3_LEAN_PROOF_CHECKER_DIR names another directory). CI runs
that module once, by name; this one makes the same tests part of the local suite, with the test
ids test_proof_to_lean_proof_checker.TestLeanProofChecker.test_SLUG__TEST, and checks the inputs in parallel
unless Z3_LEAN_PROOF_CHECKER_JOBS says otherwise.

A gap is pinned with data alone: a new directory SLUG/TEST with its input.smt2 and a test.json
that expects ACCEPT for the class to close, or ACCEPT for a class added to an existing test.json.
After an intended change, `python3 lean_proof_checker.py run --round <name> --note <what changed>`
regenerates the report and `python3 lean_proof_checker.py record` raises the expectations it reached.

Run as a module (or by discovery), every test is checked in one parallel campaign; run by id
(`python3 -m unittest test_proof_to_lean_proof_checker.TestLeanProofChecker.test_log_euf_cc__unary_congruence`),
only that test's input is checked.
"""

import math
import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest import mock
from xml.etree import ElementTree

import z3

import lean_proof_checker
import lean_proof_checker_tests
from proof_certificate import DagBuilder

os.environ.setdefault("Z3_LEAN_PROOF_CHECKER_JOBS", str(max(1, (os.cpu_count() or 2) // 2)))

# A stand-in for `elan run TOOLCHAIN lake build TARGET`, run in the project directory: it holds
# the directory `building` for a moment, notes in `overlap` any build that finds it already held,
# and leaves the checker's binary.
_FAKE_ELAN = """#!/bin/sh
mkdir building 2>/dev/null || echo "$5" >> overlap
sleep 0.5
rmdir building 2>/dev/null
mkdir -p .lake/build/bin && touch .lake/build/bin/z3check
"""


class BuildZ3checkTests(unittest.TestCase):
    def test_processes_that_build_the_checker_at_once_build_one_at_a_time(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, bin_dir = Path(tmp) / "root", Path(tmp) / "bin"
            lean_dir = root / "lean"
            lean_dir.mkdir(parents=True)
            (lean_dir / "lean-toolchain").write_text("leanprover/lean4:test\n", encoding="utf-8")
            bin_dir.mkdir()
            elan = bin_dir / "elan"
            elan.write_text(_FAKE_ELAN, encoding="utf-8")
            elan.chmod(0o755)
            errors = []

            def build(target):
                try:
                    lean_proof_checker.build_z3check(target)
                except Exception as error:  # reported below, from the main thread
                    errors.append(error)

            path = str(bin_dir) + os.pathsep + os.environ.get("PATH", "")
            with mock.patch.object(lean_proof_checker, "ROOT", root), \
                    mock.patch.object(lean_proof_checker, "Z3CHECK", lean_dir / ".lake" / "build" / "bin" / "z3check"), \
                    mock.patch.dict(os.environ, {"PATH": path}):
                threads = [threading.Thread(target=build, args=(target,))
                           for target in ("z3check", "Z3Checker.Proof", "z3check")]
                for thread in threads:
                    thread.start()
                for thread in threads:
                    thread.join()
            self.assertEqual(errors, [])
            self.assertFalse((lean_dir / "overlap").exists(),
                             "builds overlapped: %s" % ((lean_dir / "overlap").read_text()
                                                         if (lean_dir / "overlap").exists() else ""))


class SerialCampaignTests(unittest.TestCase):
    def test_one_job_checks_originals_and_mutants_without_a_process_pool(self):
        with mock.patch.dict(os.environ), \
                mock.patch.object(lean_proof_checker, "ProcessPoolExecutor", side_effect=AssertionError("started a pool")):
            rows, _ = lean_proof_checker.campaign(jobs=1, selected={"log-assume/bool-or"})
        row, = rows
        self.assertEqual(row["verified"], "ACCEPT")
        outcomes = {(item["verified"]["outcome"], item["verified"]["mutant"]["outcome"])
                    for item in row["instances"] if "verified" in item}
        self.assertEqual(outcomes, {("ACCEPTED", "REJECTED")})


class TseitinCutOutTests(unittest.TestCase):
    def test_ite_cutout_uses_only_live_earlier_units_for_omitted_disjuncts(self):
        entries = [["declare-fun", name, [], "Bool"] for name in ("c", "t", "e", "p")]
        definitions = {"gate": ["ite", "c", "t", "e"], "nc": ["not", "c"],
                       "hint": ["tseitin", ["not", "gate"], "nc", "t"]}
        entries += [
            ["define-const", name, "Proof" if name == "hint" else "Bool", body]
            for name, body in definitions.items()
        ]
        inference = ["infer", ["not", "gate"], "hint"]
        for deleted in (False, True):
            prefix = entries + [["assume", "c"], ["assume", ["not", "t"]], ["assume", "p"]]
            if deleted:
                prefix.append(["del", "c"])
            log_entries = prefix + [inference, ["assume", "c"]]
            for mutant in (False, True):
                with self.subTest(deleted=deleted, mutant=mutant):
                    _, log, _ = lean_proof_checker.isolate_log("", log_entries, definitions, len(prefix), mutant)
                    steps = [line for line in log.splitlines() if line.startswith(("(assume ", "(infer "))]
                    units = ["(assume (not t))"] + ([] if deleted else ["(assume c)"])
                    residual, claim = ("gate", "(not gate)") if mutant else ("(not gate)", "gate")
                    self.assertCountEqual(steps[:-3], units)
                    self.assertEqual(steps[-3:], [
                        "(infer %s hint)" % residual, "(assume %s)" % claim, "(infer rup)",
                    ])


class LegacyCutOutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_verified_arithmetic_assertions_match_exact_source_terms(self):
        for sort, numeral, fragment in (("Int", "1", "qf_lia"), ("Real", "1.5", "qf_lra")):
            with self.subTest(sort=sort):
                source = ("(declare-const x %s) (assert (= x %s)) (assert (not (= x %s))) (check-sat)"
                          % (sort, numeral, numeral))
                context = z3.Context()
                builder = DagBuilder()
                eq, neg = z3.parse_smt2_string(source, ctx=context)
                assertions = [builder.expression(eq), builder.expression(neg)]
                reversed_eq = builder.expression(eq.arg(1) == eq.arg(0))
                asserted = builder.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
                unit = builder.node(asserted, [assertions[1]])
                resolve = builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 2)
                false = builder.expression(z3.BoolVal(False, ctx=context))
                for table_term, leaf_term, error in (
                    (assertions[0], assertions[0], None),
                    (reversed_eq, reversed_eq, "assertion table does not match"),
                    (assertions[0], reversed_eq, "not an original assertion"),
                ):
                    leaf = builder.node(asserted, [leaf_term])
                    root = builder.node(resolve, [leaf, unit, false])
                    proof = builder.certificate(source, fragment, [table_term, assertions[1]], root, compact=True)
                    result = lean_proof_checker.check(("proof-verified", source, proof, False))
                    if error:
                        self.assertEqual((result["by"], result["outcome"]), ("normalizer", "REJECTED"), result)
                        self.assertIn(error, result["detail"])
                    else:
                        self.assertEqual((result["by"], result["outcome"]), ("z3check", "ACCEPTED"), result)

    def test_verified_route_checks_the_given_resolution_premises(self):
        source = """(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
(assert (or p q)) (assert (not p)) (assert (not q)) (assert r) (assert (not r)) (check-sat)
"""
        context = z3.Context()
        builder = DagBuilder()
        assertions = [builder.expression(a) for a in z3.parse_smt2_string(source, ctx=context)]
        asserted = builder.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
        clause, not_p, not_q, r, not_r = [builder.node(asserted, [a]) for a in assertions]
        false = builder.expression(z3.BoolVal(False, ctx=context))
        cases = (
            ("valid", clause, [not_p, not_q], None),
            ("contradictory unrelated units", clause, [r, not_r], "does not complement"),
            ("extra unrelated unit", clause, [not_p, not_q, r], "does not complement"),
            ("missing unit", clause, [not_p], "nonempty residual"),
            ("unrelated single unit", not_p, [not_q], "does not complement"),
        )
        for name, main, units, error in cases:
            with self.subTest(case=name):
                resolve = builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", len(units) + 1)
                root = builder.node(resolve, [main, *units, false])
                proof = builder.certificate(source, "propositional", assertions, root, compact=True)
                result = lean_proof_checker.check(("proof-verified", source, proof, False))
                if error:
                    self.assertEqual((result["by"], result["outcome"]), ("normalizer", "REJECTED"), result)
                    self.assertIn(error, result["detail"])
                else:
                    self.assertEqual((result["by"], result["outcome"]), ("z3check", "ACCEPTED"), result)
                    proof["assertions"].pop()  # The dropped assertion was not used by the proof.
                    result = lean_proof_checker.check(("proof-verified", source, proof, False))
                    self.assertEqual((result["by"], result["outcome"]), ("normalizer", "REJECTED"), result)
                    self.assertIn("assertion table does not match", result["detail"])

    def test_verified_resolution_checks_the_intermediate_clause(self):
        source = """(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
(assert (or p q r)) (assert (not r)) (assert (not p)) (assert (not q)) (check-sat)
"""
        context = z3.Context()
        builder = DagBuilder()
        parsed = z3.parse_smt2_string(source, ctx=context)
        assertions = [builder.expression(a) for a in parsed]
        asserted = builder.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
        clause, not_r, not_p, not_q = [builder.node(asserted, [a]) for a in assertions]
        p, q, _ = parsed[0].children()
        resolve = builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 2)
        close = builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 3)
        false = builder.expression(z3.BoolVal(False, ctx=context))
        reordered = z3.Or(q, p)
        shared = reordered
        for _ in range(28):
            shared = z3.Or(shared, shared)
        for name, residual, valid in (("reordered", reordered, True), ("shared", shared, True),
                                      ("strengthened", p, False)):
            with self.subTest(residual=name):
                inner = builder.node(resolve, [clause, not_r, builder.expression(residual)])
                root = (builder.node(close, [inner, not_p, not_q, false]) if valid
                        else builder.node(resolve, [inner, not_p, false]))
                proof = builder.certificate(source, "propositional", assertions, root, compact=True)
                result = lean_proof_checker.check(("proof-verified", source, proof, False))
                if valid:
                    self.assertEqual((result["by"], result["outcome"]), ("z3check", "ACCEPTED"), result)
                else:
                    self.assertEqual((result["by"], result["outcome"]), ("normalizer", "REJECTED"), result)
                    self.assertIn("does not match the residual clause", result["detail"])

    def test_verified_instance_expectations_require_routing_and_a_rejected_mutant(self):
        name, negative = "test", "(not (or p q))"
        checked = dict(outcome="ACCEPTED", by="z3check", mutant=dict(outcome="REJECTED", by="normalizer"))
        positive = dict(test=name, kind="or", conclusion="(or p q r)", verified=checked)
        negated = dict(positive, conclusion=negative)
        row = dict(group="Legacy", instances=[positive, negated])
        expect = {"verified": {"or": "ACCEPT"}}
        self.assertEqual(lean_proof_checker.problems(row, name, expect, [negative]), [])
        for instances in ([positive], [positive, dict(negated, verified=None)],
                          [positive, dict(negated, verified=dict(checked, mutant={"outcome": "SKIPPED"}))]):
            with self.subTest(instances=instances):
                row["instances"] = instances
                self.assertEqual(lean_proof_checker.problems(row, name, expect), [])
                self.assertIn(negative, lean_proof_checker.problems(row, name, expect, [negative])[0])

    def test_long_conclusions_are_kept_whole_for_verified_instances(self):
        names = ["a_long_variable_name_%d" % i for i in range(30)]
        clause = "(or %s)" % " ".join(names)
        source = "\n".join(["(declare-const %s Bool)" % n for n in names] + ["(assert %s)" % clause]
                           + ["(assert (not %s))" % n for n in names] + ["(check-sat)"])
        for slug in ("asserted", "log-assume"):
            row = next(row for row in lean_proof_checker.ROWS if row["slug"] == slug)
            with self.subTest(slug), tempfile.TemporaryDirectory() as directory, \
                    mock.patch.object(lean_proof_checker, "tests", lambda row: {"long": Path(directory)}):
                (Path(directory) / lean_proof_checker.INPUT).write_text(source, encoding="utf-8")
                candidates, _, _ = lean_proof_checker.collect([row])
                entries = lean_proof_checker.plan(row, candidates[row["key"]])
                conclusion = max((entry["conclusion"] for entry in entries), key=len)
                for name in names:
                    self.assertIn(name, conclusion)

    def test_fixture_cannot_substitute_an_unrelated_unsupported_step_of_its_rule(self):
        slug, name = "nnf-neg", "double-negation-in-iff"
        target = lean_proof_checker.TEST_DIR / slug / name / lean_proof_checker.INPUT
        replacement = target.parents[1] / "negated-exists" / lean_proof_checker.INPUT
        source, read_text = replacement.read_text(encoding="utf-8"), Path.read_text

        def substitute(path, *args, **kwargs):
            return source if path == target else read_text(path, *args, **kwargs)

        with mock.patch.object(Path, "read_text", substitute):
            rows, _ = lean_proof_checker.campaign(jobs=1, selected={slug + "/" + name})
        test, = rows[0]["tests"]
        self.assertEqual(test["problems"], [name + ": expected a proof step of class not"])


class FigureLinkTests(unittest.TestCase):
    def test_each_rule_and_dot_leads_to_the_directory_of_its_unit_tests(self):
        row = dict(key="nnf-pos", slug="nnf-pos", group="Quantifiers", description="d", status="ACCEPT", verified="N/A",
                   instances=[], classes=[], tests=[dict(name="forall", observed=dict(scripts={"c": "ACCEPT"}))])
        untested = dict(row, key="goal", slug="goal", status="NO CASE", tests=[])
        figure = ElementTree.fromstring(lean_proof_checker.picture(dict(rows=[row, untested], round="r")))
        svg = "{http://www.w3.org/2000/svg}"
        links = [(link.get("href"), link.find(svg + "g").get("data-rule")) for link in figure.iter(svg + "a")]
        rule = lean_proof_checker.TESTS_URL + "/nnf-pos"
        self.assertEqual(links, [(rule, "nnf-pos"), (rule + "/forall", "nnf-pos/forall scripts")])
        # The page's script removes every <title>, and an "img" hides the links in it from screen readers.
        core, dot = figure.iter(svg + "a")
        self.assertIn("nnf-pos", core.get("aria-label"))
        self.assertIn("nnf-pos/forall", dot.get("aria-label"))
        self.assertEqual(figure.get("role"), "group")

    def test_no_click_target_covers_another_dot(self):
        svg = "{http://www.w3.org/2000/svg}"
        for scripts, verified in ((1, 1), (18, 18), (18, 3), (7, 30)):
            tests = [dict(name="t%d" % i, observed=dict(
                         {"scripts": {"c": "ACCEPT"}} if i < scripts else {},
                         **({"verified": {"c": "ACCEPT"}} if i < verified else {})))
                     for i in range(max(scripts, verified))]
            row = dict(key="rewrite", slug="rewrite", group="Rewriting", description="d", status="ACCEPT",
                       verified="ACCEPT", instances=[], classes=[], tests=tests)
            figure = ElementTree.fromstring("<svg xmlns='http://www.w3.org/2000/svg'>%s</svg>"
                                            % "".join(lean_proof_checker._rule_core(50, 50, row)))
            targets = [[float(circle.get(name)) for name in ("cx", "cy", "r")]
                       for circle in figure.iter(svg + "circle") if circle.get("fill-opacity") == "0"]
            with self.subTest(scripts=scripts, verified=verified):
                self.assertEqual(len(targets), scripts + verified)
                for i, (x, y, radius) in enumerate(targets):
                    nearest = min(math.dist((x, y), other[:2]) for j, other in enumerate(targets) if j != i)
                    self.assertLess(radius, nearest)


class InputClauseCutOutTests(unittest.TestCase):
    """`isolate_log` on an input clause that no single assertion implies (Z3 left out the
    literals its units refute): the assertions stated with it have a model."""

    DECLARATIONS = "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)\n" \
                   "(declare-const s Bool) (declare-const t Bool) (declare-const x Int)\n"
    # each with a contradiction among the assertions that has nothing to do with the clause
    CASES = {
        "a contradiction after the clause": ["p", "(or (not p) q r)", "s", "(not s)"],
        "a contradiction before the unit": ["s", "(not s)", "p", "(or (not p) q r)"],
        "a second refutation": ["p", "(or (not p) q r)", "(not q)", "(not r)", "s", "(or (not s) t)", "(not t)"],
        "an arithmetic contradiction": ["p", "(or (not p) q r)", "(> x 0)", "(< x 0)"],
        "a contradiction before a unit stated first": ["s", "(not s)", "(not p)", "(or p (and q r))", "(not q)"],
        # the assertions that stay satisfiable in input order do not imply (assume r): the reverse order
        "a unit after the clause, a contradiction last": ["(not q)", "(or p (and q r))", "(not p)", "s", "(not s)"],
    }

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_the_assertions_stated_for_an_input_clause_have_a_model(self):
        """A set of assertions that refutes itself implies every clause: stated for an input
        clause, the step would be about another refutation of the case (the verified route
        rejected it) and its mutant would follow too and be skipped. For each cut-out input
        clause the stated assertions are satisfiable without the claims, the mutant does not
        follow from them, and the verified route accepts the step and rejects the mutant."""
        for name, assertions in self.CASES.items():
            with self.subTest(case=name):
                source = self.DECLARATIONS + "".join("(assert %s)\n" % a for a in assertions) + "(check-sat)\n"
                entries, definitions = lean_proof_checker._clause_log(source)[1:]
                several = 0
                for index, entry in enumerate(entries):
                    if entry[0] != "assume" or len(entry) == 1:
                        continue
                    unit, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, index)
                    stated = [line for line in unit.splitlines() if line.startswith("(assert ")]
                    given = stated[:len(stated) - (len(entry) - 1)]
                    several += len(given) > 1
                    solver = z3.Solver(ctx=z3.Context())
                    solver.from_string(self.DECLARATIONS + "\n".join(given))
                    self.assertEqual(str(solver.check()), "sat",
                                     "%s is cut out with assertions that refute themselves: %s" % (entry, given))
                    self.assertEqual(lean_proof_checker.check(("log-verified", unit, log, False))["outcome"], "ACCEPTED",
                                     "%s with %s" % (entry, given))
                    mutant, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, index, True)
                    self.assertFalse(lean_proof_checker._follows(mutant), "the mutant of %s follows from %s" % (entry, given))
                    self.assertEqual(lean_proof_checker.check(("log-verified", mutant, log, True))["outcome"], "REJECTED",
                                     "the mutant of %s with %s" % (entry, given))
                self.assertTrue(several, "no input clause of the log needs more than one assertion")


class TestLeanProofChecker(lean_proof_checker_tests.TestLeanProofChecker):
    """lean_proof_checker_tests.TestLeanProofChecker, with its test per directory, under this module's name."""


def load_tests(loader, standard_tests, pattern):
    """Called when the module or a discovery runs (not for a single test id): check every test
    in one parallel campaign instead of one input at a time."""
    TestLeanProofChecker.whole = True
    return standard_tests


if __name__ == "__main__":
    unittest.main()
