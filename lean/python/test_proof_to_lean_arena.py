"""Lean Arena regression: every Z3 inference rule checks at least as well as in lean/arena/results.json.

One test per row of lean_arena.ROWS, the catalog of Z3's inference rules. A rule's unit tests come
from its own cases, the standalone SMT-LIB scripts in data/arena/rules/SLUG/ (lean_arena.CASE_DIR,
SLUG = row["slug"]). Each run solves the cases again, cuts the steps of the rule out of their proofs
and clause logs, and checks them on both routes: the scripts (proof_to_lean.py and Lean's kernel,
about half a second a step) and, for clause-log steps, the verified checker z3check (built here by
`lake build z3check`). A rule that checks fewer unit tests on a route than the checked-in results
fails its test; a case that does not make Z3 use its rule fails test_every_case_uses_its_rule; an
accepted mutant fails test_no_mutant_is_accepted. After an intended change, record it with
`python3 lean_arena.py run --round <name> --note <what changed>`.

check_class pins one class of one rule on one route, for a test that a fix must make pass, for
example `self.check_class("monotonicity", "+ over Int", "scripts")`. A rule or class that no case
exercises yet gets a case: a new file data/arena/rules/SLUG/NAME.smt2.
"""

import json
import os
import re
import unittest

import lean_arena


def _accepted(row, route):
    return sum((lean_arena._route(item, route) or {}).get("outcome") == "ACCEPTED" for item in row["instances"])


class TestLeanArena(unittest.TestCase):
    rows = None

    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()
        cls.baseline = {row["key"]: row for row in
                        json.loads(lean_arena.RESULTS.read_text(encoding="utf-8"))["rows"]}
        jobs = max(1, (os.cpu_count() or 2) // 2)
        rows, _ = lean_arena.campaign(jobs)
        cls.rows = {row["key"]: row for row in rows}

    def test_the_rows_are_those_of_the_checked_in_results(self):
        self.assertEqual(list(self.rows), list(self.baseline))

    def test_every_case_uses_its_rule(self):
        missed = ["%s/%s: %s" % (row["slug"], name, why) for row in self.rows.values()
                  for name, why in row["missed"].items()]
        self.assertEqual(missed, [], "cases that do not make Z3 use their rule")

    def test_every_case_directory_is_a_rule(self):
        slugs = {row["slug"] for row in lean_arena.ROWS}
        strays = sorted(path.name for path in lean_arena.CASE_DIR.iterdir() if path.name not in slugs)
        self.assertEqual(strays, [], "case directories that name no rule of lean_arena.ROWS")

    def test_no_mutant_is_accepted(self):
        accepted = ["%s (%s, %s)" % (key, item["fixture"], route) for key, row in self.rows.items()
                    for item in row["instances"] for route in lean_arena.ROUTES
                    if ((lean_arena._route(item, route) or {}).get("mutant") or {}).get("outcome") == "ACCEPTED"]
        self.assertEqual(accepted, [], "the checker accepted wrong steps")

    def check_row(self, key):
        row, baseline = self.rows[key], self.baseline.get(key)
        self.assertIsNotNone(baseline, "%s is not in lean/arena/results.json" % key)
        for route in lean_arena.ROUTES:
            self.assertNotEqual(lean_arena.route_status(row, route), "UNSOUND", route)
            failed = [(item["fixture"], result.get("outcome"), result.get("detail", "")[:300])
                      for item in row["instances"] for result in [lean_arena._route(item, route) or {}]
                      if result and result.get("outcome") != "ACCEPTED"]
            self.assertGreaterEqual(_accepted(row, route), _accepted(baseline, route),
                                    "%s, %s: %d unit tests check, %d did in results.json; failing: %s"
                                    % (key, route, _accepted(row, route), _accepted(baseline, route), failed))

    def check_class(self, key, kind, route):
        """Every unit test of class kind of rule key checks on route, and its mutants are rejected."""
        row = self.rows[key]
        known = sorted({item["kind"] for item in row["instances"]})
        self.assertIn(kind, known, "%s has no class %r in its cases' proofs; its classes: %s" % (key, kind, known))
        items = [item for item in row["instances"] if item["kind"] == kind]
        status = lean_arena.route_status(dict(row, instances=items), route)
        failed = [(item["fixture"], result.get("outcome"), (result.get("detail") or "")[:300],
                   (result.get("mutant") or {}).get("outcome"))
                  for item in items for result in [lean_arena._route(item, route) or {}]]
        self.assertEqual(status, "ACCEPT", "%s / %s on %s: %s; unit tests (case, outcome, detail, mutant): %s"
                         % (key, kind, route, status, failed))

    # Uninterpreted function applications in the verified checker. A step whose literals mention
    # (f x) needs nothing about f when the application is an opaque term: an input clause follows
    # from its assertion, unit propagation is propositional, and a Farkas or implied-equality
    # lemma is linear arithmetic over the terms (f x), (f y). z3cert.py stops on such a step with
    # "unsupported operator: f", so z3check never sees it. (The congruence lemmas themselves,
    # `log euf / with applications`, need a rule of their own and are not pinned here.)

    def test_verified_checker_takes_input_clauses_with_applications(self):
        self.check_class("log assume", "Int, unit, with applications", "verified")

    def test_verified_checker_takes_unit_propagation_with_applications(self):
        self.check_class("log rup", "Int, unit, with applications", "verified")

    def test_verified_checker_takes_farkas_lemmas_with_applications(self):
        self.check_class("log farkas", "Int, binary, with applications", "verified")
        self.check_class("log farkas", "Real, binary, with applications", "verified")

    def test_verified_checker_takes_implied_equalities_with_applications(self):
        self.check_class("log implied-eq", "Int, binary, with applications", "verified")


def _add_row_tests():
    for row in lean_arena.ROWS:
        name = "test_" + re.sub(r"[^0-9a-zA-Z]+", "_", row["key"].replace("*", " star").replace("~", " oeq")).strip("_")
        setattr(TestLeanArena, name, lambda self, key=row["key"]: self.check_row(key))


_add_row_tests()


if __name__ == "__main__":
    unittest.main()
