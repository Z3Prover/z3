"""Lean Arena: one unittest per rules/SLUG/TEST directory from the Bench checkout.

The tests are data: a directory holds the input, input.smt2 (a standalone unsatisfiable SMT-LIB
script written to make Z3 use the rule SLUG), and test.json (the rule, what the input exercises,
and "expect": {route: {class: status}}, the status each class of the rule's steps must reach at
least). This module only runs them: test_SLUG__TEST solves the input, cuts the rule's steps out
of its proof and clause log, checks them on both routes (the scripts, proof_to_lean.py and Lean's
kernel; and for clause-log steps and selected legacy steps the verified checker z3check, built
here by `lake build z3check`), and fails when the input does not make Z3 use its rule, a mutant is
accepted, or a class falls below its expectation. Optional `verified_instances` names conclusions
whose individual verified checks must accept the original and reject the mutant.

Run as a module (or by explicit discovery), every test is checked in one campaign; run by id
(`python3 -m unittest lean_arena_tests.TestLeanArena.test_log_euf_cc__unary_congruence`),
only that test's input is checked. CI caps the workers with Z3_LEAN_ARENA_JOBS and writes the
full campaign's per-rule JSON lines to Z3_LEAN_ARENA_RESULTS.
"""

import json
import os
import re
import unittest

import lean_arena

_SPEC_KEYS = {"rule", "description", "expect"}


def _name(slug, test):
    return "test_%s__%s" % tuple(re.sub(r"[^0-9a-zA-Z]+", "_", part).strip("_") for part in (slug, test))


def _all_tests():
    return [(row, name) for row in lean_arena.ROWS for name in lean_arena.tests(row)]


class TestLeanArena(unittest.TestCase):
    whole = False   # set by load_tests: the module runs, so check every test in one campaign
    results = {}    # SLUG/TEST: (row result, test result)

    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()
        if cls.whole:
            cls._run(None)

    @classmethod
    def _run(cls, selected):
        jobs = int(os.environ.get("Z3_LEAN_ARENA_JOBS", "1"))
        rows, _ = lean_arena.campaign(jobs, selected=selected)
        if selected is None and (output := os.environ.get("Z3_LEAN_ARENA_RESULTS")):
            with open(output, "w", encoding="utf-8") as file:
                file.writelines(json.dumps(row) + "\n" for row in rows)
        for row in rows:
            for test in row["tests"]:
                cls.results["%s/%s" % (row["slug"], test["name"])] = (row, test)

    def check_test(self, slug, name):
        key = "%s/%s" % (slug, name)
        if key not in self.results:
            self._run({key})
        _, test = self.results[key]
        self.assertEqual(test["problems"], [], "%s does not meet its test.json" % key)

    def test_every_test_directory_is_complete_and_names_its_rule(self):
        rules = {row["slug"]: row["key"] for row in lean_arena.ROWS}
        wrong = []
        for directory in sorted(lean_arena.TEST_DIR.iterdir()):
            if directory.name not in rules:
                wrong.append("%s: names no rule of catalog.json" % directory.name)
                continue
            for test in sorted(path for path in directory.iterdir() if path.is_dir()):
                where = "%s/%s" % (directory.name, test.name)
                if not (test / lean_arena.INPUT).is_file() or not (test / lean_arena.SPEC).is_file():
                    wrong.append("%s: needs %s and %s" % (where, lean_arena.INPUT, lean_arena.SPEC))
                    continue
                spec = lean_arena.spec(test)
                if set(spec) - {"verified_instances"} != _SPEC_KEYS or spec["rule"] != rules[directory.name]:
                    wrong.append("%s: test.json needs %s, with rule %r and optional verified_instances"
                                 % (where, sorted(_SPEC_KEYS), rules[directory.name]))
                if "verified_instances" in spec:
                    instances = spec["verified_instances"]
                    if not isinstance(instances, list) or not instances or \
                            any(not isinstance(item, str) or not item for item in instances):
                        wrong.append("%s: verified_instances must be a nonempty list of conclusions" % where)
                for route, by_kind in (spec.get("expect") or {}).items():
                    if route not in lean_arena.ROUTES or not isinstance(by_kind, dict) \
                            or set(by_kind.values()) - {"ACCEPT", "PARTIAL"}:
                        wrong.append("%s: expect must map a route of %s to {class: ACCEPT or PARTIAL}"
                                     % (where, list(lean_arena.ROUTES)))
            strays = sorted(path.name for path in directory.iterdir() if not path.is_dir())
            if strays:
                wrong.append("%s: files outside a test directory: %s" % (directory.name, strays))
        self.assertEqual(wrong, [])
        self.assertTrue(_all_tests(), "the Lean Arena fixture directory contains no cases")

    def test_test_names_are_distinct(self):
        names = [_name(row["slug"], name) for row, name in _all_tests()]
        self.assertEqual(len(names), len(set(names)))


def _add_tests():
    for row, name in _all_tests():
        setattr(TestLeanArena, _name(row["slug"], name),
                lambda self, slug=row["slug"], name=name: self.check_test(slug, name))


_add_tests()


def load_tests(loader, standard_tests, pattern):
    """Called when the module or a discovery runs (not for a single test id): check every test
    in one parallel campaign instead of one input at a time."""
    TestLeanArena.whole = True
    return standard_tests


if __name__ == "__main__":
    unittest.main()
