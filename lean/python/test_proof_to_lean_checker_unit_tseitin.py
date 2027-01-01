"""Check reduced ITE lemmas using the native prefix, not assumptions from the hint."""

import unittest

import z3

import lean_arena


class UnitTseitinTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()

    def test_ite_unit_requires_the_logged_guard(self):
        cases = (
            ("log tseitin ite", "units-first", "negative, unit"),
            ("log tseitin ite-term", "guard-unit-first", "positive, unit"),
        )
        for rule, name, kind in cases:
            with self.subTest(rule=rule):
                path = lean_arena.TEST_DIR / lean_arena.slug(rule) / name / lean_arena.INPUT
                source = path.read_text(encoding="utf-8")
                entries, definitions, rows, _ = lean_arena._log_steps(source)
                indices = [i for shape, i in rows[rule] if shape == kind]
                self.assertEqual(len(indices), 1)
                index = indices[0]
                lemma = entries[index]
                negated = lean_arena._negate(lemma[1])
                self.assertIn(["assume", "c"], entries[:index])

                for keep_guard in (False, True):
                    with self.subTest(keep_guard=keep_guard):
                        prefix = [entry for entry in entries[:index]
                                  if keep_guard or entry != ["assume", "c"]]
                        units = [literal for tag, *args in prefix if tag == "assume" for literal in args]
                        assertions = [
                            "(assert %s)" % lean_arena._sexpr_text(lean_arena._expand(unit, definitions))
                            for unit in units + [negated]
                        ]
                        cutout = "\n".join([lean_arena._declarations_of(source), *assertions, "(check-sat)"])
                        log = "\n".join(map(lean_arena._sexpr_text, [
                            *prefix, lemma, ["assume", negated], ["declare-fun", "rup", [], "Proof"],
                            ["infer", "rup"],
                        ]))
                        result = lean_arena.check(("log-verified", cutout, log, not keep_guard))
                        if keep_guard:
                            self.assertEqual((result["by"], result["outcome"]), ("z3check", "ACCEPTED"), result)
                        else:
                            solver = z3.Solver(ctx=z3.Context())
                            solver.set("timeout", 10000)
                            solver.from_string(cutout)
                            self.assertEqual(solver.check(), z3.sat)
                            self.assertEqual(result["outcome"], "REJECTED", result)
