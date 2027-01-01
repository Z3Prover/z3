"""Check the real logged assumption and its satisfiable mutant on the verified route."""

import unittest

import z3

import lean_proof_checker


class NegatedIteArgumentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_assumption_with_swapped_ite_branches(self):
        source = (lean_proof_checker.TEST_DIR / "log-assume" / "negated-ite-argument" / "input.smt2").read_text(
            encoding="utf-8")
        entries, definitions, rows, _ = lean_proof_checker._log_steps(source)
        candidates = [i for kind, i in rows.get("log assume", ()) if kind == "Bool, unit, with applications"]
        self.assertIn(
            ["=", ["k", ["ite", "p", "r", "q"]], "0"],
            [lean_proof_checker._expand(entries[i][1], definitions) for i in candidates],
            "Z3 did not log the assumption with the guard negation removed and branches swapped",
        )
        for index in candidates:
            with self.subTest(entry=entries[index]):
                mutant, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, index, mutant=True)
                solver = z3.Solver(ctx=z3.Context())
                solver.set("timeout", 10000)
                solver.from_string(mutant)
                self.assertEqual(solver.check(), z3.sat)
                result = lean_proof_checker.check(("log-verified", mutant, log, True))
                self.assertEqual(result["outcome"], "REJECTED", result)

                unit, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, index)
                result = lean_proof_checker.check(("log-verified", unit, log, False))
                self.assertEqual(result["outcome"], "ACCEPTED", result)
