############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestElimTermIteScopes(unittest.TestCase):
    def test_cached_ite_definition_is_recreated_after_pop(self):
        for depth in (1, 2):
            with self.subTest(depth=depth):
                ctx = z3.Context()
                output = z3.Z3_eval_smtlib2_string(
                    ctx.ref(),
                    "(set-option :model_validate true)"
                    "(set-simplifier elim-term-ite)"
                    "(declare-const x Int)"
                    f"(push {depth})"
                    "(assert (= (ite (> x 0) 1 2) (* 2 (ite (> x 0) 1 2))))"
                    "(check-sat)"
                    f"(pop {depth})"
                    "(assert (= (ite (> x 0) 1 2) 3))"
                    "(check-sat)",
                )
                self.assertEqual(output, "unsat\nunsat\n")

    def test_outer_definition_survives_pop_and_repeated_checks(self):
        ctx = z3.Context()
        output = z3.Z3_eval_smtlib2_string(
            ctx.ref(),
            "(set-option :model_validate true)"
            "(set-simplifier elim-term-ite)"
            "(declare-const x Int)(declare-const y Int)"
            "(assert (= y (+ (ite (> x 0) 1 2) (ite (> x 0) 1 2))))"
            "(check-sat)(push)(assert (= y 3))(check-sat)(pop)"
            "(check-sat)(assert (= (ite (> x 0) 1 2) 3))(check-sat)",
        )
        self.assertEqual(output, "sat\nunsat\nsat\nunsat\n")


if __name__ == "__main__":
    unittest.main()
