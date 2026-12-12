############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestElimPredicatesArithMacro(unittest.TestCase):
    def test_recursive_arithmetic_definition_is_not_eliminated(self):
        for body in (
            "(declare-const u (_ BitVec 8))"
            "(assert (= (bvadd u (bvmul #x02 u)) #xff))"
            "(push)(assert (not (= u #x55)))",
            "(declare-const x Int)(declare-const y Int)"
            "(assert (= (+ x (* x y)) 6))"
            "(push)(assert (= y 1))(assert (not (= x 3)))",
            "(declare-const u (_ BitVec 8))"
            "(assert (= (bvadd (bvneg u) (bvmul #x02 u)) #x55))"
            "(push)(assert (not (= u #x55)))",
        ):
            with self.subTest(body=body):
                ctx = z3.Context()
                output = z3.Z3_eval_smtlib2_string(
                    ctx.ref(),
                    "(set-option :timeout 10000)"
                    "(set-simplifier elim-predicates)" + body + "(check-sat)",
                )
                self.assertEqual(output, "unsat\n")

    def test_nonrecursive_definition_still_reconstructs_model(self):
        ctx = z3.Context()
        output = z3.Z3_eval_smtlib2_string(
            ctx.ref(),
            "(set-option :model_validate true)"
            "(set-simplifier elim-predicates)"
            "(declare-const x Int)(declare-const y Int)"
            "(assert (= (+ x y) 6))"
            "(push)(assert (= y 1))(check-sat)(get-value (x y))",
        )
        self.assertEqual(output, "sat\n((x 5)\n (y 1))\n")


if __name__ == "__main__":
    unittest.main()
