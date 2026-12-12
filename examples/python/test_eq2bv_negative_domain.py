############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestEq2BvNegativeDomain(unittest.TestCase):
    def test_optimize_preserves_negative_integer_values(self):
        for lower in (None, -3, 0):
            with self.subTest(lower=lower):
                x, y = z3.Ints("x y")
                opt = z3.Optimize()
                opt.add(x <= 0, x != 0)
                if lower is not None:
                    opt.add(x >= lower)
                opt.minimize(y)
                self.assertEqual(opt.check(), z3.unsat if lower == 0 else z3.sat)
                if lower != 0:
                    self.assertLess(opt.model().eval(x).as_long(), 0)

    def test_eq2bv_preserves_models_with_or_without_nonnegative_bound(self):
        for lower in (None, -2, 0, 1):
            with self.subTest(lower=lower):
                x = z3.Int("x")
                goal = z3.Goal()
                goal.add(x <= 3, x != 0, x != 1)
                if lower is not None:
                    goal.add(x >= lower)
                result = z3.Tactic("eq2bv")(goal)
                solver = z3.Solver()
                solver.add(result[0].as_expr())
                self.assertEqual(solver.check(), z3.sat)
                model = result[0].convert_model(solver.model())
                self.assertTrue(z3.is_true(model.eval(goal.as_expr())))


if __name__ == "__main__":
    unittest.main()
