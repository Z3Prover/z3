############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestSpecialRelationsMixedSorts(unittest.TestCase):
    def test_order_models_exclude_other_sorts(self):
        for order in ("linear-order", "piecewise-linear-order", "tree-order"):
            for reverse in (False, True):
                with self.subTest(order=order, reverse=reverse):
                    ctx = z3.Context()
                    orders = [
                        "(assert ((_ partial-order 0) a b))",
                        f"(assert ((_ {order} 0) 0 1))",
                    ]
                    if reverse:
                        orders.reverse()
                    output = z3.Z3_eval_smtlib2_string(
                        ctx.ref(),
                        "(declare-sort U 0)"
                        "(declare-const a U)(declare-const b U)(declare-const c U)"
                        + "".join(orders)
                        + "(assert (= a c))(check-sat)(get-model)",
                    )
                    self.assertTrue(output.startswith("sat\n"), output)
                    self.assertNotIn("error", output)
                    self.assertIn("define-fun", output)


if __name__ == "__main__":
    unittest.main()
