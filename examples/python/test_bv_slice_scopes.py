############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestBvSliceScopes(unittest.TestCase):
    def test_popped_slice_keys_are_not_reused(self):
        for simplifier in ("bv-slice", "(and-then bv-slice solve-eqs)"):
            with self.subTest(simplifier=simplifier):
                ctx = z3.Context()
                output = z3.Z3_eval_smtlib2_string(
                    ctx.ref(),
                    f"(set-simplifier {simplifier})"
                    "(declare-fun c () (_ BitVec 8))"
                    "(declare-fun s () (_ BitVec 8))"
                    "(push)"
                    "(declare-fun c!x1 () (_ BitVec 8))"
                    "(declare-fun c0!x1 () (_ BitVec 8))"
                    "(declare-fun s1!x1 () (_ BitVec 8))"
                    "(declare-fun y!x1 () (_ BitVec 8))"
                    "(push)"
                    "(assert (= s1!x1 (bvxor s (bvxor c0!x1 c!x1))))"
                    "(assert (= s (concat ((_ extract 6 0)"
                    " (bvor (bvand s c0!x1)"
                    " (bvor (bvand s c!x1) (bvand c0!x1 c!x1)))) (_ bv0 1))))"
                    "(push)(assert (= y!x1 (bvadd s1!x1 s)))"
                    "(check-sat)(pop 3)"
                    "(assert (= c #b01010111))(check-sat)"
                    "(declare-fun a!x2 () (_ BitVec 4))"
                    "(declare-fun b!x2 () (_ BitVec 4))"
                    "(declare-fun c!x2 () (_ BitVec 4))"
                    "(assert (not (= (bvmul a!x2 (bvmul b!x2 c!x2))"
                    " (bvmul (bvmul a!x2 b!x2) c!x2))))(check-sat)",
                )
                self.assertEqual(output, "sat\nsat\nunsat\n")
                ctx.owner = False
                z3.Z3_del_context(ctx.ref())

    def test_table_growth_and_nested_boundary_undo(self):
        ctx = z3.Context()
        declarations = "".join(
            f"(declare-const x{i} (_ BitVec 8))" for i in range(100)
        )
        slices = "".join(
            f"(assert (= x{i} (concat #x0 ((_ extract 3 0) x{i}))))"
            for i in range(100)
        )
        output = z3.Z3_eval_smtlib2_string(
            ctx.ref(),
            "(set-simplifier bv-slice)" + declarations
            + "(assert (= x0 (concat #x0 ((_ extract 3 0) x0))))"
            + "(push)" + slices + "(check-sat)"
            + "(push)(assert (= ((_ extract 1 0) x0) #b01))(check-sat)"
            + "(pop 2)(assert (= x0 #xff))(check-sat)",
        )
        self.assertEqual(output, "sat\nsat\nunsat\n")


if __name__ == "__main__":
    unittest.main()
