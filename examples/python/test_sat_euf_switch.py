############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestSatEufSwitch(unittest.TestCase):
    def test_switch_preserves_bitvector_identity(self):
        for logic in ("QF_FD", "QF_BV"):
            for initial in (False, True):
                for scoped in (False, True):
                    with self.subTest(logic=logic, initial=initial, scoped=scoped):
                        ctx = z3.Context()
                        prefix = "(push)" if scoped else ""
                        suffix = "(pop)" if scoped else ""
                        output = z3.Z3_eval_smtlib2_string(
                            ctx.ref(),
                            f"(set-logic {logic})"
                            f"(set-option :sat.euf {str(initial).lower()})"
                            "(declare-const x (_ BitVec 2))"
                            "(assert (= x #b01))"
                            + prefix + "(check-sat)" + suffix
                            + f"(set-option :sat.euf {str(not initial).lower()})"
                            "(assert (= x #b10))(check-sat)",
                        )
                        self.assertEqual(output, "sat\nunsat\n")

    def test_switch_before_internalization(self):
        ctx = z3.Context()
        output = z3.Z3_eval_smtlib2_string(
            ctx.ref(),
            "(set-logic QF_FD)"
            "(declare-const x (_ BitVec 2))"
            "(assert (= x #b01))(set-option :sat.euf true)"
            "(assert (= x #b10))(check-sat)",
        )
        self.assertEqual(output, "unsat\n")


if __name__ == "__main__":
    unittest.main()
