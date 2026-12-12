############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestOptLexRepeatedObjectives(unittest.TestCase):
    def test_bitvector_objectives_after_repeated_integer_objective(self):
        for maximize_first in (False, True):
            for width in (1, 3):
                with self.subTest(maximize_first=maximize_first, width=width):
                    b = z3.BitVec("b", 2)
                    c = z3.BitVec("c", width)
                    opt = z3.Optimize()
                    first, second = (
                        (opt.maximize, opt.minimize) if maximize_first
                        else (opt.minimize, opt.maximize)
                    )
                    handles = [
                        first(z3.BV2Int(b)), second(z3.BV2Int(b)),
                        first(c), second(c),
                    ]
                    self.assertEqual(opt.check(), z3.sat)
                    expected_b = 3 if maximize_first else 0
                    expected_c = (1 << width) - 1 if maximize_first else 0
                    for handle, expected in zip(
                        handles, (expected_b, expected_b, expected_c, expected_c)
                    ):
                        self.assertEqual(handle.lower().as_long(), expected)
                        self.assertEqual(handle.upper().as_long(), expected)
                    self.assertEqual(opt.model().eval(b).as_long(), expected_b)
                    self.assertEqual(opt.model().eval(c).as_long(), expected_c)


if __name__ == "__main__":
    unittest.main()
