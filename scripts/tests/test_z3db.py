############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Dependency-free tests for the SMT-LIB model parser.
############################################
import sys
from pathlib import Path
import unittest

_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / ".github" / "skills" / "z3agent"))
import z3db  # noqa: E402


class TestParseModel(unittest.TestCase):
    def test_preserves_parenthesized_values(self):
        output = """\
(model
  (define-fun x () Int
    (- 1))
  (define-fun q () Real
    (/ 1.0 3.0))
)"""
        self.assertEqual(z3db.parse_model(output), {"x": "(- 1)", "q": "(/ 1.0 3.0)"})

    def test_skips_compound_sorts_before_reading_value(self):
        output = """\
(model
  (define-fun a () (Array Int Int)
    ((as const (Array Int Int)) 0))
  (define-fun b () (_ BitVec 8)
    #x00)
)"""
        self.assertEqual(
            z3db.parse_model(output),
            {
                "a": "((as const (Array Int Int)) 0)",
                "b": "#x00",
            },
        )


if __name__ == "__main__":
    unittest.main()
