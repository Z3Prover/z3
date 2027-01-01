"""Sort boundaries for the verified route's one-bit Boolean encoding."""

import sys
import unittest
from unittest.mock import patch

import z3

import lean_proof_checker


class CheckerBitVectorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with patch.object(sys, "path", [str(lean_proof_checker.CHECKER_DIR), *sys.path]):
            import z3cert
        cls.reader = z3cert

    def test_same_named_boolean_and_bit_vector_stay_independent(self):
        source = """
        (declare-const x Bool)
        (declare-const x (_ BitVec 1))
        (assert (as x Bool))
        (assert (not ((_ bit2bool 0) (as x (_ BitVec 1)))))
        """
        graph = self.reader.Graph()
        memo = {}
        boolean, negated_bit = [self.reader.from_z3(graph, a, memo) for a in z3.parse_smt2_string(source)]
        bit, = graph.nodes[negated_bit][1]
        self.assertNotEqual(boolean, bit)
        self.assertEqual(graph.nodes[boolean][0], "bv")
        self.assertEqual(graph.nodes[bit][0], "bv")

    def test_log_rejects_ill_sorted_one_bit_terms(self):
        declarations = "(declare-fun a () (_ BitVec 1)) (declare-fun b () (_ BitVec 1)) (declare-fun p () Bool)\n"
        for command, reason in [
            ("(assume (= a p))", "bit-vector equality .* requires two"),
            ("(assume ((_ bit2bool 0) p))", "requires one"),
            ("(assume ((_ bit2bool 1) a))", "unsupported bit2bool index"),
            ("(assume a)", "expected a non-bit-vector term"),
            ("(define-const bad (_ BitVec 1) ((_ bit2bool 0) a))", "expected a .* constant"),
            ("(define-const bad Int ((_ bit2bool 0) a))", "wrong sort .* bad"),
            ("(define-const bad Int (= a b))", "wrong sort .* bad"),
            ("(define-const bad Int (not ((_ bit2bool 0) a)))", "wrong sort .* bad"),
        ]:
            with self.subTest(command=command), self.assertRaisesRegex(ValueError, reason):
                list(self.reader.Log(self.reader.Graph(), declarations + command).steps())

    def test_log_cannot_mix_vector_widths_or_project_a_missing_bit(self):
        declarations = "(declare-fun a () (_ BitVec 1)) (declare-fun b () (_ BitVec 2))\n"
        for command, reason in [
            ("(assume (= a b))", "operands of the same width"),
            ("(define-const alias (_ BitVec 2) a)", r"expected a \(_ BitVec 2\) constant"),
            ("(assume ((_ bit2bool 2) b))", "unsupported bit2bool index"),
        ]:
            with self.subTest(command=command), self.assertRaisesRegex(ValueError, reason):
                list(self.reader.Log(self.reader.Graph(), declarations + command).steps())
