############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for lemmas of Z3's nonlinear solver over a factor pinned by two
# opposite bounds, in the Lean reconstruction through the sat.smt clause
# log. z3test's regressions/smt2/nl13.smt2 is such an input: x1 <= -1 and
# x1 >= -1, and Z3's lemma (hint nla-unsupported) concludes the equality
# x1 x2 + x2 = 0 from the two bounds. The pipeline certifies a lemma of the
# nonlinear solver when the facts its literals deny have a polynomial
# refutation (proof_certificate.polynomial_refutation), which multiplies an
# equality by an atom but takes two opposite bounds for two facts, not an
# equality; and polynomial_facts has no facts for a clause with an equality
# literal (its complement, a disequality, is none). So every such lemma is
# left uncertified and the refutation is rejected: "the refutation uses a
# lemma of the nonlinear solver, which is not certified: nla-unsupported".
# The same lemmas refute the probe's QF_NIA LassoRanker
# LeikeHeizmann-WST2014-Ex5 and leipzig/term-unsat-01 (among others there).
# Adapted from loop/lean 4e9b5ed3b (another loop's tests of the same gap).
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
from fractions import Fraction
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_division import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

# z3test regressions/smt2/nl13.smt2, verbatim (MIT license, Copyright (c)
# Microsoft Corporation): the same query twice, the second after a reset
# under QF_NIA and auto-config.
Z3TEST_NL13 = """
; Copyright (c) 2015 Microsoft Corporation
(set-option :produce-models true)
(declare-const x1 Int)
(declare-const x2 Int)
(declare-const x3 Int)
(assert
  (and
   (> (+ (* x1 x2) x3) 0)
   (<= x1 (- 1))
   (>= x1 (- 1))
   (>= x2 x3)
   (<= x2 x3)
   ))
(check-sat)

(reset)
(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x1 Int)
(declare-const x2 Int)
(declare-const x3 Int)
(assert
  (and
   (> (+ (* x1 x2) x3) 0)
   (<= x1 (- 1))
   (>= x1 (- 1))
   (>= x2 x3)
   (<= x2 x3)
   ))
(check-sat)



"""

_INTS = "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"


def _numeral(value):
    return "(- %d)" % -value if value < 0 else "%d" % value


def _pinned(value):
    return "(assert (<= m %s))\n(assert (>= m %s))\n" % (_numeral(value), _numeral(value))


# Documented inputs, all unsat, each refuted by Z3 with a lemma of its
# nonlinear solver over m pinned to a value c by two bounds: m t - c t = 0
# for a term t (the logged lemma, an equality), or a bound on m t.
PINNED_INPUTS = {
    # Formerly test_proof_to_lean_nonlinear.py's REJECTED_INPUTS
    # equality_as_two_bounds: nl13's query.
    "equality_as_two_bounds": _INTS + "(assert (> (+ (* m n) k) 0))\n" + _pinned(-1)
                              + "(assert (>= n k))\n(assert (<= n k))\n(check-sat)\n",
    # m = 1: m n - n = 0 and m k - k = 0.
    "pinned_to_one_in_a_sum": _INTS + _pinned(1) + "(assert (< (+ (* m n) (* m k)) (+ n k)))\n(check-sat)\n",
    # m = -1 against its own multiple of n.
    "pinned_to_minus_one": _INTS + _pinned(-1) + "(assert (< (+ (* m n) k) (+ (* (- 1) n) k)))\n(check-sat)\n",
    # Two products of the pinned factor, for other values.
    "two_products_minus_three": _INTS + _pinned(-3)
                                + "(assert (> (+ (* m n) (* m k)) (* (- 3) (+ n k))))\n(check-sat)\n",
    "two_products_two": _INTS + _pinned(2) + "(assert (> (+ (* m n) (* m k)) (* 2 (+ n k))))\n(check-sat)\n",
    "two_products_five": _INTS + _pinned(5) + "(assert (> (+ (* m n) (* m k)) (* 5 (+ n k))))\n(check-sat)\n",
    # m = 0: the lemma concludes a bound, 0 <= m n, from the two bounds
    # (the equality m = 0 times the atom n).
    "pinned_to_zero": _INTS + _pinned(0) + "(assert (< (+ (* m n) k) k))\n(check-sat)\n",
    # m = 0 against a strict bound on m n alone: the logged lemma is the
    # empty clause, the hint lists the two bounds and (not (<= 0 (* m n))).
    "pinned_to_zero_alone": _INTS + _pinned(0) + "(assert (< (* m n) 0))\n(check-sat)\n",
}


def _export(source, query=None):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source, query=query)


def _cases():
    """(name, source, query) of every input of this file."""
    return ([(name, source, None) for name, source in PINNED_INPUTS.items()]
            + [("z3test_nl13_q%d" % query, Z3TEST_NL13, query) for query in (0, 1)])


class TestOppositeBoundsSearch(unittest.TestCase):
    """The polynomial search, without z3's executable or Lean."""

    def test_two_opposite_bounds_are_an_equality(self):
        # m >= -1 and m <= -1 state m + 1 = 0, which times the atom n refutes
        # m n + n >= 1 (formerly the "two bounds" case of
        # test_proof_to_lean_nla.py's test_facts_without_a_refutation).
        m, n = 0, 1
        one = Fraction(1)
        for value in (-1, 2):
            with self.subTest(value=value):
                facts = [(False, {(m,): one, (): -value * one}), (False, {(m,): -one, (): value * one}),
                         (False, {(m, n): one, (n,): -value * one, (): -one})]
                self.assertIsNotNone(proof_certificate.polynomial_refutation(facts))

    def test_bounds_that_do_not_pin_a_factor_are_no_equality(self):
        # 1 <= m <= 2 and m n - 2 n >= 1: satisfiable (m = 1, n = -1), so no
        # refutation, nor one from two bounds on different forms
        # (m >= 2, n <= 2, m n - 2 n >= 1: m = 3, n = 1).
        m, n = 0, 1
        one = Fraction(1)
        for name, facts in [
                ("a range", [(False, {(m,): one, (): -one}), (False, {(m,): -one, (): 2 * one}),
                             (False, {(m, n): one, (n,): -2 * one, (): -one})]),
                ("two forms", [(False, {(m,): one, (): -2 * one}), (False, {(n,): -one, (): 2 * one}),
                               (False, {(m, n): one, (n,): -2 * one, (): -one})])]:
            with self.subTest(name=name):
                self.assertIsNone(proof_certificate.polynomial_refutation(facts))


class TestPinnedFactorExport(unittest.TestCase):
    """The clause-log certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_lemmas_over_a_pinned_factor_are_certified(self):
        for name, source, query in _cases():
            with self.subTest(name=name):
                hints = _hints(_export(source, query))
                self.assertIn("nla", hints)
                self.assertFalse(hints & {"nla-unsupported", "nlsat-assumed", "unsupported"}, hints)


class TestPinnedFactorLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_pinned_factor_inputs_verify(self):
        certificates = {}
        for name, source, query in _cases():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export(source, query))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), {name for name, _, _ in _cases()})


if __name__ == "__main__":
    unittest.main()
