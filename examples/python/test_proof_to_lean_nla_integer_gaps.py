############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites that decide a quadratic inequality false over
# the integers, in the Lean reconstruction through the sat.smt clause log.
#
# Z3's arith rewriter decides some comparisons of a square with a linear
# term false: no integer m satisfies m^2 + 3m <= -3, m^2 + 3m + 2 < 0 (its
# real solutions lie strictly between the roots -2 and -1), or m^2 + 7m <
# -12 (between -4 and -3). The step is a rewrite
# (= (<= (+ (* 3 m) (* m m)) (- 3)) false), or a cnf lemma over that fact
# when the comparison sits in a disjunction. Round 31's product facts
# (_product_fact) prove such a comparison false by the polynomial search,
# but split thresholds only for equalities and distinct: an inequality
# without a refutation as a whole is left to grind, and Lean rejects the
# certificate ("grind failed"). Each is refuted on both sides of a split
# near the vertex, m <= -2 or -1 <= m, by (m + 2)(m + 1) >= 0 (round 23
# and 28's _threshold_split over the fact's bounds). Of round 30's random
# product inputs, seed 1815 (seeds 1200 to 2400) is lost this way.
#
# Whatever decides that an inequality has an integer gap is untrusted, and
# must not abort the reconstruction: constants beyond the float range
# (10^400) must neither crash it nor cost a certificate that verifies today
# (round 33's float square root of the discriminant raised OverflowError on
# such inputs, and was dropped for it).
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_division import _check_in_lean
from test_proof_to_lean_lia import _z3_available
from test_proof_to_lean_nonlinear import random_product_instance

_INTS = "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
_CHECK = "(check-sat)\n"

# Unsat over the integers (two of them over the reals too, but a square of
# an atom alone does not refute them); each exports today and Lean rejects
# its rewrite (or cnf lemma).
GAP_INPUTS = {
    "between_minus_two_and_minus_one": "(assert (<= (+ (* 3 m) (* m m)) (- 3)))\n",
    "between_the_roots_minus_two_and_minus_one": "(assert (< (+ (* m m) (* 3 m) 2) 0))\n",
    "between_minus_four_and_minus_three": "(assert (< (+ (* m m) (* 7 m)) (- 12)))\n",
    "five_m": "(assert (<= (+ (* 5 m) (* m m)) (- 7)))\n",
    "twice_the_square": "(assert (<= (+ (* 2 (* m m)) (* 6 m)) (- 5)))\n",
    "negated_square": "(assert (>= (- (* (- 1) (* m m)) (* 3 m)) 3))\n",
    "in_a_disjunction": "(assert (or (<= (+ (* 3 m) (* m m)) (- 3)) (> n 0)))\n(assert (<= n 0))\n",
}
GAP_INPUTS = {name: _INTS + source + _CHECK for name, source in GAP_INPUTS.items()}
GAP_INPUTS["random_product_seed_1815"] = random_product_instance(1815)


# Constants beyond the float range, in inequalities over one square: three
# verify today and must keep verifying; the last is refuted through a
# quadratic gap next to such a constant.
_HUGE = 10 ** 400
LARGE_CONSTANT_INPUTS = {
    "square_below_a_huge_bound": "(assert (<= (* m m) %d))\n(assert (> m 5))\n(assert (< m 3))\n" % _HUGE,
    "negated_square_above_a_huge_bound": "(assert (>= (- (* m m)) (- %d)))\n(assert (> m 5))\n(assert (< m 3))\n"
                                         % _HUGE,
    "huge_bound_in_a_disjunction": "(assert (or (<= (* m m) %d) (> n 0)))\n(assert (< n 0))\n(assert (> m 5))\n"
                                   "(assert (< m 3))\n" % _HUGE,
}
LARGE_CONSTANT_INPUTS = {name: _INTS + source + _CHECK for name, source in LARGE_CONSTANT_INPUTS.items()}
# A gap next to a huge constant: verifies once the gap is certified.
GAP_NEXT_TO_A_HUGE_CONSTANT = (_INTS + "(assert (or (<= (+ (* m m) (* 3 m)) (- 3)) (> (* n n) %d)))\n"
                               "(assert (< n 3))\n(assert (> n (- 3)))\n" % _HUGE + _CHECK)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestIntegerGapRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_integer_gaps_verify(self):
        self.assertIsNotNone(GAP_INPUTS["random_product_seed_1815"])
        certificates = {}
        for name, source in GAP_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(GAP_INPUTS))

    def test_constants_beyond_the_float_range_verify(self):
        inputs = dict(LARGE_CONSTANT_INPUTS, gap_next_to_a_huge_constant=GAP_NEXT_TO_A_HUGE_CONSTANT)
        for name, source in inputs.items():
            with self.subTest(name=name):
                _check_in_lean(self, source, _export(source))


if __name__ == "__main__":
    unittest.main()
