############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Int lemmas over products whose polynomial refutation needs a
# case split on one atom, in the Lean reconstruction through the sat.smt
# clause log.
#
# A cut, farkas, bound, or cnf lemma over product atoms is proved by its
# polynomial refutation (_polynomial_certificate, _product_combination):
# products of two of the facts its literals deny, and a linear
# combination. Some lemmas Z3 logs have no such refutation as a whole but
# one on each side of a split of one atom at an integer threshold,
# x <= k or x >= k + 1:
#   - the boundary probe's QF_NIA LassoRanker
#     LeikeHeizmann-WST2014-Ex5_false-termination...: six cut lemmas such as
#     o21 nu0 + o20 lambda0 = 0, o21 >= 1, a21 >= 1, a21 nu0 <= 0,
#     lambda0 >= 1, o20 <= -1 (on nu0 >= 1, (a21 - 1)(nu0 - 1) >= 0
#     refutes a21 nu0 <= 0; on nu0 <= 0 the products of the bounds refute
#     the sum). They go to grind, which fails, and the probe reports the
#     certificate as checker-rejected, its one possible defect;
#   - z3test regressions/smt2/nl37.smt2's queries 2 and 5, x x = 2 over
#     Int: a cnf lemma over x x = 2 and x >= -1, refuted on x >= 2 by
#     (x - 2)^2 >= 0 and on x <= 1 by (x + 1)(1 - x) >= 0. Lean rejects
#     both certificates ("grind failed").
# In every case one split of one atom suffices; the search's facts stay
# products of two (proof_certificate.polynomial_refutation), and Lean proves
# each side as it proves a split equality today (Int.lt_or_gt_of_ne,
# round 19), here by Int.le_or_lt. Validation without Lean, and end-to-end
# checks that need the z3 executable and the pinned Lean toolchain.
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

# The probe's QF_NIA benchmark, in z3's own sample (status unknown in the
# file; z3 refutes it in about 0.1 s).
LEIKE_HEIZMANN = (_EXAMPLES.parent.parent / "fstar" / "benchmarks" / "smtlib-sample" / "QF_NIA" / "LassoRanker"
                  / "LeikeHeizmann-WST2014-Ex5_false-termination.c_Iteration1_Lasso+nonterminationTemplate_0.smt2")

# z3test regressions/smt2/nl37.smt2, verbatim (MIT license, Copyright (c)
# Microsoft Corporation). Queries 2 and 5 are unsat over Int (x x = 2);
# the Real queries are outside the fragments.
Z3TEST_NL37 = """
; Copyright (c) 2015 Microsoft Corporation
(set-option :pp.decimal true)
(declare-const x Int)
(declare-const y Int)
(push)
(assert
  (and
   (= (* x y) 0)
   (not (= x 0))
   (not (= y 0))))
(check-sat)
(pop)
(check-sat)
(assert (= (* x x) 2))
(check-sat)

(reset)

(declare-const x Real)
(declare-const y Real)
(assert
  (and
   (= (* x y) 0.0)
   (not (= x 0.0))
   (not (= y 0.0))))
(check-sat)

(reset)
(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (= (* x y) 0)
   (not (= x 0))
   (not (= y 0))))
(check-sat)

(reset)

(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(assert (= (* x x) 2))
(check-sat)

(reset)

(set-logic QF_NRA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Real)
(assert (= (* x x) 2.0))
(assert (< x 0.0))
(check-sat)
(get-model)
"""

# (source, query) of the inputs: each exports today, and Lean rejects it.
SPLIT_INPUTS = {
    # 3 is no square, refuted on both sides of m <= 1 (test_proof_to_lean_sign_split pinned it
    # as failing in Lean before).
    "square_is_three": ("(declare-const m Int)\n(assert (= (* m m) 3))\n(check-sat)\n", None),
    "z3test_nl37_q2": (Z3TEST_NL37, 2),
    "z3test_nl37_q5": (Z3TEST_NL37, 5),
    "leike_heizmann_ex5": (LEIKE_HEIZMANN.read_text(), None),
}


def _export(source, query=None):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source, query=query)


class TestSplitRefutations(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_lemmas_refuted_on_both_sides_of_a_split_verify(self):
        certificates = {}
        for name, (source, query) in SPLIT_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source, query)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(SPLIT_INPUTS))


if __name__ == "__main__":
    unittest.main()
