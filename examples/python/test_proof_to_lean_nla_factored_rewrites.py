############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites that factor a positive factor out of a comparison
# over Int products, in the Lean reconstruction through the sat.smt clause
# log.
#
# Z3's arith rewriter relates a comparison over products to a simpler one
# when the products share a factor whose cofactor has a known sign:
#   (= (>= (+ (* 3 (* x2 x1 x1)) (* 2 x2)) 2) (<= 1 x2))
#        x2 (3 x1^2 + 2) >= 2 holds exactly when x2 >= 1,
#   (= (>= (* (- 3) x1) 3) (not (<= 0 (+ (* 3 x1) (* 2 (* x0 x0 x1))))))
#        x1 <= -1 holds exactly when x1 (3 + 2 x0^2) < 0.
# Neither side is true or false (round 30 and 31's decided atoms), and the
# reconstructor proves the rewrite by omega or grind over the unfolded
# sides, which do not reason about the products: Lean rejects the
# certificate ("grind failed"). Each direction of such a rewrite is a
# clause over products whose negation has a polynomial refutation (the
# fact times the square of an atom: for x2 <= 0 and x2 (3 x1^2 + 2) >= 2,
# (-x2) x1^2 >= 0), as the nonlinear solver's lemmas do. Of round 30's
# random product inputs (test_proof_to_lean_nonlinear.random_product_instance,
# seeds 1 to 1200), seeds 590 and 667 are lost this way.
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

_XS = "(declare-const x0 Int)\n(declare-const x1 Int)\n(declare-const x2 Int)\n"

# Unsat inputs refuted through a factored rewrite that Lean rejects today.
FACTORED_INPUTS = {
    # x1 <= -1 rewritten as x1 (3 + 2 x0^2) < 0, next to the same product.
    "negative_factor_times_a_positive_cofactor": _XS + "(assert (>= (+ (* (- 3) x1) 0) 3))\n"
                                                       "(assert (< (+ (* 3 x1) (* 2 (* x1 x0 x0)) 0) 0))\n"
                                                       "(assert (<= (+ (* (- 1) (* x1 x1)) (* 2 (* x1 (* x0 x0))) 0) (- 2)))\n"
                                                       "(assert (> (* x1 x2) 0))\n(assert (> x2 0))\n(check-sat)\n",
    "random_product_seed_590": random_product_instance(590),
    "random_product_seed_667": random_product_instance(667),
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestFactoredRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_factored_rewrites_verify(self):
        self.assertNotIn(None, FACTORED_INPUTS.values())
        certificates = {}
        for name, source in FACTORED_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(FACTORED_INPUTS))


if __name__ == "__main__":
    unittest.main()
