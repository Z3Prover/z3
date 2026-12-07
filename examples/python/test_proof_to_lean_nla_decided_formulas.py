############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites of Boolean combinations of product atoms its
# rewriter decides, in the Lean reconstruction through the sat.smt clause
# log.
#
# Z3's arith rewriter decides some comparisons over Int products by
# themselves: a square is nonnegative ((<= (* 2 (* n n)) (- 1)) is false,
# (>= (* n n) 0) true) and a square is no nonsquare ((= (* m m) 35) false).
# Round 30 certifies a rewrite of one such atom to true or false
# (_decided_product_rewrite, _product_fact: the atom's fact proved by the
# polynomial search, with threshold splits, as a shared theorem). When the
# atom sits in a disjunction, conjunction, negation, or implication, Z3
# rewrites the whole formula at once, (= (or A B) false), (= (or A B) A),
# (= (not (and A (not B))) false), and the reconstructor proves that
# rewrite by omega or grind over the unfolded sides, which know neither
# fact: Lean rejects the certificate ("grind failed"). Of round 30's random
# product inputs (test_proof_to_lean_nonlinear.random_product_instance,
# seeds 1 to 1200), seed 703 is lost this way. Each rewrite is its atoms'
# facts and a propositional step.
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

# Unsat inputs, each refuted through one rewrite of a formula over decided
# product atoms; each exports today and Lean rejects that rewrite.
DECIDED_INPUTS = {
    # (= (or A B) false): a negative square, a nonsquare.
    "negative_square_or_nonsquare": "(assert (or (<= (* 2 (* n n)) (- 1)) (= (* m m) 35)))\n",
    "two_negative_squares": "(assert (or (= (* 2 (* n n)) (- 5)) (<= (* 2 (* n n)) (- 1))))\n",
    "three_decided_atoms": "(assert (or (= (* n n) 35) (= (* m m) 99) (< (* k k) 0)))\n",
    # (= (or A B) A): B decided false, A kept.
    "one_atom_dropped": "(assert (or (= (* n n) (- 5)) (<= (* n n) (- 1))))\n",
    # Under a negation and an implication: a square is nonnegative.
    "negated_conjunction": "(assert (not (and (>= (* n n) 0) (not (= (* m m) 35)))))\n",
    "implication": "(assert (=> (>= (* n n) 0) (= (* m m) 35)))\n",
}
DECIDED_INPUTS = {name: _INTS + source + _CHECK for name, source in DECIDED_INPUTS.items()}
DECIDED_INPUTS["random_product_seed_703"] = random_product_instance(703)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestDecidedFormulaRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_rewrites_of_decided_atoms_verify(self):
        self.assertIsNotNone(DECIDED_INPUTS["random_product_seed_703"])
        certificates = {}
        for name, source in DECIDED_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(DECIDED_INPUTS))


if __name__ == "__main__":
    unittest.main()
