############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites that decide a square equal to a number that is no
# square, in the Lean reconstruction through the sat.smt clause log.
#
# Z3's arith rewriter decides (= (* m m) c) false for some c that are no
# square (20, 35, 99, ...; for 3, 5, 7, 8, 11 the nonlinear solver refutes
# it instead, and rounds 23 and 28 certify those). The certificate's step
# is a rewrite, (= (= (* m m) 20) false), or a cnf lemma whose theory
# clause is that fact when the equality sits in a disjunction. The
# reconstructor gives such a rewrite a sign split of m
# (_sign_split(rewrite=True)), which decides nothing about a square, then
# grind: Lean rejects every one of these certificates ("grind failed").
# The fact is the nonlinear solver's: refuted on the three sides of
# m <= r and -r - 1 < m, for r the integer root of c, by the polynomial
# search with the nested threshold splits of round 28
# (proof_to_lean._threshold_split), which the rewrite path does not call.
# test_proof_to_lean_sign_split's NOT_CERTIFIED keeps (= (* m m) 20); once
# the rewrite is certified it belongs here.
# Validation without Lean, and end-to-end checks that need the z3
# executable and the pinned Lean toolchain.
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

_INTS = "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
_CHECK = "(check-sat)\n"

# Unsat inputs Z3 refutes by a rewrite of a square equal to a nonsquare;
# each exports today and Lean rejects it.
REWRITE_INPUTS = {
    # Pinned as not certified in test_proof_to_lean_sign_split until its rewrite was.
    "square_is_twenty": "(assert (= (* m m) 20))\n",
    "square_is_thirty_five": "(assert (= (* m m) 35))\n",
    "square_is_ninety_nine": "(assert (= (* m m) 99))\n",
    "square_is_a_large_nonsquare": "(assert (= (* n n) 1000003))\n",
    "square_plus_one": "(assert (= (+ (* m m) 1) 21))\n",
    "twice_a_square": "(assert (= (* 2 (* m m)) 40))\n",
    "negated_square": "(assert (= (* (- m) m) (- 20)))\n",
    "square_not_distinct": "(assert (not (distinct (* m m) 50)))\n",
    "square_in_a_conjunction": "(assert (and (= (* m m) 26) (> n 0)))\n",
    # In a disjunction: a cnf lemma over the same fact.
    "square_in_a_disjunction": "(assert (or (= (* m m) 20) (> n 0)))\n(assert (<= n 0))\n",
}
REWRITE_INPUTS = {name: _INTS + source + _CHECK for name, source in REWRITE_INPUTS.items()}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestNonsquareRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_nonsquare_rewrites_verify(self):
        certificates = {}
        for name, source in REWRITE_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(REWRITE_INPUTS))


if __name__ == "__main__":
    unittest.main()
