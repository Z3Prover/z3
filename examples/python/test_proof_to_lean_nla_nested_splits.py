############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Int lemmas over products whose polynomial refutation needs two
# nested splits, in the Lean reconstruction through the sat.smt clause log.
#
# A cut, farkas, bound, or cnf lemma over product atoms is proved by its
# polynomial refutation (_polynomial_certificate, _product_combination),
# and since round 23 one atom may be split once at a threshold k in
# {0, -1, 1} (_threshold_split): x <= k or k < x, each side refuted on its
# own. Some lemmas Z3 logs need a second split on one side, or a threshold
# farther from zero. A square that is no square: m m = c is refuted on
# m >= r + 1 by (m - r - 1)^2 >= 0, on m <= -r - 1 alike, and on
# -r <= m <= r by (m + r)(r - m) >= 0, with r the root of c rounded down,
# two splits at thresholds the facts' constant gives (for 7 and 11 the
# lemma is the nonlinear solver's; Z3's rewriter decides (= (* m m) 20)
# false itself, a rewrite step outside this module). And the six seeds of
# round 19's fuzzing generator (a factor pinned by two bounds next to
# products; iter-019 scratch fuzz.py) that rounds 23 and 24 left over:
# each failing lemma is refuted with one split of one atom and, on one of
# its sides, a second split, at thresholds between -5 and 5 (scratch
# split2.py of iter-028). All of them export today and Lean rejects them
# ("grind failed"). The search stays untrusted: each of the three sides is
# a product combination Lean checks.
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

# m m = c for c no square: three regions around the root.
NONSQUARE_INPUTS = {
    "square_is_seven": _INTS + "(assert (= (* m m) 7))\n" + _CHECK,
    # Formerly test_proof_to_lean_nla and test_proof_to_lean_sign_split's
    # NOT_CERTIFIED square_is_eleven.
    "square_is_eleven": _INTS + "(assert (= (* m m) 11))\n" + _CHECK,
}

# Round 19's fuzzing seeds (group B of iter-024): verbatim.
SEED_INPUTS = {
    "seed_365": "(assert (>= n 2))\n(assert (<= n 2))\n(assert (<= (+ (* 3 m n) 0) 2))\n"
                "(assert (> (+ (* 3 k n) 0) -1))\n(assert (< (+ (* -2 m k) (* 3 k) 0) -2))\n",
    "seed_463": "(assert (>= n -2))\n(assert (<= n -2))\n(assert (>= (+ (* 3 m k) 0) 3))\n"
                "(assert (> (+ (* -1 k m) (* 1 n) (* -1 k) 0) 2))\n(assert (= (+ (* -1 k m) 0) -4))\n",
    "seed_529": "(assert (>= m 2))\n(assert (<= m 2))\n(assert (= (+ (* -1 m n) (* -2 k) 0) 2))\n"
                "(assert (< (+ (* 3 m k) (* 2 m) 0) 2))\n(assert (>= (+ (* 1 n k) 0) 3))\n",
    "seed_845": "(assert (>= n -3))\n(assert (<= n -3))\n(assert (> (+ (* 3 m k) 0) -2))\n"
                "(assert (< (+ (* 2 k n) 0) 0))\n(assert (> (+ (* 2 n m) (* 0 n) 0) 4))\n",
    "seed_856": "(assert (>= m -2))\n(assert (<= m -2))\n(assert (<= (+ (* 1 m k) (* 0 n) (* -3 n) 0) -1))\n"
                "(assert (> (+ (* 3 k n) 0) -3))\n(assert (>= (+ (* 2 n m) (* 1 m) (* 3 n) 0) 3))\n",
    "seed_891": "(assert (>= n 2))\n(assert (<= n 2))\n(assert (= (+ (* -1 k m) 0) -1))\n"
                "(assert (<= (+ (* 2 n k) (* -2 k) (* 2 n) 0) -2))\n",
}
SEED_INPUTS = {name: _INTS + source + _CHECK for name, source in SEED_INPUTS.items()}


def _export(source):
    with warnings.catch_warnings():
        # The nonlinear solver's last lemma on a nonsquare is the empty
        # clause, which Z3's trimmer refuses: the replay reads the untrimmed
        # log, with a warning.
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestNestedSplits(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def verify(self, inputs):
        certificates = {}
        for name, source in inputs.items():
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(inputs))

    def test_squares_that_are_no_squares_verify(self):
        self.verify(NONSQUARE_INPUTS)

    def test_fuzzing_seeds_verify(self):
        self.verify(SEED_INPUTS)


if __name__ == "__main__":
    unittest.main()
