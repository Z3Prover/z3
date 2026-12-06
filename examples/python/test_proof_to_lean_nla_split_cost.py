############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the cost of the threshold-split search over Int lemmas over
# products (proof_to_lean._threshold_split), in polynomial searches (each a
# z3 call of proof_certificate.polynomial_refutation, about 0.03 to 0.1 s).
#
# Round 23 split one atom once; round 28 searches a tree of splits two deep
# and tries the split points around the square roots of the facts'
# constants first. Two costs came with it:
#   - lemmas one split already refutes spend more: on the boundary probe's
#     QF_NIA LeikeHeizmann-WST2014-Ex5 the six cut lemmas round 23 refuted in
#     131 searches (2.4 s) take 205 (5.0 s; reconstruction 3.7 -> 6.3 s;
#     inside _threshold_split, 60 -> 134),
#     and the probe's record went from lean-verified (9.3 s) back to
#     timeout. Every candidate now searches both sides even when the first
#     is not refuted, and the single-split candidates are not all tried
#     before the nested search starts;
#   - the per-certificate budget on lemmas without a split refutation
#     (_THRESHOLD_BUDGET, 48) is checked only when a lemma's search starts,
#     so one such lemma spends up to _THRESHOLD_LEMMA_SEARCHES (160): m n = 13
#     with 2 <= m <= 12 (13 is prime, a case per value of m, beyond any
#     split) spends 128 searches inside the split search (12 with round
#     23's) and 5 s of reconstruction for nothing.
# The searches are counted inside _threshold_split, where the budget
# applies; what the splits certify is pinned elsewhere
# (test_proof_to_lean_nla_splits, test_proof_to_lean_nla_nested_splits) and
# must keep verifying.
############################################
from contextlib import contextmanager
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_to_lean
from test_proof_to_lean_lia import _z3_available
from test_proof_to_lean_nla_splits import LEIKE_HEIZMANN

_INTS = "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
# Unsat, refuted by z3, and outside the split search: 13 is prime.
PRIME_PRODUCT = _INTS + "(assert (= (* m n) 13))\n(assert (>= m 2))\n(assert (<= m 12))\n(check-sat)\n"
# The searches inside _threshold_split on LeikeHeizmann: 60 with round 23's
# single split, 134 today; the six lemmas need one split each.
_LEIKE_HEIZMANN_SEARCHES = 70


@contextmanager
def split_searches():
    """Count the polynomial searches made inside _threshold_split."""
    counts = {"inside": 0}
    depth = [0]
    search, split = proof_to_lean.polynomial_refutation, proof_to_lean._threshold_split

    def counting_search(facts):
        if depth[0]:
            counts["inside"] += 1
        return search(facts)

    def counting_split(*arguments, **keywords):
        depth[0] += 1
        try:
            return split(*arguments, **keywords)
        finally:
            depth[0] -= 1

    proof_to_lean.polynomial_refutation, proof_to_lean._threshold_split = counting_search, counting_split
    try:
        yield counts
    finally:
        proof_to_lean.polynomial_refutation, proof_to_lean._threshold_split = search, split


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestThresholdSplitCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_single_splits_cost_what_they_cost_before_the_nested_search(self):
        source = LEIKE_HEIZMANN.read_text()
        certificate = _export(source)
        with split_searches() as counts:
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("Int.lt_or_le", text)  # still refuted by its splits
        self.assertLessEqual(counts["inside"], _LEIKE_HEIZMANN_SEARCHES, counts)

    def test_lemmas_without_a_split_stay_within_the_budget(self):
        certificate = _export(PRIME_PRODUCT)
        with split_searches() as counts:
            proof_to_lean.reconstruct(PRIME_PRODUCT, certificate)
        self.assertLessEqual(counts["inside"], proof_to_lean._THRESHOLD_BUDGET, counts)


if __name__ == "__main__":
    unittest.main()
