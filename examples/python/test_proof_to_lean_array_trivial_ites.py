############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites of array and set expressions over an ite that
# collapses, in the Lean reconstruction through the sat.smt clause log.
#
# Z3's rewriter drops an ite of arrays whose condition is trivially true,
# (ite (= i i) s t) is s, or whose branches are equal, (ite p s s) is s,
# and then decides or simplifies the set or array expression around it:
#   (= (not (subset (ite (= i i) s t) s)) false),
#   (= (not (subset (setminus (ite p s s) t) s)) false),
#   (= (not (= (union s (ite (= j j) s t)) s)) false),
#   (= (not (= (store (ite (= i i) a b) j (select a j)) a)) false).
# Lean rejects these rewrites ("grind failed"): the same rewrites without
# the ite verify (round 36 added ite_self to the store-identity simp set,
# which the set rewrites do not take, and nothing reads (= i i) as True
# under an array ite). Over uninterpreted and Int indices. Of the eight Lean
# rejections the last two rounds' sweeps found among the index-sort and
# constant-sort modules' random inputs, six are such rewrites (index sort
# 6048, 6052: (ite (select s2 j) s2 s2), (ite (= e1 e1) s2 s0); constant
# sort 5019, 5123, 6022, 6052: (ite (= i i) s1 s0), (ite (= e1 e1) ..),
# (ite (select (const false) j) ..), (ite c (union s0 (const true)) (const
# true))); the other two (index sort 5147, constant sort 5171) are rewrites
# of stores and maps without such an ite, not pinned here.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_const_sort import random_constant_sort_instance
from test_proof_to_lean_index_sort import random_index_sort_instance
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
_SETS = ("(declare-sort I 0)\n(declare-const i I)\n(declare-const j I)\n(declare-const p Bool)\n"
         "(declare-const s (Array I Bool))\n(declare-const t (Array I Bool))\n")
_INT_SETS = ("(declare-const i Int)\n(declare-const j Int)\n(declare-const p Bool)\n"
             "(declare-const s (Array Int Bool))\n(declare-const t (Array Int Bool))\n")
_INT_ARRAYS = ("(declare-const i Int)\n(declare-const j Int)\n(declare-const a (Array Int Int))\n"
               "(declare-const b (Array Int Int))\n")
_CHECK = "(check-sat)\n"

# Unsat inputs, each refuted through one rewrite over a collapsing ite;
# each exports today and Lean rejects the rewrite.
TRIVIAL_ITE_INPUTS = {
    "subset_of_a_true_ite": _SETS + "(assert (not (subset (ite (= i i) s t) s)))\n",
    "difference_of_an_ite_of_equal_branches": _SETS + "(assert (not (subset (setminus (ite p s s) t) s)))\n",
    "union_with_a_true_ite": _SETS + "(assert (not (= (union s (ite (= j j) s t)) s)))\n",
    "difference_of_a_union_and_an_ite": _SETS + "(assert (not (= (setminus (union s s) (ite p s s)) "
                                                "((as const (Array I Bool)) false))))\n",
    "subset_of_a_true_ite_int_index": _INT_SETS + "(assert (not (subset (ite (= i i) s t) s)))\n",
    "difference_of_an_ite_int_index": _INT_SETS + "(assert (not (subset (setminus (ite p s s) t) s)))\n",
    "store_of_a_read_into_a_true_ite": _INT_ARRAYS + "(assert (not (= (store (ite (= i i) a b) j (select a j)) a)))\n",
}
TRIVIAL_ITE_INPUTS = {name: source + _CHECK for name, source in TRIVIAL_ITE_INPUTS.items()}
for _seed in (6048, 6052):
    TRIVIAL_ITE_INPUTS["random_index_sort_seed_%d" % _seed] = random_index_sort_instance(_seed)
for _seed in (5019, 5123, 6022, 6052):
    TRIVIAL_ITE_INPUTS["random_constant_sort_seed_%d" % _seed] = random_constant_sort_instance(_seed)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestTrivialIteRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    def test_rewrites_over_collapsing_ites_verify(self):
        certificates = {}
        for name, source in TRIVIAL_ITE_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                self.assertIsNotNone(source)
                if isinstance(source, tuple):
                    source = next(item for item in source if isinstance(item, str) and "(" in item)
                if "(check-sat)" not in source:
                    source += "\n(check-sat)\n"
                certificates[name] = (source, _export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)
        self.assertEqual(set(certificates), set(TRIVIAL_ITE_INPUTS))


if __name__ == "__main__":
    unittest.main()
