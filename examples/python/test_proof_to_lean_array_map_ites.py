############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for reads of a map under an ite, in the Lean reconstruction through
# the sat.smt clause log.
#
# A read of an ite of arrays is the ite of the reads, and a read of a map
# is the mapped function of the reads: Z3's rewriter pushes the read
# through both, (= (select (ite p ((_ map f) a) b) j) 3) to
# (= 3 (ite p (f (select a j)) (select b j))), and its array solver relates
# (select (ite p (complement s) s) j) to (select s j) in a cnf lemma. Lean
# rejects these certificates ("grind failed"): the read of a map is unfolded
# where the map is the read's array (_map1, _map2 facts), but not where an
# ite selects it, while reads of a set operation under an ite, (union s t),
# (setminus t s), verify (the rewriter writes those as maps first). Unary
# and binary maps of uninterpreted functions, complement, and (_ map not),
# over Int and uninterpreted index sorts. Of the index-sort module's random
# inputs (random_index_sort_instance, seeds 5000 to 5100), seed 5052 is the
# one Lean rejection, this way.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_index_sort import random_index_sort_instance
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
_SETS = ("(declare-sort I 0)\n(declare-const j I)\n(declare-const p Bool)\n(declare-const s (Array I Bool))\n"
         "(declare-const t (Array I Bool))\n")
_INT_SETS = ("(declare-const j Int)\n(declare-const p Bool)\n(declare-const s (Array Int Bool))\n"
             "(declare-const t (Array Int Bool))\n")
_INT_ARRAYS = ("(declare-const j Int)\n(declare-const p Bool)\n(declare-const a (Array Int Int))\n"
               "(declare-const b (Array Int Int))\n(declare-fun f (Int) Int)\n(declare-fun g (Int Int) Int)\n")
_CHECK = "(check-sat)\n"

# Unsat inputs; each exports today and Lean rejects it.
MAP_ITE_INPUTS = {
    "complement_under_an_ite": _SETS + "(assert (select (ite p (complement s) s) j))\n(assert (select s j))\n"
                                       "(assert p)\n",
    "complement_under_an_ite_int_index": _INT_SETS + "(assert (select (ite p (complement s) s) j))\n"
                                                     "(assert (select s j))\n(assert p)\n",
    "complement_or_another_set": _SETS + "(assert (select (ite p (complement s) t) j))\n(assert (select s j))\n"
                                         "(assert (not (select t j)))\n",
    "map_not_under_an_ite": _INT_SETS + "(assert (select (ite p ((_ map not) s) s) j))\n(assert (select s j))\n"
                                        "(assert p)\n",
    "unary_map_under_an_ite": _INT_ARRAYS + "(assert (= (select (ite p ((_ map f) a) b) j) 3))\n(assert p)\n"
                                            "(assert (= (select a j) 2))\n(assert (= (f 2) 4))\n",
    "binary_map_under_an_ite": _INT_ARRAYS + "(assert (= (select (ite p ((_ map g) a b) b) j) 3))\n(assert p)\n"
                                             "(assert (= (select a j) 2))\n(assert (= (select b j) 1))\n"
                                             "(assert (= (g 2 1) 4))\n",
    "read_of_a_map_under_an_ite_is_its_ite": _INT_ARRAYS + "(assert (not (= (select (ite p ((_ map f) a) b) j) "
                                                           "(ite p (f (select a j)) (select b j)))))\n",
}
MAP_ITE_INPUTS = {name: source + _CHECK for name, source in MAP_ITE_INPUTS.items()}
MAP_ITE_INPUTS["random_index_sort_seed_5052"] = random_index_sort_instance(5052)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestMapReadsUnderItes(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    def test_reads_of_maps_under_ites_verify(self):
        certificates = {}
        for name, source in MAP_ITE_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                self.assertIsNotNone(source)
                if "(check-sat)" not in source:
                    source += "\n(check-sat)\n"
                certificates[name] = (source, _export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)
        self.assertEqual(set(certificates), set(MAP_ITE_INPUTS))


if __name__ == "__main__":
    unittest.main()
