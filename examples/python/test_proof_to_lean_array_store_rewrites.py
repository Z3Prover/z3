############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites of a store compared with the array it stores
# into, in the Lean reconstruction through the sat.smt clause log.
#
# Z3's array rewriter relates
#   (= a (store a i v))                       to (= v (select a i))
#   (= (store (ite p a a) i (select a i)) x)  to (= a x)
# The first holds by extensionality: a store into a equals a exactly when
# the stored value is the one a already has at i. The second because
# (ite p a a) is a and storing a read of a at its index leaves a (the
# reconstructor proves this one without the ite, (store a i (select a i)),
# today). Lean rejects the certificates that rest on these rewrites
# ("grind failed"): the rewrite's proof unfolds the stores to functions but
# neither applies funext nor reads the ite of equal branches. Over Int,
# Color (an enumeration), and uninterpreted sorts alike. Of the enum
# module's random array inputs (random_enum_array_instance, seeds 3000 to
# 3300 with Int and Real indices), seeds 3215 and 3016 (Real) are lost this
# way, each the one Lean rejection of its run.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_enum import random_enum_array_instance
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
_INT = ("(declare-const a0 (Array Int Int))\n(declare-const a1 (Array Int Int))\n(declare-const k0 Int)\n"
        "(declare-const k1 Int)\n(declare-const c0 Int)\n(declare-const p Bool)\n(declare-const q Bool)\n")
_COLOR = ("(declare-datatypes ((Color 0)) (((red) (green) (blue))))\n(declare-const a0 (Array Int Color))\n"
          "(declare-const a1 (Array Int Color))\n(declare-const k0 Int)\n(declare-const k1 Int)\n"
          "(declare-const c0 Color)\n(declare-const p Bool)\n(declare-const q Bool)\n")
_SORT = ("(declare-sort U 0)\n(declare-const a0 (Array U U))\n(declare-const a1 (Array U U))\n(declare-const k0 U)\n"
         "(declare-const k1 U)\n(declare-const c0 U)\n(declare-const c1 U)\n(declare-const p Bool)\n"
         "(declare-const q Bool)\n")
_CHECK = "(check-sat)\n"

# Unsat inputs refuted through one of the two rewrites; each exports today
# and Lean rejects the rewrite.
STORE_INPUTS = {
    # (not (= a (store a i v))) to (not (= v (select a i))).
    "store_differs_int": _INT + "(assert (not (= a0 (store a0 k0 c0))))\n(assert (distinct c0 5 (select a0 k0)))\n"
                                "(assert (= c0 3))\n(assert (= (select a0 k0) 3))\n",
    "store_differs_color": _COLOR + "(assert (not (= a0 (store a0 k0 c0))))\n"
                                    "(assert (distinct c0 blue (select a0 k0)))\n(assert (= c0 red))\n"
                                    "(assert (not (= (select a0 k0) green)))\n",
    "store_differs_sort": _SORT + "(assert (not (= a0 (store a0 k0 c0))))\n(assert (distinct c0 c1 (select a0 k0)))\n"
                                  "(assert (= c0 (select a0 k0)))\n",
    # (= (store (ite p a a) i (select a i)) x) to (= a x).
    "own_read_under_an_ite_int": _INT + "(assert (= (store (ite p a0 a0) k1 (select a0 k1)) a1))\n"
                                        "(assert (not (= (select a0 0) (select a1 0))))\n",
    "own_read_under_an_ite_color": _COLOR + "(assert (= (store (ite p a0 a0) k1 (select a0 k1)) "
                                            "(ite q (store a0 k1 c0) a1)))\n(assert q)\n"
                                            "(assert (not (= c0 (select a0 k1))))\n",
    "own_read_under_an_ite_sort": _SORT + "(assert (= (store (ite p a0 a0) k1 (select a0 k1)) a1))\n"
                                          "(assert (not (= (select a0 c0) (select a1 c0))))\n",
}
STORE_INPUTS = {name: source + _CHECK for name, source in STORE_INPUTS.items()}
STORE_INPUTS["random_enum_array_seed_3215"] = random_enum_array_instance(3215)
STORE_INPUTS["random_enum_array_real_seed_3016"] = random_enum_array_instance(3016, index="Real")


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestStoreRewrites(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    def test_store_rewrites_verify(self):
        certificates = {}
        for name, source in STORE_INPUTS.items():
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
        self.assertEqual(set(certificates), set(STORE_INPUTS))


if __name__ == "__main__":
    unittest.main()
