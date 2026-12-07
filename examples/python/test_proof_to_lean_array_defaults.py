############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's default value of an array over an uninterpreted index sort,
# in the Lean reconstruction through the sat.smt clause log.
#
# Z3's array solver reads a constant array's or a map's value through
# (default a): its th-lemmas state (= v (default (const v))) and
# (= (default (map f a b)) (f (default a) (default b))), and euf lemmas
# carry them along equalities of arrays. Over Int and Real indices the
# reconstruction certifies them (_default over an unbounded index, round
# 5-6 era). Over an uninterpreted index sort it rejects the whole
# certificate ("invalid default declaration", proof_to_lean's
# _Declaration check, which admits default over _UNBOUNDED indices only),
# although these two axioms hold over every nonempty index sort: a default
# read at one fixed index g (_GENERIC_DEFAULT_DEFINITIONS's
# _default g a := a g) satisfies both. Only (default (store a i v)) =
# (default a) needs infinitely many indices; over an uninterpreted sort it
# is false (I with one element: (store (const e) i v) is (const v)), and
# z3 finds such an input satisfiable; a certificate stating it must never
# be published.
############################################
from pathlib import Path
import sys
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_const_sort import random_constant_sort_instance
from test_proof_to_lean_division import _assert_never_published, _declaration, _metadata, _node
from test_proof_to_lean_index_sort import random_index_sort_instance
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
_SORTS = ("(declare-sort I 0)\n(declare-sort E 0)\n(declare-const i I)\n(declare-const j I)\n(declare-const v E)\n"
          "(declare-const e E)\n(declare-const a (Array I E))\n(declare-const p Bool)\n")
_SETS = ("(declare-sort I 0)\n(declare-const i I)\n(declare-const p Bool)\n(declare-const s (Array I Bool))\n"
         "(declare-const t (Array I Bool))\n")
_CHECK = "(check-sat)\n"

# Unsat inputs whose refutations read a constant array or a map through
# default over an uninterpreted index sort; each is rejected today.
DEFAULT_INPUTS = {
    # (const v) equals an ite whose other branch Z3 rewrites to (const e):
    # v = (default (const v)) = (default (const e)) = e.
    "constant_array_against_an_ite": _SORTS + "(assert (= ((as const (Array I E)) v) "
                                              "(ite p a (store ((as const (Array I E)) e) i e))))\n"
                                              "(assert (not p))\n(assert (not (= v e)))\n",
    # The same over Int elements of an uninterpreted index.
    "int_elements_against_an_ite": "(declare-sort I 0)\n(declare-const i I)\n(declare-const p Bool)\n"
                                   "(declare-const a (Array I Int))\n(declare-const x Int)\n"
                                   "(assert (= ((as const (Array I Int)) x) (ite p a (store ((as const (Array I Int)) 3) i 3))))\n"
                                   "(assert (not p))\n(assert (> x 3))\n",
}
DEFAULT_INPUTS = {name: source + _CHECK for name, source in DEFAULT_INPUTS.items()}
# The random inputs of the index-sort and constant-sort modules over seeds
# 5000-5399 that are rejected for it: sets whose refutations read
# (default (map not s)) and (default (map and s t)).
for _seed in (5059, 5074):
    DEFAULT_INPUTS["random_index_sort_seed_%d" % _seed] = random_index_sort_instance(_seed)
for _seed in (5084, 5260, 5384):
    DEFAULT_INPUTS["random_constant_sort_seed_%d" % _seed] = random_constant_sort_instance(_seed)

# Satisfiable (I with one element, v and e distinct): the store overwrites
# the only index.
STORE_OVER_ONE_INDEX = ("(declare-sort I 0)\n(declare-sort E 0)\n(declare-const i I)\n(declare-const v E)\n"
                        "(declare-const e E)\n(assert (= (store ((as const (Array I E)) e) i v) ((as const (Array I E)) v)))\n"
                        "(assert (not (= v e)))\n" + _CHECK)


def default_store_certificate():
    """STORE_OVER_ONE_INDEX refuted with the array lemma (= (default (store (const e) i v)) (default (const e))), true
    over infinitely many indices only, the two lemmas reading the constant arrays' defaults, and one euf lemma."""
    D, N, A = _declaration, _node, "(Array I E)"
    declarations = [
        D(z3.Z3_OP_UNINTERPRETED, "v", [], "E"), D(z3.Z3_OP_UNINTERPRETED, "e", [], "E"),  # 0, 1
        D(z3.Z3_OP_UNINTERPRETED, "i", [], "I"), D(z3.Z3_OP_CONST_ARRAY, "const", ["E"], A),  # 2, 3
        D(z3.Z3_OP_STORE, "store", [A, "I", "E"], A), D(z3.Z3_OP_EQ, "=", [A, A], "Bool"),  # 4, 5
        D(z3.Z3_OP_EQ, "=", ["E", "E"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),  # 6, 7
        D(z3.Z3_OP_ARRAY_DEFAULT, "default", [A], "E"), D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),  # 8, 9
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["array"]),  # 10
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["euf"]),  # 11
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof"] * 6 + ["Bool"], "Proof"),  # 12
        D(z3.Z3_OP_FALSE, "false", [], "Bool"), D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]  # 13, 14
    nodes = [N(0), N(1), N(2), N(3, [1]), N(3, [0]),  # 0 v, 1 e, 2 i, 3 (const e), 4 (const v)
             N(4, [3, 2, 0]), N(5, [5, 4]),  # 5 (store (const e) i v), 6 the first assertion
             N(6, [0, 1]), N(7, [7]),  # 7 (= v e), 8 the second assertion
             N(8, [5]), N(8, [3]), N(8, [4]),  # 9, 10, 11: the defaults of 5, 3, 4
             N(6, [9, 10]), N(6, [0, 11]), N(6, [1, 10]),  # 12 store's, 13 (const v)'s, 14 (const e)'s
             N(7, [12]), N(7, [13]), N(7, [14]), N(7, [6]),  # 15-18
             N(14, [7, 15, 16, 17, 18]),  # 19 the euf lemma's clause
             N(9, [6]), N(9, [8]), N(10, [12]), N(10, [13]), N(10, [14]), N(11, [19]),  # 20-25 the steps
             N(13)]  # 26 false
    nodes.append(N(12, [25, 21, 22, 23, 24, 20, 26]))  # 27
    return dict(_metadata(), fragment="qf_uf", declarations=declarations, nodes=nodes, assertions=[6, 8],
                proof=len(nodes) - 1, source_smt2=STORE_OVER_ONE_INDEX,
                rule_counts={"asserted": 2, "th-lemma": 4, "unit-resolution": 1})


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDefaultsOverUninterpretedIndices(unittest.TestCase):

    def test_defaults_of_constant_arrays_and_maps_verify(self):
        certificates = {}
        for name, source in DEFAULT_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                self.assertIsNotNone(source)
                certificate = _export(source)
                self.assertIn(z3.Z3_OP_ARRAY_DEFAULT, [d["kind"] for d in certificate["declarations"]])
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)
        self.assertEqual(set(certificates), set(DEFAULT_INPUTS))

    def test_the_default_of_a_store_is_never_assumed(self):
        # Over one index the store's default is v, the constant's e.
        _assert_never_published(self, STORE_OVER_ONE_INDEX, default_store_certificate())


if __name__ == "__main__":
    unittest.main()
