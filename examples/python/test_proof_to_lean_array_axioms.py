############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the array lemmas of the sat.smt clause log in the Lean
# reconstruction. An array th-lemma is one instance of an array axiom over
# the terms of its literals: a read over a write at the written index
# (= (select (store a i v) i) v), at another index (or (= i j) (= (select
# (store a i v) j) (select a j))), or extensionality (or (= a b) (not (=
# (select a (array-ext a b)) (select b (array-ext a b))))). Each is one
# application of the reconstruction's own theorems (_store_apply with if_pos
# or if_neg, _array_ext, _array_diff_comm for the arguments of array-ext
# swapped), over the folded terms: the kernel unfolds the definitions where
# the theorem meets them, as the euf derivations do.
#
# These lemmas went to grind with a `have _tN : term_N = _store ... := rfl`
# for every store below their terms: on z3test's QF_AX
# storecomm_t1_np_nf_ai_00030_006, 121 lemmas of one or two literals each
# stated about 90 store facts (536 kB of the 1.9 MB of Lean), and on
# storecomm_t1_np_nf_ai_00040_005 the 161 array lemmas take 194 s of CPU
# (5.3 s of the 16.2 s wall time; the boundary probe's "Lean checking timed
# out" for nine storecomm inputs after the euf lemmas were derived).
############################################
from pathlib import Path
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_congruence import _lemma_text
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

# Two stores commuted at distinct indices: Z3 refutes the disequality with
# extensionality and reads over writes at array-ext's index, both at the
# written index and at another.
STORE_COMMUTATION = """\
(set-logic QF_AX)
(declare-sort Index 0)
(declare-sort Element 0)
(declare-const a (Array Index Element))
(declare-const i Index)
(declare-const j Index)
(declare-const v Element)
(declare-const w Element)
(assert (not (= i j)))
(assert (not (= (store (store a i v) j w) (store (store a j w) i v))))
(check-sat)
"""


def _array_lemmas(certificate):
    return [index for index, node in enumerate(certificate["nodes"])
            if certificate["declarations"][node["declaration"]]["name"] == "th-lemma"
            and certificate["declarations"][node["declaration"]]["parameters"][:1] == ["array"]]


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestArrayAxiomInstances(unittest.TestCase):
    def check_instances(self, source, minimum):
        certificate = proof_certificate.export_clause_log_certificate(source)
        lemmas = _array_lemmas(certificate)
        self.assertGreaterEqual(len(lemmas), minimum)
        text = proof_to_lean.reconstruct(source, certificate)
        with_grind = [node for node in lemmas if "grind" in _lemma_text(text, node)]
        self.assertEqual(len(with_grind), 0, "%d of %d array lemmas call grind" % (len(with_grind), len(lemmas)))
        # No store's definition is restated as a fact either.
        with_facts = [node for node in lemmas if "have _t" in _lemma_text(text, node)]
        self.assertEqual(len(with_facts), 0, "%d of %d array lemmas state store facts" % (len(with_facts), len(lemmas)))
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)
        return text

    def test_store_commutation_instances_are_applied(self):
        # Nine array lemmas: reads over writes at the written index and at
        # another, and extensionality.
        self.check_instances(STORE_COMMUTATION, 5)

    def test_store_chain_instances_are_applied(self):
        # SMT-LIB QF_AX storecomm/storecomm_t1_np_nf_ai_00030_006 (z3test
        # smtlib-sample, 14.6 kB): 121 array lemmas, 60 reads over writes at
        # the written index and 61 two-literal instances (reads at
        # array-ext's index over writes elsewhere, extensionality).
        source = (_EXAMPLES / "data" / "QF_AX_storecomm_t1_np_nf_ai_00030_006.smt2").read_text()
        text = self.check_instances(source, 100)
        # 1.89 MB with the array lemmas' store facts and grind (536 kB of it),
        # about 1.4 MB applied.
        self.assertLess(len(text), 1500000)


if __name__ == "__main__":
    unittest.main()
