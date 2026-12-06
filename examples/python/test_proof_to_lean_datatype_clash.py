############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for euf lemmas over datatype terms in the Lean reconstruction,
# through the sat.smt clause log. An euf lemma is a congruence-closure
# conflict, and round 5 proves it by its derivation alone
# (proof_to_lean._congruence_derivation) when the closure of its denied
# equalities reaches an equality the clause asserts. Over datatypes Z3's
# conflicts end otherwise:
#   - the closure merges two distinct constants of an enumeration (or two
#     distinct constructors): the clause has no positive literal at all;
#   - a recognizer holds of one term and is denied of another the closure
#     makes equal: the clause's positive literal is a recognizer, not an
#     equality.
# _congruence_derivation returns None for both, and the lemma goes to grind
# with _folded_datatype_facts: exhaust and split for every datatype term
# the lemma reaches, recognizers, selectors and ranks for every constructor
# application. On SMT-LIB QF_DT blocksworld_from_1_0_2_to_1_0_2_negated_goal_bmc_4
# (16 kB, refuted by z3 in 0.02 s; the boundary probe's only blocksworld
# input with a certificate, "Lean checking timed out") 153 of its 218 euf
# lemmas are such, each with 120 to 156 datatype facts: 3.0 MB of Lean,
# 699 of the certificate's 740 s of Lean CPU (20 s wall on 64 cores). The
# 115 enumeration clashes and 33 recognizer conflicts are derivations plus
# one step: the constants' distinctness (_m.enum_distinct, or the inductive
# type's noConfusion), or the recognizer carried along the equality
# (congrArg / Eq.mp). Every euf lemma over datatype terms must be proved
# without grind, and the certificates must still be checked by Lean.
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
import proof_to_lean
from test_proof_to_lean_congruence import _euf_lemmas, _lemma_text
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

_TOWER = ("(declare-datatypes ((E 0)) (((A) (B) (C))))\n"
          "(declare-datatypes ((Tw 0)) (((stack (top E) (rest Tw)) (empty))))\n")
_RECORD = "(declare-datatypes ((R 0)) (((mk (l Tw) (r Tw)))))\n"

# Unsat inputs, each refuted with one euf lemma of the named shape (and
# datatype lemmas that state selectors of constructor applications).
CLASH_INPUTS = {
    # (top t) = e = B, t = (stack A empty), and A = (top (stack A empty)):
    # the closure merges A and B.
    "enumeration_clash": _TOWER + "(declare-const t Tw)\n(declare-const e E)\n(assert (= t (stack A empty)))\n"
                                  "(assert (= (top t) e))\n(assert (= e B))\n",
    # t = u relates (stack A empty) and (stack B empty); their tops, A and
    # B, are merged by congruence.
    "enumeration_clash_under_a_field": _TOWER + "(declare-const t Tw)\n(declare-const u Tw)\n"
                                                "(assert (= t (stack A empty)))\n(assert (= u (stack B empty)))\n"
                                                "(assert (= (rest t) (rest u)))\n(assert (= t u))\n",
}
RECOGNIZER_INPUTS = {
    # (is stack) of x, denied of y, x = y.
    "recognizer_of_equal_terms": _TOWER + "(declare-const x Tw)\n(declare-const y Tw)\n(assert ((_ is stack) x))\n"
                                          "(assert (= x y))\n(assert (not ((_ is stack) y)))\n",
    # The recognizer of two selectors of equal records.
    "recognizer_through_a_selector": _TOWER + _RECORD + "(declare-const s R)\n(declare-const s2 R)\n"
                                                        "(assert (= s s2))\n(assert ((_ is stack) (l s)))\n"
                                                        "(assert (not ((_ is stack) (l s2))))\n",
}
INPUTS = {name: source + "(check-sat)\n" for name, source in {**CLASH_INPUTS, **RECOGNIZER_INPUTS}.items()}

# SMT-LIB QF_DT 20230720-blocksworld (z3's own sample of the benchmarks,
# status unsat), unchanged.
BLOCKSWORLD = (_EXAMPLES.parent.parent / "fstar" / "benchmarks" / "smtlib-sample" / "QF_DT" / "20230720-blocksworld"
               / "blocksworld_from_1_0_2_to_1_0_2_negated_goal_bmc_4.smt2")


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _with_grind(text, lemmas):
    return [node for node in lemmas if "grind" in _lemma_text(text, node)]


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDatatypeConflictsWithoutGrind(unittest.TestCase):
    """euf lemmas over datatype terms are derivations, closed by distinctness or a recognizer."""

    def check(self, name, positive):
        source = INPUTS[name]
        certificate = _export(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lemmas = _euf_lemmas(source, certificate)
        self.assertEqual(len(lemmas), 1, lemmas)
        (node,) = lemmas
        # The premise: the lemma's shape is the one named.
        literals = graph.clause(graph.conclusion(node))
        positives = [literal for literal in literals if graph.kind(literal) != z3.Z3_OP_NOT]
        self.assertEqual([graph.kind(literal) for literal in positives], positive)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertNotIn("grind", _lemma_text(text, node))
        self.assertNotIn("_dte", _lemma_text(text, node))
        _, report = lean_test_support.check(self, source, certificate)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_enumeration_clash(self):
        self.check("enumeration_clash", [])

    def test_enumeration_clash_under_a_field(self):
        self.check("enumeration_clash_under_a_field", [])

    def test_recognizer_of_equal_terms(self):
        self.check("recognizer_of_equal_terms", [z3.Z3_OP_DT_IS])

    def test_recognizer_through_a_selector(self):
        self.check("recognizer_through_a_selector", [z3.Z3_OP_DT_IS])

    def test_blocksworld_euf_lemmas_are_derived_without_grind(self):
        source = BLOCKSWORLD.read_text()
        certificate = _export(source)
        lemmas = _euf_lemmas(source, certificate)
        self.assertGreater(len(lemmas), 200)
        text = proof_to_lean.reconstruct(source, certificate)
        with_grind = _with_grind(text, lemmas)
        self.assertEqual(len(with_grind), 0, "%d of %d euf lemmas call grind" % (len(with_grind), len(lemmas)))
        # 3.0 MB with grind and every datatype fact in 153 euf lemmas.
        self.assertLess(len(text), 2000000)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)


if __name__ == "__main__":
    unittest.main()
