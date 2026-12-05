############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the euf lemmas of the sat.smt clause log in the Lean
# reconstruction. An euf lemma is a congruence-closure conflict: the clause
# denies a set of equalities between terms and asserts one more equality (or
# denies a disequality) that follows from them by reflexivity, symmetry,
# transitivity, and congruence. Python can replay that closure and write the
# derivation as a Lean proof (Eq.trans, Eq.symm, congrArg over the
# definitions), linear in the number of literals. These lemmas were proved
# by grind alone, whose cost grows much faster than the literals: a
# 403-literal congruence chain takes about 35 s of Lean and 2.8 GB, and the
# 31 euf lemmas of 80 to 121 literals of z3test's QF_AUFLIA storecomm inputs
# take 88 s of the 134 s of CPU Lean spends on the certificate (the
# boundary probe's "Lean checking timed out" for 13 storecomm inputs).
#
# Each test checks the certificate with every `grind` of the large euf
# lemmas replaced by `fail`: the derivation must prove them by itself (grind
# may stay as a fallback after it).
############################################
from pathlib import Path
import re
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
# An euf lemma over more literals than this is one whose derivation the tests require.
_LARGE = 20
# A grind call with its options and lemma list, as the reconstruction writes it.
_GRIND = re.compile(r"\bgrind\b(?:\s*\([^()]*\))*(?:\s*\[[^\]]*\])?")


def congruence_chain(length, shape):
    """A QF_UF input refuted by one euf lemma whose clause has about length (chain) or 2 * length (congruence) literals.

    The equalities hold under either of two decisions, so Z3 does not learn
    them at the base level and the conflict lists them all. chain: x0 = x1
    = ... = xn against (f x0) != (f xn). congruence: x(i+1) = (f xi) and
    y(i+1) = (f yi) from x0 = y0, against xn != yn.
    """
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)", "(declare-fun f (U) U)",
             "(declare-const p Bool)", "(declare-const q Bool)"]
    lines += ["(declare-const x%d U)" % index for index in range(length + 1)]
    if shape == "chain":
        equalities = " ".join("(= x%d x%d)" % (index, index + 1) for index in range(length))
        goal = "(assert (not (= (f x0) (f x%d))))" % length
    else:
        lines += ["(declare-const y%d U)" % index for index in range(length + 1)]
        equalities = "(= x0 y0) " + " ".join("(= x%d (f x%d)) (= y%d (f y%d))" % (index + 1, index, index + 1, index)
                                             for index in range(length))
        goal = "(assert (not (= x%d y%d)))" % (length, length)
    lines += ["(assert (or p q))", "(assert (=> p (and %s)))" % equalities, "(assert (=> q (and %s)))" % equalities,
              goal, "(check-sat)"]
    return "\n".join(lines) + "\n"


def _euf_lemmas(source, certificate):
    """The th-lemma nodes of hint euf, with the number of literals of each clause."""
    graph = proof_to_lean._validate_graph(source, certificate)
    lemmas = {}
    for index, node in enumerate(certificate["nodes"]):
        declaration = certificate["declarations"][node["declaration"]]
        if declaration["name"] == "th-lemma" and declaration["parameters"][:1] == ["euf"]:
            lemmas[index] = len(graph.clause(graph.conclusion(index)))
    return lemmas


def without_grind(text, nodes):
    """The text with every grind call in the lemmas th_lemma_N of nodes replaced by the tactic `fail`."""
    for node in nodes:
        start = text.index("private theorem th_lemma_%d " % node)
        end = text.find("\n\n", start)
        end = len(text) if end < 0 else end
        text = text[:start] + _GRIND.sub("fail", text[start:end]) + text[end:]
    return text


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestCongruenceDerivations(unittest.TestCase):
    def check_derived(self, source, fragment, minimum_large):
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        lemmas = _euf_lemmas(source, certificate)
        large = sorted(node for node, literals in lemmas.items() if literals > _LARGE)
        self.assertGreaterEqual(len(large), minimum_large, lemmas)
        text = proof_to_lean.reconstruct(source, certificate)
        checked = without_grind(text, large)
        self.assertNotEqual(checked, text, "the large euf lemmas call no grind to disable")
        _, report = lean_test_support.check(self, source, certificate, text=checked)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_transitivity_chain_is_derived(self):
        # One euf lemma of 61 literals: 60 equalities chained, then
        # congruence under f.
        self.check_derived(congruence_chain(60, "chain"), "qf_uf", 1)

    def test_congruence_chain_is_derived(self):
        # One euf lemma of 122 literals: two f-chains from x0 = y0, equal
        # level by level by congruence.
        self.check_derived(congruence_chain(60, "congruence"), "qf_uf", 1)

    def test_store_commutation_euf_lemmas_are_derived(self):
        # SMT-LIB QF_AUFLIA storecomm/storecomm_t2_np_sf_ni_00030_007 (z3test
        # smtlib-sample, 5.9 kB; z3 0.02 s). Its 31 euf lemmas over more than
        # 20 literals (80 to 121: reads at array-ext's index through store
        # chains, equal one by one, then congruence) cost grind 88 s of CPU,
        # and Lean took 11.4 s for the certificate (probe limit 10 s).
        source = (_EXAMPLES / "data" / "QF_AUFLIA_storecomm_t2_np_sf_ni_00030_007.smt2").read_text()
        self.check_derived(source, "qf_uflia", 30)


if __name__ == "__main__":
    unittest.main()
