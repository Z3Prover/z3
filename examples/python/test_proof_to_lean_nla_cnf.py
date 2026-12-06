############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for cnf lemmas over products whose polynomial refutation the
# reconstructor finds but does not use, in the Lean reconstruction through
# the sat.smt clause log.
#
# A cnf lemma ties a logged clause to the assertions: its clause is the
# negations of some assertions and the logged literals. _cnf_lemma refutes
# its propositional abstraction, with theory clauses over its leaves where
# the abstraction alone does not (_theory_clauses), each proved by the
# theory tactic over the unfolded leaves (_theory_clause_proof: omega or
# grind). A theory clause over products is a nonlinear fact neither tactic
# proves, so Lean rejects the lemma ("grind failed"), although
# _polynomial_certificate refutes the cnf lemma's own bounds (products of
# two denied facts and a linear combination) and _product_combination
# would prove it, as it does for cnf lemmas Z3 assumed on nlsat's word and,
# since round 23, for those refuted only after a split. Round 19's fuzzing
# generator (a factor pinned by two bounds next to products; iter-019
# scratch fuzz.py) produces such inputs: seeds 68, 405, and 497 of 0 to
# 1400, copied below; their cnf lemma is the refutation of the assertions
# themselves. Validation without Lean, and end-to-end checks that need the
# z3 executable and the pinned Lean toolchain.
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
from test_proof_to_lean_division import _check_in_lean
from test_proof_to_lean_lia import _z3_available

_INTS = "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
_CHECK = "(check-sat)\n"

# Unsat inputs; each exports today and Lean rejects its cnf lemma.
CNF_INPUTS = {
    # Round 19's fuzzing seed 68: n pinned to 2.
    "pinned_two_seed_68": _INTS + "(assert (>= n 2))\n(assert (<= n 2))\n"
                                  "(assert (< (+ (* 3 k m) (* -2 n) (* 0 n) 0) 3))\n"
                                  "(assert (= (+ (* -1 k n) (* 2 m) (* -3 k) 0) -3))\n"
                                  "(assert (> (+ (* -2 n m) (* -2 m) (* 3 m) 0) 4))\n" + _CHECK,
    # Seed 405: m pinned to -3.
    "pinned_minus_three_seed_405": _INTS + "(assert (>= m -3))\n(assert (<= m -3))\n"
                                           "(assert (> (+ (* -2 k n) (* 1 k) (* 2 k) 0) 2))\n"
                                           "(assert (= (+ (* -1 k n) (* -2 k) (* -1 m) 0) 4))\n"
                                           "(assert (<= (+ (* 1 n k) (* -2 n) 0) 1))\n" + _CHECK,
    # Seed 497: k pinned to -1.
    "pinned_minus_one_seed_497": _INTS + "(assert (>= k -1))\n(assert (<= k -1))\n"
                                         "(assert (> (+ (* -1 m n) (* -2 k) 0) -3))\n"
                                         "(assert (> (+ (* 3 m n) (* 2 n) 0) 3))\n"
                                         "(assert (>= (+ (* -2 n m) (* -2 m) (* -2 n) 0) 4))\n" + _CHECK,
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _cnf_lemmas_over_products(source, certificate):
    """The graph and the cnf th-lemma nodes whose literals reach a product of two nonconstant terms."""
    graph = proof_to_lean._validate_graph(source, certificate)
    found = []
    for node in range(len(graph.nodes)):
        if graph.kind(node) != z3.Z3_OP_PR_TH_LEMMA or graph.decl(node).parameters[:1] != ("cnf",):
            continue
        pending, seen = [graph.conclusion(node)], set()
        while pending:
            term = pending.pop()
            if term in seen:
                continue
            seen.add(term)
            if graph.kind(term) == z3.Z3_OP_MUL and sum(
                    graph.kind(argument) != z3.Z3_OP_ANUM for argument in graph.arguments(term)) >= 2:
                found.append(node)
                break
            pending.extend(graph.arguments(term))
    return graph, found


class TestCnfLemmasOverProducts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_cnf_lemmas_have_a_polynomial_refutation(self):
        # The premise: each input's refutation has a cnf lemma over
        # products whose bounds the search refutes.
        for name, source in CNF_INPUTS.items():
            with self.subTest(name=name):
                graph, lemmas = _cnf_lemmas_over_products(source, _export(source))
                self.assertTrue(lemmas)
                self.assertTrue(any(proof_to_lean._polynomial_certificate(graph, node) is not None
                                    for node in lemmas), name)

    def test_cnf_lemmas_over_products_verify(self):
        certificates = {name: (source, _export(source)) for name, source in CNF_INPUTS.items()}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                _check_in_lean(self, source, certificate)


if __name__ == "__main__":
    unittest.main()
