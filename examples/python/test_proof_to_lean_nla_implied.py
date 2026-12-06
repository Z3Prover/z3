############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the arithmetic solver's implied equalities over products, in the
# Lean reconstruction through the sat.smt clause log. z3test's
# regressions/smt2/nl17.smt2 is such an input: from (= (* x1 x1) 1) and a
# bound x1 >= 1 (or x1 <= -1) the solver infers x1 = 1 (or -1) and logs an
# implied-eq lemma, (or (not (= (* x1 x1) 1)) (not (>= x1 1)) (= x1 1)).
# The exporter accepts it and the certificate is complete, but Lean rejects
# it: the reconstructor proves an implied-eq lemma by omega or grind, which
# do not reason about the product ("`grind` failed" with x1 * x1 = 1,
# x1 >= 1, and x1 != 1 in context). The polynomial refutation the pipeline
# already finds for lemmas of the nonlinear solver (with the split of a
# concluded equality into its two strict sides, test_proof_to_lean_nla_bounds.py)
# refutes it: for x1 >= 2, (x1 - 2)(x1 - 1) >= 0 with x1 x1 = 1 gives x1 <= 1;
# for x1 <= 0 the bound alone. It is tried for nla, cnf, cut, farkas, and
# bound lemmas over products (_product_combination), not for implied-eq.
# Adapted from loop/lean 69340ae8f (another loop's tests of the same gap);
# round 19 brought the split of a concluded equality to this branch.
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_division import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

# z3test regressions/smt2/nl17.smt2 and nl18.smt2, verbatim (MIT license,
# Copyright (c) Microsoft Corporation). nl18's first two queries are sat;
# its third is the one certified here.
Z3TEST_NL17 = """
; Copyright (c) 2015 Microsoft Corporation
(declare-const x1 Int)
(declare-fun f (Int) Int)
(assert
  (and
   (= (* x1 x1) 1)
   (= (f x1) 1)
   (= (f 1)  0)
   (= (f (- 1)) 0)
   ))
(check-sat)

"""
Z3TEST_NL18 = """
; Copyright (c) 2015 Microsoft Corporation
(set-option :produce-models true)
(declare-const x1 Int)
(declare-fun f (Int) Int)
(assert
  (and
   (= (* x1 x1) 1)
   (= (f 1)  0)
   (= (f (- 1)) 0)
   ))
(check-sat)
(eval (or (= x1 1) (= x1 -1)))
(assert (not (= x1 1)))
(check-sat)
(eval x1)
(assert (not (= x1 (- 1))))
(check-sat)
"""

_DECLARATIONS = ("(declare-const x Int)\n(declare-const y Int)\n(declare-fun f (Int) Int)\n"
                 "(declare-fun p (Int) Bool)\n")

# Every input is unsat and is refuted through an implied-eq lemma over the
# square: x x = 1 and a bound on x imply x = 1 or x = -1, which then meets
# an uninterpreted function or predicate at 1 and -1.
IMPLIED_INPUTS = {
    "z3test_nl17": (Z3TEST_NL17, None),
    "z3test_nl18_q2": (Z3TEST_NL18, 2),
    "square_one_selects_a_branch": (_DECLARATIONS + "(assert (= (* x x) 1))\n(assert (> (f x) 0))\n"
                                    "(assert (<= (f 1) 0))\n(assert (<= (f (- 1)) 0))\n(check-sat)\n", None),
    "square_one_and_a_predicate": (_DECLARATIONS + "(assert (= (* x x) 1))\n(assert (p x))\n(assert (not (p 1)))\n"
                                   "(assert (not (p (- 1))))\n(check-sat)\n", None),
    "square_one_and_two_functions": (_DECLARATIONS + "(assert (= (* x x) 1))\n(assert (= (f x) (+ (f 1) 1)))\n"
                                     "(assert (= (f (- 1)) (f 1)))\n(check-sat)\n", None),
}


def _export(source, query=None):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source, query=query)


def _implied_product_lemmas(source, certificate):
    """The implied-eq th-lemma nodes of a certificate whose clause has a literal over a product."""
    graph = proof_to_lean._validate_graph(source, certificate)
    found = []
    for node in range(len(graph.nodes)):
        if graph.kind(node) != z3.Z3_OP_PR_TH_LEMMA or graph.decl(node).parameters[:1] != ("implied-eq",):
            continue
        pending, seen = list(graph.clause(graph.conclusion(node))), set()
        while pending:
            term = pending.pop()
            if term in seen:
                continue
            seen.add(term)
            if graph.kind(term) == z3.Z3_OP_MUL and sum(
                    graph.kind(argument) not in (z3.Z3_OP_ANUM,) for argument in graph.arguments(term)) >= 2:
                found.append(node)
                break
            pending.extend(graph.arguments(term))
    return graph, found


class TestImpliedEqualityOverProducts(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_refutations_rest_on_an_implied_equality_over_a_square(self):
        # The premise of this file: the exporter accepts these inputs, and
        # each certificate has an implied-eq lemma over the product.
        for name, (source, query) in IMPLIED_INPUTS.items():
            with self.subTest(name=name):
                certificate = _export(source, query)
                self.assertIn("implied-eq", _hints(certificate))
                _, lemmas = _implied_product_lemmas(source, certificate)
                self.assertTrue(lemmas, name)

    def test_implied_equalities_over_products_get_a_polynomial_refutation(self):
        # Each such lemma has a polynomial refutation of its two sides
        # (x >= 2 and x <= 0 for x x = 1, x >= 1, x != 1), as a lemma of the
        # nonlinear solver concluding an equality has.
        for name, (source, query) in IMPLIED_INPUTS.items():
            with self.subTest(name=name):
                graph, lemmas = _implied_product_lemmas(source, _export(source, query))
                for node in lemmas:
                    self.assertIsNotNone(proof_to_lean._polynomial_certificate(graph, node), (name, node))
                    self.assertIsNotNone(proof_to_lean._product_combination(graph, node), (name, node))


class TestImpliedEqualityLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_implied_equalities_over_squares_verify(self):
        certificates = {name: (source, _export(source, query)) for name, (source, query) in IMPLIED_INPUTS.items()}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                _check_in_lean(self, source, certificate)

    def test_a_weakened_implied_equality_is_never_published(self):
        # Without its bound, x x = 1 does not imply x = 1 (x = -1): the
        # lemma of square_one_and_a_predicate with the bound's literal
        # dropped from its clause must be rejected by the reconstruction or
        # by Lean, and the command line publishes nothing.
        source, query = IMPLIED_INPUTS["square_one_and_a_predicate"]
        certificate = _export(source, query)
        graph, lemmas = _implied_product_lemmas(source, certificate)
        self.assertTrue(lemmas)
        tampered = copy.deepcopy(certificate)
        dropped = False
        for node in lemmas:
            clause = tampered["nodes"][node]["arguments"][-1]
            literals = tampered["nodes"][clause]["arguments"]
            bounds = [literal for literal in literals
                      if "<=" in str(graph.decl(_strip_not(graph, literal)).name)
                      or ">=" in str(graph.decl(_strip_not(graph, literal)).name)]
            if bounds and len(literals) > 2:
                tampered["nodes"][clause]["arguments"] = [literal for literal in literals if literal != bounds[0]]
                dropped = True
        self.assertTrue(dropped, "no implied-eq lemma with a bound to drop")
        try:
            text = proof_to_lean.reconstruct(source, copy.deepcopy(tampered))
        except (proof_to_lean.ReconstructionError, proof_certificate.ProofExportError):
            text = None
        if text is not None:
            with tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "tampered.lean"
                output.write_text(text)
                result = lean_test_support.run_check_lean(output)
            self.assertNotEqual(result.returncode, 0, "Lean accepted x x = 1 -> x = 1")
        with tempfile.TemporaryDirectory() as directory:
            smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
            smt2.write_text(source)
            bundle.write_text(json.dumps(tampered))
            run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                                  "-o", str(lean)], capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertNotIn("Traceback", run.stderr)
            self.assertFalse(lean.exists())


def _strip_not(graph, node):
    return graph.arguments(node)[0] if graph.kind(node) == z3.Z3_OP_NOT else node


if __name__ == "__main__":
    unittest.main()
