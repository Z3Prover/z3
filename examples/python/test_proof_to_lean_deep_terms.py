############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for deeply nested terms in the exporter and the Lean reconstruction
# through the sat.smt clause log: the work and the text must grow linearly
# with the depth of a term, and no depth Z3 solves may raise a
# RecursionError.
#
# Today the walkers over arithmetic and Boolean terms recurse through the
# whole subterm at every level:
#   - the replay's linear forms (proof_clause_log._linear) ask
#     proof_certificate.constant_value of every subterm, which walks the
#     subterm again: quadratic (a chain of 400 (+ t 1) takes 161,214 calls
#     and 17 s of export), and recursive (2,000 raise a RecursionError,
#     surfacing as a ctypes ArgumentError, not a ProofExportError);
#   - proof_to_lean._linear_term reads a product by a constant twice per
#     level: exponential (x times 2 nested 18 deep: 786,431 calls, 6.8 s;
#     22 deep: 32 s), so (= (* 2 (* 2 ... x)) 1) at depth 40 never ends;
#   - a rewrite of a chain of nots renders each level's whole subformula
#     (100 nots: a 36 kB rewrite lemma, 400: 764 kB of text), and the
#     renderer (_render/_shallow) recurses: 500 nots raise a RecursionError,
#     as 500 Real (+ t 1.0) do in _Graph.kind's callers.
# Z3 solves every input below at once.
#
# Round 44's fix (dropped) named its cached linear form _linear_form and so
# shadowed round 13's _linear_form (zero coefficients dropped, None for an
# unsupported term), which the division facts read: a divisor whose form
# has a zero-coefficient atom first, (+ (- z z) y), then raised
# ZeroDivisionError. ZERO_COEFFICIENT_DIVISIONS pin those inputs, which
# verify today.
############################################
from pathlib import Path
import sys
import unittest
from unittest import mock
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"


def _nest(template, leaf, depth):
    term = leaf
    for _ in range(depth):
        term = template.replace("{}", term)
    return term


def nested_instance(shape, depth):
    """An unsat input whose one deep term nests `shape` depth times."""
    if shape == "not":
        return "(declare-const p Bool)\n(assert %s)\n(assert %s)\n(check-sat)\n" % (
            _nest("(not {})", "p", depth), "p" if depth % 2 else "(not p)")
    if shape == "int_sum":
        return ("(declare-const x Int)\n(assert (> %s x))\n(assert (< x 0))\n(assert (> x 0))\n(check-sat)\n"
                % _nest("(+ {} 1)", "x", depth))
    if shape == "real_sum":
        return "(declare-const x Real)\n(assert (< %s x))\n(check-sat)\n" % _nest("(+ {} 1.0)", "x", depth)
    if shape == "int_difference":
        return "(declare-const x Int)\n(assert (> %s x))\n(check-sat)\n" % _nest("(- {} 1)", "x", depth)
    if shape == "scaled_product":
        # 2^depth x = 1 has no integer solution.
        return "(declare-const x Int)\n(assert (= %s 1))\n(check-sat)\n" % _nest("(* 2 {})", "x", depth)
    if shape == "scaled_sum":
        # 3 (1 + 3 (1 + ... x)) is 1 modulo 3, never 0.
        return "(declare-const x Int)\n(assert (= %s 0))\n(check-sat)\n" % _nest("(* 3 (+ 1 {}))", "x", depth)
    raise ValueError(shape)


_XYZ = "(declare-const x Int)\n(declare-const y Int)\n(declare-const z Int)\n"
ZERO_COEFFICIENT_DIVISIONS = {
    "divisor_with_a_cancelled_atom": _XYZ + "(assert (not (= y 0)))\n"
                                            "(assert (not (= (div (* 3 (+ (- z z) y)) (+ (- z z) y)) 3)))\n(check-sat)\n",
    "dividend_with_a_cancelled_atom": _XYZ + "(assert (not (= (mod (+ x (- z z) y) y) (mod (+ x (- z z)) y))))\n"
                                             "(check-sat)\n",
}

CHAINS = ("not", "int_sum", "real_sum", "int_difference")
PRODUCTS = ("scaled_product", "scaled_sum")


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class _Budget:
    """Wraps a module function to count its calls, raising once they exceed a cap (so that exponential work fails at
    once instead of running for hours)."""

    def __init__(self, test, cap):
        self.test, self.cap, self.calls = test, cap, 0

    def wrap(self, function):
        def counted(*args, **kwargs):
            self.calls += 1
            if self.calls > self.cap:
                raise AssertionError("more than %d calls of %s" % (self.cap, function.__name__))
            return function(*args, **kwargs)
        return counted


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDeepTerms(unittest.TestCase):

    def test_linear_forms_of_a_chain_take_linear_work(self):
        # The replay reads each subterm's constant value once, not once per
        # enclosing level: 400 levels take 161,214 calls today.
        depth = 400
        for shape in ("int_sum", "int_difference", "real_sum"):
            with self.subTest(shape=shape):
                budget = _Budget(self, 20 * depth)
                counted = budget.wrap(proof_certificate.constant_value)
                with mock.patch.object(proof_certificate, "constant_value", counted), \
                        mock.patch.object(proof_clause_log, "constant_value", counted):
                    _export(nested_instance(shape, depth))

    def test_linear_forms_of_scaled_products_take_linear_work(self):
        # proof_to_lean._linear_term reads 2^40 x once per level, not 3^40
        # times.
        depth = 40
        for shape in PRODUCTS:
            with self.subTest(shape=shape):
                source = nested_instance(shape, depth)
                certificate = _export(source)
                budget = _Budget(self, 50 * depth)
                with mock.patch.object(proof_to_lean, "_linear_term", budget.wrap(proof_to_lean._linear_term)):
                    proof_to_lean.reconstruct(source, certificate)

    def test_deep_chains_export_and_reconstruct(self):
        # Twice Python's default recursion limit; the text stays linear in the
        # depth (a chain of 400 nots is 764 kB today).
        depth = 2000
        for shape in CHAINS:
            with self.subTest(shape=shape):
                source = nested_instance(shape, depth)
                try:
                    certificate = _export(source)
                    text = proof_to_lean.reconstruct(source, certificate)
                except RecursionError as error:  # pragma: no cover - the failure being pinned
                    self.fail("RecursionError: %s" % error)
                except Exception as error:
                    if "RecursionError" in str(error):
                        self.fail("%s: %s" % (type(error).__name__, error))
                    raise
                self.assertLessEqual(len(text), 600 * depth)

    def test_nested_terms_verify_in_lean(self):
        # Reconstructed under the call budget (lean_test_support.prefetch would
        # reconstruct the scaled products without one, for hours today).
        for shape, depth in [(shape, 300) for shape in CHAINS] + [(shape, 40) for shape in PRODUCTS]:
            with self.subTest(shape=shape, depth=depth):
                source = nested_instance(shape, depth)
                certificate = _export(source)
                budget = _Budget(self, 2000)
                with mock.patch.object(proof_to_lean, "_linear_term", budget.wrap(proof_to_lean._linear_term)):
                    text = proof_to_lean.reconstruct(source, certificate)
                self.assertLessEqual(len(text), 600 * depth)
                _, report = lean_test_support.check(self, source, certificate, text=text)
                self.assertIn(_STANDARD_AXIOMS, report)
    def test_divisions_by_forms_with_cancelled_atoms_verify(self):
        # Division facts read linear forms without their zero coefficients.
        for name, source in ZERO_COEFFICIENT_DIVISIONS.items():
            with self.subTest(name=name):
                certificate = _export(source)
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)


if __name__ == "__main__":
    unittest.main()
