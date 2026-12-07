############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for lemmas that mix a product with uninterpreted functions and
# predicates, in the Lean reconstruction through the sat.smt clause log.
#
# A product equal to a constant leaves its factors finitely many values:
# x * x = 4 makes x 2 or -2, x * y = 1 makes x 1 or -1. Z3 refutes an input
# that also says f, g, or p differs at x from its value at each candidate,
# (not (= (f x) (f 2))), by cnf lemmas such as
#   (or (not (= (* x x) 4)) (not (not (= (f x) (f 2)))) (<= x (- 2)))
# whose arithmetic alone is satisfiable: the lemma holds because the bounds
# pin x to one value, which congruence then carries into f. The
# reconstruction gives such a lemma the product's polynomial fact and grind,
# and grind fails (it neither derives x = 2 nor splits on the candidate
# values). Products without functions are certified (test_proof_to_lean_nla_*),
# and so are functions over linear terms. The BACKLOG names these
# ("cnf lemmas mixing an uninterpreted function with a product").
# The same pinning reaches implied-eq lemmas of the random inputs (seeds 16,
# 23, 50): x * y = -4, x < -2, y > -2 imply x = x * y because y must be 1,
# (or (not (= (* x y) (- 4))) (>= x (- 2)) (<= y (- 2)) (= x (* x y))).
# Both need the finitely many values the product leaves its factor.
############################################
from pathlib import Path
import random
import sys
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
_DECLARATIONS = ("(declare-fun f (Int) Int)\n(declare-fun g (Int Int) Int)\n(declare-fun p (Int) Bool)\n"
                 "(declare-const x Int)\n(declare-const y Int)\n")


def random_product_function_instance(seed):
    """An unsat input, or None: x * y (or x * x) equal to a constant c, a few bounds, and f, g, or p told apart
    at x from most of the divisors of c."""
    rng = random.Random(seed)
    x, y = "x", rng.choice(["x", "y"])
    c = rng.choice([1, 2, 3, 4, 6, 9, -1, -4, 0])
    asserts = ["(= (* %s %s) %d)" % (x, y, c)]
    for _ in range(rng.randint(0, 2)):
        variable = rng.choice(["x", "y"])
        asserts.append("(%s %s %d)" % (rng.choice(["<=", ">=", "<", ">"]), variable, rng.randint(-3, 3)))
    values = sorted({d for d in range(-9, 10) if d != 0 and c % d == 0} | ({0} if c == 0 else set()))
    for value in values:
        if rng.random() < 0.8:
            if rng.random() < 0.9:
                asserts.append(rng.choice(["(not (= (f %s) (f %d)))" % (x, value), "(not (= (f %d) (f %s)))" % (value, x),
                                           "(not (p %s))" % x]))
            else:
                asserts.append("(not (= (g %s %s) (g %d %s)))" % (x, y, value, y))
    asserts += ["(p %d)" % value for value in values if rng.random() < 0.5]
    source = (_DECLARATIONS.replace("\n", "") + "".join("(assert %s)" % a for a in asserts) + "(check-sat)")
    solver = z3.Solver()
    solver.set("timeout", 3000)
    solver.from_string(source)
    return source if solver.check() == z3.unsat else None


# Unsat inputs, each refuted through a cnf lemma that mixes a product with a
# function; each exports today and Lean rejects that lemma.
PRODUCT_FUNCTION_INPUTS = {
    # x * x = 4: x is 2 or -2.
    "square_at_both_roots": _DECLARATIONS + "(assert (= (* x x) 4))\n(assert (not (= (f x) (f 2))))\n"
                                            "(assert (not (= (f x) (f (- 2)))))\n",
    # x * y = 1: x is 1 or -1.
    "unit_product_at_both_units": _DECLARATIONS + "(assert (= (* x y) 1))\n(assert (not (= (f x) (f 1))))\n"
                                                  "(assert (not (= (f x) (f (- 1)))))\n",
    # The values of f at the roots, not f at x, are stated.
    "square_with_values_at_the_roots": _DECLARATIONS + "(assert (= (* x x) 9))\n(assert (not (= (f x) 3)))\n"
                                                       "(assert (= (f 3) 3))\n(assert (= (f (- 3)) 3))\n",
}
PRODUCT_FUNCTION_INPUTS = {name: source + "(check-sat)\n" for name, source in PRODUCT_FUNCTION_INPUTS.items()}
# random_product_function_instance over seeds 0-119: 91 unsat, 85 verify,
# these 6 are rejected by Lean.
PRODUCT_FUNCTION_SEEDS = (16, 22, 23, 42, 50, 74)
for _seed in PRODUCT_FUNCTION_SEEDS:
    PRODUCT_FUNCTION_INPUTS["random_product_function_seed_%d" % _seed] = random_product_function_instance(_seed)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestProductsUnderFunctions(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    def test_lemmas_mixing_products_and_functions_verify(self):
        certificates = {}
        for name, source in PRODUCT_FUNCTION_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                self.assertIsNotNone(source)
                certificate = _export(source)
                self.assertIn(certificate["fragment"], ("qf_uflia", "qf_nia", "qf_ufnia"))
                certificates[name] = (source, certificate)
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)
        self.assertEqual(set(certificates), set(PRODUCT_FUNCTION_INPUTS))


if __name__ == "__main__":
    unittest.main()
