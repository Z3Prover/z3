############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's integer rem by a term (a variable, an application, a
# product), in the Lean reconstruction through the sat.smt clause log. rem is
# a Z3 extension, (rem x y) = (ite (>= y 0) (mod x y) (- (mod x y))): its sign
# follows the divisor, not the dividend, unlike Lean's Int.tmod. By a nonzero
# numeral it is certified (test_proof_to_lean_lia.py); div and mod by a term
# are certified with SMT-LIB's unspecified value at a zero divisor
# (test_proof_to_lean_division.py). rem by a term is still rejected by the
# frontend ("integer rem is supported only by a nonzero constant"), although
# Z3 refutes every input below at once. Its clause log states the arithmetic
# solver's two axioms of the term as arith lemmas,
#   (or (not (>= y 0)) (= (rem x y) (mod x y)))
#   (or (>= y 0) (= (rem x y) (- (mod x y))))
# next to the axioms of (mod x y) and (div x y) by a term, which are already
# certified. A divisor of zero falls under the first axiom, so (rem x 0) is
# (mod x 0), SMT-LIB's unspecified value: z3test regressions/smt2/6670.smt2,
# (> (rem i i) 0), is satisfiable (at i = 0), while Lean's i % i is 0 for
# every i. The hand-built certificates below refute satisfiable inputs by a
# Lean-total or truncating reading of rem and must never be published.
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
import sys
import unittest
from pathlib import Path

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_division import (_assert_never_published, _check_in_lean, _declaration, _export,
                                         _fragment, _metadata, _node)
from test_proof_to_lean_lia import _hints, _z3_available

_XY = "(declare-const x Int)\n(declare-const y Int)\n"
_CHECK = "(check-sat)\n"

# Documented inputs, all unsat, each certified today with mod in place of
# rem (rem replaced by mod, or by its negation at a negative divisor).
REM_INPUTS = {
    # The two axioms: rem is mod at a nonnegative divisor, its negation
    # below.
    "rem_is_mod_at_a_positive_divisor": _XY + "(assert (> y 0))\n(assert (not (= (rem x y) (mod x y))))\n",
    "rem_is_minus_mod_at_a_negative_divisor":
        _XY + "(assert (< y 0))\n(assert (not (= (rem x y) (- (mod x y)))))\n",
    # The sign of rem follows the divisor.
    "rem_is_nonnegative_at_a_positive_divisor": _XY + "(assert (> y 0))\n(assert (< (rem x y) 0))\n",
    "rem_is_nonpositive_at_a_negative_divisor": _XY + "(assert (< y 0))\n(assert (> (rem x y) 0))\n",
    # |rem| is below |y|.
    "rem_below_a_positive_divisor": _XY + "(assert (> y 0))\n(assert (>= (rem x y) y))\n",
    "rem_above_a_negative_divisor": _XY + "(assert (< y 0))\n(assert (<= (rem x y) y))\n",
    # Quotient and remainder at a positive divisor.
    "quotient_and_rem": _XY + "(assert (> y 0))\n(assert (not (= x (+ (* y (div x y)) (rem x y)))))\n",
    # rem by zero is unspecified but a function.
    "rem_by_zero_is_a_function": _XY + "(declare-const z Int)\n(assert (= y 0))\n(assert (= x z))\n"
                                       "(assert (not (= (rem x y) (rem z y))))\n",
    # A divisor that is an application of an uninterpreted function.
    "rem_by_a_function": "(declare-fun f (Int) Int)\n" + _XY + "(assert (> (f x) 1))\n"
                         "(assert (>= (rem y (f x)) (f x)))\n",
    # A sum dividend and a product divisor.
    "rem_of_a_sum_by_a_product": "(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
                                 "(assert (> (* m n) 0))\n(assert (< (rem (+ k 1) (* m n)) 0))\n",
}
REM_INPUTS = {name: source + _CHECK for name, source in REM_INPUTS.items()}

# Satisfiable inputs the frontend must accept once rem by a term is.
ACCEPTED = [
    "(declare-const x Int)(declare-const y Int)(assert (> (rem x y) 1))",
    "(declare-fun f (Int) Int)(declare-const x Int)(assert (> (rem x (f 2)) 1))",
    "(declare-const x Int)(declare-const y Int)(assert (> (rem x (* y y)) 1))",
    # z3test regressions/smt2/6670.smt2 (without its set-option).
    "(declare-fun i () Int)(assert (> (rem i i) 0))",
]

# z3test regressions/smt2/6670.smt2 is satisfiable: (rem 0 0) is (mod 0 0),
# unspecified. Lean's 0 % 0 = 0 (and i % i = 0) would refute it.
Z3TEST_6670 = "(declare-fun i () Int)\n(assert (> (rem i i) 0))\n" + _CHECK
# Satisfiable: x = -1, y = 2 gives (rem x y) = 1. A truncating rem (Lean's
# Int.tmod, sign of the dividend) would refute it.
TRUNCATED = _XY + "(assert (< x 0))\n(assert (> y 0))\n(assert (> (rem x y) 0))\n" + _CHECK
# Positive controls: unsat, true arith lemmas of the same shapes.
REM_NONNEGATIVE = REM_INPUTS["rem_is_nonnegative_at_a_positive_divisor"]
REM_NONPOSITIVE = REM_INPUTS["rem_is_nonpositive_at_a_negative_divisor"]


def _refutation(source, declarations, nodes, assertions, clause):
    """A certificate of source refuting its assertions (nodes) by one arith th-lemma whose clause is the node
    `clause` (the or of their negations, or the negation of the only one), and a unit resolution."""
    D, N = _declaration, _node
    count = len(declarations)
    declarations = declarations + [
        D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["arith"]),
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof"] * (len(assertions) + 1) + ["Bool"], "Proof"),
        D(z3.Z3_OP_FALSE, "false", [], "Bool")]
    first = len(nodes)
    nodes = nodes + [N(count + 1, [clause])] + [N(count, [assertion]) for assertion in assertions] + [N(count + 3)]
    nodes.append(N(count + 2, list(range(first, len(nodes)))))
    return dict(_metadata(), fragment=_fragment(source), declarations=declarations, nodes=nodes,
                assertions=list(assertions), proof=len(nodes) - 1, source_smt2=source,
                rule_counts={"asserted": len(assertions), "th-lemma": 1, "unit-resolution": 1})


def _rem_declarations(*constants):
    D, U = _declaration, z3.Z3_OP_UNINTERPRETED
    return [D(U, name, [], "Int") for name in constants] + [
        D(z3.Z3_OP_ANUM, "0", [], "Int"), D(z3.Z3_OP_REM, "rem", ["Int", "Int"], "Int"),
        D(z3.Z3_OP_GT, ">", ["Int", "Int"], "Bool"), D(z3.Z3_OP_LT, "<", ["Int", "Int"], "Bool"),
        D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")]


def rem_by_itself_certificate():
    """(not (> (rem i i) 0)) as an arith lemma: false at i = 0, where (rem 0 0) is unspecified."""
    N = _node
    declarations = _rem_declarations("i")  # 0: i, 1: 0, 2: rem, 3: >, 4: <, 5: not
    nodes = [N(0), N(1), N(2, [0, 0]),  # 2: (rem i i)
             N(3, [2, 1]),  # 3: (> (rem i i) 0), the assertion
             N(5, [3])]  # 4: the clause
    return _refutation(Z3TEST_6670, declarations, nodes, (3,), 4)


def truncated_rem_certificate():
    """(or (not (< x 0)) (not (> y 0)) (not (> (rem x y) 0))) as an arith lemma: false at x = -1, y = 2."""
    N, D = _node, _declaration
    # or is n-ary; native associative declarations have a binary domain.
    declarations = _rem_declarations("x", "y") + [D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
    # 0: x, 1: y, 2: 0, 3: rem, 4: >, 5: <, 6: not, 7: or
    nodes = [N(0), N(1), N(2), N(3, [0, 1]),  # 3: (rem x y)
             N(5, [0, 2]), N(4, [1, 2]), N(4, [3, 2]),  # 4, 5, 6: the assertions
             N(6, [4]), N(6, [5]), N(6, [6]), N(7, [7, 8, 9])]  # 10: the clause
    return _refutation(TRUNCATED, declarations, nodes, (4, 5, 6), 10)


def _sign_certificate(source, divisor_sign, rem_sign):
    """(or (not (divisor_sign y 0)) (not (rem_sign (rem x y) 0))) as an arith lemma, over source's two
    assertions (divisor_sign y 0) and (rem_sign (rem x y) 0); divisor_sign and rem_sign are '>' or '<'."""
    N, D = _node, _declaration
    declarations = _rem_declarations("x", "y") + [D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
    relation = {">": 4, "<": 5}
    nodes = [N(0), N(1), N(2), N(3, [0, 1]),  # 3: (rem x y)
             N(relation[divisor_sign], [1, 2]), N(relation[rem_sign], [3, 2]),  # 4, 5: the assertions
             N(6, [4]), N(6, [5]), N(7, [6, 7])]  # 8: the clause
    return _refutation(source, declarations, nodes, (4, 5), 8)


class TestRemExport(unittest.TestCase):
    """The frontend, without Lean."""

    def test_rem_by_a_term_is_accepted(self):
        for name, source in REM_INPUTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_lia", "qf_uflia"))
        for source in ACCEPTED:
            with self.subTest(source=source):
                proof_certificate.parse_assertions(source + _CHECK, z3.Context(), integer=True)

    def test_rem_by_a_zero_numeral_stays_rejected(self):
        for source in ["(declare-const x Int)(assert (> (rem x 0) 1))",
                       "(declare-const x Int)(assert (> (rem x (- 1 1)) 1))"]:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            "integer rem is supported only by a nonzero constant"):
                    proof_certificate.parse_assertions(source + _CHECK, z3.Context(), integer=True)


class TestRemValidation(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_rem_axioms_are_arith_lemmas(self):
        for name in ("rem_is_mod_at_a_positive_divisor", "rem_is_minus_mod_at_a_negative_divisor",
                     "rem_by_a_function"):
            with self.subTest(name=name):
                certificate = _export(REM_INPUTS[name])
                self.assertIn("arith", _hints(certificate))
                self.assertFalse(_hints(certificate) & {"nla-unsupported", "unsupported", "smt"})
                # The certificate states the input's rem by a term, not a
                # rewritten form of it.
                rem = [index for index, declaration in enumerate(certificate["declarations"])
                       if declaration["kind"] == z3.Z3_OP_REM]
                self.assertTrue(rem)
                divisors = [certificate["nodes"][node["arguments"][1]] for node in certificate["nodes"]
                            if node["declaration"] in rem]
                self.assertTrue(divisors)
                self.assertTrue(all(certificate["declarations"][divisor["declaration"]]["kind"] != z3.Z3_OP_ANUM
                                    for divisor in divisors))


class TestRemSoundness(unittest.TestCase):
    """Hand-built certificates: rem by a term is Z3's, the sign of the divisor and unspecified at zero."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_rem_by_zero_is_not_zero(self):
        # z3test 6670: a Lean-total rem (i % i = 0) would refute it.
        _assert_never_published(self, Z3TEST_6670, rem_by_itself_certificate())

    def test_rem_follows_the_sign_of_the_divisor(self):
        # A truncating rem (Int.tmod) would refute it.
        _assert_never_published(self, TRUNCATED, truncated_rem_certificate())

    def test_the_same_shapes_certify_true_rem_lemmas(self):
        # Positive controls, built the same way: a rem by a positive divisor
        # is nonnegative, by a negative one nonpositive. So the certificates
        # above are rejected for their lemma, not for their shape.
        for source, divisor_sign, rem_sign in [(REM_NONNEGATIVE, ">", "<"), (REM_NONPOSITIVE, "<", ">")]:
            with self.subTest(divisor_sign=divisor_sign):
                _check_in_lean(self, source, certificate=_sign_certificate(source, divisor_sign, rem_sign))


class TestRemLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_documented_inputs_verify(self):
        certificates = {}
        for name, source in REM_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate=certificate)
        self.assertEqual(set(certificates), set(REM_INPUTS))


if __name__ == "__main__":
    unittest.main()
