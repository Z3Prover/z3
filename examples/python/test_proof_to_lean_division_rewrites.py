############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's rewrites of integer div and mod by a term in the Lean
# reconstruction, through both proof sources (the sat.smt clause log and the
# legacy proof object). Round 12 certified div and mod by a term as
# (ite (y = 0) (_div0 x) (x / y)), with _mod0 and % for mod, and gives each
# step Lean's Euclidean facts per pair of dividend and divisor
# (proof_to_lean._division_helpers): y * (x / y) + x % y = x, and
# 0 <= x % y < |y| at y != 0, plus a few rewrite-specific facts (a zero
# dividend, a cancelled factor (* x y) by y, a divisor (- y)). Z3's arith
# rewriter (src/ast/rewriter/arith_rewriter.cpp, mk_idiv_core and
# mk_mod_core) simplifies further shapes of a division by a term, and the
# steps that relate the input to the rewritten form fail in Lean today
# ("grind failed": none follows linearly from those facts), from both
# sources, although the exporter accepts every input:
#   (div y y)            -> (ite (= y 0) (div 0 0) 1)
#   (mod y y)            -> (ite (= y 0) (mod 0 0) 0)
#   (div (- y) y)        -> -1 away from zero
#   (mod (+ a y) y)      -> (mod a y), for any y
#   (mod (mod x y) y)    -> (ite (= y 0) (mod (mod x 0) 0) (mod x y))
#   (mod x (* -1 y))     -> (mod x y); the legacy proof object also writes
#                           (mod x (- y)) that way
# Round 12's review found (div x x), (mod x x) and the legacy
# (mod x (- y)); the inputs below are adapted from loop/lean c077d6077
# (another loop's tests of the same shapes) plus those of the review. Every
# input is unsat and Z3 refutes it at once. The hand-built certificates
# over satisfiable inputs pin that the fix keeps SMT-LIB's unspecified value
# at a zero divisor (Lean's 0 / 0 = 0 and 0 % 0 = 0, its a % a = 0 and
# a % b % b = a % b at b = 0, are not SMT-LIB's): they must never be
# published. Validation without Lean, and end-to-end checks that need the
# z3 executable and the pinned Lean toolchain.
############################################
import sys
import unittest
from pathlib import Path
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_division import (_assert_never_published, _check_in_lean, _declaration, _export,
                                         _fragment, _metadata, _node)
from test_proof_to_lean_lia import _hints, _z3_available

_I = "(declare-fun i () Int)\n"
_IX = _I + "(declare-fun x () Int)\n"
_F = "(declare-fun f (Int) Int)\n"
_CHECK = "(check-sat)\n"

# Documented inputs, all unsat; each fails in Lean today from at least one
# proof source (all but div_of_the_negated_divisor and mod_by_the_negated_divisor
# from both).
REWRITE_INPUTS = {
    # A division of a term by itself.
    "div_by_itself": _I + "(assert (not (= i 0)))\n(assert (not (= (div i i) 1)))\n",
    "div_by_itself_positive": _I + "(assert (> i 0))\n(assert (not (= (div i i) 1)))\n",
    "div_of_an_application_by_itself": _F + "(declare-fun x () Int)\n(assert (not (= (f x) 0)))\n"
                                       "(assert (not (= (div (f x) (f x)) 1)))\n",
    "div_of_the_negated_divisor": _I + "(assert (not (= i 0)))\n(assert (not (= (div (- i) i) (- 1))))\n",
    # z3test regressions/smt2/6670.smt2 with mod for rem and a nonzero i.
    "mod_by_itself": _I + "(assert (not (= i 0)))\n(assert (> (mod i i) 0))\n",
    "mod_by_itself_is_zero": _I + "(assert (not (= i 0)))\n(assert (not (= (mod i i) 0)))\n",
    "mod_by_itself_positive": _I + "(assert (> i 0))\n(assert (> (mod i i) 0))\n",
    # The divisor as a summand of the dividend, at any divisor.
    "mod_of_a_sum_with_the_divisor": _IX + "(assert (not (= (mod (+ x i) i) (mod x i))))\n",
    "mod_of_a_three_term_sum_with_the_divisor": _IX + "(declare-fun z () Int)\n"
                                                "(assert (not (= (mod (+ x i z) i) (mod (+ x z) i))))\n",
    "mod_of_a_sum_with_an_application_divisor": _F + "(declare-fun x () Int)\n(declare-fun y () Int)\n"
                                                "(assert (not (= (mod (+ y (f x)) (f x)) (mod y (f x)))))\n",
    # mod is idempotent at a nonzero divisor.
    "mod_of_mod_positive": _IX + "(assert (> i 0))\n(assert (not (= (mod (mod x i) i) (mod x i))))\n",
    "mod_of_mod_negative": _IX + "(assert (< i 0))\n(assert (not (= (mod (mod x i) i) (mod x i))))\n",
    "mod_of_mod_nonzero": _IX + "(assert (not (= i 0)))\n(assert (not (= (mod (mod x i) i) (mod x i))))\n",
    # The divisor times -1, and its negation (verifies through the clause
    # log today, fails through the legacy proof object, which states it as
    # (* -1 i)).
    "mod_by_minus_one_times_the_divisor": _IX + "(assert (not (= (mod x (* (- 1) i)) (mod x i))))\n",
    "mod_by_the_negated_divisor": _IX + "(assert (not (= i 0)))\n(assert (not (= (mod x i) (mod x (- i)))))\n",
}
REWRITE_INPUTS = {name: source + _CHECK for name, source in REWRITE_INPUTS.items()}

# Satisfiable: at i = 0 the division is SMT-LIB's unspecified value.
DIV_BY_ITSELF_AT_ZERO = _I + "(assert (not (= (div i i) 1)))\n" + _CHECK
MOD_BY_ITSELF_AT_ZERO = _I + "(assert (not (= (mod i i) 0)))\n" + _CHECK
MOD_OF_MOD_AT_ZERO = _IX + "(assert (not (= (mod (mod x i) i) (mod x i))))\n" + _CHECK
# Their unsat counterparts at a nonzero divisor, the positive controls.
DIV_BY_ITSELF = _I + "(assert (not (= i 0)))\n(assert (not (= (div i i) 1)))\n" + _CHECK
MOD_BY_ITSELF = _I + "(assert (not (= i 0)))\n(assert (not (= (mod i i) 0)))\n" + _CHECK
MOD_OF_MOD = _IX + "(assert (not (= i 0)))\n(assert (not (= (mod (mod x i) i) (mod x i))))\n" + _CHECK


def _export_legacy(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_certificate(source)


def _refutation(source, declarations, nodes, assertions, clause):
    """A certificate of source refuting its assertions (nodes) by one arith th-lemma whose conclusion is the
    node `clause` (an or of their negations, or the negation of the one assertion) and a unit resolution."""
    D, N = _declaration, _node
    count = len(declarations)
    declarations = declarations + [
        D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["arith"]),
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof"] * (len(assertions) + 1) + ["Bool"], "Proof"),
        D(z3.Z3_OP_FALSE, "false", [], "Bool")]
    first = len(nodes)
    nodes = nodes + [N(count + 1, [clause])] + [N(count, [assertion]) for assertion in assertions] + [N(count + 3)]
    falsity = len(nodes) - 1
    nodes.append(N(count + 2, list(range(first, falsity)) + [falsity]))
    return dict(_metadata(), fragment=_fragment(source), declarations=declarations, nodes=nodes,
                assertions=list(assertions), proof=len(nodes) - 1, source_smt2=source,
                rule_counts={"asserted": len(assertions), "th-lemma": 1, "unit-resolution": 1})


class _Terms:
    """Declarations and nodes of a hand-built certificate over the Int constants i and x."""

    def __init__(self):
        D, U = _declaration, z3.Z3_OP_UNINTERPRETED
        self.declarations = [D(U, "i", [], "Int"), D(U, "x", [], "Int"), D(z3.Z3_OP_ANUM, "0", [], "Int"),
                             D(z3.Z3_OP_ANUM, "1", [], "Int"), D(z3.Z3_OP_IDIV, "div", ["Int", "Int"], "Int"),
                             D(z3.Z3_OP_MOD, "mod", ["Int", "Int"], "Int"),
                             D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),
                             # or is n-ary; native associative declarations have a binary domain.
                             D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
        self.nodes = []
        self.index = {}

    def __call__(self, name, *arguments):
        """The node of the declaration `name` applied to the nodes arguments, shared."""
        declaration = next(index for index, declaration in enumerate(self.declarations)
                           if declaration["name"] == name)
        key = (declaration, arguments)
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(_node(declaration, arguments))
        return self.index[key]


def _division_lemma(source, build, guarded):
    """A certificate refuting source by one arith lemma: build(t) returns the equality E the lemma states,
    over the terms t. Unguarded, source asserts (not E) and the lemma is E; guarded, source also asserts
    (not (= i 0)) first, and the lemma is (or (= i 0) E)."""
    t = _Terms()
    zero = t("0")
    equality = build(t)
    goal = t("not", equality)
    if not guarded:
        return _refutation(source, t.declarations, t.nodes, (goal,), equality)
    nonzero = t("=", t("i"), zero)
    guard = t("not", nonzero)
    clause = t("or", nonzero, equality)
    return _refutation(source, t.declarations, t.nodes, (guard, goal), clause)


def _div_by_itself(t):
    return t("=", t("div", t("i"), t("i")), t("1"))


def _mod_by_itself(t):
    return t("=", t("mod", t("i"), t("i")), t("0"))


def _mod_of_mod(t):
    inner = t("mod", t("x"), t("i"))
    return t("=", t("mod", inner, t("i")), inner)


class TestDivisionRewriteCertificates(unittest.TestCase):
    """The certificates, without Lean: the premise of the Lean tests holds today."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_inputs_export(self):
        for name, source in REWRITE_INPUTS.items():
            with self.subTest(name=name):
                _, fragment = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(fragment, ("qf_lia", "qf_uflia"))
                certificate = _export(source)
                self.assertFalse(_hints(certificate) & {"nla-unsupported", "unsupported", "smt"})
                self.assertEqual(_export_legacy(source)["result"], "unsat")


class TestDivisionRewriteSoundness(unittest.TestCase):
    """Hand-built certificates: the rewrites hold away from a zero divisor only."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_division_by_itself_is_unspecified_at_zero(self):
        for source, build in [(DIV_BY_ITSELF_AT_ZERO, _div_by_itself), (MOD_BY_ITSELF_AT_ZERO, _mod_by_itself),
                              (MOD_OF_MOD_AT_ZERO, _mod_of_mod)]:
            with self.subTest(lemma=build.__name__):
                _assert_never_published(self, source, _division_lemma(source, build, guarded=False))

    def test_the_rewrites_certify_at_a_nonzero_divisor(self):
        # Positive controls, built the same way with the guard (= i 0) in
        # the lemma: so the certificates above are rejected for their
        # lemma, not for their shape.
        for source, build in [(DIV_BY_ITSELF, _div_by_itself), (MOD_BY_ITSELF, _mod_by_itself),
                              (MOD_OF_MOD, _mod_of_mod)]:
            with self.subTest(lemma=build.__name__):
                _check_in_lean(self, source, _division_lemma(source, build, guarded=True))


class TestDivisionRewriteLeanIntegration(unittest.TestCase):
    """End-to-end: certificate, Lean reconstruction, kernel check, from each proof source."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _verify(self, export):
        certificates = {}
        for name, source in REWRITE_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(REWRITE_INPUTS))

    def test_documented_inputs_verify_through_the_clause_log(self):
        self._verify(_export)

    def test_documented_inputs_verify_through_the_legacy_proof_object(self):
        self._verify(_export_legacy)


if __name__ == "__main__":
    unittest.main()
