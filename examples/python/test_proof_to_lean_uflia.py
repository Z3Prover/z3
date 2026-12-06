############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the QF_UFLIA slice of the Lean reconstruction (uninterpreted
# sorts and functions mixed with linear integer arithmetic, through the
# clause log): validation without Lean, and end-to-end checks that need the
# z3 executable and the pinned Lean toolchain.
############################################
import copy
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _unsat_core_size, _z3_available, outlined_lemma_sizes, _proof_steps
from test_proof_to_lean_uflra import _th_lemma_nodes
from test_proof_to_lean_lia import modular_chains_instance

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

# Uninterpreted functions mixed with linear integer arithmetic: the Int twins
# of the QF_UFLRA inputs plus the integer-specific steps (gcd conflicts,
# tightened strict bounds, rounded bounds) through an application. Each
# input is unsatisfiable; the clause log certifies all of them.
UFLIA_INPUTS = {
    # Congruence through an Int-valued function, then a Farkas step over the
    # two applications as opaque atoms.
    "uflia_int_function": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= x y))
(assert (< (f x) (f y)))
(check-sat)
""",
    # A function from the sort into Int.
    "uflia_sort_to_int": """\
(set-logic QF_UFLIA)
(declare-sort U 0)
(declare-fun g (U) Int)
(declare-fun h (Int) U)
(declare-const a U)
(declare-const b U)
(declare-const x Int)
(assert (= a b))
(assert (> (g a) (+ (g b) 1)))
(check-sat)
""",
    # A function from Int into the sort under a predicate; the equality of
    # the Int arguments is an implied equality of two bounds.
    "uflia_int_to_sort": """\
(set-logic QF_UFLIA)
(declare-sort U 0)
(declare-fun h (Int) U)
(declare-fun p (U) Bool)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (>= x y))
(assert (p (h x)))
(assert (not (p (h y))))
(check-sat)
""",
    # A gcd conflict through an application: 2 f(x) = 2y + 1 has no integer
    # solution (a cut hint over the opaque atom f(x)).
    "uflia_gcd_application": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 (f x)) (+ (* 2 y) 1)))
(check-sat)
""",
    # Strict bounds on an application are tightened to f(x) <= 2 and
    # f(x) >= 2, which with the disequality is a conflict.
    "uflia_tightened_application": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (< (f x) 3))
(assert (> (f x) 1))
(assert (not (= (f x) 2)))
(check-sat)
""",
    # Z3's rewriter rounds the bounds on an application (1 <= 3 f(x) is
    # f(x) >= 1), so the assumptions are bridged by rewrites proved over Int.
    "uflia_rounded_application": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (<= 1 (* 3 (f x))))
(assert (<= (* 3 (f x)) 2))
(check-sat)
""",
    # Arguments that are equal as linear forms but differ as terms, which
    # grind's congruence closure needs stated explicitly (the _r helpers).
    "uflia_normalized_arguments": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-fun q (Int) Bool)
(declare-const x Int)
(declare-const y Int)
(assert (q (f (- x y))))
(assert (or (not (q (f (+ x (* (- 1) y))))) (< (f (+ 2 2)) 4)))
(assert (>= (f 4) (f (- x x))))
(assert (= (f 0) 4))
(assert (>= y 0))
(assert (<= x (+ y 1)))
(check-sat)
""",
    # An Int ite inside a function argument, logged in the rewriter's normal
    # form and keyed up to it by the argument helpers.
    "uflia_ite_argument": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (< (f (ite (> x 0) x (- x))) (f 1)))
(assert (= x 1))
(check-sat)
""",
    # An ite whose branches are one term, (ite c y y): Z3 logs both gate
    # clauses and the bare equality (ite c y y) = y as a tseitin step, all
    # three proved by a case split on c.
    "uflia_same_branch_ite": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= (- y (* 3 (ite (= x 3) y y))) -1))
(assert (<= (f x) (+ (f x) (ite (<= y 1) y y))))
(assert (< y 0))
(check-sat)
""",
    # A predicate over Bool alone applied to Int atoms: QF_UFLIA without a
    # sort or a function over Int.
    "uflia_bool_predicate": """\
(set-logic QF_UFLIA)
(declare-fun r (Bool) Bool)
(declare-const x Int)
(declare-const y Int)
(assert (r (< x y)))
(assert (not (r (> y x))))
(check-sat)
""",
    # The Int twin of the exporter test's _UFLRA input plus a gcd conflict
    # through (f (g a)): every hint kind of the slice appears (cut, euf,
    # farkas, implied-eq, bound).
    "uflia_all_hints": """\
(set-logic QF_UFLIA)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (Int) Int)
(declare-fun g (U) Int)
(declare-fun h (Int) U)
(declare-fun q (Int) Bool)
(declare-const x Int)
(declare-const y Int)
(assert (= a b))
(assert (<= x y))
(assert (>= x y))
(assert (or (> (g a) (+ (g b) 1)) (q (f x))))
(assert (or (not (q (f y))) (not (= (h x) (h y))) (= (* 2 (f (g a))) (+ (* 2 y) 1))))
(check-sat)
""",
    # Integer div and mod by a numeral next to a function: the solver's
    # arith axioms tie the quotients and remainders to x and y, the euf step
    # carries the congruence (f x) = (f y).
    "uflia_div_mod": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= (mod x 2) (mod y 2)))
(assert (= (div x 2) (div y 2)))
(assert (not (= (f x) (f y))))
(check-sat)
""",
    # One assertion conjoining equalities, disjunctions, and Boolean ite
    # terms at the root (the shape of the SMT-LIB QF_UFLIA Wisa family): Z3
    # clausifies each root ite without the ite literal, so the gate clauses
    # it assumes ((not c) or t, with c's conjuncts distributed over e) match
    # no conjunct and are tied to the assertion by cnf lemmas, whose
    # literals Z3 also reoriented ((= 1 (cnt 0)) for (= (cnt 0) 1)).
    "uflia_root_ite_gates": """\
(set-logic QF_UFLIA)
(declare-fun fmt (Int) Int)
(declare-fun cnt (Int) Int)
(declare-fun percent () Int)
(declare-fun s () Int)
(assert (let ((c0 (and (= (fmt 0) percent) (= (fmt 1) s)))
              (c1 (and (= (fmt 1) percent) (= (fmt 2) s)))
              (c2 (and (= (fmt 2) percent) (= (fmt 3) s))))
  (and (= percent 37) (= s 115)
       (or (= (fmt 0) percent) (= (fmt 0) s))
       (or (= (fmt 1) percent) (= (fmt 1) s))
       (or (= (fmt 2) percent) (= (fmt 2) s))
       (or (= (fmt 3) percent) (= (fmt 3) s))
       (ite c0 (= (cnt 0) 1) (= (cnt 0) 0))
       (ite c1 (= (cnt 1) (+ (cnt 0) 1)) (= (cnt 1) (cnt 0)))
       (ite c2 (= (cnt 2) (+ (cnt 1) 1)) (= (cnt 2) (cnt 1)))
       (>= (cnt 2) 3))))
(check-sat)
""",
}


# Int terms that Lean's simplifier evaluates to the negation of the literal
# 0, in an argument of a function or predicate. Lean's grind takes the
# literal -0 for a numeral other than 0, and the kernel rejects the proof it
# builds on that ("application type mismatch" at decide (-0 = 0) = false),
# so an Int negation is rendered as the difference 0 - t
# (proof_to_lean._negation) and a div by a negative constant d, which the
# simplifier rewrites to a negation, as 0 - t / (0 - d)
# (proof_to_lean._negative_quotient). Next to each term: whether its
# clause-log certificate failed in Lean with every negation rendered as -t
# and every quotient as t / d.
_ZERO_NEGATION_TERMS = {
    "negated_zero_argument": ("(f (- 0))", True),
    "twice_negated_zero": ("(f (- (- 0)))", False),
    # Zero as a linear form: the variable cancels.
    "negated_zero_product": ("(f (- (* 0 x)))", True),
    "negated_cancelled_variable": ("(f (- (- x x)))", False),
    # Zero as a numeral expression.
    "negated_zero_difference": ("(f (- (- 2 2)))", True),
    # Zero as a remainder and as a quotient of numerals (Euclidean).
    "negated_zero_remainder": ("(f (- (mod 6 3)))", True),
    "negated_zero_quotient": ("(f (- (div 1 3)))", True),
    # Lean's simplifier turns t / -k into -(t / k), which this negation
    # cancels.
    "negated_zero_quotient_by_a_negative": ("(f (- (div 2 (- 3))))", False),
    # Without a negation to cancel it, the simplifier's own is of the
    # literal 0 once the quotient by k is evaluated.
    "zero_quotient_by_a_negative": ("(f (div 2 (- 5)))", True),
    "quotient_of_zero_by_a_negative": ("(f (div 0 (- 3)))", True),
    "quotient_of_a_zero_product_by_a_negative": ("(f (div (* 0 x) (- 3)))", True),
    "abs_of_a_zero_quotient_by_a_negative": ("(f (abs (div 2 (- 5))))", True),
    # Zero for every value of a variable that does not cancel in the
    # linear form: a remainder by 1.
    "negated_remainder_by_one": ("(f (- (mod x 1)))", True),
    "rem_by_minus_one": ("(f (rem x (- 1)))", True),
    "quotient_of_a_remainder_by_one": ("(f (div (mod x 1) (- 3)))", True),
    # Zero as an ite whose condition the simplifier decides.
    "negated_ite_under_true": ("(f (- (ite true 0 1)))", True),
    "negated_ite_under_a_decided_comparison": ("(f (- (ite (<= 0 1) 0 1)))", True),
    # rem by a negative numeral is the negated remainder.
    "zero_rem_by_a_negative": ("(f (rem 6 (- 3)))", True),
    # abs is (ite (>= t 0) t (- t)).
    "negated_abs_of_zero": ("(f (- (abs 0)))", True),
    "abs_of_negated_zero": ("(f (abs (- 0)))", True),
}
ZERO_NEGATION_INPUTS = {
    name: ("""\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (= %s 1))
(assert (= (f 0) 2))
(check-sat)
""" % term, failed) for name, (term, failed) in _ZERO_NEGATION_TERMS.items()}
ZERO_NEGATION_INPUTS.update({
    # The rewrite and the euf lemma both failed.
    "negated_zero_predicate_argument": ("""\
(set-logic QF_UFLIA)
(declare-fun p (Int Int) Bool)
(declare-const x Int)
(assert (p (- 0) x))
(assert (not (p 0 x)))
(check-sat)
""", True),
    "negated_zero_into_a_sort": ("""\
(set-logic QF_UFLIA)
(declare-sort U 0)
(declare-fun g (Int) U)
(assert (not (= (g (- 0)) (g 0))))
(check-sat)
""", True),
    # Negative divisors that are constants without being a negated numeral
    # (proof_to_lean._negative_quotient reads the divisor's value, not its
    # form). No logic: under QF_UFLIA Z3 calls such divisors nonlinear.
    "zero_quotient_by_a_negative_product": ("""\
(declare-fun f (Int) Int)
(assert (= (f (div 2 (* 5 (- 1)))) 1))
(assert (= (f 0) 2))
(check-sat)
""", True),
    "zero_quotient_by_a_thrice_negated_numeral": ("""\
(declare-fun f (Int) Int)
(assert (= (f (div 2 (- (- (- 5))))) 1))
(assert (= (f 0) 2))
(check-sat)
""", True),
})
# Negations of terms that are not zero are differences as well; only the
# negation of a positive numeral, (- 1) and the divisor (- 3), keeps the form
# -k of a negative numeral.
NONZERO_NEGATION_INPUTS = {
    "negated_remainder": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(assert (= (f (- (mod 7 3))) 1))
(assert (= (f (- 1)) 2))
(check-sat)
""",
    "negated_quotient_by_a_negative": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(assert (= (f (- (div 7 (- 3)))) 1))
(assert (= (f 2) 2))
(check-sat)
""",
    "rem_by_a_negative": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(assert (= (f (rem 7 (- 3))) 1))
(assert (= (f (- 1)) 2))
(check-sat)
""",
    "negated_variable": """\
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (= (f (- x)) 1))
(assert (= (f 0) 2))
(assert (= x 0))
(check-sat)
""",
}


# The message of the tests that pin grind's defect (also used by
# test_proof_to_lean_array), for whoever moves lean/lean-toolchain.
_NEGATED_ZERO_ACCEPTED = (
    "Lean accepted a certificate with an Int negation of zero rendered as -t: the toolchain's grind no longer "
    "has the defect that proof_to_lean._negation, _negative_quotient, and _INT_MAP_NEGATION work around. Remove "
    "the test_negated_zero_literals_fail_in_the_kernel tests (see 'Int negations rendered as differences' in "
    "doc/lean-proof-plan.md).")


def _cnf_nodes(graph):
    return [node for node in range(len(graph.nodes))
            if graph.decl(node).name == "th-lemma" and graph.decl(node).parameters == ("cnf",)]


def _lemma_text(text, node):
    return text.split("\nprivate theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]


# Negations of Int terms that are zero whatever x0 is: Lean's simplifier
# evaluates each argument to the literal 0 (see proof_to_lean._negation).
ZERO_NEGATIONS = ("(- 0)", "(- (- 0))", "(- (* 0 x0))", "(- (- 2 2))", "(- (mod 4 2))", "(- (div 1 3))",
                  "(abs (- 0))", "(rem 4 (- 2))")
# Int terms Lean's simplifier evaluates to the literal -0 where the input
# negates no constant zero: quotients by a negative numeral, which it
# rewrites to negated quotients (see proof_to_lean._negative_quotient),
# and negations of a remainder by 1 and of an ite it decides.
SIMPLIFIER_ZEROS = ("(div 2 (- 5))", "(div (* 0 x0) (- 3))", "(- (mod x0 1))", "(rem x1 (- 1))",
                    "(- (ite true 0 1))", "(- (ite (<= 0 1) 0 1))", "(abs (div 1 (- 3)))", "(div (mod x1 1) (- 2))")


def random_instance(seed, variables=4, constraints=10, with_sort=False, depth=2, ite=False, zeros=False):
    """A random QF_UFLIA instance, or None when it is satisfiable.

    Int variables, a unary and a binary Int function, a predicate over Int,
    with_sort an uninterpreted sort with constants, functions in both
    directions, and a predicate over it, and with ite Int ite terms whose
    conditions are linear atoms (branches may coincide). With zeros half of
    the numerals are negations of zero: ZERO_NEGATIONS, or the terms zeros
    lists.
    """
    rng = random.Random(seed)
    names = ["x%d" % i for i in range(variables)]
    lines = ["(set-logic QF_UFLIA)"]
    if with_sort:
        lines += ["(declare-sort U 0)", "(declare-fun a () U)", "(declare-fun b () U)",
                  "(declare-fun h (Int) U)", "(declare-fun g (U) Int)", "(declare-fun p (U) Bool)"]
    lines += ["(declare-fun %s () Int)" % n for n in names]
    lines += ["(declare-fun f (Int) Int)", "(declare-fun k (Int Int) Int)", "(declare-fun q (Int) Bool)"]

    def numeral():
        if zeros and rng.random() < 0.5:
            return rng.choice(ZERO_NEGATIONS if zeros is True else zeros)
        return str(rng.choice([0, 1, 2, 3, -1]))

    def term(d=depth):
        choice = rng.random()
        if d == 0 or choice < 0.3:
            return rng.choice(names)
        if choice < 0.45:
            return numeral()
        if choice < 0.6:
            return "(f %s)" % term(d - 1)
        if choice < 0.7:
            return "(k %s %s)" % (term(d - 1), term(d - 1))
        if choice < 0.8 and with_sort:
            return "(g %s)" % uterm(d - 1)
        if choice < 0.85 and ite:
            return "(ite (%s %s %s) %s %s)" % (rng.choice(["<=", "<", "="]), term(d - 1), numeral(),
                                                term(d - 1), term(d - 1))
        if choice < 0.9:
            return "(+ %s %s)" % (term(d - 1), term(d - 1))
        return "(- %s (* %s %s))" % (term(d - 1), rng.choice(["2", "3"]), term(d - 1))

    def uterm(d=depth):
        if d == 0 or rng.random() < 0.5:
            return rng.choice(["a", "b"])
        return "(h %s)" % term(d - 1)

    def atom():
        choice = rng.random()
        if choice < 0.5:
            return "(%s %s %s)" % (rng.choice(["<=", "<", "=", ">="]), term(), term())
        if choice < 0.7:
            return "(q %s)" % term()
        if with_sort and choice < 0.85:
            return rng.choice(["(p %s)" % uterm(), "(= %s %s)" % (uterm(), uterm())])
        return "(= %s %s)" % (term(), term())

    def formula():
        choice = rng.random()
        if choice < 0.6:
            return atom()
        if choice < 0.8:
            return "(or %s %s)" % (atom(), atom())
        if choice < 0.9:
            return "(not %s)" % atom()
        return "(=> %s %s)" % (atom(), atom())

    lines += ["(assert %s)" % formula() for _ in range(constraints)]
    lines.append("(check-sat)")
    source = "\n".join(lines) + "\n"
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    solver.add(z3.parse_smt2_string(source, ctx=context))
    return source if solver.check() == z3.unsat else None


def _hints(certificate):
    return {certificate["declarations"][certificate["nodes"][node]["declaration"]]["parameters"][0]
            for node in _th_lemma_nodes(certificate)}


class TestIntegerMixedValidation(unittest.TestCase):
    """Certificate validation and Lean text generation, without running Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")
        cls.source = UFLIA_INPUTS["uflia_sort_to_int"]
        cls.certificate = proof_certificate.export_clause_log_certificate(cls.source)

    def test_generated_lean_carries_the_int_valuation_and_the_interpretation(self):
        self.assertEqual(self.certificate["fragment"], "qf_uflia")
        text = proof_to_lean.reconstruct(self.source, self.certificate)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UFLIA_BINDERS, text)
        self.assertIn("(_vars : Nat -> Int)", proof_to_lean._UFLIA_BINDERS)
        self.assertIn(" (_m : Interpretation)", proof_to_lean._UFLIA_BINDERS)
        self.assertIn("\n  int : Int -> U\n  ifuns : Nat -> List U -> Int\n", text)
        self.assertIn('-- Element 0: "a"', text)
        self.assertIn('-- Int function 0: "g"', text)
        self.assertIn('-- Uninterpreted sort "U" is the type _m.U', text)
        self.assertIn("-- Int variables are encoded as Int", text)
        self.assertIn("Int arguments of functions and predicates are injected into _m.U by _m.int;"
                      " functions with an Int result are the family _m.ifuns", text)
        self.assertIn(" : _m.U := _m.elems 0", text)
        self.assertIn(" : Int := _m.ifuns 0 [(term_", text)
        self.assertIn("((1 : Int))", text)
        self.assertNotIn("Rat", text)
        self.assertNotIn("real", text)
        self.assertNotIn(":= _m.funs ", text)  # h is declared but applied nowhere in this input
        self.assertIn("private theorem th_lemma_", text)
        self.assertIn("  first | omega | grind (splits := 64)", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)
        graph = proof_to_lean._validate_graph(self.source, self.certificate)
        self.assertEqual(graph.sorts, ("U",))
        self.assertTrue(graph.arithmetic)
        self.assertTrue(graph.uninterpreted)
        self.assertEqual(graph.numeric, "Int")
        self.assertEqual(graph.number_type, "Int")
        self.assertEqual(graph.fragment, "qf_uflia")
        self.assertEqual(graph.valuation, proof_to_lean._UFLIA_ARGUMENTS)
        hints = set()
        for node in _th_lemma_nodes(self.certificate):
            hints.add(graph.decl(node).parameters[0])
            proof_to_lean._check_th_lemma(graph, node)
            self.assertTrue(proof_to_lean._reachable(graph, graph.conclusion(node))[1])
        self.assertEqual(hints, {"farkas", "euf"})

    def test_int_arguments_are_injected_and_predicates_range_over_int(self):
        source = UFLIA_INPUTS["uflia_int_to_sort"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn('-- Function 0: "h"', text)
        self.assertIn('-- Predicate 0: "p"', text)
        self.assertIn(" : _m.U := _m.funs 0 [(_m.int (term_", text)
        self.assertIn(" : Prop := _m.preds 0 [(term_", text)
        self.assertNotIn("_m.ifuns 0", text.split("namespace", 1)[1])
        self.assertIn("implied-eq", _hints(certificate))
        source = UFLIA_INPUTS["uflia_bool_predicate"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("No uninterpreted sort", text)
        self.assertIn("(_m.bool (formula_", text)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(graph.sorts, ())
        self.assertEqual(graph.fragment, "qf_uflia")

    def test_integer_steps_through_applications_are_checked_before_lean(self):
        # A gcd conflict over the opaque atom f(x) is a cut without
        # coefficients; a tightened strict bound on f(x) is an integer
        # constraint on that atom; both pass the shape checks.
        source = UFLIA_INPUTS["uflia_gcd_application"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertIn("cut", _hints(certificate))
        graph = proof_to_lean._validate_graph(source, certificate)
        cuts = 0
        for node in _th_lemma_nodes(certificate):
            proof_to_lean._check_th_lemma(graph, node)
            if graph.decl(node).parameters[0] != "cut":
                continue
            cuts += 1
            self.assertEqual(tuple(graph.decl(node).parameters), ("cut",))
            application = next(arg for literal in graph.clause(graph.conclusion(node))
                               for arg in proof_to_lean._reachable(graph, literal)[0]
                               if graph.kind(arg) == z3.Z3_OP_UNINTERPRETED and graph.arguments(arg))
            self.assertTrue(graph.is_arith(application))
        self.assertEqual(cuts, 1)
        # Relabelling the cut as a Farkas step with one unit coefficient per
        # clause literal is rejected: 2 f(x) - 2y - 1 = 0 has rational
        # solutions. (Without coefficients it would be an Int farkas resting
        # on a cut, proved by Lean alone like the cut itself.)
        cut = next(node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters[0] == "cut")
        literals = len(list(graph.clause(graph.conclusion(cut))))
        tampered = copy.deepcopy(certificate)
        tampered["declarations"][certificate["nodes"][cut]["declaration"]]["parameters"] = ["farkas"] + ["1"] * literals
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not refute"):
            proof_to_lean.reconstruct(source, tampered)
        source = UFLIA_INPUTS["uflia_tightened_application"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        strict = next(node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_LT)
        relation, terms, constant = proof_to_lean._atom_constraint(graph, strict)
        self.assertEqual(relation, "<=")
        self.assertEqual(constant, -2)  # f(x) < 3 is f(x) - 2 <= 0 over Int
        (atom, coefficient), = terms.items()
        self.assertEqual(coefficient, 1)
        self.assertEqual(graph.decl(atom).name, "f")
        for node in _th_lemma_nodes(certificate):
            proof_to_lean._check_th_lemma(graph, node)

    def test_equal_linear_forms_of_int_arguments_are_stated_for_the_theory_tactic(self):
        source = UFLIA_INPUTS["uflia_normalized_arguments"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("have _r", text)
        # (In a cnf lemma's fallback too, after a structural attempt.)
        helper = next(line for line in text.splitlines() if line.lstrip().startswith("have _r"))
        self.assertRegex(helper, r" := by unfold [\w ]+; first \| omega \| grind \(splits := 64\)$")
        graph = proof_to_lean._validate_graph(source, certificate)
        ites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_ITE]
        self.assertEqual(ites, [])
        source = UFLIA_INPUTS["uflia_ite_argument"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        ites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_ITE and graph.is_arith(node)]
        self.assertEqual(len(ites), 2)
        # (ite (> x 0) x (- x)) and the rewriter's (ite (<= x 0) (* -1 x) x):
        # the strict condition is tightened over Int, so the key canonicalizes
        # the complement rather than the strict relation.
        self.assertEqual(len({proof_to_lean._real_argument_key(graph, node) for node in ites}), 1)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("(@ite Int ", text)
        self.assertRegex(text, r"have _r%d_%d : \(term_%d .* = \(term_%d .* := by unfold [^;]*; first \| omega \| grind"
                         % (tuple(ites) * 2))

    def test_argument_equalities_are_stated_over_folded_definitions(self):
        # f's arguments a6 and b3 are rewritten into the rewriter's normal
        # form, and the rewrite step states each argument equal to its
        # normal form: over the two terms' definitions, proved after
        # unfolding them and unfolded in place. Written out, the a6 equality
        # was 106 KB of text, and its theory tactic ran out of heartbeats.
        # The equalities of the nested steps come first, one level each
        # (test_proof_to_lean_arith checks the levels in detail).
        source = modular_chains_instance(6, function=True)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        lines = text.splitlines()
        facts = [index for index, line in enumerate(lines) if line.lstrip().startswith("have _r")]
        # How many arguments the rewriter normalizes is Z3's choice (two
        # today); the shape below is what every one of them must have.
        self.assertGreaterEqual(len(facts), 1)
        top = 0
        for index in facts:
            fact = re.fullmatch(r" *have _r(\d+)_(\d+) : \(term_(\d+) _atoms _vars _m\) = \(term_(\d+) _atoms _vars _m\)"
                                r" := by unfold ([\w ]+); first \| omega \| grind \(splits := 64\)", lines[index])
            self.assertIsNotNone(fact, lines[index][:300])
            first, second = int(fact.group(1)), int(fact.group(2))
            self.assertEqual((first, second), (int(fact.group(3)), int(fact.group(4))))
            self.assertEqual(graph.kind(first), z3.Z3_OP_ITE)
            self.assertEqual(fact.group(5).split()[:1], ["term_%d" % max(first, second)])
            unfolded = [int(name.split("_")[1]) for name in fact.group(5).split()]
            self.assertEqual({node for node in unfolded if graph.kind(node) == z3.Z3_OP_ITE}, {first, second})
            outer = re.search(r"^ *unfold term_%d [\w ]+ at _r%d_%d$" % (max(first, second), first, second), text, re.M)
            top += bool(outer)
            self.assertTrue(outer or re.search(r"^ *clear .*\b_r%d_%d\b" % (first, second), text, re.M))
        self.assertGreaterEqual(top, 1)
        self.assertLess(max(len(line) for line in lines), 20000)

    def test_same_branch_ite_gates_are_proved_by_cases(self):
        source = UFLIA_INPUTS["uflia_same_branch_ite"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        gates = [graph.conclusion(node) for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_DEF_AXIOM]
        # Both guarded gates and the bare equality (ite c y y) = y.
        units = [gate for gate in gates if graph.kind(gate) == z3.Z3_OP_EQ]
        self.assertEqual(len(units), 1)
        ite = next(arg for arg in graph.arguments(units[0]) if graph.kind(arg) == z3.Z3_OP_ITE)
        _, then_branch, else_branch = graph.arguments(ite)
        self.assertEqual(then_branch, else_branch)
        self.assertGreaterEqual(len([gate for gate in gates if graph.kind(gate) == z3.Z3_OP_OR]), 2)
        text = proof_to_lean.reconstruct(source, certificate)
        lemmas = [block for block in text.split("private theorem def_axiom_")[1:]
                  if "(ite_eq_left _hc)" in block and "(ite_eq_right _hnc)" in block]
        self.assertEqual(len(lemmas), 1, "the unit gate splits on the condition with both branch lemmas")
        self.assertIn("Decidable.byCases", lemmas[0])
        # A def-axiom equating the ite to another term, (= (ite c y y) x), is
        # no gate: rejected before Lean even though every def-axiom is checked
        # independently of the refutation.
        tampered = copy.deepcopy(certificate)
        x_decl = next(index for index, decl in enumerate(certificate["declarations"])
                      if decl["kind"] == z3.Z3_OP_UNINTERPRETED and decl["name"] == "x")
        x_node = next(index for index, node in enumerate(certificate["nodes"]) if node["declaration"] == x_decl)
        def_axiom = next(index for index, decl in enumerate(certificate["declarations"]) if decl["name"] == "def-axiom")
        tampered["nodes"].append({"declaration": certificate["nodes"][units[0]]["declaration"],
                                  "arguments": [ite, x_node]})
        tampered["nodes"].append({"declaration": def_axiom, "arguments": [len(tampered["nodes"]) - 1]})
        tampered["rule_counts"]["def-axiom"] += 1
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
            proof_to_lean.reconstruct(source, tampered)

    def test_cnf_bridges_are_proved_by_propagation_over_opaque_atoms(self):
        # Each cnf lemma states the clause of the negated assertion and the
        # assumed gate clause's literals. Its first proof unfolds nothing
        # (the gates are named by their definitions, every theory atom stays
        # a folded formula_N), bridges the two orientations of an equality
        # by an Iff the theory tactic proves, and refutes the negated clause
        # by gate propagation under Classical.byContradiction, as a tactic
        # script without a case split; the unfolded grind proof is the
        # second alternative of `first`.
        source = UFLIA_INPUTS["uflia_root_ite_gates"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = _cnf_nodes(graph)
        self.assertGreaterEqual(len(cnf), 6)
        text = proof_to_lean.reconstruct(source, certificate)
        bridged = set()
        for node in cnf:
            lemma = _lemma_text(text, node)
            head, _, attempts = lemma.partition("\n  first\n")
            self.assertNotIn("unfold", head)
            self.assertEqual(attempts.count("\n    | ("), 1)
            structural, fallback = attempts.split("\n    | (")
            self.assertRegex(structural, r"refine Classical\.byContradiction \?_\n"
                                         r"       refine \(fun \(_f\d+ : \(Not \(formula_\d+ _atoms")
            self.assertNotIn("let _s", structural)
            self.assertNotIn("Or.elim", structural)
            self.assertNotIn("Classical.em", structural)
            self.assertNotIn("Decidable", structural)
            # The facts: the binders of one function and, in their order, its arguments (_stated_facts).
            binders = re.findall(r"\n {12}\(_f\d+ : ([^\n]*)\)(?=\n)", structural)
            proofs = re.findall(r"\n {10}\(((?:by|eq_comm|leaf_bridge_\d+ )[^\n]*)", structural)
            self.assertEqual(len(binders), len(proofs))
            self.assertNotRegex(structural, r"have _f\d+ : [^\n]* := by")
            # A bridge is proved once, by the theorem the lemmas apply
            # (proof_to_lean._bridge_proof): its proof is the theorem's.
            shared = dict(re.findall(r"\nprivate theorem (leaf_bridge_\d+) [^\n]*\n    : [^\n]*? := ([^\n]*)", text))
            proofs = [shared[proof.split()[0]] + ")" if proof.startswith("leaf_bridge_") else proof
                      for proof in proofs]
            for statement, proof in zip(binders, proofs):
                match = re.fullmatch(r"\(Iff \(formula_(\d+) [^)]*\) \(formula_(\d+) [^)]*\)\)", statement)
                if match is None or re.fullmatch(
                        r"by first \| \(\(unfold [^;]*; first \| omega \| grind \(splits := 64\)\); done\) \| fail\)",
                        proof) is None:
                    continue
                first, second = int(match.group(1)), int(match.group(2))
                self.assertNotEqual(first, second)
                self.assertEqual(proof_to_lean._leaf_key(graph, first), proof_to_lean._leaf_key(graph, second))
                self.assertEqual([graph.kind(first), graph.kind(second)], [z3.Z3_OP_EQ, z3.Z3_OP_EQ])
                bridged.add((first, second))
            self.assertTrue(fallback.startswith("unfold "), fallback)
            self.assertTrue(fallback.endswith("\n       first | omega | grind (splits := 64))"), fallback)
            # The fallback unfolds everything reachable from the clause, once.
            rest = fallback.split("\n", 1)[0].split()[1:]
            self.assertEqual(rest, proof_to_lean._definition_names(graph, proof_to_lean._reachable(
                graph, graph.conclusion(node))[0]))
        self.assertTrue(bridged)
        # The clause-log literal (= 1 (cnt 0)) against the assertion's (= (cnt 0) 1).
        self.assertTrue(any(graph.kind(graph.arguments(first)[0]) == z3.Z3_OP_ANUM for first, _ in bridged)
                        or any(graph.kind(graph.arguments(second)[0]) == z3.Z3_OP_ANUM for _, second in bridged))

    def test_fragment_consistency(self):
        for fragment, message in [("qf_uf", "qf_uf certificates cannot contain arithmetic"),
                                  ("propositional", "propositional certificates cannot contain arithmetic"),
                                  ("qf_lia", "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"),
                                  ("qf_lra", "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"),
                                  ("qf_uflra", "only qf_lia and qf_uflia certificates contain Int")]:
            certificate = copy.deepcopy(self.certificate)
            certificate["fragment"] = fragment
            with self.subTest(fragment=fragment):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(self.source, certificate)
        # A QF_UFLRA certificate relabeled qf_uflia contains Real, a QF_LIA one
        # declares no uninterpreted symbol, a QF_UF one has no arithmetic.
        from test_proof_to_lean_uflra import UFLRA_INPUTS
        source = UFLRA_INPUTS["uflra_sort_to_real"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        certificate["fragment"] = "qf_uflia"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "only qf_lia and qf_uflia certificates contain Int"):
            proof_to_lean.reconstruct(source, certificate)
        from test_proof_to_lean_lia import LIA_INPUTS
        source = LIA_INPUTS["lia_gcd"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        certificate["fragment"] = "qf_uflia"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"):
            proof_to_lean.reconstruct(source, certificate)
        from test_proof_to_lean_uf import UF_INPUTS
        source = UF_INPUTS["uf_congruence"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        certificate["fragment"] = "qf_uflia"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "qf_uflia certificates must contain arithmetic"):
            proof_to_lean.reconstruct(source, certificate)
        # The Real twin of the input is another fragment (the certificate's
        # source copy is compared first; the twin's fragment is checked when
        # the copy is made to match).
        twin = self.source.replace(" Int)", " Real)").replace(" 1)", " 1.0)").replace("QF_UFLIA", "QF_UFLRA")
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "does not match the original input"):
            proof_to_lean.reconstruct(twin, self.certificate)
        certificate = copy.deepcopy(self.certificate)
        certificate["source_smt2"] = twin
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "in fragment qf_uflra, not qf_uflia"):
            proof_to_lean.reconstruct(twin, certificate)

    def test_malformed_mixed_declarations_are_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        for declaration in certificate["declarations"]:
            if declaration["name"] == "g":
                declaration["range"] = "Real"  # g returns Int, not Real: its applications no longer fit
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort|cannot mix Int and Real"):
            proof_to_lean.reconstruct(self.source, certificate)
        # A Real declaration next to Int ones, even one the proof does not use.
        certificate = copy.deepcopy(self.certificate)
        certificate["declarations"].append({"kind": z3.Z3_OP_UNINTERPRETED, "name": "r", "domain": [],
                                            "range": "Real", "parameters": []})
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "cannot mix Int and Real"):
            proof_to_lean.reconstruct(self.source, certificate)
        certificate = copy.deepcopy(self.certificate)
        for declaration in certificate["declarations"]:
            if declaration["name"] == "g":
                declaration["domain"] = ["Int"]  # g takes the sort, not Int
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(self.source, certificate)
        certificate = copy.deepcopy(self.certificate)
        for declaration in certificate["declarations"]:
            if declaration["kind"] == z3.Z3_OP_ANUM and declaration["name"] == "1":
                declaration["name"] = "1/2"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid Int numeral declaration"):
            proof_to_lean.reconstruct(self.source, certificate)
        for domain, range_name, message in [
            (["Proof"], "Int", "unsupported arithmetic function declaration"),
            (["BitVec"], "Int", "invalid native declaration"),
            (["Int", "Proof"], "U", "unsupported uninterpreted-sort declaration"),
            (["Int"], "Proof", "invalid native declaration|unsupported"),
        ]:
            with self.subTest(domain=domain, range=range_name):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean._declaration({"kind": z3.Z3_OP_UNINTERPRETED, "name": "w", "domain": domain,
                                                "range": range_name, "parameters": []}, ("U",))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unsupported arithmetic declaration"):
            proof_to_lean._declaration({"kind": z3.Z3_OP_DIV, "name": "/", "domain": ["Int", "Int"],
                                        "range": "Int", "parameters": []}, ())
        # An Int-valued function over the sort, Bool, and Int is a valid declaration.
        decl = proof_to_lean._declaration({"kind": z3.Z3_OP_UNINTERPRETED, "name": "w", "domain": ["U", "Bool", "Int"],
                                           "range": "Int", "parameters": []}, ("U",))
        self.assertEqual(decl.domain, ("U", "Bool", "Int"))

    def test_legacy_core_exports_the_fragment(self):
        # The legacy proof object certifies the fragment too (since
        # 2026-10-16): the sort name and the Int declarations are kept, and
        # the th-lemma hints are the Real ones plus bare arith steps.
        certificate = proof_certificate.export_certificate(self.source)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        self.assertEqual(certificate["source_smt2"], self.source)
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "Int", "U", "Proof"})
        self.assertLessEqual(_hints(certificate), {"farkas", "bound", "implied-eq", "triangle-eq", "arith"})
        self.assertIn("monotonicity", certificate["rule_counts"])
        self.assertIn("th_lemma", proof_to_lean.reconstruct(self.source, certificate))

    def test_int_negations_are_rendered_as_differences(self):
        """An Int negation is 0 - t, of a positive numeral -k; a div by a negative constant d is 0 - t / (0 - d)."""
        zero = r"\(\(0 : Int\)\)"
        operand = r"\(term_\d+ _atoms _vars _m\)"
        difference = re.compile(r"^(?:noncomputable )?def term_\d+ .* : Int := \(%s - %s\)$" % (zero, operand), re.M)
        remainder = re.compile(r"^def term_\d+ .* : Int := \(%s - \(%s %% %s\)\)$" % (zero, operand, operand), re.M)
        negation = re.compile(r"^def term_\d+ .* : Int := \(-%s\)$" % operand, re.M)
        quotient = re.compile(
            r"^(?:noncomputable )?def (term_\d+) .* : Int := \(%s - \((%s) / \(%s - (%s)\)\)\)\n"
            r"theorem \1_quotient .* : \(\1 _atoms _vars _m\) = \(\2 / \3\) := _div_neg _ _$" % (
                zero, operand, zero, operand), re.M)

        def facts(source, core):
            if core == "legacy":
                certificate = proof_certificate.export_certificate(source, None)
            else:
                certificate = proof_certificate.export_clause_log_certificate(source)
            graph = proof_to_lean._validate_graph(source, certificate)
            nodes = [node for node in range(len(graph.nodes)) if graph.is_term(node)]
            # The unary minus nodes by whether they negate a positive numeral.
            numerals = [graph.kind(graph.arguments(node)[0]) == z3.Z3_OP_ANUM
                        and int(graph.decl(graph.arguments(node)[0]).name) > 0
                        for node in nodes if graph.kind(node) == z3.Z3_OP_UMINUS]
            negative = [graph.kind(node) for node in nodes if graph.kind(node) in (z3.Z3_OP_IDIV, z3.Z3_OP_REM)
                        and proof_to_lean._integer_divisor(graph, node) < 0]
            text = proof_to_lean.reconstruct(source, certificate)
            return (numerals, negative, len(difference.findall(text)), len(remainder.findall(text)),
                    len(negation.findall(text)), len(quotient.findall(text)), text)

        sources = {name: source for name, (source, _) in ZERO_NEGATION_INPUTS.items()}
        sources.update(NONZERO_NEGATION_INPUTS)
        quotients = set()
        for core in ("clause-log", "legacy"):
            for name, source in sources.items():
                with self.subTest(name=name, core=core):
                    numerals, negative, differences, remainders, negations, theorems, text = facts(source, core)
                    self.assertEqual((differences, negations), (numerals.count(False), numerals.count(True)))
                    self.assertEqual((remainders, theorems),
                                     (negative.count(z3.Z3_OP_REM), negative.count(z3.Z3_OP_IDIV)))
                    self.assertGreaterEqual(differences + remainders + theorems, 1)
                    self.assertNotIn("(-((0 : Int)))", text)
                    # The identity of the quotients is stated where one is rendered.
                    self.assertEqual("private theorem _div_neg (t d : Int) : ((0 : Int)) - t / (((0 : Int)) - d) "
                                     "= t / d := by" in text, theorems > 0)
                    self.assertEqual("-- Int div by a negative constant d is written 0 - t / (0 - d)" in text,
                                     theorems > 0)
                    self.assertEqual("_quotient" in text, theorems > 0)
                    if theorems:
                        quotients.add(name)
                    if "abs" in name:
                        # The negative branch of abs negates its argument.
                        self.assertRegex(text, r"\(@ite Int \(\(term_(\d+) _atoms _vars _m\) >= \(\(0 : Int\)\)\) "
                                               r"\(Classical.propDecidable _\) \(term_\1 _atoms _vars _m\) "
                                               r"\(\(\(0 : Int\)\) - \(term_\1 _atoms _vars _m\)\)\)")
        self.assertEqual(quotients, {
            "negated_zero_quotient_by_a_negative", "zero_quotient_by_a_negative", "quotient_of_zero_by_a_negative",
            "quotient_of_a_zero_product_by_a_negative", "abs_of_a_zero_quotient_by_a_negative",
            "quotient_of_a_remainder_by_one", "negated_quotient_by_a_negative",
            "zero_quotient_by_a_negative_product", "zero_quotient_by_a_thrice_negated_numeral"})
        # A div by a positive numeral keeps Lean's operator.
        plain = UFLIA_INPUTS["uflia_div_mod"]
        plain_text = proof_to_lean.reconstruct(plain, proof_certificate.export_clause_log_certificate(plain))
        self.assertIn(" / ", plain_text)
        self.assertNotIn("_quotient", plain_text)
        self.assertNotIn("_div_neg", plain_text)
        # Rat has no such defect: a Real negation of zero keeps its form.
        real = """\
(set-logic QF_UFLRA)
(declare-fun f (Real) Real)
(assert (= (f (- 0.0)) 1.0))
(assert (= (f 0.0) 2.0))
(check-sat)
"""
        real_text = proof_to_lean.reconstruct(real, proof_certificate.export_clause_log_certificate(real))
        self.assertRegex(real_text, r": Rat := \(-\(term_\d+ _atoms _vars _m\)\)")
        self.assertNotIn("((0 : Rat)) - ", real_text)


class TestIntegerMixedInProcess(unittest.TestCase):
    """Checks that need neither the z3 executable nor Lean (only the Python bindings)."""

    def test_applications_are_opaque_integer_atoms_of_the_replay(self):
        context = z3.Context()
        f = z3.Function("f", z3.IntSort(context), z3.IntSort(context))
        q = z3.Function("q", z3.IntSort(context), z3.BoolSort(context))
        x = z3.Int("x", context)
        # A strict bound on an application is tightened like one on a variable.
        relation, terms, constant = proof_clause_log._constraint(f(x) < 3)
        self.assertEqual((relation, constant), ("<=", -2))
        self.assertEqual(list(terms.values()), [1])
        self.assertEqual(list(terms), [f(x).get_id()])
        relation, terms, constant = proof_clause_log._constraint(z3.Not(2 * f(x) <= x + 1))
        self.assertEqual((relation, constant), ("<=", 2))  # x + 2 - 2 f(x) <= 0
        self.assertEqual(sorted(terms.values()), [-2, 1])
        # The normalizer tells (q 1) from (q 2) and keys the complement of an
        # Int atom over an application as its tightened form.
        normalizer = proof_clause_log._Normalizer()
        self.assertNotEqual(normalizer.key(q(z3.IntVal(1, context))), normalizer.key(q(z3.IntVal(2, context))))
        self.assertEqual(normalizer.key(z3.Not(f(x) <= 4)), normalizer.key(f(x) >= 5))
        self.assertEqual(normalizer.key(f(x) < 5), normalizer.key(f(x) <= 4))

    def test_random_instances_are_integer_mixed_input(self):
        seeds = [seed for seed in range(40) if random_instance(seed) is not None]
        self.assertTrue(seeds)
        source = random_instance(seeds[0])
        _, fragment = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
        self.assertEqual(fragment, "qf_uflia")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, r"\(qf_uflia\)"):
            proof_certificate.parse_assertions(source, z3.Context())


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestIntegerMixedLeanIntegration(unittest.TestCase):
    """End-to-end: z3 clause log, certificate, Lean reconstruction, kernel check."""

    def test_incremental_input_with_an_assumption_is_certified_per_query(self):
        # z3test unsatcore.smt2: check-sat with the assumption literal
        # (not bf19), then a plain check-sat; both snapshots are unsat and the
        # first theorem states the assumption as one more hypothesis.
        from test_proof_to_lean import INCREMENTAL_INPUTS
        source, _ = INCREMENTAL_INPUTS["unsatcore"]
        sizes = {}
        for query in (0, 1):
            with self.subTest(query=query):
                certificate, text = self.check(source, query=query)
                self.assertEqual(certificate["query"], query)
                sizes[query] = len(certificate["assertions"])
                self.assertEqual("Certified query" in text, True)
        self.assertEqual(sizes, {0: 14, 1: 13})

    def check(self, source, core="clause-log", query=None):
        if core == "clause-log":
            certificate = proof_certificate.export_clause_log_certificate(source, query=query)
        else:
            certificate = proof_certificate.export_certificate(source, query)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        text, report = lean_test_support.check(self, source, certificate)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertIn(proof_to_lean._UFLIA_BINDERS, statement)
        self.assertNotIn("Rat", text)
        if core == "clause-log":
            self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        else:
            # A legacy refutation by congruence and resolution alone
            # needs no axiom; otherwise the standard ones.
            self.assertTrue(".unsat' depends on axioms: " + _STANDARD_AXIOMS in report
                            or ".unsat' does not depend on any axioms" in report, report)
        return certificate, text

    def test_documented_inputs_verify_under_the_standard_axioms(self):
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for source in UFLIA_INPUTS.values())
        hints = set()
        for name, source in UFLIA_INPUTS.items():
            with self.subTest(name=name):
                certificate, text = self.check(source)
                hints |= _hints(certificate)
                if name == "uflia_normalized_arguments":
                    self.assertIn("have _r", text)
                if name == "uflia_all_hints":
                    self.assertEqual(_hints(certificate), {"cut", "euf", "farkas", "implied-eq", "bound"})
                if name == "uflia_same_branch_ite":
                    self.assertIn("def-axiom", certificate["rule_counts"])
                if name == "uflia_div_mod":
                    self.assertEqual(_hints(certificate), {"arith", "euf"})
                    self.assertIn(" / ", text)
                    self.assertIn(" % ", text)
                if name == "uflia_root_ite_gates":
                    # Every cnf bridge is proved by propagation over the
                    # opaque atoms (and checked by Lean above).
                    graph = proof_to_lean._validate_graph(source, certificate)
                    cnf = _cnf_nodes(graph)
                    self.assertGreaterEqual(len(cnf), 6)
                    self.assertEqual(text.count("refine Classical.byContradiction ?_\n"), len(cnf))
        # Every hint kind of the slice, plus the exporter's own cnf bridge.
        self.assertEqual(hints, {"cut", "euf", "farkas", "implied-eq", "bound", "cnf", "arith"})

    def test_nested_ite_arguments_verify_through_folded_equalities(self):
        # About 5 s at 1.2 GB; with f's arguments' equalities to their
        # normal forms written out (106 KB for a6), their theory tactic ran
        # out of heartbeats (see _real_argument_helpers).
        _, text = self.check(modular_chains_instance(6, function=True))
        self.assertIn(" at _r", text)

    def test_cnf_bridges_fall_through_to_the_unfolded_proof(self):
        # With the structural term replaced by one Lean rejects (a proof of
        # False from the hypothesis itself), `first` takes the unfolded
        # grind alternative, which proves every cnf lemma of the input on
        # its own: a propagation proof that does not check costs nothing
        # but time, and the fallback text is exercised.
        source = UFLIA_INPUTS["uflia_root_ite_gates"]
        original = proof_to_lean._PropositionalProver.refutation

        def bogus(self, structure, facts=()):
            lines = original(self, structure, facts)
            return None if lines is None else [
                "refine (fun (_h : %s) => ?_)" % proof_to_lean._render_structure(structure), "exact (_h : False)"]

        with patch.object(proof_to_lean._PropositionalProver, "refutation", bogus):
            certificate, text = self.check(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(text.count("refine Classical.byContradiction ?_\n       refine (fun (_h : "),
                         len(_cnf_nodes(graph)))

    # Seeds of random_instance whose unsat core has at least three assertions,
    # pinned so the checked inputs stay the same across Z3 versions: plain,
    # with an uninterpreted sort, and with ite terms. Seed 14 with ite terms
    # has an ite whose branches coincide inside a product and under a
    # function, the shape that produced the unit gate clause (ite c a a) = a
    # (6 of 38 random ite instances failed on it before it was handled).
    PLAIN_SEEDS = (8, 51, 76)
    SORT_SEEDS = (79, 120)
    ITE_SEEDS = (3, 7)
    SAME_BRANCH_SEED = 14

    def test_random_instances(self):
        for seeds, options in ((self.PLAIN_SEEDS, {}), (self.SORT_SEEDS, {"with_sort": True}),
                               (self.ITE_SEEDS, {"ite": True})):
            for seed in seeds:
                source = random_instance(seed, **options)
                with self.subTest(seed=seed, **options):
                    self.assertGreaterEqual(_unsat_core_size(source), 3, "re-pick seed %d" % seed)
                    certificate, _ = self.check(source)
                    self.assertIn("th-lemma", certificate["rule_counts"])
        source = random_instance(self.SAME_BRANCH_SEED, ite=True)
        self.assertIn("(ite (= x3 3) x2 x2)", source, "re-pick the same-branch seed")
        certificate, text = self.check(source)
        self.assertIn("def-axiom", certificate["rule_counts"])
        self.assertTrue(any("(ite_eq_left _hc)" in block and "(ite_eq_right _hnc)" in block
                            for block in text.split("private theorem def_axiom_")[1:]))

    # Seeds of test_proof_to_lean_lia.random_division_instance with a
    # function: div, mod, and abs atoms under and next to applications, with
    # bound and cut hints (seed 28 also an implied equality) next to the
    # arith axioms.
    DIVISION_SEEDS = (13, 28)

    def test_random_division_instances(self):
        from test_proof_to_lean_lia import random_division_instance
        hints = set()
        for seed in self.DIVISION_SEEDS:
            source = random_division_instance(seed, functions=True)
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
            with self.subTest(seed=seed):
                certificate, _ = self.check(source)
                hints |= _hints(certificate)
        self.assertLessEqual({"arith", "farkas", "bound", "cut", "euf"}, hints)

    # Seed of random_division_instance(variables=12, constraints=36,
    # functions=True) whose certificate (2,815 steps) has a Farkas lemma of 33
    # literals over 26 div, mod, abs, and application atoms, 14 of them mod
    # atoms. With the 28 mod bounds stated and reverted before the atoms were
    # generalized, omega took 27 s on that one lemma on an idle machine (48 s
    # for the file; over two minutes under load); the bounds are redundant for
    # a combination the reconstructor re-derived, and without them the lemma
    # takes about 2 s (22 s for the file). Found by a random stress run over seeds 70 to 89 at this size.
    # The test exports the untrimmed log: the trimmer crashed on division logs
    # until 2026-10-27, and the lemma is not in the trimmed core.
    WIDE_FARKAS_SEED = 75

    @lean_test_support.slow("a 12-variable, 36-constraint division instance, about 75 s")
    def test_wide_farkas_lemmas_over_mod_atoms_omit_the_redundant_bounds(self):
        from test_proof_to_lean_lia import random_division_instance, untrimmed_log
        source = random_division_instance(self.WIDE_FARKAS_SEED, variables=12, constraints=36, functions=True)
        self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % self.WIDE_FARKAS_SEED)
        with untrimmed_log():  # the lemmas of the full refutation
            certificate, text = self.check(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        # The generalized branch ends in its closing tactic. The unfolded
        # fallback after it opens with the folded ite gates when the lemma has
        # integral ones (stated, then reverted before the unfold), else with the unfold.
        fallback = r"\n       %s\)\n    \| \((unfold |have _g\d+_\d+ : )"
        widest, shapes = 0, set()
        for node, raw in enumerate(certificate["nodes"]):
            declaration = certificate["declarations"][raw["declaration"]]
            if declaration["name"] != "th-lemma" or declaration["parameters"][0] not in ("farkas", "bound", "cut"):
                continue
            atoms = proof_to_lean._opaque_int_atoms(graph, [graph.conclusion(node)])
            mods = [atom for atom in atoms if graph.kind(atom) == z3.Z3_OP_MOD]
            block = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            if not atoms:
                self.assertNotIn("generalize", block)
                continue
            literals = len(list(graph.clause(graph.conclusion(node))))
            with self.subTest(node=node, hint=declaration["parameters"][0], literals=literals, atoms=len(atoms)):
                self.assertEqual(block.count("generalize "), len(atoms))
                if len(declaration["parameters"]) > 1:
                    # farkas and bound with coefficients: the combination was
                    # re-derived over the atoms, so no bounds and omega.
                    self.assertNotIn("have _m", block)
                    self.assertRegex(block, fallback % "omega")
                    widest = max(widest, len(mods))
                    shapes.add(declaration["parameters"][0])
                else:
                    # cut (and a coefficient-free Int farkas or bound): shape-checked
                    # only, so the bounds Z3 omitted stay, and grind with two million heartbeats.
                    self.assertEqual(block.count("have _m"), 2 * len(mods))
                    self.assertRegex(block, fallback % re.escape("grind (splits := 64)"))
                    self.assertIn("set_option maxHeartbeats 2000000 in\nprivate theorem th_lemma_%d " % node, text)
                    shapes.add(declaration["parameters"][0])
        self.assertGreaterEqual(widest, 14)
        self.assertEqual(shapes, {"farkas", "bound", "cut"})

    def test_wide_rewrites_over_applications_take_the_normalized_path(self):
        # A rewrite over more than _NORMALIZED_REWRITE_ATOMS atoms is proved
        # atom by atom and then propositionally over the atoms' names; the
        # linear forms may range over opaque terms without a formula inside,
        # keyed by node, here (f x) in every atom. grind on the whole
        # equivalence split exponentially on such a rewrite (an Iff between
        # two disjunctions of 20 Int equalities over applications, differing
        # in flattening, order, and orientation, in z3test's QF_UFLIA
        # mathsat/Wisa/xs-05-11-2-5-3-2.smt2).
        from test_proof_to_lean_lia import wide_rewrite_instance
        source = wide_rewrite_instance(term="(f {0})", logic="QF_UFLIA", declarations=["(declare-fun f (Int) Int)"])
        certificate, text = self.check(source)
        self.assertIn("private theorem normalized_rewrite_", text)
        atoms = [line for line in text.splitlines() if line.startswith("  let _atom")]
        self.assertEqual(len(atoms), 18)
        self.assertTrue(all("(_m.ifuns 0 [(_m.int (_vars " in line for line in atoms), atoms[0])

    def test_equivalent_leaf_of_a_wide_conjunction_is_bridged_by_a_rewrite(self):
        # Z3 simplifies (f (* 0 y)) to (f 0) in the middle conjunct of a
        # thousand nested ands, so the assumed clause has one symbol fewer
        # than its source. Checking for equivalence only the conjuncts over
        # exactly the clause's symbols tied it by a cnf lemma over the whole
        # assertion, which no Lean tactic proved within its heartbeats (the
        # two applications share no linear leaf key); the leaf is still
        # checked for equivalence, so it is a rewrite on that conjunct.
        width = 1000
        body = "(<= x%d (+ x%d 1))" % (width - 1, width)
        for i in reversed(range(width - 1)):
            operand = "(= (f (* 0 y)) 1)" if i == width // 2 else "(<= x%d (+ x%d 1))" % (i, i + 1)
            body = "(and %s %s)" % (operand, body)
        source = ("(set-logic QF_UFLIA)(declare-fun f (Int) Int)(declare-const y Int)"
                  + "".join("(declare-const x%d Int)" % i for i in range(width + 1))
                  + "(assert %s)(assert (= (f 0) 2))" % body)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(_cnf_nodes(graph), [])
        self.assertTrue(any(graph.decl(node).name == "rewrite" for node in range(len(graph.nodes))))
        self.check(source)

    def test_rewrites_inside_application_arguments_stay_with_grind(self):
        # The normalized path keys an application by its node, so a rewrite
        # that simplifies inside the argument, f(x + 0) <= 5 to f(x) <= 5,
        # relates atoms over distinct opaque terms it could not connect; it
        # stays with grind, which proves it through congruence.
        context = z3.Context()
        f = z3.Function("f", z3.IntSort(context), z3.IntSort(context))
        variables = [z3.Int("x%d" % i, context) for i in range(3)]
        rewritten = z3.Or(*[f(var) <= 5 for var in reversed(variables)])

        def certify(original):
            # A hand-built certificate: original, rewritten to rewritten,
            # refuted against its asserted negation.
            assertions = [original, z3.Not(rewritten)]
            solver = z3.Solver(ctx=context)
            solver.add(assertions)
            source = solver.to_smt2()
            dag = proof_certificate.DagBuilder()
            roots = [dag.expression(assertion) for assertion in assertions]
            asserted = dag.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
            first = dag.node(asserted, [roots[0]])
            rewrite = dag.node(dag.rule(z3.Z3_OP_PR_REWRITE, "rewrite", 0),
                               [dag.expression(original == rewritten)])
            mp = dag.node(dag.rule(z3.Z3_OP_PR_MODUS_PONENS, "mp", 2), [first, rewrite, dag.expression(rewritten)])
            negated = dag.node(asserted, [roots[1]])
            root = dag.node(dag.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 2),
                            [mp, negated, dag.expression(z3.BoolVal(False, context))])
            return source, dag.certificate(source, "qf_uflia", roots, root), rewrite

        source, certificate, rewrite = certify(z3.Or(*[f(var + 0) <= 5 for var in variables]))
        with patch.object(proof_to_lean, "_NORMALIZED_REWRITE_ATOMS", 0):
            text = proof_to_lean.reconstruct(source, certificate)
            self.assertNotIn("normalized_rewrite_", text)
            self.assertIn("private theorem rewrite_", text)
            with tempfile.TemporaryDirectory() as directory:
                proof_to_lean.check_and_write(source, certificate, Path(directory) / "checked.lean")
            # Every atom's key occurs on one side only, over an opaque term.
            graph = proof_to_lean._validate_graph(source, certificate)
            conclusion = graph.conclusion(rewrite)
            reachable, _ = proof_to_lean._reachable(graph, conclusion)
            atoms = [formula for formula in reachable if graph.kind(formula) == z3.Z3_OP_LE]
            self.assertEqual(len(atoms), 6)
            self.assertFalse(proof_to_lean._normalizable_rewrite(graph, rewrite, reachable, atoms))
        # The same clause over f(x) on both sides is normalizable, since the
        # two sides share every atom.
        source, certificate, _ = certify(z3.Or(*[f(var) <= 5 for var in variables]))
        with patch.object(proof_to_lean, "_NORMALIZED_REWRITE_ATOMS", 0):
            text = proof_to_lean.reconstruct(source, certificate)
            self.assertIn("private theorem normalized_rewrite_", text)
            with tempfile.TemporaryDirectory() as directory:
                proof_to_lean.check_and_write(source, certificate, Path(directory) / "checked.lean")

    def test_small_chunks_cut_every_lemma_shape(self):
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0), \
                patch.object(proof_to_lean, "_OUTLINE_CHUNK_STEPS", 3):
            source = UFLIA_INPUTS["uflia_all_hints"]
            certificate, text = self.check(source)
            sizes = outlined_lemma_sizes(text)
            self.assertGreater(len(sizes), 1)
            self.assertLessEqual(max(sizes), 3)
            self.assertEqual(sum(sizes), _proof_steps(certificate))

    def test_negations_of_zero_verify(self):
        """Arguments that Lean evaluates to a negation of zero verify, as the negations of other terms do."""
        sources = {name: source for name, (source, _) in ZERO_NEGATION_INPUTS.items()}
        sources.update(NONZERO_NEGATION_INPUTS)
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for source in sources.values())
        for name, source in sources.items():
            with self.subTest(name=name):
                _, text = self.check(source)
                self.assertIn("((0 : Int)) - ", text)

    def test_negated_zero_literals_fail_in_the_kernel(self):
        """With every negation rendered as -t and every quotient as t / d, the kernel rejects grind's proofs over -0.

        This is the defect of the pinned toolchain's grind that
        proof_to_lean._negation and _negative_quotient work around; the
        error is raised after the tactic block, so no alternative of a
        step's proof could catch it. Should a later toolchain accept these
        texts, the difference renderings are no longer needed.
        """
        def negation(graph, node, rendered):
            return "(-%s)" % rendered

        for name, (source, failed) in ZERO_NEGATION_INPUTS.items():
            if not failed:
                continue
            certificate = proof_certificate.export_clause_log_certificate(source)
            with patch.object(proof_to_lean, "_negation", negation), \
                    patch.object(proof_to_lean, "_negative_quotient", lambda graph, node: False):
                text = proof_to_lean.reconstruct(source, certificate)
            self.assertNotIn("((0 : Int)) - ", text)
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "checked.lean"
                output.write_text(text)
                result = lean_test_support.run_check_lean(output)
                self.assertNotEqual(result.returncode, 0, _NEGATED_ZERO_ACCEPTED)
                self.assertIn("(kernel) application type mismatch", result.stdout + result.stderr)

    # Seeds of random_instance with zeros whose certificates failed in the
    # kernel before negations were differences: in rewrites (plain seeds 8,
    # 29, 142) and in an euf lemma (seed 446 with a sort and ite terms).
    ZERO_SEEDS = ((8, {}), (29, {}), (142, {}), (446, {"with_sort": True, "ite": True}))

    def test_random_instances_with_negations_of_zero(self):
        sources = [(seed, random_instance(seed, zeros=True, **options)) for seed, options in self.ZERO_SEEDS]
        for seed, source in sources:
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for _, source in sources)
        forms = set()
        for seed, source in sources:
            with self.subTest(seed=seed):
                forms |= {form for form in ZERO_NEGATIONS if form in source}
                _, text = self.check(source)
                self.assertIn("((0 : Int)) - ", text)
        self.assertEqual(forms, set(ZERO_NEGATIONS))

    # Seeds of random_instance with SIMPLIFIER_ZEROS whose certificates
    # failed in the kernel, in rewrites, while only the negations of terms
    # of a known value zero were differences and a quotient by a negative
    # numeral was Lean's.
    SIMPLIFIER_SEEDS = ((8, {}), (417, {}), (61, {"with_sort": True, "ite": True}))

    def test_random_instances_with_zeros_the_simplifier_reaches(self):
        sources = [(seed, random_instance(seed, zeros=SIMPLIFIER_ZEROS, **options))
                   for seed, options in self.SIMPLIFIER_SEEDS]
        for seed, source in sources:
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for _, source in sources)
        forms = set()
        for seed, source in sources:
            with self.subTest(seed=seed):
                forms |= {form for form in SIMPLIFIER_ZEROS if form in source}
                _, text = self.check(source)
                self.assertIn("((0 : Int)) - ", text)
                self.assertEqual("_quotient " in text, "(div " in source)
        self.assertEqual(forms, set(SIMPLIFIER_ZEROS))

    # Seeds of random_instance with SIMPLIFIER_ZEROS that were rejected until
    # 2026-11-12. An assertion of each folds to false, and Z3 logs the later
    # ones unsimplified: a quotient or remainder by (- k) with the solver's
    # clauses over div0, mod0, and (rem t 0), which the replay rejected
    # (55, 57), an (ite true 0 1) whose gate has the guard false, which the
    # reconstructor took for an invalid def-axiom (168), or both (356, and
    # 296 with a sort and ite terms).
    UNSIMPLIFIED_SEEDS = ((55, {}), (57, {}), (168, {}), (356, {}), (296, {"with_sort": True, "ite": True}))

    def test_random_instances_with_unsimplified_assertions_after_a_false_one(self):
        sources = [(seed, random_instance(seed, zeros=SIMPLIFIER_ZEROS, **options))
                   for seed, options in self.UNSIMPLIFIED_SEEDS]
        for seed, source in sources:
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
        z3_executable = proof_certificate.default_z3_executable()
        certificates = [proof_certificate.export_clause_log_certificate(source) for _, source in sources]
        lean_test_support.prefetch((source, certificate) for (_, source), certificate in zip(sources, certificates))
        left_out, decided = set(), set()
        for (seed, source), certificate in zip(sources, certificates):
            with self.subTest(seed=seed):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertIn("(assume)", log)  # the folded assertion
                if re.search(r"\((?:div0|mod0) ", log):
                    left_out.add(seed)
                self.assertEqual(certificate["fragment"], "qf_uflia")
                text, report = lean_test_support.check(self, source, certificate)
                self.assertNotIn("div0", text)
                self.assertNotIn("mod0", text)
                if ") True.intro\n" in text:
                    decided.add(seed)
                self.assertIn(".unsat' depends on axioms: ", report)
                axioms = report.split(".unsat' depends on axioms: [", 1)[1].split("]", 1)[0]
                self.assertLessEqual(set(axioms.split(", ")), {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual((left_out, decided), ({55, 57, 356, 296}, {168, 356, 296}))

    def test_false_coefficient_free_lemmas_are_rejected_by_lean(self):
        # A cut claiming the unit clause (<= (f x) y): f(x) and y are opaque
        # Int atoms, so the clause is satisfiable, the shape check passes
        # (one integer linear atom), and Lean must fail without publishing a
        # proof. The same for an Int farkas and bound without coefficients.
        source = UFLIA_INPUTS["uflia_gcd_application"]
        exported = proof_certificate.export_clause_log_certificate(source)
        for hint in ("cut", "farkas", "bound"):
            certificate = copy.deepcopy(exported)
            declarations, nodes = certificate["declarations"], certificate["nodes"]
            application = next(index for index, raw in enumerate(nodes)
                               if declarations[raw["declaration"]]["name"] == "f")
            y = next(index for index, raw in enumerate(nodes) if declarations[raw["declaration"]]["name"] == "y")
            declarations.append({"kind": z3.Z3_OP_LE, "name": "<=", "domain": ["Int", "Int"], "range": "Bool",
                                 "parameters": []})
            nodes.append({"declaration": len(declarations) - 1, "arguments": [application, y]})
            declarations.append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma", "domain": ["Bool"],
                                 "range": "Proof", "parameters": [hint]})
            nodes.append({"declaration": len(declarations) - 1, "arguments": [len(nodes) - 1]})
            certificate["rule_counts"]["th-lemma"] += 1
            graph = proof_to_lean._validate_graph(source, certificate)
            proof_to_lean._check_th_lemma(graph, len(nodes) - 1)  # the shape passes
            with self.subTest(hint=hint), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "checked.lean"
                with self.assertRaises(subprocess.CalledProcessError):
                    proof_to_lean.check_and_write(source, certificate, output)
                self.assertFalse(output.exists(), "no proof is published when Lean rejects the lemma")


class TestLegacyIntegerMixedLeanIntegration(unittest.TestCase):
    """End-to-end through the smt core's proof object: certificate, Lean reconstruction, kernel check."""

    check = TestIntegerMixedLeanIntegration.check

    def test_documented_inputs_verify_through_the_legacy_core(self):
        lean_test_support.prefetch((source, proof_certificate.export_certificate(source, None))
                                    for source in UFLIA_INPUTS.values())
        hints, rules = set(), set()
        for name, source in UFLIA_INPUTS.items():
            with self.subTest(name=name):
                certificate, text = self.check(source, core="legacy")
                hints |= _hints(certificate)
                rules |= set(certificate["rule_counts"])
                if name == "uflia_div_mod":
                    self.assertIn("arith", _hints(certificate))
                    self.assertEqual(certificate["rule_counts"]["true-axiom"], 1)
                    self.assertIn(" / ", text)
                    self.assertIn(" % ", text)
                if name == "uflia_root_ite_gates":
                    # The first live (_ th-lemma smt) steps: theory_lra
                    # restates a held bound in its own normal form
                    # ((>= (+ (* -1 (cnt 1)) (* 1 (cnt 0))) -1) from the
                    # premise (>= (+ (cnt 0) (* -1 (cnt 1))) -1)), one
                    # premise each, which grind proves as the implication.
                    # Since upstream #11698 (the rewriter leaves an equality
                    # between sums as written) it also restates a bound of
                    # the numeral 1, (<= (* 1 1) 1), from no premise: a
                    # closed fact that Lean proves like the others. Every
                    # premise is an arithmetic atom (upstream #11731).
                    graph = proof_to_lean._validate_graph(source, certificate)
                    smt = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("smt",)]
                    self.assertTrue(any(len(graph.arguments(node)) == 2 for node in smt))
                    for node in smt:
                        self.assertIn(len(graph.arguments(node)), (1, 2))
                        for premise in graph.arguments(node)[:-1]:
                            proof_to_lean._atom_constraint(graph, graph.conclusion(premise))
                        self.assertTrue(graph.is_arith(graph.arguments(graph.conclusion(node))[0]))
        self.assertEqual(hints, {"farkas", "bound", "implied-eq", "triangle-eq", "arith", "smt"})
        # The legacy core's congruences are monotonicity steps, never euf hints.
        self.assertLessEqual({"monotonicity", "true-axiom", "th-lemma", "rewrite"}, rules)

    def test_negations_of_zero_verify_through_the_legacy_core(self):
        # These verified with the negations rendered as -t too (no step of
        # theirs goes to grind with the literal -0); the differences must
        # not break them.
        sources = {name: source for name, (source, _) in ZERO_NEGATION_INPUTS.items()}
        sources.update(NONZERO_NEGATION_INPUTS)
        lean_test_support.prefetch((source, proof_certificate.export_certificate(source, None))
                                    for source in sources.values())
        for name, source in sources.items():
            with self.subTest(name=name):
                certificate = proof_certificate.export_certificate(source, None)
                self.assertEqual(certificate["fragment"], "qf_uflia")
                text, report = lean_test_support.check(self, source, certificate)
                self.assertIn("((0 : Int)) - ", text)
                # A refutation by congruence and rewriting alone needs fewer
                # axioms than the standard three, or none.
                axioms = re.search(r"\.unsat' depends on axioms: \[([^\]]*)\]", report)
                if axioms is None:
                    self.assertIn(".unsat' does not depend on any axioms", report)
                else:
                    self.assertLessEqual(set(axioms.group(1).split(", ")),
                                         set(_STANDARD_AXIOMS[1:-1].split(", ")), report)

    # Seeds whose legacy proofs need the arithmetic solver (many random
    # instances are refuted by congruence and resolution alone there): plain
    # seed 51 has farkas, implied-eq, and triangle-eq steps, seed 7 with a
    # sort and ite terms farkas and triangle-eq, and division seed 13 the
    # arith axioms next to bound and farkas steps.
    LEGACY_SEEDS = ((51, {}), (7, {"with_sort": True, "ite": True}))
    LEGACY_DIVISION_SEED = 13

    def test_random_instances_through_the_legacy_core(self):
        from test_proof_to_lean_lia import random_division_instance
        sources = [random_instance(seed, **options) for seed, options in self.LEGACY_SEEDS]
        sources.append(random_division_instance(self.LEGACY_DIVISION_SEED, functions=True))
        hints = set()
        for source in sources:
            self.assertIsNotNone(source, "a seed is no longer unsatisfiable")
            with self.subTest(source=source):
                certificate, _ = self.check(source, core="legacy")
                self.assertIn("th-lemma", certificate["rule_counts"])
                hints |= _hints(certificate)
        self.assertLessEqual({"farkas", "implied-eq", "triangle-eq", "arith", "bound"}, hints)


if __name__ == "__main__":
    unittest.main()
