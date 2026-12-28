############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the QF_UF slice of the Lean reconstruction: validation without
# Lean, and end-to-end checks that need the z3 executable and the pinned
# Lean toolchain.
############################################
import copy
import functools
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

# Quantifier-free uninterpreted functions over one sort: congruence through
# functions and predicates, an equality diamond, a cyclic function chain with
# distinct, and a chained equality (the shape of z3test regression 3732).
UF_INPUTS = {
    "uf_congruence": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun f (U) U)
(declare-fun g (U U) U)
(declare-fun p (U) Bool)
(assert (= a b))
(assert (or (not (= (f a) (f b))) (p (g a c))))
(assert (not (p (g b c))))
(check-sat)
""",
    "uf_diamond": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun x0 () U)
(declare-fun x1 () U)
(declare-fun x2 () U)
(declare-fun y0 () U)
(declare-fun y1 () U)
(declare-fun z0 () U)
(declare-fun z1 () U)
(assert (or (and (= x0 y0) (= y0 x1)) (and (= x0 z0) (= z0 x1))))
(assert (or (and (= x1 y1) (= y1 x2)) (and (= x1 z1) (= z1 x2))))
(assert (not (= x0 x2)))
(check-sat)
""",
    "uf_cycle_distinct": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (U) U)
(declare-fun p (U) Bool)
(declare-fun q () Bool)
(assert (= (f (f (f a))) a))
(assert (= (f (f (f (f (f a))))) a))
(assert (or q (not (= (f a) a))))
(assert (=> q (p a)))
(assert (=> q (not (p (f a)))))
(assert (or (not q) (distinct a b (f b))))
(check-sat)
""",
    "uf_chained_equality": """\
(declare-sort a)
(declare-fun b (a a) a)
(declare-fun c () a)
(declare-fun d () a)
(declare-fun e () a)
(declare-fun f () a)
(assert (= e d (b e c) f))
(assert (distinct f (b d c)))
(check-sat)
""",
    # ite over the sort: as an equality side, nested, under a function, inside
    # distinct and a predicate, with constants, equalities, and predicates as conditions.
    "uf_ite": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun p (U) Bool)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-const q Bool)
(assert (= c (ite q a b)))
(assert (or (not q) (p (ite q a c))))
(assert (not (p a)))
(assert (or q (distinct (f (ite (p a) b c)) (f b) (f a))))
(check-sat)
""",
    # Z3 internalizes the distinct after asserting q, so its alldiff clauses
    # mention a instead of the ite; the replay ties them to the distinct and q
    # together with a cnf lemma.
    "uf_ite_alldiff": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun g (U U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-const q Bool)
(assert q)
(assert (= c a))
(assert (distinct (g c a) (ite (not q) b a) c))
(check-sat)
""",
    # A distinct below the root: the sat.smt core relates it to the
    # disjunction of its pairwise equalities by two alldiff gate clauses,
    # which are def-axiom nodes proved from the pairs; the legacy core states
    # the same gates against the conjunction of disequalities.
    "uf_distinct_gates": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(declare-const p Bool)
(assert (or p (distinct (f a) b c)))
(assert (or (not p) (distinct (f a) b c)))
(assert (= a d))
(assert (= (f d) c))
(check-sat)
""",
    # Two uninterpreted sorts: functions between them, a predicate over one,
    # and congruence through a function whose arguments mix both sorts.
    "uf_two_sorts": """\
(set-logic QF_UF)
(declare-sort A 0)
(declare-sort B 0)
(declare-fun a1 () A)
(declare-fun a2 () A)
(declare-fun b () B)
(declare-fun f (A) B)
(declare-fun g (B A) A)
(declare-fun p (B) Bool)
(declare-const q Bool)
(assert (= (f a1) b))
(assert (or q (= (f a2) b)))
(assert (not q))
(assert (or (not (= (f a1) (f a2))) (p (f (g b a1)))))
(assert (not (p (f (g (f a1) a1)))))
(check-sat)
""",
    # Two sorts with distinct over one, an ite over the other whose condition
    # is an equality of the first, and a predicate taking one argument of each.
    "uf_two_sorts_ite_distinct": """\
(set-logic QF_UF)
(declare-sort A 0)
(declare-sort B 0)
(declare-fun a1 () A)
(declare-fun a2 () A)
(declare-fun b1 () B)
(declare-fun b2 () B)
(declare-fun f (A) B)
(declare-fun r (A B) Bool)
(assert (distinct b1 b2 (f a2)))
(assert (or (r a1 b1) (= (f (ite (= b1 b2) a1 a2)) b2)))
(assert (=> (r a1 b1) (r a2 (f a1))))
(assert (not (r a2 (f a1))))
(check-sat)
""",
    # Bool arguments and results: a function and a predicate over Bool, a
    # function and a predicate mixing Bool with the sort, with Boolean
    # variables, a conjunction, a predicate application, and an equality (in
    # both orientations) as arguments, all decided during search.
    "uf_bool_args": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (Bool) U)
(declare-fun g (U Bool) U)
(declare-fun p (Bool) Bool)
(declare-fun r (Bool U) Bool)
(declare-const q Bool)
(declare-const s Bool)
(assert (or s q))
(assert (or (not s) q))
(assert (= (f q) (g a (and q s))))
(assert (or (not (= (f true) (g a s))) (r (= a b) (f (p q)))))
(assert (not (r (= b a) (f (p true)))))
(check-sat)
""",
    # Bool arguments fixed at level 0: Z3 internalizes (r s b) with the unit
    # substituted, (r false b), and assumes true and (not false) as unit
    # clauses; t is decided during search. The live test below checks the raw
    # log. (Before the exporter bypassed the frontend's tactic preamble, the
    # preamble made the core log its internal true variable as the phantom
    # constant k!0; the replay still drops clauses over such phantoms.)
    "uf_bool_args_units": """\
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (Bool) U)
(declare-fun r (Bool U) Bool)
(declare-const q Bool)
(declare-const s Bool)
(declare-const t Bool)
(declare-const u Bool)
(assert q)
(assert (not s))
(assert (or u t))
(assert (or (not u) t))
(assert (= (f q) a))
(assert (r s b))
(assert (or (not (r false b)) (not (= (f t) a))))
(check-sat)
""",
}


UF_NEGATED_ITE_CONDITION = """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-const q Bool)
(assert (and (not q) q))
(assert (= c (ite (not q) a b)))
(assert (= (f c) (ite (not (= a b)) (f a) (f b))))
(check-sat)
"""

# A predicate over a Boolean argument that also occurs outside it, under a
# root ite whose gate clauses the exporter ties to the assertion by cnf
# lemmas: the propagation proof keeps (P (and a b)) opaque while the clause
# around it has (and a b) unfolded, and its fallback unfolds both.
UF_SHARED_GATE_ARGUMENT = """\
(set-logic QF_UF)
(declare-fun P (Bool) Bool)
(declare-const a Bool)
(declare-const b Bool)
(declare-const q Bool)
(declare-const r Bool)
(declare-const s Bool)
(assert (and (or (and a b) q) (or (not q) (not r)) (ite (P (and a b)) r s) (or (not s) (not (P (and a b))))
             (not (and a b))))
(assert (or (not s) r))
(check-sat)
"""

# One wide conjunction holding a distinct, the shape of SMT-LIB QF_UF NEQ:
# Z3 logs the distinct's pairs as assumed units and simplifies (= a b) out
# of a later conjunct, so the exporter ties each to the assertion by a cnf
# lemma whose literal (not (= a b)) is a conjunct of the distinct, and one
# such lemma needs the conjunct after the forty predicate applications.
UF_WIDE_DISTINCT_CONJUNCTION = """\
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-fun p (U U) Bool)
%s(assert (and (distinct a b c) %s (or (= a b) (p a c)) (or (= b c) (not (p a c)))))
(check-sat)
""" % ("".join("(declare-fun q%d (U) Bool)\n" % index for index in range(40)),
       " ".join("(q%d a)" % index for index in range(40)))

# A distinct of one argument is true; Z3 states so by a rewrite. The
# reconstructor renders it as True without its argument, as a constant
# and under a function application whose congruence the refutation needs.
UF_ONE_ARGUMENT_DISTINCT = {
    "constant": "(declare-sort U 0)(declare-const a U)(assert (not (distinct a)))",
    "application": ("(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const p Bool)"
                    "(assert (or p (not (distinct (f a)))))(assert (not p))"),
}


# Shapes only the legacy proof object produces: the smt core's rewriter
# simplifies (ite true a b) under an ite and a function, recorded as a
# rewrite, congruence through the ite and the function (ite_congr_classical
# in Lean), and a term-level trans step. The clause log decides this input
# without a theory lemma.
LEGACY_UF_INPUTS = {
    "uf_rewritten_ite": """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(assert (= d (ite true (f (ite true a b)) c)))
(assert (not (= d (f a))))
(check-sat)
""",
}


# Uninterpreted predicates over Bool without any uninterpreted sort. Both
# cores certify them (the clause log since the exporters bypass the frontend's
# tactic preamble, which Ackermannized them); Lean uses the qf_uf encoding
# with the carrier _m.U holding nothing but the injected Boolean arguments.
BOOLEAN_PREDICATE_INPUTS = {
    # One congruence step through a Boolean equality.
    "bp_congruence": """\
(declare-fun r (Bool) Bool)
(declare-const p Bool)
(declare-const q Bool)
(assert (= p q))
(assert (r p))
(assert (not (r q)))
(check-sat)
""",
    # A binary predicate, symmetric arguments, a trans step and a rewrite.
    "bp_binary": """\
(declare-fun r (Bool Bool) Bool)
(declare-const p Bool)
(declare-const q Bool)
(declare-const s Bool)
(assert (or (r p q) (r q p)))
(assert (not (r s s)))
(assert (= p s))
(assert (= q s))
(check-sat)
""",
    # Case split on the argument: iff-true / iff-false under hypothesis.
    "bp_constants": """\
(declare-fun r (Bool) Bool)
(declare-const p Bool)
(assert (r p))
(assert (not (r true)))
(assert (not (r false)))
(check-sat)
""",
    # Nested applications, xor, and a set-logic line.
    "bp_nested": """\
(set-logic QF_UF)
(declare-fun r (Bool) Bool)
(declare-fun s (Bool Bool) Bool)
(declare-const p Bool)
(declare-const q Bool)
(assert (=> p q))
(assert (=> q p))
(assert (xor (r (r p)) (r (r q))))
(assert (or (s p (r q)) (s q (r p))))
(assert (not (s q (r q))))
(check-sat)
""",
    # A Boolean ite as the argument: def-axiom gate clauses.
    "bp_ite": """\
(declare-fun r (Bool) Bool)
(declare-const p Bool)
(declare-const q Bool)
(declare-const t Bool)
(assert (r (ite t p q)))
(assert (not (r p)))
(assert (not (r q)))
(check-sat)
""",
}


def random_boolean_predicate_instance(seed, variables=3, constraints=10, depth=2):
    """A random problem over Boolean variables and two predicates over Bool alone.

    Arguments are variables, constants, nested applications, negations,
    equivalences, and Boolean ite terms; callers filter for unsat instances.
    """
    generator = random.Random(seed)
    names = ["b%d" % i for i in range(variables)]
    lines = ["(declare-fun r (Bool) Bool)", "(declare-fun s (Bool Bool) Bool)"]
    lines += ["(declare-const %s Bool)" % name for name in names]

    def formula(d):
        roll = generator.random()
        if d == 0 or roll < 0.3:
            return generator.choice(names + ["true", "false"])
        if roll < 0.55:
            return "(r %s)" % formula(d - 1)
        if roll < 0.75:
            return "(s %s %s)" % (formula(d - 1), formula(d - 1))
        if roll < 0.85:
            return "(not %s)" % formula(d - 1)
        if roll < 0.92:
            return "(= %s %s)" % (formula(d - 1), formula(d - 1))
        return "(ite %s %s %s)" % (formula(d - 1), formula(d - 1), formula(d - 1))

    def literal():
        result = formula(depth)
        return result if generator.random() < 0.5 else "(not %s)" % result

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.35:
            lines.append("(assert (or %s %s))" % (literal(), literal()))
        elif roll < 0.5:
            lines.append("(assert (=> %s %s))" % (literal(), literal()))
        elif roll < 0.6:
            lines.append("(assert (and %s %s))" % (literal(), literal()))
        elif roll < 0.7:
            lines.append("(assert (= %s %s))" % (literal(), literal()))
        else:
            lines.append("(assert %s)" % literal())
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def random_bool_argument_instance(seed, constants=3, constraints=14, depth=2):
    """A random QF_UF problem whose functions and predicates take Bool arguments.

    Conditions (Boolean variables, constants, equalities, predicate
    applications, and a predicate over Bool) appear as arguments of a
    function over Bool, a function mixing the sort with Bool, and a predicate
    mixing Bool with the sort; callers filter for unsat instances.
    """
    generator = random.Random(seed)
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    lines += ["(declare-fun c%d () U)" % i for i in range(constants)]
    lines += ["(declare-fun f (U) U)", "(declare-fun h (Bool) U)", "(declare-fun g (U Bool) U)",
              "(declare-fun p (U) Bool)", "(declare-fun pb (Bool) Bool)", "(declare-fun r (Bool U) Bool)",
              "(declare-const q Bool)", "(declare-const s Bool)"]

    def condition(d):
        roll = generator.random()
        if roll < 0.3:
            return generator.choice(["q", "(not q)", "s", "(not s)", "true", "false"])
        if roll < 0.6:
            return "(= %s %s)" % (term(d), term(d))
        if roll < 0.8:
            return "(p %s)" % term(d)
        if d > 0:
            return "(pb %s)" % condition(d - 1)
        return "q"

    def term(d):
        roll = generator.random()
        if d == 0 or roll < 0.35:
            return "c%d" % generator.randrange(constants)
        if roll < 0.55:
            return "(f %s)" % term(d - 1)
        if roll < 0.8:
            return "(h %s)" % condition(d - 1)
        return "(g %s %s)" % (term(d - 1), condition(d - 1))

    def atom():
        roll = generator.random()
        if roll < 0.45:
            return "(= %s %s)" % (term(depth), term(depth))
        if roll < 0.6:
            return "(p %s)" % term(depth)
        if roll < 0.8:
            return "(r %s %s)" % (condition(depth - 1), term(depth))
        if roll < 0.9:
            return "(pb %s)" % condition(depth - 1)
        return generator.choice(["q", "s"])

    def literal():
        formula = atom()
        return formula if generator.random() < 0.5 else "(not %s)" % formula

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.35:
            lines.append("(assert (or %s %s))" % (literal(), literal()))
        elif roll < 0.5:
            lines.append("(assert (=> %s %s))" % (literal(), literal()))
        elif roll < 0.6:
            lines.append("(assert (and %s %s))" % (literal(), literal()))
        elif roll < 0.7:
            lines.append("(assert (= %s %s))" % (literal(), literal()))
        else:
            lines.append("(assert %s)" % literal())
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def random_sorted_instance(seed, sorts=3, constants=2, constraints=16, depth=2, ite=0.3):
    """A random QF_UF problem over several sorts; callers filter for unsat ones.

    Every sort has constants, a unary function from every sort (itself
    included), a binary function from its two neighbouring sorts, and a
    predicate; one predicate takes the first and the last sort. Terms are
    generated by sort, so every input is well-sorted.
    """
    generator = random.Random(seed)
    names = ["S%d" % i for i in range(sorts)]
    lines = ["(set-logic QF_UF)"] + ["(declare-sort %s 0)" % name for name in names]
    elements = {name: ["%s_c%d" % (name.lower(), i) for i in range(constants)] for name in names}
    for name in names:
        lines += ["(declare-fun %s () %s)" % (element, name) for element in elements[name]]
    unary = {(src, dst): "f_%s_%s" % (src.lower(), dst.lower()) for src in names for dst in names}
    lines += ["(declare-fun %s (%s) %s)" % (f, src, dst) for (src, dst), f in unary.items()]
    binary = {dst: ("g_%s" % dst.lower(), names[i - 1], names[(i + 1) % sorts]) for i, dst in enumerate(names)}
    lines += ["(declare-fun %s (%s %s) %s)" % (g, left, right, dst) for dst, (g, left, right) in binary.items()]
    lines += ["(declare-fun p_%s (%s) Bool)" % (name.lower(), name) for name in names]
    lines += ["(declare-fun r (%s %s) Bool)" % (names[0], names[-1]), "(declare-const q Bool)"]

    def condition(d):
        roll = generator.random()
        if roll < 0.3:
            return "q" if roll < 0.15 else "(not q)"
        sort = generator.choice(names)
        if roll < 0.7:
            return "(= %s %s)" % (term(d, sort), term(d, sort))
        return "(p_%s %s)" % (sort.lower(), term(d, sort))

    def term(d, sort):
        if d > 0 and ite and generator.random() < ite:
            return "(ite %s %s %s)" % (condition(d - 1), term(d - 1, sort), term(d - 1, sort))
        roll = generator.random()
        if d == 0 or roll < 0.4:
            return generator.choice(elements[sort])
        if roll < 0.75:
            src = generator.choice(names)
            return "(%s %s)" % (unary[(src, sort)], term(d - 1, src))
        g, left, right = binary[sort]
        return "(%s %s %s)" % (g, term(d - 1, left), term(d - 1, right))

    def atom():
        roll = generator.random()
        sort = generator.choice(names)
        if roll < 0.55:
            return "(= %s %s)" % (term(depth, sort), term(depth, sort))
        if roll < 0.75:
            return "(p_%s %s)" % (sort.lower(), term(depth, sort))
        if roll < 0.85:
            return "(r %s %s)" % (term(depth, names[0]), term(depth, names[-1]))
        if roll < 0.9:
            return "q"
        return "(distinct %s %s %s)" % (term(1, sort), term(1, sort), term(1, sort))

    def literal():
        formula = atom()
        return formula if generator.random() < 0.5 else "(not %s)" % formula

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.35:
            lines.append("(assert (or %s %s))" % (literal(), literal()))
        elif roll < 0.5:
            lines.append("(assert (=> %s %s))" % (literal(), literal()))
        elif roll < 0.6:
            lines.append("(assert (and %s %s))" % (literal(), literal()))
        elif roll < 0.7:
            lines.append("(assert (= %s %s))" % (literal(), literal()))
        else:
            lines.append("(assert %s)" % literal())
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def random_instance(seed, constants=5, constraints=14, depth=2, ite=0.0):
    """A random QF_UF problem with Boolean structure; callers filter for unsat ones.

    With a positive ite probability, that share of the compound terms are ite
    terms over the sort, under equality, predicate, and Boolean-variable
    conditions.
    """
    generator = random.Random(seed)
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    lines += ["(declare-fun c%d () U)" % i for i in range(constants)]
    lines += ["(declare-fun f (U) U)", "(declare-fun g (U U) U)", "(declare-fun p (U) Bool)",
              "(declare-const q Bool)"]

    def condition(d):
        roll = generator.random()
        if roll < 0.3:
            return "q" if roll < 0.15 else "(not q)"
        if roll < 0.7:
            return "(= %s %s)" % (term(d), term(d))
        return "(p %s)" % term(d)

    def term(d):
        if d > 0 and ite and generator.random() < ite:
            return "(ite %s %s %s)" % (condition(d - 1), term(d - 1), term(d - 1))
        roll = generator.random()
        if d == 0 or roll < 0.4:
            return "c%d" % generator.randrange(constants)
        if roll < 0.75:
            return "(f %s)" % term(d - 1)
        return "(g %s %s)" % (term(d - 1), term(d - 1))

    def atom():
        roll = generator.random()
        if roll < 0.6:
            return "(= %s %s)" % (term(depth), term(depth))
        if roll < 0.8:
            return "(p %s)" % term(depth)
        if roll < 0.9:
            return "q"
        return "(distinct %s %s %s)" % (term(1), term(1), term(1))

    def literal():
        formula = atom()
        return formula if generator.random() < 0.5 else "(not %s)" % formula

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.35:
            lines.append("(assert (or %s %s))" % (literal(), literal()))
        elif roll < 0.5:
            lines.append("(assert (=> %s %s))" % (literal(), literal()))
        elif roll < 0.6:
            lines.append("(assert (and %s %s))" % (literal(), literal()))
        elif roll < 0.7:
            lines.append("(assert (= %s %s))" % (literal(), literal()))
        else:
            lines.append("(assert %s)" % literal())
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def equality_diamond(levels):
    """A chain of equality diamonds: x_i = x_{i+1} through y_i or through z_i.

    Z3's refutation grows exponentially with the number of levels, so a few
    levels give a refutation far longer than the outlining threshold.
    """
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    lines += ["(declare-fun x%d () U)" % i for i in range(levels + 1)]
    lines += ["(declare-fun y%d () U)" % i for i in range(levels)]
    lines += ["(declare-fun z%d () U)" % i for i in range(levels)]
    for i in range(levels):
        lines.append("(assert (or (and (= x%d y%d) (= y%d x%d)) (and (= x%d z%d) (= z%d x%d))))" % (
            i, i, i, i + 1, i, i, i, i + 1))
    lines.append("(assert (not (= x0 x%d)))" % levels)
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def regrouped_gates_instance(disjuncts, clauses, size=5, seed=0, logic="QF_UF"):
    """A disjunction of conjunctions of two-literal clauses over the cells of an operation table, as binary gates.

    The shape of the QF_UF QG-classification inputs (smtlib-sample qg5
    iso_*, gensys_*): over the elements e0 ... e<size-1> and one binary
    operation, the atoms are the equalities (= (op ei ej) ek), and one
    assertion is a left-nested (or (or D1 D2) ...), every Di a left-nested
    (and (and C C) ...) of clauses (or (not A) B) over random atoms, every
    fifth clause the tautology (or (not A) A). Z3 logs the assertion
    flattened, without the tautologies, and the certificate ties the logged
    clause to the assertion by a rewrite over the atoms. The other
    assertions refute the first clause of every Di, so the refutation
    needs the assertion.

    With logic QF_LRA the same gates are over bounds on the Reals x0 ...
    x<size-1> and on their sums, (<= (+ xi xj) c), one per cell and value:
    arithmetic atoms, whose rewrite takes the normalized path
    (proof_to_lean._normalized_rewrite).
    """
    rng = random.Random(seed)

    def atom(row, column, value):
        if logic == "QF_UF":
            return "(= (op e%d e%d) e%d)" % (row, column, value)
        if row == column:
            return "(<= x%d %d)" % (row, value + size * column)
        return "(<= (+ x%d x%d) %d)" % (row, column, value + size * row)

    def some_atom():
        return atom(rng.randrange(size), rng.randrange(size), rng.randrange(size))

    if logic == "QF_UF":
        lines = ["(set-logic QF_UF)", "(declare-sort U 0)", "(declare-fun op (U U) U)"]
        lines += ["(declare-fun e%d () U)" % i for i in range(size)]
    else:
        lines = ["(set-logic %s)" % logic] + ["(declare-fun x%d () Real)" % i for i in range(size)]
    alternatives, refuted = [], ["(assert %s)" % atom(0, 0, 0)]
    for i in range(1, disjuncts + 1):
        row, column = divmod(i, size)
        first = atom(row % size, column, row % size)
        refuted.append("(assert (not %s))" % first)
        parts = ["(or (not %s) %s)" % (atom(0, 0, 0), first)]
        for j in range(1, clauses):
            left = some_atom()
            parts.append("(or (not %s) %s)" % (left, left if j % 5 == 0 else some_atom()))
        alternatives.append(functools.reduce(lambda left, right: "(and %s %s)" % (left, right), parts))
    lines.append("(assert %s)" % functools.reduce(lambda left, right: "(or %s %s)" % (left, right), alternatives))
    return "\n".join(lines + refuted + ["(check-sat)"]) + "\n"


def structural_rewrites(text):
    """The rewrite lemmas whose first attempt is a proof by the Boolean structure of the two sides."""
    return [block for block in text.split("\n\n")
            if "private theorem rewrite_" in block and " := by\n  first\n    | (" in block
            and "refine Iff.intro (fun (_f1 : " in block]


def structure_alone(text):
    """The text with the attempts after the structural one dropped from those rewrites, and how many lost one.

    The attempts of a lemma are the alternatives `| (...)` of its `first`
    (_grind_lemma), the structural one before those over the unfolded
    sides, whatever their tactic is: without them Lean checks the
    structural proof and nothing else.
    """
    structural, blocks, dropped = structural_rewrites(text), [], 0
    for block in text.split("\n\n"):
        if block in structural:
            head, attempt, *others = block.split("\n    | (")
            block = head + "\n    | (" + attempt
            dropped += bool(others)
        blocks.append(block)
    return "\n\n".join(blocks), dropped


def outlined_lemma_sizes(text):
    """Proof steps defined inside each outlined lemma, its statement's step included.

    Bindings of other lemmas and re-applications of steps to their
    hypotheses state their value on the line (`:= value`), a step's own
    binding ends its line with `:=`; steps bound inside another step count
    too.
    """
    return [len(re.findall(r"^ +let _step_\d+ (?!:= )", block, re.MULTILINE)) + 1
            for block in text.split("private theorem proof_step_")[1:]]


def _proof_steps(certificate):
    """Proof steps reachable from the root that are bound as steps; unused gate clauses are still checked as lemmas.

    A hypothesis is no step of its own unless it is a lemma's premise: its
    users name its binder (proof_to_lean._direct_hypotheses).
    """
    nodes, declarations = certificate["nodes"], certificate["declarations"]

    def rule(node):
        return declarations[nodes[node]["declaration"]]["name"]

    reachable, pending = set(), [certificate["proof"]]
    while pending:
        node = pending.pop()
        if node not in reachable:
            reachable.add(node)
            pending.extend(nodes[node]["arguments"][:-1])
    kept = {nodes[node]["arguments"][0] for node in reachable if rule(node) == "lemma"}
    return len({node for node in reachable if rule(node) != "hypothesis" or node in kept})


def _unsat_core_size(source):
    """The size of an unsat core over the assertions, or 0 for a satisfiable input."""
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    assertions = z3.parse_smt2_string(source, ctx=context)
    tracking = [z3.Bool("_track%d" % index, context) for index in range(len(assertions))]
    for literal, assertion in zip(tracking, assertions):
        solver.assert_and_track(assertion, literal)
    return len(solver.unsat_core()) if solver.check() == z3.unsat else 0


def _z3_available():
    try:
        return subprocess.run([proof_certificate.default_z3_executable(), "--version"],
                              capture_output=True).returncode == 0
    except OSError:
        return False


def _th_lemma_nodes(certificate):
    return [index for index, node in enumerate(certificate["nodes"])
            if certificate["declarations"][node["declaration"]]["name"] == "th-lemma"]


def _declarations(certificate, predicate):
    return [declaration for declaration in certificate["declarations"] if predicate(declaration)]


class TestUninterpretedValidation(unittest.TestCase):
    """Certificate validation and Lean text generation, without running Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")
        cls.source = UF_INPUTS["uf_congruence"]
        cls.certificate = proof_certificate.export_clause_log_certificate(cls.source)

    def test_generated_lean_quantifies_over_an_uninterpreted_interpretation(self):
        text = proof_to_lean.reconstruct(self.source, self.certificate)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UF_BINDERS, text)
        self.assertIn('-- Element 0: "a"', text)
        self.assertIn('-- Function 0: "f"', text)
        self.assertIn('-- Function 1: "g"', text)
        self.assertIn('-- Predicate 0: "p"', text)
        self.assertIn('-- Uninterpreted sort "U" is the type _m.U', text)
        self.assertIn(" : _m.U := _m.elems 0", text)
        self.assertIn(" : _m.U := _m.funs 0 [(term_", text)
        self.assertIn(" : _m.U := _m.funs 1 [(term_", text)
        self.assertIn(" : Prop := _m.preds 0 [(term_", text)
        self.assertIn("private theorem th_lemma_", text)
        self.assertIn("  grind", text)
        # No arithmetic: no Rat valuation and none of the arithmetic grind helpers.
        self.assertNotIn("_vars", text)
        self.assertNotIn("Rat", text)
        self.assertNotIn("have _s", text)
        self.assertNotIn("have _g", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)
        graph = proof_to_lean._validate_graph(self.source, self.certificate)
        self.assertEqual(graph.sorts, ("U",))
        self.assertFalse(graph.arithmetic)
        for node in _th_lemma_nodes(self.certificate):
            self.assertEqual(graph.decl(node).parameters, ("euf",))
            proof_to_lean._check_th_lemma(graph, node)
            self.assertTrue(proof_to_lean._reachable(graph, graph.conclusion(node))[1])

    def test_interpretation_is_one_structure_argument(self):
        # The carrier and the maps are the fields of one structure declared
        # once per file; every declaration takes it as the one argument _m
        # next to _atoms, and the theorem quantifies over it.
        text = proof_to_lean.reconstruct(self.source, self.certificate)
        self.assertEqual(proof_to_lean._UF_BINDERS, " (_m : Interpretation)")
        self.assertEqual(text.count("structure Interpretation where"), 1)
        self.assertIn("structure Interpretation where\n  U : Type\n  elems : Nat -> U\n  funs : Nat -> List U -> U\n"
                      "  preds : Nat -> List U -> Prop\n  bool : Prop -> U\n\ndef ", text)
        signature = "(_atoms : Nat -> Prop) (_m : Interpretation)"
        # The helpers over Prop alone (the euf lemmas' chains name classical_*) take no interpretation.
        declarations = re.findall(r"^(?:private |noncomputable )?(?:def|theorem) (?!refute_with_decidable |classical_)"
                                  r"\w+ (.*)$", text, re.MULTILINE)
        self.assertTrue(declarations)
        self.assertTrue(all(line.startswith(signature) for line in declarations), declarations)
        self.assertIn("theorem unsat " + signature + "\n", text)
        self.assertNotRegex(text, r"\(_(U|elems|funs|preds|bool) :")
        # The proposition-only fragments keep their parameters and declare no structure.
        source = "(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not p))"
        propositional = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.assertNotIn("Interpretation", propositional)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)\n", propositional)

    def test_large_files_are_elaborated_serially(self):
        # Above _SERIAL_ELABORATION_CHARS the file turns off parallel
        # elaboration (it peaks at a third less memory); below it nothing changes.
        option = "set_option maxRecDepth 100000\nset_option Elab.async false\n"
        text = proof_to_lean.reconstruct(self.source, self.certificate)
        self.assertLess(len(text), proof_to_lean._SERIAL_ELABORATION_CHARS)
        self.assertNotIn("Elab.async", text)
        with patch.object(proof_to_lean, "_SERIAL_ELABORATION_CHARS", len(text) - 1):
            serial = proof_to_lean.reconstruct(self.source, self.certificate)
        self.assertEqual(serial.count("Elab.async"), 1)
        self.assertIn("\n\n" + option + "\n", serial)
        self.assertEqual(serial.replace("set_option Elab.async false\n", ""), text)
        with patch.object(proof_to_lean, "_SERIAL_ELABORATION_CHARS", len(text)):
            self.assertEqual(proof_to_lean.reconstruct(self.source, self.certificate), text)

    def test_fragment_and_sort_consistency(self):
        for fragment in ("propositional", "qf_lra"):
            certificate = copy.deepcopy(self.certificate)
            certificate["fragment"] = fragment
            with self.subTest(fragment=fragment):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"):
                    proof_to_lean.reconstruct(self.source, certificate)
        # A Boolean certificate claiming qf_uf has no sort to declare.
        boolean = proof_certificate.export_certificate("(declare-const p Bool)(assert p)(assert (not p))")
        boolean["fragment"] = "qf_uf"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"):
            proof_to_lean.reconstruct("(declare-const p Bool)(assert p)(assert (not p))", boolean)

        def rename_sort(certificate, new_name, only_first=False):
            for declaration in certificate["declarations"]:
                changed = False
                if declaration["range"] == "U":
                    declaration["range"], changed = new_name, True
                if "U" in declaration["domain"]:
                    declaration["domain"] = [new_name if sort == "U" else sort for sort in declaration["domain"]]
                    changed = True
                if changed and only_first:
                    return

        # The certificate's sort names must be the input's; renaming the sort of
        # one declaration leaves the proof graph ill-sorted.
        renamed = copy.deepcopy(self.certificate)
        rename_sort(renamed, "V")
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "sort does not match the original input"):
            proof_to_lean.reconstruct(self.source, renamed)
        renamed = copy.deepcopy(self.certificate)
        rename_sort(renamed, "V", only_first=True)
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(self.source, renamed)
        for reserved in ("Real", "Proof", ""):
            renamed = copy.deepcopy(self.certificate)
            rename_sort(renamed, reserved)
            with self.subTest(reserved=reserved):
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(self.source, renamed)
        # Renaming a symbol breaks the binding even when the source text is updated.
        source = self.source.replace("(declare-fun c () U)", "(declare-fun d () U)").replace(" c)", " d)")
        certificate = copy.deepcopy(self.certificate)
        certificate["source_smt2"] = source
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not match the original input"):
            proof_to_lean.reconstruct(source, certificate)

    def test_malformed_uninterpreted_declarations_are_rejected(self):
        def mutate(predicate, **changes):
            certificate = copy.deepcopy(self.certificate)
            for declaration in _declarations(certificate, predicate):
                declaration.update(changes)
            return certificate

        is_f = lambda d: d["name"] == "f" and d["kind"] == z3.Z3_OP_UNINTERPRETED
        is_p = lambda d: d["name"] == "p" and d["kind"] == z3.Z3_OP_UNINTERPRETED
        is_eq = lambda d: d["kind"] == z3.Z3_OP_EQ and d["domain"] == ["U", "U"]
        for certificate, message in [
            (mutate(is_f, domain=["Bool"]), "wrong argument sort"),  # f is applied to an element
            (mutate(is_f, domain=["Real"]), "wrong argument sort"),  # a legal (QF_UFLRA) domain, but f takes an element
            (mutate(is_f, domain=["Proof"]), "unsupported uninterpreted-sort declaration"),
            (mutate(is_f, kind=z3.Z3_OP_ITE, name="if", domain=["U", "U", "U"]), "invalid uninterpreted-sort ite"),
            (mutate(is_f, kind=z3.Z3_OP_ITE, name="ite", domain=["Bool", "U", "U"]), "invalid uninterpreted-sort ite"),
            (mutate(is_f, kind=z3.Z3_OP_ITE, name="if", domain=["Bool", "U", "U"]), "wrong number of arguments"),
            (mutate(is_f, kind=z3.Z3_OP_ADD, name="+", domain=["U", "U"]), "unsupported uninterpreted-sort"),
            (mutate(is_p, domain=["Bool"]), "wrong argument sort"),  # p is applied to an element
            (mutate(is_p, domain=["Real"]), "wrong argument sort"),
            (mutate(is_p, domain=["Proof"]), "unsupported predicate declaration"),
            (mutate(is_p, domain=["U", "U"]), "wrong number of arguments"),
            (mutate(is_eq, domain=["U", "Bool"]), "cannot mix argument sorts"),
            (mutate(is_eq, domain=["Bool", "Bool"]), "wrong argument sort"),
            (mutate(is_f, range="Bool"), "wrong argument sort"),
            (mutate(is_eq, domain=["Proof", "Proof"]), "cannot mix argument sorts"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(self.source, certificate)
        # A function applied to a formula instead of an element.
        certificate = copy.deepcopy(self.certificate)
        graph = proof_to_lean._validate_graph(self.source, certificate)
        application = next(i for i in range(len(graph.nodes)) if graph.decl(i).name == "f")
        formula = next(i for i in range(len(graph.nodes)) if graph.kind(i) == z3.Z3_OP_EQ)
        certificate["nodes"][application]["arguments"] = [formula]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(self.source, certificate)
        # An equality over proof terms is a malformed declaration, not an internal error.
        certificate = copy.deepcopy(self.certificate)
        certificate["declarations"].append({"kind": z3.Z3_OP_EQ, "name": "=", "domain": ["Proof", "Proof"],
                                            "range": "Bool", "parameters": []})
        proofs = [i for i, raw in enumerate(certificate["nodes"])
                  if certificate["declarations"][raw["declaration"]]["range"] == "Proof"]
        certificate["nodes"].append({"declaration": len(certificate["declarations"]) - 1,
                                     "arguments": proofs[:1] * 2})
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "cannot mix argument sorts"):
            proof_to_lean.reconstruct(self.source, certificate)

    def test_ite_over_the_sort_is_classical_ite_with_gate_lemmas(self):
        source = UF_INPUTS["uf_ite"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        graph = proof_to_lean._validate_graph(source, certificate)
        ites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_ITE]
        self.assertEqual(len(ites), 3)
        self.assertEqual({graph.decl(node).domain for node in ites}, {("Bool", "U", "U")})
        text = proof_to_lean.reconstruct(source, certificate)
        # Every ite term is Lean's ite over _m.U with the classical instance, so its
        # definition and the definitions containing it are noncomputable.
        for node in ites:
            self.assertIn("noncomputable def term_%d " % node, text)
            self.assertIn(": _m.U := (@ite _m.U (formula_%d _atoms%s) (Classical.propDecidable _) " % (
                graph.arguments(node)[0], proof_to_lean._UF_ARGUMENTS), text)
        containing = [node for node in range(len(graph.nodes))
                      if graph.is_term(node) and graph.kind(node) != z3.Z3_OP_ITE
                      and any(arg in ites for arg in graph.arguments(node))]
        self.assertTrue(containing)
        for node in containing:
            self.assertIn("noncomputable def term_%d " % node, text)
        self.assertNotIn("Rat", text)
        # The gate clauses are def-axiom nodes proved by splitting on the condition.
        self.assertGreaterEqual(certificate["rule_counts"]["def-axiom"], 2)
        self.assertIn("(ite_eq_left _hc)", text)
        self.assertIn("(ite_eq_right _hnc)", text)
        self.assertNotIn("have _g", text)  # no arithmetic branch helpers
        # A gate clause naming the wrong branch is rejected before Lean runs.
        gate = next(node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_DEF_AXIOM
                    and any(graph.kind(lit) == z3.Z3_OP_EQ for lit in graph.clause(graph.conclusion(node))))
        clause = graph.clause(graph.conclusion(gate))
        equality = next(lit for lit in clause if graph.kind(lit) == z3.Z3_OP_EQ)
        left, right = graph.arguments(equality)
        ite = left if graph.kind(left) == z3.Z3_OP_ITE else right
        branch = right if ite == left else left
        condition, then_branch, else_branch = graph.arguments(ite)
        other = else_branch if branch == then_branch else then_branch
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][equality]["arguments"] = [ite if arg == ite else other for arg in (left, right)]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
            proof_to_lean.reconstruct(source, tampered)

    def test_ite_gates_with_negated_conditions_split_on_the_negand(self):
        # The then-gate of (ite (not q) a b) arrives as q or (ite (not q) a b) = a:
        # the lemma splits on q, proves the condition (not q) in the Not q case
        # and its negation from q by lifting, never eliminating a double negation.
        source = UF_NEGATED_ITE_CONDITION
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        gates = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_DEF_AXIOM
                 and any(graph.kind(lit) == z3.Z3_OP_EQ
                         and any(graph.kind(arg) == z3.Z3_OP_ITE for arg in graph.arguments(lit))
                         for lit in graph.clause(graph.conclusion(node)))]
        self.assertGreaterEqual(len(gates), 4)
        self.assertIn("(ite_eq_left _hnc)", text)
        self.assertIn("(ite_eq_right (fun _n0 => _n0 _hc))", text)
        self.assertNotIn("(ite_eq_left _hc)", text)  # every condition of the input is a negation
        for gate in gates:
            header = text.split("private theorem def_axiom_%d " % gate, 1)[1].split(":=", 1)[0]
            witnesses = [int(part.split(" ", 1)[0]) for part in header.split("[_df")[1:]]
            self.assertEqual(len(witnesses), 1, header)
            self.assertNotEqual(graph.kind(witnesses[0]), z3.Z3_OP_NOT)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)

        # Flipping a gate's guard must not turn a false clause into an axiom.
        gate = gates[0]
        conclusion = graph.conclusion(gate)
        equality = next(lit for lit in graph.clause(conclusion) if graph.kind(lit) == z3.Z3_OP_EQ)
        ite = next(arg for arg in graph.arguments(equality) if graph.kind(arg) == z3.Z3_OP_ITE)
        condition = graph.arguments(ite)[0]
        core, _ = proof_to_lean._negation_core(graph, condition)
        guard = next(lit for lit in graph.clause(conclusion) if lit != equality)
        _, depth = proof_to_lean._negation_core(graph, guard)
        opposite = core if depth % 2 else condition
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][conclusion]["arguments"] = [
            opposite if arg == guard else arg for arg in graph.arguments(conclusion)]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
            proof_to_lean.reconstruct(source, tampered)

    def test_alldiff_clauses_simplified_under_a_unit_get_a_cnf_lemma(self):
        source = UF_INPUTS["uf_ite_alldiff"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertTrue(cnf)
        for node in cnf:
            # The lemma is over the implying assertions only, never all of them.
            literals = graph.clause(graph.conclusion(node))
            self.assertLess(len(literals), len(graph.assertions) + 1)
        # The clauses over a pair with the ite rest on the value of the ite
        # under the distinct, not on the Boolean structure over opaque
        # atoms: the propagation proof needs a theory clause over the ite
        # and the constants of the sort (_theory_clauses), and without one
        # the lemmas go to grind alone (see _cnf_lemma). The clause over the
        # pair ((g c a), c), whose equality is logged, is a projection of the
        # distinct (its other pairs synthetic leaves) and gets a propagation
        # proof from the Boolean structure alone.
        (distinct,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT]
        arguments = graph.arguments(distinct)
        logged = {graph.equalities.get((left, right))
                  for index, left in enumerate(arguments) for right in arguments[index + 1:]} - {None}
        self.assertEqual(len(logged), 1)
        for oracle in (True, False):
            with patch.object(proof_to_lean, "_theory_function",
                              proof_to_lean._theory_function if oracle else lambda *arguments: None):
                text = proof_to_lean.reconstruct(source, certificate)
            projections = 0
            for node in cnf:
                lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
                negated = {graph.arguments(literal)[0] for literal in graph.clause(graph.conclusion(node))
                           if graph.kind(literal) == z3.Z3_OP_NOT}
                if negated & logged:
                    projections += 1
                    self.assertIn("\n  first\n    | (refine Classical.byContradiction ?_\n", lemma)
                elif oracle:
                    self.assertRegex(lemma, r"\n  first\n    \| \(refine \(fun\n +\(_f1 : \(Or [^\n]*\n"
                                            r"(?: +\(_f\d+ : [^\n]*\n)* +=> [^\n]*\n +\(by first \| \(\(unfold [^\n]*\bterm_")
                    self.assertIn("refine Classical.byContradiction ?_\n", lemma)
                else:
                    self.assertNotIn("Classical.byContradiction", lemma)
                    self.assertTrue(lemma.endswith("\n  grind (splits := 64)"))
            self.assertEqual(projections, 1)

    def test_cnf_fallback_unfolds_a_formula_shared_with_a_leaf(self):
        # The predicate application (P (and a b)) is an opaque leaf of the
        # propagation proof, and its argument (and a b) also occurs outside
        # it. The structural attempt unfolds nothing (the gates are named by
        # their definitions, the leaf by its own), so the fallback unfolds
        # everything reachable once, the shared argument included.
        source = UF_SHARED_GATE_ARGUMENT
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertTrue(cnf)
        (leaf,) = {node for node in range(len(graph.nodes))
                   if graph.kind(node) == z3.Z3_OP_UNINTERPRETED and graph.arguments(node)}
        (shared,) = graph.arguments(leaf)
        self.assertEqual(graph.kind(shared), z3.Z3_OP_AND)
        text = proof_to_lean.reconstruct(source, certificate)
        for node in cnf:
            lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            head, _, attempts = lemma.partition("\n  first\n")
            self.assertNotIn("unfold", head)
            structural, fallback = attempts.split("\n    | (")
            self.assertIn("refine Classical.byContradiction ?_\n", structural)
            self.assertNotIn("unfold formula", structural.split("refine Classical.byContradiction ?_", 1)[1])
            self.assertNotIn("let _s", structural)  # the gates are named by their definitions
            self.assertRegex(structural, r"have _f\d+ : \((Not )?\(formula_\d+ _atoms")
            # The excluded middle of the shared argument comes first, over its
            # definition, folded, and is reverted across the unfold.
            lines = [line.strip() for line in fallback.split("\n")]
            self.assertEqual(lines[:2], ["have _b{0} : Or (formula_{0} _atoms _m) (Not (formula_{0} _atoms _m)) := "
                                         "Classical.em _".format(shared), "revert _b%d" % shared])
            self.assertEqual(lines[3], "intro _b%d" % shared)
            rest = lines[2].split()
            self.assertEqual(rest[0], "unfold")
            reachable = proof_to_lean._reachable(graph, graph.conclusion(node))[0]
            self.assertEqual(rest[1:], proof_to_lean._definition_names(graph, reachable))
            self.assertIn("formula_%d" % leaf, rest)
            self.assertEqual(rest.count("formula_%d" % shared), 1)

    def test_cnf_lemmas_read_a_distinct_over_terms_as_its_pairs(self):
        # The literal (not (= a b)) of a cnf clause is a conjunct of the
        # asserted (distinct a b c): with the distinct an opaque leaf the
        # propagation proof found nothing, and every such lemma of SMT-LIB
        # NEQ004 unfolded the whole 814-definition assertion into grind.
        source = UF_WIDE_DISTINCT_CONJUNCTION
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertEqual(len(cnf), 4)
        (distinct,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT]
        a, b, c = graph.arguments(distinct)
        leaves = {}
        pairs = [leaf[1] for leaf in proof_to_lean._distinct_pair_leaves(graph, distinct, leaves)]
        self.assertEqual([graph.arguments(pair) for pair in pairs], [(a, b), (a, c), (b, c)])
        self.assertTrue(all(graph.kind(pair) == z3.Z3_OP_EQ for pair in pairs))
        self.assertEqual(sorted(leaves), sorted(pairs))
        leaves = {}
        structure = proof_to_lean._boolean_structure(graph, distinct, {}, {}, leaves)
        self.assertEqual(structure, ("and",) + tuple(("not", leaves[pair]) for pair in pairs))
        text = proof_to_lean.reconstruct(source, certificate)
        for node in cnf:
            lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            structural = lemma.partition("\n  first\n")[2].split("\n    | (")[0]
            self.assertIn("refine Classical.byContradiction ?_\n", structural)
        # The conjunct after the forty applications is projected from a
        # tail bound once per _AND_ELIM_STRIDE conjuncts, not from the
        # assertion's proof by forty-one projections.
        self.assertEqual(proof_to_lean._AND_ELIM_STRIDE, 32)
        (tail,) = re.findall(r"\n       have (_f\d+) := _f\d+%s\n" % (r"\.2" * 32), text)
        self.assertRegex(text, r"\n       have _f\d+ := %s%s\.1\n" % (tail, r"\.2" * 9))  # conjunct 41 of 43
        self.assertNotIn(".2" * 33, text)
        # Kept as one leaf, the distinct leaves the prover nothing to propagate
        # (theory clauses over the constants would re-derive its pairs).
        with patch.object(proof_to_lean, "_distinct_pair_leaves", lambda graph, node, leaves: None), \
                patch.object(proof_to_lean, "_theory_function", lambda *arguments: None):
            self.assertNotIn("Classical.byContradiction", proof_to_lean.reconstruct(source, certificate))
        # A pair whose equality Z3 logged with the sides swapped reads otherwise
        # than the distinct's conjunct (Not (a = b)): it is a synthetic leaf
        # rendered as that conjunct, not recorded among the leaves.
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][pairs[1]]["arguments"].reverse()
        graph = proof_to_lean._validate_graph(source, tampered)
        leaves = {}
        structure = proof_to_lean._boolean_structure(graph, distinct, {}, {}, leaves)
        synthetic = ("leaf", -(1 + a * len(graph.nodes) + c),
                     "(%s = %s)" % (proof_to_lean._term(graph, a), proof_to_lean._term(graph, c)))
        self.assertEqual(structure, ("and", ("not", leaves[pairs[0]]), ("not", synthetic), ("not", leaves[pairs[2]])))
        self.assertEqual(sorted(leaves), [pairs[0], pairs[2]])
        # With every pair logged the other way, the pairs are synthetic
        # leaves, each bridged by eq_comm to the logged node (b, a) when that
        # is a leaf of the clause too.
        for pair in (pairs[0], pairs[2]):
            tampered["nodes"][pair]["arguments"].reverse()
        graph = proof_to_lean._validate_graph(source, tampered)
        leaves, synthetic = {}, {}
        structure = proof_to_lean._boolean_structure(graph, distinct, {}, {}, leaves, synthetic)
        expected = [("leaf", -(1 + left * len(graph.nodes) + right),
                     "(%s = %s)" % (proof_to_lean._term(graph, left), proof_to_lean._term(graph, right)))
                    for left, right in ((a, b), (a, c), (b, c))]
        self.assertEqual(structure, ("and",) + tuple(("not", leaf) for leaf in expected))
        self.assertEqual((leaves, sorted(synthetic.values())), ({}, sorted(expected)))
        self.assertEqual(proof_to_lean._leaf_bridges(graph, leaves, synthetic), [])
        for pair in pairs:
            proof_to_lean._boolean_structure(graph, pair, {}, {}, leaves, synthetic)
        self.assertEqual(sorted(leaves), sorted(pairs))
        self.assertCountEqual(proof_to_lean._leaf_bridges(graph, leaves, synthetic),
                              [(("iff", leaf, leaves[pair]), None) for leaf, pair in zip(expected, pairs)])
        # With no pair in either order and no other distinct over its terms,
        # the distinct stays a leaf.
        graph.__dict__["equalities"] = {}
        self.assertIsNone(proof_to_lean._distinct_pair_leaves(graph, distinct, {}))
        leaves = {}
        self.assertEqual(proof_to_lean._boolean_structure(graph, distinct, {}, {}, leaves)[:2], ("leaf", distinct))

    def test_distinct_gate_clauses_are_def_axioms_proved_from_the_pairs(self):
        source = UF_INPUTS["uf_distinct_gates"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual([graph.decl(node).parameters for node in _th_lemma_nodes(certificate)], [("euf",)])
        text = proof_to_lean.reconstruct(source, certificate)

        def distinct_literal(literal):
            literal = graph.arguments(literal)[0] if graph.kind(literal) == z3.Z3_OP_NOT else literal
            return graph.kind(literal) == z3.Z3_OP_DISTINCT

        gates = {node: graph.clause(graph.conclusion(node)) for node in range(len(graph.nodes))
                 if graph.kind(node) == z3.Z3_OP_PR_DEF_AXIOM
                 and any(distinct_literal(literal) for literal in graph.clause(graph.conclusion(node)))}
        self.assertEqual(len(gates), 2)
        negated = next(node for node, clause in gates.items() if graph.kind(clause[0]) == z3.Z3_OP_NOT)
        positive = next(node for node in gates if node != negated)
        some_eq = next(literal for literal in gates[positive] if graph.kind(literal) == z3.Z3_OP_OR)
        distinct = next(literal for literal in gates[positive] if literal != some_eq)
        disjuncts = graph.arguments(some_eq)
        self.assertEqual(len(disjuncts), 3)

        def lemma_text(text, node):
            return text.split("private theorem def_axiom_%d " % node, 1)[1].split("\nprivate", 1)[0]

        # Z3 writes some_eq's disjuncts in the order of the distinct's pairs,
        # so each lemma is one chain of a step a pair (_distinct_pairs_chain),
        # ascribed its type, whatever the order of the clause's literals.
        arguments = graph.arguments(distinct)
        self.assertEqual([sorted(graph.arguments(disjunct)) for disjunct in disjuncts],
                         [sorted((left, right)) for index, left in enumerate(arguments) for right in arguments[index + 1:]])
        d = re.escape(proof_to_lean._formula(graph, distinct))
        chain = r"\(\(\(distinct_%s_(?:step|symm) \(distinct_%s_(?:step|symm) (?:id|distinct_ne_symm)\)\) : "
        # (not d) or (not some_eq): some_eq refuted from the decidability witness for d.
        self.assertRegex(lemma_text(text, negated), (chain % ("or", "or")) + r"%s -> _\) "
                         r"\(@Decidable\.byContradiction %s " % (d, d))
        # d or some_eq: d built from the refutation of some_eq, both literals of the clause.
        self.assertRegex(lemma_text(text, positive), r"\(_lit\d " + (chain % ("and", "and")) + r"_ -> %s\) "
                         r"_lit\d\)\)" % d)
        self.assertNotIn("cnf", text)
        # With the disjuncts in another order, the proofs are a disjunct at a
        # time, as Lean checks. (not d) or (not some_eq): Or.elim over the
        # three disjuncts, each refuted by one of the three conjuncts of d,
        # projected from the decidability witness for d. d or some_eq: the
        # three conjuncts of d, each injecting the pair's equality into one
        # disjunct of some_eq.
        reordered = copy.deepcopy(certificate)
        reordered["nodes"][some_eq]["arguments"].reverse()
        _, report = lean_test_support.check(self, source, reordered)
        self.assertNotIn("sorryAx", report)
        reordered_text = proof_to_lean.reconstruct(source, reordered)
        self.assertNotIn("distinct_", reordered_text)
        negated_text = lemma_text(reordered_text, negated)
        self.assertEqual(negated_text.count("Or.elim _tail"), 2)
        self.assertEqual(sorted(re.findall(r"\(fun _eq => \(((?:And\.(?:left|right) \()+)@Decidable\.byContradiction",
                                           negated_text)),
                         ["And.left (", "And.left (And.right (", "And.right (And.right ("])
        positive_text = lemma_text(reordered_text, positive)
        self.assertEqual(positive_text.count("And.intro"), 2)
        self.assertEqual(sorted(re.findall(r"\(fun _eq => _lit\d \((Or\.in[lr](?: \(Or\.in[lr])*) _eq\)+\)", positive_text)),
                         ["Or.inl", "Or.inr (Or.inl", "Or.inr (Or.inr"])
        # Both clauses are checked against the pairs. The positive clause with a
        # single pair equality instead of some_eq is short of two pairs; the
        # negated clause with d in place of (not d) has the wrong polarity; a
        # negated clause over a disjunction with an equality that is no pair of
        # the distinct, the asserted (= a d), is appended as one more def-axiom.
        not_distinct, not_some_eq = gates[negated] if graph.arguments(gates[negated][0]) == (distinct,) else gates[negated][::-1]
        foreign = next(node for node in range(some_eq) if graph.kind(node) == z3.Z3_OP_EQ
                       and graph.is_term(graph.arguments(node)[0]) and node not in disjuncts)
        nodes = certificate["nodes"]
        appended = [
            {"declaration": nodes[some_eq]["declaration"], "arguments": list(disjuncts[:2]) + [foreign]},
            {"declaration": nodes[not_some_eq]["declaration"], "arguments": [len(nodes)]},
            {"declaration": nodes[graph.conclusion(negated)]["declaration"], "arguments": [not_distinct, len(nodes) + 1]},
            {"declaration": nodes[negated]["declaration"], "arguments": [len(nodes) + 2]},
        ]
        for tamper, failing in [
            (lambda tampered: tampered["nodes"][graph.conclusion(positive)].update(arguments=[distinct, disjuncts[0]]), positive),
            (lambda tampered: tampered["nodes"][graph.conclusion(negated)].update(arguments=[distinct, not_some_eq]), negated),
            (lambda tampered: (tampered["nodes"].extend(appended),
                               tampered["rule_counts"].update({"def-axiom": tampered["rule_counts"]["def-axiom"] + 1})),
             len(nodes) + 3),
        ]:
            tampered = copy.deepcopy(certificate)
            tamper(tampered)
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError,
                                        "invalid def-axiom clause at node %d" % failing):
                proof_to_lean.reconstruct(source, tampered)

    def test_one_argument_distinct_renders_as_true(self):
        # Z3 rewrites (distinct a) to true; the rendering mentions no argument,
        # so the lemma unfolds none (unfold fails on a name that does not occur).
        for source in UF_ONE_ARGUMENT_DISTINCT.values():
            for export in (proof_certificate.export_clause_log_certificate, proof_certificate.export_certificate):
                with self.subTest(source=source, export=export.__name__):
                    certificate = export(source)
                    graph = proof_to_lean._validate_graph(source, certificate)
                    trivial = [node for node in range(len(graph.nodes)) if proof_to_lean._trivial_distinct(graph, node)]
                    self.assertEqual(len(trivial), 1)
                    reachable, theory = proof_to_lean._reachable(graph, trivial[0])
                    self.assertEqual((reachable, theory), ({trivial[0]}, False))
                    text = proof_to_lean.reconstruct(source, certificate)
                    self.assertIn("def formula_%d (_atoms : Nat -> Prop)%s : Prop := True\n" % (
                        trivial[0], proof_to_lean._UF_BINDERS), text)
                    argument = graph.arguments(trivial[0])[0]
                    for line in text.splitlines():
                        if line.startswith("  unfold "):
                            self.assertNotIn(" term_%d " % argument, line + " ")

    def test_boolean_arguments_are_injected_into_the_carrier(self):
        source = UF_INPUTS["uf_bool_args"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        signatures = {(d["name"], tuple(d["domain"]), d["range"]) for d in certificate["declarations"]
                      if d["kind"] == z3.Z3_OP_UNINTERPRETED and d["domain"]}
        self.assertEqual(signatures, {("f", ("Bool",), "U"), ("g", ("U", "Bool"), "U"),
                                      ("p", ("Bool",), "Bool"), ("r", ("Bool", "U"), "Bool")})
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(graph.sorts, ("U",))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("\n  bool : Prop -> U\n", text)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UF_BINDERS, text)
        self.assertIn("-- Boolean arguments of functions and predicates are injected into _m.U by _m.bool.", text)
        # Every Boolean argument is rendered as _m.bool applied to its formula, in
        # the argument position its declaration gives it.
        applications = [node for node in range(len(graph.nodes))
                        if graph.kind(node) == z3.Z3_OP_UNINTERPRETED and "Bool" in graph.decl(node).domain]
        self.assertTrue(applications)
        for node in applications:
            decl = graph.decl(node)
            expected = ", ".join(
                "(_m.bool (formula_%d _atoms%s))" % (arg, proof_to_lean._UF_ARGUMENTS) if sort == "Bool"
                else "(term_%d _atoms%s)" % (arg, proof_to_lean._UF_ARGUMENTS)
                for arg, sort in zip(graph.arguments(node), decl.domain))
            family = "_m.funs" if decl.range == "U" else "_m.preds"
            self.assertRegex(text, r"%s \d+ \[%s\]" % (family, re.escape(expected)))
        self.assertNotIn("_m.bool True", text)   # true and false are formulas like any other
        self.assertIn("(_m.bool (formula_", text)
        self.assertNotIn("Rat", text)
        # Every grind lemma offers the two cases of each Boolean argument it
        # reaches, since Z3's egraph assigns every such argument true or false.
        lemmas = [block for block in text.split("\nprivate theorem ")[1:] if "grind" in block]
        self.assertTrue(lemmas)
        for block in lemmas:
            unfolded = set(re.search(r"\n  unfold (.*)\n", block).group(1).split())
            expected = {arg for node in applications
                        if ("term_%d" if graph.is_term(node) else "formula_%d") % node in unfolded
                        for arg, sort in zip(graph.arguments(node), graph.decl(node).domain)
                        if sort == "Bool" and graph.kind(arg) not in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE)}
            found = {int(name) for name in re.findall(r"have _b(\d+) : Or \(", block)}
            self.assertEqual(found, expected, block[:200])
        # A Bool argument position is checked like any other: swapping the
        # arguments of r, or declaring f over the sort, leaves the graph ill-sorted.
        r = next(node for node in applications if graph.decl(node).name == "r")
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][r]["arguments"] = list(reversed(tampered["nodes"][r]["arguments"]))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(source, tampered)
        tampered = copy.deepcopy(certificate)
        for declaration in _declarations(tampered, lambda d: d["name"] == "f" and d["kind"] == z3.Z3_OP_UNINTERPRETED):
            declaration["domain"] = ["U"]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(source, tampered)
        # The binder requires the input's signature: a certificate for the same
        # text with f declared over the sort cannot be bound to this input.
        rebound = source.replace("(declare-fun f (Bool) U)", "(declare-fun f (U) U)")
        for application, replacement in (("(f q)", "(f a)"), ("(f true)", "(f a)"),
                                         ("(f (p q))", "(f b)"), ("(f (p true))", "(f b)")):
            rebound = rebound.replace(application, replacement)
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not match the original input"):
            proof_to_lean.reconstruct(rebound, dict(certificate, source_smt2=rebound))
        # A predicate over Bool alone goes through the clause log as well: the
        # euf solver sees it once the frontend's tactic preamble is bypassed.
        certificate = proof_certificate.export_clause_log_certificate(
            "(declare-fun p (Bool) Bool)(declare-const q Bool)(assert (p q))(assert (not (p q)))")
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertEqual({d["name"] for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {"p", "q"})

    def test_boolean_predicates_without_a_sort_use_the_carrier_encoding(self):
        source = BOOLEAN_PREDICATE_INPUTS["bp_nested"]
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "Proof"})
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(graph.sorts, ())
        self.assertTrue(graph.uninterpreted)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UF_BINDERS, text)
        self.assertIn("-- No uninterpreted sort: the type _m.U carries only the Boolean arguments of the predicates.",
                      text)
        self.assertIn("-- Boolean arguments of functions and predicates are injected into _m.U by _m.bool.", text)
        self.assertNotIn("-- Uninterpreted sort", text)
        # Every application is a predicate over injected Boolean arguments; the
        # element and function families are never applied, and nothing is a term.
        applications = [node for node in range(len(graph.nodes))
                        if graph.kind(node) == z3.Z3_OP_UNINTERPRETED and graph.decl(node).domain]
        self.assertTrue(applications)
        for node in applications:
            expected = ", ".join("(_m.bool (formula_%d _atoms%s))" % (arg, proof_to_lean._UF_ARGUMENTS)
                                 for arg in graph.arguments(node))
            self.assertRegex(text, r"_m\.preds \d+ \[%s\]" % re.escape(expected))
        self.assertNotRegex(text, r"_m\.elems \d|_m\.funs \d|\bterm_\d")
        self.assertNotIn("Rat", text)
        # Congruence through a Boolean argument is congrArg over _m.bool via propext.
        self.assertGreaterEqual(certificate["rule_counts"]["monotonicity"], 3)
        self.assertIn("(Iff.of_eq (congrArg (_m.preds ", text)
        self.assertIn("(congrArg _m.bool (propext ", text)
        # The fragment must be qf_uf and nothing else: relabeling is rejected both
        # ways, and the input must declare the predicates with these signatures.
        for fragment in ("propositional", "qf_lra"):
            relabeled = copy.deepcopy(certificate)
            relabeled["fragment"] = fragment
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "only qf_uf, qf_uflra, qf_uflia, and qf_uflira certificates"):
                proof_to_lean.reconstruct(source, relabeled)
        tampered = copy.deepcopy(certificate)
        for declaration in _declarations(tampered, lambda d: d["name"] == "r" and d["kind"] == z3.Z3_OP_UNINTERPRETED):
            declaration["domain"] = ["U"]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort"):
            proof_to_lean.reconstruct(source, tampered)
        rebound = source.replace("(declare-fun r (Bool) Bool)", "(declare-fun r (Bool Bool) Bool)")
        rebound = rebound.replace("(r (r p))", "(r p p)").replace("(r (r q))", "(r q q)")
        rebound = rebound.replace("(r q)", "(r q q)").replace("(r p)", "(r p p)")
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(rebound, dict(certificate, source_smt2=rebound))
        # A Boolean-variable input with the same text shape binds nothing: the
        # certificate's predicates are not the input's atoms.
        atoms = source.replace("(declare-fun r (Bool) Bool)", "(declare-const rp Bool)").replace(
            "(declare-fun s (Bool Bool) Bool)", "(declare-const sq Bool)")
        atoms = re.sub(r"\(r \(r [pq]\)\)", "rp", atoms)
        atoms = re.sub(r"\(s [pq] \(r [pq]\)\)", "sq", atoms)
        atoms = re.sub(r"\(r [pq]\)", "rp", atoms)
        self.assertNotIn("(r ", atoms)
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(atoms, dict(certificate, source_smt2=atoms))

    def test_level_zero_units_inside_boolean_arguments(self):
        source = UF_INPUTS["uf_bool_args_units"]
        # The raw log keeps (f q) and (r s b) as written next to the units q
        # and (not s) (the frontend's tactic preamble used to substitute the
        # units and introduce the phantom k!0), and assumes the constants true
        # and (not false) as unit clauses.
        log = proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(),
                                              proof_certificate._assertion_commands(source))
        for text in ("(f q)", "(r s b)", "(r false b)", "(assume q)", "(assume (not s))",
                     "(assume true)", "(assume (not false))"):
            self.assertIn(text, log)
        self.assertNotIn("!", log)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        hints = [graph.decl(node).parameters for node in _th_lemma_nodes(certificate)]
        # Every assumption matches an assertion, so no cnf lemma bridges one;
        # the euf lemmas carry the unit into the congruence (r s b) = (r false b)
        # and the constant units leave no trace in the certificate.
        self.assertEqual(set(hints), {("euf",)})
        self.assertNotIn("k!", json.dumps(certificate))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("(_m.bool (formula_", text)

    def test_quoted_sort_names_are_kept(self):
        source = ("(declare-sort |my sort| 0)(declare-fun a () |my sort|)(declare-fun b () |my sort|)"
                  "(declare-fun f (|my sort|) |my sort|)(assert (= a b))(assert (not (= (f a) (f b))))")
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertIn("my sort", {d["range"] for d in certificate["declarations"]})
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn('-- Uninterpreted sort "my sort" is the type _m.U', text)
        # No quoting bar; the bars of first's alternatives (an euf lemma's congruence path, then grind) aside.
        self.assertNotIn("|", text.replace("\n    | (", "\n"))

    def test_several_sorts_share_one_lean_carrier(self):
        # The certificate keeps every sort name, so the proof graph is checked
        # to be well-sorted in Python; Lean sees one type _m.U for all of them.
        source = UF_INPUTS["uf_two_sorts"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        signatures = {(d["name"], tuple(d["domain"]), d["range"]) for d in certificate["declarations"]
                      if d["kind"] == z3.Z3_OP_UNINTERPRETED and d["domain"]}
        self.assertEqual(signatures, {("f", ("A",), "B"), ("g", ("B", "A"), "A"), ("p", ("B",), "Bool")})
        equalities = {tuple(d["domain"]) for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_EQ}
        self.assertIn(("B", "B"), equalities)
        self.assertTrue(all(len(set(domain)) == 1 for domain in equalities))
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(graph.sorts, ("A", "B"))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn('-- Uninterpreted sorts "A", "B" are the one type _m.U', text)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UF_BINDERS, text)
        # Every element, application, and equality is over _m.U, whatever its sort.
        self.assertEqual(text.count(" : _m.U := "), sum(graph.is_term(node) for node in range(len(graph.nodes))))
        self.assertNotIn("Rat", text)

        def mutate(predicate, **changes):
            mutated = copy.deepcopy(certificate)
            for declaration in _declarations(mutated, predicate):
                declaration.update(changes)
            return mutated

        is_f = lambda d: d["name"] == "f" and d["kind"] == z3.Z3_OP_UNINTERPRETED
        is_g = lambda d: d["name"] == "g" and d["kind"] == z3.Z3_OP_UNINTERPRETED
        is_b = lambda d: d["name"] == "b" and d["kind"] == z3.Z3_OP_UNINTERPRETED
        is_eq_b = lambda d: d["kind"] == z3.Z3_OP_EQ and d["domain"] == ["B", "B"]
        for mutated, message in [
            # Equality and distinct compare terms of one sort; functions and predicates
            # take arguments of the uninterpreted sorts, Bool, and Real (never Proof),
            # and every application must be well-sorted.
            (mutate(is_eq_b, domain=["A", "B"]), "cannot mix argument sorts"),
            (mutate(is_f, domain=["B"]), "wrong argument sort"),
            (mutate(is_f, domain=["Bool"]), "wrong argument sort"),
            (mutate(is_f, domain=["Real"]), "wrong argument sort"),
            (mutate(is_f, domain=["Proof"]), "unsupported uninterpreted-sort declaration"),
            (mutate(is_g, domain=["A", "B"]), "wrong argument sort"),
            (mutate(is_g, range="B"), "wrong argument sort"),
            (mutate(is_b, range="A"), "wrong argument sort"),
            (mutate(is_f, kind=z3.Z3_OP_ITE, name="if", domain=["Bool", "A", "B"]), "invalid uninterpreted-sort ite"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(source, mutated)
        # Collapsing the two sorts inside the certificate itself is rejected: the
        # certificate must name the input's sorts, and only Lean collapses them.
        collapsed = copy.deepcopy(certificate)
        for declaration in collapsed["declarations"]:
            declaration["range"] = "A" if declaration["range"] == "B" else declaration["range"]
            declaration["domain"] = ["A" if sort == "B" else sort for sort in declaration["domain"]]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "sort does not match the original input"):
            proof_to_lean.reconstruct(source, collapsed)
        # A one-sort certificate cannot be bound to a two-sort input with the same symbols.
        one_sort = re.sub(r"\bB\b", "A", source.replace("(declare-sort B 0)\n", ""))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "sort does not match the original input"):
            proof_to_lean.reconstruct(one_sort, dict(certificate, source_smt2=one_sort))

    def test_symbols_bind_by_signature(self):
        # A function and a constant may not share a name, and two declarations
        # of one function name cannot both be bound to the input's symbol.
        source = "(declare-sort U 0)(declare-fun f (U) U)(declare-fun a () U)(assert (not (= (f a) (f a))))"
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        element = next(i for i in range(len(graph.nodes)) if graph.decl(i).name == "a")

        def with_extra_declaration(domain, arguments):
            extra = copy.deepcopy(certificate)
            extra["declarations"].append({"kind": z3.Z3_OP_UNINTERPRETED, "name": "f", "domain": domain,
                                          "range": "U", "parameters": []})
            extra["nodes"].append({"declaration": len(extra["declarations"]) - 1, "arguments": arguments})
            return extra

        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "two sorts"):
            proof_to_lean.reconstruct(source, with_extra_declaration([], []))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "ambiguous function symbol"):
            proof_to_lean.reconstruct(source, with_extra_declaration(["U"], [element]))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "ambiguous function symbol"):
            proof_to_lean.reconstruct(source, with_extra_declaration(["U", "U"], [element, element]))
        # Z3 accepts one name with two signatures; the certificate binds by name, so
        # the frontend rejects such inputs, in the exporter and inside the binder.
        overloaded = ("(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)(declare-fun f (U U) U)"
                      "(assert (not (= (f a) (f a))))(assert (= (f a a) a))")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "several signatures: f"):
            proof_certificate.export_clause_log_certificate(overloaded)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "several signatures: f"):
            proof_to_lean.reconstruct(overloaded, dict(certificate, source_smt2=overloaded))

    def test_overloaded_symbols_cannot_rebind_a_certificate(self):
        # Z3 tells apart (declare-fun c () A) from (declare-fun c () B); a certificate
        # names symbols without their sorts. Binding the honest refutation of a
        # one-sort input to this satisfiable two-sort input, whose assertions print
        # identically, must fail at every layer: the sort set, the frontend, and
        # the binder's own signature checks.
        satisfiable = """\
(set-logic QF_UF)
(declare-sort A 0)
(declare-sort B 0)
(declare-fun c () A)
(declare-fun c () B)
(declare-fun h (A) B)
(declare-fun p (A) Bool)
(declare-fun p (B) Bool)
(assert (= (h (as c A)) (as c B)))
(assert (p (as c A)))
(assert (not (p (h (as c A)))))
(check-sat)
"""
        unsat = """\
(set-logic QF_UF)
(declare-sort A 0)
(declare-fun c () A)
(declare-fun h (A) A)
(declare-fun p (A) Bool)
(assert (= (h c) c))
(assert (p c))
(assert (not (p (h c))))
(check-sat)
"""
        certificate = proof_certificate.export_clause_log_certificate(unsat)
        self.assertEqual([str(a) for a in proof_certificate.parse_assertions(unsat, z3.Context())[0]],
                         [str(a) for a in z3.parse_smt2_string(proof_certificate._assertion_commands(satisfiable))])
        rebound = dict(certificate, source_smt2=satisfiable)
        padded = copy.deepcopy(rebound)
        padded["declarations"].append({"kind": z3.Z3_OP_UNINTERPRETED, "name": "unused", "domain": [],
                                       "range": "B", "parameters": []})
        # An unused declaration cannot pad the certificate's sort set to {A, B}.
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unused declaration"):
            proof_to_lean.reconstruct(satisfiable, padded)
        # The frontend rejects the overloaded input before any binding.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "several signatures"):
            proof_to_lean.reconstruct(satisfiable, rebound)
        # Even if it did not, the one-sort certificate does not know sort B.
        parsed = z3.parse_smt2_string(proof_certificate._assertion_commands(satisfiable))
        with patch.object(proof_to_lean, "parse_assertions", return_value=(parsed, "qf_uf")):
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "sort does not match"):
                proof_to_lean.reconstruct(satisfiable, rebound)
        # And a certificate that knows both sorts sees the overloaded name itself.
        source = UF_INPUTS["uf_two_sorts"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        overloaded = source.replace("(check-sat)", "(declare-fun b () A)\n(assert (= (as b A) a1))\n(check-sat)")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "several signatures: b"):
            proof_to_lean.reconstruct(overloaded, dict(certificate, source_smt2=overloaded))
        parsed = z3.parse_smt2_string(proof_certificate._assertion_commands(overloaded))
        with patch.object(proof_to_lean, "parse_assertions", return_value=(parsed, "qf_uf")):
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "several signatures: b"):
                proof_to_lean.reconstruct(overloaded, dict(certificate, source_smt2=overloaded))
        # Every bound symbol must carry the input's full signature: swapping the
        # two sorts throughout a two-sort certificate keeps the graph well-sorted
        # and the sort set unchanged, and is still rejected.
        swapped = copy.deepcopy(certificate)
        for declaration in swapped["declarations"]:
            swap = {"A": "B", "B": "A"}
            declaration["range"] = swap.get(declaration["range"], declaration["range"])
            declaration["domain"] = [swap.get(sort, sort) for sort in declaration["domain"]]
        self.assertEqual(proof_to_lean._validate_graph(source, swapped).sorts, ("A", "B"))
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "signature does not match"):
            proof_to_lean.reconstruct(source, swapped)

    def test_tautological_disjunctions_are_facts_of_the_prover(self):
        # A disjunction holding a disjunct and its negation is true by
        # excluded middle, and no gate propagates into it: the search split
        # on a leaf for each one, both cases going on to the next. Proving
        # a conjunction with k clauses (or (not A) A) from the one Z3's
        # rewriter leaves without them took 2^k cases (the search gave up
        # from seven); they are facts of the proof now, and no case.
        def sides(tautologies, clauses=24):
            leaf = [("leaf", index, "_atom%d" % index) for index in range(2 * clauses)]
            kept = [("or", ("not", leaf[2 * i]), leaf[2 * i + 1]) for i in range(clauses)]
            every = list(kept)
            for i in range(tautologies):
                every.insert(3 * i, ("or", ("not", leaf[2 * i]), leaf[2 * i]))
            nested = functools.reduce(lambda left, right: ("and", left, right), every)
            return leaf, nested, ("and",) + tuple(kept)

        # With links (the rewrites: _leaf_equivalence, _normalized_rewrite)
        # an implication is a refutation of its negated target; without,
        # the target is proved directly.
        for links in (False, True):
            steps = {}
            for tautologies in (4, 8, 16):
                leaf, nested, flat = sides(tautologies)
                prover = proof_to_lean._PropositionalProver(nested, flat, classical=True, links=links)
                self.assertEqual(len(prover.tautologies), tautologies)
                lines = prover.equivalence(nested, flat)
                self.assertIsNotNone(lines, (links, tautologies))
                text = "\n".join(lines)
                self.assertNotIn("refine (Or.elim", text)  # no case analysis at all
                self.assertEqual(text.count(":= (Or.elim (Classical.em _atom"), tautologies)
                self.assertEqual("refine Classical.byContradiction" in text, links)
                steps[tautologies] = prover.steps
            self.assertLess(steps[16], steps[4] + 100, (links, steps))
            # A clause that is no tautology is still needed: no proof without it.
            leaf, nested, flat = sides(4)
            prover = proof_to_lean._PropositionalProver(nested, flat[:-1], classical=True, links=links)
            self.assertIsNone(prover.equivalence(nested, flat[:-1]))
        # The disjunct and its negation at any positions of a wider disjunction.
        a, b = leaf[0], leaf[1]
        wide = ("or", a, b, ("not", a))
        prover = proof_to_lean._PropositionalProver(wide, ("true",), classical=True)
        self.assertEqual(prover.tautologies, [(wide, True, "(Or.elim (Classical.em _atom0) (fun _g => (Or.inl _g)) "
                                               "(fun _g => (Or.inr (Or.inr _g))))")])
        self.assertIsNotNone(prover.implication(("true",), wide))
        # Without classical mode a leaf has no excluded middle: no fact.
        self.assertEqual(proof_to_lean._PropositionalProver(wide, ("true",)).tautologies, [])
        # A prover that only refutes (the cnf lemmas) does not look for them.
        prover = proof_to_lean._PropositionalProver(wide, ("not", wide), classical=True)
        self.assertIsNotNone(prover.refutation(("not", wide), [(wide, "_h")]))
        self.assertIsNone(prover._tautologies)

    def test_regrouping_rewrites_are_proved_by_their_structure(self):
        # QF_UF QG-classification (smtlib-sample qg5): an assertion that is
        # a five-way disjunction of 25-clause conjunctions over the
        # equalities of an operation table, written as binary gates, is
        # logged flattened and without its tautologous clauses, and the
        # rewrite between the two went to grind over the unfolded sides,
        # which ran out of the heartbeats (five of the seven iso_* files,
        # 0.5 to 3 MB of Lean, failed after 20 to 85 s). The rewrite is now
        # first proved by the Boolean structure of its sides, the equalities
        # opaque and the goal folded.
        def rewrites(disjuncts, clauses):
            """The certificate's graph and its rewrite lemmas by name."""
            source = regrouped_gates_instance(disjuncts, clauses)
            certificate = proof_certificate.export_clause_log_certificate(source)
            text = proof_to_lean.reconstruct(source, certificate)
            return proof_to_lean._validate_graph(source, certificate), {
                re.search(r"private theorem (rewrite_\d+) ", block).group(1): block
                for block in text.split("\n\n") if "private theorem rewrite_" in block}

        def structural(disjuncts, clauses):
            """The rewrites of the instance with a structural attempt (however Z3 splits the logged clause)."""
            graph, lemmas = rewrites(disjuncts, clauses)
            proved = structural_rewrites("\n\n".join(lemmas.values()))
            self.assertTrue(proved, (disjuncts, clauses))
            return graph, {name: block for name, block in lemmas.items() if block in proved}

        graph, proved = structural(5, 15)
        tactic = re.escape(proof_to_lean._theory_tactic(graph))
        for block in proved.values():
            self.assertIn(" := by\n  first\n    | (refine Iff.intro (fun (_f1 : (formula_", block)
            self.assertNotIn("refine (Or.elim (Classical.em", block)  # no case on an equality
            # The theory tactic over the unfolded sides stays the fallback
            # (an unfold of more than _UNFOLD_LINE_NAMES names goes on over
            # lines of names at column 9).
            self.assertRegex(block, r"\n    \| \(unfold [^\n]*(?:\n {9}[\w ]+)*\n       %s\)$" % tactic)
        # The tautologous clauses are facts.
        self.assertIn(":= (Or.elim (Classical.em (formula_", "".join(proved.values()))
        # The proof grows with the rewrite, not faster.
        sizes = [sum(block.count("\n") for block in structural(5, clauses)[1].values()) for clauses in (20, 40, 80)]
        self.assertLess(sizes[1], 2.2 * sizes[0], sizes)
        self.assertLess(sizes[2], 2.2 * sizes[1], sizes)
        # Up to _NORMALIZED_REWRITE_ATOMS equalities a rewrite goes to the theory tactic alone, as before.
        with patch.object(proof_to_lean, "_NORMALIZED_REWRITE_ATOMS", 10 ** 6):
            lemmas = rewrites(5, 15)[1]
        for name in proved:
            self.assertNotIn("first", lemmas[name])
            self.assertRegex(lemmas[name], r" := by\n  unfold [^\n]*(?:\n {9}[\w ]+)*\n  %s$" % tactic)
        # The benchmark itself: three such rewrites.
        source = (_EXAMPLES / "data" / "QF_UF_QG_iso_brn041.smt2").read_text()
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.assertEqual(len(structural_rewrites(text)), 3)
        self.assertNotIn("refine (Or.elim (Classical.em", text)


class TestLegacyProofObjectValidation(unittest.TestCase):
    """QF_UF certificates from the smt core's proof object: equality rules over the carrier, without Lean."""

    @classmethod
    def setUpClass(cls):
        cls.source = UF_INPUTS["uf_congruence"]
        cls.certificate = proof_certificate.export_certificate(cls.source)
        cls.graph = proof_to_lean._validate_graph(cls.source, cls.certificate)
        cls.terms, _ = proof_to_lean._bind_input(cls.source, cls.graph, "qf_uf")

    def nodes(self, kind, graph=None):
        graph = self.graph if graph is None else graph
        return [node for node in range(len(graph.nodes)) if graph.kind(node) == kind]

    def term_steps(self, kind, graph=None):
        """Proof nodes of this rule whose conclusion relates terms of the sort."""
        graph = self.graph if graph is None else graph
        return [node for node in self.nodes(kind, graph)
                if graph.is_term(graph.arguments(graph.conclusion(node))[0])]

    def test_equality_steps_become_eq_terms(self):
        certificate, graph, terms = self.certificate, self.graph, self.terms
        self.assertEqual(certificate["fragment"], "qf_uf")
        counts = certificate["rule_counts"]
        # Conflict resolution proves every equality: no theory lemma is left to grind.
        self.assertNotIn("th-lemma", counts)
        for rule in ("monotonicity", "rewrite", "mp"):
            self.assertIn(rule, counts)
        self.assertEqual(graph.sorts, ("U",))
        text = proof_to_lean.reconstruct(self.source, certificate)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop)" + proof_to_lean._UF_BINDERS, text)
        # Congruence through a function goes through the equality of its
        # argument list, through a predicate it yields an Iff.
        self.assertRegex(text, r"\(congrArg \(_m\.funs \d+\) \(congr \(congrArg List\.cons ")
        self.assertRegex(text, r"\(Iff\.of_eq \(congrArg \(_m\.preds \d+\) \(congr \(congrArg List\.cons ")
        self.assertIn("(Eq.refl (term_", text)  # an unchanged argument
        self.assertNotIn("ite_congr_classical", text)  # stated only when an ite term is rewritten
        # The identity rewrite the legacy core records for each assertion is
        # Iff.refl in place; the other rewrites are grind lemmas.
        identity = [node for node in self.nodes(z3.Z3_OP_PR_REWRITE)
                    if len({terms[side] for side in graph.arguments(graph.conclusion(node))}) == 1]
        self.assertTrue(identity)
        self.assertEqual(text.count("private theorem rewrite_"), counts["rewrite"] - len(identity))
        for node in identity:
            side = graph.arguments(graph.conclusion(node))[0]
            self.assertIn("    (Iff.refl %s)" % proof_to_lean._formula(graph, side), text)
            self.assertNotIn("rewrite_%d " % node, text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)
        # Boolean transitivity stays Iff.trans.
        source = UF_INPUTS["uf_two_sorts"]
        certificate = proof_certificate.export_certificate(source)
        self.assertIn("trans", certificate["rule_counts"])
        self.assertIn("(Iff.trans _step_", proof_to_lean.reconstruct(source, certificate))
        # A chain of equalities over the sort: trans and trans* compose
        # Eq.trans, symm is Eq.symm.
        source = LEGACY_UF_INPUTS["uf_rewritten_ite"]
        certificate = proof_certificate.export_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertTrue(self.term_steps(z3.Z3_OP_PR_TRANSITIVITY, graph))
        self.assertIn("(Eq.trans _step_", proof_to_lean.reconstruct(source, certificate))
        source = UF_INPUTS["uf_chained_equality"]
        certificate = proof_certificate.export_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertTrue(self.term_steps(z3.Z3_OP_PR_TRANSITIVITY_STAR, graph))
        self.assertTrue(self.term_steps(z3.Z3_OP_PR_SYMMETRY, graph))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("(Eq.trans _step_", text)
        self.assertIn("(Eq.symm _step_", text)
        source = UF_INPUTS["uf_diamond"]
        certificate = proof_certificate.export_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertTrue(self.term_steps(z3.Z3_OP_PR_TRANSITIVITY_STAR, graph))
        self.assertIn("(Eq.trans _step_", proof_to_lean.reconstruct(source, certificate))

    def tampered(self, certificate=None):
        certificate = copy.deepcopy(self.certificate if certificate is None else certificate)

        def declaration(kind, name, domain, range_name="Bool"):
            raw = {"kind": kind, "name": name, "domain": list(domain), "range": range_name, "parameters": []}
            if raw not in certificate["declarations"]:
                certificate["declarations"].append(raw)
            return certificate["declarations"].index(raw)

        def node(decl, arguments):
            certificate["nodes"].append({"declaration": decl, "arguments": list(arguments)})
            if certificate["declarations"][decl]["range"] == "Proof":
                name = certificate["declarations"][decl]["name"]
                certificate["rule_counts"][name] = certificate["rule_counts"].get(name, 0) + 1
            return len(certificate["nodes"]) - 1

        return certificate, declaration, node

    def test_tampered_equality_steps_are_rejected_before_lean(self):
        graph, terms = self.graph, self.terms
        # trans with a middle term that does not match, and symm with the wrong premise.
        rewritten = LEGACY_UF_INPUTS["uf_rewritten_ite"]
        rewritten_certificate = proof_certificate.export_certificate(rewritten)
        rewritten_graph = proof_to_lean._validate_graph(rewritten, rewritten_certificate)
        trans = self.term_steps(z3.Z3_OP_PR_TRANSITIVITY, rewritten_graph)[0]
        certificate, _, _ = self.tampered(rewritten_certificate)
        first, second, conclusion = rewritten_graph.arguments(trans)
        certificate["nodes"][trans]["arguments"] = [first, first, conclusion]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "incorrect trans premises"):
            proof_to_lean.reconstruct(rewritten, certificate)
        chained = UF_INPUTS["uf_chained_equality"]
        chained_certificate = proof_certificate.export_certificate(chained)
        chained_graph = proof_to_lean._validate_graph(chained, chained_certificate)
        # The last symm step over the sort has an earlier proof step with another conclusion.
        symm = self.term_steps(z3.Z3_OP_PR_SYMMETRY, chained_graph)[-1]
        premise = chained_graph.arguments(symm)[0]
        other = next(node for node in range(symm) if chained_graph.decl(node).range == "Proof"
                     and chained_graph.conclusion(node) != chained_graph.conclusion(premise))
        certificate, _, _ = self.tampered(chained_certificate)
        certificate["nodes"][symm]["arguments"] = [other, chained_graph.conclusion(symm)]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "incorrect symm premises|symm requires"):
            proof_to_lean.reconstruct(chained, certificate)
        # Every proof node is checked, reachable from the root or not: a
        # monotonicity step appended with the same premises but a conclusion
        # whose changed argument has no premise, or whose sides have different
        # heads, is rejected.
        elements = [n for n in range(len(graph.nodes)) if graph.is_term(n) and not graph.arguments(n)]
        # The first congruence step over the sort whose sides leave a constant unmentioned.
        mono, unrelated = next(
            (step, e) for step in self.term_steps(z3.Z3_OP_PR_MONOTONICITY) for e in elements
            if terms[e] not in {terms[arg] for side in graph.arguments(graph.conclusion(step))
                                for arg in graph.arguments(side)})
        premises = list(graph.arguments(mono)[:-1])
        left, right = graph.arguments(graph.conclusion(mono))
        certificate, declaration, node = self.tampered()
        changed = node(graph.nodes[right].declaration, [unrelated] + list(graph.arguments(right)[1:]))
        equality = node(graph.nodes[graph.conclusion(mono)].declaration, [left, changed])
        node(graph.nodes[mono].declaration, premises + [equality])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "missing an argument equivalence"):
            proof_to_lean.reconstruct(self.source, certificate)
        certificate, declaration, node = self.tampered()
        equality = node(graph.nodes[graph.conclusion(mono)].declaration, [left, elements[0]])
        node(graph.nodes[mono].declaration, premises + [equality])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "matching heads and arities"):
            proof_to_lean.reconstruct(self.source, certificate)
        # A premise-less monotonicity step between a constant and itself (never
        # emitted by Z3) is Eq.refl over the sort, not an ill-typed Iff.refl.
        certificate, declaration, node = self.tampered()
        constant = node(graph.nodes[graph.conclusion(mono)].declaration, [elements[0], elements[0]])
        trivial = node(declaration(z3.Z3_OP_PR_MONOTONICITY, "monotonicity", ["Bool"], "Proof"), [constant])
        text = proof_to_lean.reconstruct(self.source, certificate)
        step = text.split("let _step_%d " % trivial, 1)[1].split("let _step_", 1)[0]
        self.assertIn("(Eq.refl %s)" % proof_to_lean._term(graph, elements[0]), step)
        self.assertNotIn("Iff.refl", step)
        # commutativity must swap the two arguments of one application, and
        # mp needs an implication or Boolean equivalence, never a term equality.
        certificate, declaration, node = self.tampered()
        same = node(declaration(z3.Z3_OP_EQ, "=", ["Bool", "Bool"]), [graph.conclusion(mono), graph.conclusion(mono)])
        node(declaration(z3.Z3_OP_PR_COMMUTATIVITY, "commutativity", ["Bool"], "Proof"), [same])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "commutativity requires"):
            proof_to_lean.reconstruct(self.source, certificate)
        certificate, declaration, node = self.tampered()
        asserted = next(n for n in self.nodes(z3.Z3_OP_PR_ASSERTED)
                        if graph.is_term(graph.arguments(graph.conclusion(n))[0]))
        term_equality = graph.conclusion(asserted)
        node(declaration(z3.Z3_OP_PR_MODUS_PONENS, "mp", ["Proof", "Proof", "Bool"], "Proof"),
             [asserted, asserted, graph.arguments(term_equality)[1]])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong argument sort|mp requires"):
            proof_to_lean.reconstruct(self.source, certificate)

    def test_ite_distinct_and_term_rewrites(self):
        # The legacy core rewrites ite terms, states congruence through ite
        # terms and through distinct, and pairs distinct with its expansion
        # into disequalities in def-axiom clauses.
        source = LEGACY_UF_INPUTS["uf_rewritten_ite"]
        certificate = proof_certificate.export_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("rewrite", certificate["rule_counts"])
        self.assertEqual(text.count("private theorem ite_congr_classical"), 1)
        self.assertIn("(ite_congr_classical ", text)
        source = UF_INPUTS["uf_ite"]
        certificate = proof_certificate.export_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("def-axiom", certificate["rule_counts"])
        distinct_gates = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_DEF_AXIOM
                          and any(graph.kind(literal) == z3.Z3_OP_NOT
                                  and graph.kind(graph.arguments(literal)[0]) == z3.Z3_OP_DISTINCT
                                  for literal in graph.clause(graph.conclusion(node)))]
        self.assertTrue(distinct_gates)
        for node in distinct_gates:
            self.assertIn("private theorem def_axiom_%d " % node, text)
        source = UF_INPUTS["uf_ite_alldiff"]
        certificate = proof_certificate.export_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("(and_congr (not_congr (Iff.intro (fun _h => Eq.trans", text)  # congruence through distinct
        term_rewrites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                         and graph.is_term(graph.arguments(graph.conclusion(node))[0])]
        self.assertTrue(term_rewrites)
        for node in term_rewrites:
            self.assertIn("private theorem rewrite_%d " % node, text)  # a grind lemma over the terms
        self.assertIn("commutativity", proof_certificate.export_certificate(UF_INPUTS["uf_bool_args"])["rule_counts"])
        self.assertIn("(Iff.intro Eq.symm Eq.symm)",
                      proof_to_lean.reconstruct(UF_INPUTS["uf_bool_args"],
                                                proof_certificate.export_certificate(UF_INPUTS["uf_bool_args"])))


class TestLegacyUninterpretedLeanIntegration(unittest.TestCase):
    """End-to-end through the smt core's proof object: certificate, Lean reconstruction, kernel check."""

    def check(self, source):
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        text, report = lean_test_support.check(self, source, certificate)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertIn(proof_to_lean._UF_BINDERS, statement)
        return certificate, report

    def assert_standard_axioms(self, report):
        if ".unsat' does not depend on any axioms" in report:
            return  # a refutation without any rewrite needs no propext
        axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
        self.assertTrue({name.strip() for name in axioms.split(",")} <= {"propext", "Classical.choice", "Quot.sound"},
                        axioms)

    def test_documented_uf_inputs_verify_through_the_legacy_core(self):
        lean_test_support.prefetch((source, proof_certificate.export_certificate(source))
                                    for source in {**UF_INPUTS, **LEGACY_UF_INPUTS}.values())
        for name, source in {**UF_INPUTS, **LEGACY_UF_INPUTS}.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertIn("monotonicity", certificate["rule_counts"])
                self.assert_standard_axioms(report)

    def test_negated_ite_condition_input_verifies_through_the_legacy_core(self):
        _, report = self.check(UF_NEGATED_ITE_CONDITION)
        self.assert_standard_axioms(report)

    def test_one_argument_distinct_verifies_through_the_legacy_core(self):
        for name, source in UF_ONE_ARGUMENT_DISTINCT.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertIn("rewrite", certificate["rule_counts"])
                self.assert_standard_axioms(report)

    # Seeds of random_instance(seed, ite=0.4) whose unsat core has at least
    # three assertions and whose legacy refutations have the most congruence
    # steps (30 to 84 monotonicity steps, through ite terms); pinned like
    # LEARNED_CLAUSE_SEEDS in TestUninterpretedLeanIntegration.
    ITE_SEEDS = (54, 62, 137)

    def test_random_instances_through_the_legacy_core(self):
        for seed in self.ITE_SEEDS:
            source = random_instance(seed, ite=0.4)
            with self.subTest(seed=seed):
                self.assertGreaterEqual(_unsat_core_size(source), 3, "re-pick seed %d" % seed)
                certificate, report = self.check(source)
                self.assertGreaterEqual(certificate["rule_counts"]["monotonicity"], 10)
                self.assert_standard_axioms(report)
        for seed in (98,):  # random_bool_argument_instance: _m.bool arguments under congruence
            source = random_bool_argument_instance(seed)
            with self.subTest(seed=seed):
                self.assertGreaterEqual(_unsat_core_size(source), 3, "re-pick seed %d" % seed)
                certificate, report = self.check(source)
                self.assertIn("(congrArg _m.bool (propext ", proof_to_lean.reconstruct(source, certificate))
                self.assert_standard_axioms(report)

    # Seeds of random_boolean_predicate_instance(seed) whose unsat core has at
    # least three assertions and whose legacy refutations have the most
    # congruence steps through Boolean arguments.
    BOOLEAN_PREDICATE_SEEDS = (116, 245, 347)

    def test_boolean_predicates_without_a_sort_verify_through_the_legacy_core(self):
        for name, source in BOOLEAN_PREDICATE_INPUTS.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertNotIn("declare-sort", source)
                self.assertIn("monotonicity", certificate["rule_counts"])
                self.assertIn("(congrArg _m.bool (propext ", proof_to_lean.reconstruct(source, certificate))
                self.assert_standard_axioms(report)
        for seed in self.BOOLEAN_PREDICATE_SEEDS:
            source = random_boolean_predicate_instance(seed)
            with self.subTest(seed=seed):
                self.assertGreaterEqual(_unsat_core_size(source), 3, "re-pick seed %d" % seed)
                certificate, report = self.check(source)
                self.assertGreaterEqual(certificate["rule_counts"]["monotonicity"], 3)
                self.assert_standard_axioms(report)
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0), \
                patch.object(proof_to_lean, "_OUTLINE_CHUNK_STEPS", 3):
            source = BOOLEAN_PREDICATE_INPUTS["bp_ite"]
            certificate, _ = self.check(source)
            sizes = outlined_lemma_sizes(proof_to_lean.reconstruct(source, certificate))
            self.assertLessEqual(max(sizes), 3)
            self.assertEqual(sum(sizes), _proof_steps(certificate))

    def test_long_legacy_refutations_are_outlined(self):
        source = equality_diamond(7)
        certificate, report = self.check(source)
        self.assertGreater(_proof_steps(certificate), proof_to_lean._OUTLINE_PROOF_STEPS)
        self.assert_standard_axioms(report)
        sizes = outlined_lemma_sizes(proof_to_lean.reconstruct(source, certificate))
        self.assertGreater(len(sizes), 1)
        self.assertLessEqual(max(sizes), proof_to_lean._OUTLINE_CHUNK_STEPS)
        self.assertEqual(sum(sizes), _proof_steps(certificate))

    def test_small_chunks_cut_every_legacy_lemma_shape(self):
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0), \
                patch.object(proof_to_lean, "_OUTLINE_CHUNK_STEPS", 3):
            for name in ("uf_ite", "uf_bool_args", "uf_diamond"):
                source = UF_INPUTS[name]
                with self.subTest(name=name):
                    certificate, _ = self.check(source)
                    sizes = outlined_lemma_sizes(proof_to_lean.reconstruct(source, certificate))
                    self.assertLessEqual(max(sizes), 3)
                    self.assertEqual(sum(sizes), _proof_steps(certificate))


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestUninterpretedLeanIntegration(unittest.TestCase):
    """End-to-end: z3 clause log, certificate, Lean reconstruction, kernel check."""

    def test_both_queries_of_an_incremental_input_are_certified(self):
        # z3test 3732.smt2 asks check-sat and then check-sat-using over the
        # same assertions; each query is certified on its own.
        from test_proof_to_lean import INCREMENTAL_INPUTS
        source, _ = INCREMENTAL_INPUTS["3732"]
        for query in (0, 1):
            with self.subTest(query=query):
                certificate, report = self.check(source, query)
                self.assertEqual(certificate["query"], query)
                self.assertEqual(len(certificate["assertions"]), 2)
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def check(self, source, query=None):
        certificate = proof_certificate.export_clause_log_certificate(source, query=query)
        self.assertEqual(certificate["fragment"], "qf_uf")
        text, report = lean_test_support.check(self, source, certificate)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertNotIn("_hyp", statement)
        self.assertIn(proof_to_lean._UF_BINDERS, statement)
        return certificate, report

    def test_trimmed_logs_over_a_declared_sort_verify(self):
        # Logs from 4 KB up are trimmed natively; the trimmer prints the
        # input's (declare-sort U 0), which the dependency core rejected, so
        # every large QF_UF log fell back to the untrimmed replay (z3test's
        # NEQ004_size4: 47,038 resolution steps instead of 16,643, twice the
        # Lean time). The threshold is lowered so a small input is trimmed;
        # warnings are errors, so a fallback would fail the test.
        trimmed = []
        original = proof_clause_log.trim_clause_log

        def trim(*args, **kwargs):
            trimmed.append(original(*args, **kwargs))
            return trimmed[-1]

        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0), \
                patch.object(proof_clause_log, "trim_clause_log", trim), warnings.catch_warnings():
            warnings.simplefilter("error")
            certificate, report = self.check(equality_diamond(3))
        self.assertEqual(len(trimmed), 1)
        self.assertTrue(trimmed[0].startswith("(declare-sort U 0)\n"))
        self.assertIn("(deps ", trimmed[0])
        self.assertIn("th-lemma", certificate["rule_counts"])
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def test_moderate_logs_are_trimmed_by_default(self):
        # SMT-LIB QF_UF 2018-Goel-hwbench/QF_UF_train-gate.6.prop1_ab_reg_max:
        # a 32 KB clause log, below the former 1 MB trimming threshold, whose
        # replay certified the whole search (2,254 nodes, 711 KB of Lean)
        # where the final conflict needs a sixth of it. The default export
        # trims it now; warnings are errors, so a fallback would fail.
        source = (_EXAMPLES / "data" / "QF_UF_train-gate.6.prop1_ab_reg_max.smt2").read_text()
        logs, original = [], proof_clause_log.trim_clause_log

        def trim(z3_executable, text, timeout=None, memory=None):
            logs.append((text, original(z3_executable, text, timeout, memory)))
            return logs[-1][1]

        with patch.object(proof_clause_log, "trim_clause_log", trim), warnings.catch_warnings():
            warnings.simplefilter("error")
            certificate, report = self.check(source)
        self.assertEqual(len(logs), 1)
        log, core = logs[0]
        self.assertTrue(proof_clause_log._TRIM_THRESHOLD <= len(log) < 1_000_000, len(log))
        self.assertIn("(deps ", core)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", float("inf")):
            untrimmed = proof_certificate.export_clause_log_certificate(source)
        self.assertLess(3 * len(certificate["nodes"]), len(untrimmed["nodes"]))
        self.assertLess(certificate["rule_counts"]["th-lemma"], untrimmed["rule_counts"]["th-lemma"])

    @lean_test_support.slow("QF_UF NEQ004_size4, 21 MB of Lean, about 90 s at 5.5 GB")
    def test_large_certificates_verify_under_the_memory_cap(self):
        # SMT-LIB QF_UF NEQ/NEQ004_size4 (16 KB): 20,634 proof steps, 13,700
        # declarations, 21 MB of Lean. With the interpretation as five
        # parameters of every declaration and parallel elaboration, Lean ran
        # past the 8 GB --memory cap of check_lean.sh ("(kernel) excessive
        # memory consumption"; above 11 GB without it). One structure argument
        # and serial elaboration brought it to about 7 GB, and propagation
        # proofs for its twelve cnf lemmas, which each unfolded the whole
        # assertion into grind, to about 5.5 GB in 80 s. Lean runs once here
        # (self.check would run it twice), on the text with the grind
        # fallbacks of those twelve lemmas dropped: a propagation proof Lean
        # rejected would otherwise pass by the fallback and give the
        # headroom back unnoticed. Lean never reaches a fallback whose
        # attempt succeeds, so the check costs what the shipped text costs.
        source = (_EXAMPLES / "data" / "QF_UF_NEQ004_size4.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertGreater(_proof_steps(certificate), 20000)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertGreater(len(text), proof_to_lean._SERIAL_ELABORATION_CHARS)
        self.assertIn("\nset_option Elab.async false\n", text)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        # Twelve cnf lemmas until upstream 1d1e75344 (#11737, 2026-11-17), which restored solve_eqs' occurrence counting; thirteen since (9.3 MB of Lean, verified
        # in 80 s at a 3.2 GB peak on 2026-12-07).
        self.assertEqual(len(cnf), 13)
        for node in cnf:
            lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            structural = lemma.partition("\n  first\n")[2].split("\n    | (unfold ")[0]
            self.assertIn("refine Classical.byContradiction ?_\n", structural)
        cnf_heads = tuple("private theorem th_lemma_%d " % node for node in cnf)
        blocks, dropped = [], 0
        for block in text.split("\n\n"):
            if any(head in block for head in cnf_heads):
                block, count = re.subn(r"\n    \| \(unfold [^\n]*\n       grind \(splits := 64\)\)", "", block)
                dropped += count
            blocks.append(block)
        self.assertEqual(dropped, len(cnf))
        checked = "\n\n".join(blocks)
        # The statement checks of self.check: one hypothesis per assertion.
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertNotIn("_hyp", statement)
        self.assertIn(proof_to_lean._UF_BINDERS, statement)
        namespace = "Z3Proofs.NativeCertificate.p" + hashlib.sha256(source.encode()).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            output.write_text(checked + "\n#print axioms %s.unsat\n" % namespace)
            result = subprocess.run([str(proof_to_lean._CHECK_LEAN), str(output)], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[-5000:] + result.stderr[-5000:])
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, " ".join(result.stdout.split()))

    def test_documented_uf_inputs_verify_under_the_standard_axioms(self):
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for source in UF_INPUTS.values())
        for name, source in UF_INPUTS.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertIn("th-lemma", certificate["rule_counts"])
                # grind's congruence closure proofs use the classical axioms Lean core relies on.
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def test_negated_ite_conditions_verify(self):
        for depth in (1, 2, 3, 4):
            condition = "(not " * depth + "q" + ")" * depth
            source = UF_NEGATED_ITE_CONDITION.replace("(ite (not q) a b)", "(ite %s a b)" % condition)
            with self.subTest(depth=depth):
                certificate, _ = self.check(source)
                self.assertIn("def-axiom", certificate["rule_counts"])

    def test_cnf_fallback_over_a_shared_leaf_argument_verifies(self):
        # Structural first; then with the structural script replaced by one
        # Lean rejects, so that `first` takes the fallback, whose unfold
        # list names the predicate and its argument (see the validation
        # test of the same input).
        source = UF_SHARED_GATE_ARGUMENT
        certificate, report = self.check(source)
        self.assertIn("th-lemma", certificate["rule_counts"])
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        original = proof_to_lean._PropositionalProver.refutation

        def bogus(prover, structure, facts=()):
            lines = original(prover, structure, facts)
            return None if lines is None else [
                "refine (fun (_h : %s) => ?_)" % proof_to_lean._render_structure(structure), "exact (_h : False)"]

        with patch.object(proof_to_lean._PropositionalProver, "refutation", bogus):
            text = proof_to_lean.reconstruct(source, certificate)
            self.assertIn("refine Classical.byContradiction ?_\n       refine (fun (_h : ", text)
            self.check(source)

    def test_distincts_of_more_than_32_terms_verify(self):
        # Above 32 arguments the sat.smt core encoded the distinct over a
        # fresh sort and function, which the export rejected; with proofs it
        # now logs the pairwise disequalities, of which the proof uses a few.
        from test_proof_certificate import wide_distinct_source
        certificate, report = self.check(wide_distinct_source(40, "U"))
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "U", "Proof"})

    def test_negated_distinct_rewrites_verify_by_de_morgan(self):
        # The rewrite of (not (distinct c0 ... c11)) into the disjunction of
        # its 66 pairs is proved by one De Morgan step per pair (over the
        # sort here, over Int in test_proof_to_lean_lia.py), not by grind.
        from test_proof_certificate import wide_distinct_source
        source = wide_distinct_source(12, "U", negated=True)
        certificate, report = self.check(source)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("refine Iff.trans Classical.not_and_iff_not_or_not"), 65)

    def test_regrouping_rewrites_verify_by_their_structure_alone(self):
        # The rewrites between an assertion of nested binary gates and its
        # flattened form (see the validation test), with the unfolded grind
        # fallback dropped, so that Lean checks the structural proofs: the
        # generated instance (grind alone: heartbeat timeout after 48 s) and
        # smtlib-sample's QF_UF QG-classification qg5/iso_brn041 (the same
        # after 21 s; 1.4 s and 0.7 GB now).
        # The generated instance has one such rewrite or more (as Z3 logs
        # the assertion's clause), the benchmark three.
        for name, source, rewrites in (
                ("generated", regrouped_gates_instance(5, 15), None),
                ("iso_brn041", (_EXAMPLES / "data" / "QF_UF_QG_iso_brn041.smt2").read_text(), 3)):
            with self.subTest(name=name):
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"], "qf_uf")
                text, dropped = structure_alone(proof_to_lean.reconstruct(source, certificate))
                alone = structural_rewrites(text)
                self.assertGreaterEqual(dropped, 1)
                self.assertEqual(dropped, len(alone) if rewrites is None else rewrites)
                self.assertEqual([block.count("\n    | (") for block in alone], [1] * len(alone))
                _, report = lean_test_support.check(self, source, text=text)
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def test_tautological_disjunction_facts_check_in_lean(self):
        # The prover's excluded-middle facts (see the validation test), at
        # both positions of the pair, inside a wider disjunction, and under
        # a gate the two sides nest differently; without and with links
        # (the mode of the rewrites, where that gate is linked and the
        # facts are stated in the link's proof too), over `let`-bound names
        # as in a normalized rewrite.
        leaf = [("leaf", index, "_atom%d" % index) for index in range(8)]
        clauses = [("or", ("not", leaf[0]), leaf[1]), ("or", leaf[2], ("not", leaf[2])),
                   ("or", ("not", leaf[3]), leaf[3]), ("or", leaf[4], leaf[5], ("not", leaf[4])),
                   ("or", leaf[5], ("not", leaf[1]))]
        nested = functools.reduce(lambda left, right: ("and", left, right), clauses)
        flat = ("and", clauses[4], clauses[0])
        tautology = ("or", ("not", leaf[6]), leaf[6])
        left = ("or", nested, ("and", ("and", leaf[6], tautology), leaf[7]))
        right = ("or", flat, ("and", leaf[7], leaf[6], tautology))
        source = []
        for links in (False, True):
            prover = proof_to_lean._PropositionalProver(left, right, classical=True, links=links)
            self.assertEqual(len(prover.tautologies), 4)
            self.assertEqual(len(prover.links), int(links))
            lines = prover.equivalence(left, right)
            self.assertIsNotNone(lines, links)
            text = "\n".join(lines)
            self.assertGreaterEqual(text.count(":= (Or.elim (Classical.em _atom"), 3)
            self.assertNotIn("refine (Or.elim (Classical.em", text)  # no case on a leaf
            self.assertEqual("refine Classical.byContradiction" in text, links)
            source += ["theorem regrouped_%s (_atoms : Nat -> Prop)%s" % (
                           "linked" if links else "direct", "".join(" (%s : Prop)" % name for _, _, name in leaf)),
                       "    : %s := by" % proof_to_lean._render_structure(("iff", left, right))]
            source += ["  " + line for line in lines] + [""]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "regrouped.lean"
            path.write_text("\n".join(source))
            result = subprocess.run([str(proof_to_lean._CHECK_LEAN), str(path)], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-3000:])

    @lean_test_support.slow("QF_UF QG-classification gensys_icl1228, 6 MB of Lean, about 25 s at 2.3 GB")
    def test_quasigroup_rewrites_verify_within_their_heartbeats(self):
        # smtlib-sample qg5/gensys_icl1228 (19,045 proof nodes): its four
        # regrouping rewrites each ran out of the heartbeats in grind, and
        # Lean rejected the file after 180 s; it verifies in about 25 s.
        source = (_EXAMPLES / "data" / "QF_UF_QG_gensys_icl1228.smt2").read_text()
        certificate, report = self.check(source)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        text = proof_to_lean.reconstruct(source, certificate)
        # Four regrouping rewrites until upstream 1d1e75344 (#11737, 2026-11-17), which restored solve_eqs' occurrence counting; three since.
        self.assertEqual(len(structural_rewrites(text)), 3)

    def test_quasigroup_certificate_verifies_as_a_chain_of_modules(self):
        # smtlib-sample qg5/iso_brn041 (0.54 MB of Lean) under a module limit of 150,000
        # characters: four modules, one Lean process each, the theorem in the last. The files of
        # this family that exceed the real limit (proof_to_lean._MODULE_CHARS) are 31 to 195 MB
        # of Lean, which one process cannot check under its 8 GB cap; see the slow test below.
        source = (_EXAMPLES / "data" / "QF_UF_QG_iso_brn041.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        modules = proof_to_lean.modules(text, 150000)
        self.assertEqual(len(modules), 4)
        self.assertLessEqual(max(len(module) for _, module in modules), 152000)
        self.assertEqual(sum(module.count("\ntheorem unsat ") for _, module in modules[:-1]), 0)
        self.assertEqual(modules[-1][1].count("\ntheorem unsat "), 1)
        with patch.object(proof_to_lean, "_MODULE_CHARS", 150000):
            _, report = lean_test_support.check(self, source, text=text)
        self.assertEqual(report.count("Checking "), 4)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    @lean_test_support.slow("QF_UF QG-classification gensys_icl1079, 21 MB of Lean in modules of 1 MB, about 95 s "
                            "(one file: kernel memory at the 8 GB cap after 94 s)")
    def test_a_certificate_above_the_memory_of_one_lean_process_verifies_as_modules(self):
        # smtlib-sample qg5/gensys_icl1079 (84,058 proof nodes): as one file Lean stops with
        # `(kernel) excessive memory consumption` at the 8 GB cap of check_lean.sh, because the
        # command line keeps what it elaborated of every command until the end of the file. As
        # the chain of modules of at most 1 MB that lean_test_support.check and check_and_write
        # make of it, no process comes near the cap.
        source = (_EXAMPLES / "data" / "QF_UF_QG_gensys_icl1079.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        # Well above the module limit: 28.97 MB until a unit-propagation lemma's derivation was
        # bound inside its premise (fork PR #165, iteration 160), 20.87 MB since.
        self.assertGreater(len(text), 2 * proof_to_lean._MODULE_CHARS)
        # Its 3,335 `lemma` steps (clauses of up to 48 literals) are 1.5 MB as chains
        # (proof_to_lean._cases_lemma) where they were 4.75 MB through the negated clause: the
        # text was 31.7 MB in 32 modules, 111 s of Lean. (Since 2026-12-05 its 2,000 euf lemmas
        # are chains too, their congruence proofs (proof_to_lean._congruence_proof), written as
        # their first alternative: 0.45 MB, not counted here; the `lemma` chains are 1.50 MB and
        # the text is 28.97 MB.)
        self.assertLess(len(text), 29500000)
        chains = [line for line in text.split("\n") if "(classical_or_intro " in line
                  and not line.startswith("    | (exact ")]
        self.assertGreater(len(chains), 3000)
        self.assertLess(sum(len(line) for line in chains), 2000000)
        self.assertNotIn("(fun _not_clause => ", text)
        modules = proof_to_lean.modules(text)
        self.assertGreaterEqual(len(modules), len(text) // proof_to_lean._MODULE_SIZE)
        self.assertLessEqual(max(len(module) for _, module in modules), proof_to_lean._MODULE_SIZE + 2000)
        _, report = lean_test_support.check(self, source, text=text)
        self.assertEqual(report.count("Checking "), len(modules))
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def test_reordered_distincts_verify_by_propagation_alone(self):
        # (distinct c0 ... c32) with (not (distinct c32 ... c0)) over U: the
        # two distincts were unrelated leaves of the cnf lemma tying them
        # (over Int in test_proof_to_lean_lia.py, omega ran out of
        # heartbeats). Checked with the grind fallback dropped, so that Lean
        # checks the 528 eq_comm bridges between synthetic pairs.
        from test_proof_certificate import reordered_distinct_source
        source = reordered_distinct_source(33, "U")
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_uf")
        blocks, dropped = [], 0
        for block in proof_to_lean.reconstruct(source, certificate).split("\n\n"):
            if "private theorem th_lemma_" in block:
                self.assertEqual(block.count("\n          (eq_comm)"), 528)
                self.assertEqual(len(re.findall(r"\n {12}\(_f\d+ : \(Iff ", block)), 528)
                block, count = re.subn(r"\n    \| \(unfold [^\n]*\n       grind \(splits := 64\)\)", "", block)
                dropped += count
            blocks.append(block)
        self.assertEqual(dropped, 1)
        lean_test_support.check(self, source, text="\n\n".join(blocks))

    def test_cnf_lemmas_over_a_distinct_verify_by_propagation_alone(self):
        # The cnf lemmas whose literal is a pair of the asserted distinct,
        # with the unfolded grind fallback dropped, so that Lean checks the
        # propagation proofs themselves (the pairs as leaves, the conjuncts
        # projected from tails) rather than taking the fallback.
        source = UF_WIDE_DISTINCT_CONJUNCTION
        certificate = proof_certificate.export_clause_log_certificate(source)
        blocks, dropped = [], 0
        for block in proof_to_lean.reconstruct(source, certificate).split("\n\n"):
            if "private theorem th_lemma_" in block:
                block, count = re.subn(r"\n    \| \(unfold [^\n]*\n       grind \(splits := 64\)\)", "", block)
                dropped += count
            blocks.append(block)
        self.assertEqual(dropped, 4)
        namespace = "Z3Proofs.NativeCertificate.p" + hashlib.sha256(source.encode()).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            output.write_text("\n\n".join(blocks) + "\n#print axioms %s.unsat\n" % namespace)
            result = subprocess.run([str(proof_to_lean._CHECK_LEAN), str(output)], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[-5000:] + result.stderr[-5000:])
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, " ".join(result.stdout.split()))

    def test_one_argument_distinct_verifies(self):
        for name, source in UF_ONE_ARGUMENT_DISTINCT.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertIn("rewrite", certificate["rule_counts"])
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS if name == "application"
                              else ".unsat' does not depend on any axioms", report)

    def test_boolean_predicates_without_a_sort_verify_through_the_clause_log(self):
        # The same inputs and seeds as the legacy-core test: the euf solver
        # sees the predicates because the exporter bypasses the frontend's
        # tactic preamble, which Ackermannized them or decided the input.
        for name, source in BOOLEAN_PREDICATE_INPUTS.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertNotIn("declare-sort", source)
                self.assertIn("th-lemma", certificate["rule_counts"])
                self.assertNotIn("!", json.dumps(certificate["declarations"]))
                self.assertIn("-- No uninterpreted sort: the type _m.U carries only the Boolean arguments",
                              proof_to_lean.reconstruct(source, certificate))
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        for seed in TestLegacyUninterpretedLeanIntegration.BOOLEAN_PREDICATE_SEEDS:
            source = random_boolean_predicate_instance(seed)
            # Warnings are errors: seed 116 fell back to the untrimmed log
            # over a negated Boolean argument until iter-042.
            with self.subTest(seed=seed), warnings.catch_warnings():
                warnings.simplefilter("error")
                certificate, report = self.check(source)
                self.assertIn("th-lemma", certificate["rule_counts"])
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    # The first three seeds in 1..4999 whose unsat core has at least four
    # assertions, so the refutation needs learned clauses. They are pinned so
    # the checked inputs stay the same across Z3 versions; if a solver change
    # shrinks a core, re-pick the seed with the same scan.
    LEARNED_CLAUSE_SEEDS = (405, 693, 896)

    def test_random_instances_with_learned_clauses(self):
        for seed in self.LEARNED_CLAUSE_SEEDS:
            source = random_instance(seed)
            with self.subTest(seed=seed):
                self.assertGreaterEqual(_unsat_core_size(source), 4, "re-pick seed %d" % seed)
                certificate, _ = self.check(source)
                self.assertIn("th-lemma", certificate["rule_counts"])

    # Seeds of random_instance(seed, ite=0.4) whose unsat core has at least six
    # assertions and whose refutation reasons through ite terms; pinned like
    # LEARNED_CLAUSE_SEEDS.
    ITE_SEEDS = (873, 1467, 1975)

    def test_random_instances_with_ite_terms(self):
        for seed in self.ITE_SEEDS:
            source = random_instance(seed, ite=0.4)
            with self.subTest(seed=seed):
                self.assertIn("(ite ", source)
                self.assertGreaterEqual(_unsat_core_size(source), 6, "re-pick seed %d" % seed)
                certificate, _ = self.check(source)
                self.assertIn("def-axiom", certificate["rule_counts"])  # ite gate clauses
                self.assertIn("@ite _m.U", proof_to_lean.reconstruct(source, certificate))

    # Seeds of random_sorted_instance(seed) (three sorts, ite terms) whose unsat
    # core has at least four assertions; pinned like LEARNED_CLAUSE_SEEDS.
    MANY_SORTED_SEEDS = (231, 752, 1200)

    def test_random_many_sorted_instances(self):
        for seed in self.MANY_SORTED_SEEDS:
            source = random_sorted_instance(seed)
            with self.subTest(seed=seed):
                self.assertGreaterEqual(_unsat_core_size(source), 4, "re-pick seed %d" % seed)
                certificate, _ = self.check(source)
                self.assertIn("th-lemma", certificate["rule_counts"])
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertIn('-- Uninterpreted sorts "S0", "S1", "S2" are the one type _m.U', text)

    # Seeds of random_bool_argument_instance(seed) whose unsat core has at
    # least four assertions; pinned like LEARNED_CLAUSE_SEEDS (the generator
    # is sat-heavy: the first three are all such seeds below 400). The last
    # two have lemmas that grind proves only with the explicit case splits on
    # Boolean arguments, as Z3 combined assertions without naming the literal.
    BOOL_ARGUMENT_SEEDS = (4, 98, 347, 1639, 2088)

    def test_random_instances_with_boolean_arguments(self):
        # Warnings are errors: the trimmer once read the negated Boolean
        # argument (not (not q)) as a variable unrelated to q and fell back to
        # the untrimmed log on seeds 347 and 2088 (iter-041).
        for seed in self.BOOL_ARGUMENT_SEEDS:
            source = random_bool_argument_instance(seed)
            with self.subTest(seed=seed), warnings.catch_warnings():
                warnings.simplefilter("error")
                self.assertGreaterEqual(_unsat_core_size(source), 4, "re-pick seed %d" % seed)
                certificate, _ = self.check(source)
                self.assertIn("th-lemma", certificate["rule_counts"])
                self.assertIn("(_m.bool (formula_", proof_to_lean.reconstruct(source, certificate))

    # Every seed in 1..2500 of random_bool_argument_instance and 1..300 of
    # random_boolean_predicate_instance whose log the trimmer rejected
    # before iter-042, other than the pinned ones above (615 unsat logs, 9
    # fallbacks, now none). Exported without Lean: the trimmed core must
    # replay with warnings as errors.
    NEGATED_ARGUMENT_TRIM_SEEDS = {"bool_argument": (1080, 1387, 1811, 2158, 2175), "boolean_predicate": (272,)}

    def test_negated_boolean_arguments_do_not_defeat_trimming(self):
        generators = {"bool_argument": random_bool_argument_instance,
                      "boolean_predicate": random_boolean_predicate_instance}
        cores, original = [], proof_clause_log.trim_clause_log

        def trim(*args, **kwargs):
            cores.append(original(*args, **kwargs))
            return cores[-1]

        for generator, seeds in self.NEGATED_ARGUMENT_TRIM_SEEDS.items():
            for seed in seeds:
                source = generators[generator](seed)
                del cores[:]
                with self.subTest(generator=generator, seed=seed), \
                        patch.object(proof_clause_log, "trim_clause_log", trim), warnings.catch_warnings():
                    warnings.simplefilter("error")
                    certificate = proof_certificate.export_clause_log_certificate(source)
                    self.assertEqual(len(cores), 1)
                    self.assertIn("(deps ", cores[0])
                    self.assertIn("th-lemma", certificate["rule_counts"])

    def test_long_refutations_are_outlined_into_bounded_lemmas(self):
        # Seven levels give about 1,600 proof steps; as one nested term the main
        # theorem exhausts Lean's default heartbeat budget, outlined it checks
        # in a few seconds.
        source = equality_diamond(7)
        certificate, report = self.check(source)
        self.assertGreater(_proof_steps(certificate), proof_to_lean._OUTLINE_PROOF_STEPS)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)
        text = proof_to_lean.reconstruct(source, certificate)
        sizes = outlined_lemma_sizes(text)
        self.assertGreater(len(sizes), 1)
        self.assertLessEqual(max(sizes), proof_to_lean._OUTLINE_CHUNK_STEPS)
        self.assertEqual(sum(sizes), _proof_steps(certificate))
        self.assertIn("  @proof_step_%d _atoms%s " % (certificate["proof"], proof_to_lean._UF_ARGUMENTS), text)
        # Its `lemma` steps (136 over clauses of 2 to 13 literals, most hypotheses discharged by
        # a literal that negates them) are chains of classical_or_intro, linear in the clause:
        # 50 kB, where the refutations through the negated clause, an Or.inr per literal before
        # the hypothesis's own, were 92 kB.
        # (Its euf lemmas' congruence paths are chains too, first alternatives of a first, not counted.)
        chains = [line for line in text.split("\n")
                  if "(classical_or_intro " in line and not line.startswith("    | (exact ")]
        self.assertGreater(len(chains), 100)
        self.assertGreater(max(line.count("(classical_or_intro ") for line in chains), 8)
        for line in chains:
            self.assertLessEqual(len(line), 80 + 70 * line.count("(classical_or_intro "), line)
        self.assertGreater(text.count("(classical_by_contradiction _n"), 100)
        self.assertNotIn("(fun _not_clause => ", text)
        self.assertEqual(text.count("private theorem classical_or_intro "), 1)

    def test_lemma_step_chains_prove_their_clause_and_nothing_else(self):
        # proof_to_lean._cases_lemma on its own, over four propositions: the chain of a `lemma`
        # step is accepted for the clause of its literals (a literal that discharges nothing, a
        # hypothesis discharged by the literal that negates it, a literal discharging two
        # hypotheses, a clause of one literal) and depends on the standard axioms only, those of
        # Classical.propDecidable; Lean rejects it when a refutation goes to another hypothesis,
        # when a hypothesis is taken for the negation of its literal or the other way round, when
        # the clause has a literal more or less than the chain, and for another clause. Two of
        # the accepted clauses are definitions over definitions, as every exported formula is
        # (`formula_N _atoms`): the chain names no formula, so its literals, a hypothesis that
        # negates one, and the disjunction that is the last literal of the second clause are
        # there only once Lean unfolds them.
        helpers = proof_to_lean._CLASSICAL_CONTRADICTION_LEMMA + proof_to_lean._CLASSICAL_DISJUNCT_LEMMA
        a, b, c, d = ("(_atoms %d)" % index for index in range(4))
        premise = "Not %s -> %s -> Not %s -> False" % (a, b, d)
        clause = "%s \\/ (Not %s \\/ (%s \\/ %s))" % (a, b, c, d)
        good = [(0, False), (1, True), (3, False)]
        bodies = ["_atoms 0", "_atoms 1", "_atoms 2", "Not (formula_0 _atoms)", "Not (formula_1 _atoms)",
                  "Not (formula_2 _atoms)", "(formula_0 _atoms) \\/ ((formula_4 _atoms) \\/ (formula_2 _atoms))",
                  "(formula_1 _atoms) \\/ (formula_2 _atoms)", "Not (formula_7 _atoms)",
                  "(formula_0 _atoms) \\/ (formula_7 _atoms)"]
        definitions = [""] + ["def formula_%d (_atoms : Nat -> Prop) : Prop := %s" % (index, body)
                              for index, body in enumerate(bodies)]
        f = ["(formula_%d _atoms)" % index for index in range(10)]

        def theorem(name, premise, clause, count, discharges):
            return ["", "theorem %s (_atoms : Nat -> Prop) (_step_1 : %s) : %s :=" % (name, premise, clause),
                    "  " + proof_to_lean._cases_lemma(1, count, discharges)]

        accepted = [
            ("wide", premise, clause, 4, good),
            ("twice", "%s -> Not (Not %s) -> Not %s -> False" % (b, b, a), "Not %s \\/ %s" % (b, a), 2,
             [(0, True), (0, False), (1, False)]),
            ("unit", "Not %s -> False" % a, a, 1, [(0, False)]),
            ("negated_unit", "%s -> False" % b, "Not %s" % b, 1, [(0, True)]),
            ("last_unused", "Not %s -> False" % a, "%s \\/ %s" % (a, c), 2, [(0, False)]),
            ("defined", "%s -> %s -> %s -> False" % (f[3], f[1], f[5]), f[6], 3, [(0, False), (1, True), (2, False)]),
            ("defined_last_or", "%s -> %s -> False" % (f[8], f[3]), f[9], 2, [(1, False), (0, False)]),
        ]
        rejected = [
            ("exchanged", premise, clause, 4, [(3, False), (1, True), (0, False)]),
            ("not_negated", premise, clause, 4, [(0, False), (1, False), (3, False)]),
            ("negated", premise, clause, 4, [(0, True), (1, True), (3, False)]),
            ("short", premise, clause, 3, [(0, False), (1, True), (2, False)]),
            ("long", premise, clause, 5, [(0, False), (1, True), (3, False)]),
            ("other_clause", premise, "%s \\/ (%s \\/ (%s \\/ %s))" % (a, b, c, d), 4, good),
            ("other_literal", premise, "%s \\/ (Not %s \\/ (%s \\/ %s))" % (a, b, d, c), 4, good),
        ]
        with tempfile.TemporaryDirectory() as directory:
            lines = helpers + definitions
            for case in accepted:
                lines += theorem(*case) + ["#print axioms %s" % case[0]]
            path = Path(directory) / "accepted.lean"
            path.write_text("\n".join(lines) + "\n")
            result = lean_test_support.run_check_lean(path)
            self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-3000:])
            report = " ".join(result.stdout.split())
            for case in accepted:
                self.assertIn("'%s' depends on axioms: %s" % (case[0], _STANDARD_AXIOMS), report)
            for case in rejected:
                with self.subTest(case=case[0]):
                    path = Path(directory) / ("%s.lean" % case[0])
                    path.write_text("\n".join(helpers + theorem(*case)) + "\n")
                    result = lean_test_support.run_check_lean(path)
                    self.assertNotEqual(result.returncode, 0, case[0])
                    self.assertIn("type mismatch", (result.stdout + result.stderr).lower())

    def test_small_chunks_cut_every_lemma_shape(self):
        # Force boundaries inside lemma subproofs, between shared steps, and at
        # the root; every chunk must still be a closed lemma Lean accepts.
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0), \
                patch.object(proof_to_lean, "_OUTLINE_CHUNK_STEPS", 3):
            for name, source in UF_INPUTS.items():
                with self.subTest(name=name):
                    certificate, _ = self.check(source)
                    sizes = outlined_lemma_sizes(proof_to_lean.reconstruct(source, certificate))
                    self.assertLessEqual(max(sizes), 3)
                    self.assertEqual(sum(sizes), _proof_steps(certificate))

    def test_tampered_euf_lemmas_never_publish_a_proof(self):
        source = UF_INPUTS["uf_congruence"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)

        def declaration(kind, name, domain, parameters=()):
            raw = {"kind": kind, "name": name, "domain": list(domain), "range": "Proof" if kind >= 0x500 else "Bool",
                   "parameters": list(parameters)}
            if raw not in tampered["declarations"]:
                tampered["declarations"].append(raw)
            return tampered["declarations"].index(raw)

        def node(decl, arguments):
            tampered["nodes"].append({"declaration": decl, "arguments": list(arguments)})
            return len(tampered["nodes"]) - 1

        # Claim (not (= a b)) as a euf lemma, which holds in no model with a = b, and resolve it
        # against the asserted equality into the empty clause. Python's shape checks pass: euf
        # hints carry no coefficients to pre-check, so only Lean can reject the lemma.
        tampered = copy.deepcopy(certificate)
        equality = graph.assertions[0]
        asserted = next(i for i in range(len(graph.nodes)) if graph.kind(i) == z3.Z3_OP_PR_ASSERTED
                        and graph.conclusion(i) == equality)
        false = graph.conclusion(graph.proof)
        negation = node(declaration(z3.Z3_OP_NOT, "not", ["Bool"]), [equality])
        lemma = node(declaration(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], ["euf"]), [negation])
        tampered["proof"] = node(declaration(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution",
                                             ["Proof", "Proof", "Bool"]), [lemma, asserted, false])
        tampered["rule_counts"]["th-lemma"] += 1
        tampered["rule_counts"]["unit-resolution"] += 1
        text = proof_to_lean.reconstruct(source, tampered)  # accepted by every Python check
        self.assertIn("th_lemma_%d" % lemma, text)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            with self.assertRaises(subprocess.CalledProcessError) as context:
                proof_to_lean.check_and_write(source, tampered, output)
            diagnostics = context.exception.stdout + context.exception.stderr
            self.assertIn("`grind` failed", diagnostics)
            self.assertIn("_m.elems 0 = _m.elems 1", diagnostics)  # the false lemma's only hypothesis
            self.assertFalse(output.exists())
        # Swapping two distinct constants in an assertion breaks the binding before Lean.
        tampered = copy.deepcopy(certificate)
        elements = sorted(i for i, raw in enumerate(tampered["nodes"])
                          if tampered["declarations"][raw["declaration"]]["range"] == "U"
                          and not raw["arguments"])
        tampered["nodes"][elements[0]], tampered["nodes"][elements[1]] = (
            tampered["nodes"][elements[1]], tampered["nodes"][elements[0]])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not match the original input"):
            proof_to_lean.reconstruct(source, tampered)

# define-sort: 61 of z3test's incremental regressions use it. Sort aliases
# (plain and parametric) are expanded, so the certificate and the Lean
# statement are about the expanded sorts.
DEFINE_SORT_INPUTS = {
    "alias_of_declared_sort": """\
(set-logic QF_UF)
(declare-sort U 0)
(define-sort V () U)
(declare-fun f (V) V)
(declare-const a V)
(declare-const b U)
(assert (= a b))
(assert (not (= (f a) (f b))))
(check-sat)
""",
    "parametric_alias": """\
(set-logic QF_UF)
(declare-sort U 0)
(define-sort Id (T) T)
(declare-fun p ((Id U)) Bool)
(declare-const a (Id U))
(declare-const b U)
(assert (= a b))
(assert (p a))
(assert (not (p b)))
(check-sat)
""",
}


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDefineSort(unittest.TestCase):
    """Scripts with define-sort are certified end to end (currently rejected)."""

    check = TestUninterpretedLeanIntegration.check

    def test_define_sort_scripts_verify(self):
        for name, source in DEFINE_SORT_INPUTS.items():
            with self.subTest(name=name):
                certificate, report = self.check(source)
                self.assertEqual(certificate["result"], "unsat")
                self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)

    def test_define_sort_in_popped_scope_is_gone(self):
        source = ("(set-logic QF_UF)(declare-sort U 0)(push)(define-sort V () U)"
                  "(declare-const a V)(pop)(declare-const a U)(assert (not (= a a)))(check-sat)")
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["result"], "unsat")


if __name__ == "__main__":
    unittest.main()
