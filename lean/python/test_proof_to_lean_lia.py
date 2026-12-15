############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the QF_LIA slice of the Lean reconstruction (linear integer
# arithmetic through the clause log): validation without Lean, and
# end-to-end checks that need the z3 executable and the pinned Lean toolchain.
############################################
import collections
import contextlib
import copy
from fractions import Fraction
import hashlib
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
from test_proof_certificate import _proof_nodes, reordered_distinct_source, wide_distinct_source

# Documented QF_LIA inputs. Each exercises one integer-specific step of the
# sat.smt core's arithmetic solver, as named in the comments: the clause log
# labels gcd conflicts and Gomory cuts "cut" (no coefficients certify the
# rounding; Lean's grind proves the clause), tightens strict bounds to the
# integer lattice, and otherwise emits the same farkas, bound, implied-eq,
# and euf hints as for Real input.
LIA_INPUTS = {
    # A gcd conflict: 2x = 2y + 1 has no integer solution (one cut hint).
    "lia_gcd": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ (* 2 y) 1)))
(check-sat)
""",
    # Z3's rewriter rounds the bounds (1 <= 3x is x >= 1), so the assumptions
    # are bridged by rewrites that grind proves over Int.
    "lia_rounding": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= 1 (* 3 x)))
(assert (<= (* 3 x) 2))
(check-sat)
""",
    # Strict bounds tightened to x <= 2 and x >= 2, an implied equality, and a
    # disequality.
    "lia_strict": """\
(set-logic QF_LIA)
(declare-const x Int)
(assert (< x 3))
(assert (> x 1))
(assert (not (= x 2)))
(check-sat)
""",
    # Rationally feasible (x = 2/3, y = 1); refuted by bound propagation and
    # Farkas steps over the rounded bounds.
    "lia_branching": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 3 x) (* 5 y)) 7))
(assert (<= 0 x))
(assert (<= x 1))
(assert (<= 0 y))
(assert (<= y 1))
(check-sat)
""",
    # A Gomory cut over four bounds, logged as one cut hint with four literals.
    "lia_gomory": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ (* 2 x) (* 2 y)) 3))
(assert (>= (+ (* 2 x) (* 2 y)) 1))
(assert (>= (- (* 4 x) (* 2 y)) 1))
(assert (<= (- (* 4 x) (* 2 y)) 3))
(check-sat)
""",
    "lia_boolean_structure": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(assert (or p (<= x (- 6))))
(assert (=> p (>= (+ x y) 2)))
(assert (and (< y 1) (> x 0)))
(assert (not (= x 7)))
(assert (<= x 1))
(check-sat)
""",
    # An Int-valued ite: an opaque atom of the linear forms, tied to its
    # branches by gate clauses, rendered as Lean's ite over Int.
    "lia_ite": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(assert (> (ite p x y) 3))
(assert (< x 2))
(assert (< y 3))
(check-sat)
""",
    # Three distinct integers in {0, 1}: alldiff clauses, implied equalities,
    # and bound propagations over the unit interval.
    "lia_distinct": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (distinct x y z))
(assert (<= 0 x))
(assert (<= x 1))
(assert (<= 0 y))
(assert (<= y 1))
(assert (<= 0 z))
(assert (<= z 1))
(check-sat)
""",
    # Equalities substituted into a parity conflict: 2z = 2y + 1.
    "lia_equality_elimination": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (= x (+ y 1)))
(assert (= (* 2 z) (+ x y)))
(assert (>= z 0))
(assert (<= z 0))
(check-sat)
""",
    # Integer division by a numeral: the arithmetic solver adds the defining
    # clauses of (div x 3) and (mod x 3) itself (3 (div x 3) + (mod x 3) = x,
    # 0 <= (mod x 3) <= 2) under the hint arith, with the two terms opaque
    # atoms of the Farkas steps; Lean renders them as Int / and %.
    "lia_div": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= y (div x 3)))
(assert (>= x 7))
(assert (<= x 8))
(assert (not (= y 2)))
(check-sat)
""",
    # Remainders of a sum: a gcd conflict (cut) through mod atoms.
    "lia_mod_sum": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (mod x 4) 3))
(assert (= (mod y 4) 2))
(assert (= (+ x y) (* 4 (div (+ x y) 4))))
(check-sat)
""",
    # Z3's rewriter knows 0 <= (mod x 5) < 5 and folds the assertion to
    # false, so the log assumes the empty clause and the exporter's cnf
    # bridge asks Lean (omega) for the whole fact.
    "lia_mod_folded": """\
(set-logic QF_LIA)
(declare-const x Int)
(assert (>= (mod x 5) 5))
(check-sat)
""",
    # A negative divisor: SMT-LIB and Lean both take the Euclidean
    # convention, 0 <= (mod x -3) <= 2 and x = -3 (div x -3) + (mod x -3).
    "lia_negative_divisor": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (> (div x -3) 0))
(assert (< (mod x -3) 0))
(check-sat)
""",
    # abs is the ite SMT-LIB defines it as; Z3's rewriter logs the ite.
    "lia_abs": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= (abs x) 3))
(assert (<= x 2))
(assert (>= x -2))
(check-sat)
""",
    # Z3's rem, of a sum so that the rewriter keeps it (it rewrites
    # (rem x k) to (mod x k), or its negation for k < 0): the arithmetic
    # solver relates it to mod by two arith axioms, (or (not (>= k 0))
    # (= (rem t k) (mod t k))) and (or (>= k 0) (= (rem t k) (- (mod t k)))).
    # Lean states rem at its numeral divisor, t % 3 and -(t % -3).
    "lia_rem": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (> (rem (+ x y) (- 3)) 0))
(assert (> (rem (+ x y) 3) 0))
(assert (= (mod (+ x y) 3) 1))
(check-sat)
""",
    # Division of a sum, with the remainder fixed, inside a bound conflict.
    "lia_div_sum": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (= z (div (+ x y) 2)))
(assert (= (mod (+ x y) 2) 0))
(assert (>= x 3))
(assert (>= y 3))
(assert (<= (* 2 z) 5))
(check-sat)
""",
    # A lattice conflict over equalities: eliminating x leaves
    # 2 (z - w + 3 y) = -17. The clause log labels it cut; the legacy core's
    # own Farkas check fails on it, so it labels the conflict
    # (_ th-lemma arith unsupported), kept as a coefficient-free farkas.
    "lia_lattice_conflict": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const w Int)
(assert (= (+ y z) 3))
(assert (= (+ (* 3 x) (* 2 z)) (- (* 2 w) 5)))
(assert (= (* 2 y) (- x 4)))
(check-sat)
""",
    # The same label on a conflict over bounds, next to a cut (a bare arith
    # step with premises) through the legacy core.
    "lia_lattice_bounds": """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const w Int)
(assert (= (+ y (* 3 z)) -5))
(assert (> (- z y (* 2 w)) -5))
(assert (>= (+ (* 2 y) w) 2))
(assert (>= (+ (* 2 z) (* 3 w) y) -2))
(check-sat)
""",
}

# The documented inputs whose legacy proofs carry (_ th-lemma arith unsupported), theory_lra's
# label for a conflict it could not certify. Until upstream
# 29ae7f16b (#11718, 2026-12-06) lia_lattice_bounds was one; since then theory_lra justifies its
# bound propagations with LP evidence, and the exporter turns that conflict into a farkas with
# coefficients (pinned in test_documented_lia_inputs_verify_through_the_legacy_core).
LEGACY_UNSUPPORTED_INPUTS = ("lia_lattice_conflict",)

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"


def random_instance(seed, variables=4, constraints=10, ite=False):
    """A random QF_LIA problem over small integer coefficients, or None when it is satisfiable."""
    generator = random.Random(seed)
    lines = ["(set-logic QF_LIA)"] + ["(declare-const x%d Int)" % i for i in range(variables)]

    def term(v):
        if ite and generator.random() < 0.3:
            other = generator.randrange(variables)
            return "(ite (%s x%d %d) x%d (* %d x%d))" % (
                generator.choice(["<=", ">"]), other, generator.randint(-2, 2), v,
                generator.choice([-2, -1, 2]), other)
        return "x%d" % v

    def atom():
        chosen = generator.sample(range(variables), generator.randint(2, 3))
        terms = " ".join("(* %d %s)" % (generator.choice([-3, -2, -1, 1, 2, 3]), term(v)) for v in chosen)
        return "(%s (+ %s) %d)" % (generator.choice(["<=", ">=", "<", ">", "="]), terms,
                                   generator.randint(-5, 5))

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.4:
            lines.append("(assert (or %s %s))" % (atom(), atom()))
        elif roll < 0.5:
            lines.append("(assert (not (and %s %s)))" % (atom(), atom()))
        else:
            lines.append("(assert %s)" % atom())
    lines.append("(check-sat)")
    source = "\n".join(lines) + "\n"
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    solver.from_string(source)
    return source if solver.check() == z3.unsat else None


def random_division_instance(seed, variables=4, constraints=10, functions=False):
    """A random QF_LIA problem over div, mod, and abs atoms, or None when it is satisfiable.

    Divisors are the numerals -3, -2, 2, 3, and 4; with functions a unary
    Int function is applied to variables and remainders (QF_UFLIA).
    """
    generator = random.Random(seed)
    lines = ["(set-logic %s)" % ("QF_UFLIA" if functions else "QF_LIA")]
    lines += ["(declare-const x%d Int)" % i for i in range(variables)]
    if functions:
        lines.append("(declare-fun f (Int) Int)")

    def term(v):
        roll = generator.random()
        k = generator.choice([-3, -2, 2, 3, 4])
        if roll < 0.2:
            return "(div x%d %d)" % (v, k)
        if roll < 0.4:
            return "(mod x%d %d)" % (v, k)
        if roll < 0.5:
            other = generator.randrange(variables)
            return "(div (+ x%d x%d) %d)" % (v, other, k)
        if roll < 0.55:
            return "(abs x%d)" % v
        if functions and roll < 0.7:
            return "(f %s)" % ("x%d" % v if generator.random() < 0.5 else "(mod x%d %d)" % (v, abs(k)))
        return "x%d" % v

    def atom():
        chosen = generator.sample(range(variables), generator.randint(1, 3))
        terms = " ".join("(* %d %s)" % (generator.choice([-3, -2, -1, 1, 2, 3]), term(v)) for v in chosen)
        return "(%s (+ %s 0) %d)" % (generator.choice(["<=", ">=", "<", ">", "="]), terms,
                                     generator.randint(-5, 5))

    for _ in range(constraints):
        roll = generator.random()
        if roll < 0.4:
            lines.append("(assert (or %s %s))" % (atom(), atom()))
        elif roll < 0.5:
            lines.append("(assert (not (and %s %s)))" % (atom(), atom()))
        else:
            lines.append("(assert %s)" % atom())
    lines.append("(check-sat)")
    source = "\n".join(lines) + "\n"
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    solver.from_string(source)
    return source if solver.check() == z3.unsat else None


def random_remainder_instance(seed, variables=3, constraints=8):
    """A random QF_LIA problem over rem atoms (and mod next to them), or None when it is satisfiable.

    Z3's rewriter turns (rem t k) into (mod t k), or its negation for a
    negative k, unless t is a sum or a product, so most rem terms here
    take a sum or a scaled variable and reach the arithmetic solver, which
    relates them to mod by its two rem axioms. Divisors are -4, -3, -2, 2,
    3, and 4.
    """
    generator = random.Random(seed)
    lines = ["(set-logic QF_LIA)"] + ["(declare-const x%d Int)" % i for i in range(variables)]

    def term(v):
        roll = generator.random()
        k = generator.choice([-4, -3, -2, 2, 3, 4])
        other = generator.randrange(variables)
        if roll < 0.35:
            return "(rem (+ x%d x%d) %d)" % (v, other, k)
        if roll < 0.5:
            return "(rem (* %d x%d) %d)" % (generator.choice([2, 3, -2]), v, k)
        if roll < 0.6:
            return "(rem x%d %d)" % (v, k)
        if roll < 0.75:
            return "(mod (+ x%d x%d) %d)" % (v, other, k)
        return "x%d" % v

    def atom():
        chosen = generator.sample(range(variables), generator.randint(1, 2))
        terms = " ".join("(* %d %s)" % (generator.choice([-2, -1, 1, 2]), term(v)) for v in chosen)
        return "(%s (+ %s 0) %d)" % (generator.choice(["<=", ">=", "<", ">", "="]), terms,
                                     generator.randint(-4, 4))

    for _ in range(constraints):
        if generator.random() < 0.4:
            lines.append("(assert (or %s %s))" % (atom(), atom()))
        else:
            lines.append("(assert %s)" % atom())
    lines.append("(check-sat)")
    source = "\n".join(lines) + "\n"
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    solver.from_string(source)
    return source if solver.check() == z3.unsat else None


def two_partitions_instance(seed, variables=700, width=10):
    """Sums over one partition of the variables bounded above, over another bounded below, unsat by one.

    The bounds of all 2 * variables / width rows sum to 0 <= -1 and no
    fewer refute: one Farkas lemma over every row, each a bound over width
    atoms, like the scheduling conflict of QF_LIA bofill-scheduling
    ex11200_2600_100 (202 bounds over 428 atoms). Partial sums of its
    combination stay wide, since a variable cancels only once both of its
    rows are summed.
    """
    generator = random.Random(seed)
    rows = []
    for sign in (1, -1):
        order = list(range(variables))
        generator.shuffle(order)
        rows.extend((sign, order[start:start + width], generator.randint(-20, 20))
                    for start in range(0, variables, width))
    sign, chosen, _ = rows[-1]
    rows[-1] = (sign, chosen, -1 - sum(row[2] for row in rows[:-1]))
    generator.shuffle(rows)
    lines = ["(set-logic QF_LIA)"] + ["(declare-const x%d Int)" % i for i in range(variables)]
    for sign, chosen, bound in rows:
        # sign * sum <= bound, the lower rows as sum >= -bound.
        lines.append("(assert (%s (+ %s) %d))" % ("<=" if sign > 0 else ">=", " ".join("x%d" % i for i in chosen),
                                                 bound * sign))
    return "\n".join(lines) + "\n"


def disjunctive_temporal_instance(seed, variables=20, clauses=140):
    """Random clauses of two difference bounds, like SMT-LIB QF_IDL DTP_k2_n35_c245_s9.

    The refutation is a search: unit resolutions under the hypotheses of
    many lemmas (seed 1: 1,095 steps, 66 hypotheses; seed 2: 2,832
    steps, 118 hypotheses).
    """
    generator = random.Random(seed)
    lines = ["(set-logic QF_IDL)"] + ["(declare-const x%d Int)" % i for i in range(variables)]
    for _ in range(clauses):
        literals = []
        for _ in range(2):
            first, second = generator.sample(range(variables), 2)
            atom = "(>= (- x%d x%d) %d)" % (first, second, generator.randint(0, 100))
            literals.append(atom if generator.random() < 0.5 else "(not %s)" % atom)
        lines.append("(assert (or %s))" % " ".join(literals))
    return "\n".join(lines) + "\n"


# The generalized attempt of _grind_lemma ending in a tactic (format with
# its regex), then the unfolded fallback, which states the folded ite gates
# first when the lemma has any (proof_to_lean._folded_ite_gates).
_FALLBACK_AFTER = r"\n       %s\)\n    \| \((?:unfold |have _g)"
# The proof of a mod atom's upper bound under a negative divisor
# (proof_to_lean._mod_bound_facts).
_NEGATIVE_MOD_BOUND = "exact Int.lt_of_lt_of_le (Int.emod_lt _ (by decide)) (by decide)"


def negative_mod_source(divisor):
    """Remainders of x, y, and x + y by a negative constant, written as the given term, that cannot all be 2.

    The rewrite of each assertion and the cut state the bounds of their mod
    atoms. No logic: under QF_LIA Z3 calls a divisor that is not a numeral
    nonlinear.
    """
    return "".join(["(declare-const x Int)\n", "(declare-const y Int)\n"]
                   + ["(assert (= (mod %s %s) 2))\n" % (term, divisor) for term in ("(+ x y)", "x", "y")]
                   + ["(check-sat)\n"])


def modular_chains_instance(depth=6, function=False):
    """x + 5 * depth and x + 10 * (depth / 2) modulo 17, each step an ite, said to differ.

    Every step (ite (< s 17) s (- s 17)) over s = previous + k holds the
    previous step three times, so written out the depth-th one is about 3^depth
    times the size of its definition: the shape of QF_UFLIA EufLaArithmetic
    hard16 (17-cycles reduced by nested ites), whose theory lemmas stated
    their ite gates written out (see proof_to_lean._folded_ite_gates). With
    function, the two results are compared through an uninterpreted f,
    whose arguments the rewriter normalizes (see
    proof_to_lean._real_argument_helpers).
    """
    lines = ["(set-logic %s)" % ("QF_UFLIA" if function else "QF_LIA"), "(declare-const x Int)"]
    if function:
        lines.append("(declare-fun f (Int) Int)")
    for name, step, count in (("a", 5, depth), ("b", 10, depth // 2)):
        previous = "x"
        for index in range(1, count + 1):
            lines.append("(define-fun %s%d () Int (let ((s (+ %s %d))) (ite (< s 17) s (- s 17))))" % (
                name, index, previous, step))
            previous = "%s%d" % (name, index)
    sides = ("(f a%d) (f b%d)" if function else "a%d b%d") % (depth, depth // 2)
    lines += ["(assert (and (<= 0 x) (< x 17)))", "(assert (not (= %s)))" % sides, "(check-sat)"]
    return "\n".join(lines) + "\n"


def wide_rewrite_instance(variables=9, term="{0}", logic="QF_LIA", declarations=()):
    """Every variable in [5, 7] and one clause asking for one of them outside.

    The clause is a single rewrite over 2 * variables linear atoms, more than
    proof_to_lean._NORMALIZED_REWRITE_ATOMS for nine variables, so it takes the
    normalized-rewrite path, where every strict atom must be keyed as the
    complement of the bound it contradicts. With term the bounds are on an
    opaque term of each variable, (mod {0} 10) or (f {0}) say, instead of
    the variable itself.
    """
    names = ["x%d" % i for i in range(variables)]
    terms = [term.format(name) for name in names]
    lines = ["(set-logic %s)" % logic] + list(declarations) + ["(declare-const %s Int)" % name for name in names]
    lines.append("(assert (or %s %s))" % (" ".join("(< %s 5)" % name for name in terms),
                                          " ".join("(> %s 7)" % name for name in terms)))
    for name in terms:
        lines.extend(["(assert (>= %s 5))" % name, "(assert (<= %s 7))" % name])
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def wide_abs_instance(variables=12, ite=False, strict=False, scale=1):
    """Every |x_i| at least one and their sum at most variables - 1.

    Z3's rewriter logs (abs x) as (ite (<= 0 x) x (* -1 x)), so the rewrite
    of the sum relates 2 * variables ite terms (the abs renderings against
    the rewriter's form); splitting them is exponential, bridging each pair
    is not. With ite the input writes the SMT-LIB definition of abs itself,
    (ite (>= x 0) x (- x)), which the rewriter normalizes the same way, with
    strict as (ite (> x 0) x (- x)), whose condition the rewriter negates
    (swapping the branches) and the reconstructor tightens; with scale the
    magnitude is of (* scale x), whose condition the rewriter divides by
    the coefficient.
    """
    names = ["x%d" % i for i in range(variables)]
    argument = "{0}" if scale == 1 else "(* %d {0})" % scale
    if ite:
        magnitude = "(ite (%s %s 0) %s (- %s))" % (">" if strict else ">=", argument, argument, argument)
    else:
        magnitude = "(abs %s)" % argument
    lines = ["(set-logic QF_LIA)"] + ["(declare-const %s Int)" % name for name in names]
    lines += ["(assert (>= %s 1))" % magnitude.format(name) for name in names]
    lines.append("(assert (<= (+ %s) %d))" % (" ".join(magnitude.format(name) for name in names), variables - 1))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


# Random seeds whose refutations use cut hints and bound propagations next
# to the Farkas steps (seed 97 also an implied equality), with 17 to 25
# theory lemmas each when they were pinned.
PINNED_SEEDS = (9, 78, 97)
# Seeds of random_division_instance whose refutations use cut and bound
# hints (seed 23 also an implied equality) next to the arith axioms and the
# Farkas steps; 250 to 400 proof steps each when they were pinned.
DIVISION_SEEDS = (19, 23, 27)
# Seeds of random_remainder_instance with rem by both signs of sums and
# scaled variables: seeds 23 and 39 refute through cuts, seed 88 through a
# cut, bound propagations, and an implied equality (124 to 171 clause-log
# proof steps when they were pinned). Seed 88 replaced seed 48 when upstream
# #12039 changed LP equality propagation and seed 48 lost its implied
# equality.
REMAINDER_SEEDS = (23, 39, 88)
# Seed of random_division_instance(variables=6, constraints=18) from the
# iter-027 stress run: 547 theory lemmas over div, mod, and abs atoms by
# negative numerals, among them a Farkas step and four cuts over a dozen
# such atoms that exhausted maxHeartbeats when unfolded (omega leaves
# t % -3 as an atom and grind splits every abs); proved over the atoms
# generalized to integers since 2026-10-21.
WIDE_DIVISION_SEED = 67


def untrimmed_log():
    """Export the whole clause log instead of the native trimmer's core.

    The tests of the wide division seeds are about particular lemmas of
    their full refutations, which the trimmer, crashing on every division
    log until 2026-10-27, left untrimmed. The trimmed cores leave them out
    (WIDE_DIVISION_SEED's keeps cuts and bounds but no Farkas step).
    """
    return patch.object(proof_clause_log, "_TRIM_THRESHOLD", float("inf"))


# Small inputs whose cnf lemmas are swept once their searches are made to
# give up (_searches_give_up). In the first the clause is over the gates of
# the assertion as they are: its sweep refutes it without a link, a
# canonical gate, or the bridge between the two comparisons of x and y. In
# the second three lemmas are swept, each with a canonical gate and a link.
SWEPT_WITHOUT_DECLARATIONS = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(assert (and (or (<= x y) p) (or (>= y x) q) (or a b c)))
(assert (not c))
(assert (not a))
(assert (not b))
(check-sat)
"""
SWEPT_THREE_TIMES = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(assert (and (or (<= x y) p (not c)) (or (not (>= y x)) q) (or a b c) (or (not p) a) (or (not q) b)))
(assert (not a))
(assert (not b))
(check-sat)
"""


def nested_under_units(depth):
    """A formula nested depth levels deep, asserted after the units that decide every level of it.

    (or (and .. p) r) over the formula of the level below, down to (or
    (<= i j) (not u)), with u and every (not r) asserted first: Z3 logs
    what is left of the formula under them, the units (<= i j) and p, and
    the exporter ties (<= i j) to the units and the formula by a cnf
    lemma. Its clause shares no gate with the formula, 2 * depth gates
    above the comparison.
    """
    lines = ["(set-logic QF_LIA)", "(declare-const i Int)", "(declare-const j Int)", "(declare-const u Bool)"]
    formula = "(or (<= i j) (not u))"
    for level in range(depth):
        lines += ["(declare-const p%d Bool)" % level, "(declare-const r%d Bool)" % level]
        formula = "(or (and %s p%d) r%d)" % (formula, level, level)
    lines.append("(assert u)")
    lines += ["(assert (not r%d))" % level for level in range(depth)]
    lines += ["(assert %s)" % formula, "(assert (> i j))", "(check-sat)"]
    return "\n".join(lines) + "\n"


@contextlib.contextmanager
def _searches_give_up():
    """Make the two searches of every cnf lemma give up, as they do on a large circuit, so that it is swept.

    Yields, for the last reconstruction and by node, the characters of the
    sweeps written (_Graph.swept) and the characters every sweep counted
    while it ran (the links it does not keep and its failed searches
    included).
    """
    prover = proof_to_lean._PropositionalProver
    cnf_refutation, refutation, sweep = proof_to_lean._cnf_refutation, prover.refutation, prover.sweep
    swept, spent, sweeping = {}, {}, []

    def lemma(graph, memo, structure, bridges, budget=1, sweep=None):
        sweeping.append(sweep is not None)
        try:
            return cnf_refutation(graph, memo, structure, bridges, budget, sweep)
        finally:
            sweeping.pop()
            swept.clear()
            swept.update(graph.swept)

    def give_up(self, structure, facts=()):
        if sweeping and sweeping[-1] and self.scope is None:
            return None  # the plain search and the one over z3's core; the sweep's own refutation runs
        return refutation(self, structure, facts)

    def counted(self, structure, facts, chars=None):
        try:
            return sweep(self, structure, facts, chars)
        finally:
            spent[int(self.scope[0].rsplit("_", 1)[1])] = self.spent

    with patch.object(proof_to_lean, "_cnf_refutation", lemma), patch.object(prover, "refutation", give_up), \
            patch.object(prover, "sweep", counted):
        yield swept, spent


def _first_alternative_alone(text, name):
    """The text with the lemma `name` proved by the first alternative of its `first` alone, and that alternative."""
    start = text.index("private theorem %s " % name)
    end = re.compile(r"\n(?! )").search(text, start).start()
    head, _, attempts = text[start:end].partition("\n  first\n")
    alternatives = attempts.split("\n    | (")
    assert len(alternatives) > 1, name
    return text[:start] + head + "\n  first\n" + alternatives[0] + text[end:], alternatives[0]


def _z3_available():
    try:
        return subprocess.run([proof_certificate.default_z3_executable(), "--version"],
                              capture_output=True).returncode == 0
    except OSError:
        return False


def _th_lemma_nodes(certificate):
    return [index for index, node in enumerate(certificate["nodes"])
            if certificate["declarations"][node["declaration"]]["name"] == "th-lemma"]


def _hints(certificate):
    return {d["parameters"][0] for d in certificate["declarations"] if d["name"] == "th-lemma"}


def pinned_negated_distinct_source(count):
    """(not (distinct x0 ... xn-1)) with every xi pinned to i: the proof refutes each of the n(n-1)/2 pairs."""
    names = ["x%d" % index for index in range(count)]
    lines = ["(set-logic QF_LIA)\n"] + ["(declare-const %s Int)\n" % name for name in names]
    lines.append("(assert (not (distinct %s)))\n" % " ".join(names))
    lines.extend("(assert (= %s %d))\n" % (name, index) for index, name in enumerate(names))
    return "".join(lines) + "(check-sat)\n"


def reversed_pairs_certificate(source):
    """The clause-log certificate of source with its first and last pair equalities written (= aj ai).

    Z3's rewriter writes every pair of a negated distinct (= ai aj), so this
    is the only way to reach the eq_comm congruence of the De Morgan
    rewrite proof. The node is shared, so every step mentions the same
    reversed equality, and the certificate stays a valid refutation.
    """
    certificate = proof_certificate.export_clause_log_certificate(source)
    declarations, nodes = certificate["declarations"], certificate["nodes"]
    constants = {index for index, node in enumerate(nodes)
                 if not node["arguments"] and declarations[node["declaration"]]["range"] == "Int"
                 and declarations[node["declaration"]]["kind"] == z3.Z3_OP_UNINTERPRETED}
    pairs = [node for node in nodes if declarations[node["declaration"]]["kind"] == z3.Z3_OP_EQ
             and len(node["arguments"]) == 2 and set(node["arguments"]) <= constants]
    for node in (pairs[0], pairs[-1]):
        node["arguments"].reverse()
    return certificate


_DECLARATION_HEAD = re.compile(r"(?:private )?(?:noncomputable )?(?:theorem|def|structure|abbrev) (\S+)")


def declaration_closure(text, root, heartbeats):
    """The Lean text of a certificate cut down to the declaration `root` and every declaration it
    names, transitively, under a default budget of `heartbeats` (thousands) that none of them raises.

    The header and the namespace's own options stay. Every other top-level declaration is dropped:
    none of the kept ones names it, so nothing they prove rests on it. `private` is removed, so
    that `#print axioms` names the kept theorems after the namespace, and so is each kept
    declaration's own `set_option maxHeartbeats N in`, so that Lean holds every one of them to the
    default set here (Lean counts heartbeats per declaration).
    """
    lines = text.split("\n")
    start = next(index for index, line in enumerate(lines) if line.startswith("namespace "))
    end = lines.index("end " + lines[start][len("namespace "):])
    body = start + 1
    while body < end and (not lines[body] or (
            lines[body].startswith("set_option ") and not lines[body].endswith(" in"))):
        body += 1
    declarations, order, prefix, current = {}, [], [], None
    for line in lines[body:end]:
        if line[:1] in ("", " "):
            if current is not None:
                declarations[current].append(line)
        elif line.startswith("-- ") or (line.startswith("set_option ") and line.endswith(" in")):
            prefix.append(line)
        else:
            match = _DECLARATION_HEAD.match(line)
            if match is None:
                raise AssertionError("not a declaration: %s" % line[:80])
            current = match.group(1)
            declarations[current] = prefix + [line]
            order.append(current)
            prefix = []
    kept, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name in kept:
            continue
        kept.add(name)
        pending.extend(token for token in re.findall(r"[A-Za-z_][A-Za-z_0-9']*", "\n".join(declarations[name]))
                       if token in declarations and token not in kept)
    out = lines[:body] + ["set_option maxHeartbeats %d" % heartbeats, ""]
    for name in order:
        if name in kept:
            out.extend(line[len("private "):] if line.startswith("private ") else line
                       for line in declarations[name] if not line.startswith("set_option maxHeartbeats "))
    return "\n".join(out + lines[end:])


def _parameters(certificate, node):
    return certificate["declarations"][certificate["nodes"][node]["declaration"]]["parameters"]


# The search that found the proofs some tests are about. sat.branching.stale_lowest
# (default since 2026-12-03) finds others: register_file_instance(8) then needs no
# array lemma, and QF_LIA cut_lemma_03_012 gets 316 wide Farkas combinations, not 2.
_OLD_BRANCHING = ("sat.branching.stale_lowest=false",)


def cut_refutation(source, hint="cut"):
    """The clause-log certificate of source refuted by one th-lemma over all its asserted formulas.

    The lemma (with the hint's single parameter, no coefficients) concludes
    (or (not a1) ... (not an)) over the distinct asserted formulas, and one
    unit resolution with their asserted steps derives false. Only the nodes
    the assertions and that refutation reach are kept, renumbered in their
    order, so the lemma is the certificate's only th-lemma. Returns the
    certificate and the lemma's node.
    """
    certificate = proof_certificate.export_clause_log_certificate(source)
    declarations, nodes = certificate["declarations"], certificate["nodes"]

    def add(declaration, arguments):
        if declaration not in declarations:
            declarations.append(declaration)
        nodes.append({"declaration": declarations.index(declaration), "arguments": arguments})
        return len(nodes) - 1

    asserted = {}
    for index, raw in enumerate(nodes):
        if declarations[raw["declaration"]]["name"] == "asserted":
            asserted.setdefault(raw["arguments"][0], index)
    formulas = sorted(asserted)
    negations = [add({"kind": z3.Z3_OP_NOT, "name": "not", "domain": ["Bool"], "range": "Bool", "parameters": []},
                     [formula]) for formula in formulas]
    # Native associative declarations have a binary domain whatever their arity.
    clause = add({"kind": z3.Z3_OP_OR, "name": "or", "domain": ["Bool", "Bool"], "range": "Bool", "parameters": []},
                 negations)
    lemma = add({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma", "domain": ["Bool"], "range": "Proof",
                 "parameters": [hint]}, [clause])
    false = next(index for index, raw in enumerate(nodes) if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_FALSE)
    refutation = add({"kind": z3.Z3_OP_PR_UNIT_RESOLUTION, "name": "unit-resolution",
                      "domain": ["Proof"] * (1 + len(formulas)) + ["Bool"], "range": "Proof", "parameters": []},
                     [lemma] + [asserted[formula] for formula in formulas] + [false])
    kept, pending = set(), [refutation] + list(certificate["assertions"])
    while pending:
        index = pending.pop()
        if index not in kept:
            kept.add(index)
            pending.extend(nodes[index]["arguments"])
    renumber = {old: new for new, old in enumerate(sorted(kept))}
    certificate["nodes"] = [{"declaration": nodes[old]["declaration"],
                             "arguments": [renumber[argument] for argument in nodes[old]["arguments"]]}
                            for old in sorted(kept)]
    certificate["assertions"] = [renumber[index] for index in certificate["assertions"]]
    certificate["proof"] = renumber[refutation]
    certificate["rule_counts"] = dict(collections.Counter(
        declarations[raw["declaration"]]["name"] for raw in certificate["nodes"]
        if declarations[raw["declaration"]]["range"] == "Proof"))
    return certificate, renumber[lemma]


class TestIntegerValidation(unittest.TestCase):
    """Certificate validation and Lean text generation, without running Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")
        cls.gomory = proof_certificate.export_clause_log_certificate(LIA_INPUTS["lia_gomory"])
        cls.branching = proof_certificate.export_clause_log_certificate(LIA_INPUTS["lia_branching"])

    def test_generated_lean_values_the_variables_in_int(self):
        text = proof_to_lean.reconstruct(LIA_INPUTS["lia_gomory"], self.gomory)
        self.assertIn("theorem unsat (_atoms : Nat -> Prop) (_vars : Nat -> Int)", text)
        self.assertIn("-- Int variables are encoded as Int", text)
        self.assertIn("-- Variable 0: \"x\"", text)
        self.assertIn("((2 : Int))", text)
        self.assertIn(": Int := (-(term_", text)  # (- 2) is unary minus applied to the numeral
        self.assertIn(": Int := ", text)
        self.assertNotIn("Rat", text)
        self.assertIn("private theorem th_lemma_", text)
        self.assertNotIn("sorry", text)
        ite_source = LIA_INPUTS["lia_ite"]
        ite_text = proof_to_lean.reconstruct(ite_source, proof_certificate.export_clause_log_certificate(ite_source))
        self.assertIn("noncomputable def term_", ite_text)
        self.assertIn("(@ite Int (formula_", ite_text)
        self.assertIn("ite_eq_left", ite_text)

    def test_cut_hints_are_shape_checked_and_left_to_lean(self):
        self.assertEqual(self.gomory["fragment"], "qf_lia")
        self.assertEqual(_hints(self.gomory), {"cut"})
        node = _th_lemma_nodes(self.gomory)[0]
        self.assertEqual(_parameters(self.gomory, node), ["cut"])  # no coefficients certify a cut
        clause = self.gomory["nodes"][self.gomory["nodes"][node]["arguments"][-1]]
        self.assertEqual(len(clause["arguments"]), 4)
        # The same clause with unit Farkas coefficients is not a rational
        # contradiction: the exact re-derivation rejects it before Lean, while
        # an Int farkas without coefficients is Lean's alone, like the cut.
        tampered = copy.deepcopy(self.gomory)
        tampered["declarations"][tampered["nodes"][node]["declaration"]]["parameters"] = ["farkas", "1", "1", "1", "1"]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not refute"):
            proof_to_lean.reconstruct(LIA_INPUTS["lia_gomory"], tampered)
        tampered["declarations"][tampered["nodes"][node]["declaration"]]["parameters"] = ["farkas"]
        self.assertIn("first | omega | grind", proof_to_lean.reconstruct(LIA_INPUTS["lia_gomory"], tampered))
        # A cut, and a coefficient-free farkas, need an Int certificate: the
        # Real slice rejects both.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        real_source = Z3TEST_LRA_INPUTS["lra_farkas"]
        real = proof_certificate.export_clause_log_certificate(real_source)
        real_node = _th_lemma_nodes(real)[0]
        for parameters, message in [(["cut"], "requires an Int certificate"),
                                    (["cut", "1", "2", "1"], "requires an Int certificate"),
                                    (["farkas"], "has 0 coefficients for 0 premises and 3 clause literals")]:
            real["declarations"][real["nodes"][real_node]["declaration"]]["parameters"] = parameters
            with self.subTest(parameters=parameters):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(real_source, real)
        # Coefficients next to a cut are rejected too.
        tampered = copy.deepcopy(self.gomory)
        tampered["declarations"][tampered["nodes"][node]["declaration"]]["parameters"] = ["cut", "1", "1", "1", "1"]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "no coefficients"):
            proof_to_lean.reconstruct(LIA_INPUTS["lia_gomory"], tampered)
        # A cut literal must be a linear integer atom: an earlier Boolean
        # equivalence (a rewrite's conclusion) in its place is rejected.
        tampered = copy.deepcopy(self.gomory)
        clause_node = tampered["nodes"][node]["arguments"][-1]
        equivalence = next(index for index, raw in enumerate(tampered["nodes"][:clause_node])
                           if tampered["declarations"][raw["declaration"]]["kind"] == z3.Z3_OP_EQ
                           and tampered["declarations"][raw["declaration"]]["domain"] == ["Bool", "Bool"])
        tampered["nodes"][clause_node]["arguments"][0] = equivalence
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "not a linear arithmetic atom"):
            proof_to_lean.reconstruct(LIA_INPUTS["lia_gomory"], tampered)

    def test_ite_gates_are_stated_over_folded_definitions(self):
        # The branch equalities of nested ites are stated over the term and
        # formula definitions, then reverted, unfolded with the goal, and
        # introduced again: written out, the sixth step of each chain holds
        # its first step 3^5 times, and the gates of all its lemmas made 4.9
        # MB of Lean text instead of about 0.3 MB.
        source = modular_chains_instance(6)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        ites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_ITE]
        self.assertGreaterEqual(len(ites), 9)  # the steps, and the rewriter's normal forms of some
        sizes = {}  # nodes of each term written out, shared subterms repeated
        for node in range(len(graph.nodes)):
            sizes[node] = 1 + sum(sizes[argument] for argument in graph.arguments(node))
        self.assertGreater(max(sizes[node] for node in ites), 2000)
        gates = re.findall(r"^ *have _g\d+_[01] : .*$", text, re.M)
        self.assertGreater(len(gates), 100)
        for gate in gates:
            self.assertNotIn("@ite", gate)
            self.assertRegex(gate.strip(), r"^have (_g\d+_[01]) : \(?(Not )?\(formula_\d+ _atoms _vars\)\)? -> "
                                           r"\(term_\d+ _atoms _vars\) = \(term_\d+ _atoms _vars\) := "
                                           r"fun _h => ite_eq_(left|right) _h$")
        lemmas = [block for block in text.split("\n\n") if "have _g" in block]
        for block in lemmas:
            names = re.findall(r"have (_g\d+_[01]) :", block)
            self.assertIn("revert " + " ".join(names) + "\n", block)
            self.assertIn("intro " + " ".join(names) + "\n", block)
            self.assertLess(block.index("revert _g"), block.index("unfold ", block.index("revert _g")))
        self.assertLess(len(text), 600000)

    def test_integer_theory_lemmas_generalize_their_opaque_atoms(self):
        # A farkas or bound with coefficients over div, mod, abs, ite, or
        # application atoms is a combination over the atoms, so Lean proves
        # it with the atoms generalized to integers (omega on the linear
        # goal, no Euclidean unfolding, no ite splits, and no mod bounds:
        # the re-derived combination holds without them, and they made
        # omega take minutes on a wide lemma); a cut the same way with
        # grind, after the mod bounds Z3 omits from its lemmas are stated
        # and reverted; the unfolded proof stays as the fallback. Lemmas
        # without such atoms, and the arith axioms, are unchanged.
        def lemma(text, node):
            return text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]

        generalized = {}
        for name, source in [(name, LIA_INPUTS[name]) for name in ("lia_div", "lia_mod_sum", "lia_abs", "lia_gcd")] + [
                ("wide", random_division_instance(WIDE_DIVISION_SEED, variables=6, constraints=18))]:
            with untrimmed_log():
                certificate = proof_certificate.export_clause_log_certificate(source)
            graph = proof_to_lean._validate_graph(source, certificate)
            text = proof_to_lean.reconstruct(source, certificate)
            if name == "wide":
                # Its wide Farkas lemmas have small coefficients and stay with
                # omega, whose proofs keep it under Lean's memory cap.
                self.assertNotIn("have _sum : ", text)
            generalized[name] = set()
            for node in _th_lemma_nodes(certificate):
                parameters = _parameters(certificate, node)
                block = lemma(text, node)
                atoms = proof_to_lean._opaque_int_atoms(graph, [graph.conclusion(node)])
                tactic = proof_to_lean._opaque_tactic(graph, node)
                with self.subTest(name=name, node=node, hint=parameters):
                    if parameters[0] in ("farkas", "bound", "cut"):
                        self.assertEqual(tactic, "omega" if len(parameters) > 1 else "grind (splits := 64)")
                    else:
                        self.assertIsNone(tactic)
                    if proof_to_lean._difference_cycle(graph, node) is not None:
                        # Two-term bounds around a negative cycle: summed along it, no unfold.
                        self.assertIn("dl_close", block)
                        self.assertNotIn("unfold", block)
                        continue
                    combination = proof_to_lean._farkas_combination(graph, node)
                    if combination is not None:
                        # A lemma of many bounds tries its combination first (_farkas_combination).
                        self.assertIn("  first\n    | (have _sum : ", block)
                    split = proof_to_lean._split_combination(graph, node)
                    if split is not None:
                        # A lattice lemma tries its split first (_split_combination).
                        self.assertIn("  first\n    | (have _sum0 : ", block)
                        combination = split
                    if not (tactic and atoms):
                        self.assertNotIn("generalize", block)
                        if parameters[0] == "euf":
                            # Congruence closure: grind alone, tried first with
                            # the ites folded when the lemma reaches any.
                            self.assertNotIn("omega", block)
                            self.assertTrue(block.endswith("\n  grind (splits := 64)")
                                            or block.endswith("\n       grind (splits := 64))"), block[-200:])
                            continue
                        self.assertEqual("first\n" in block, combination is not None)
                        self.assertTrue(block.endswith("first | omega | grind (splits := 64)"
                                                       + (")" if combination else "")), block[-200:])
                        continue
                    generalized[name].add(parameters[0])
                    self.assertIn("  first\n    | (", block)
                    # A lattice lemma (grind's cutsat) gets two million heartbeats, the others one.
                    self.assertIn("set_option maxHeartbeats %d in\nprivate theorem th_lemma_%d "
                                  % (1000000 if len(parameters) > 1 else 2000000, node), text)
                    for position, atom in enumerate(atoms):
                        self.assertIn("generalize (term_%d _atoms _vars) = _o%d\n" % (atom, position), block)
                        self.assertTrue(graph.is_arith(atom) and graph.arguments(atom))
                    self.assertRegex(block, _FALLBACK_AFTER % re.escape(tactic))
                    self.assertTrue(block.endswith("first | omega | grind (splits := 64))"), block[-200:])
                    mods = [atom for atom in atoms if graph.kind(atom) == z3.Z3_OP_MOD]
                    if tactic == "omega":
                        mods = []  # The coefficients certify the combination over the atoms alone.
                    self.assertEqual(block.count("exact Int.emod_nonneg _ (by decide)"), len(mods))
                    # The upper bound under a negative divisor is by its absolute value.
                    negative = sum(1 for atom in mods if proof_to_lean._integer_divisor(graph, atom) < 0)
                    self.assertEqual(block.count("exact Int.emod_lt_of_pos _ (by decide)"), len(mods) - negative)
                    self.assertEqual(block.count(_NEGATIVE_MOD_BOUND), negative)
                    self.assertNotIn("Int.emod_neg", block)
                    self.assertEqual("revert _m" in block, bool(mods))
                    self.assertEqual("have _m" in block, bool(mods))
                    # The fallback unfolds the atoms and everything under them
                    # (after stating the ite gates, if any).
                    fallback = re.search(r"\n    \| \((?:have _g.*\n *)*(?:revert _g.*\n *)?unfold (.*)",
                                         block).group(1).split()
                    for atom in atoms:
                        self.assertIn("term_%d" % atom, fallback)
            self.assertNotIn("sorry", text)
        self.assertEqual(generalized["lia_div"], {"farkas"})
        self.assertEqual(generalized["lia_mod_sum"], {"cut"})
        self.assertEqual(generalized["lia_abs"], {"farkas"})
        self.assertEqual(generalized["lia_gcd"], set())
        self.assertLessEqual({"farkas", "bound", "cut"}, generalized["wide"])
        # Real certificates are untouched.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        real_source = Z3TEST_LRA_INPUTS["lra_farkas"]
        self.assertNotIn("generalize", proof_to_lean.reconstruct(
            real_source, proof_certificate.export_clause_log_certificate(real_source)))

    def test_rewrites_bridge_atoms_with_one_key_before_generalizing(self):
        # Z3's rewriter logs (abs x) as (ite (<= 0 x) x (* -1 x)); the
        # rewrite relating an assertion over twelve abs terms to its normal
        # form is a tautology over 24 ite atoms, exponential for omega and
        # grind, which split them. abs is keyed as its defining ite, so
        # every pair with one key is bridged by an equality (a two-way
        # split) reverted into the goal, the atoms are generalized, and omega
        # proves the linear rest; the unfolded proof stays as the fallback.
        for ite in (False, True):
            source = wide_abs_instance(ite=ite)
            certificate = proof_certificate.export_clause_log_certificate(source)
            graph = proof_to_lean._validate_graph(source, certificate)
            text = proof_to_lean.reconstruct(source, certificate)
            magnitudes = [node for node in range(len(graph.nodes))
                          if graph.kind(node) == (z3.Z3_OP_ITE if ite else z3.Z3_OP_ABS) and graph.is_arith(node)
                          and graph.kind(graph.arguments(node)[-1]) == (z3.Z3_OP_UMINUS if ite else z3.Z3_OP_UNINTERPRETED)]
            normalized = [node for node in range(len(graph.nodes))
                          if graph.kind(node) == z3.Z3_OP_ITE and graph.is_arith(node)
                          and graph.kind(graph.arguments(node)[-1]) == z3.Z3_OP_MUL]
            self.assertEqual((len(magnitudes), len(normalized)), (12, 12))
            keys = {}
            for node in sorted(magnitudes + normalized, reverse=True):  # the order of _opaque_int_atoms
                keys.setdefault(proof_to_lean._real_atom_key(graph, node), []).append(node)
            self.assertEqual(len(keys), 12)
            for (kind, condition, then_key, else_key), members in keys.items():
                # The condition 0 <= x is keyed as the complement of its
                # canonical atom x + 1 <= 0 (leading coefficient positive),
                # so the branches are swapped: -x, then x.
                self.assertEqual((kind, condition[0], condition[2]), ("ite", "<=", 1))
                self.assertEqual(len(members), 2)
                variable = condition[1][0][0]
                self.assertEqual(condition[1], ((variable, 1),))
                self.assertEqual((then_key, else_key), ((((variable, -1),), 0), (((variable, 1),), 0)))
            wide = next(node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                        and len(proof_to_lean._opaque_int_atoms(graph, [graph.conclusion(node)])) == 24)
            lemma = text.split("private theorem rewrite_%d " % wide, 1)[1].split("\n\n", 1)[0]
            atoms = proof_to_lean._opaque_int_atoms(graph, [graph.conclusion(wide)])
            bridges = [(first, second) for members in keys.values() for first, second in zip(members, members[1:])]
            self.assertEqual(len(bridges), 12)
            for first, second in bridges:
                self.assertIn("have _e%d_%d : (term_%d _atoms _vars) = (term_%d _atoms _vars) := by unfold "
                              % (first, second, first, second), lemma)
            self.assertEqual(lemma.count("; first | omega | grind (splits := 64)\n"), 12)
            self.assertIn("\n       revert " + " ".join("_e%d_%d" % pair for pair in bridges) + "\n", lemma)
            for position, atom in enumerate(atoms):
                self.assertIn("generalize (term_%d _atoms _vars) = _o%d\n" % (atom, position), lemma)
            self.assertRegex(lemma, _FALLBACK_AFTER % "omega")
            self.assertTrue(lemma.endswith("first | omega | grind (splits := 64))"), lemma[-200:])
            # A rewrite of one assertion bridges its one pair.
            self.assertEqual(text.count("revert _e"), 13)
            self.assertNotIn("sorry", text)
        # The condition of an ite is keyed up to Z3's normalization over
        # Int too: the strict (ite (> x 0) x (- x)), whose condition the
        # reconstructor tightens to x - 1 >= 0 and the rewriter writes as
        # (ite (<= x 0) (* -1 x) x), and (abs (* 2 x)), whose condition
        # 0 <= 2x the rewriter divides to 0 <= x, each bridge with their
        # rewriter's form (the canonical atom x <= 0 without a swap, and
        # the complement of x + 1 <= 0 with one).
        for source, constant in ((wide_abs_instance(variables=2, ite=True, strict=True), 0),
                                 (wide_abs_instance(variables=2, scale=2), 1)):
            certificate = proof_certificate.export_clause_log_certificate(source)
            graph = proof_to_lean._validate_graph(source, certificate)
            keys = {}
            for node in range(len(graph.nodes)):
                if graph.kind(node) in (z3.Z3_OP_ITE, z3.Z3_OP_ABS) and graph.is_arith(node):
                    keys.setdefault(proof_to_lean._real_atom_key(graph, node), []).append(node)
            self.assertEqual(sorted(len(members) for members in keys.values()), [2, 2])
            self.assertEqual({(key[1][0], key[1][1][0][1], key[1][2]) for key in keys}, {("<=", 1, constant)})
            self.assertEqual(proof_to_lean.reconstruct(source, certificate).count("revert _e"), 3)
        # Over Int the complement of x <= 0 is x >= 1, so (ite (<= x 0) a b)
        # and (ite (>= x 1) b a) have one key, and (ite (>= x 0) b a) another.
        source = "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n"
        source += "".join("(assert (>= (+ (ite %s) y) 1))\n" % ite for ite in (
            "(<= x 0) x y", "(>= x 1) y x", "(>= x 0) y x"))
        source += "(assert (<= y 0))\n(assert (<= (- x) 0))\n(check-sat)\n"
        graph = proof_to_lean._validate_graph(source, proof_certificate.export_clause_log_certificate(source))
        ites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_ITE and graph.is_arith(node)]
        keys = [proof_to_lean._real_atom_key(graph, node) for node in ites]
        self.assertEqual(len(ites), 6)  # the three of the input and the rewriter's form of each
        self.assertEqual(sorted(keys.count(key) for key in set(keys)), [2, 4])
        self.assertEqual(keys[0], keys[1])  # the input's ites come first (ids are topological)
        self.assertNotEqual(keys[1], keys[2])
        self.assertEqual(sorted(key[1][2] for key in set(keys)), [0, 1])

    def test_legacy_unsupported_label_is_a_coefficient_free_farkas(self):
        # theory_lra labels a conflict (_ th-lemma arith unsupported) when
        # its own Farkas check fails (a lattice conflict); the exporter keeps
        # it as a farkas step without coefficients, which the reconstructor
        # shape-checks (held integer linear premises, false conclusion) and
        # states for first | omega | grind, like a stripped Farkas step.
        for name in LEGACY_UNSUPPORTED_INPUTS:
            source = LIA_INPUTS[name]
            with self.subTest(name=name):
                context = z3.Context(proof=True)
                solver = z3.Solver(ctx=context)
                solver.set("combined_solver.ignore_solver1", True)
                solver.add(z3.parse_smt2_string(proof_certificate._assertion_commands(source), ctx=context))
                self.assertEqual(solver.check(), z3.unsat)
                labels = [node for node in _proof_nodes(solver.proof())
                          if node.decl().name() == "th-lemma"
                          and [str(p) for p in node.decl().params()] == ["arith", "unsupported"]]
                self.assertTrue(labels, "theory_lra no longer labels the conflict unsupported: if it now "
                                "emits farkas or lp-integer-lattice, drop the label assertions here and in "
                                "test_proof_certificate.py and keep the certificate checks (the exporter "
                                "mapping stays covered by its _FakeDecl cases)")
                self.assertTrue(all(z3.is_false(node.arg(node.num_args() - 1)) and node.num_args() > 1
                                    for node in labels))
                certificate = proof_certificate.export_certificate(source)
                self.assertEqual(certificate["fragment"], "qf_lia")
                nodes = [node for node in _th_lemma_nodes(certificate) if _parameters(certificate, node) == ["farkas"]]
                self.assertEqual(len(nodes), len(labels))
                graph = proof_to_lean._validate_graph(source, certificate)
                for node in nodes:
                    arguments = certificate["nodes"][node]["arguments"]
                    self.assertGreater(len(arguments), 1)
                    self.assertEqual(graph.kind(arguments[-1]), z3.Z3_OP_FALSE)
                    proof_to_lean._check_th_lemma(graph, node)
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertIn("first | omega | grind", text)
                self.assertNotIn("sorry", text)
                # The region is rationally feasible, so no coefficients refute
                # the premises: a farkas with coefficients is rejected before Lean.
                tampered = copy.deepcopy(certificate)
                node = nodes[0]
                premises = len(tampered["nodes"][node]["arguments"]) - 1
                tampered["declarations"][tampered["nodes"][node]["declaration"]]["parameters"] = ["farkas"] + ["1"] * premises
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not refute"):
                    proof_to_lean.reconstruct(source, tampered)

    def test_tampered_farkas_coefficients_are_rejected_before_lean(self):
        self.assertIn("farkas", _hints(self.branching))
        node = next(n for n in _th_lemma_nodes(self.branching) if _parameters(self.branching, n)[0] == "farkas")
        parameters = _parameters(self.branching, node)
        self.assertEqual(parameters[1:], ["1", "5", "3"])
        # The first literal is the equality 3x + 5y = 7, whose multiplier is
        # solved for (its coefficient is a placeholder); the inequality
        # weights must be right.
        for position in (2, 3):
            tampered = copy.deepcopy(self.branching)
            tampered["declarations"][tampered["nodes"][node]["declaration"]]["parameters"][position] = "7"
            with self.subTest(position=position):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not refute"):
                    proof_to_lean.reconstruct(LIA_INPUTS["lia_branching"], tampered)

    def test_leaf_keys_identify_atoms_up_to_orientation_scaling_and_complement(self):
        # The cnf lemmas' propagation proofs bridge two theory atoms that
        # denote one constraint, or complementary ones (see _leaf_bridges):
        # (< x y) and (>= x y) are complements over Int (the strict side
        # tightened), (<= (* 2 x) (* 2 y)) is (<= x y) scaled, (= y x) is
        # (= x y) reoriented, and (= (* -2 x) (* -2 y)) the same equality
        # with a negative leading coefficient.
        source = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (or (< x y) (>= x y)))
(assert (or (<= (* 2 x) (* 2 y)) (<= x y)))
(assert (or (= y x) (= x y) (= (* -2 x) (* -2 y))))
(assert false)
(check-sat)
"""
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        # The atoms as the input states them (the log adds normalized forms).
        atoms = {}
        for assertion in graph.assertions:
            for node in graph.arguments(assertion):
                atoms.setdefault(graph.kind(node), []).append(node)
        (less,), (at_least,) = atoms[z3.Z3_OP_LT], atoms[z3.Z3_OP_GE]
        less_key, less_complement = proof_to_lean._leaf_key(graph, less)
        at_least_key, at_least_complement = proof_to_lean._leaf_key(graph, at_least)
        self.assertEqual(less_key, at_least_complement)
        self.assertEqual(less_complement, at_least_key)
        self.assertNotEqual(less_key, at_least_key)
        self.assertEqual(len(atoms[z3.Z3_OP_LE]), 2)
        self.assertEqual(len({proof_to_lean._leaf_key(graph, node) for node in atoms[z3.Z3_OP_LE]}), 1)
        equalities = atoms[z3.Z3_OP_EQ]
        self.assertEqual(len(equalities), 3)
        self.assertEqual(len({proof_to_lean._leaf_key(graph, node) for node in equalities}), 1)
        self.assertIsNone(proof_to_lean._leaf_key(graph, equalities[0])[1])  # no complement for a disequality
        leaves = {}
        for node in [less, at_least] + atoms[z3.Z3_OP_LE] + equalities:
            proof_to_lean._boolean_structure(graph, node, {}, {}, leaves)
        bridges = proof_to_lean._leaf_bridges(graph, leaves)
        rendered = sorted(proof_to_lean._render_structure(bridge) for bridge, _ in bridges)
        self.assertEqual(len(rendered), 1 + 1 + 2)  # complement, scaling, the equality chain
        self.assertIn("(Iff (formula_%d _atoms _vars) (Not (formula_%d _atoms _vars)))" % (
            min(less, at_least), max(less, at_least)), rendered)
        self.assertEqual(sum("Not" in bridge for bridge in rendered), 1)
        for _, definitions in bridges:
            self.assertTrue(all(name.startswith(("formula_", "term_")) for name in definitions))

    def test_complementary_leaf_groups_are_joined_by_one_bridge(self):
        # Two groups of two complementary leaves each: a chain through each
        # group and one bridge between the groups' first leaves, which the
        # chains carry to the other members.
        source = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (or (< x y) (> y x) (>= x y) (<= y x)))
(assert false)
(check-sat)
"""
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        (clause,) = [assertion for assertion in graph.assertions if graph.kind(assertion) == z3.Z3_OP_OR]
        leaves = {}
        proof_to_lean._boolean_structure(graph, clause, {}, {}, leaves)
        self.assertEqual(len(leaves), 4)
        self.assertEqual(len({proof_to_lean._leaf_key(graph, leaf)[0] for leaf in leaves}), 2)
        bridges = [bridge for bridge, _ in proof_to_lean._leaf_bridges(graph, leaves)]
        self.assertEqual(len(bridges), 1 + 1 + 1)
        self.assertEqual(sum(bridge[2][0] == "not" for bridge in bridges), 1)
        groups = {}
        for leaf in sorted(leaves):
            groups.setdefault(proof_to_lean._leaf_key(graph, leaf)[0], []).append(leaf)
        first, second = sorted(groups.values())
        self.assertEqual(sorted((bridge[1][1], bridge[2][1]) for bridge in bridges if bridge[2][0] != "not"),
                         [tuple(first), tuple(second)])
        (joint,) = [bridge for bridge in bridges if bridge[2][0] == "not"]
        self.assertEqual((joint[1][1], joint[2][1][1]), (first[0], second[0]))

    def test_fragment_and_sort_consistency(self):
        source = LIA_INPUTS["lia_gomory"]
        for fragment in ("qf_lra", "qf_uflra"):
            relabelled = copy.deepcopy(self.gomory)
            relabelled["fragment"] = fragment
            with self.subTest(fragment=fragment):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "Int arithmetic|uninterpreted"):
                    proof_to_lean.reconstruct(source, relabelled)
        relabelled = copy.deepcopy(self.gomory)
        relabelled["fragment"] = "propositional"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "cannot contain arithmetic"):
            proof_to_lean.reconstruct(source, relabelled)
        # A Real declaration next to the Int ones, a fractional Int numeral, a
        # mixed predicate, Int division, and an Int-valued function.
        numeral = next(index for index, d in enumerate(self.gomory["declarations"]) if d["kind"] == z3.Z3_OP_ANUM)
        predicate = next(index for index, d in enumerate(self.gomory["declarations"]) if d["kind"] == z3.Z3_OP_LE)
        variable = next(index for index, d in enumerate(self.gomory["declarations"])
                        if d["kind"] == z3.Z3_OP_UNINTERPRETED and d["range"] == "Int")
        addition = next(index for index, d in enumerate(self.gomory["declarations"]) if d["kind"] == z3.Z3_OP_ADD)
        for mutate, message in [
            (lambda d: d.append({"kind": z3.Z3_OP_UNINTERPRETED, "name": "r", "domain": [], "range": "Real",
                                 "parameters": []}), "cannot mix Int and Real arithmetic"),
            (lambda d: d[numeral].update(name="1/2"), "invalid Int numeral declaration"),
            (lambda d: d[predicate].update(domain=["Int", "Real"]), "invalid arithmetic predicate declaration"),
            (lambda d: d[addition].update(kind=z3.Z3_OP_DIV, name="/"), "unsupported arithmetic declaration"),
            # An Int-valued function is a valid declaration since qf_uflia; the
            # variable's nodes no longer fit it.
            (lambda d: d[variable].update(domain=["Int"]), "wrong number of arguments"),
            (lambda d: d[variable].update(domain=["Proof"]), "unsupported arithmetic function declaration"),
        ]:
            tampered = copy.deepcopy(self.gomory)
            mutate(tampered["declarations"])
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(source, tampered)
        # The Real twin of the input (same text with Real sorts and numerals)
        # does not bind to the Int certificate.
        twin = source.replace(" Int)", " Real)")
        for digit in "1234":
            twin = twin.replace(" %s " % digit, " %s.0 " % digit).replace(" %s)" % digit, " %s.0)" % digit)
        twin_certificate = copy.deepcopy(self.gomory)
        twin_certificate["source_smt2"] = twin
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "in fragment qf_lra, not qf_lia"):
            proof_to_lean.reconstruct(twin, twin_certificate)

    def test_integer_atoms_are_tightened_in_the_replay_and_the_reconstructor(self):
        context = z3.Context()
        x = z3.Int("x", context)
        relation, terms, constant = proof_clause_log._constraint(x < 3)
        self.assertEqual((relation, constant), ("<=", -2))
        relation, terms, constant = proof_clause_log._constraint(z3.Not(z3.IntVal(5, context) <= x))
        self.assertEqual((relation, constant), ("<=", -4))
        # The canonical keys identify the three spellings of x <= 4.
        normalizer = proof_clause_log._Normalizer()
        keys = {normalizer.key(formula) for formula in (x < 5, x <= 4, z3.Not(z3.IntVal(5, context) <= x))}
        self.assertEqual(len(keys), 1)
        # Real atoms keep their strictness.
        r = z3.Real("r", context)
        self.assertEqual(proof_clause_log._constraint(r < 3)[0], "<")
        # The reconstructor tightens the same way: a strict Int literal of a
        # certificate becomes a non-strict constraint.
        strict = proof_certificate.export_clause_log_certificate(LIA_INPUTS["lia_strict"])
        graph = proof_to_lean._validate_graph(LIA_INPUTS["lia_strict"], strict)
        self.assertEqual(graph.numeric, "Int")
        self.assertEqual(graph.fragment, "qf_lia")
        atoms = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_LE]
        self.assertTrue(atoms)
        for atom in atoms:
            relation, _, constant = proof_to_lean._polarity_constraint(graph, atom, False)
            self.assertEqual(relation, "<=")
            self.assertEqual(constant.denominator, 1)

    def test_div_mod_and_abs_render_as_lean_integer_operators(self):
        source = LIA_INPUTS["lia_div"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertIn("arith", _hints(certificate))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("-- Int div and mod by a numeral are Lean's Euclidean / and %", text)
        self.assertRegex(text, r"def term_\d+ \(_atoms : Nat -> Prop\) \(_vars : Nat -> Int\) : Int := "
                               r"\(\(term_\d+ _atoms _vars\) / \(term_\d+ _atoms _vars\)\)")
        self.assertRegex(text, r": Int := \(\(term_\d+ _atoms _vars\) % \(term_\d+ _atoms _vars\)\)")
        self.assertNotIn("noncomputable", text)
        self.assertNotIn("Rat", text)
        # The three axioms are th-lemmas without coefficients, proved by the
        # integer tactic.
        arith_nodes = [node for node in _th_lemma_nodes(certificate) if _parameters(certificate, node) == ["arith"]]
        self.assertEqual(len(arith_nodes), 3)
        self.assertIn("first | omega | grind", text)
        # abs is Lean's ite with the classical instance, so its definitions
        # are noncomputable like an ite's, and its negative branch is the
        # difference from zero (proof_to_lean._negation); the negative
        # divisor is a negated numeral under %, and the quotient by it the
        # difference a theorem equates with Lean's / (_negative_quotient).
        abs_source = LIA_INPUTS["lia_abs"]
        abs_text = proof_to_lean.reconstruct(abs_source, proof_certificate.export_clause_log_certificate(abs_source))
        self.assertRegex(abs_text, r"noncomputable def term_\d+ \(_atoms : Nat -> Prop\) \(_vars : Nat -> Int\) : Int := "
                                   r"\(@ite Int \(\(term_(\d+) _atoms _vars\) >= \(\(0 : Int\)\)\) "
                                   r"\(Classical.propDecidable _\) \(term_\1 _atoms _vars\) "
                                   r"\(\(\(0 : Int\)\) - \(term_\1 _atoms _vars\)\)\)")
        negative_source = LIA_INPUTS["lia_negative_divisor"]
        negative_text = proof_to_lean.reconstruct(
            negative_source, proof_certificate.export_clause_log_certificate(negative_source))
        self.assertRegex(negative_text, r": Int := \(-\(term_\d+ _atoms _vars\)\)")
        self.assertRegex(negative_text, r": Int := \(\(term_\d+ _atoms _vars\) % \(term_\d+ _atoms _vars\)\)")
        self.assertRegex(
            negative_text, r"def (term_\d+) .* : Int := \(\(\(0 : Int\)\) - \((\(term_\d+ _atoms _vars\)) / "
                           r"\(\(\(0 : Int\)\) - (\(term_\d+ _atoms _vars\))\)\)\)\n"
                           r"theorem \1_quotient .* : \(\1 _atoms _vars\) = \(\2 / \3\) := _div_neg _ _\n")
        self.assertNotRegex(negative_text, r": Int := \(\(term_\d+ _atoms _vars\) / ")
        self.assertNotIn("_quotient", text)

    def test_rem_is_stated_at_its_numeral_divisor(self):
        # Z3's rem is (ite (>= k 0) (mod t k) (- (mod t k))); at a numeral k
        # Lean states it as t % k, or 0 - t % k for a negative k, and each rem
        # term reaches the certificate with its two axioms as arith hints.
        source = LIA_INPUTS["lia_rem"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        rem = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_REM)
        self.assertEqual((declarations[rem]["name"], declarations[rem]["domain"], declarations[rem]["range"]),
                         ("rem", ["Int", "Int"], "Int"))

        def rem_axiom(node):
            clause = nodes[nodes[node]["arguments"][-1]]
            return declarations[clause["declaration"]]["name"] == "or" and any(
                declarations[nodes[literal]["declaration"]]["name"] == "="
                and nodes[nodes[literal]["arguments"][0]]["declaration"] == rem for literal in clause["arguments"])

        arith = [node for node in _th_lemma_nodes(certificate) if _parameters(certificate, node) == ["arith"]]
        self.assertEqual(sum(map(rem_axiom, arith)), 4)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("-- Int rem by a numeral k is Z3's (ite (>= k 0) (mod t k) (- (mod t k)))", text)
        graph = proof_to_lean._validate_graph(source, certificate)
        signs = []
        for node in range(len(graph.nodes)):
            if graph.kind(node) != z3.Z3_OP_REM:
                continue
            divisor = proof_to_lean._integer_divisor(graph, node)
            signs.append(divisor > 0)
            remainder = r"\(term_\d+ _atoms _vars\) % \(term_\d+ _atoms _vars\)"
            self.assertRegex(text, r"def term_%d \(_atoms : Nat -> Prop\) \(_vars : Nat -> Int\) : Int := %s\n" % (
                node, r"\(%s\)" % remainder if divisor > 0 else r"\(\(\(0 : Int\)\) - \(%s\)\)" % remainder))
        self.assertEqual(sorted(signs), [False, True])
        rem_node = next(index for index, raw in enumerate(nodes) if raw["declaration"] == rem)
        for mutate, message in [
            (lambda c: c["declarations"][rem].update(name="mod"), "unsupported arithmetic declaration: mod"),
            (lambda c: c["declarations"][rem].update(domain=["Int"]), "invalid arithmetic declaration arity"),
            (lambda c: c["nodes"][rem_node]["arguments"].__setitem__(1, c["nodes"][rem_node]["arguments"][0]),
             "integer rem by a nonconstant or zero"),
            # mod for rem agrees with rem at a positive divisor, but the
            # theorem would no longer state the input.
            (lambda c: c["declarations"][rem].update(kind=z3.Z3_OP_MOD, name="mod"), "do not match the original input"),
        ]:
            tampered = copy.deepcopy(certificate)
            mutate(tampered)
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(source, tampered)
        # A Real certificate never declares rem.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        real_source = Z3TEST_LRA_INPUTS["lra_farkas"]
        real = proof_certificate.export_clause_log_certificate(real_source)
        addition = next(index for index, d in enumerate(real["declarations"]) if d["kind"] == z3.Z3_OP_ADD)
        real["declarations"][addition].update(kind=z3.Z3_OP_REM, name="rem")
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unsupported arithmetic declaration: rem"):
            proof_to_lean.reconstruct(real_source, real)

    def test_legacy_axioms_resolve_with_true_and_dead_branches_may_divide_by_zero(self):
        # The legacy core states the div and mod axioms as (or false l) and
        # resolves false away with the unit true (a true-axiom step).
        source = LIA_INPUTS["lia_div"]
        certificate = proof_certificate.export_certificate(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        self.assertIn("True.intro", proof_to_lean.reconstruct(source, certificate))
        true_axiom = next(index for index, raw in enumerate(nodes)
                          if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_PR_TRUE)
        false_node = next(index for index, raw in enumerate(nodes)
                          if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_FALSE)
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][true_axiom]["arguments"] = [false_node]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "true-axiom must conclude true"):
            proof_to_lean.reconstruct(source, tampered)
        # The unit true matches false literals only: resolving it against a
        # clause without one (a triangle-eq axiom) is rejected. The axiom
        # must precede the resolution it is put into (since Z3's rewriter
        # leaves equalities unnormalized, upstream #11698, the first
        # triangle-eq follows the first such resolution).
        resolutions = [index for index, raw in enumerate(nodes)
                       if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_PR_UNIT_RESOLUTION
                       and true_axiom in raw["arguments"]]
        triangles = [n for n in _th_lemma_nodes(certificate) if _parameters(certificate, n) == ["triangle-eq"]]
        resolution, triangle = next((r, t) for r in resolutions for t in triangles if t < r)
        tampered = copy.deepcopy(certificate)
        tampered["nodes"][resolution]["arguments"][0] = triangle
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unit-resolution"):
            proof_to_lean.reconstruct(source, tampered)
        # Z3's rewriter cancels the common factor of (div (* 2 x3) (- 2))
        # through an ite whose dead branch is (div (* 2 x3) 0): such a term
        # may appear in a proof step, never in the assertions the theorem
        # states (test_integer_division_declarations_and_divisors_are_checked).
        source = random_division_instance(LEGACY_DIVISION_SEEDS[0])
        certificate = proof_certificate.export_certificate(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        zero = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_ANUM and d["name"] == "0")
        by_zero = [index for index, raw in enumerate(nodes) if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_IDIV
                   and nodes[raw["arguments"][1]]["declaration"] == zero]
        self.assertTrue(by_zero, "the dead branch dividing by zero is no longer in the proof")
        graph = proof_to_lean._validate_graph(source, certificate)
        stated = set()
        for assertion in certificate["assertions"]:
            stated |= proof_to_lean._reachable(graph, assertion)[0]
        self.assertFalse(stated & set(by_zero))
        self.assertIn("theorem unsat", proof_to_lean.reconstruct(source, certificate))

    def test_arith_th_lemmas_are_shape_checked_and_left_to_lean(self):
        source = LIA_INPUTS["lia_div"]
        exported = proof_certificate.export_clause_log_certificate(source)
        node = next(n for n in _th_lemma_nodes(exported) if _parameters(exported, n) == ["arith"])
        declaration = exported["nodes"][node]["declaration"]
        # An arith lemma takes no coefficients, concludes a clause, and each
        # of its literals, under any negations, is a linear arithmetic atom;
        # so is each premise (the legacy core's cuts list theirs).
        tampered = copy.deepcopy(exported)
        tampered["declarations"][declaration]["parameters"] = ["arith", "1"]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "arith th-lemma takes no coefficients"):
            proof_to_lean.reconstruct(source, tampered)
        tampered = copy.deepcopy(exported)
        false_node = next(index for index, raw in enumerate(tampered["nodes"])
                          if tampered["declarations"][raw["declaration"]]["kind"] == z3.Z3_OP_FALSE)
        tampered["nodes"].append({"declaration": declaration, "arguments": [false_node]})
        tampered["rule_counts"]["th-lemma"] += 1
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "arith th-lemma must conclude a clause"):
            proof_to_lean.reconstruct(source, tampered)
        tampered = copy.deepcopy(exported)
        equivalence = next(index for index, raw in enumerate(tampered["nodes"])
                           if tampered["declarations"][raw["declaration"]]["kind"] == z3.Z3_OP_EQ
                           and tampered["declarations"][raw["declaration"]]["domain"] == ["Bool", "Bool"])
        tampered["nodes"].append({"declaration": declaration, "arguments": [equivalence]})
        tampered["rule_counts"]["th-lemma"] += 1
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "not a linear arithmetic atom"):
            proof_to_lean.reconstruct(source, tampered)
        tampered = copy.deepcopy(exported)
        clause_step = next(index for index, raw in enumerate(tampered["nodes"])
                           if tampered["declarations"][raw["declaration"]]["range"] == "Proof"
                           and tampered["declarations"][tampered["nodes"][raw["arguments"][-1]]["declaration"]]["kind"]
                           == z3.Z3_OP_OR)
        with_premise = len(tampered["declarations"])
        tampered["declarations"].append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma",
                                         "domain": ["Proof", "Bool"], "range": "Proof", "parameters": ["arith"]})
        tampered["nodes"].append({"declaration": with_premise,
                                  "arguments": [clause_step, tampered["nodes"][node]["arguments"][-1]]})
        tampered["rule_counts"]["th-lemma"] += 1
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "not a linear arithmetic atom"):
            proof_to_lean.reconstruct(source, tampered)  # a premise proving a clause is no held atom
        # Over Real atoms the shape check passes too (grind proves the
        # clause): a farkas lemma relabelled arith loses its coefficients but
        # stays a theory tautology.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        real_source = Z3TEST_LRA_INPUTS["lra_farkas"]
        real = proof_certificate.export_clause_log_certificate(real_source)
        real["declarations"][real["nodes"][_th_lemma_nodes(real)[0]]["declaration"]]["parameters"] = ["arith"]
        self.assertIn("grind", proof_to_lean.reconstruct(real_source, real))

    def test_integer_division_declarations_and_divisors_are_checked(self):
        source = LIA_INPUTS["lia_div"]
        exported = proof_certificate.export_clause_log_certificate(source)
        declarations = exported["declarations"]
        div = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_IDIV)
        mod = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_MOD)
        self.assertEqual((declarations[div]["name"], declarations[div]["domain"], declarations[div]["range"]),
                         ("div", ["Int", "Int"], "Int"))
        self.assertEqual(declarations[mod]["name"], "mod")
        div_node = next(index for index, raw in enumerate(exported["nodes"]) if raw["declaration"] == div)
        three = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_ANUM and d["name"] == "3")
        self.assertEqual(exported["nodes"][exported["nodes"][div_node]["arguments"][1]]["declaration"], three)
        # Lean's / and % are total where SMT-LIB's div and mod by zero are
        # uninterpreted: a zero or nonconstant divisor is rejected on every
        # node the theorem states (the assertions and their subterms),
        # whether or not a theory lemma mentions it.
        for mutate, message in [
            (lambda c: c["declarations"][three].update(name="0"), "integer div by a nonconstant or zero"),
            (lambda c: c["nodes"][div_node]["arguments"].__setitem__(1, c["nodes"][div_node]["arguments"][0]),
             "integer div by a nonconstant or zero"),
            (lambda c: c["declarations"][div].update(kind=z3.Z3_OP_DIV, name="/"), "unsupported arithmetic declaration"),
            # rem is an Int operator too, but no longer the input's.
            (lambda c: c["declarations"][div].update(kind=z3.Z3_OP_REM, name="rem"), "do not match the original input"),
            (lambda c: c["declarations"][mod].update(name="div"), "unsupported arithmetic declaration"),
            (lambda c: c["declarations"][div].update(domain=["Int"]), "invalid arithmetic declaration arity"),
            (lambda c: c["declarations"][div].update(domain=["Int", "Real"]), "arithmetic declarations take Int"),
        ]:
            tampered = copy.deepcopy(exported)
            mutate(tampered)
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, message):
                    proof_to_lean.reconstruct(source, tampered)
        # The input is bound structurally: the same text with mod for div
        # does not match the certificate.
        swapped = source.replace("(div x 3)", "(mod x 3)")
        tampered = copy.deepcopy(exported)
        tampered["source_smt2"] = swapped
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "do not match the original input"):
            proof_to_lean.reconstruct(swapped, tampered)
        # A Real certificate never declares the integer operators.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        real_source = Z3TEST_LRA_INPUTS["lra_farkas"]
        real = proof_certificate.export_clause_log_certificate(real_source)
        addition = next(index for index, d in enumerate(real["declarations"]) if d["kind"] == z3.Z3_OP_ADD)
        real["declarations"][addition].update(kind=z3.Z3_OP_IDIV, name="div")
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unsupported arithmetic declaration: div"):
            proof_to_lean.reconstruct(real_source, real)
        # The replay keys div, mod, and rem atoms by identity, so the arith
        # axioms' literals are linear constraints over them.
        context = z3.Context()
        x = z3.Int("x", context)
        relation, terms, constant = proof_clause_log._constraint(3 * (x / 3) + x % 3 == x)
        self.assertEqual((relation, constant, sorted(terms.values())), ("=", 0, [-1, 1, 3]))
        remainder = z3.ArithRef(z3.Z3_mk_rem(context.ref(), x.as_ast(), z3.IntVal(-3, context).as_ast()), context)
        relation, terms, constant = proof_clause_log._constraint(remainder == -(x % -3))
        self.assertEqual((relation, constant, sorted(terms.values())), ("=", 0, [1, 1]))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "integer rem is supported only by a nonzero"):
            proof_clause_log._constraint(
                z3.ArithRef(z3.Z3_mk_rem(context.ref(), x.as_ast(), x.as_ast()), context) == x)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "nonzero constant"):
            proof_clause_log._constraint(x / 0 == x)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "nonzero constant"):
            proof_clause_log._constraint(x % z3.Int("y", context) == x)

    def test_wide_rewrite_keys_strict_integer_atoms_as_complements(self):
        # A rewrite over more than _NORMALIZED_REWRITE_ATOMS atoms names each
        # linear atom once and treats the names as opaque: a tightened strict
        # atom (x < 5 is x - 4 <= 0) must get the name of the bound it
        # contradicts (x >= 5 is Not (x - 4 <= 0)), as over Real, or the
        # propositional lemma cannot see that they are complementary.
        source = wide_rewrite_instance()
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.assertIn("private theorem normalized_rewrite_", text)
        self.assertEqual(text.count("  let _atom"), 18)
        self.assertEqual(text.count("<-> (Not _atom"), 18)
        self.assertIn("(Not _atom0)", text)
        # The empty cut hint names its own defect, not the sort.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "cut hint without literals"):
            proof_clause_log.check_linear_hint("cut", [])

    def test_farkas_multipliers_cancel_the_variables(self):
        # Facts 0 <= form, form = (terms, constant); equalities hold both ways.
        multipliers = proof_to_lean._farkas_multipliers
        x, y = 1, 2
        # x >= 1 and x <= 0: the hint's coefficients as they are.
        self.assertEqual(multipliers([({x: 1}, -1), ({x: -1}, 0)], [1, 1], [False, False]), [1, 1])
        # x <= -1 and 2x = 0: the equality's multiplier is solved for (its
        # hint coefficient, 7, is ignored), here positive...
        self.assertEqual(multipliers([({x: -1}, -1), ({x: 2}, 0)], [1, 7], [False, True]),
                         [1, Fraction(1, 2)])
        # ...and here negative (x >= 1 and x = 0): the caller turns it around.
        self.assertEqual(multipliers([({x: 1}, -1), ({x: 1}, 0)], [1, 1], [False, True]), [1, -1])
        # Through two equalities: x >= y + 1, x = 2y (0 <= 2y - x), y = 0 (0 <= y).
        self.assertEqual(multipliers([({x: 1, y: -1}, -1), ({x: -1, y: 2}, 0), ({y: 1}, 0)], [3, 1, 1],
                                     [False, True, True]), [3, 3, -3])
        # Equalities inconsistent on their own (x = 0, x = 1) refute alone,
        # whatever the inequalities: the combination's constant is -1.
        self.assertEqual(multipliers([({y: 1}, 0), ({x: 1}, 0), ({x: 1}, -1)], [5, 1, 1], [False, True, True]),
                         [0, -1, 1])
        # A negative inequality coefficient, or variables that do not cancel, give nothing.
        self.assertIsNone(multipliers([({x: 1}, -1), ({x: -1}, 0)], [1, -1], [False, False]))
        self.assertIsNone(multipliers([({x: 1}, -1), ({y: -1}, 0)], [1, 1], [False, False]))

    def test_wide_farkas_conflicts_with_large_coefficients_get_their_combination(self):
        # At the shipped thresholds, the two 21-literal lemmas with seven- and
        # eight-digit coefficients of QF_LIA cut_lemma_03_012 are proved by
        # their combination first; its 3- and 4-literal lemmas are left to omega.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_03_012.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source, options=_OLD_BRANCHING)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("have _sum : "), 2)

    def test_combinations_are_balanced_sums_proved_by_linear_normalization(self):
        # Five facts 0 <= y - x_i: the sum and its nonnegativity proof nest as
        # one balanced tree, so no partial sum holds more than half the
        # summands below the root, and the identity goes to simp's linear
        # normalization before omega.
        bounds = [("x%d" % i, "y", False, "_p%d" % i, False, ({i: -1, 9: 1}, 0), set()) for i in range(5)]
        bounds.append(("((4 : Int))", "((0 : Int))", False, "_q", False, ({}, -4), set()))
        combination, nonnegative, total, _ = proof_to_lean._combination_sum(bounds, [Fraction(1)] * 6)
        summand = "((1 : Int)) * (%s - %s)"
        self.assertEqual(combination, "(((%s + %s) + %s) + ((%s + %s) + %s))" % (
            summand % ("y", "x0"), summand % ("y", "x1"), summand % ("y", "x2"),
            summand % ("y", "x3"), summand % ("y", "x4"), summand % ("((0 : Int))", "((4 : Int))")))
        self.assertTrue(nonnegative.startswith("(Int.add_nonneg (Int.add_nonneg (Int.add_nonneg "))
        self.assertEqual(total, -4)
        summands = ["s%d" % i for i in range(202)]
        tree, _ = proof_to_lean._balanced_sum(summands, summands)
        self.assertEqual(re.findall(r"s\d+", tree), summands)
        # The leaves s0 ... s201 hold no parentheses, so the deepest
        # parenthesis nesting is the depth of the tree.
        depth, nesting = 0, 0
        for character in tree:
            nesting += {"(": 1, ")": -1}.get(character, 0)
            depth = max(depth, nesting)
        self.assertEqual(depth, 8)  # ceil(log2 202); right-nested it was 201.
        self.assertEqual(proof_to_lean._sum_identity(None, "_sum", "(a + b)", -1, set()),
                         "have _sum : (a + b) = ((-1 : Int)) := by first | (simp +arith only []; done) | omega")

    def test_split_certificates_refute_bounds_without_an_integer_point(self):
        # Facts 0 <= form, form = (terms, constant); an equality holds both ways.
        certificate = proof_to_lean._split_certificate
        x, y = 1, 2
        # 2x >= 1 and 2x <= 1 hold at x = 1/2: no combination refutes them,
        # the split on x does, each side a combination with the split's fact.
        split, bound, below, above = certificate([({x: 2}, -1), ({x: -2}, 1)], [False, False], 1)
        self.assertEqual(set(split), {x})
        self.assertTrue(all(multiplier >= 0 for multiplier in below + above))
        # 2x = 2y + 1 (lia_gcd) as one equality, whose multipliers take any sign.
        self.assertIsNotNone(certificate([({x: 2, y: -2}, -1)], [True]))
        # Bounds with an integer point (x = 0 or 1), and the empty clause
        # (no bound at all), have none.
        self.assertIsNone(certificate([({x: 1}, 0), ({x: -1}, 1)], [False, False]))
        self.assertIsNone(certificate([], []))
        # A split with no atom is no split: 2x = 1 needs one.
        self.assertIsNone(certificate([({x: 2}, -1), ({x: -2}, 1)], [False, False], 0))
        # Nor is there one when z3 runs out of its budget.
        with patch.object(proof_to_lean, "_SPLIT_RLIMIT", 1):
            self.assertIsNone(certificate([({x: 2}, -1), ({x: -2}, 1)], [False, False]))
        with patch.object(proof_to_lean, "_SPLIT_BOUNDED_RLIMIT", 1):
            self.assertIsNone(certificate([({x: 2}, -1), ({x: -2}, 1)], [False, False], 1))
        # Only an equality's fact may be summed with a negative multiplier.
        bound = ("x", "y", False, "_h", False, ({x: -1, y: 1}, 1), set())
        self.assertIsNone(proof_to_lean._combination_sum([bound], [Fraction(-1)]))
        self.assertIsNotNone(proof_to_lean._combination_sum([bound[:4] + (True,) + bound[5:]], [Fraction(-1)]))

    def test_lattice_lemmas_no_split_refutes_get_a_bounded_tree_of_splits(self):
        # The cut of test_a_cut_no_single_split_refutes_verifies: no single
        # split is found for its 26 bounds, so the lemma is proved by branch
        # and bound over its atoms (_split_tree), a combination at each leaf.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_03_012_cut.smt2").read_text()
        certificate, lemma = cut_refutation(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lines = proof_to_lean._split_combination(graph, lemma)
        self.assertIsNotNone(lines)
        identities, term = lines[:-1], lines[-1]
        self.assertTrue(all(line.startswith("have _sum%d : " % position) for position, line in enumerate(identities)))
        self.assertTrue(term.startswith("exact Classical.byContradiction fun _hn => ((Int.lt_or_le "), term[:200])
        # One leaf more than splits, within the bound, and not a single split.
        self.assertEqual(term.count("Int.lt_or_le"), len(identities) - 1)
        self.assertGreater(len(identities), 2)
        self.assertLessEqual(len(identities), proof_to_lean._SPLIT_TREE_LEAVES)
        # Past the bound there is no tree, and the lemma keeps the omega and grind fallbacks.
        with patch.object(proof_to_lean, "_SPLIT_TREE_LEAVES", len(identities) - 1):
            self.assertIsNone(proof_to_lean._split_combination(graph, lemma))
        # Nor past the bound on its text, which keeps Lean's cost within the
        # lemma's heartbeats (this tree: 204 kB, 26 leaves, within 150,000).
        size = sum(map(len, lines))
        self.assertLessEqual(size, proof_to_lean._SPLIT_TREE_CHARS)
        with patch.object(proof_to_lean, "_SPLIT_TREE_CHARS", size - 1):
            self.assertIsNone(proof_to_lean._split_combination(graph, lemma))
        # Nor when z3 runs out of its budget, for a check (each took at most
        # 71,000 here) or for the whole tree (6.5 million here).
        premises, bounds = proof_to_lean._lemma_bounds(graph, lemma)
        with patch.object(proof_to_lean, "_SPLIT_TREE_RLIMIT", 1):
            self.assertIsNone(proof_to_lean._split_tree(graph, premises, bounds))
        with patch.object(proof_to_lean, "_SPLIT_TREE_BUDGET", 2000000):
            self.assertIsNone(proof_to_lean._split_tree(graph, premises, bounds))
        # z3 over the integers is asked first: these bounds have no integer
        # point, and bounds it finds one for get no tree search at all.
        forms, equalities = [bound[5] for bound in bounds], [bound[4] for bound in bounds]
        self.assertFalse(proof_to_lean._integer_solution(forms, equalities))
        with patch.object(proof_to_lean, "_integer_solution", return_value=True):
            self.assertIsNone(proof_to_lean._split_tree(graph, premises, bounds))
        # Bounds no tree refutes: 2x = 2y + 1 has rational solutions all along
        # a line, so each split leaves both sides open; the bound on the
        # splits stops the search.
        x, y = sorted({key for bound in bounds for key in bound[5][0]})[:2]
        equality = ("_", "_", False, "_h", True, ({x: Fraction(2), y: Fraction(-2)}, Fraction(-1)), set())
        self.assertIsNone(proof_to_lean._split_tree(graph, 0, [equality]))
        self.assertFalse(proof_to_lean._integer_solution([equality[5]], [True]))
        # Nor is there one with an integer point (x = 0 or 1).
        self.assertIsNone(proof_to_lean._split_tree(graph, 0, [
            ("_", "_", False, "_h", False, ({x: Fraction(1)}, Fraction(0)), set()),
            ("_", "_", False, "_h", False, ({x: Fraction(-1)}, Fraction(1)), set())]))
        # z3 over the integers finds one at once in dense bounds around a
        # rational point, where the tree spent 48 s before giving up
        # (twenty atoms, 26 bounds of twelve atoms each, as the cut's).
        rng = random.Random(1)
        point = [Fraction(rng.randint(-50, 50), rng.randint(2, 7)) for _ in range(20)]
        dense = []
        for _ in range(26):
            row = {key: Fraction(rng.randint(-20, 20)) for key in rng.sample(range(20), 12)}
            dense.append(({key: -factor for key, factor in row.items() if factor},
                          sum(factor * point[key] for key, factor in row.items()) + Fraction(rng.randint(0, 3), 4)))
        self.assertTrue(proof_to_lean._integer_solution(dense, [False] * len(dense)))
        # A combination z3 offers that does not refute the facts is not used.
        self.assertFalse(proof_to_lean._refutes([({x: 2}, -1), ({x: -2}, 1)], [False, False], [1, 1]))
        self.assertFalse(proof_to_lean._refutes([({x: 1}, -1), ({x: -1}, 0)], [False, False], [-1, 0]))
        self.assertTrue(proof_to_lean._refutes([({x: 1}, -1), ({x: -1}, 0)], [False, False], [1, 1]))
        # Nor one with fewer multipliers than facts.
        self.assertFalse(proof_to_lean._refutes([({x: 1}, -1), ({x: -1}, 0), ({x: 1}, 5)], [False] * 3, [1, 1]))

    def test_lattice_lemmas_over_twenty_variables_get_a_split(self):
        # QF_LIA cut_lemma_02_002 (z3test smtlib-sample, 2.6 KB): 188 cut,
        # coefficient-free bound, and farkas lemmas over twenty variables,
        # which omega and grind redo the search for (over a minute or six
        # gigabytes each), and Farkas lemmas of 20 and 21 dense bounds with
        # coefficients below _FARKAS_COMBINATION_COEFFICIENT, as costly
        # through omega. Each lattice lemma gets a split (_split_combination),
        # each wide Farkas lemma its combination, and the file is elaborated
        # serially.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_02_002.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lattice = [node for node in _th_lemma_nodes(certificate) if proof_to_lean._lattice_step(graph, node)]
        wide = [node for node in _th_lemma_nodes(certificate) if proof_to_lean._combination_certified(graph, node)
                and len(_parameters(certificate, node)) > proof_to_lean._FARKAS_COMBINATION_BOUNDS]
        self.assertGreater(len(lattice), 100)
        self.assertGreater(len(wide), 50)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("(Int.lt_or_le "), len(lattice))
        self.assertEqual(text.count("have _sum : "), len(wide))
        self.assertTrue(any(max(abs(Fraction(value)) for value in _parameters(certificate, node)[1:])
                            < proof_to_lean._FARKAS_COMBINATION_COEFFICIENT for node in wide))
        self.assertIn("set_option Elab.async false", text)
        # The split states each side as a fact over the atoms: 0 <= s - (k + 1) and 0 <= k - s.
        lemma = text.split("private theorem th_lemma_%d " % lattice[0], 1)[1].split("\n\n", 1)[0]
        self.assertIn("  first\n    | (have _sum0 : ", lemma)
        self.assertIn("\n       have _sum1 : ", lemma)
        self.assertIn("(Int.sub_nonneg_of_le (Int.lt_iff_add_one_le.mp _s))", lemma)
        self.assertIn("(Int.sub_nonneg_of_le _s)", lemma)

    def test_negated_wide_distincts_are_reconstructed_linearly(self):
        # Every one of the 780 pairs of a negated 40-term distinct is
        # refuted. The rewrite into their disjunction went to grind, which
        # ran out of heartbeats; it is now one De Morgan step per pair, the
        # steps of each of the distinct's 25 chunks a theorem of their own
        # over the disjunction's tail defined at the same pair (iter-148: in
        # one block Lean's cost was the square of the pairs). The
        # lemmas discharging the pairs' hypotheses projected each literal
        # with its own Or.inr chain (a 2.7 MB line), then from tails of the
        # negated clause, an Or.inr per literal since the tail (295 kB for
        # the three lemmas); they are chains of classical_or_intro now
        # (_cases_lemma), 33 bytes a literal here, where every hypothesis is
        # the negation of its literal. Wide lemmas are outlined apart. As
        # one chain, Lean's cost on a lemma grew faster than its clause
        # (test_proof_to_lean_wide_lemma), so since iter-150 the three
        # lemmas over more than _CHUNKED_OPERANDS literals (779, 519, 258)
        # are chains of at most _AND_ELIM_STRIDE classical_or_intro, one
        # theorem per piece of the clause over the clause's tail and the
        # refutation's type there (_cases_lemma_pieces): 159 kB of
        # declarations, about 102 bytes a literal, and Lean checks the text
        # in 3.3 s at 1.02 GB where the 1.36 MB of one chain per lemma took
        # 5.1 s at 1.41 GB.
        source = pinned_negated_distinct_source(40)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        text = proof_to_lean.reconstruct(source, certificate)
        (rewrite,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                      and graph.kind(graph.arguments(graph.conclusion(node))[0]) == z3.Z3_OP_NOT]
        # The rewrite's own declarations: the tails, the chunks' theorems, and rewrite_N.
        start = text.index("private def rewrite_%d_d" % rewrite)
        end = text.index("\n\n", text.index("private theorem rewrite_%d " % rewrite))
        lemma = text[start:end]
        self.assertNotIn("grind", lemma)
        self.assertEqual(lemma.count("refine Iff.trans Classical.not_and_iff_not_or_not"), 779)
        self.assertIn("  exact Classical.not_not", lemma)
        parts = lemma.split("theorem rewrite_%d_p" % rewrite)[1:]
        self.assertEqual(len(parts), 25)
        self.assertLessEqual(max(part.count("refine ") for part in parts), proof_to_lean._AND_ELIM_STRIDE)
        self.assertEqual(lemma.count("def rewrite_%d_d" % rewrite), 25)
        chains = [line for line in text.split("\n") if "(classical_or_intro " in line]
        widths = [line.count("(classical_or_intro ") + 1 for line in chains]
        for line, width in zip(chains, widths):
            self.assertLess(len(line), 40 * width, width)
            self.assertNotIn("Or.in", line)
        wide = {node: len(graph.clause(graph.conclusion(node))) for node in range(len(graph.nodes))
                if graph.kind(node) == z3.Z3_OP_PR_LEMMA}
        wide = {node: width for node, width in wide.items() if width > proof_to_lean._CHUNKED_OPERANDS}
        self.assertEqual(sorted(wide.values()), [258, 519, 779])
        pieces = [block for block in text.split("\n\n") if block.startswith("private def clause_")]
        for node, width in wide.items():
            levels = [block.rsplit("\n", 1)[1].count("(classical_or_intro ") for block in pieces
                      if block.startswith("private def clause_%d_r" % node)]
            self.assertEqual(len(levels), -(-width // proof_to_lean._AND_ELIM_STRIDE))
            self.assertLessEqual(max(levels), proof_to_lean._AND_ELIM_STRIDE)
            self.assertEqual(sum(levels), width - 1)
            self.assertIn("(clause_%d_p0 _atoms _vars (fun " % node, text)
        self.assertLess(sum(len(block) for block in pieces), 110 * sum(wide.values()))
        self.assertNotIn("_not_tail", text)
        self.assertNotIn("(fun _not_clause => ", text)
        self.assertLess(max(len(line) for line in text.split("\n")), 30000)  # 161,130 before
        # Without the pieces' declarations: 1,561,718 before iter-144, and
        # 1,362,070 with the three lemmas as single chains. Since iter-166 the
        # 780 euf value conflicts (two pinned numerals merged, three
        # literals) each have a congruence path, about 210 bytes next to
        # their grind fallback: 1,337,052 -> 1,502,313, and Lean checks the
        # text in 3.0 s at 1.03 GB (3.2 s at 1.01 GB before).
        self.assertLess(len(text) - sum(len(block) + 2 for block in pieces), 1550000)
        boundaries = proof_to_lean._outline_boundaries(graph)
        # A lemma wider than a chunk is a chunk of its own.
        wide = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_LEMMA
                and len(graph.clause(graph.conclusion(node))) > proof_to_lean._OUTLINE_CHUNK_STEPS]
        self.assertEqual(len(wide), 2)
        self.assertLessEqual(set(wide), boundaries)
        # Twelve terms: under _OUTLINE_PROOF_STEPS proof steps nothing is
        # outlined and no lemma is classical, so the lemma over the 66 pairs
        # refutes them through the negated clause, from its tails.
        source = pinned_negated_distinct_source(12)
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.assertNotIn("private theorem proof_step_", text)
        self.assertIn("let _not_tail64 := ", text)
        self.assertNotIn("classical_or_intro", text)

    def test_negated_distinct_rewrites_of_other_shapes_go_to_grind(self):
        # Only the rewriter's exact disjunction of the pairs, in order, gets
        # the De Morgan proof; a reordered or partial one is left to grind.
        source = pinned_negated_distinct_source(4)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        (rewrite,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                      and graph.kind(graph.arguments(graph.conclusion(node))[0]) == z3.Z3_OP_NOT]
        left, right = graph.arguments(graph.conclusion(rewrite))
        self.assertIsNotNone(proof_to_lean._negated_distinct_rewrite(graph, rewrite, left, right))
        disjuncts = list(graph.arguments(right))

        class Changed:
            """The graph with the disjunction's arguments replaced."""

            def __init__(self, arguments):
                self.changed = tuple(arguments)

            def __getattr__(self, name):
                return getattr(graph, name)

            def arguments(self, node):
                return self.changed if node == right else graph.arguments(node)

        for name, changed in (("rotated", disjuncts[1:] + disjuncts[:1]), ("partial", disjuncts[:-1])):
            with self.subTest(name=name):
                self.assertIsNone(proof_to_lean._negated_distinct_rewrite(Changed(changed), rewrite, left, right))
        # A pair written (= aj ai), first or last, takes eq_comm.
        text = proof_to_lean.reconstruct(source, reversed_pairs_certificate(source))
        lemma = text.split("private theorem rewrite_%d " % rewrite, 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("grind", lemma)
        self.assertIn("(or_congr (Classical.not_not.trans eq_comm) ?_)", lemma)
        self.assertIn("  exact (Classical.not_not.trans eq_comm)", lemma)
        self.assertEqual(lemma.count("eq_comm"), 2)

    def test_cnf_lemmas_project_the_logged_pairs_of_a_wide_distinct(self):
        # The certificate keeps only the pair equalities the proof uses (a
        # few of 435 or 780). With any pair missing the distinct was one
        # opaque leaf, the cnf lemma tying a logged (not (= a b)) to it had
        # no propagation proof, and omega and grind over the unfolded
        # distinct ran out of heartbeats from thirty arguments. A missing
        # pair is now a synthetic leaf rendered as the distinct's conjunct.
        for count in (30, 40):
            with self.subTest(count=count):
                source = wide_distinct_source(count, "Int")
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                (distinct,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT]
                leaves = {}
                pairs = proof_to_lean._distinct_pair_leaves(graph, distinct, leaves)
                self.assertEqual(len(pairs), count * (count - 1) // 2)
                synthetic = [pair for pair in pairs if pair[1] < 0]
                self.assertTrue(leaves)
                self.assertEqual(len(leaves) + len(synthetic), len(pairs))
                # Each reads as the distinct's conjunct, in the same order.
                arguments = [proof_to_lean._term(graph, argument) for argument in graph.arguments(distinct)]
                conjuncts = ["(%s = %s)" % (left, right)
                             for index, left in enumerate(arguments) for right in arguments[index + 1:]]
                self.assertEqual(proof_to_lean._formula_body(graph, distinct, {}),
                                 proof_to_lean._fold("And", ["(Not %s)" % conjunct for conjunct in conjuncts], "True"))
                for pair, conjunct in zip(pairs, conjuncts):
                    if pair in synthetic:
                        self.assertEqual(pair[2], conjunct)
                    else:
                        self.assertEqual(proof_to_lean._formula_body(graph, pair[1], {}), conjunct)
                text = proof_to_lean.reconstruct(source, certificate)
                cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)
                       and distinct in proof_to_lean._reachable(graph, graph.conclusion(node))[0]]
                self.assertGreater(len(cnf), 3)
                for node in cnf:
                    lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
                    self.assertIn("\n  first\n    | (refine Classical.byContradiction ?_\n", lemma)
                # Kept as one leaf, as before: no propagation proof.
                with patch.object(proof_to_lean, "_distinct_pair_leaves", lambda graph, node, leaves: None):
                    self.assertNotIn("Classical.byContradiction", proof_to_lean.reconstruct(source, certificate))

    def test_cnf_lemmas_tie_reordered_distincts_pair_by_pair(self):
        # (distinct c0 ... cn-1) with (not (distinct cn-1 ... c0)): the
        # rewriter refutes the two by sorting the arguments, and the
        # exporter's cnf lemma ties them. As two unrelated leaves the prover
        # found nothing, and omega over the unfolded pairs ran out of
        # heartbeats from twelve arguments. Now each distinct is its pairs:
        # those of the first are the logged (= ci cj) nodes up to twelve and
        # synthetic at 33 (the trimmed log keeps no pair), those of the
        # second synthetic, (cj, ci), each bridged to (ci, cj) by eq_comm.
        original = proof_to_lean._leaf_bridges
        for count in (5, 12, 33):
            with self.subTest(count=count):
                source = reordered_distinct_source(count, "Int")
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                distincts = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT]
                self.assertEqual(len(distincts), 2)
                self.assertEqual(list(graph.distinct_term_sets.values()), [2])
                (cnf,) = [node for node in _th_lemma_nodes(certificate)
                          if set(distincts) <= proof_to_lean._reachable(graph, graph.conclusion(node))[0]]
                self.assertEqual(graph.decl(cnf).parameters, ("cnf",))
                leaves, synthetic = {}, {}
                proof_to_lean._boolean_structure(graph, graph.conclusion(cnf), {}, {}, leaves, synthetic)
                pairs = count * (count - 1) // 2
                # How many pairs are logged nodes (leaves) rather than
                # synthetic depends on what the trimmed log keeps, so only
                # the total is asserted.
                self.assertEqual(len(leaves) + len(synthetic), 2 * pairs)
                bridges = proof_to_lean._leaf_bridges(graph, leaves, synthetic)
                self.assertEqual(len(bridges), pairs)
                for (_, left, right), definitions in bridges:
                    self.assertIsNone(definitions)
                    self.assertLess(left[1], 0)
                    a, b = divmod(-left[1] - 1, len(graph.nodes))
                    self.assertEqual(left[2], "(%s = %s)" % (proof_to_lean._term(graph, a),
                                                             proof_to_lean._term(graph, b)))
                    self.assertEqual(right[2], "(%s = %s)" % (proof_to_lean._term(graph, b),
                                                              proof_to_lean._term(graph, a))
                                     if right[1] < 0 else proof_to_lean._formula(graph, graph.equalities[(b, a)]))
                lemma = proof_to_lean.reconstruct(source, certificate).split(
                    "private theorem th_lemma_%d " % cnf, 1)[1].split("\n\n", 1)[0]
                self.assertIn("\n  first\n    | (refine (fun\n            (_f1 : (Iff ", lemma)
                self.assertEqual(lemma.count("\n          (eq_comm)"), pairs)
                self.assertIn("refine Classical.byContradiction ?_\n", lemma)
                # Without the bridges the pairs of the two are unrelated:
                # no propagation proof, the unfolded fallback alone (the
                # theory clauses of _theory_clauses would restate each
                # bridge as a clause, proved by omega instead of eq_comm).
                with patch.object(proof_to_lean, "_leaf_bridges",
                                  lambda graph, leaves, synthetic=None: original(graph, leaves)), \
                        patch.object(proof_to_lean, "_theory_clauses", lambda *arguments: None):
                    lemma = proof_to_lean.reconstruct(source, certificate).split(
                        "private theorem th_lemma_%d " % cnf, 1)[1].split("\n\n", 1)[0]
                self.assertNotIn("Classical.byContradiction", lemma)


@contextlib.contextmanager
def _combination_only(test):
    """Prove every Int farkas or bound th-lemma with coefficients by its direct combination alone.

    However few its bounds and small its coefficients (_FARKAS_COMBINATION_BOUNDS
    and _FARKAS_COMBINATION_COEFFICIENT are lowered), and with
    the omega and unfolded alternatives dropped, so a combination that does
    not elaborate fails the check instead of falling through to them.
    Yields the list of the th-lemma nodes so proved.
    """
    original = proof_to_lean._grind_lemma
    proved = []

    def grind_lemma(graph, node, prefix, *arguments, structural=None, **options):
        lines, term = original(graph, node, prefix, *arguments, structural=structural, **options)
        if prefix == "th_lemma" and proof_to_lean._combination_certified(graph, node):
            test.assertIsNotNone(structural, "th-lemma %d has no direct combination" % node)
            lines = lines[:lines.index("  first")] + ["  " + line for line in structural]
            proved.append(node)
        return lines, term

    with patch.object(proof_to_lean, "_grind_lemma", grind_lemma), \
            patch.object(proof_to_lean, "_FARKAS_COMBINATION_BOUNDS", 0), \
            patch.object(proof_to_lean, "_FARKAS_COMBINATION_COEFFICIENT", 0):
        yield proved


@contextlib.contextmanager
def _split_only():
    """Prove every Int lattice th-lemma that has a split (_split_combination) by it alone.

    The generalized and unfolded alternatives are dropped, so a split that
    does not elaborate fails the check instead of falling through to them.
    Yields the lists of the lattice th-lemma nodes so proved and of all of them.
    """
    original = proof_to_lean._grind_lemma
    proved, lattice = [], []

    def grind_lemma(graph, node, prefix, *arguments, structural=None, **options):
        lines, term = original(graph, node, prefix, *arguments, structural=structural, **options)
        if prefix == "th_lemma" and proof_to_lean._lattice_step(graph, node):
            lattice.append(node)
            if structural is not None:
                lines = lines[:lines.index("  first")] + ["  " + line for line in structural]
                proved.append(node)
        return lines, term

    with patch.object(proof_to_lean, "_grind_lemma", grind_lemma):
        yield proved, lattice


class TestIntegerLeanIntegration(unittest.TestCase):
    """End-to-end: z3 clause log, certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def check(self, source, core="clause-log"):
        if core == "clause-log":
            certificate = proof_certificate.export_clause_log_certificate(source)
        else:
            certificate = proof_certificate.export_certificate(source)
        self.checked_text(source, certificate, core)
        return certificate

    def checked_text(self, source, certificate, core="clause-log"):
        """Check the certificate's Lean file under the standard axioms and return its text."""
        self.assertEqual(certificate["fragment"], "qf_lia")
        text, report = lean_test_support.check(self, source, certificate)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        self.assertIn("(_vars : Nat -> Int)", statement)
        self.assertNotIn("Rat", text)
        if core == "clause-log":
            self.assertIn(_STANDARD_AXIOMS, report)
        else:
            # A legacy refutation by rewriting and resolution alone may
            # need no axiom; otherwise the standard ones.
            self.assertTrue(_STANDARD_AXIOMS in report or "does not depend on any axioms" in report, report)
        return text

    def test_distincts_of_three_or_more_booleans_are_false(self):
        # Z3's rewriter folds each distinct of Booleans below to false (two
        # of any three Booleans agree), and the rewrite of the first
        # assertion rests on that. omega, tried before grind over Int, ran
        # out of heartbeats on the unfolded pairs (a minimized z3test 3524,
        # see OPTIMIZATION_INPUTS); each distinct is now stated false by its
        # first three arguments and rewritten away before the tactic. In the
        # second input the arguments hold mod atoms, which the rewrite's
        # first attempt generalizes, so the facts there name them _o<k>.
        template = """\
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (or (and p (distinct (distinct {a} p (not p) q (not p) (>= x 4) {a} r)
                             (<= y 5) q r (not (not p)) (=> q {b}) (<= 6 y)))
            (distinct {a} p (not p) q (not p) (>= x 4) {a} r)
            (> 6 {y})))
(assert (<= 6 {y}))
"""
        cases = [
            (dict(a="(> x 9)", b="(> x 2)", y="y"), "have _bd"),
            (dict(a="(> (mod x 7) 5)", b="(> (div x 3) 2)", y="(mod y 9)"), "(Not (Iff (((_o"),
        ]
        for arguments, fact in cases:
            with self.subTest(**arguments):
                source = template.format(**arguments)
                certificate = proof_certificate.export_clause_log_certificate(source)
                text = self.checked_text(source, certificate)
                self.assertIn("private theorem _bool_distinct3 ", text)
                # The inner distinct of 8 and the outer one of 8 whose first
                # argument is the inner one.
                self.assertIn("_h.2.2.2.2.2.2.2.1", text)
                self.assertIn("simp only [↓ _bd", text)
                self.assertIn(fact, text)

    def test_documented_lia_inputs_verify_under_the_standard_axioms(self):
        lean_test_support.prefetch((source, proof_certificate.export_clause_log_certificate(source))
                                    for source in LIA_INPUTS.values())
        hints = set()
        for name, source in LIA_INPUTS.items():
            with self.subTest(name=name):
                certificate = self.check(source)
                if name == "lia_mod_folded":
                    # The rewriter folded the assertion to false: no theory
                    # lemma, one rewrite of the assertion (proved by omega).
                    self.assertNotIn("th-lemma", certificate["rule_counts"])
                    self.assertEqual(certificate["rule_counts"]["rewrite"], 1)
                else:
                    self.assertIn("th-lemma", certificate["rule_counts"])
                if name in ("lia_div", "lia_mod_sum", "lia_negative_divisor", "lia_div_sum", "lia_rem"):
                    self.assertIn("arith", _hints(certificate))
                if name == "lia_mod_sum":
                    self.assertIn("cut", _hints(certificate))
                hints |= _hints(certificate)
        self.assertLessEqual({"cut", "farkas", "bound", "implied-eq", "euf", "arith"}, hints)

    def test_mod_bounds_prove_however_a_negative_divisor_is_written(self):
        # The bounds 0 <= m < |k| of a mod atom are stated inside the
        # generalized attempt, whose failure the unfolded fallback hides
        # (and the rewrite that normalizes a divisor relates two atoms, so
        # its attempt fails whatever the facts do). Lean therefore checks
        # every stated bound as a theorem of its own, next to the
        # certificate: under a negated numeral, and under constants rendered
        # as differences or as a product, where the earlier rewrite with
        # Int.emod_neg found no negation to match.
        signature = "(_atoms : Nat -> Prop) (_vars : Nat -> Int)"
        for divisor in ("(- 3)", "(- (- (- 3)))", "(- (+ 1 2))", "(* 3 (- 1))"):
            with self.subTest(divisor=divisor):
                source = negative_mod_source(divisor)
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertIn("cut", _hints(certificate))
                text = proof_to_lean.reconstruct(source, certificate)
                facts = sorted(set(re.findall(r"have _m\d+_[01] : (.*) := by (.*)", text)))
                upper = [statement for statement, proof in facts if proof.endswith(_NEGATIVE_MOD_BOUND)]
                self.assertGreaterEqual(len(upper), 3)
                self.assertTrue(all(statement.endswith(" < ((3 : Int))") for statement in upper), upper)
                # Every divisor is negative: one lower and one upper bound per atom.
                self.assertEqual(len(facts), 2 * len(upper))
                self.assertNotIn("Int.emod_neg", text)
                theorems = "".join("private theorem mod_bound_%d %s : %s := by %s\n\n" % (
                    index, signature, statement, proof) for index, (statement, proof) in enumerate(facts))
                head, unsat = text.split("\ntheorem unsat ")
                lean_test_support.check(self, source, certificate,
                                        text=head + "\n" + theorems + "theorem unsat " + unsat)

    def test_pinned_random_instances_verify(self):
        for seed in PINNED_SEEDS:
            source = random_instance(seed)
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
            with self.subTest(seed=seed):
                self.check(source)

    def test_wide_distincts_verify_through_their_logged_pairs(self):
        # Thirty arguments: the cnf lemmas over the distinct ran out of
        # heartbeats in omega and grind (see the validation test). Forty:
        # the export was rejected for the core's fresh-symbol encoding. Then
        # once more with the unfolded fallback of those cnf lemmas dropped,
        # so that Lean checks their propagation proofs over the synthetic
        # pair leaves rather than taking the fallback.
        for count in (30, 40):
            with self.subTest(count=count):
                source = wide_distinct_source(count, "Int")
                certificate = self.check(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                (distinct,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT]
                cnf = {"private theorem th_lemma_%d " % node for node in _th_lemma_nodes(certificate)
                       if graph.decl(node).parameters == ("cnf",)
                       and distinct in proof_to_lean._reachable(graph, graph.conclusion(node))[0]}
                blocks, dropped = [], 0
                for block in proof_to_lean.reconstruct(source, certificate).split("\n\n"):
                    if any(name in block for name in cnf):
                        block, found = re.subn(r"\n    \| \(unfold [^\n]*\n       first \| omega \| grind "
                                               r"\(splits := 64\)\)", "", block)
                        dropped += found
                    blocks.append(block)
                self.assertEqual(dropped, len(cnf))
                lean_test_support.check(self, source, text="\n\n".join(blocks))

    def test_reordered_distincts_verify_by_propagation(self):
        # Twelve and 33 arguments in reverse order: the cnf lemma tying the
        # two distincts ran out of heartbeats in omega. Checked with its
        # unfolded fallback dropped, so that Lean checks the eq_comm bridges
        # and the propagation proof.
        for count in (12, 33):
            with self.subTest(count=count):
                source = reordered_distinct_source(count, "Int")
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                distincts = {node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_DISTINCT}
                (name,) = ["private theorem th_lemma_%d " % node for node in _th_lemma_nodes(certificate)
                           if distincts <= proof_to_lean._reachable(graph, graph.conclusion(node))[0]]
                blocks, dropped = [], 0
                for block in proof_to_lean.reconstruct(source, certificate).split("\n\n"):
                    if name in block:
                        block, dropped = re.subn(r"\n    \| \(unfold [^\n]*\n       first \| omega \| grind "
                                                 r"\(splits := 64\)\)", "", block)
                    blocks.append(block)
                self.assertEqual(dropped, 1)
                lean_test_support.check(self, source, text="\n\n".join(blocks))

    def test_negated_wide_distincts_verify(self):
        # 40 pinned terms, 780 refuted pairs, ran out of heartbeats (the
        # rewrite into the pairs' disjunction in grind, the quadratic lemma
        # projections, the wide lemmas inside full chunks); so did 30.
        certificate = self.check(pinned_negated_distinct_source(40))
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 780)
        # Twelve terms are not outlined: the lemmas go through the negated
        # clause (see test_negated_wide_distincts_are_reconstructed_linearly).
        certificate = self.check(pinned_negated_distinct_source(12))
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 66)

    @lean_test_support.slow("a negated 56-term distinct, 3.0 MB of Lean, about 7 s at 1.6 GB")
    def test_a_lemma_step_over_fifteen_hundred_literals_verifies(self):
        # 56 pinned terms, 1,540 refuted pairs: the lemma step over 1,539 of
        # them, refuting each through the negated clause's tails (a line of
        # 321 kB), ran out of the default 200,000 heartbeats, and Lean
        # rejected the file after 13 s. As a chain (52 kB) it verified, the
        # file in 20.2 s at 3.06 GB; in 49 pieces of at most 32 literals
        # (iter-150, _cases_lemma_pieces) in 6.2 s at 1.62 GB.
        source = pinned_negated_distinct_source(56)
        certificate = self.check(source)
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 1540)
        graph = proof_to_lean._validate_graph(source, certificate)
        (lemma,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_LEMMA
                    and len(graph.clause(graph.conclusion(node))) == 1539]
        text = proof_to_lean.reconstruct(source, certificate)
        pieces = [block for block in text.split("\n\n") if block.startswith("private def clause_%d_r" % lemma)]
        self.assertEqual(len(pieces), 49)
        self.assertEqual(sum(block.rsplit("\n", 1)[1].count("(classical_or_intro ") for block in pieces), 1538)
        self.assertLess(max(len(line) for line in text.split("\n")), 60000)

    def test_negated_distinct_rewrite_stays_within_a_linear_heartbeat_budget(self):
        # The rewrite of (not (distinct x0 ... x39)) into the disjunction of
        # its 780 pairs (_negated_distinct_rewrite). Before iter-148 it was
        # one tactic block that unfolded the distinct and all its chunks and
        # peeled one pair per `refine`: its text was linear in the pairs, but
        # each step worked on the rest of the goal, so Lean's cost was their
        # square. Measured on 2026-12-04 by bisecting -DmaxHeartbeats over the
        # rewrite and the definitions it names (this cut): 23,000 thousand
        # heartbeats at 40 terms (780 pairs), 78,000 at 56 (1,540), and past
        # Lean's default 200,000 at 80 (3,160 pairs), where Lean rejected the
        # whole certificate (test_a_negated_eighty_term_distinct_verifies).
        # Since iter-148 the disjunction is defined in chunks that follow the
        # distinct's, with one theorem per chunk; a scratch prototype of that
        # needed 1,050, 2,100, and 4,300 for every declaration of the file's
        # definitions at those sizes. The budget here is 6.4 a pair, and no
        # declaration of the rewrite may raise its own. Both pair
        # orientations: the first and last pairs written (= aj ai) take
        # eq_comm.
        source = pinned_negated_distinct_source(40)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        (rewrite,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                      and graph.kind(graph.arguments(graph.conclusion(node))[0]) == z3.Z3_OP_NOT]
        for name, certificate in (("as logged", certificate), ("reversed pairs", reversed_pairs_certificate(source))):
            with self.subTest(name):
                text = proof_to_lean.reconstruct(source, certificate)
                cut = declaration_closure(text, "rewrite_%d" % rewrite, 5000)
                self.assertIn("theorem rewrite_%d " % rewrite, cut)
                self.assertLess(len(cut), len(text) // 2)
                _, report = lean_test_support.check(self, source, text=cut, theorems=("rewrite_%d" % rewrite,))
                self.assertIn("rewrite_%d' depends on axioms: %s" % (rewrite, _STANDARD_AXIOMS), report)

    def test_negated_distinct_rewrite_with_a_one_pair_last_chunk_verifies(self):
        # 63 terms have 1,953 pairs: 61 chunks of 32 and a last one of a
        # single pair, whose definition and disjunction tail are that pair
        # alone (no And, no Or), so that its theorem is the congruence.
        source = pinned_negated_distinct_source(63)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        (rewrite,) = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE
                      and graph.kind(graph.arguments(graph.conclusion(node))[0]) == z3.Z3_OP_NOT]
        cut = declaration_closure(proof_to_lean.reconstruct(source, certificate), "rewrite_%d" % rewrite, 5000)
        self.assertEqual(cut.count("theorem rewrite_%d_p" % rewrite), 62)
        last = cut.split("theorem rewrite_%d_p61 " % rewrite, 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("refine", last)
        self.assertIn("\n  exact Classical.not_not", last)
        _, report = lean_test_support.check(self, source, text=cut, theorems=("rewrite_%d" % rewrite,))
        self.assertIn("rewrite_%d' depends on axioms: %s" % (rewrite, _STANDARD_AXIOMS), report)

    @lean_test_support.slow("a negated 80-term distinct, 5.6 MB of Lean, about 130 s at 5.8 GB")
    def test_a_negated_eighty_term_distinct_verifies(self):
        # 80 pinned terms, 3,160 refuted pairs. On 2026-12-04, before
        # iter-148's change, Lean rejected the 5.45 MB certificate after 133 s
        # at 5.76 GB with one error: the rewrite of the negated distinct into
        # the disjunction of its pairs ran out of the default 200,000
        # heartbeats at about the 1,300th of its 3,159 De Morgan steps (alone
        # with its definitions: 10.7 s). Everything else verified. With the
        # rewrite proved one chunk per theorem the 5.58 MB file verifies in
        # 128 s at 5.79 GB.
        source = pinned_negated_distinct_source(80)
        certificate = self.check(source)
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 3160)

    def test_negated_distinct_rewrites_of_reversed_pairs_verify(self):
        # The eq_comm congruence of a pair written (= aj ai), which Z3's
        # rewriter does not produce, on a certificate whose first and last
        # pairs are reversed.
        source = pinned_negated_distinct_source(4)
        text = self.checked_text(source, reversed_pairs_certificate(source))
        self.assertEqual(text.count("(Classical.not_not.trans eq_comm)"), 2)

    def test_pinned_division_instances_verify(self):
        hints = set()
        for seed in DIVISION_SEEDS:
            source = random_division_instance(seed)
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
            with self.subTest(seed=seed):
                hints |= _hints(self.check(source))
        self.assertLessEqual({"arith", "farkas", "bound", "cut", "euf"}, hints)

    def test_pinned_remainder_instances_verify_on_both_cores(self):
        hints = set()
        for seed in REMAINDER_SEEDS:
            source = random_remainder_instance(seed)
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
            for core in ("clause-log", "legacy"):
                with self.subTest(seed=seed, core=core):
                    certificate = self.check(source, core)
                    self.assertIn("rem", {d["name"] for d in certificate["declarations"]})
                    if core == "clause-log":
                        hints |= _hints(certificate)
        self.assertLessEqual({"arith", "farkas", "cut", "implied-eq"}, hints)

    @lean_test_support.slow("a 6-variable, 18-constraint division instance, about 100 s")
    def test_wide_division_instance_verifies_over_generalized_atoms(self):
        source = random_division_instance(WIDE_DIVISION_SEED, variables=6, constraints=18)
        self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % WIDE_DIVISION_SEED)
        self.assertIn("(mod x4 -3)", source)
        with untrimmed_log():
            certificate = self.check(source)
        self.assertLessEqual({"farkas", "bound", "cut"}, _hints(certificate))
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn(_NEGATIVE_MOD_BOUND, text)
        self.assertRegex(text, _FALLBACK_AFTER % "omega")
        # The cuts are proved over the generalized atoms by grind with two million
        # heartbeats: under the solver of Z3Prover/z3 at ac62f5a6a (simplex pivoting
        # and redundant-bound changes) this seed's proof has 1,032 theory lemmas
        # instead of 547, and one 25-literal cut over thirteen atoms needed between
        # one and one and a half million.
        self.assertRegex(text, _FALLBACK_AFTER % re.escape("grind (splits := 64)"))
        self.assertIn("set_option maxHeartbeats 2000000 in\nprivate theorem th_lemma_", text)
        self.assertNotIn("set_option maxHeartbeats 1500000", text)

    def test_wide_abs_sum_verifies_over_bridged_atoms(self):
        # Twelve abs terms in one assertion: the rewrite to the rewriter's
        # ite form exhausted maxHeartbeats (30 s) before the atoms of one
        # key were bridged and generalized; the whole file checks in
        # seconds now, through both cores and with the SMT-LIB definition
        # of abs written out as an ite.
        for ite in (False, True):
            source = wide_abs_instance(ite=ite)
            with self.subTest(ite=ite):
                certificate = self.check(source)
                self.assertEqual(_hints(certificate), {"farkas"})
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertEqual(text.count("revert _e"), 13)
                # The 13 rewrites and the Farkas lemma over the 12 atoms.
                self.assertEqual(len(re.findall(_FALLBACK_AFTER % "omega", text)), 14)
        # The strict (ite (> x 0) x (- x)) and (abs (* 2 x)) bridge with the
        # rewriter's forms of their conditions (negated with the branches
        # swapped, divided by the coefficient); each timed out unbridged.
        for variant in (dict(ite=True, strict=True), dict(scale=2)):
            source = wide_abs_instance(**variant)
            with self.subTest(**variant):
                certificate = self.check(source)
                self.assertEqual(proof_to_lean.reconstruct(source, certificate).count("revert _e"), 13)
        source = wide_abs_instance()
        certificate = self.check(source, core="legacy")
        text = proof_to_lean.reconstruct(source, certificate)
        # The legacy core rewrites each abs term to its ite on its own.
        self.assertEqual(text.count("revert _e"), 12)
        self.assertRegex(text, r"private theorem rewrite_\d+ .*\n.*\n.*\n  first\n    \| \(have _e")

    @lean_test_support.slow("a 13,000-node circuit, about 10 s at 1.8 GB")
    def test_bounded_model_checking_circuit_verifies_through_one_cnf_lemma(self):
        # SMT-LIB QF_IDL Averest/buble_sort/BubbleSort_safe_bgmc007: one
        # assertion, a 13,000-node Boolean circuit (and, or, not, iff over
        # Boolean variables and a few difference bounds) that Z3 simplifies
        # before logging, so the whole refutation rests on one cnf lemma
        # tying an assumed clause to the assertion. Its propagation proof
        # has about ten thousand steps: as one nested term it exhausted the
        # heartbeats (first in the unfold of the 13,000 definitions, then in
        # the term itself, which Lean elaborates in time quadratic in the
        # nesting), and the export spent two minutes sorting nested keys.
        # Now the proof is a tactic script naming the gates by their
        # definitions, with nothing unfolded, and the whole file verifies
        # (about a minute of Lean at a peak of about 4.5 GB resident; about
        # 10 s at 1.8 GB since the proof keeps only the steps it uses).
        source = (_EXAMPLES / "data" / "BubbleSort_safe_bgmc007.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = self.checked_text(source, certificate)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertEqual(len(cnf), 1)
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 1)
        self.assertGreater(len(graph.nodes), 13000)
        lemma = text.split("private theorem th_lemma_%d " % cnf[0], 1)[1].split("\n\n", 1)[0]
        head, _, attempts = lemma.partition("\n  first\n")
        self.assertNotIn("unfold", head)
        structural, fallback = attempts.split("\n    | (")
        self.assertIn("refine Classical.byContradiction ?_\n       refine (fun (_f", structural)
        # The search writes about ten thousand steps; the 853 the proof needs are kept (_needed_lines).
        self.assertGreater(structural.count("\n       have _f"), 500)
        self.assertLess(structural.count("\n       have _f"), 2000)
        self.assertNotIn("let _s", structural)
        self.assertLess(len(structural), proof_to_lean._STRUCTURAL_REWRITE_CHARS)
        self.assertTrue(fallback.startswith("unfold formula_"), fallback[:80])

    def test_circuit_cnf_lemma_skips_the_splits_its_branches_do_not_use(self):
        # SMT-LIB QF_IDL RTCL/b13_tf_10/ckt_PROP1_tf_10: one assertion, a
        # ten-frame circuit of Boolean ite chains over difference bounds. A
        # cnf lemma ties a nine-case clause Z3 derived from the chain to the
        # assertion; the propagation search split 31 atoms deep, most of the
        # splits closing in both branches by facts found before them, ran
        # out of its character budget, and the unfolded fallback (omega,
        # then grind over 97 leaves) exhausted the heartbeats. A branch that
        # does not need its hypothesis now proves the goal before the split,
        # whose other branches are dropped, and the proof keeps only the
        # steps it uses (_PropositionalProver._prove, _needed_lines).
        source = (_EXAMPLES / "data" / "QF_IDL_ckt_PROP1_tf_10.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)
               and len(graph.clause(graph.conclusion(node))) > 10]
        self.assertEqual(len(cnf), 1)
        text = proof_to_lean.reconstruct(source, certificate)
        lemma = text.split("private theorem th_lemma_%d " % cnf[0], 1)[1].split("\n\n", 1)[0]
        head, _, attempts = lemma.partition("\n  first\n")
        self.assertNotIn("unfold", head)
        structural, fallback = attempts.split("\n    | (")
        self.assertIn("refine Classical.byContradiction ?_", structural)
        self.assertIn("Classical.em", structural)  # splits remain, the ones the proof uses
        self.assertLess(len(structural), proof_to_lean._STRUCTURAL_REWRITE_CHARS)
        self.assertTrue(fallback.startswith("unfold formula_"), fallback[:80])
        # The step that resolves the first literal off the lemma's clause
        # keeps the ten others where they are: the clause's tail as it
        # stands (proof_to_lean._ordered_resolution), where each was a case,
        # injected at its position (a line of 1.1 kB).
        self.assertEqual(len(graph.clause(graph.conclusion(cnf[0]))), 11)
        self.assertRegex(text, r"\n  let _step_\d+ :=\n    \(_step_%d\.neg_resolve_left _step_\d+\)\n" % cnf[0])
        self.assertNotIn("(fun _literal => (Or.inr (Or.inr ", text)
        # Lean checks the file with the fallback removed, so the structural
        # proof itself is what verifies the lemma.
        alone = text.replace(lemma, head + "\n  first\n" + structural, 1)
        self.assertNotEqual(alone, text)
        _, report = lean_test_support.check(self, source, certificate, text=alone)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_circuit_cnf_lemma_is_swept_when_the_search_gives_up(self):
        # The same circuit, with the search's character limit lowered so
        # that it gives up on the nine-case clause as it does, at its own
        # limits, on the twenty and thirty frames of the family (tf_20 and
        # tf_30: the search splits without end, over z3's unsat core too,
        # and the unfolded fallback ran Lean out of heartbeats). The clause
        # is over the rewriter's form of the assertion, so the lemma is
        # swept (_PropositionalProver.sweep): the gates of the two forms are
        # linked class by class, each link a theorem of its own before the
        # lemma, th_lemma_N_sK, over the canonical gates th_lemma_N_kK and
        # the leaf bridges th_lemma_N_bK, and the lemma refutes the clause
        # through them in a few steps.
        source = (_EXAMPLES / "data" / "QF_IDL_ckt_PROP1_tf_10.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertNotIn("_s0 ", proof_to_lean.reconstruct(source, certificate))  # the search suffices
        with patch.object(proof_to_lean, "_STRUCTURAL_REWRITE_CHARS", 100000):
            text = proof_to_lean.reconstruct(source, certificate)
        swept = sorted(set(re.findall(r"\nprivate theorem (th_lemma_\d+)_s0 ", text)))
        self.assertEqual(len(swept), 1)
        links = len(re.findall(r"\nprivate theorem %s_s\d+ " % swept[0], text))
        gates = len(re.findall(r"\nprivate def %s_k\d+ " % swept[0], text))
        bridges = len(re.findall(r"\nprivate theorem %s_b\d+ " % swept[0], text))
        self.assertTrue(500 < links < 3000 and 100 < gates < links and 10 < bridges < 100, (links, gates, bridges))
        proofs = [part for part in text.split("\n\n") if "private theorem %s_s" % swept[0] in part]
        self.assertLess(max(map(len, proofs)), proof_to_lean._SWEEP_LINK_CHARS)
        self.assertLess(sum(map(len, proofs)), 2000 * links)
        lemma = text.split("private theorem %s " % swept[0], 1)[1].split("\n\n", 1)[0]
        head, _, attempts = lemma.partition("\n  first\n")
        structural, fallback = attempts.split("\n    | (")
        self.assertTrue(structural.startswith("    | (refine Classical.byContradiction ?_\n"), structural[:80])
        self.assertIn("(%s_s" % swept[0], structural)
        self.assertNotIn("Classical.em", structural)
        self.assertLess(len(structural), 20000)
        self.assertTrue(fallback.startswith("unfold formula_"), fallback[:80])
        # Lean checks the file with the fallback removed.
        alone = text.replace(lemma, head + "\n  first\n" + structural, 1)
        self.assertNotEqual(alone, text)
        _, report = lean_test_support.check(self, source, certificate, text=alone)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_cnf_lemma_swept_without_a_declaration_states_no_bridge(self):
        # A sweep may refute the clause over the gates as they are, with no
        # link, no canonical gate, and no bridge. Its refutation names the
        # bridges as theorems applied to the valuation
        # ((th_lemma_N_b0 _atoms _vars)), so the lemma must not state them
        # as hypotheses by those names: `have (th_lemma_N_b0 _atoms _vars)
        # : ... ` is not a binder (Lean: "Invalid pattern"), and the lemma
        # was left to its unfolded fallback, which is the proof that fails
        # on the inputs whose searches give up.
        source = SWEPT_WITHOUT_DECLARATIONS
        certificate = proof_certificate.export_clause_log_certificate(source)
        plain = proof_to_lean.reconstruct(source, certificate)
        with _searches_give_up() as (swept, _):
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(len(swept), 1)
        name = "th_lemma_%d" % next(iter(swept))
        # The lemma has a bridge, which the search's proof states and the sweep's does not need.
        self.assertIn("\n    | (refine (fun\n            (_f1 : ",
                      plain.split("private theorem %s " % name, 1)[1].split("\n\n", 1)[0])
        self.assertFalse("%s_" % name in text, "a declaration of the sweep, or a bridge stated by a theorem's name")
        self.assertFalse("have (th_lemma_" in text)
        alone, refutation = _first_alternative_alone(text, name)
        self.assertTrue(refutation.startswith("    | (refine Classical.byContradiction ?_\n"), refutation[:80])
        self.assertNotEqual(alone, text)  # the fallback is removed: Lean checks the sweep's refutation
        _, report = lean_test_support.check(self, source, certificate, text=alone)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_sweeps_of_a_file_share_their_characters(self):
        # Lean's memory grows with the file (the 12 million characters of
        # ckt_PROP3_tf_30's one sweep take 7 GB), so _SWEEP_CHARS is what
        # all the sweeps of a file may write: here three lemmas are swept,
        # and with one character less than the third needs after the first
        # two it is not; it keeps the proof it has without the sweep. A
        # sweep counts what it writes while it runs, so it stops there, not
        # after its last link.
        source = SWEPT_THREE_TIMES
        certificate = proof_certificate.export_clause_log_certificate(source)
        with _searches_give_up() as (swept, spent):
            text = proof_to_lean.reconstruct(source, certificate)
            sizes, counted = dict(swept), dict(spent)
            self.assertEqual(len(sizes), 3)
            nodes = sorted(sizes)
            for node in nodes:
                self.assertIn("\nprivate theorem th_lemma_%d_s" % node, text)
                self.assertIn("\nprivate def th_lemma_%d_k" % node, text)
            enough = sizes[nodes[0]] + sizes[nodes[1]] + counted[nodes[2]]
            with patch.object(proof_to_lean, "_SWEEP_CHARS", enough - 1):
                less = proof_to_lean.reconstruct(source, certificate)
                self.assertEqual(dict(swept), {node: sizes[node] for node in nodes[:2]})
                self.assertEqual(spent[nodes[2]], counted[nodes[2]])  # it stopped at its last character
            with patch.object(proof_to_lean, "_SWEEP_CHARS", enough):
                self.assertEqual(proof_to_lean.reconstruct(source, certificate), text)
        self.assertFalse("th_lemma_%d_" % nodes[2] in less)
        for node in nodes[:2]:
            self.assertIn("\nprivate theorem th_lemma_%d_s" % node, less)
            less, refutation = _first_alternative_alone(less, "th_lemma_%d" % node)
            self.assertIn("(th_lemma_%d_s" % node, refutation)
        _, report = lean_test_support.check(self, source, certificate, text=less)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_cnf_lemma_over_a_formula_simplified_under_units_is_swept_rounds_down(self):
        # Z3 logs a clause of a formula as the units asserted before it
        # leave it, and the cnf lemma ties that clause to the units and the
        # formula as written. The two forms share no gate above the atoms
        # the units decide, so a sweep links nothing and its refutation
        # must read both down to them: over the gates a few rounds below
        # the clause it ends in an assignment of the gates at the cut, and
        # is repeated a round further down (_SWEEP_DEPTH). With the three
        # rounds there were, the lemmas of the transition relations of
        # QF_IDL qlock-4-10-8 and -9 (a disjunction of conjunctions of
        # disjunctions of conjunctions under the 32 units of a state; the
        # searches give up on them at their own limits) kept only the
        # unfolded fallback, which ran out of heartbeats: the two files
        # verify now. Here four levels under five units, the searches made
        # to give up, and Lean checks the sweep's refutation alone.
        source = nested_under_units(4)
        certificate = proof_certificate.export_clause_log_certificate(source)
        with _searches_give_up() as (swept, _):
            text = proof_to_lean.reconstruct(source, certificate)
            found = dict(swept)
            with patch.object(proof_to_lean, "_SWEEP_DEPTH", proof_to_lean._SWEEP_ROUNDS[-1]):
                shallow = proof_to_lean.reconstruct(source, certificate)
                before = dict(swept)
            deeper = proof_to_lean.reconstruct(nested_under_units(5),
                                               proof_certificate.export_clause_log_certificate(nested_under_units(5)))
            beyond = dict(swept)
        self.assertEqual(len(found), 2)
        self.assertEqual(len(before), 1)  # the lemma of the last unit, p, one gate below the formula
        self.assertEqual(len(beyond), 1)  # the limit as it is
        name = "th_lemma_%d" % next(node for node in found if node not in before)
        lemma = shallow.split("private theorem %s " % name, 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("Classical.byContradiction", lemma)  # the fallback alone
        self.assertNotIn("\n  first\n", lemma)
        self.assertIn("private theorem th_lemma_", deeper)
        for node in found:
            text, refutation = _first_alternative_alone(text, "th_lemma_%d" % node)
            self.assertTrue(refutation.startswith("    | (refine Classical.byContradiction ?_\n"), refutation[:80])
            self.assertNotIn("Classical.em", refutation)
        self.assertIn("(%s_s" % name, text)  # the canonical gates opened on the way down are tied by links
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    @lean_test_support.slow("QF_IDL qlock-4-10-8, 41.5 MB of Lean: 40 s of export, 150 s of Lean at 1.0 GB as the "
                            "chain of 42 modules it is checked as")
    def test_queuing_lock_transition_lemmas_verify_by_the_sweep(self):
        # SMT-LIB QF_IDL qlock/qlock-4-10-8.base.cvc (118 KB): eight steps
        # of a queuing lock, one assertion nesting 395 conjuncts. Of its
        # 125 cnf lemmas the searches give up on seven, which were swept:
        # five in 1.3 MB each, most of it the links of the nested ands of
        # one step, and two not at all. One, over the whole assertion, had
        # written 13.6 MB when it reached what the sweeps of the file may
        # write, after 316 of the 395 nested ands (each tied to a canonical
        # gate as wide as its prefix); the other proved every link and its
        # refutation ended, at the cut three rounds down, in an assignment
        # of the gates there (the clause is the transition relation under
        # the 32 units of a state). Both kept only the unfolded fallback,
        # and the first ran Lean out of heartbeats in the fifth of 47
        # modules. With the nested ands read through and the refutation
        # repeated further down, the seven sweeps take 2.4 MB in all.
        source = (_EXAMPLES / "data" / "QF_IDL_qlock-4-10-8.base.cvc.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        swept = sorted(set(re.findall(r"\nprivate theorem (th_lemma_\d+)_s0 ", text)))
        self.assertEqual(len(swept), 7)
        for name in swept:
            lemma = text.split("private theorem %s " % name, 1)[1].split("\n\n", 1)[0]
            self.assertIn("\n    | (refine Classical.byContradiction ?_\n", lemma)
        # No cnf lemma is left to its fallback alone.
        declarations = certificate["declarations"]
        cnf = [index for index in _th_lemma_nodes(certificate)
               if declarations[certificate["nodes"][index]["declaration"]]["parameters"][0] == "cnf"]
        self.assertGreater(len(cnf), 100)
        for index in cnf:
            lemma = text.split("private theorem th_lemma_%d " % index, 1)[1].split("\n\n", 1)[0]
            self.assertIn("Classical.byContradiction", lemma, index)
        self.assertLess(len(re.findall(r"\nprivate theorem th_lemma_\d+_s\d+ ", text)), 1000)
        self.assertLess(len(text), 43000000)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    @lean_test_support.slow("a 10 MB certificate: 30 s of Lean at 4.2 GB as one file, 33 s at 0.9 GB as the chain "
                            "of 10 modules it is checked as")
    def test_twenty_frame_circuit_verifies_by_the_sweep(self):
        # SMT-LIB QF_IDL RTCL/b13_tf_20/ckt_PROP1_tf_20: twenty frames, a
        # 19-case clause over the rewriter's form of the one assertion
        # (4,000 gates each way, 77 bridged leaves). At the limits the
        # search gives up, with and without the unsat core, and the lemma
        # is swept: about 5,500 links over 1,500 canonical gates. Before,
        # the unfolded fallback ran out of heartbeats after 30 s.
        source = (_EXAMPLES / "data" / "QF_IDL_ckt_PROP1_tf_20.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        swept = sorted(set(re.findall(r"\nprivate theorem (th_lemma_\d+)_s0 ", text)))
        self.assertEqual(len(swept), 1)
        links = len(re.findall(r"\nprivate theorem %s_s\d+ " % swept[0], text))
        self.assertTrue(4000 < links < 8000, links)
        self.assertLess(len(text), 12000000)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_nested_conjunction_model_checking_input_exports_with_few_solver_checks(self):
        # SMT-LIB QF_IDL mathsat/fischer/FISCHER6-4-ninc: one assertion
        # nesting a thousand ands (a CVC Lite translation). Seven assumed
        # clauses are tied to it by the solver search, and each was checked
        # for equivalence against all 1,743 conjuncts sharing a symbol before
        # the whole assertion was found to imply it: 12,207 solver calls,
        # each asserting a suffix of the conjunction, and a 459 s export.
        # Only conjuncts over exactly the clause's symbols and leaf
        # conjuncts over at least them are checked for equivalence now
        # (_equivalence_candidates): 55 calls on single leaves, a few
        # seconds of export, and the certificate verifies in Lean. The
        # assertion, 3,993 sources and above _LEAF_FIRST_SOURCES, is not
        # checked at all: each of the seven clauses is tied by an unsat
        # core over the leaves (until 2026-12-04, by an implication check
        # of the whole assertion each, and a lemma over it).
        source = (_EXAMPLES / "data" / "QF_IDL_FISCHER6-4-ninc.smt2").read_text()
        calls = []
        original = proof_clause_log._Replay._check

        def check(replay, claim):
            calls.append(claim.decl().kind())
            return original(replay, claim)

        with patch.object(proof_clause_log._Replay, "_check", check):
            certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(calls.count(z3.Z3_OP_IMPLIES), 0)
        self.assertLess(calls.count(z3.Z3_OP_EQ), 100)
        self.assertEqual(len(calls), calls.count(z3.Z3_OP_IMPLIES) + calls.count(z3.Z3_OP_EQ))
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertEqual(len(cnf), 7)
        self.checked_text(source, certificate)

    def test_cnf_lemmas_are_searched_again_over_an_unsat_core(self):
        # SMT-LIB QF_IDL planning plan-21: one assertion with a disjunction
        # of cases per time step. A cnf lemma ties a clause Z3 derived from
        # one step to the assertion; the propagation search took the
        # disjunctions of the earlier steps first, ran out of its budget,
        # and the unfolded fallback failed in Lean (grind: simp step limit).
        # When the search gives up, z3's unsat core of the propositional
        # abstraction now names the gates a refutation needs, and the search
        # is repeated over them (plan-21: 360 of 5,649 gates, 18 KB of
        # proof). The seven cnf lemmas of FISCHER6-4, another one-assertion
        # model-checking input, take the search about 36,000 characters, and
        # 15,000 over their cores: under a budget of 25,000 each is proved
        # by the second search, which Lean checks with the fallback removed.
        # Those are the lemmas over the whole assertion, with the ands
        # checked before their leaves (_LEAF_FIRST_SOURCES); by default
        # they are over the few leaves that imply each clause.
        source = (_EXAMPLES / "data" / "QF_IDL_FISCHER6-4-ninc.smt2").read_text()
        with patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", proof_clause_log._CHECKED_CONJUNCTS):
            certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        cnf = [node for node in _th_lemma_nodes(certificate) if graph.decl(node).parameters == ("cnf",)]
        self.assertEqual(len(cnf), 7)
        cores = []
        original = proof_to_lean._relevant_structures

        def relevant_structures(order, facts):
            relevant = original(order, facts)
            cores.append((sum(structure[0] in ("not", "and", "or", "implies", "iff") for structure in order),
                          len(relevant)))
            return relevant

        with patch.object(proof_to_lean, "_STRUCTURAL_REWRITE_CHARS", 25000):
            with patch.object(proof_to_lean, "_relevant_structures", lambda order, facts: None):
                unguided = proof_to_lean.reconstruct(source, certificate)
            with patch.object(proof_to_lean, "_relevant_structures", relevant_structures):
                text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(len(cores), len(cnf))
        for gates, core in cores:
            self.assertLess(core, gates / 5)
        alone = text
        for node in cnf:
            lemma = text.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            head, _, attempts = lemma.partition("\n  first\n")
            structural, fallback = attempts.split("\n    | (")
            self.assertIn("refine Classical.byContradiction ?_", structural)
            self.assertTrue(fallback.startswith("unfold formula_"), fallback[:80])
            alone = alone.replace(lemma, head + "\n  first\n" + structural, 1)
            # Without the core, the search gives up and the fallback is all.
            lemma = unguided.split("private theorem th_lemma_%d " % node, 1)[1].split("\n\n", 1)[0]
            self.assertNotIn("Classical.byContradiction", lemma)
        _, report = lean_test_support.check(self, source, certificate, text=alone)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_steps_under_hypotheses_are_bound_inside_the_step_using_them(self):
        # A step under hypotheses was a function of them: its let restated
        # every hypothesis formula as a binder, and each step using it
        # re-applied it to them. An outlined lemma restated its own
        # statement the same way, and passed the interpretation to every
        # lemma it imported. In the 58 MB of Lean of SMT-LIB QF_IDL
        # DTP_k2_n35_c245_s9 (61,000 unit resolutions under 639 hypotheses)
        # that was 28 MB of the proof steps, and Lean's memory grows with
        # the text it elaborates: plan-21 (its slow test was removed on
        # 2026-12-07: it took 15 minutes, over the 10-minute limit) ran out of the 8 GB
        # cap. A step one other step uses is now bound inside
        # it, where its hypotheses are in scope; a lemma's hypotheses are
        # the binders of a fun under its statement; an imported lemma
        # takes only _inputs. A hypothesis step is no step: its users name
        # the binder _hypN, where a shared one was an outlined lemma `fun
        # _hypN => _hypN`, imported and re-applied by every lemma using it.
        # A resolution keeping the literal before an eliminated tail is
        # Or.resolve_right, not an Or.elim. Seed 2: 1.97 MB of Lean at first,
        # 1.43 MB with nesting, 1.29 MB with hypotheses by their binders,
        # 1.12 MB now (see the test below).
        source = disjunctive_temporal_instance(2)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertGreater(certificate["rule_counts"]["hypothesis"], 100)
        text = self.checked_text(source, certificate)
        self.assertLess(len(text), 1200000)
        lemmas = text.split("\nprivate theorem proof_step_")[1:]
        # 706 outlined lemmas, 386 of them under hypotheses, until the steps
        # of one lemma step's derivation were bound inside it (iter-160,
        # test_proof_to_lean_hypotheses.py): 389 and 69.
        self.assertGreater(len(lemmas), 300)
        hypotheses = {index for index, node in enumerate(certificate["nodes"])
                      if certificate["declarations"][node["declaration"]]["name"] == "hypothesis"}
        bound = {int(step) for step in re.findall(r"let _step_(\d+)", text)}
        bound.update(int(lemma.split(" ", 1)[0]) for lemma in lemmas)
        self.assertFalse(hypotheses & bound)
        self.assertNotRegex(text, r"\n  fun (_hyp\d+) =>\n    \1\n")
        self.assertGreater(text.count(".resolve_right "), 500)
        uses = collections.Counter(premise for node in certificate["nodes"] for premise in node["arguments"][:-1])
        under_hypotheses = 0
        for lemma in lemmas:
            root = lemma.split(" ", 1)[0]
            self.assertTrue(lemma.startswith(root + " {_atoms : Nat -> Prop} {_vars : Nat -> Int}\n"), lemma[:200])
            self.assertNotIn("let _step_%s " % root, lemma)
            under_hypotheses += "\n  fun _hyp" in lemma
            for step, imported, arguments in re.findall(r"^  let _step_(\d+) := proof_step_(\d+)(.*)$", lemma,
                                                        re.MULTILINE):
                self.assertEqual((imported, arguments), (step, " _inputs"))
            # Only a step two others use is still a function of its hypotheses.
            for step in re.findall(r"^    let _step_(\d+) := _step_\1 _hyp", lemma, re.MULTILINE):
                self.assertGreater(uses[int(step)], 1)
        self.assertGreater(under_hypotheses, 50)
        self.assertGreater(len(re.findall(r"^    let _step_\d+ (?!:= )", text, re.MULTILINE)), 1000)

    def test_single_imports_and_negated_eliminations_are_applied_in_place(self):
        # Three parts of the outlined lemmas' text bound or wrapped what one
        # application states. In the 32.2 MB of Lean of SMT-LIB QF_IDL
        # DTP_k2_n35_c245_s9, which ran out of the 8 GB cap:
        # - 70,817 eliminations of a literal (not p) by a proof of p were
        #   `.resolve_left (fun _literal => _literal _step_N)` (2.6 MB);
        #   Or.neg_resolve_left and Or.neg_resolve_right take the proof;
        # - 92,491 of its 100,549 imported lemmas were used once in the
        #   lemma importing them, by name or by one re-application to the
        #   hypotheses; they are applied there instead of let-bound;
        # - 15,068 proofs by contradiction named their formula and a witness
        #   `let _dfN := Classical.propDecidable ...` (1.9 MB); one helper
        #   lemma, Decidable.byContradiction at that witness, takes the
        #   formula from the expected type.
        # DTP is 26.1 MB now and verifies (see the slow test below).
        source = disjunctive_temporal_instance(1)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = self.checked_text(source, certificate)
        self.assertLess(len(text), 535000)  # 565,430 before
        self.assertNotIn("(fun _literal => _literal _", text)
        self.assertGreater(text.count(".neg_resolve_left "), 100)
        self.assertGreater(text.count(".neg_resolve_right "), 10)
        self.assertNotIn("let _df", text)
        self.assertNotIn("@Decidable.byContradiction (", text)
        self.assertEqual(text.count("private theorem classical_by_contradiction "), 1)
        self.assertGreater(text.count("(classical_by_contradiction "), 100)
        merged = direct = 0
        for lemma in text.split("\nprivate theorem proof_step_")[1:]:
            # An import that stays bound is used more than once, so its name
            # occurs at least three times (twice per re-application). The
            # pattern matches classical imports (no witness arguments), which
            # are all of this arithmetic input's lemmas.
            for step in re.findall(r"^  let _step_(\d+) := proof_step_\1 _inputs$", lemma, re.MULTILINE):
                self.assertGreater(len(re.findall(r"\b_step_%s\b" % step, lemma)), 2, (step, lemma[:300]))
            merged += len(re.findall(r"\(proof_step_\d+ _inputs _hyp", lemma))
            direct += len(re.findall(r"\(proof_step_\d+ _inputs\)", lemma))
        # 156 and 584 until the steps of one lemma step's derivation were
        # bound inside it instead of outlined (iter-160): 16 and 260.
        self.assertGreater(merged, 10)
        self.assertGreater(direct, 100)

    def test_resolution_types_are_inferred_and_reapplications_applied_in_place(self):
        # Two more parts of the outlined lemmas' text restated what Lean
        # already knows. In the 26.1 MB of Lean of SMT-LIB QF_IDL
        # DTP_k2_n35_c245_s9, which verified at 7.86 GB of the 8 GB cap:
        # - 46,002 of the 49,550 steps bound inside other steps were unit
        #   resolutions keeping one literal, `(_step_N.resolve_left u)` and
        #   so on, whose type Or.resolve_* infer from the clause's; their
        #   lets stated it again, `let _step_N : (formula_M _atoms _vars) :=`;
        # - 49,236 lets bound a step's or an imported lemma's application to
        #   its hypotheses, `let _step_N := proof_step_N _inputs _hyp...`,
        #   for the one use in the term on the next line.
        # DTP is 23.2 MB now and verifies at 7.45 GB (see the slow test).
        source = disjunctive_temporal_instance(1)
        certificate = proof_certificate.export_clause_log_certificate(source, options=_OLD_BRANCHING)
        text = self.checked_text(source, certificate)
        self.assertLess(len(text), 505000)  # 518,423 before
        lines = text.split("\n")
        inferred = 0
        for position, line in enumerate(lines):
            header = re.match(r"^ +let _step_\d+(?: \(_hyp\d+ : \(formula_\d+ _atoms _vars\)\))* :=$", line)
            if header and not lines[position + 1].lstrip().startswith("let "):
                # A block of its term alone: a resolution keeping one literal.
                inferred += 1
                self.assertRegex(lines[position + 1], r"^ +\(+(?:proof_step_\d+ _inputs(?: _\w+)*\)|_step_\d+"
                                                      r"(?: _hyp\d+)*\)|_step_\d+|_hyp\d+)\.(?:neg_)?resolve_")
            reapplication = proof_to_lean._REAPPLICATION.match(line)
            if reapplication:
                # A re-application still bound is used more than once by
                # the term after it.
                term = next(after for after in lines[position + 1:]
                            if not proof_to_lean._REAPPLICATION.match(after))
                self.assertGreater(len(re.findall(r"\b%s\b" % reapplication.group(1), term)), 1, term[:300])
        self.assertGreater(inferred, 10)
        self.assertGreater(len(re.findall(r"^ +let _step_\d+ :=$", text, re.MULTILINE)), 300)
        # 191 until the steps of one lemma step's derivation were bound
        # inside it instead of outlined (iter-160): 38.
        self.assertGreater(len(re.findall(r"\(proof_step_\d+ _inputs _hyp", text)), 20)
        self.assertGreater(len(re.findall(r"\(_step_\d+ _hyp", text)), 10)
        # Steps of other kinds keep their stated type.
        self.assertGreater(len(re.findall(r"^ +let _step_\d+ : \(formula_\d+ _atoms _vars\) :=$", text, re.MULTILINE)),
                           10)

    def test_reapplications_used_once_are_applied_in_place(self):
        lines = ["  let _step_9 (_hyp1 : (formula_1 _atoms _vars)) :=",
                 "    let _step_4 := proof_step_4 _inputs _hyp1",
                 "    let _step_5 := _step_5 _hyp1",
                 "    let _step_6 := _step_6 _hyp1",
                 "    ((_step_4.resolve_left _step_5).neg_resolve_left (_step_6.trans _step_6))",
                 "  let _step_7 := _step_7 _hyp1",
                 "  let _tail_7_1 := _step_7.2",
                 "  _step_7"]
        self.assertEqual(proof_to_lean._reapplications_in_place(lines), [
            "  let _step_9 (_hyp1 : (formula_1 _atoms _vars)) :=",
            "    let _step_6 := _step_6 _hyp1",
            "    (((proof_step_4 _inputs _hyp1).resolve_left (_step_5 _hyp1)).neg_resolve_left (_step_6.trans _step_6))",
            "  let _step_7 := _step_7 _hyp1",
            "  let _tail_7_1 := _step_7.2",
            "  _step_7"])
        # The propositional slice's bundle of decidability witnesses is an
        # argument too; an argument naming another step is not a
        # re-application, and its let stays.
        self.assertEqual(proof_to_lean._reapplications_in_place([
            "    let _step_5 := _step_5 _step_2",
            "    let _step_4 := proof_step_4 _inputs _witnesses _hyp1",
            "    (_step_4.resolve_left _step_5)"]), [
            "    let _step_5 := _step_5 _step_2",
            "    ((proof_step_4 _inputs _witnesses _hyp1).resolve_left _step_5)"])

    def test_steps_beyond_the_nesting_depth_are_bound_at_the_top_level(self):
        # Past _NESTED_STEP_DEPTH a step under hypotheses is bound at the
        # top level as a function of them and re-applied by its one user,
        # like a shared step. The default depth is never reached on these
        # instances, so a depth of one makes every chain of single uses
        # take that path. Since iter-160 the steps of one lemma step's
        # derivation (_absorbed_steps) are bound inside its premise's block
        # without binders, past the depth too, so only steps outside such
        # derivations take it; with none absorbed, every chain does.
        source = disjunctive_temporal_instance(1)
        certificate = proof_certificate.export_clause_log_certificate(source)
        uses = collections.Counter(premise for node in certificate["nodes"] for premise in node["arguments"][:-1])
        with patch.object(proof_to_lean, "_NESTED_STEP_DEPTH", 1):
            text = self.checked_text(source, certificate)
            with patch.object(proof_to_lean, "_derivation_candidates", lambda *arguments: ({}, {})):
                unabsorbed = self.checked_text(source, certificate)
        # The one user applies it to its hypotheses in place
        # (_reapplications_in_place).
        reapplied = [int(step) for step in re.findall(r"\(_step_(\d+) _hyp", unabsorbed)]
        self.assertTrue(any(uses[step] == 1 for step in reapplied))
        for text in (text, unabsorbed):
            # Nesting is one level deep: no nested step has a step nested in it.
            self.assertNotRegex(text, r"\n    let _step_\d+(?: : .*)? :=\n    let _step_\d+(?: : .*)? :=\n")
            # Every step but the hypotheses (named by their binders) is bound once.
            self.assertEqual(len(re.findall(r"^ +let _step_\d+ (?!:= )", text, re.MULTILINE))
                             + len(text.split("\nprivate theorem proof_step_")[1:]),
                             sum(certificate["rule_counts"].values()) - certificate["rule_counts"]["hypothesis"])

    @lean_test_support.slow("QF_IDL DTP_k2_n35_c245_s9, 23.2 MB of Lean, about 120 s at 7.5 GB as one file, "
                            "145 s at 1.8 GB as the chain of 24 modules it is checked as")
    def test_disjunctive_temporal_refutation_verifies_under_the_memory_cap(self):
        # SMT-LIB QF_IDL DTP/DTP_k2_n35_c245_s9 (14 KB): 69,000 proof steps,
        # 16,557 outlined lemmas. Its Lean ran out of the 8 GB cap in every
        # version until the single imports, the negated eliminations, and
        # the classical contradictions were applied in place (32.2 to 26.1
        # MB; see test_single_imports_and_negated_eliminations_are_applied_
        # in_place): verified in 117 s at a 7.86 GB peak. With resolution
        # types inferred and re-applications applied in place (see
        # test_resolution_types_are_inferred_and_reapplications_applied_in_place)
        # it is 23.2 MB, verified in 114 s at a 7.45 GB peak.
        source = (_EXAMPLES / "data" / "QF_IDL_DTP_k2_n35_c245_s9.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertGreater(sum(certificate["rule_counts"].values()), 60000)
        text, report = lean_test_support.check(self, source, certificate)
        # 23,155,182 characters. As one file the peak left little margin, and
        # the bound failed before a text regression ran Lean out of memory;
        # as the chain of modules it is checked as since 2026-11-14 the peak
        # is 1.75 GB, and the bound is on the text alone.
        # 33,414,610 characters since upstream 1d1e75344 (#11737, 2026-11-17), which restored solve_eqs' occurrence counting
        # (23,155,182 before): a scale target in the loop's backlog.
        self.assertLess(len(text), 34000000)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_wide_farkas_conflicts_with_large_coefficients_verify(self):
        # SMT-LIB QF_LIA cut_lemmas/20-vars/cut_lemma_03_012 (2.8 KB): two
        # farkas lemmas of 21 literals over twenty variables with coefficients
        # of seven and eight digits. omega, searching for the combination with all
        # 21 bounds in scope, ran for ten minutes on each; the coefficients
        # the reconstructor re-derived prove them in under a second.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_03_012.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source, options=_OLD_BRANCHING)
        graph = proof_to_lean._validate_graph(source, certificate)
        wide = [node for node in _th_lemma_nodes(certificate) if _parameters(certificate, node)[0] == "farkas"
                and len(graph.clause(graph.conclusion(node))) > 20
                and max(Fraction(value) for value in _parameters(certificate, node)[1:]) > 10 ** 6]
        self.assertEqual(len(wide), 2)
        with _combination_only(self) as proved:
            text = self.checked_text(source, certificate)
        self.assertTrue(set(wide) <= set(proved), (wide, proved))
        self.assertEqual(text.count("have _sum : "), len(proved))

    def test_farkas_combinations_of_many_wide_bounds_verify(self):
        # One Farkas lemma over 140 bounds of ten atoms each (700 atoms).
        # Its identity, a right-nested sum proved by omega, ran out of the
        # lemma's heartbeats in 13 s, and an exhausted budget is not an error
        # `first` catches, so the unfolded fallback never ran and the file
        # failed (as QF_LIA bofill-scheduling ex11200_2600_100 and
        # ex2360_2400_100 did). As a balanced sum proved by `simp +arith` the
        # file checks in about 9 s; omega is dropped here so simp must do it.
        source = two_partitions_instance(1)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        (lemma,) = _th_lemma_nodes(certificate)
        self.assertEqual(_parameters(certificate, lemma)[0], "farkas")
        self.assertEqual(len(graph.clause(graph.conclusion(lemma))), 140)
        identity = proof_to_lean._sum_identity

        def simp_only(*arguments):
            line = identity(*arguments)
            self.assertIn("; first | (simp +arith only []; done) | omega", line)
            return line.replace("first | (simp +arith only []; done) | omega", "simp +arith only []")

        with _combination_only(self) as proved, patch.object(proof_to_lean, "_sum_identity", simp_only):
            text = self.checked_text(source, certificate)
        self.assertEqual(proved, [lemma])
        self.assertEqual(text.count("have _sum : "), 1)
        self.assertNotIn("omega", text.split("private theorem th_lemma_%d " % lemma, 1)[1].split("\n\n", 1)[0])

    def test_farkas_lemmas_are_proved_by_their_combination_alone(self):
        # Every Int farkas and bound th-lemma with coefficients of the
        # documented inputs, through both cores (the legacy core states its
        # premises as hypotheses, the clause log only a clause), and of a
        # conflict among equalities alone (seed 26), is proved by the
        # combination with no fallback behind it.
        inputs = [(name, source, core) for name, source in LIA_INPUTS.items() for core in ("clause-log", "legacy")]
        inputs.append(("random26", random_instance(26), "clause-log"))
        proved_by_core = {"clause-log": 0, "legacy": 0}
        for name, source, core in inputs:
            with self.subTest(name=name, core=core), _combination_only(self) as proved:
                self.check(source, core)
                proved_by_core[core] += len(proved)
        self.assertGreater(proved_by_core["clause-log"], 10)
        self.assertGreater(proved_by_core["legacy"], 10)

    def test_lattice_lemmas_are_proved_by_their_split_alone(self):
        # Every cut, and coefficient-free farkas or bound, of the inputs below
        # (gcd conflicts, cuts over mod atoms, the legacy core's unexplained
        # LP conflicts with their premises) has a split, and Lean checks it
        # with no fallback behind it.
        inputs = [(name, LIA_INPUTS[name], "clause-log") for name in (
            "lia_gcd", "lia_equality_elimination", "lia_mod_sum", "lia_lattice_conflict", "lia_lattice_bounds")]
        inputs += [(name, LIA_INPUTS[name], "legacy") for name in LEGACY_UNSUPPORTED_INPUTS]
        inputs += [("random%d" % seed, random_instance(seed), "clause-log") for seed in PINNED_SEEDS]
        inputs += [("division%d" % seed, random_division_instance(seed), "clause-log") for seed in (19, 23)]
        for name, source, core in inputs:
            with self.subTest(name=name, core=core), _split_only() as (proved, lattice):
                self.check(source, core)
                self.assertTrue(lattice)
                self.assertEqual(proved, lattice)

    @lean_test_support.slow("QF_LIA cut_lemma_02_002, 6.8 MB of Lean, about 80 s at 3.8 GB")
    def test_cut_lemmas_over_twenty_variables_verify(self):
        # QF_LIA cut_lemma_02_002 (see
        # test_lattice_lemmas_over_twenty_variables_get_a_split) failed with
        # Lean at 13 GB in under a minute; with its 188 lattice lemmas proved
        # by their splits alone, its wide Farkas lemmas by their
        # combinations, and serial elaboration, it peaked at 6.7 GB in under
        # three minutes; with identities by simp +arith over balanced sums,
        # 3.8 GB in about 80 s. Lean runs once here (self.check would run it twice).
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_02_002.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lia")
        with _split_only() as (proved, lattice):
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertGreater(len(lattice), 100)
        self.assertEqual(proved, lattice)
        self.assertIn("\nset_option Elab.async false\n", text)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
        namespace = "Z3Proofs.NativeCertificate.p" + hashlib.sha256(source.encode()).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            output.write_text(text + "\n#print axioms %s.unsat\n" % namespace)
            result = subprocess.run([str(proof_to_lean._CHECK_LEAN), str(output)], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[-5000:] + result.stderr[-5000:])
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, " ".join(result.stdout.split()))

    def test_a_cut_no_single_split_refutes_verifies(self):
        # The bounds of one cut of QF_LIA cut_lemma_03_012 as z3 refutes it
        # under its default search since upstream 04cb620f2
        # (data/QF_LIA_cut_lemma_03_012_cut.smt2: 26 bounds over twenty Int
        # atoms, up to 15 atoms to a bound), refuted here by that cut alone.
        # The bounds have a rational solution, and no split of
        # _split_combination is found for them (z3's search for one returns
        # unknown at every limit tried, up to an rlimit of 500 million), so
        # the lemma was left to `first | omega | grind` over the unfolded
        # bounds, and omega ran Lean past 12 GB in about a minute: this 27 kB
        # text was killed by the watchdog at 12.8 GB after 64 s (2026-12-04).
        # Branch and bound over the atoms refutes the bounds: 51 nodes and 26
        # rational leaves with strong branching (215 nodes branching on the
        # first fractional atom), and a prototype writing each leaf as a
        # combination (_combination_sum) under nested Int.lt_or_le splits
        # checked in 8.5 s at 1.2 GB, with a text of 235 kB.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_03_012_cut.smt2").read_text()
        certificate, lemma = cut_refutation(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(_th_lemma_nodes(certificate), [lemma])
        self.assertTrue(proof_to_lean._lattice_step(graph, lemma))
        self.assertEqual(len(graph.clause(graph.conclusion(lemma))), 26)
        text = self.checked_text(source, certificate)
        # No more heartbeats than the lemma has today (1,000,000), and a text
        # that keeps the check in the fast tier (the prototype's: 234,863).
        budgets = [int(value) for value in re.findall(r"set_option maxHeartbeats (\d+)", text)]
        self.assertLessEqual(max(budgets, default=0), 1000000)
        self.assertLess(len(text), 600000)

    @lean_test_support.slow("QF_LIA cut_lemma_03_012 under z3's default search, about 5 MB of Lean, about 100 s at 3 GB")
    def test_cut_lemmas_under_the_default_search_verify(self):
        # Since upstream made sat.branching.stale_lowest the default
        # (04cb620f2), z3 refutes QF_LIA cut_lemma_03_012 (2.8 kB) with 379
        # th-lemmas where it had a handful: 316 Farkas and bound lemmas get
        # their combination, 20 of its 21 cuts a split, and one cut of 28
        # literals none (see test_a_cut_no_single_split_refutes_verifies).
        # Its text is 4.88 MB (0.10 MB, 1.1 s of Lean on 2026-11-13); Lean
        # was killed by the watchdog at 14.7 GB after 68 s, and at 14.3 GB
        # after 128 s with serial elaboration (2026-12-04). With that one
        # lemma's proof cut out, the rest elaborates in 39.5 s at 3.4 GB; with
        # the prototype split tree for it the file verifies in 99.6 s at 2.9
        # GB (5.17 MB). The pins of the search before 04cb620f2 use
        # _OLD_BRANCHING.
        source = (_EXAMPLES / "data" / "QF_LIA_cut_lemma_03_012.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lemmas = _th_lemma_nodes(certificate)
        self.assertGreater(len(lemmas), 100)
        self.assertTrue(any(proof_to_lean._lattice_step(graph, node) and len(graph.clause(graph.conclusion(node))) > 20
                            for node in lemmas))
        text = self.checked_text(source, certificate)
        self.assertLess(len(text), 6500000)

    def test_arith_lemmas_over_real_atoms_verify(self):
        # The arith hint is accepted in Real certificates too, where grind
        # proves the clause; live Real division axioms have separate tests.
        from test_proof_to_lean_arith import Z3TEST_LRA_INPUTS
        source = Z3TEST_LRA_INPUTS["lra_farkas"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        certificate["declarations"][certificate["nodes"][_th_lemma_nodes(certificate)[0]]["declaration"]]["parameters"] = ["arith"]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            proof_to_lean.check_and_write(source, certificate, output)
            self.assertIn("private theorem th_lemma_", output.read_text())

    def test_random_instances_with_ite_terms_verify(self):
        checked = 0
        for seed in range(40):
            source = random_instance(seed, constraints=12, ite=True)
            if source is None:
                continue
            with self.subTest(seed=seed):
                self.check(source)
            checked += 1
            if checked == 3:
                break
        self.assertEqual(checked, 3)

    def test_nested_ite_chains_verify_through_folded_gates(self):
        # About 4 s at 1.2 GB; the gates written out took 13 s at 2.8 GB,
        # and QF_UFLIA hard16, hard17, and hard20 exceeded the 8 GB limit.
        source = modular_chains_instance(6)
        text = self.checked_text(source, proof_certificate.export_clause_log_certificate(source))
        self.assertIn("  revert _g", text)

    def test_wide_rewrite_verifies_through_the_normalized_path(self):
        source = wide_rewrite_instance()
        certificate = self.check(source)
        self.assertIn("private theorem normalized_rewrite_", proof_to_lean.reconstruct(source, certificate))

    def test_wide_rewrites_over_mod_atoms_take_the_normalized_path(self):
        # The linear forms may range over opaque terms without a formula
        # inside, keyed by node: here (mod x 10) in every atom. The ite
        # Z3 logs for abs is excluded (test_wide_abs_sum_verifies_over_bridged_atoms).
        source = wide_rewrite_instance(term="(mod {0} 10)")
        certificate = self.check(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("private theorem normalized_rewrite_", text)
        atoms = [line for line in text.splitlines() if line.startswith("  let _atom")]
        self.assertEqual(len(atoms), 18)
        self.assertTrue(all("(_vars " in line and " % (((10 : Int)))" in line for line in atoms), atoms[0])

    def test_wide_rewrites_deciding_a_mod_bound_stay_with_grind(self):
        # Z3's rewriter decides (< (mod x0 10) 0) and (>= (mod x0 10) 10)
        # from the bounds of mod, so the clause-log core's one rewrite step
        # drops the literal while every mod term stays in the other atoms.
        # The propositional lemma over abstract atoms cannot prove that, so
        # an atom whose key occurs on one side only and ranges over an
        # opaque term sends the rewrite to grind, which knows the bounds.
        for extra in ("(< (mod x0 10) 0)", "(>= (mod x0 10) 10)"):
            with self.subTest(extra=extra):
                source = wide_rewrite_instance(term="(mod {0} 10)")
                source = source.replace("(assert (or ", "(assert (or %s " % extra, 1)
                self.assertIn(extra, source)
                certificate = self.check(source)
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertNotIn("normalized_rewrite_", text)
                self.assertIn("private theorem rewrite_", text)

    def test_outlined_integer_proofs_preserve_the_statement(self):
        with patch.object(proof_to_lean, "_OUTLINE_PROOF_STEPS", 0):
            for name in ("lia_gomory", "lia_distinct"):
                with self.subTest(input=name):
                    self.check(LIA_INPUTS[name])

    def test_false_integer_lemmas_without_coefficients_never_publish_a_proof(self):
        # A cut, and an Int farkas or bound without coefficients, certify
        # nothing in Python, so one claiming the empty clause passes every
        # shape check; only Lean can reject it.
        source = LIA_INPUTS["lia_gomory"]
        exported = proof_certificate.export_clause_log_certificate(source)
        false_node = next(index for index, raw in enumerate(exported["nodes"])
                          if exported["declarations"][raw["declaration"]]["kind"] == z3.Z3_OP_FALSE)
        for hint in ("cut", "farkas", "bound"):
            certificate = copy.deepcopy(exported)
            certificate["declarations"].append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma",
                                                "domain": ["Bool"], "range": "Proof", "parameters": [hint]})
            certificate["nodes"].append({"declaration": len(certificate["declarations"]) - 1,
                                         "arguments": [false_node]})
            certificate["proof"] = len(certificate["nodes"]) - 1
            certificate["rule_counts"]["th-lemma"] += 1
            with self.subTest(hint=hint), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "checked.lean"
                with self.assertRaises(subprocess.CalledProcessError):
                    proof_to_lean.check_and_write(source, certificate, output)
                self.assertFalse(output.exists())
        # An arith lemma must have literals, so a false one is a unit clause:
        # the negation of the axiom (mod x 3) <= 2 (logged as 2 >= mod x 3),
        # which passes the shape check and fails in Lean.
        source = LIA_INPUTS["lia_div"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        declarations = certificate["declarations"]
        bound = next(index for index, raw in enumerate(certificate["nodes"])
                     if declarations[raw["declaration"]]["kind"] in (z3.Z3_OP_LE, z3.Z3_OP_GE)
                     and {declarations[certificate["nodes"][arg]["declaration"]]["name"] for arg in raw["arguments"]}
                     == {"mod", "2"})
        negation = next(index for index, d in enumerate(declarations) if d["kind"] == z3.Z3_OP_NOT)
        certificate["nodes"].append({"declaration": negation, "arguments": [bound]})
        exported = certificate
        # The same false unit under the cut hint is proved over the mod atom
        # generalized (with its bounds 0 <= m < 3 stated) before the unfolded
        # fallback: both must fail.
        for hint in ("arith", "cut"):
            certificate = copy.deepcopy(exported)
            declarations = certificate["declarations"]
            if hint == "arith":
                declaration = next(index for index, d in enumerate(declarations) if d["parameters"] == ["arith"])
            else:
                declarations.append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma", "domain": ["Bool"],
                                     "range": "Proof", "parameters": ["cut"]})
                declaration = len(declarations) - 1
            certificate["nodes"].append({"declaration": declaration, "arguments": [len(certificate["nodes"]) - 1]})
            certificate["rule_counts"]["th-lemma"] += 1
            text = proof_to_lean.reconstruct(source, certificate)
            lemma = text.split("private theorem th_lemma_%d " % (len(certificate["nodes"]) - 1), 1)[1].split("\n\n", 1)[0]
            self.assertEqual("generalize" in lemma, hint == "cut")
            self.assertEqual("exact Int.emod_nonneg _ (by decide)" in lemma, hint == "cut")
            with self.subTest(hint=hint), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "checked.lean"
                with self.assertRaises(subprocess.CalledProcessError):
                    proof_to_lean.check_and_write(source, certificate, output)
                self.assertFalse(output.exists())

    def test_false_bridged_rewrites_are_rejected_by_lean(self):
        # The bridged attempt proves only what holds over the generalized
        # atoms: a rewrite claiming |x| >= 3 is 2 <= (ite (<= 0 x) x (-x))
        # passes every shape check (the node is a Boolean equivalence of
        # two linear atoms) and must fail both attempts in Lean.
        source = LIA_INPUTS["lia_abs"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]

        def kind(index):
            return declarations[nodes[index]["declaration"]]["kind"]

        rewrite = next(index for index in range(len(nodes)) if kind(index) == z3.Z3_OP_PR_REWRITE
                       and any(kind(sub) == z3.Z3_OP_ITE
                               for sub in nodes[nodes[nodes[index]["arguments"][-1]]["arguments"][1]]["arguments"]))
        equivalence = nodes[rewrite]["arguments"][-1]
        left, right = nodes[equivalence]["arguments"]
        bound, ite = nodes[right]["arguments"]
        self.assertEqual((kind(right), kind(ite)), (z3.Z3_OP_LE, z3.Z3_OP_ITE))
        self.assertEqual(declarations[nodes[bound]["declaration"]]["name"], "3")
        # A second rewrite with the forged conclusion (a fresh numeral 2,
        # 2 <= ite, the equivalence), unused by the refutation: every
        # rewrite is a lemma Lean checks, and the consumers of the genuine
        # one keep their shapes.
        declarations.append(dict(declarations[nodes[bound]["declaration"]], name="2"))
        nodes.append({"declaration": len(declarations) - 1, "arguments": []})
        nodes.append({"declaration": nodes[right]["declaration"], "arguments": [len(nodes) - 1, ite]})
        nodes.append({"declaration": nodes[equivalence]["declaration"], "arguments": [left, len(nodes) - 1]})
        nodes.append({"declaration": nodes[rewrite]["declaration"], "arguments": [len(nodes) - 1]})
        certificate["rule_counts"]["rewrite"] += 1
        rewrite = len(nodes) - 1
        text = proof_to_lean.reconstruct(source, certificate)
        lemma = text.split("private theorem rewrite_%d " % rewrite, 1)[1].split("\n\n", 1)[0]
        self.assertIn("have _e", lemma)
        self.assertRegex(lemma, _FALLBACK_AFTER % "omega")
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            with self.assertRaises(subprocess.CalledProcessError):
                proof_to_lean.check_and_write(source, certificate, output)
            self.assertFalse(output.exists())

    def test_generalized_attempt_falls_through_to_the_unfolded_proof(self):
        # The unit x >= 3 * (div x 3) holds by the Euclidean definition and
        # passes the cut's shape check, but not over the div atom generalized
        # to an integer (the mod axioms relabelled as cuts would not do: the
        # stated mod bounds prove them generalized). The first attempt fails,
        # the unfolded fallback under first proves it, and Lean accepts the
        # certificate; without the fallback it is rejected (checked when the
        # test was written).
        source = LIA_INPUTS["lia_div"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]

        def name(index):
            return declarations[nodes[index]["declaration"]]["name"]

        x = next(index for index, raw in enumerate(nodes) if name(index) == "x" and not raw["arguments"])
        product = next(index for index, raw in enumerate(nodes)
                       if name(index) == "*" and {name(arg) for arg in raw["arguments"]} == {"3", "div"})
        division = next(arg for arg in nodes[product]["arguments"] if name(arg) == "div")
        at_least = next(index for index, d in enumerate(declarations)
                        if d["kind"] == z3.Z3_OP_GE and d["domain"] == ["Int", "Int"])
        declarations.append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma", "domain": ["Bool"],
                             "range": "Proof", "parameters": ["cut"]})
        nodes.append({"declaration": at_least, "arguments": [x, product]})
        nodes.append({"declaration": len(declarations) - 1, "arguments": [len(nodes) - 1]})
        certificate["rule_counts"]["th-lemma"] += 1
        text = proof_to_lean.reconstruct(source, certificate)
        lemma = text.split("private theorem th_lemma_%d " % (len(nodes) - 1), 1)[1].split("\n\n", 1)[0]
        self.assertIn("generalize (term_%d _atoms _vars) = _o0\n" % division, lemma)
        self.assertNotIn("revert", lemma)
        self.assertIn("\n       grind (splits := 64))\n    | (unfold ", lemma)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            proof_to_lean.check_and_write(source, certificate, output)
            self.assertTrue(output.exists())


# Seeds of random_division_instance whose legacy proofs exercise what the
# clause log never shows: seed 77 rewrites (div (+ x3 x3) -2) through an ite
# whose dead branch is (div (* 2 x3) 0), the rewriter's factor cancellation,
# and seed 85 has bound propagations and 255 steps.
LEGACY_DIVISION_SEEDS = (77, 85)


class TestLegacyIntegerLeanIntegration(unittest.TestCase):
    """End-to-end through the smt core's proof object: certificate, Lean reconstruction, kernel check."""

    check = TestIntegerLeanIntegration.check
    checked_text = TestIntegerLeanIntegration.checked_text

    def test_documented_lia_inputs_verify_through_the_legacy_core(self):
        lean_test_support.prefetch((source, proof_certificate.export_certificate(source)) for source in LIA_INPUTS.values())
        hints = set()
        for name, source in LIA_INPUTS.items():
            with self.subTest(name=name):
                certificate = self.check(source, core="legacy")
                hints |= _hints(certificate)
                parameters = [_parameters(certificate, node) for node in _th_lemma_nodes(certificate)]
                if name == "lia_gomory":
                    # Integer rounding is proved separately from the final
                    # linear combination of the rounded bounds.
                    self.assertIn(["arith"], parameters)
                    self.assertTrue(any(p[0] == "farkas" and len(p) > 1 for p in parameters), parameters)
                    # A cut: a bare arith step deriving its bound from the premises it lists.
                    self.assertTrue(any(p == ["arith"] and len(certificate["nodes"][node]["arguments"]) > 1
                                        for node, p in zip(_th_lemma_nodes(certificate), parameters)), parameters)
                if name == "lia_equality_elimination":
                    # Since upstream #12039 restored the rewriter's equality
                    # normalization (undoing #11698, under which the parity
                    # conflict was one coefficient-free farkas) the parity
                    # conflict is again a cut, as in lia_gomory above: a
                    # bare arith step deriving its bound from its premises,
                    # then a farkas with coefficients.
                    self.assertTrue(any(p == ["arith"] and len(certificate["nodes"][node]["arguments"]) > 1
                                        for node, p in zip(_th_lemma_nodes(certificate), parameters)), parameters)
                    self.assertTrue(any(p[0] == "farkas" and len(p) > 1 for p in parameters), parameters)
                if name in ("lia_div", "lia_mod_sum", "lia_div_sum"):
                    # The div and mod axioms, stated (or false l) and resolved with the unit true.
                    self.assertIn("arith", _hints(certificate))
                    self.assertEqual(certificate["rule_counts"]["true-axiom"], 1)
                if name in LEGACY_UNSUPPORTED_INPUTS:
                    # theory_lra's unsupported label became a coefficient-free
                    # farkas refuting its premises (the label itself is pinned
                    # in test_legacy_unsupported_label_is_a_coefficient_free_farkas).
                    self.assertTrue(any(p == ["farkas"] and len(certificate["nodes"][node]["arguments"]) > 1
                                        for node, p in zip(_th_lemma_nodes(certificate), parameters)), parameters)
                if name == "lia_lattice_bounds":
                    # Since upstream 29ae7f16b the legacy core's LP conflict carries its
                    # evidence: a farkas with coefficients, not a coefficient-free one.
                    self.assertTrue(any(p[0] == "farkas" and len(p) > 1 for p in parameters), parameters)
                    self.assertFalse(any(p == ["farkas"] for p in parameters), parameters)
                    self.assertTrue(any(p == ["arith"] and len(certificate["nodes"][node]["arguments"]) > 1
                                        for node, p in zip(_th_lemma_nodes(certificate), parameters)), parameters)
        # The legacy core's hints: no cut or euf (its congruences are
        # monotonicity steps), plus the bare arith of its axioms and cuts.
        self.assertEqual(hints, {"farkas", "bound", "triangle-eq", "arith", "smt"})

    def test_pinned_division_instances_verify_through_the_legacy_core(self):
        for seed in LEGACY_DIVISION_SEEDS:
            source = random_division_instance(seed)
            self.assertIsNotNone(source, "seed %d is no longer unsatisfiable" % seed)
            with self.subTest(seed=seed):
                certificate = self.check(source, core="legacy")
                self.assertIn("th-lemma", certificate["rule_counts"])
                declarations, nodes = certificate["declarations"], certificate["nodes"]
                # Both seeds pin the congruence through div (a monotonicity
                # step equating two div terms, a grind lemma in Lean).
                congruences = [declarations[nodes[nodes[raw["arguments"][-1]]["arguments"][0]]["declaration"]]["kind"]
                               for raw in nodes if declarations[raw["declaration"]]["kind"] == z3.Z3_OP_PR_MONOTONICITY
                               and declarations[nodes[raw["arguments"][-1]]["declaration"]]["kind"] == z3.Z3_OP_EQ]
                self.assertIn(z3.Z3_OP_IDIV, congruences, "no monotonicity step over div is left in the proof")
                if seed == 77:
                    zero = next(index for index, d in enumerate(declarations)
                                if d["kind"] == z3.Z3_OP_ANUM and d["name"] == "0")
                    self.assertTrue(any(declarations[raw["declaration"]]["kind"] == z3.Z3_OP_IDIV
                                        and nodes[raw["arguments"][1]]["declaration"] == zero for raw in nodes),
                                    "the dead branch dividing by zero is no longer in the proof")

    def test_false_legacy_lemmas_without_coefficients_are_rejected_by_lean(self):
        # Keep one satisfiable bound premise and drop the final conflict's
        # coefficients: the shape check passes, but Lean must reject it.
        source = LIA_INPUTS["lia_gomory"]
        certificate = proof_certificate.export_certificate(source)
        node = next(n for n in _th_lemma_nodes(certificate) if _parameters(certificate, n)[0] == "farkas")
        arguments = certificate["nodes"][node]["arguments"]
        certificate["declarations"].append({"kind": z3.Z3_OP_PR_TH_LEMMA, "name": "th-lemma",
                                            "domain": ["Proof", "Bool"], "range": "Proof",
                                            "parameters": ["farkas"]})
        certificate["nodes"][node] = {"declaration": len(certificate["declarations"]) - 1,
                                      "arguments": arguments[:1] + arguments[-1:]}
        graph = proof_to_lean._validate_graph(source, certificate)
        proof_to_lean._check_th_lemma(graph, node)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "checked.lean"
            with self.assertRaises(subprocess.CalledProcessError):
                proof_to_lean.check_and_write(source, certificate, output)
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
