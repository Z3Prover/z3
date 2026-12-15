"""Lean Arena: one unit test per Z3 proof rule, checked step by step in Lean.

Each small SMT input in FIXTURES makes Z3's legacy core (the smt core with
proof=true) write a proof. Every step of that proof is an instance of one rule
(one row of ROWS). A unit test cuts one step out of the proof: its premises
become assertions of a new SMT input, the input also asserts the negation of
the step's conclusion, and the certificate is the step followed by one
unit-resolution with that negation (a step that concludes false is the root
itself). proof_to_lean reconstructs the certificate and Lean checks it, so only
that step is checked; the steps that derived its premises are not. A lemma
keeps its whole subproof, because its hypotheses are only meaningful inside it;
the hypothesis row is checked through the same subproofs.

Each instance also has a mutant: the same step claiming the negation of its
conclusion (or, for a step that concludes false, missing its last premise),
kept only when Z3 confirms the claim does not follow. The checker must reject
every mutant; an accepted mutant marks its row UNSOUND.

    python3 lean_arena.py run [--jobs N] [--round NAME] [--note TEXT]
    python3 lean_arena.py report

`run` checks every row, writes lean/arena/results.json, appends the round to
lean/arena/rounds.json, and regenerates the generated part of LeanArena.md
(between its lean-rules markers), doc/lean-arena/progress.svg, and progress.html. `report`
regenerates the last two from the checked-in results.
"""

import argparse
from collections import Counter, OrderedDict
from concurrent.futures import ProcessPoolExecutor
from datetime import datetime, timezone
from fractions import Fraction
import html
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import z3

import lean_test_support
import proof_certificate
import proof_to_lean


ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / "LeanArena.md"
DATA = ROOT / "lean" / "arena"
RESULTS = DATA / "results.json"
ROUNDS = DATA / "rounds.json"
PICTURE = ROOT / "doc" / "lean-arena" / "progress.svg"
PAGE = ROOT / "doc" / "lean-arena" / "progress.html"
START, END = "<!-- lean-rules:start -->", "<!-- lean-rules:end -->"

INSTANCES = 2          # unit tests per class of a rule, from different fixtures where possible
TIMEOUT = 120          # seconds for one Lean check

PRELUDE = """
(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-const a Real) (declare-const b Real)
(declare-fun f (Int) Int) (declare-fun g (Int Int) Int) (declare-fun P (Int) Bool)
(declare-const A (Array Int Int))
"""

# Small unsatisfiable inputs; together their proofs use the rules of ROWS.
FIXTURES = OrderedDict([
    ("bounds", "(assert (>= x 1)) (assert (<= x 0))"),
    ("clauses", "(assert (or p q)) (assert (not p)) (assert (=> q (> y x))) (assert (< y 0)) (assert (> x 0))"),
    ("contradiction", "(assert (and p (not p)))"),
    ("denied-or", "(assert (not (or p q))) (assert (or p r)) (assert (or (not r) q))"),
    ("congruence", "(assert (= x y)) (assert (not (= (f x) (f y))))"),
    ("chain", "(assert (= x y)) (assert (= y z)) (assert (not (= (f x) (f z))))"),
    ("binary-congruence", "(assert (= x y)) (assert (not (= (g x z) (g y z))))"),
    ("ite-term", "(assert (> (ite p x y) 3)) (assert (< x 0)) (assert (< y 0))"),
    ("ite-formula", "(assert (ite p (> x 2) (> x 3))) (assert (< x 1))"),
    ("equivalence", "(assert (= p (> x 0))) (assert p) (assert (< x 0))"),
    ("xor", "(assert (xor p q)) (assert (= p q))"),
    ("distinct", "(assert (distinct x y z)) (assert (= x y))"),
    ("sums", "(assert (or (> (+ x y) 2) (> z 1))) (assert (< (+ x y) 1)) (assert (< z 0))"),
    ("parity", "(assert (= (* 2 x) 3))"),
    ("division", "(assert (= (div x 2) 3)) (assert (< x 5))"),
    ("reals", "(assert (> a b)) (assert (> b a))"),
    ("opposite-bounds", "(assert (<= x y)) (assert (<= y x)) (assert (not (= (f x) (f y))))"),
    ("doubled", "(assert (= (* 2 x) (+ y y))) (assert (not (= x y)))"),
    ("distributivity", "(assert (or p (and q r))) (assert (not p)) (assert (not q))"),
    ("array", "(assert (= (select (store A x 3) x) 4))"),
    ("skolem", "(assert (not (forall ((x Int)) (exists ((y Int)) (and (> (f x) y) (=> (> (f y) 2) (> (f x) 1)))))))"
               " (assert (forall ((x Int)) (> (f x) 5)))"),
    ("instance", "(assert (forall ((x Int)) (> (f x) x))) (assert (< (f 3) 2))"),
    ("two-instances", "(assert (forall ((x Int) (y Int)) (=> (P x) (P (+ x y))))) (assert (P 0)) (assert (not (P 5)))"),
    ("destructive-equality", "(assert (forall ((x Int)) (or (not (= x 3)) (P x)))) (assert (not (P 3)))"),
    ("unused-variable", "(assert (forall ((x Int) (y Int)) (P x))) (assert (not (P 1)))"),
    ("quantified-and", "(assert (and (forall ((x Int)) (P x)) (not (P 2))))"),
    ("existential", "(assert (exists ((x Int)) (and (P x) (> x 2)))) (assert (forall ((x Int)) (=> (> x 0) (not (P x)))))"),
    ("tautology", "(assert (not (forall ((x Int)) (or (P x) (not (P x))))))"),
    ("quantified-or", "(assert (or p (forall ((x Int)) (P x)))) (assert (not p)) (assert (not (P 2)))"),
    ("real-bounds", "(assert (<= (+ a b) 1.0)) (assert (>= a 1.0)) (assert (> b 0.5))"),
    ("real-combination", "(assert (<= (+ (* 2.0 a) b) 1.0)) (assert (>= b (* 3.0 a))) (assert (> a 1.0))"),
    ("real-ite", "(assert (> (ite p a b) 2.0)) (assert (< a 1.0)) (assert (< b 1.0))"),
    ("real-disjunction", "(assert (or (< a 0.0) (> a 10.0))) (assert (>= a 1.0)) (assert (<= a 2.0))"),
    ("store-select", "(assert (= (select (store A x y) z) 5)) (assert (= x z)) (assert (not (= y 5)))"),
    ("array-extensionality", "(assert (= A (store A x 1))) (assert (not (= (select A x) 1)))"),
    ("xor-chain", "(assert (xor p q)) (assert (xor q r)) (assert (xor p r))"),
    ("iff-chain", "(assert (= p q)) (assert (= q r)) (assert p) (assert (not r))"),
    ("implications", "(assert (=> p q)) (assert (=> q r)) (assert p) (assert (not r))"),
    ("negated-and", "(assert (not (and p q))) (assert p) (assert q)"),
    ("boolean-ite", "(assert (ite p q r)) (assert (not q)) (assert (not r))"),
    ("int-distinct", "(assert (distinct x y z)) (assert (<= 0 x 1)) (assert (<= 0 y 1)) (assert (<= 0 z 1))"),
    ("uf-reals", "(declare-fun h (Real) Real) (assert (= a b)) (assert (> (h a) (h b)))"),
    ("difference-cycle", "(assert (<= (- x y) -1)) (assert (<= (- y z) -1)) (assert (<= (- z x) -1))"),
])
# More fixtures, one per file: data/arena/NAME.smt2 holds the body of fixture NAME, assertions over
# PRELUDE's symbols and declarations of new ones (no check-sat). Tests that pin an arena gap add
# their fixture here, since they may not change this module.
FIXTURE_DIR = Path(__file__).resolve().parent / "data" / "arena"
for _path in sorted(FIXTURE_DIR.glob("*.smt2")):
    if _path.stem in FIXTURES:
        raise ValueError("fixture %s is defined twice" % _path.stem)
    FIXTURES[_path.stem] = " ".join(_path.read_text(encoding="utf-8").split())

CLAUSE_GROUP = "Clause log (sat.smt)"
CHECKER_DIR = ROOT / "lean" / "checker"
Z3CHECK = ROOT / "lean" / ".lake" / "build" / "bin" / "z3check"


def build_z3check(target="z3check"):
    """Build the verified checker from the checkout's Lean sources (incremental: under a second
    when it is up to date), so that no stale or missing binary is ever measured. With the target
    `Z3Checker.Proof`, build its soundness proof, which the executable does not need."""
    lean_dir = ROOT / "lean"
    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    elan = shutil.which("elan") or str(Path.home() / ".elan" / "bin" / "elan")
    result = subprocess.run([elan, "run", toolchain, "lake", "build", target], cwd=lean_dir,
                            capture_output=True, text=True, start_new_session=True)
    if result.returncode != 0 or not Z3CHECK.exists():
        raise RuntimeError("lake build %s failed:\n" % target + (result.stdout + result.stderr)[-3000:])

# (group, [(row key, Z3 proof rule kind, th-lemma hint or None, description)]); the rows of the
# clause-log group are kinds of entries of the sat.smt clause log, which both routes read.
GROUPS = [
    ("Assertions and lemmas", [
        ("asserted", z3.Z3_OP_PR_ASSERTED, None, "an assertion of the input"),
        ("hypothesis", z3.Z3_OP_PR_HYPOTHESIS, None, "a local hypothesis; checked inside the subproofs of the lemma row"),
        ("lemma", z3.Z3_OP_PR_LEMMA, None, "discharges the hypotheses of a refutation; the unit test keeps its subproof"),
        ("true-axiom", z3.Z3_OP_PR_TRUE, None, "proves true"),
        ("goal", z3.Z3_OP_PR_GOAL, None, "a goal of a tactic"),
    ]),
    ("Propositional reasoning", [
        ("mp", z3.Z3_OP_PR_MODUS_PONENS, None, "from p and p = q (or p => q), q"),
        ("unit-resolution", z3.Z3_OP_PR_UNIT_RESOLUTION, None, "resolves a clause with unit literals"),
        ("and-elim", z3.Z3_OP_PR_AND_ELIM, None, "a conjunct of a proved conjunction"),
        ("not-or-elim", z3.Z3_OP_PR_NOT_OR_ELIM, None, "a negated disjunct of a denied disjunction"),
        ("def-axiom", z3.Z3_OP_PR_DEF_AXIOM, None, "a Tseitin clause of a Boolean connective"),
        ("iff-true", z3.Z3_OP_PR_IFF_TRUE, None, "from p, p = true"),
        ("iff-false", z3.Z3_OP_PR_IFF_FALSE, None, "from not p, p = false"),
        ("commutativity", z3.Z3_OP_PR_COMMUTATIVITY, None, "swaps the arguments of a commutative operator"),
        ("distributivity", z3.Z3_OP_PR_DISTRIBUTIVITY, None, "distributes one operator over another"),
        ("intro-def", z3.Z3_OP_PR_DEF_INTRO, None, "introduces a name for a term"),
        ("apply-def", z3.Z3_OP_PR_APPLY_DEF, None, "replaces a term by its introduced name"),
        ("hyper-res", z3.Z3_OP_PR_HYPER_RESOLVE, None, "hyper-resolution (Horn clause solving)"),
    ]),
    ("Equality", [
        ("refl", z3.Z3_OP_PR_REFLEXIVITY, None, "t = t"),
        ("symm", z3.Z3_OP_PR_SYMMETRY, None, "from s = t, t = s"),
        ("trans", z3.Z3_OP_PR_TRANSITIVITY, None, "from s = t and t = u, s = u"),
        ("trans*", z3.Z3_OP_PR_TRANSITIVITY_STAR, None, "transitivity along a chain of equalities"),
        ("monotonicity", z3.Z3_OP_PR_MONOTONICITY, None, "congruence: equal arguments give equal applications"),
    ]),
    ("Rewriting", [
        ("rewrite", z3.Z3_OP_PR_REWRITE, None,
         "one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows)"),
        ("rewrite*", z3.Z3_OP_PR_REWRITE_STAR, None, "several rewriter steps at once"),
    ]),
    ("Theory lemmas", [
        ("th-lemma arith farkas", z3.Z3_OP_PR_TH_LEMMA, ("arith", "farkas"),
         "linear arithmetic conflict with Farkas coefficients"),
        ("th-lemma arith bound", z3.Z3_OP_PR_TH_LEMMA, ("arith", "bound"), "a bound implied by other bounds"),
        ("th-lemma arith triangle-eq", z3.Z3_OP_PR_TH_LEMMA, ("arith", "triangle-eq"),
         "x = y from x <= y and x >= y"),
        ("th-lemma arith implied-eq", z3.Z3_OP_PR_TH_LEMMA, ("arith", "implied-eq"),
         "an equality implied by arithmetic, for congruence"),
        ("th-lemma arith", z3.Z3_OP_PR_TH_LEMMA, ("arith",), "an arithmetic lemma without a hint"),
        ("th-lemma arith lp-input", z3.Z3_OP_PR_TH_LEMMA, ("arith", "lp-input"),
         "an input bound of the LP solver's explanation"),
        ("th-lemma arith lp-linear", z3.Z3_OP_PR_TH_LEMMA, ("arith", "lp-linear"),
         "a linear combination of the LP solver's explanation"),
        ("th-lemma array", z3.Z3_OP_PR_TH_LEMMA, ("array",), "an array axiom: read over write, extensionality"),
    ]),
    ("Quantifiers", [
        ("nnf-pos", z3.Z3_OP_PR_NNF_POS, None, "negation normal form of a formula"),
        ("nnf-neg", z3.Z3_OP_PR_NNF_NEG, None, "negation normal form of a negated formula"),
        ("sk", z3.Z3_OP_PR_SKOLEMIZE, None, "Skolemization: an existential becomes a fresh function"),
        ("mp~", z3.Z3_OP_PR_MODUS_PONENS_OEQ, None, "modus ponens over equisatisfiability (~)"),
        ("iff~", z3.Z3_OP_PR_IFF_OEQ, None, "an equivalence is an equisatisfiability"),
        ("quant-intro", z3.Z3_OP_PR_QUANT_INTRO, None, "rewrites under a binder"),
        ("proof-bind", z3.Z3_OP_PR_BIND, None, "a proof abstracted over bound variables"),
        ("quant-inst", z3.Z3_OP_PR_QUANT_INST, None, "instantiates a universal formula"),
        ("pull-quant", z3.Z3_OP_PR_PULL_QUANT, None, "pulls a quantifier out of a connective"),
        ("push-quant", z3.Z3_OP_PR_PUSH_QUANT, None, "pushes a quantifier into a conjunction"),
        ("elim-unused", z3.Z3_OP_PR_ELIM_UNUSED_VARS, None, "drops unused bound variables"),
        ("der", z3.Z3_OP_PR_DER, None, "destructive equality resolution"),
    ]),
    (CLAUSE_GROUP, [
        ("log assume", None, ("log", "assume"), "an input clause, implied by an assertion"),
        ("log rup", None, ("log", "rup"), "a clause that follows by unit propagation from earlier clauses"),
        ("log farkas", None, ("log", "farkas"), "a linear arithmetic lemma with Farkas coefficients"),
        ("log bound", None, ("log", "bound"), "a bound implied by other bounds"),
        ("log implied-eq", None, ("log", "implied-eq"), "an equality implied by arithmetic"),
        ("log cut", None, ("log", "cut"), "an integer cut"),
        ("log arith", None, ("log", "arith"), "an arithmetic lemma without a named hint"),
        ("log euf", None, ("log", "euf"), "an equality (congruence) lemma"),
        ("log tseitin", None, ("log", "tseitin"), "a Tseitin clause of a Boolean connective or ite"),
        ("log cnf", None, ("log", "cnf"), "a clause of the input's CNF conversion"),
        ("log array", None, ("log", "array"), "an array axiom: read over write, extensionality"),
    ]),
]
ROWS = [dict(key=key, kind=kind, hint=hint, description=description, group=group)
        for group, rows in GROUPS for key, kind, hint, description in rows]
ROUTES = ("scripts", "verified")

STATUS_ORDER = ("ACCEPT", "PARTIAL", "FAIL", "UNSUPPORTED", "NO FIXTURE", "UNSOUND")


class Unsupported(Exception):
    """A step the exporter or reconstructor does not handle (quantifiers, ~, ...)."""


def _is_proof(expr):
    return z3.is_app(expr) and expr.sort().name() == "Proof"


def _premises(step):
    return [child for child in proof_certificate._proof_arguments(step)[:-1]]


def _conclusion(step):
    return step.children()[-1]


def row_of(step):
    """The row key of a proof step, or a description of an unlisted one."""
    decl = step.decl()
    kind = decl.kind()
    if kind == z3.Z3_OP_PR_TH_LEMMA:
        parameters = tuple(str(value) for value in decl.params()[:2])
        for row in ROWS:
            if row["kind"] == kind and row["hint"] == parameters:
                return row["key"]
        return "th-lemma " + " ".join(parameters)
    for row in ROWS:
        if row["kind"] == kind:
            return row["key"]
    return str(decl.name())


def solve(body):
    """The steps of the legacy core's proof of PRELUDE + body (a fixture), by row."""
    context = z3.Context(proof=True)
    solver = z3.Solver(ctx=context)
    solver.set("combined_solver.ignore_solver1", True)  # the smt core, as export_certificate
    solver.add(z3.parse_smt2_string(PRELUDE + body, ctx=context))
    if solver.check() != z3.unsat:
        raise ValueError("the fixture is not unsatisfiable")
    steps, seen, pending = {}, set(), [solver.proof()]
    while pending:
        step = pending.pop()
        if step.get_id() in seen:
            continue
        seen.add(step.get_id())
        steps.setdefault(row_of(step), []).append(step)
        pending.extend(child for child in _premises(step) if _is_proof(child))
    return context, steps


def _subproof(step):
    """The steps of a lemma's subproof, children first."""
    order, seen = [], set()

    def visit(node):
        if node.get_id() in seen:
            return
        seen.add(node.get_id())
        for child in _premises(node):
            visit(child)
        order.append(node)
    visit(step)
    return order


def _declarations(formulas):
    sorts, decls, seen = {}, {}, set()
    pending = list(formulas)
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen:
            continue
        seen.add(expr.get_id())
        if z3.is_quantifier(expr):
            pending.append(expr.body())
            continue
        if not z3.is_app(expr):
            continue
        decl = expr.decl()
        if decl.kind() == z3.Z3_OP_UNINTERPRETED:
            decls[decl.name()] = decl
        for index in range(decl.arity()):
            sort = decl.domain(index)
            if sort.kind() == z3.Z3_UNINTERPRETED_SORT:
                sorts[sort.name()] = sort
        pending.extend(expr.children())
    return ["(declare-sort %s 0)" % name for name in sorted(sorts)] + \
           [decls[name].sexpr() for name in sorted(decls)]


def _require_first_order(formulas):
    """Reject formulas the checker cannot state yet, with a reason a reader understands."""
    pending, seen = list(formulas), set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen:
            continue
        seen.add(expr.get_id())
        if z3.is_quantifier(expr) or z3.is_var(expr):
            raise Unsupported("quantified formulas: the Lean checker states quantifier-free formulas only")
        if z3.is_app(expr) and expr.decl().kind() == z3.Z3_OP_OEQ:
            raise Unsupported("equisatisfiability (~): the Lean checker states equivalences only")
        if z3.is_app(expr):
            pending.extend(expr.children())


def _complement(literal):
    return literal.arg(0) if z3.is_not(literal) else z3.Not(literal)


def _parameters(step, integer):
    """The declaration parameters the exporter gives a step (_encode_proof)."""
    decl = step.decl()
    arguments = proof_certificate._proof_arguments(step)
    if decl.kind() != z3.Z3_OP_PR_TH_LEMMA:
        if decl.params():
            raise Unsupported("native declaration parameters: %s" % decl.name())
        return []
    parameters = proof_certificate._th_lemma_parameters(decl, len(arguments) - 1, arguments[-1], integer=integer)
    if integer and parameters[0] in ("farkas", "bound") and len(parameters) > 1:
        coefficients = [Fraction(value) for value in parameters[1:]]
        if not proof_certificate._integer_coefficients_certify(step, parameters[0], coefficients):
            parameters = parameters[:1]  # Lean alone proves this one, as in the exporter
    return parameters


def _readable(formula, limit=240):
    """A formula in Z3's infix notation, on one line: Or(Not(x <= 3), y >= 2)."""
    text = " ".join(str(formula).split())
    return text if len(text) <= limit else text[:limit - 3] + "..."


def _readable_smt(texts, declarations):
    """SMT-LIB formulas (strings) in Z3's infix notation; the SMT-LIB text if they do not parse."""
    context = z3.Context()
    readable = []
    for text in texts:
        try:
            readable.append(_readable(z3.parse_smt2_string(declarations + "(assert %s)" % text, ctx=context)[0]))
        except z3.Z3Exception:
            readable.append(text if len(text) <= 240 else text[:237] + "...")
    return readable


def _explain_step(step, keep):
    """What the unit test of a legacy proof step claims, why, and what it is given."""
    decl = step.decl()
    name = str(decl.name())
    hint = " ".join(str(value) for value in decl.params()[:2]) if decl.kind() == z3.Z3_OP_PR_TH_LEMMA else ""
    why = "Z3 rule %s%s" % (name, " " + hint if hint else "")
    key = row_of(step)
    described = [row["description"] for row in ROWS if row["key"] == key]
    if described:
        why += ": " + described[0]
    given = [_readable(_conclusion(node)) for node in _premises(step)]
    if keep:
        given = ["its subproof, whose hypotheses the lemma discharges"]
    return dict(claim=_readable(_conclusion(step)), why=why, given=given)


def _flat(formula):
    """The literals of a disjunction as Z3 prints it: nested disjunctions are flattened."""
    if not z3.is_or(formula):
        return [formula]
    return [literal for argument in formula.children() for literal in _flat(argument)]


def isolate(step, keep_subproof=False, mutant=False):
    """(source, certificate) of the unit test of one step (see the module docstring).
    With mutant, the step claims the negation of its conclusion, or drops its last premise
    when it concludes false."""
    inner = _subproof(step) if keep_subproof else [step]
    inside = {node.get_id() for node in inner}
    conclusion = _conclusion(step)
    premises = _premises(step)
    if not z3.is_bool(conclusion) or any(not z3.is_bool(_conclusion(node)) for node in premises):
        raise Unsupported("a conclusion is not a formula (%s)" % conclusion.sort())
    _require_first_order([_conclusion(node) for node in premises + inner])
    if mutant:
        if z3.is_false(conclusion):
            if keep_subproof or not premises:
                raise Unsupported("no mutant for a refutation without premises")
            premises = premises[:-1]
        else:
            conclusion = z3.Not(conclusion)

    def children(node):
        return premises if node.eq(step) else _premises(node)

    def claimed(node):
        return conclusion if node.eq(step) else _conclusion(node)

    cut, cut_ids = [], set()  # steps outside the unit: their conclusions are assumed
    for node in inner:
        for child in children(node):
            if child.get_id() not in inside and child.get_id() not in cut_ids:
                cut_ids.add(child.get_id())
                cut.append(child)
    # An asserted step's source assertion is the original conclusion, also in a mutant.
    assumed = [_conclusion(node) for node in cut] + \
              [_conclusion(node) for node in inner if node.decl().kind() == z3.Z3_OP_PR_ASSERTED]
    # The negation of the claimed clause, one unit per literal.
    # Z3 prints a nested disjunction (or (or a b) c) flat, so the clause the certificate states has
    # the literals a, b, c: one unit each.
    literals = [] if z3.is_false(conclusion) else _flat(conclusion)
    claim = [_complement(literal) for literal in literals]
    formulas = assumed + claim
    lines = _declarations(formulas + [claimed(node) for node in inner])
    source = "\n".join(lines + ["(assert %s)" % formula.sexpr() for formula in formulas] + ["(check-sat)"]) + "\n"
    context = z3.Context()
    try:
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
    except proof_certificate.ProofExportError as error:
        raise Unsupported(str(error))
    except z3.Z3Exception as error:
        raise Unsupported("not expressible in SMT-LIB: %s" % error)
    if len(assertions) != len(formulas):
        raise Unsupported("the source does not keep its assertions apart")
    integer = fragment in proof_certificate._INTEGER_FRAGMENTS
    # Every conclusion goes through the same SMT-LIB text as the source, so that a term
    # such as the numeral -1, printed (- 1), is the same node in the source and in the steps.
    parsed = z3.parse_smt2_string("\n".join(lines + ["(assert %s)" % claimed(node).sexpr() for node in inner]),
                                  ctx=context)
    if len(parsed) != len(inner):
        raise Unsupported("the conclusions do not keep apart")
    stated = {node.get_id(): formula for node, formula in zip(inner, parsed)}
    builder = proof_certificate.DagBuilder()
    asserted = builder.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
    encoded = [builder.expression(assertion) for assertion in assertions]
    nodes = {node.get_id(): builder.node(asserted, [expression]) for node, expression in zip(cut, encoded)}
    for node in inner:
        decl = node.decl()
        rule = builder.rule(decl.kind(), str(decl.name()), len(children(node)), _parameters(node, integer))
        nodes[node.get_id()] = builder.node(rule, [nodes[child.get_id()] for child in children(node)]
                                            + [builder.expression(stated[node.get_id()])])
    root = nodes[step.get_id()]
    if claim:
        units = [builder.node(asserted, [expression]) for expression in encoded[len(assumed):]]
        false = builder.expression(z3.BoolVal(False, ctx=context))
        root = builder.node(builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 1 + len(units)),
                            [root] + units + [false])
    return source, builder.certificate(source, fragment, encoded, root)


def _follows(source):
    """Whether the assertions of a unit test's source are unsatisfiable, so its claim holds."""
    solver = z3.Solver(ctx=z3.Context())
    solver.from_string(source)
    solver.set("timeout", 10000)
    return solver.check() == z3.unsat


def check(job):
    """Check one unit test on one route; runs in a worker process. A job is
    ("proof", source, certificate, mutant) for a step of the legacy proof object, or
    ("log-scripts" | "log-verified", source, clause log, mutant) for a clause-log step."""
    route, source, payload, mutant = job
    start = time.perf_counter()

    def refused(by, error, unsupported=False):
        return dict(outcome="UNSUPPORTED" if unsupported and not mutant else "REJECTED", by=by,
                    detail=str(error)[:300], ms=round(1000 * (time.perf_counter() - start), 1))

    if route == "log-verified":
        return _check_verified(source, payload, mutant, start, refused)
    certificate = payload
    if route == "log-scripts":
        context = z3.Context()
        try:
            assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
            import proof_clause_log
            certificate = proof_clause_log.build_certificate(source, fragment, assertions, payload, context, TIMEOUT)
        except (proof_certificate.ProofExportError, z3.Z3Exception) as error:
            message = str(error)
            return refused("exporter", error, "unsupported" in message or "not supported" in message)
    try:
        text = proof_to_lean.reconstruct(source, certificate)
    except proof_to_lean.ReconstructionError as error:
        message = str(error)
        return refused("reconstructor", error, "unsupported" in message or "not supported" in message)
    with tempfile.TemporaryDirectory() as directory:
        paths = proof_to_lean.write_modules(text, Path(directory) / "unit.lean")
        result = lean_test_support.run_check_lean(paths, TIMEOUT)
    ms = round(1000 * (time.perf_counter() - start), 1)
    if "Lean checks passed." in result.stdout:
        return dict(outcome="ACCEPTED", by="lean", ms=ms)
    # Without the temporary directory, so that the recorded results do not change from run to run.
    output = (result.stdout + result.stderr).replace(str(Path(directory).resolve()) + "/", "") \
        .replace(directory + "/", "")
    errors = [line for line in output.splitlines() if "error" in line]
    return dict(outcome="REJECTED", by="lean", detail=("\n".join(errors[:3]) or output[-300:])[:300], ms=ms)


def _check_verified(source, log, mutant, start, refused):
    """The verified route: z3cert.py (untrusted) normalizes the clause log, z3check checks it."""
    if str(CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(CHECKER_DIR))
    import z3cert
    try:
        text, stats, done = z3cert.certificate(source, log)
    except (ValueError, KeyError, z3.Z3Exception) as error:
        return refused("normalizer", error, "unsupported" in str(error))
    if not done or stats.get("x"):
        return refused("normalizer", "the normalizer could not justify every step (%s)" % stats)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "unit.cert"
        path.write_text(text, encoding="utf-8")
        try:
            result = subprocess.run([str(Z3CHECK), str(path)], capture_output=True, text=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return refused("z3check", "z3check did not finish within %d s" % TIMEOUT)
    ms = round(1000 * (time.perf_counter() - start), 1)
    output = result.stdout.strip().splitlines()
    summary = output[0] if output else result.stderr.strip()[:300]
    if result.returncode == 0 and summary.startswith("empty clause derived") and " failed 0," in summary \
            and summary.endswith("obligations 0"):
        return dict(outcome="ACCEPTED", by="z3check", ms=ms)
    return dict(outcome="REJECTED", by="z3check", detail=summary[:300], ms=ms)


# ---------------------------------------------------------------- clause-log steps

def _clause_log(body):
    """The parsed sat.smt clause log of PRELUDE + body, and its define-const table."""
    import proof_clause_log
    source = PRELUDE + body + "\n(check-sat)\n"
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    text = proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), commands, 60, 4096)
    entries = proof_clause_log._sexpressions(text)
    definitions = {entry[1]: entry[3] for entry in entries if entry[0] == "define-const"}
    return source, entries, definitions


# ---------------------------------------------------------------- classes of steps
#
# A rule is split into classes by the shape of its steps, so that the figure has one point per
# class: what a rewrite rewrites, which gate a Tseitin clause belongs to, over which arithmetic a
# theory lemma reasons, and so on. The class is computed from the step itself.

_CONNECTIVES = {z3.Z3_OP_AND: "and", z3.Z3_OP_OR: "or", z3.Z3_OP_NOT: "not", z3.Z3_OP_IMPLIES: "=>",
                z3.Z3_OP_XOR: "xor", z3.Z3_OP_ITE: "ite", z3.Z3_OP_IFF: "iff", z3.Z3_OP_DISTINCT: "distinct"}


def _sort_name(expr):
    sort = expr.sort()
    if sort.kind() == z3.Z3_BOOL_SORT:
        return "Bool"
    if sort.kind() == z3.Z3_INT_SORT:
        return "Int"
    if sort.kind() == z3.Z3_REAL_SORT:
        return "Real"
    if sort.kind() == z3.Z3_ARRAY_SORT:
        return "Array"
    return "uninterpreted"


def _head(expr):
    """A short name of the operator at the top of a term."""
    if z3.is_quantifier(expr):
        return "forall" if expr.is_forall() else ("exists" if expr.is_exists() else "lambda")
    if not z3.is_app(expr):
        return "variable"
    decl = expr.decl()
    if decl.kind() == z3.Z3_OP_UNINTERPRETED:
        return "constant" if expr.num_args() == 0 else "function"
    if z3.is_int_value(expr) or z3.is_rational_value(expr):
        return "numeral"
    if z3.is_true(expr) or z3.is_false(expr):
        return "true/false"
    if decl.kind() == z3.Z3_OP_EQ and z3.is_bool(expr.arg(0)):
        return "iff"
    if decl.kind() == z3.Z3_OP_ITE:
        return "ite"
    return str(decl.name())


def _atoms_sorts(formula):
    """The sorts of the arithmetic terms a formula compares (Int, Real), as one name."""
    sorts, pending, seen = set(), [formula], set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        if z3.is_arith(expr):
            sorts.add(_sort_name(expr))
            continue
        pending.extend(expr.children())
    return "/".join(sorted(sorts)) or "Bool"


def _literals(clause):
    return list(clause.children()) if z3.is_or(clause) else ([] if z3.is_false(clause) else [clause])


def _size(count):
    return "unit" if count == 1 else ("binary" if count == 2 else ("ternary" if count == 3 else "wide"))


def classify(step):
    """The class of a step of the legacy proof object, within its rule."""
    kind = step.decl().kind()
    conclusion = _conclusion(step)
    premises = _premises(step)
    if kind in (z3.Z3_OP_PR_REWRITE, z3.Z3_OP_PR_REWRITE_STAR, z3.Z3_OP_PR_MONOTONICITY,
                z3.Z3_OP_PR_COMMUTATIVITY, z3.Z3_OP_PR_DISTRIBUTIVITY, z3.Z3_OP_PR_NNF_POS,
                z3.Z3_OP_PR_NNF_NEG, z3.Z3_OP_PR_QUANT_INTRO):
        side = conclusion.arg(0) if z3.is_app(conclusion) and conclusion.num_args() == 2 else conclusion
        if z3.is_not(side) and kind == z3.Z3_OP_PR_NNF_NEG:
            side = side.arg(0)
        head = _head(side)
        if head in ("=", "<=", ">=", "<", ">", "+", "*", "-", "ite", "distinct", "constant", "function"):
            return "%s over %s" % (head, _atoms_sorts(side) if head not in ("constant", "function")
                                   else _sort_name(side))
        return head
    if kind in (z3.Z3_OP_PR_REFLEXIVITY, z3.Z3_OP_PR_SYMMETRY, z3.Z3_OP_PR_TRANSITIVITY,
                z3.Z3_OP_PR_TRANSITIVITY_STAR):
        relation = conclusion.arg(0) if z3.is_not(conclusion) else conclusion
        sort = _sort_name(relation.arg(0)) if z3.is_app(relation) and relation.num_args() == 2 else "?"
        negated = " (disequality)" if z3.is_not(conclusion) else ""
        return ("equivalence" if sort == "Bool" else "equality over " + sort) + negated
    if kind == z3.Z3_OP_PR_DEF_AXIOM:
        for literal in _literals(conclusion):
            atom = literal.arg(0) if z3.is_not(literal) else literal
            if z3.is_app(atom) and (atom.decl().kind() in _CONNECTIVES or _head(atom) == "iff"):
                return "%s gate, %s" % (_head(atom), "negative" if z3.is_not(literal) else "positive")
        return "other"
    if kind == z3.Z3_OP_PR_TH_LEMMA:
        literals = _literals(conclusion)
        return "%s, %s" % (_atoms_sorts(conclusion), _size(len(literals)) if literals else "empty")
    if kind == z3.Z3_OP_PR_MODUS_PONENS or kind == z3.Z3_OP_PR_MODUS_PONENS_OEQ:
        via = str(premises[-1].decl().name()) if premises else "?"
        return "via " + via
    if kind == z3.Z3_OP_PR_UNIT_RESOLUTION:
        units = len(premises) - 1
        target = "to false" if z3.is_false(conclusion) else "to a clause"
        return "%d unit%s, %s" % (units, "" if units == 1 else "s", target) if units < 4 else "4+ units, " + target
    if kind in (z3.Z3_OP_PR_AND_ELIM, z3.Z3_OP_PR_NOT_OR_ELIM, z3.Z3_OP_PR_ASSERTED, z3.Z3_OP_PR_IFF_TRUE,
                z3.Z3_OP_PR_IFF_FALSE):
        atom = conclusion.arg(0) if z3.is_not(conclusion) else conclusion
        head = _head(atom)
        return head if head in _CONNECTIVES.values() or head in ("iff", "forall", "exists") else \
            "atom over " + _atoms_sorts(atom)
    if kind == z3.Z3_OP_PR_LEMMA:
        hypotheses = sum(node.decl().kind() == z3.Z3_OP_PR_HYPOTHESIS for node in _subproof(step))
        return "%d hypothes%s" % (hypotheses, "is" if hypotheses == 1 else "es") if hypotheses < 3 else "3+ hypotheses"
    if kind in (z3.Z3_OP_PR_SKOLEMIZE, z3.Z3_OP_PR_QUANT_INST, z3.Z3_OP_PR_ELIM_UNUSED_VARS, z3.Z3_OP_PR_DER):
        quantified = conclusion
        while z3.is_app(quantified) and quantified.num_args() > 0 and not z3.is_quantifier(quantified):
            quantified = quantified.arg(0)
        return "%s, %d variable%s" % (_head(quantified), quantified.num_vars(),
                                      "" if quantified.num_vars() == 1 else "s") if z3.is_quantifier(quantified) \
            else "other"
    return "all"


def classify_log(entry, definitions, sorts):
    """The class of a clause-log entry, within its row."""
    literals = entry[1:] if entry[0] == "assume" else entry[1:-1]

    def expand(expr):
        if isinstance(expr, str):
            return expand(definitions[expr]) if expr in definitions else expr
        return [expand(item) for item in expr]

    expanded = [expand(literal) for literal in literals]
    names = set()
    for literal in expanded:
        _names(literal, names)
    arithmetic = sorted({sorts[name] for name in names if sorts.get(name) in ("Int", "Real")})
    theory = "/".join(arithmetic) if arithmetic else "Bool"
    functions = any(sorts.get(name) == "function" for name in names)
    key = _log_row(entry, definitions)
    if key == "log tseitin":
        for literal in expanded:
            atom = literal[1] if isinstance(literal, list) and literal[0] == "not" else literal
            if isinstance(atom, list) and atom[0] in ("and", "or", "ite", "xor", "=>", "=", "distinct"):
                return "%s gate" % atom[0]
        return "other"
    if key == "log euf":
        return "with applications" if functions else "equalities"
    return "%s, %s%s" % (theory, _size(len(literals)), ", with applications" if functions else "")


def _log_row(entry, definitions):
    if entry[0] == "assume":
        return "log assume"
    justification = entry[-1] if len(entry) > 1 else None
    if justification == "rup":
        return "log rup"
    term = definitions.get(justification, justification)
    return "log " + (term[0] if isinstance(term, list) else str(term))


def _sexpr_text(expr):
    return expr if isinstance(expr, str) else "(" + " ".join(_sexpr_text(item) for item in expr) + ")"


def _negate(literal):
    return literal[1] if isinstance(literal, list) and len(literal) == 2 and literal[0] == "not" else ["not", literal]


def _names(expr, out):
    if isinstance(expr, str):
        out.add(expr)
    else:
        for item in expr:
            _names(item, out)
    return out


def _is_literal(argument, definitions, entries):
    """Whether an argument of a hint is a Boolean literal (not a coefficient)."""
    if isinstance(argument, list):
        return argument[0] == "not" or argument[0] in ("<=", ">=", "<", ">", "=", "or", "and")
    for entry in entries:
        if entry[0] == "define-const" and entry[1] == argument:
            return entry[2] == "Bool"
        if entry[0] in ("declare-fun", "declare-const") and entry[1] == argument:
            return entry[-1] == "Bool"
    return False


def _propagates_to_conflict(clauses, units):
    """Whether unit propagation over clauses (lists of literal texts) from units reaches a conflict."""
    def complement(text):
        return text[5:-1] if text.startswith("(not ") and text.endswith(")") else "(not %s)" % text
    true = set(units)
    if any(complement(literal) in true for literal in true):
        return True
    changed = True
    while changed:
        changed = False
        for clause in clauses:
            open_literals = [literal for literal in clause if complement(literal) not in true]
            if any(literal in true for literal in open_literals):
                continue
            if not open_literals:
                return True
            if len(open_literals) == 1:
                true.add(open_literals[0])
                changed = True
    return False


def isolate_log(source, entries, definitions, index, mutant=False):
    """(source, clause log) of the unit test of one clause-log step. The step keeps its own
    justification; the input asserts the complements of its literals, which the log assumes;
    a rup step also assumes the earlier clauses; the log ends with the empty clause by rup."""
    step = list(entries[index])
    kind = step[0]
    literals = step[1:] if kind == "assume" else step[1:-1]
    if mutant:
        if not literals:
            raise Unsupported("no mutant for the empty clause")
        literals = [_negate(literals[0])] + literals[1:]
        step = [kind] + literals + ([] if kind == "assume" else [step[-1]])
    def expand(expr):
        if isinstance(expr, str):
            return expand(definitions[expr]) if expr in definitions else expr
        return [expand(item) for item in expr]

    original = entries[index][1:] if kind == "assume" else entries[index][1:-1]
    premises = []
    if kind == "infer" and step[-1] == "rup":
        clauses = {}
        for entry in entries[:index]:
            if entry[0] in ("assume", "infer"):
                clause = entry[1:] if entry[0] == "assume" else entry[1:-1]
                clauses[_sexpr_text(clause)] = clause
            elif entry[0] == "del":
                clauses.pop(_sexpr_text(entry[1:]), None)
        # The fewest earlier clauses from which the original clause still follows by unit
        # propagation: the inputs come first in the log and refute each other, so all of them
        # would imply any clause, and no mutant could be wrong.
        premises = [clause for clause in clauses.values() if clause]
        target = [_sexpr_text(expand(_negate(literal))) for literal in original]
        for clause in list(premises):
            rest = [other for other in premises if other is not clause]
            if _propagates_to_conflict([[_sexpr_text(expand(l)) for l in c] for c in rest], target):
                premises = rest
    elif kind == "infer":
        # A theory lemma's hint may rest on literals that are true at level 0, which the log
        # leaves out of the clause: they are assumed as unit clauses.
        hint = definitions.get(step[-1], step[-1])
        clause_premises = {_sexpr_text(expand(_negate(literal))) for literal in original}
        for argument in (hint[1:] if isinstance(hint, list) else []):
            if _is_literal(argument, definitions, entries) and \
                    _sexpr_text(expand(argument)) not in clause_premises:
                premises.append([argument])
                clause_premises.add(_sexpr_text(expand(argument)))
    claims = [_negate(literal) for literal in literals]
    needed, pending = {"rup"}, [step, premises, claims]
    while pending:
        for name in _names(pending.pop(), set()):
            if name not in needed:
                needed.add(name)
                if name in definitions:
                    pending.append(definitions[name])
    header = [entry for entry in entries[:index] if entry[0] in ("declare-sort", "define-sort")
              or (entry[0] in ("declare-fun", "declare-const", "define-const") and entry[1] in needed)]

    def formula(clause):
        return expand(clause[0]) if len(clause) == 1 else ["or"] + [expand(literal) for literal in clause]

    if kind == "assume":
        # The one assertion of the fixture that implies the clause justifies it; all of them
        # together would be unsatisfiable and justify anything.
        context = z3.Context()
        assertions = z3.parse_smt2_string(source, ctx=context)
        declarations = PRELUDE
        negation = z3.parse_smt2_string(declarations + "".join(
            "(assert %s)" % _sexpr_text(expand(claim)) for claim in [_negate(l) for l in entries[index][1:]]),
            ctx=context)
        justifying = None
        for assertion in assertions:
            solver = z3.Solver(ctx=context)
            solver.set("timeout", 10000)
            solver.add(assertion, *negation)
            if solver.check() == z3.unsat:
                justifying = assertion
                break
        if justifying is None:
            raise Unsupported("no single assertion implies the input clause")
        stated = [declarations, "(assert %s)" % justifying.sexpr()]
    else:
        stated = [_sexpr_text(entry) for entry in header if entry[0] in ("declare-sort", "define-sort")
                  or (entry[0] in ("declare-fun", "declare-const") and entry[-1] != "Proof")]
        stated += ["(assert %s)" % _sexpr_text(formula(clause)) for clause in premises]
    stated += ["(assert %s)" % _sexpr_text(expand(claim)) for claim in claims]
    log = [_sexpr_text(entry) for entry in header]
    log += ["(assume %s)" % " ".join(_sexpr_text(literal) for literal in clause) for clause in premises]
    if kind == "assume":
        log.append(_sexpr_text(step))
        log += ["(assume %s)" % _sexpr_text(claim) for claim in claims]
    else:
        log += ["(assume %s)" % _sexpr_text(claim) for claim in claims]
        log.append(_sexpr_text(step))
    log.append("(infer rup)")
    declarations = "".join(_sexpr_text(entry) for entry in header if entry[0] in ("declare-sort", "define-sort")
                           or (entry[0] in ("declare-fun", "declare-const") and entry[-1] != "Proof"))
    clause = [_sexpr_text(expand(literal)) for literal in original]
    claim = _readable_smt([clause[0] if len(clause) == 1 else "(or %s)" % " ".join(clause)], declarations)[0] \
        if clause else "false"
    if kind == "assume":
        why = "an input clause of Z3's CNF; the test derives it from one assertion of the fixture"
        given = [_readable(justifying)]
    elif step[-1] == "rup":
        why = "rup: the clause follows by unit propagation from earlier clauses of the log"
        given = _readable_smt([_sexpr_text(formula(clause)) for clause in premises], declarations)
    else:
        hint = expand(definitions.get(step[-1], step[-1]))
        words = {"farkas": "a Farkas combination of the clause's negated literals is a contradiction",
                 "bound": "a bound implied by other bounds", "implied-eq": "an equality implied by arithmetic",
                 "euf": "congruence closure", "tseitin": "a Tseitin clause of a connective",
                 "cut": "an integer cut", "arith": "an arithmetic lemma"}
        head = hint[0] if isinstance(hint, list) and hint else str(hint)
        why = "theory lemma, hint %s%s; the hint term is %s" % (
            head, ": " + words[head] if head in words else "", _sexpr_text(hint)[:200])
        given = _readable_smt([_sexpr_text(formula(clause)) for clause in premises], declarations)
    explanation = dict(claim=claim, why=why, given=given)
    return "\n".join(stated + ["(check-sat)"]) + "\n", "\n".join(log) + "\n", explanation


def collect_logs():
    """The clause logs of the quantifier-free fixtures: {fixture: (source, entries, definitions,
    {row: [entry indexes]})}, and the entry kinds no row lists."""
    logs, unlisted = OrderedDict(), Counter()
    keys = {row["key"] for row in ROWS}
    for name, body in FIXTURES.items():
        if "forall" in body or "exists" in body:
            continue  # the clause log does not record quantifier reasoning
        try:
            source, entries, definitions = _clause_log(body)
        except Exception:  # noqa: BLE001 -- a fixture the clause log does not support adds no rows
            continue
        sorts = {}
        for entry in entries:
            if entry[0] in ("declare-fun", "declare-const"):
                arity = entry[2] if entry[0] == "declare-fun" else []
                sorts[entry[1]] = "function" if arity else entry[-1]
        by_row = {}
        for index, entry in enumerate(entries):
            literals = entry[1:] if entry[0] == "assume" else entry[1:-1]
            degenerate = any(literal in ("true", "false", ["not", "true"], ["not", "false"]) for literal in literals)
            if entry[0] in ("assume", "infer") and literals and not degenerate:
                key = _log_row(entry, definitions)
                by_row.setdefault(key, []).append((classify_log(entry, definitions, sorts), index))
                if key not in keys:
                    unlisted[key] += 1
        logs[name] = (source, entries, definitions, by_row)
    return logs, unlisted


def plan_logs(logs, rows):
    """The unit tests of the clause-log rows, on both routes."""
    jobs = []
    for row in rows:
        candidates = []
        for fixture, (source, entries, definitions, by_row) in logs.items():
            for kind, index in by_row.get(row["key"], []):
                candidates.append((kind, fixture, index, len(_sexpr_text(entries[index]))))
        chosen = _choose(candidates)
        for number, (kind, fixture, index) in enumerate(chosen):
            source, entries, definitions, _ = logs[fixture]
            explained = None
            for mutant in (False, True):
                try:
                    unit_source, unit_log, explanation = isolate_log(source, entries, definitions, index, mutant)
                    if not mutant:
                        explained = explanation
                    skip = "the mutated claim still follows" if mutant and _follows(unit_source) else None
                    failure = None
                except (Unsupported, z3.Z3Exception, KeyError) as error:
                    skip, failure = None, dict(outcome="UNSUPPORTED", by="exporter", detail=str(error)[:300])
                for route in ROUTES:
                    entry = dict(row=row["key"], index=number, fixture=fixture, route=route, mutant=mutant,
                                 conclusion=_sexpr_text(entries[index])[:400], kind=kind, explanation=explained)
                    if failure:
                        entry["result"] = failure
                    elif skip:
                        entry["skip"] = skip
                    else:
                        entry["job"] = ("log-" + route, unit_source, unit_log, mutant)
                    jobs.append(entry)
    return jobs


def _choose(candidates):
    """Up to INSTANCES (class, fixture, step) per class: the smallest steps, from different
    fixtures where possible, without repeating a step. candidates: (class, fixture, step, size)."""
    by_class = OrderedDict()
    for kind, fixture, step, size in sorted(candidates, key=lambda item: (item[0], item[3])):
        by_class.setdefault(kind, []).append((fixture, step, size))
    chosen = []
    for kind, members in by_class.items():
        used, seen = Counter(), set()
        picked = []
        while members and len(picked) < INSTANCES:
            members.sort(key=lambda item: (used[item[0]], item[2]))
            fixture, step, size = members.pop(0)
            text = step.sexpr() if hasattr(step, "sexpr") else (fixture, step)
            if text in seen:
                continue
            seen.add(text)
            used[fixture] += 1
            picked.append((kind, fixture, step))
        chosen += picked
    return chosen


def _instances(steps_by_fixture, row):
    """The steps of a row to test: up to INSTANCES per class (classify)."""
    key = row["key"]
    keep = row["kind"] in (z3.Z3_OP_PR_LEMMA, z3.Z3_OP_PR_HYPOTHESIS)
    if row["kind"] == z3.Z3_OP_PR_HYPOTHESIS:
        key = "lemma"  # a hypothesis is checked inside the lemma that discharges it
    candidates = []
    for fixture, (context, steps) in steps_by_fixture.items():
        found = steps.get(key, [])
        if row["kind"] == z3.Z3_OP_PR_HYPOTHESIS:
            found = [step for step in found
                     if any(node.decl().kind() == z3.Z3_OP_PR_HYPOTHESIS for node in _subproof(step))]
        for step in found:
            candidates.append((classify(step), fixture, step, len(_conclusion(step).sexpr())))
    return [(kind, fixture, step, keep) for kind, fixture, step in _choose(candidates)]


def collect():
    """Solve every fixture; return its steps by row, and the rules no row lists."""
    steps_by_fixture, unlisted = OrderedDict(), Counter()
    keys = {row["key"] for row in ROWS}
    for name, body in FIXTURES.items():
        steps_by_fixture[name] = solve(body)
        for key, steps in steps_by_fixture[name][1].items():
            if key not in keys:
                unlisted[key] += len(steps)
    return steps_by_fixture, unlisted


def plan(steps_by_fixture, rows):
    """The unit tests of the rows: (row key, index, fixture, kind, job or failure)."""
    jobs = []
    for row in rows:
        for index, (kind, fixture, step, keep) in enumerate(_instances(steps_by_fixture, row)):
            for mutant in (False, True):
                entry = dict(row=row["key"], index=index, fixture=fixture, route="scripts",
                             conclusion=_conclusion(step).sexpr()[:400], mutant=mutant, kind=kind,
                             explanation=_explain_step(step, keep))
                try:
                    source, certificate = isolate(step, keep, mutant)
                    if mutant and _follows(source):
                        entry["skip"] = "the mutated claim still follows"
                    else:
                        entry["job"] = ("proof", source, certificate, mutant)
                except Unsupported as error:
                    entry["result"] = dict(outcome="UNSUPPORTED", by="exporter", detail=str(error)[:300])
                except z3.Z3Exception as error:
                    entry["result"] = dict(outcome="UNSUPPORTED", by="exporter", detail=str(error)[:300])
                except proof_certificate.ProofExportError as error:
                    entry["result"] = dict(outcome="UNSUPPORTED" if not mutant else "REJECTED",
                                           by="exporter", detail=str(error)[:300])
                jobs.append(entry)
    return jobs


def _row_status(results):
    """The status of a rule on one route, from its unit tests' (outcome, mutant outcome) pairs."""
    if not results:
        return "NO FIXTURE"
    if any(mutant == "ACCEPTED" for _, mutant in results):
        return "UNSOUND"
    outcomes = [outcome for outcome, _ in results]
    if all(outcome == "ACCEPTED" for outcome in outcomes):
        return "ACCEPT"
    if "ACCEPTED" in outcomes:
        return "PARTIAL"
    if all(outcome == "UNSUPPORTED" for outcome in outcomes):
        return "UNSUPPORTED"
    return "FAIL"


def _route(item, route):
    """The result of one unit test on one route: the item itself for scripts, item["verified"]."""
    return item if route == "scripts" else item.get("verified")


def route_status(row, route):
    """The status of a rule on a route, or N/A for the verified route on legacy proof rules."""
    if route == "verified" and row["group"] != CLAUSE_GROUP:
        return "N/A"
    pairs = []
    for item in row["instances"]:
        result = _route(item, route) or {}
        pairs.append((result.get("outcome"), (result.get("mutant") or {}).get("outcome")))
    return _row_status(pairs)


def classes(row):
    """The classes of a rule's steps, each with its status on both routes."""
    by_kind = OrderedDict()
    for item in row["instances"]:
        by_kind.setdefault(item["kind"], []).append(item)
    return [dict(kind=kind, status=route_status(dict(row, instances=items), "scripts"),
                 verified=route_status(dict(row, instances=items), "verified"), tests=len(items))
            for kind, items in sorted(by_kind.items())]


def campaign(jobs=4, keys=None):
    """Check the unit tests of the rows (all, or those keyed by keys) on both routes; return the
    results and the rules no row lists."""
    rows = [row for row in ROWS if keys is None or row["key"] in keys]
    steps_by_fixture, unlisted = collect()
    logs, unlisted_log = collect_logs()
    unlisted.update(unlisted_log)
    entries = plan(steps_by_fixture, [row for row in rows if row["group"] != CLAUSE_GROUP])
    entries += plan_logs(logs, [row for row in rows if row["group"] == CLAUSE_GROUP])
    work = [entry for entry in entries if "job" in entry]
    # The first Lean check builds the Lean project; the workers then skip the build.
    first = next((entry for entry in work if entry["job"][0] == "proof"), None)
    if first:
        first["result"] = check(first["job"])
    os.environ["Z3_LEAN_SKIP_BUILD"] = "1"
    rest = [entry for entry in work if "result" not in entry]
    with ProcessPoolExecutor(max_workers=jobs) as workers:
        for entry, result in zip(rest, workers.map(check, [entry["job"] for entry in rest])):
            entry["result"] = result
    results = []
    for row in rows:
        instances = {}
        for entry in entries:
            if entry["row"] != row["key"]:
                continue
            item = instances.setdefault(entry["index"], dict(fixture=entry["fixture"], kind=entry["kind"],
                                                             conclusion=entry["conclusion"]))
            if entry.get("explanation") and "explanation" not in item:
                item["explanation"] = entry["explanation"]
            if entry["route"] == "verified":
                item = item.setdefault("verified", {})
            result = entry.get("result") or dict(outcome="SKIPPED", detail=entry.get("skip"))
            if entry["mutant"]:
                item["mutant"] = result
            else:
                item.update(result)
        instances = [instances[index] for index in sorted(instances)]
        result = dict(key=row["key"], group=row["group"], description=row["description"], instances=instances)
        result["status"] = route_status(result, "scripts")
        result["verified"] = route_status(result, "verified")
        result["classes"] = classes(result)
        results.append(result)
    return results, dict(unlisted)


def _revision():
    try:
        return subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def summarize(rows, route="scripts"):
    """Rules per status on a route (N/A rules are left out)."""
    counts = Counter(row["status"] if route == "scripts" else row.get("verified", "N/A") for row in rows)
    return {status: counts.get(status, 0) for status in STATUS_ORDER}


# ---------------------------------------------------------------- report

# The colors of ArenaCertified.md's figure, so that the two reports read alike.
_BACKGROUND, _TEXT, _MUTED, _RING = "#111827", "#e5e7eb", "#94a3b8", "#64748b"
_CORE = {"ACCEPT": "#34d399", "PARTIAL": "#fb923c", "FAIL": "#f87171", "UNSOUND": "#f87171",
         "UNSUPPORTED": "#c084fc", "NO FIXTURE": None, "N/A": "#374151"}
_SATELLITE = {"ACCEPTED": "#34d399", "REJECTED": "#f87171", "UNSUPPORTED": "#c084fc"}
_ROUTE_NAMES = {"scripts": "scripts (proof_to_lean.py + Lean kernel)",
                "verified": "verified checker (z3check)"}


def _label(key):
    if key == "th-lemma arith":
        return "no hint"
    for prefix in ("th-lemma arith ", "log "):
        if key.startswith(prefix):
            return key[len(prefix):]
    return key


def _tooltip(row, kind=None):
    """The hover text of a class of a rule's steps (all of the rule's steps without kind):
    what the rule proves and, per route, the unit tests and mutants."""
    items = [item for item in row["instances"] if kind is None or item.get("kind") == kind]
    statuses = {"scripts": route_status(dict(row, instances=items), "scripts"),
                "verified": route_status(dict(row, instances=items), "verified")}
    lines = ["%s%s: %s" % (row["key"], " / " + kind if kind else "", row["description"]),
             "Scripts: %s; verified checker: %s" % (statuses["scripts"], statuses["verified"])]
    for item in items:
        claim = (item.get("explanation") or {}).get("claim") or item["conclusion"]
        lines.append("- %s: %s" % (item["fixture"], claim[:140]))
        for route in ROUTES:
            result = _route(item, route)
            if not result:
                continue
            timing = " in %.0f ms" % result["ms"] if result.get("outcome") == "ACCEPTED" and "ms" in result else ""
            mutant = (result.get("mutant") or {}).get("outcome", "-")
            lines.append("  %s: %s%s; mutant %s" % (route, result.get("outcome", "-").lower(), timing, mutant.lower()))
            if result.get("outcome") != "ACCEPTED" and result.get("detail"):
                lines.append("    " + result["detail"][:150])
    if not items:
        lines.append("No fixture makes Z3 use this rule yet.")
    return "\n".join(lines)


def _sunflower(count, spacing):
    """Points of a sunflower (phyllotaxis) spiral, stretched into an ellipse: (dx, dy) per point."""
    angle = math.pi * (3 - math.sqrt(5))
    return [(1.6 * spacing * math.sqrt(k + 0.5) * math.cos(k * angle),
             spacing * math.sqrt(k + 0.5) * math.sin(k * angle)) for k in range(count)]


def _half(x, y, radius, side, fill):
    """The left (side -1) or right (side 1) half of a disk."""
    return ('<path d="M%.1f %.1fa%d %d 0 0 %d 0 %d Z" fill="%s"/>'
            % (x, y - radius, radius, radius, 0 if side < 0 else 1, 2 * radius, fill))


def _explanation_lines(item, route):
    """What a unit test claims, why, from what, and how the route checks it."""
    explanation = item.get("explanation")
    if not explanation:
        return ["Step: %s" % item["conclusion"][:300]]
    given = explanation["given"]
    lines = ["Claim: %s" % explanation["claim"], "Why: %s" % explanation["why"],
             "Given: %s" % ("; ".join(given) if given else "no premises (the claim is valid by itself)")]
    how = ("proof_to_lean.py writes the step as a Lean proof and Lean's kernel checks it"
           if route == "scripts" else "z3check, proved sound in Lean, checks the step")
    lines.append("Test: assert %sthe negation of the claim; %s, then derives false by unit propagation."
                 % ("the given facts and " if given else "", how))
    return lines


def _satellite(x, y, core, side, k, name, row, item, route, result):
    """A unit test beside its class's core, on the side of its route, with its own hover text."""
    theta = (math.pi if side < 0 else 0) + (k - 0.5) * 0.75 * (-side)
    sx, sy = x + (core + 3.5) * math.cos(theta), y + (core + 3.5) * math.sin(theta)
    outcome = result.get("outcome", "-")
    lines = ["Unit test %d of %s" % (k + 1, name), "Route: %s" % _ROUTE_NAMES[route], "Fixture: %s" % item["fixture"]]
    lines += _explanation_lines(item, route)
    lines.append("Outcome: %s%s" % (outcome.lower(), " in %.0f ms" % result["ms"]
                                    if outcome == "ACCEPTED" and "ms" in result else ""))
    mutant = result.get("mutant") or {}
    verdict = {"REJECTED": "rejected, as it must be", "ACCEPTED": "ACCEPTED: the route is unsound here",
               "SKIPPED": "not run: %s" % mutant.get("detail")}.get(mutant.get("outcome"), "none")
    lines.append("Mutant, %s: %s" % (
        "the claim with its first literal negated" if item.get("conclusion", "").startswith(("(infer", "(assume"))
        else "the step claims the negated conclusion (or, for a refutation, loses a premise)", verdict))
    if outcome != "ACCEPTED" and result.get("detail"):
        lines.append("Reason: " + result["detail"][:300])
    return ('<g data-rule="%s"><title>%s</title><circle cx="%.1f" cy="%.1f" r="4" fill="%s" fill-opacity="0"/>'
            '<circle cx="%.1f" cy="%.1f" r="2" fill="%s"/></g>'
            % (html.escape("%s, test %d, %s" % (name, k + 1, route)), html.escape("\n".join(lines)),
               sx, sy, _BACKGROUND, sx, sy, _SATELLITE.get(outcome, _RING)))


def _legend(y):
    """A drawn key: a sample point with its halves and unit tests labeled, then the colors."""
    x, core = 44, 13
    parts = [_half(x, y, core, -1, _CORE["ACCEPT"]), _half(x, y, core, 1, _CORE["PARTIAL"]),
             '<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="%s" stroke-width="1"/>'
             % (x, y - core, x, y + core, _BACKGROUND)]
    for side in (-1, 1):
        for k in range(2):
            theta = (math.pi if side < 0 else 0) + (k - 0.5) * 0.75 * (-side)
            color = _SATELLITE["ACCEPTED"] if side < 0 or k == 0 else _SATELLITE["REJECTED"]
            parts.append('<circle cx="%.1f" cy="%.1f" r="2.6" fill="%s"/>'
                         % (x + (core + 5) * math.cos(theta), y + (core + 5) * math.sin(theta), color))
    text = [("One point per class of a rule's steps (hover it). Left half: the scripts route, "
             "proof_to_lean.py writes a Lean proof and Lean's kernel checks it."),
            "Right half: the verified checker z3check, proved sound in Lean; it reads clause logs only.",
            ("Small dots: the class's unit tests, beside the half of their route, one dot per test "
             "(hover one for its step, fixture and outcome).")]
    for i, line in enumerate(text):
        parts.append('<text x="%d" y="%d" font-size="14" fill="%s">%s</text>'
                     % (x + 34, y - 12 + 19 * i, _TEXT, html.escape(line)))
    swatches = [("ACCEPT: every test checks, every mutant rejected", _CORE["ACCEPT"]),
                ("PARTIAL", _CORE["PARTIAL"]), ("UNSUPPORTED", _CORE["UNSUPPORTED"]), ("FAIL", _CORE["FAIL"]),
                ("not applicable", _CORE["N/A"]), ("no fixture yet", None)]
    cx, sy = 30, y + 52
    for label, color in swatches:
        if color:
            parts.append('<circle cx="%d" cy="%d" r="6" fill="%s"/>' % (cx, sy - 5, color))
        else:
            parts.append('<circle cx="%d" cy="%d" r="6" fill="none" stroke="%s" stroke-dasharray="2 2"/>'
                         % (cx, sy - 5, _RING))
        parts.append('<text x="%d" y="%d" font-size="14" fill="%s">%s</text>' % (cx + 11, sy, _TEXT, label))
        cx += 34 + sum(9.6 if c.isupper() else 7.2 for c in label)
    parts.append('<text x="%d" y="%d" font-size="14" fill="%s">A half\'s color: the class\'s status on that route; '
                 'a unit test\'s dot: green accepted, purple unsupported, red rejected.</text>'
                 % (24, sy + 24, _MUTED))
    return parts


def _points(members):
    """The points of a group: one per class of each rule's steps; a rule without steps is one point."""
    points = []
    for row in members:
        for entry in row.get("classes") or [None]:
            points.append((row, entry))
    return points


def picture(data):
    """A static SVG in the style of ArenaCertified.md's figure: one core per class of a rule's steps,
    clustered by group in a sunflower ellipse. The left half of a core is the scripts route, the
    right half the verified checker; small satellites on each side are its unit tests on that route."""
    rows = data["rows"]
    groups = OrderedDict()
    for row in rows:
        groups.setdefault(row["group"], []).append(row)
    columns, panel_width, top = 3, 420, 254
    spacing, core = 13, 6
    parts, y0, group_list = [], top, list(groups.items())
    for start in range(0, len(group_list), columns):
        line = group_list[start:start + columns]
        height = max(2 * spacing * math.sqrt(len(_points(members)) + 0.5) for _, members in line) + 90
        for column, (group, members) in enumerate(line):
            x0 = 24 + column * panel_width
            points = _points(members)
            title = group
            tested = [(row, entry) for row, entry in points if entry]
            scripts = sum(entry["status"] == "ACCEPT" for _, entry in tested)
            verified = sum(entry["verified"] == "ACCEPT" for _, entry in tested)
            applicable = sum(entry["verified"] != "N/A" for _, entry in tested)
            parts.append('<text x="%d" y="%d" font-size="17" fill="%s">%s</text>'
                         % (x0, y0, _TEXT, html.escape(title)))
            parts.append('<text x="%d" y="%d" font-size="13" fill="%s">%d rules, %d classes; scripts %d/%d accepted; '
                         'verified %s</text>' % (x0, y0 + 22, _MUTED, len(members), len(tested), scripts, len(tested),
                                                 "%d/%d" % (verified, applicable) if applicable else "n/a"))
            cx, cy = x0 + panel_width / 2 - 24, y0 + 36 + (height - 50) / 2
            for (row, entry), (dx, dy) in zip(points, _sunflower(len(points), spacing)):
                x, y = cx + dx, cy + dy
                kind = entry["kind"] if entry else None
                name = row["key"] + (" / " + kind if kind else "")
                parts.append('<g data-rule="%s"><title>%s</title>' % (html.escape(name), html.escape(_tooltip(row, kind))))
                parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="%s" fill-opacity="0"/>'
                             % (x, y, core + 5, _BACKGROUND))
                if not entry:
                    parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="none" stroke="%s" stroke-width="1.1" '
                                 'stroke-dasharray="2 2"/>' % (x, y, core, _RING))
                    parts.append("</g>")
                    continue
                items = [item for item in row["instances"] if item.get("kind") == kind]
                for side, route in ((-1, "scripts"), (1, "verified")):
                    status = entry["status"] if route == "scripts" else entry["verified"]
                    parts.append(_half(x, y, core, side, _CORE[status] or _BACKGROUND))
                ring = "#ffffff" if "UNSOUND" in (entry["status"], entry["verified"]) else _MUTED
                parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="none" stroke="%s" stroke-width="0.5"/>'
                             % (x, y, core, ring))
                parts.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="0.7"/>'
                             % (x, y - core, x, y + core, _BACKGROUND))
                for side, route in ((-1, "scripts"), (1, "verified")):
                    for k, item in enumerate(items):
                        result = _route(item, route)
                        if result:
                            parts.append(_satellite(x, y, core, side, k, name, row, item, route, result))
                parts.append("</g>")
        y0 += height
    height = y0 + 10
    width = 24 * 2 + columns * panel_width
    total_classes = sum(len(row.get("classes") or []) for row in rows)

    def tally(route):
        counts = summarize(rows, route)
        return ", ".join("%d %s" % (counts[status], status.lower()) for status in STATUS_ORDER if counts[status])

    head = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" role="img" '
        'aria-labelledby="title description">' % (width, height, width, height),
        '<title id="title">Lean Arena: Z3 proof rules checked in Lean</title>',
        '<desc id="description">One core per class of a proof rule\'s steps, clustered by group. Left half: the scripts route; '
        'right half: the verified checker. Green ACCEPT, orange PARTIAL, purple UNSUPPORTED, red FAIL, '
        'dark gray not applicable, dashed: no fixture. Small dots: the class\'s unit tests, beside the half of their route.</desc>',
        '<rect width="100%%" height="100%%" fill="%s"/>' % _BACKGROUND,
        '<g font-family="sans-serif">',
        '<text x="24" y="34" font-size="24" fill="%s">Lean Arena: Z3 proof rules checked in Lean</text>' % _TEXT,
        '<text x="24" y="62" font-size="15" fill="%s">Round %s: %d rules split into %d classes of steps. '
        'Rules on the scripts route: %s.</text>'
        % (_TEXT, html.escape(data["round"]), len(rows), total_classes, tally("scripts")),
        '<text x="24" y="84" font-size="15" fill="%s">Rules on the verified checker (clause-log rules only): %s.</text>'
        % (_TEXT, tally("verified")),
    ] + _legend(128)
    return "\n".join(head + parts + ["</g>", "</svg>"]) + "\n"


def _cell(text):
    return str(text).replace("|", "\\|").replace("\n", " ")


_PAGE_SCRIPT = """
// One listener for the whole figure: the rule under the pointer, if any, shows its text.
const tip = document.getElementById("tip");
// The figure's own title and description would show as a second, browser tooltip: keep them as
// accessible labels only.
for (const svg of document.querySelectorAll("svg")) {
  const title = svg.querySelector(":scope > title"), desc = svg.querySelector(":scope > desc");
  if (title) { svg.setAttribute("aria-label", title.textContent); title.remove(); }
  if (desc) { svg.setAttribute("aria-description", desc.textContent); desc.remove(); }
  svg.removeAttribute("aria-labelledby");
}
for (const group of document.querySelectorAll("g[data-rule]")) {
  const title = group.querySelector("title");
  group.dataset.tip = title ? title.textContent : group.dataset.rule;
  if (title) title.remove();  // no late browser tooltip on top of this one
  group.style.cursor = "pointer";
}
function place(event) {
  const group = event.target.closest ? event.target.closest("g[data-rule]") : null;
  if (!group) { tip.style.display = "none"; return; }
  tip.textContent = group.dataset.tip;
  tip.style.display = "block";
  const right = event.clientX + 16 + tip.offsetWidth > window.innerWidth;
  tip.style.left = Math.max(8, right ? event.clientX - 16 - tip.offsetWidth : event.clientX + 16) + "px";
  tip.style.top = Math.max(8, Math.min(event.clientY + 16, window.innerHeight - tip.offsetHeight - 8)) + "px";
}
document.addEventListener("mousemove", place);
document.addEventListener("mouseover", place);
document.addEventListener("mouseleave", () => { tip.style.display = "none"; });
"""


def page(data):
    """The figure as a self-contained HTML page whose rules show their details on hover."""
    return "\n".join([
        "<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
        "<title>Lean Arena: Z3 proof rules checked in Lean</title>",
        "<style>body{margin:0;background:%s}#tip{position:fixed;display:none;max-width:620px;"
        "padding:8px 10px;border-radius:6px;background:#1f2937;color:%s;border:1px solid %s;"
        "font:13px/1.4 ui-monospace,Menlo,monospace;white-space:pre-wrap;pointer-events:none}"
        "svg{display:block;max-width:100%%;height:auto}</style>" % (_BACKGROUND, _TEXT, _RING),
        "</head>", "<body>", picture(data), '<div id="tip"></div>',
        "<script>%s</script>" % _PAGE_SCRIPT, "</body>", "</html>", ""])


def _tests(row, route):
    results = [_route(item, route) for item in row["instances"]]
    results = [result for result in results if result]
    if not results:
        return "-"
    passed = sum(result.get("outcome") == "ACCEPTED" for result in results)
    mutants = [(result.get("mutant") or {}).get("outcome") for result in results]
    tried = sum(mutant in ("REJECTED", "ACCEPTED") for mutant in mutants)
    rejected = sum(mutant == "REJECTED" for mutant in mutants)
    return "%d/%d (mutants rejected %d/%d)" % (passed, len(results), rejected, tried)


def section(data, rounds):
    rows = data["rows"]
    scripts, verified = summarize(rows, "scripts"), summarize(rows, "verified")
    lines = [START, "",
             "Measured %s on revision `%s` with %s and %s." % (
                 data["timestamp"][:16].replace("T", " ") + " UTC", (data["revision"] or "unknown")[:9],
                 data["z3_version"], data["lean_version"]),
             "",
             "[![Z3 proof rules checked in Lean](doc/lean-arena/progress.svg)](doc/lean-arena/progress.html)",
             "",
             "Each rule is split into classes by the shape of the steps Z3 writes: a rewrite by operator "
             "and theory, a Tseitin axiom by gate, a theory lemma by hint, arithmetic and size, a congruence by "
             "function, and so on. One core per class, clustered by group. The left half of a core is the "
             "scripts route, the right half the verified checker (dark gray where it does not apply); the small "
             "satellites on each side are the class's unit tests on that route; a dashed circle is a rule no "
             "fixture exercises yet. "
             "[`doc/lean-arena/progress.html`](doc/lean-arena/progress.html) is the same figure with hover "
             "details: a class's unit tests, their fixtures and outcomes on both routes, and the reason a step "
             "does not check. GitHub shows HTML files as source and SVG files as plain images, so download "
             "the HTML file and open it in a browser. It is self-contained and makes no network requests.",
             "",
             "| Status | Scripts | Verified checker |", "|---|---:|---:|"]
    lines += ["| %s | %d | %d |" % (status, scripts[status], verified[status]) for status in STATUS_ORDER]
    lines += ["| not applicable | 0 | %d |" % sum(row.get("verified", "N/A") == "N/A" for row in rows),
              "", "Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. "
              "**PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the "
              "route does not handle the formulas or the rule yet (for example quantifiers, or integer "
              "division in the verified checker). **NO FIXTURE**: no fixture makes Z3 use the rule yet. "
              "**UNSOUND**: a mutant was accepted. The verified checker reads clause logs only, so it does not "
              "apply to the rules of the legacy proof object.", ""]
    for position, row in enumerate(rows):
        if position == 0 or rows[position - 1]["group"] != row["group"]:
            lines += ["### %s" % row["group"], "",
                      "| Rule | What it proves | Classes accepted | Scripts | Verified checker | "
                      "Unit tests, scripts | Unit tests, verified | Fixtures |",
                      "|---|---|---:|---|---|---|---|---|"]
        kinds = row.get("classes") or []
        lines.append("| `%s` | %s | %s | %s | %s | %s | %s | %s |" % (
            row["key"], _cell(row["description"]),
            "%d/%d" % (sum(entry["status"] == "ACCEPT" for entry in kinds), len(kinds)) if kinds else "-",
            row["status"], row.get("verified", "N/A"),
            _tests(row, "scripts"), _tests(row, "verified"),
            ", ".join(sorted({item["fixture"] for item in row["instances"]})) or "-"))
        if position + 1 == len(rows) or rows[position + 1]["group"] != row["group"]:
            members = [member for member in rows if member["group"] == row["group"]]
            lines += ["", "<details>",
                      "<summary>%d classes of steps in %s</summary>" % (
                          sum(len(member.get("classes") or []) for member in members), html.escape(row["group"])),
                      "", "| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |",
                      "|---|---|---|---|---:|---|"]
            for member in members:
                for entry in member.get("classes") or []:
                    fixtures = sorted({item["fixture"] for item in member["instances"]
                                       if item.get("kind") == entry["kind"]})
                    lines.append("| `%s` | %s | %s | %s | %d | %s |" % (
                        member["key"], _cell(entry["kind"]), entry["status"], entry["verified"],
                        entry["tests"], ", ".join(fixtures)))
            lines += ["", "</details>", ""]
    reasons = []
    for row in rows:
        for route in ROUTES:
            failed = [(item["fixture"], _route(item, route)) for item in row["instances"]
                      if _route(item, route) and _route(item, route).get("outcome") != "ACCEPTED"]
            if failed:
                fixture, result = failed[0]
                reasons.append((row["key"], route, "%s (%s): %s" % (
                    result.get("outcome", "-").lower(), fixture, result.get("detail") or "")))
    if reasons:
        lines += ["<details>", "<summary>First reason per rule and route that does not check</summary>", "",
                  "| Rule | Route | Reason |", "|---|---|---|"]
        lines += ["| `%s` | %s | %s |" % (key, route, _cell(reason)[:200]) for key, route, reason in reasons]
        lines += ["", "</details>", ""]
    if data.get("unlisted"):
        lines += ["Rules Z3 used that no row lists: %s." % ", ".join(
            "`%s` (%d)" % item for item in sorted(data["unlisted"].items())), ""]
    lines += ["### Rounds", "",
              "| Round | Date | Revision | Scripts: ACCEPT | PARTIAL | FAIL | UNSUPPORTED | NO FIXTURE | "
              "Verified: ACCEPT | UNSOUND | Note |",
              "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for entry in rounds:
        counts, checked = entry["counts"], entry.get("verified_counts", {})
        unsound = counts.get("UNSOUND", 0) + checked.get("UNSOUND", 0)
        lines.append("| %s | %s | `%s` | %s | %s | %s | %s | %s | %s | %d | %s |" % (
            _cell(entry["round"]), entry["timestamp"][:10], (entry["revision"] or "")[:9],
            counts.get("ACCEPT", 0), counts.get("PARTIAL", 0), counts.get("FAIL", 0),
            counts.get("UNSUPPORTED", 0), counts.get("NO FIXTURE", 0),
            checked.get("ACCEPT", "-"), unsound, _cell(entry.get("note", ""))))
    lines += ["", END]
    return "\n".join(lines)


def report():
    data = json.loads(RESULTS.read_text(encoding="utf-8"))
    rounds = json.loads(ROUNDS.read_text(encoding="utf-8")) if ROUNDS.exists() else []
    PICTURE.parent.mkdir(parents=True, exist_ok=True)
    PICTURE.write_text(picture(data), encoding="utf-8")
    PAGE.write_text(page(data), encoding="utf-8")
    text = REPORT.read_text(encoding="utf-8")
    if text.count(START) != 1 or text.count(END) != 1:
        raise ValueError("LeanArena.md must contain one %s and one %s marker" % (START, END))
    before, rest = text.split(START, 1)
    after = rest.split(END, 1)[1]
    REPORT.write_text(before + section(data, rounds) + after, encoding="utf-8")


def _lean_version():
    try:
        text = subprocess.check_output(["lean", "--version"], cwd=ROOT / "lean", text=True)
        return "Lean " + text.split("version ", 1)[1].split(",", 1)[0]
    except (OSError, subprocess.CalledProcessError, IndexError):
        return "Lean (version unknown)"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    run = commands.add_parser("run", help="check every row, record the round, regenerate the report")
    run.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    run.add_argument("--round", default=None, help="the round's name (default: the date)")
    run.add_argument("--note", default="")
    commands.add_parser("report", help="regenerate LeanArena.md and the picture from results.json")
    args = parser.parse_args(argv)
    if args.command == "run":
        rows, unlisted = campaign(args.jobs)
        now = datetime.now(timezone.utc).isoformat()
        data = dict(version=1, timestamp=now, round=args.round or now[:10], revision=_revision(),
                    z3_version="Z3 " + z3.get_version_string(), lean_version=_lean_version(),
                    fixtures=FIXTURES, unlisted=unlisted, rows=rows)
        DATA.mkdir(parents=True, exist_ok=True)
        RESULTS.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
        rounds = json.loads(ROUNDS.read_text(encoding="utf-8")) if ROUNDS.exists() else []
        rounds.append(dict(round=data["round"], timestamp=now, revision=data["revision"],
                           counts=summarize(rows), verified_counts=summarize(rows, "verified"),
                           note=args.note))
        ROUNDS.write_text(json.dumps(rounds, indent=1) + "\n", encoding="utf-8")
        report()
        print("scripts", summarize(rows), "verified", summarize(rows, "verified"))
        if unlisted:
            print("unlisted rules:", unlisted)
    else:
        report()


if __name__ == "__main__":
    main()
