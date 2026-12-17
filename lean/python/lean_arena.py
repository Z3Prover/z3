"""Lean Arena: Z3's inference rules, each targeted by its own unit tests and checked in Lean.

The catalog (GROUPS, ROWS) lists the inference rules of Z3's two proof formats: the rules of the
legacy proof object (one per proof rule kind, a th-lemma per theory and hint) and the rules of the
sat.smt clause log (one per justification Z3's own proof checker knows, down to its sub-rule: a
Tseitin clause per gate, a congruence lemma by `cc` or `comm`, an arithmetic lemma per hint, and so
on). A rule's unit tests are the case files in data/arena/rules/SLUG/ (SLUG: the rule's directory,
row["slug"]). Each case is a standalone, unsatisfiable SMT-LIB script written to make Z3 use that
rule, as each row of ArenaCertified.md on the arena branch has its own rewrite fixture. A case that
does not make Z3 use its rule is MISSED and fails the regression test; a rule without a case is
NO CASE, a visible gap of the catalog, whatever benchmarks happen to exercise.

A unit test cuts one step of its rule out of the case's proof: its premises become assertions of a
new SMT input, the input also asserts the negation of the step's conclusion, and the certificate is
the step followed by one unit-resolution with that negation (a step that concludes false is the root
itself). proof_to_lean reconstructs the certificate and Lean checks it, so only that step is
checked; the steps that derived its premises are not. A lemma keeps its whole subproof, because its
hypotheses are only meaningful inside it; the hypothesis row is checked through the same subproofs.
A clause-log step is cut out the same way, as a small clause log, and checked on two routes: the
scripts and the verified checker z3check.

Each instance also has a mutant: the same step claiming the negation of its conclusion (or, for a
step that concludes false, missing its last premise), kept only when Z3 confirms the claim does not
follow. The checker must reject every mutant; an accepted mutant marks its row UNSOUND.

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

INSTANCES = 2          # unit tests per class of a rule (at least one per case)
TIMEOUT = 120          # seconds for one Lean check

# The cases of a rule: data/arena/rules/SLUG/NAME.smt2, each a standalone SMT-LIB script
# (declarations, assertions, check-sat) that Z3 answers unsat with a proof that uses the rule.
CASE_DIR = Path(__file__).resolve().parent / "data" / "arena" / "rules"


def slug(key):
    """The directory name of a rule's cases: data/arena/rules/SLUG."""
    text = key.replace("*", " star").replace("~", " oeq").replace("=>", "implies")
    return "-".join("".join(c if c.isalnum() else " " for c in text).split())


def cases(row):
    """The case files of a rule, by name: {NAME: path}."""
    return OrderedDict((path.stem, path) for path in sorted((CASE_DIR / row["slug"]).glob("*.smt2")))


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
    # One row per justification of the clause log that Z3's proof checker knows (the plugins
    # registered in src/sat/smt/*_checker*, the hint names of arith_diagnostics.cpp and
    # bv_theory_checker.h), down to its sub-rule: a Tseitin clause per gate
    # (tseitin_theory_checker.cpp), a congruence lemma by the kind of its justification.
    (CLAUSE_GROUP, [
        ("log assume", None, ("log", "assume"), "an input clause, implied by an assertion"),
        ("log rup", None, ("log", "rup"), "a clause that follows by unit propagation from earlier clauses"),
        ("log tseitin and", None, ("log", "tseitin"), "a Tseitin clause of a conjunction"),
        ("log tseitin or", None, ("log", "tseitin"), "a Tseitin clause of a disjunction"),
        ("log tseitin not", None, ("log", "tseitin"), "a Tseitin clause of a negation used as a term"),
        ("log tseitin =>", None, ("log", "tseitin"), "a Tseitin clause of an implication"),
        ("log tseitin xor", None, ("log", "tseitin"), "a Tseitin clause of an exclusive or"),
        ("log tseitin iff", None, ("log", "tseitin"), "a Tseitin clause of an equivalence (= over Bool)"),
        ("log tseitin ite", None, ("log", "tseitin"), "a Tseitin clause of a Boolean if-then-else"),
        ("log tseitin ite-term", None, ("log", "tseitin"),
         "a Tseitin clause of a term if-then-else: (= (ite c a b) t)"),
        ("log farkas", None, ("log", "farkas"), "a linear arithmetic lemma with Farkas coefficients"),
        ("log bound", None, ("log", "bound"), "a bound implied by other bounds"),
        ("log implied-eq", None, ("log", "implied-eq"), "an equality implied by arithmetic"),
        ("log cut", None, ("log", "cut"), "an integer cut"),
        ("log nla", None, ("log", "nla"), "a nonlinear arithmetic lemma"),
        ("log arith", None, ("log", "arith"), "an arithmetic lemma without a named hint"),
        ("log euf", None, ("log", "euf"), "an equality lemma by transitivity, without congruence"),
        ("log euf cc", None, ("log", "euf"), "an equality lemma that uses congruence (cc)"),
        ("log euf comm", None, ("log", "euf"), "an equality lemma that uses congruence up to commutativity (comm)"),
        ("log alldiff", None, ("log", "alldiff"), "a lemma of distinct: two of its arguments are equal"),
        ("log array", None, ("log", "array"), "an array axiom: read over write, extensionality"),
        ("log datatype", None, ("log", "datatype"), "a datatype axiom: constructors, accessors, acyclicity"),
        ("log inst", None, ("log", "inst"), "an instance of a universal formula"),
        ("log bv", None, ("log", "bv"), "a bit-vector lemma without a named hint"),
        ("log bit2eq", None, ("log", "bit2eq"), "equal bits give equal bit-vectors"),
        ("log bit2ne", None, ("log", "bit2ne"), "a differing bit gives different bit-vectors"),
        ("log eq2bit", None, ("log", "eq2bit"), "equal bit-vectors have equal bits"),
        ("log ne2bit", None, ("log", "ne2bit"), "different bit-vectors differ in a bit"),
        ("log bv2int", None, ("log", "bv2int"), "the integer value of a bit-vector"),
        ("log fpa", None, ("log", "fpa"), "a floating-point lemma"),
        ("log ff-pac", None, ("log", "ff-pac"), "a finite-field lemma"),
        ("log smt", None, ("log", "smt"), "a lemma justified by Z3's smt core"),
        ("log res", None, ("log", "res"), "a resolution step"),
        ("log cnf", None, ("log", "cnf"), "a clause of the input's CNF conversion"),
    ]),
]
ROWS = [dict(key=key, kind=kind, hint=hint, description=description, group=group, slug=slug(key))
        for group, rows in GROUPS for key, kind, hint, description in rows]
if len({row["slug"] for row in ROWS}) != len(ROWS):
    raise ValueError("two rules share a case directory")
ROUTES = ("scripts", "verified")

STATUS_ORDER = ("ACCEPT", "PARTIAL", "FAIL", "UNSUPPORTED", "NO CASE", "UNSOUND")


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


def solve(source):
    """The steps of the legacy core's proof of a case (an SMT-LIB script), by row."""
    context = z3.Context(proof=True)
    solver = z3.Solver(ctx=context)
    solver.set("combined_solver.ignore_solver1", True)  # the smt core, as export_certificate
    solver.add(z3.parse_smt2_string(source, ctx=context))
    if solver.check() != z3.unsat:
        raise ValueError("the case is not unsatisfiable")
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

def _declarations_of(source):
    """The declarations and definitions of an SMT-LIB script, without its assertions."""
    return "\n".join(text for tokens, text in proof_certificate._commands(source)
                     if tokens[1] in ("declare-const", "declare-fun", "declare-sort", "define-sort",
                                      "declare-datatypes", "declare-datatype", "define-fun"))


def _clause_log(source):
    """The parsed sat.smt clause log of a case (an SMT-LIB script), and its define-const table."""
    import proof_clause_log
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


def _expand(expr, definitions):
    if isinstance(expr, str):
        return _expand(definitions[expr], definitions) if expr in definitions else expr
    return [_expand(item, definitions) for item in expr]


def _log_literals(entry):
    return entry[1:] if entry[0] == "assume" else entry[1:-1]


_GATES = ("and", "or", "not", "=>", "xor", "ite", "=")


def _tseitin_gate(literals, definitions):
    """(gate, main literal) of a Tseitin clause: the gate of its deepest connective, as
    tseitin_theory_checker.cpp picks the clause's main expression. A literal's atom is read
    through the log's names, so that a named negation $6 = (not q) is the gate not."""
    best = None
    for literal in literals:
        negated = isinstance(literal, list) and literal[0] == "not"
        atom = _expand(literal[1] if negated else literal, definitions)
        if not (isinstance(atom, list) and atom[0] in _GATES):
            continue
        size = len(_sexpr_text(atom))
        if best is None or size > best[0]:
            best = (size, atom, literal)
    if best is None:
        return "other", None
    _, atom, literal = best
    gate = atom[0]
    if gate == "=":
        gate = "ite-term" if any(isinstance(side, list) and side[0] == "ite" for side in atom[1:]) else "iff"
    return gate, literal


def classify_log(entry, definitions, sorts):
    """The class of a clause-log entry, within its row."""
    literals = _log_literals(entry)
    expanded = [_expand(literal, definitions) for literal in literals]
    names = set()
    for literal in expanded:
        _names(literal, names)
    arithmetic = sorted({sorts[name] for name in names if sorts.get(name) in ("Int", "Real")})
    theory = "/".join(arithmetic) if arithmetic else "Bool"
    functions = any(sorts.get(name) == "function" for name in names)
    key = _log_row(entry, definitions)
    if key.startswith("log tseitin "):
        _, main = _tseitin_gate(literals, definitions)
        negated = isinstance(main, list) and main[0] == "not"
        return "%s, %s" % ("negative" if negated else "positive", _size(len(literals)))
    if key.startswith("log euf"):
        return "with applications" if functions else "equalities"
    return "%s, %s%s" % (theory, _size(len(literals)), ", with applications" if functions else "")


def _hint_heads(term, definitions):
    """The heads of the justifications nested in a hint term, such as cc and comm in euf's."""
    heads, pending = set(), [term]
    while pending:
        item = pending.pop()
        item = definitions.get(item, item) if isinstance(item, str) else item
        if isinstance(item, list) and item:
            if isinstance(item[0], str):
                heads.add(item[0])
            pending.extend(item[1:])
    return heads


def _log_row(entry, definitions):
    if entry[0] == "assume":
        return "log assume"
    justification = entry[-1] if len(entry) > 1 else None
    if justification == "rup":
        return "log rup"
    term = definitions.get(justification, justification)
    head = term[0] if isinstance(term, list) else str(term)
    if head == "tseitin":
        return "log tseitin " + _tseitin_gate(_log_literals(entry), definitions)[0]
    if head == "euf":
        nested = _hint_heads(term[1:], definitions)
        return "log euf comm" if "comm" in nested else ("log euf cc" if "cc" in nested else "log euf")
    return "log " + head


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
    if kind == "infer" and not literals:
        raise Unsupported("the entry lists no literals: Z3 writes the clause of %s inside its hint"
                          % _log_row(step, definitions))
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
        # The one assertion of the case that implies the clause justifies it; all of them
        # together would be unsatisfiable and justify anything.
        context = z3.Context()
        assertions = z3.parse_smt2_string(source, ctx=context)
        declarations = _declarations_of(source)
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
        why = "an input clause of Z3's CNF; the test derives it from one assertion of the case"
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
    unit = "\n".join(stated + ["(check-sat)"]) + "\n"
    try:
        z3.parse_smt2_string(unit, ctx=z3.Context())
    except z3.Z3Exception as error:  # the log does not carry every declaration (datatypes) or uses internal symbols
        raise Unsupported("the cut-out step is not valid SMT-LIB: %s" % str(error).strip()[:200])
    return unit, "\n".join(log) + "\n", explanation


def _log_steps(source):
    """The clause log of a case: (entries, definitions, {row: [(class, entry index)]}), and the
    entry kinds no row lists."""
    entries, definitions = _clause_log(source)[1:]
    sorts = {}
    for entry in entries:
        if entry[0] in ("declare-fun", "declare-const"):
            arity = entry[2] if entry[0] == "declare-fun" else []
            sorts[entry[1]] = "function" if arity else entry[-1]
    keys, by_row, unlisted = {row["key"] for row in ROWS}, {}, Counter()
    for index, entry in enumerate(entries):
        literals = _log_literals(entry)
        degenerate = any(literal in ("true", "false", ["not", "true"], ["not", "false"]) for literal in literals)
        # An instance lists no literals: its clause is inside its hint (inst), not in the entry.
        hint = definitions.get(entry[-1], entry[-1]) if isinstance(entry[-1], str) else entry[-1]
        instance = entry[0] == "infer" and len(entry) == 2 and isinstance(hint, list) and hint[:1] == ["inst"]
        if entry[0] in ("assume", "infer") and (literals or instance) and not degenerate:
            key = _log_row(entry, definitions)
            by_row.setdefault(key, []).append((classify_log(entry, definitions, sorts), index))
            if key not in keys:
                unlisted[key] += 1
    return entries, definitions, by_row, unlisted


def _choose(candidates):
    """The steps to test: up to INSTANCES per class, the smallest, from different cases where
    possible, without repeating a step; then the smallest step of every case that has none yet,
    so that each case is a unit test. candidates: (class, case, step, size)."""
    by_class = OrderedDict()
    for kind, case, step, size in sorted(candidates, key=lambda item: (item[0], item[3])):
        by_class.setdefault(kind, []).append((case, step, size))
    chosen, seen, used = [], set(), Counter()

    def text(case, step):  # step: (context, proof step) or (source, entries, definitions, index)
        return step[1].sexpr() if hasattr(step[1], "sexpr") else (case, step[-1])

    for kind, members in by_class.items():
        picked = 0
        members = list(members)
        while members and picked < INSTANCES:
            members.sort(key=lambda item: (used[item[0]] > 0, item[2]))
            case, step, size = members.pop(0)
            if text(case, step) in seen:
                continue
            seen.add(text(case, step))
            used[case] += 1
            picked += 1
            chosen.append((kind, case, step))
    for kind, case, step, size in sorted(candidates, key=lambda item: item[3]):
        if not used[case] and text(case, step) not in seen:
            seen.add(text(case, step))
            used[case] += 1
            chosen.append((kind, case, step))
    return chosen


def _legacy_steps(row, steps):
    """The steps of a legacy proof that belong to a row (a hypothesis through its lemma)."""
    if row["kind"] == z3.Z3_OP_PR_HYPOTHESIS:
        return [step for step in steps.get("lemma", [])
                if any(node.decl().kind() == z3.Z3_OP_PR_HYPOTHESIS for node in _subproof(step))]
    return steps.get(row["key"], [])


def collect(rows):
    """Solve the cases of the rows. Returns {row key: [(class, case, step, size)]} (a step is
    (context, proof step) on the legacy rows, (source, entries, definitions, index) on the
    clause-log rows), {row key: {case: why it misses its rule}}, and the rules no row lists."""
    candidates, missed, unlisted = OrderedDict(), OrderedDict(), Counter()
    for row in rows:
        found, misses = [], OrderedDict()
        for name, path in cases(row).items():
            source = path.read_text(encoding="utf-8")
            try:
                if row["group"] == CLAUSE_GROUP:
                    entries, definitions, by_row, extra = _log_steps(source)
                    unlisted.update(extra)
                    steps = [(kind, name, (source, entries, definitions, index),
                              len(_sexpr_text(entries[index]))) for kind, index in by_row.get(row["key"], [])]
                else:
                    context, by_rule = solve(source)
                    unlisted.update({key: len(value) for key, value in by_rule.items()
                                     if key not in {other["key"] for other in ROWS}})
                    steps = [(classify(step), name, (context, step), len(_conclusion(step).sexpr()))
                             for step in _legacy_steps(row, by_rule)]
            except Exception as error:  # noqa: BLE001 -- reported as a case that misses its rule
                misses[name] = "Z3 gives no proof: %s" % str(error)[:200]
                continue
            if not steps:
                misses[name] = "Z3's proof does not use %s" % row["key"]
            found += steps
        candidates[row["key"]], missed[row["key"]] = found, misses
    return candidates, missed, unlisted


def plan(row, candidates):
    """The unit tests of a row: one entry per chosen step, mutant, and route."""
    jobs = []
    keep = row["kind"] in (z3.Z3_OP_PR_LEMMA, z3.Z3_OP_PR_HYPOTHESIS)
    for index, (kind, case, step) in enumerate(_choose(candidates)):
        if row["group"] == CLAUSE_GROUP:
            source, entries, definitions, position = step
            explained = None
            for mutant in (False, True):
                try:
                    unit_source, unit_log, explanation = isolate_log(source, entries, definitions, position, mutant)
                    if not mutant:
                        explained = explanation
                    skip = "the mutated claim still follows" if mutant and _follows(unit_source) else None
                    failure = None
                except (Unsupported, z3.Z3Exception, KeyError) as error:
                    skip, failure = None, dict(outcome="UNSUPPORTED", by="exporter", detail=str(error)[:300])
                for route in ROUTES:
                    entry = dict(row=row["key"], index=index, fixture=case, route=route, mutant=mutant,
                                 conclusion=_sexpr_text(entries[position])[:400], kind=kind, explanation=explained)
                    if failure:
                        entry["result"] = failure
                    elif skip:
                        entry["skip"] = skip
                    else:
                        entry["job"] = ("log-" + route, unit_source, unit_log, mutant)
                    jobs.append(entry)
            continue
        _, step = step
        for mutant in (False, True):
            entry = dict(row=row["key"], index=index, fixture=case, route="scripts",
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
        return "NO CASE"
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
    candidates, missed, unlisted = collect(rows)
    entries = [entry for row in rows for entry in plan(row, candidates[row["key"]])]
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
        result = dict(key=row["key"], group=row["group"], description=row["description"], slug=row["slug"],
                      cases=list(cases(row)), missed=missed[row["key"]], instances=instances)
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
         "UNSUPPORTED": "#c084fc", "NO CASE": None, "N/A": "#374151"}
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
        lines.append("No case makes Z3 use this rule yet: add one to %s/%s/."
                     % (CASE_DIR.relative_to(ROOT), row.get("slug", slug(row["key"]))))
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
    lines = ["Unit test %d of %s" % (k + 1, name), "Route: %s" % _ROUTE_NAMES[route], "Case: %s" % item["fixture"]]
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
             "(hover one for its step, case and outcome).")]
    for i, line in enumerate(text):
        parts.append('<text x="%d" y="%d" font-size="14" fill="%s">%s</text>'
                     % (x + 34, y - 12 + 19 * i, _TEXT, html.escape(line)))
    swatches = [("ACCEPT: every test checks, every mutant rejected", _CORE["ACCEPT"]),
                ("PARTIAL", _CORE["PARTIAL"]), ("UNSUPPORTED", _CORE["UNSUPPORTED"]), ("FAIL", _CORE["FAIL"]),
                ("not applicable", _CORE["N/A"]), ("no case yet", None)]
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
        'dark gray not applicable, dashed: no case yet. Small dots: the class\'s unit tests, beside the half of their route.</desc>',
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
             "Each rule's unit tests come from its own cases, `%s/SLUG/*.smt2`; within a rule, steps are "
             "split into classes by their shape: a rewrite by operator and theory, a theory lemma by "
             "arithmetic and size, a congruence by function, and so on. One core per class, clustered by "
             "group. The left half of a core is the "
             "scripts route, the right half the verified checker (dark gray where it does not apply); the small "
             "satellites on each side are the class's unit tests on that route; a dashed circle is a rule no "
             "case exercises yet. "
             "[`doc/lean-arena/progress.html`](doc/lean-arena/progress.html) is the same figure with hover "
             "details: a class's unit tests, their cases and outcomes on both routes, and the reason a step "
             "does not check. GitHub shows HTML files as source and SVG files as plain images, so download "
             "the HTML file and open it in a browser. It is self-contained and makes no network requests."
             % data.get("case_dir", "lean/python/data/arena/rules"),
             "",
             "| Status | Scripts | Verified checker |", "|---|---:|---:|"]
    lines += ["| %s | %d | %d |" % (status, scripts[status], verified[status]) for status in STATUS_ORDER]
    covered = sum(bool(row["instances"]) for row in rows)
    gaps = [row for row in rows if not row["instances"]]
    lines += ["| not applicable | 0 | %d |" % sum(row.get("verified", "N/A") == "N/A" for row in rows),
              "", "Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. "
              "**PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the "
              "route does not handle the formulas or the rule yet (for example quantifiers, or integer "
              "division in the verified checker). **NO CASE**: no case makes Z3 use the rule yet, a gap of "
              "the catalog. "
              "**UNSOUND**: a mutant was accepted. The verified checker reads clause logs only, so it does not "
              "apply to the rules of the legacy proof object.", "",
              "Coverage of the catalog: %d of %d inference rules have a case; the scripts accept %d of them, "
              "the verified checker %d of the %d clause-log rules." % (
                  covered, len(rows), scripts["ACCEPT"], verified["ACCEPT"],
                  sum(row["group"] == CLAUSE_GROUP for row in rows)), ""]
    if gaps:
        lines += ["Rules without a case (add one to `%s/SLUG/`): %s." % (
            data.get("case_dir", "lean/python/data/arena/rules"),
            ", ".join("`%s` (`%s`)" % (row["key"], row.get("slug", slug(row["key"]))) for row in gaps)), ""]
    missed = [(row["key"], name, why) for row in rows for name, why in (row.get("missed") or {}).items()]
    if missed:
        lines += ["Cases that miss their rule: %s." % "; ".join(
            "`%s/%s`: %s" % (key, name, _cell(why)) for key, name, why in missed), ""]
    for position, row in enumerate(rows):
        if position == 0 or rows[position - 1]["group"] != row["group"]:
            lines += ["### %s" % row["group"], "",
                      "| Rule | What it proves | Classes accepted | Scripts | Verified checker | "
                      "Unit tests, scripts | Unit tests, verified | Cases |",
                      "|---|---|---:|---|---|---|---|---|"]
        kinds = row.get("classes") or []
        lines.append("| `%s` | %s | %s | %s | %s | %s | %s | %s |" % (
            row["key"], _cell(row["description"]),
            "%d/%d" % (sum(entry["status"] == "ACCEPT" for entry in kinds), len(kinds)) if kinds else "-",
            row["status"], row.get("verified", "N/A"),
            _tests(row, "scripts"), _tests(row, "verified"),
            ", ".join(row.get("cases") or []) or "-"))
        if position + 1 == len(rows) or rows[position + 1]["group"] != row["group"]:
            members = [member for member in rows if member["group"] == row["group"]]
            lines += ["", "<details>",
                      "<summary>%d classes of steps in %s</summary>" % (
                          sum(len(member.get("classes") or []) for member in members), html.escape(row["group"])),
                      "", "| Rule | Class | Scripts | Verified checker | Unit tests | Cases |",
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
              "| Round | Date | Revision | Scripts: ACCEPT | PARTIAL | FAIL | UNSUPPORTED | NO CASE | "
              "Verified: ACCEPT | UNSOUND | Note |",
              "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for entry in rounds:
        counts, checked = entry["counts"], entry.get("verified_counts", {})
        unsound = counts.get("UNSOUND", 0) + checked.get("UNSOUND", 0)
        lines.append("| %s | %s | `%s` | %s | %s | %s | %s | %s | %s | %d | %s |" % (
            _cell(entry["round"]), entry["timestamp"][:10], (entry["revision"] or "")[:9],
            counts.get("ACCEPT", 0), counts.get("PARTIAL", 0), counts.get("FAIL", 0),
            counts.get("UNSUPPORTED", 0), counts.get("NO CASE", counts.get("NO FIXTURE", 0)),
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
                    case_dir=str(CASE_DIR.relative_to(ROOT)), unlisted=unlisted, rows=rows)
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
