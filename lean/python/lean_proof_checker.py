"""Lean Proof Checker: Z3's inference rules, each targeted by its own unit tests and checked in Lean.

Data and execution are separate. The data is under DATA_DIR: the directory Z3_LEAN_PROOF_CHECKER_DIR names
if it is set; else data/proof_checker/ next to this file. It holds:

    catalog.json                  the inference rules of Z3's two proof formats, by group
    rules/SLUG/TEST/input.smt2    a unit test's input: a standalone, unsatisfiable SMT-LIB script
    rules/SLUG/TEST/test.json     what the test targets and expects: {"rule", "description", "expect"}

The catalog lists the rules of the legacy proof object (one per proof rule kind, a th-lemma per
theory and hint) and those of the sat.smt clause log (one per justification Z3's own proof checker
knows, down to its sub-rule: a Tseitin clause per gate, a congruence lemma by `cc` or `comm`, an
arithmetic lemma per hint, and so on). SLUG is the rule's directory (row["slug"]). Each unit test
has its own directory. Its input.smt2 is written to make Z3 use the rule and runs as is
(`z3 input.smt2`).
A test whose input does not make Z3 use its rule is MISSED and fails; a rule without a test is
NO CASE, a visible gap of the catalog, whatever benchmarks happen to exercise.

test.json's "expect" maps a route ("scripts", "verified") to {class: status}: the status each
class of the rule's steps in this input must reach at least, ACCEPT (every step of the class checks
and no mutant is accepted) or PARTIAL (some step checks). `record` writes the observed ACCEPT and
PARTIAL statuses there; a gap is pinned by adding a class with ACCEPT. Whatever "expect" says, a
test fails when its input misses its rule or a mutant is accepted.

A test cuts the steps of its rule out of its input's proof, normally up to INSTANCES per class: a step's
premises become assertions of a new SMT input, the input also asserts the negation of the step's
conclusion, and the certificate is the step followed by one unit-resolution with that negation (a
step that concludes false is the root itself). proof_to_lean reconstructs the certificate and Lean
checks it, so only that step is checked; the steps that derived its premises are not. A lemma
keeps its whole subproof, because its hypotheses are only meaningful inside it; the hypothesis row
is checked through the same subproofs. A clause-log step is cut out the same way, as a small clause
log, and checked on two routes: the scripts and the verified checker z3check. The verified
route also reads selected asserted and unit-resolution cut-outs of the legacy proof object.

Each instance also has a mutant: the same step claiming the negation of its conclusion (or, for a
step that concludes false, missing its last premise), kept only when Z3 confirms the claim does not
follow. The checker must reject every mutant; an accepted mutant marks its row UNSOUND.

Run lean_proof_checker_tests.py to check the cases (test_proof_to_lean_proof_checker.py runs the same tests in
the reconstruction suite).

    python3 lean_proof_checker.py run [--jobs N] [--round NAME] [--note TEXT]
    python3 lean_proof_checker.py record [--lower] [TEST ...]
    python3 lean_proof_checker.py probe FILE...
    python3 lean_proof_checker.py report

`run` checks every test, writes lean/proof_checker/results.json (the report's data, generated), appends
the round to lean/proof_checker/rounds.json, and regenerates the generated part of LeanProofChecker.md (between
its lean-rules markers), doc/lean-proof-checker/progress.svg, and progress.html. `record` writes the
statuses of results.json into the tests' test.json (all tests, or those named SLUG/TEST), raising
expectations only unless --lower is given. `probe` lists the rules and classes an input makes Z3
use, to aim a new test at one. `report` regenerates the report from results.json.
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

try:
    import fcntl
except ImportError:  # Windows: no advisory locks
    fcntl = None

import z3

import lean_test_support
import proof_certificate
import proof_to_lean


ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / "LeanProofChecker.md"
DATA = ROOT / "lean" / "proof_checker"
RESULTS = DATA / "results.json"
ROUNDS = DATA / "rounds.json"
PICTURE = ROOT / "doc" / "lean-proof-checker" / "progress.svg"
PAGE = ROOT / "doc" / "lean-proof-checker" / "progress.html"
START, END = "<!-- lean-rules:start -->", "<!-- lean-rules:end -->"

INSTANCES = 2          # sampled steps per class in one test's input
TIMEOUT = 120          # seconds for one Lean check


def _data_dir():
    """The directory of the catalog and the unit tests: Z3_LEAN_PROOF_CHECKER_DIR if set; else data/proof_checker/
    next to this file."""
    if os.environ.get("Z3_LEAN_PROOF_CHECKER_DIR"):
        return Path(os.environ["Z3_LEAN_PROOF_CHECKER_DIR"])
    return Path(__file__).resolve().parent / "data" / "proof_checker"


DATA_DIR = _data_dir()
CATALOG = DATA_DIR / "catalog.json"
TEST_DIR = DATA_DIR / "rules"
INPUT, SPEC = "input.smt2", "test.json"


def _shown(path):
    """A data path as the report shows it: relative to the repository if it is inside it."""
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def slug(key):
    """The directory name of a rule's tests: rules/SLUG."""
    text = key.replace("*", " star").replace("~", " oeq").replace("=>", "implies")
    return "-".join("".join(c if c.isalnum() else " " for c in text).split())


def tests(row):
    """The unit tests of a rule, by name: {TEST: its directory rules/SLUG/TEST}."""
    return OrderedDict((path.parent.name, path.parent)
                       for path in sorted((TEST_DIR / row["slug"]).glob("*/" + INPUT)))


def shared_inputs():
    """{SLUG/TEST: [SLUG/TEST of the other tests with the same input.smt2]}: an input shared by
    tests of several rules is not aimed at any one of them."""
    by_text = {}
    for path in sorted(TEST_DIR.glob("*/*/" + INPUT)):
        by_text.setdefault(path.read_bytes(), []).append("%s/%s" % (path.parent.parent.name, path.parent.name))
    return {name: [other for other in names if other != name] for names in by_text.values() for name in names}


def spec(directory):
    """Read test.json, including optional required_classes and verified_instances."""
    return json.loads((Path(directory) / SPEC).read_text(encoding="utf-8"))


CLAUSE_GROUP = "Clause log (sat.smt)"
PUBLIC_PAGE = "https://z3prover.github.io/coz3/lean-proof-checker.html"
# Where the figure's rules and dots lead: the unit tests' directories on GitHub.
TESTS_URL = "https://github.com/Z3Prover/z3/tree/master/lean/python/data/proof_checker/rules"
CHECKER_DIR = ROOT / "lean" / "checker"
Z3CHECK = ROOT / "lean" / ".lake" / "build" / "bin" / "z3check"


def build_z3check(target="z3check"):
    """Build the verified checker from the checkout's Lean sources (incremental: under a second
    when it is up to date), so that no stale or missing binary is ever measured. With the target
    `Z3Checker.Proof`, build its soundness proof, which the executable does not need.
    Processes that test at once (ci_lean_proofs.sh --jobs) build one at a time, under a lock on
    lean/.lake/z3check.lock: two lake builds in one project directory overwrite each other's
    outputs (`no such file or directory` on a Z3Checker module), and the project's default
    targets, which those scripts build once up front, do not include the checker."""
    lean_dir = ROOT / "lean"
    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    elan = shutil.which("elan") or str(Path.home() / ".elan" / "bin" / "elan")
    lock_path = lean_dir / ".lake" / "z3check.lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with open(lock_path, "w") as lock:
        if fcntl is not None:
            fcntl.flock(lock, fcntl.LOCK_EX)
        result = subprocess.run([elan, "run", toolchain, "lake", "build", target], cwd=lean_dir,
                                capture_output=True, text=True, start_new_session=True)
    if result.returncode != 0 or not Z3CHECK.exists():
        raise RuntimeError("lake build %s failed:\n" % target + (result.stdout + result.stderr)[-3000:])


def _catalog():
    """The rows of catalog.json: one per inference rule, with its group and its Z3 proof
    rule kind (None on the clause log, whose entries both routes read) and th-lemma or log hint."""
    rows = []
    for group in json.loads(CATALOG.read_text(encoding="utf-8")):
        for rule in group["rules"]:
            rows.append(dict(key=rule["key"], kind=getattr(z3, rule["kind"]) if rule["kind"] else None,
                             hint=tuple(rule["hint"]) if rule["hint"] else None,
                             description=rule["description"], group=group["group"], slug=slug(rule["key"])))
    return rows


ROWS = _catalog()
if not ROWS:
    raise ValueError("the Lean Proof Checker rule catalog is empty: %s" % CATALOG)
if len({row["slug"] for row in ROWS}) != len(ROWS):
    raise ValueError("two rules share a test directory")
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
    solver.set("timeout", TIMEOUT * 1000)
    solver.add(z3.parse_smt2_string(source, ctx=context))
    result = solver.check()
    if result != z3.unsat:
        detail = solver.reason_unknown() if result == z3.unknown else str(result)
        raise ValueError("the case did not return unsat: %s" % detail)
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
    """Check one unit test on one route. A job is
    ("proof" | "proof-verified", source, certificate, mutant) for a step of the legacy proof object, or
    ("log-scripts" | "log-verified", source, clause log, mutant) for a clause-log step."""
    route, source, payload, mutant = job
    start = time.perf_counter()

    def refused(by, error, unsupported=False):
        return dict(outcome="UNSUPPORTED" if unsupported and not mutant else "REJECTED", by=by,
                    detail=str(error)[:300], ms=round(1000 * (time.perf_counter() - start), 1))

    if route in ("log-verified", "proof-verified"):
        return _check_verified(source, payload, route == "proof-verified", start, refused)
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


def _check_verified(source, payload, legacy, start, refused):
    """The verified route: z3cert.py (untrusted) normalizes the payload, z3check checks it."""
    if str(CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(CHECKER_DIR))
    import z3cert
    try:
        normalize = z3cert.legacy_certificate if legacy else z3cert.certificate
        text, stats, done = normalize(source, payload)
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
# A rule is split into classes by the shape of its steps: what a rewrite rewrites, which gate
# a Tseitin clause belongs to, over which arithmetic a theory lemma reasons, and so on.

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


def _tseitin_premises(entries, definitions, index, hint, original):
    """Earlier live units that refute the hint disjuncts omitted from the logged clause."""
    residual = {_sexpr_text(_expand(literal, definitions)) for literal in original}
    disjuncts = [_expand(literal, definitions) for literal in hint[1:]]
    missing = [_sexpr_text(_negate(literal)) for literal in disjuncts
               if _sexpr_text(literal) not in residual]
    if not missing:
        return []
    units = {}
    for entry in entries[:index]:
        if entry[0] not in ("assume", "infer", "del"):
            continue
        clause = entry[1:] if entry[0] == "del" else _log_literals(entry)
        if len(clause) != 1:
            continue
        key = _sexpr_text(_expand(clause[0], definitions))
        if entry[0] == "del":
            units.pop(key, None)
        else:
            units[key] = clause
    return [units[key] for key in dict.fromkeys(missing) if key in units]


def isolate_log(source, entries, definitions, index, mutant=False):
    """(source, clause log) of the unit test of one clause-log step. The step keeps its own
    justification; the input asserts the complements of its literals, which the log assumes;
    a rup or reduced Tseitin step also assumes the relevant earlier clauses; the log ends
    with the empty clause by rup."""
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

    original = _log_literals(entries[index])
    hint = step[-1] if kind == "infer" else None
    if isinstance(hint, str):
        hint = definitions.get(hint, hint)
    tseitin = kind == "infer" and isinstance(hint, list) and hint[:1] == ["tseitin"]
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
    elif tseitin:
        premises = _tseitin_premises(entries, definitions, index, hint, original)
    elif kind == "infer":
        # A theory lemma's hint may rest on literals that are true at level 0, which the log
        # leaves out of the clause: they are assumed as unit clauses.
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
        # together would be unsatisfiable and justify anything. Z3 leaves a literal out of an
        # input clause when a unit it already has refutes it (p, then (or (not p) q r), is
        # logged as p and (or q r)): no single assertion implies such a clause, and the test
        # states assertions that imply it together, none of which can be left out. They are
        # chosen for the clause of the log, so a mutant is stated with the same ones (a mutant
        # they imply is skipped: `_follows`). They have a model: a contradiction among the
        # assertions that has nothing to do with the clause would imply it too, and its mutant.
        context = z3.Context()
        assertions = list(z3.parse_smt2_string(source, ctx=context))
        declarations = _declarations_of(source)
        negation = z3.parse_smt2_string(declarations + "".join(
            "(assert %s)" % _sexpr_text(expand(claim)) for claim in [_negate(l) for l in entries[index][1:]]),
            ctx=context)

        def implied(given):
            solver = z3.Solver(ctx=context)
            solver.set("timeout", 10000)
            solver.add(*given, *negation)
            return solver.check() == z3.unsat

        def satisfiable(given):
            solver = z3.Solver(ctx=context)
            solver.set("timeout", 10000)
            solver.add(*given)
            return solver.check() == z3.sat

        def needed(positions):
            """The assertions at `positions` less each one the others imply the clause without."""
            for position in list(positions):
                rest = [other for other in positions if other != position]
                if implied([assertions[other] for other in rest]):
                    positions = rest
            return [assertions[position] for position in positions]

        justifying = next(([assertion] for assertion in assertions if implied([assertion])), None)
        if justifying is None:
            everything = list(range(len(assertions)))
            if not implied(assertions):
                raise Unsupported("the assertions do not imply the input clause")
            justifying = needed(everything)
            if not satisfiable(justifying):
                # What is left refutes itself. Start again from assertions that have a model
                # together: each one that the ones kept before it leave satisfiable, in the
                # order of the input and then in the reverse order.
                for order in (everything, everything[::-1]):
                    kept = []
                    for position in order:
                        if satisfiable([assertions[other] for other in kept + [position]]):
                            kept.append(position)
                    if implied([assertions[position] for position in kept]):
                        justifying = needed(sorted(kept))
                        break
                else:
                    raise Unsupported("no satisfiable set of assertions was found that implies the input clause")
        stated = [declarations] + ["(assert %s)" % assertion.sexpr() for assertion in justifying]
    else:
        stated = [_sexpr_text(entry) for entry in header if entry[0] in ("declare-sort", "define-sort")
                  or (entry[0] in ("declare-fun", "declare-const") and entry[-1] != "Proof")]
        stated += ["(assert %s)" % _sexpr_text(formula(clause)) for clause in premises]
    stated += ["(assert %s)" % _sexpr_text(expand(claim)) for claim in claims]
    log = [_sexpr_text(entry) for entry in header]
    log += ["(assume %s)" % " ".join(_sexpr_text(literal) for literal in clause) for clause in premises]
    if kind == "assume" or tseitin:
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
        why = "an input clause of Z3's CNF; the test derives it from %s" % (
            "one assertion of the case" if len(justifying) == 1 else
            "the %d assertions of the case that imply it together (Z3 left out the literals that "
            "its units refute)" % len(justifying))
        given = [_readable(assertion) for assertion in justifying]
    elif step[-1] == "rup":
        why = "rup: the clause follows by unit propagation from earlier clauses of the log"
        given = _readable_smt([_sexpr_text(formula(clause)) for clause in premises], declarations)
    else:
        hint = expand(hint)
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


def _choose(candidates, exhaustive=()):
    """The steps to test, chosen per test so that each test stands alone: up to INSTANCES per
    class, the smallest, unless the fixture opts in to every distinct step.
    candidates: (class, test, step, size)."""
    chosen, seen, picked = [], set(), Counter()
    for kind, test, step, size in sorted(candidates, key=lambda item: (item[1], item[0], item[3])):
        # step: (context, proof step) or (source, entries, definitions, index)
        text = step[1].sexpr() if hasattr(step[1], "sexpr") else step[-1]
        if (test in exhaustive or picked[test, kind] < INSTANCES) and (test, text) not in seen:
            seen.add((test, text))
            picked[test, kind] += 1
            chosen.append((kind, test, step))
    return chosen


def _legacy_steps(row, steps):
    """The steps of a legacy proof that belong to a row (a hypothesis through its lemma)."""
    if row["kind"] == z3.Z3_OP_PR_HYPOTHESIS:
        return [step for step in steps.get("lemma", [])
                if any(node.decl().kind() == z3.Z3_OP_PR_HYPOTHESIS for node in _subproof(step))]
    return steps.get(row["key"], [])


def collect(rows, selected=None):
    """Solve the inputs of the rows' tests (those named SLUG/TEST in selected, if given). Returns
    {row key: [(class, test, step, size)]} (a step is (context, proof step) on the legacy rows,
    (source, entries, definitions, index) on the clause-log rows), {row key: {test: why it misses
    its rule}}, and the rules no row lists."""
    candidates, missed, unlisted = OrderedDict(), OrderedDict(), Counter()
    for row in rows:
        found, misses = [], OrderedDict()
        for name, path in tests(row).items():
            if selected is not None and "%s/%s" % (row["slug"], name) not in selected:
                continue
            source = (path / INPUT).read_text(encoding="utf-8")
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
            except (ValueError, z3.Z3Exception, proof_certificate.ProofExportError) as error:
                misses[name] = "Z3 gives no proof: %s" % str(error)[:200]
                continue
            if not steps:
                misses[name] = "Z3's proof does not use %s" % row["key"]
            found += steps
        candidates[row["key"]], missed[row["key"]] = found, misses
    return candidates, missed, unlisted


def plan(row, candidates, exhaustive=()):
    """The unit tests of a row: one entry per chosen step, mutant, and route."""
    jobs = []
    keep = row["kind"] in (z3.Z3_OP_PR_LEMMA, z3.Z3_OP_PR_HYPOTHESIS)
    for index, (kind, case, step) in enumerate(_choose(candidates, exhaustive)):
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
                    entry = dict(row=row["key"], index=index, test=case, route=route, mutant=mutant,
                                 conclusion=_sexpr_text(entries[position]), kind=kind, explanation=explained)
                    if failure:
                        entry["result"] = failure
                    elif skip:
                        entry["skip"] = skip
                    else:
                        entry["job"] = ("log-" + route, unit_source, unit_log, mutant)
                    jobs.append(entry)
            continue
        _, step = step
        conclusion = _conclusion(step)
        arithmetic_asserted = row["kind"] == z3.Z3_OP_PR_ASSERTED and (
            kind in ("atom over Int", "atom over Real")
            or (kind == "distinct" and z3.is_distinct(conclusion) and conclusion.num_args() == 2
                and z3.is_int(conclusion.arg(0)))
        )
        fragments = ("qf_lia", "qf_lra") if arithmetic_asserted else ("propositional",)
        verified = (
            row["kind"] == z3.Z3_OP_PR_ASSERTED and kind in ("atom over Bool", "or", "=>", "and", "iff", "ite", "xor")
        ) or (
            row["kind"] == z3.Z3_OP_PR_UNIT_RESOLUTION
            and kind in ("1 unit, to a clause", "2 units, to a clause", "1 unit, to false", "2 units, to false")
        )
        explanation = _explain_step(step, keep)
        for mutant in (False, True):
            entry = dict(row=row["key"], index=index, test=case,
                         conclusion=conclusion.sexpr(), mutant=mutant, kind=kind,
                         explanation=explanation)
            certificate = None
            try:
                source, certificate = isolate(step, keep, mutant)
                if mutant and _follows(source):
                    entry["skip"] = "the mutated claim still follows"
                else:
                    entry["job"] = ("proof", source, certificate, mutant)
            except (Unsupported, z3.Z3Exception) as error:
                entry["result"] = dict(outcome="UNSUPPORTED", by="exporter", detail=str(error)[:300])
            except proof_certificate.ProofExportError as error:
                entry["result"] = dict(outcome="UNSUPPORTED" if not mutant else "REJECTED",
                                       by="exporter", detail=str(error)[:300])
            jobs.append(dict(entry, route="scripts"))
            if (verified or arithmetic_asserted) and (certificate is None or certificate["fragment"] in fragments):
                checked = dict(entry, route="verified")
                if "job" in checked:
                    checked["job"] = ("proof-verified", source, certificate, mutant)
                jobs.append(checked)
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
    """The status of a rule over its routed instances, or N/A for unrouted legacy steps."""
    pairs = []
    for item in row["instances"]:
        result = _route(item, route)
        if result is None and row["group"] != CLAUSE_GROUP:
            continue
        result = result or {}
        pairs.append((result.get("outcome"), (result.get("mutant") or {}).get("outcome")))
    if not pairs and route == "verified" and row["group"] != CLAUSE_GROUP:
        return "N/A"
    return _row_status(pairs)


def classes(row):
    """The classes of a rule's steps, each with its status on both routes."""
    by_kind = OrderedDict()
    for item in row["instances"]:
        by_kind.setdefault(item["kind"], []).append(item)
    return [dict(kind=kind, status=route_status(dict(row, instances=items), "scripts"),
                 verified=route_status(dict(row, instances=items), "verified"), tests=len(items))
            for kind, items in sorted(by_kind.items())]


def campaign(jobs=4, keys=None, selected=None):
    """Check the unit tests of the rows (all, or those keyed by keys; only the tests named
    SLUG/TEST in selected, if given) on both routes; return the results and the rules no row
    lists."""
    rows = [row for row in ROWS if (keys is None or row["key"] in keys)
            and (selected is None or any(name.split("/")[0] == row["slug"] for name in selected))]
    candidates, missed, unlisted = collect(rows, selected)
    shared = shared_inputs()
    fixtures = {
        row["key"]: {name: spec(path) for name, path in tests(row).items()
                     if selected is None or "%s/%s" % (row["slug"], name) in selected}
        for row in rows
    }
    entries = [entry for row in rows
               for entry in plan(row, candidates[row["key"]],
                                 {name for name, test in fixtures[row["key"]].items() if test.get("sample_all")})]
    work = [entry for entry in entries if "job" in entry]
    # The first Lean check builds the Lean project; the workers then skip the build.
    first = next((entry for entry in work if entry["job"][0] == "proof"), None)
    if first:
        first["result"] = check(first["job"])
    os.environ["Z3_LEAN_SKIP_BUILD"] = "1"
    rest = [entry for entry in work if "result" not in entry]
    if jobs == 1:
        for entry in rest:
            entry["result"] = check(entry["job"])
    elif rest:
        with ProcessPoolExecutor(max_workers=jobs) as workers:
            for entry, result in zip(rest, workers.map(check, [entry["job"] for entry in rest])):
                entry["result"] = result
    results = []
    for row in rows:
        instances = {}
        for entry in entries:
            if entry["row"] != row["key"]:
                continue
            item = instances.setdefault(entry["index"], dict(test=entry["test"], kind=entry["kind"],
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
                      missed=missed[row["key"]], instances=instances)
        result["tests"] = [dict(name=name, description=test.get("description", ""),
                                expect=test.get("expect") or {}, observed=observed(result, name),
                                problems=problems(result, name, test.get("expect"),
                                                  test.get("verified_instances", ()),
                                                  test.get("required_classes", ())),
                                shared_with=shared.get("%s/%s" % (row["slug"], name), []))
                           for name, test in fixtures[row["key"]].items()]
        result["status"] = route_status(result, "scripts")
        result["verified"] = route_status(result, "verified")
        result["classes"] = classes(result)
        results.append(result)
    return results, dict(unlisted)


def observed(row, name):
    """The statuses one test reached: {route: {class: status}} over the routes that apply."""
    items = [item for item in row["instances"] if item["test"] == name]
    out = OrderedDict()
    for route in ROUTES:
        by_kind = OrderedDict()
        for kind in sorted({item["kind"] for item in items}):
            status = route_status(dict(row, instances=[item for item in items if item["kind"] == kind]), route)
            if status != "N/A":
                by_kind[kind] = status
        if by_kind:
            out[route] = by_kind
    return out


_RANK = {"ACCEPT": 2, "PARTIAL": 1}


def problems(row, name, expect, verified_instances=(), required_classes=()):
    """Why a test does not meet its test.json: it misses its rule, a mutant was accepted, or a
    required class or verified instance was absent or did not meet its checker expectation."""
    if name in (row.get("missed") or {}):
        return ["%s: %s" % (name, row["missed"][name])]
    found, out = observed(row, name), []
    for kind in sorted(set(required_classes) - found.get("scripts", {}).keys()):
        out.append("%s: expected a proof step of class %s" % (name, kind))
    for route, by_kind in found.items():
        out += ["%s, %s / %s: UNSOUND, a mutant was accepted" % (name, route, kind)
                for kind, status in by_kind.items() if status == "UNSOUND"]
    for route, by_kind in sorted((expect or {}).items()):
        for kind, wanted in sorted(by_kind.items()):
            got = found.get(route, {}).get(kind)
            if got is None:
                out.append("%s, %s / %s: expected %s, but the input has no step of this class"
                           % (name, route, kind, wanted))
            elif _RANK.get(got, 0) < _RANK.get(wanted, 0):
                details = [((_route(item, route) or {}).get("outcome"), ((_route(item, route) or {}).get("detail") or "")[:200])
                           for item in row["instances"] if item["test"] == name and item["kind"] == kind]
                out.append("%s, %s / %s: expected %s, got %s %s" % (name, route, kind, wanted, got, details))
    for conclusion in verified_instances:
        results = [item.get("verified") or {} for item in row["instances"]
                   if item["test"] == name and item["conclusion"] == conclusion]
        if not results:
            out.append("%s, verified instance %s: missing" % (name, conclusion))
        for result in results:
            mutant = result.get("mutant") or {}
            if (result.get("outcome"), result.get("by")) != ("ACCEPTED", "z3check") or \
                    mutant.get("outcome") != "REJECTED" or mutant.get("by") not in ("normalizer", "z3check"):
                out.append("%s, verified instance %s: expected acceptance by z3check and a rejected mutant, "
                           "got %s / %s" % (name, conclusion, result or "not routed", mutant or "not routed"))
    return out


def record(rows, names=None, lower=False):
    """Write the observed statuses of rows' tests (those named SLUG/TEST in names, if given) into
    their test.json; an expectation is only raised unless lower. Returns the changed test names."""
    changed = []
    for row in rows:
        for test in row.get("tests") or []:
            name = "%s/%s" % (row["slug"], test["name"])
            if names and name not in names:
                continue
            path = TEST_DIR / row["slug"] / test["name"]
            data = spec(path)
            expect = data.get("expect") or {}
            new = {route: dict(by_kind) for route, by_kind in expect.items()} if not lower else {}
            for route, by_kind in test["observed"].items():
                for kind, status in by_kind.items():
                    if status not in _RANK:  # only what a test guards: ACCEPT, PARTIAL
                        continue
                    old = new.setdefault(route, {}).get(kind)
                    if old is None or lower or _RANK.get(status, 0) > _RANK.get(old, 0):
                        new[route][kind] = status
            new = OrderedDict((route, OrderedDict(sorted(new[route].items()))) for route in ROUTES if new.get(route))
            if new != expect:
                data["expect"] = new
                (path / SPEC).write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
                changed.append(name)
    return changed


def probe(source):
    """What an input makes Z3 use, without Lean: {rule key: Counter(class: steps)} over both proof
    formats, and the number of steps of the legacy proof and entries of the clause log. A rule that
    no row lists is keyed by its own name. For writing a test aimed at one rule and class."""
    used, sizes = OrderedDict(), {}
    _, by_rule = solve(source)
    sizes["legacy steps"] = sum(len(steps) for steps in by_rule.values())
    for row in ROWS:
        if row["group"] != CLAUSE_GROUP:
            steps = _legacy_steps(row, by_rule)
            if steps:
                used[row["key"]] = Counter(classify(step) for step in steps)
    for key, steps in by_rule.items():
        if key not in {row["key"] for row in ROWS}:
            used[key] = Counter({"(not in the catalog)": len(steps)})
    entries, _, by_log, _ = _log_steps(source)
    sizes["clause log entries"] = len(entries)
    for key, members in by_log.items():
        used[key] = Counter(kind for kind, _ in members)
    return used, sizes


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

# The colors of the rule figure.
_BACKGROUND, _TEXT, _MUTED, _RING = "#111827", "#e5e7eb", "#94a3b8", "#64748b"
_CORE = {"ACCEPT": "#34d399", "PARTIAL": "#fb923c", "FAIL": "#f87171", "UNSOUND": "#f87171",
         "UNSUPPORTED": "#c084fc", "NO CASE": None, "N/A": "#374151"}
_ROUTE_NAMES = {"scripts": "scripts (proof_to_lean.py + Lean kernel)",
                "verified": "verified checker (z3check)"}


def _test_status(test, route):
    """The status of one unit test on a route, over the classes of its rule's steps in its input."""
    statuses = set(((test.get("observed") or {}).get(route) or {}).values())
    if not statuses:
        return None
    if "UNSOUND" in statuses:
        return "UNSOUND"
    if statuses == {"ACCEPT"}:
        return "ACCEPT"
    if statuses & {"ACCEPT", "PARTIAL"}:
        return "PARTIAL"
    return "UNSUPPORTED" if statuses == {"UNSUPPORTED"} else "FAIL"


def _count(rows, targeted=None):
    """The unit tests of rows; with targeted, those whose input no other rule's test shares."""
    return sum(1 for row in rows for test in row.get("tests") or []
               if targeted is None or not test.get("shared_with"))


def _rule_tooltip(row):
    """The hover text of a rule: what it proves, its status per route, its classes and tests."""
    lines = ["%s: %s" % (row["key"], row["description"]), "Group: %s" % row["group"],
             "Scripts: %s; verified checker: %s" % (row["status"], row.get("verified", "N/A"))]
    if not row.get("tests"):
        lines.append("No unit test makes Z3 use this rule yet: add one to %s/%s/TEST/."
                     % (_shown(TEST_DIR), row.get("slug", slug(row["key"]))))
        return "\n".join(lines)
    if row.get("classes"):
        lines.append("Classes of its steps (scripts / verified, steps):")
        lines += ["  %s: %s / %s, %d" % (entry["kind"], entry["status"], entry["verified"], entry["tests"])
                  for entry in row["classes"]]
    lines.append("Unit tests (scripts / verified):")
    for test in row["tests"]:
        lines.append("  %s/%s: %s / %s%s%s" % (
            row["slug"], test["name"], _test_status(test, "scripts") or "-", _test_status(test, "verified") or "-",
            "; input shared with %d other rules" % len(test["shared_with"]) if test.get("shared_with") else "",
            "; DOES NOT MEET test.json" if test.get("problems") else ""))
    return "\n".join(lines)


def _test_tooltip(row, test, route):
    """The hover text of one unit test on one route: its input, classes, steps and outcomes."""
    lines = ["Unit test %s/%s (rule %s)" % (row["slug"], test["name"], row["key"]),
             "Input: %s/%s/%s/%s" % (_shown(TEST_DIR), row["slug"], test["name"], INPUT)]
    if test.get("description"):
        lines.append("Exercises: %s" % test["description"])
    if test.get("shared_with"):
        lines.append("Shared input, not aimed at this rule: also %s" % ", ".join(test["shared_with"]))
    lines.append("Route: %s: %s" % (_ROUTE_NAMES[route], _test_status(test, route) or "-"))
    expect = (test.get("expect") or {}).get(route) or {}
    for kind, status in ((test.get("observed") or {}).get(route) or {}).items():
        lines.append("  %s: %s%s" % (kind, status, " (expects %s)" % expect[kind] if kind in expect else ""))
        for item in row["instances"]:
            if item["test"] != test["name"] or item["kind"] != kind:
                continue
            result = _route(item, route) or {}
            claim = (item.get("explanation") or {}).get("claim") or item["conclusion"]
            mutant = (result.get("mutant") or {}).get("outcome", "-")
            lines.append("    step %s: %s, mutant %s" % (claim[:110], (result.get("outcome") or "-").lower(),
                                                       mutant.lower()))
            if result.get("outcome") != "ACCEPTED" and result.get("detail"):
                lines.append("      " + result["detail"][:160])
    for problem in test.get("problems") or []:
        lines.append("DOES NOT MEET test.json: " + problem[:300])
    return "\n".join(lines)


def _half(x, y, radius, side, fill):
    """The left (side -1) or right (side 1) half of a disk."""
    return ('<path d="M%.1f %.1fa%d %d 0 0 %d 0 %d Z" fill="%s"/>'
            % (x, y - radius, radius, radius, 0 if side < 0 else 1, 2 * radius, fill))


def _short(key):
    """A rule's label under its core: the key without the prefix its group already says."""
    for prefix in ("th-lemma arith ", "log "):
        if key.startswith(prefix):
            return key[len(prefix):]
    return "no hint" if key == "th-lemma arith" else key


_CELL, _ROW_HEIGHT, _CORE_RADIUS, _PANEL = 84, 66, 11, 420


def _link(row, content, test=None, label=None):
    """content as a link to a rule's directory of unit tests, or to one unit test's; the legend's
    sample rule has no directory. label is the link's accessible name where its content has no
    or shortened text (the page's script removes the <title> elements)."""
    if not row["slug"]:
        return content
    url = "/".join([TESTS_URL, row["slug"]] + ([test["name"]] if test else []))
    name = ' aria-label="%s"' % html.escape(label) if label else ""
    return '<a href="%s" target="_blank"%s>%s</a>' % (html.escape(url), name, content)


def _rule_core(x, y, row):
    """One inference rule: a core split by route, its unit tests as dots beside each half, its name."""
    parts = ['<g data-rule="%s"><title>%s</title>' % (html.escape(row["key"]), html.escape(_rule_tooltip(row))),
             '<rect x="%.1f" y="%.1f" width="%d" height="%d" fill="%s" fill-opacity="0"/>'
             % (x - _CELL / 2, y - _CORE_RADIUS - 8, _CELL, _ROW_HEIGHT - 4, _BACKGROUND)]
    r = _CORE_RADIUS
    if not row.get("tests"):
        parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="none" stroke="%s" stroke-width="1.1" '
                     'stroke-dasharray="2 2"/>' % (x, y, r, _RING))
    else:
        for side, status in ((-1, row["status"]), (1, row.get("verified", "N/A"))):
            parts.append(_half(x, y, r, side, _CORE.get(status) or _BACKGROUND))
        ring = "#ffffff" if "UNSOUND" in (row["status"], row.get("verified")) else _MUTED
        parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="none" stroke="%s" stroke-width="0.6"/>'
                     % (x, y, r, ring))
        parts.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="0.8"/>'
                     % (x, y - r, x, y + r, _BACKGROUND))
    parts.append('<text x="%.1f" y="%.1f" font-size="10" text-anchor="middle" fill="%s">%s</text>'
                 % (x, y + r + 14, _TEXT, html.escape(_short(row["key"])[:17])))
    parts.append("</g>")
    tests = row.get("tests") or []
    if tests:
        parts = [_link(row, "".join(parts), label="%s: scripts %s, verified checker %s"
                       % (row["key"], row["status"], row.get("verified", "N/A")))]
    for side, route in ((-1, "scripts"), (1, "verified")):
        shown = [(test, _test_status(test, route)) for test in tests]
        shown = [(test, status) for test, status in shown if status]
        count = len(shown)
        # Each dot has a larger transparent target, up to halfway to the next dot: a wider one
        # would take the clicks on its neighbor.
        target = min(3.5, (r + 4.5) * math.sin(math.pi / (2 * count))) if count else 0
        for k, (test, status) in enumerate(shown):
            # spread over the half circle of the route, from top to bottom
            angle = math.pi / 2 - (k + 0.5) * math.pi / count if count else 0
            dx, dy = (r + 4.5) * math.cos(angle) * side, -(r + 4.5) * math.sin(angle)
            stroke = ' stroke="#ffffff" stroke-width="0.8"' if test.get("problems") else ""
            parts.append(_link(row, '<g data-rule="%s"><title>%s</title><circle cx="%.1f" cy="%.1f" r="%.2f" fill="%s" '
                         'fill-opacity="0"/><circle cx="%.1f" cy="%.1f" r="1.9" fill="%s"%s/></g>'
                         % (html.escape("%s/%s %s" % (row["slug"], test["name"], route)),
                            html.escape(_test_tooltip(row, test, route)), x + dx, y + dy, target, _BACKGROUND,
                            x + dx, y + dy, _CORE.get(status) or _RING, stroke), test,
                               "%s/%s, %s: %s" % (row["slug"], test["name"], _ROUTE_NAMES[route], status)))
    return parts


def _legend(y):
    """A drawn key: a sample rule with its halves and unit tests labeled, then the colors."""
    sample = dict(key="rule", status="ACCEPT", verified="PARTIAL",
                  tests=[dict(name="a", observed=dict(scripts={"c": "ACCEPT"}, verified={"c": "ACCEPT"})),
                         dict(name="b", observed=dict(scripts={"c": "ACCEPT"}, verified={"c": "FAIL"}))],
                  slug="", description="", group="", instances=[], classes=[])
    parts = _rule_core(44, y, sample)
    text = [("One core per inference rule of the catalog, labeled with its name and clustered by group "
             "(hover it for its classes and tests, click it for their directory)."),
            ("Left half: the scripts route, proof_to_lean.py writes a Lean proof and Lean's kernel checks it. "
             "Right half: the verified checker z3check, proved sound in Lean."),
            ("Dots: the rule's unit tests, one per test directory, beside the half of their route "
             "(hover one for its steps, click it for its input); white ring: does not meet its test.json.")]
    for i, line in enumerate(text):
        parts.append('<text x="%d" y="%d" font-size="14" fill="%s">%s</text>'
                     % (84, y - 14 + 19 * i, _TEXT, html.escape(line)))
    swatches = [("ACCEPT: every step checks, every mutant rejected", _CORE["ACCEPT"]),
                ("PARTIAL", _CORE["PARTIAL"]), ("UNSUPPORTED", _CORE["UNSUPPORTED"]), ("FAIL", _CORE["FAIL"]),
                ("not applicable", _CORE["N/A"]), ("no unit test yet", None)]
    cx, sy = 30, y + 58
    for label, color in swatches:
        if color:
            parts.append('<circle cx="%d" cy="%d" r="6" fill="%s"/>' % (cx, sy - 5, color))
        else:
            parts.append('<circle cx="%d" cy="%d" r="6" fill="none" stroke="%s" stroke-dasharray="2 2"/>'
                         % (cx, sy - 5, _RING))
        parts.append('<text x="%d" y="%d" font-size="14" fill="%s">%s</text>' % (cx + 11, sy, _TEXT, label))
        cx += 34 + sum(9.6 if c.isupper() else 7.2 for c in label)
    return parts


def picture(data):
    """A static SVG figure: one core per inference rule, labeled
    and clustered by group. The left half of a core is the scripts route, the right half the
    verified checker; the dots beside each half are the rule's unit tests on that route."""
    rows = data["rows"]
    groups = OrderedDict()
    for row in rows:
        groups.setdefault(row["group"], []).append(row)
    per_line = _PANEL // _CELL
    columns, top = 3, 278
    # A group of many rules (the clause log) takes a whole line of the figure.
    wide = {group for group, members in groups.items() if len(members) > 3 * per_line}
    lines, line = [], []
    for group, members in groups.items():
        span = columns if group in wide else 1
        if sum(s for _, _, s in line) + span > columns:
            lines.append(line)
            line = []
        line.append((group, members, span))
    if line:
        lines.append(line)
    parts, y0 = [], top
    for line in lines:
        heights = []
        x0 = 24
        for group, members, span in line:
            fit = per_line * span + (span - 1)
            scripts = sum(row["status"] == "ACCEPT" for row in members)
            applicable = [row for row in members if row.get("verified", "N/A") != "N/A"]
            verified = sum(row.get("verified") == "ACCEPT" for row in applicable)
            tested = sum(bool(row.get("tests")) for row in members)
            parts.append('<text x="%d" y="%d" font-size="17" fill="%s">%s</text>'
                         % (x0, y0, _TEXT, html.escape(group)))
            parts.append('<text x="%d" y="%d" font-size="12" fill="%s">%d rules (%d tested), %d tests (%d aimed); '
                         'accept: scripts %d, verified %s</text>'
                         % (x0, y0 + 20, _MUTED, len(members), tested, _count(members), _count(members, True),
                            scripts,
                            "%d/%d" % (verified, len(applicable)) if applicable else "n/a"))
            for index, row in enumerate(members):
                x = x0 + _CELL / 2 + (index % fit) * _CELL
                y = y0 + 52 + (index // fit) * _ROW_HEIGHT
                parts += _rule_core(x, y, row)
            heights.append(52 + math.ceil(len(members) / fit) * _ROW_HEIGHT + 14)
            x0 += span * _PANEL
        y0 += max(heights)
    width = 24 * 2 + columns * _PANEL
    height = y0 + 4

    def tally(route):
        counts = summarize(rows, route)
        return ", ".join("%d %s" % (counts[status], status.lower()) for status in STATUS_ORDER if counts[status])

    head = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" role="group" '
        'aria-labelledby="title description">' % (width, height, width, height),
        '<title id="title">Lean Proof Checker: Z3 inference rules checked in Lean</title>',
        '<desc id="description">One core per inference rule, labeled and clustered by group. Left half: the '
        'scripts route; right half: the verified checker. Green ACCEPT, orange PARTIAL, purple UNSUPPORTED, '
        'red FAIL, dark gray not applicable, dashed: no unit test yet. Dots: the rule\'s unit tests, beside '
        'the half of their route.</desc>',
        '<rect width="100%%" height="100%%" fill="%s"/>' % _BACKGROUND,
        '<g font-family="sans-serif">',
        '<text x="24" y="34" font-size="24" fill="%s">Lean Proof Checker: Z3 inference rules checked in Lean</text>' % _TEXT,
        '<text x="24" y="62" font-size="15" fill="%s">Round %s: %d inference rules, %d with a unit test; %d unit '
        'tests, %d aimed at their rule, %d with an input shared by several rules.</text>'
        % (_TEXT, html.escape(data["round"]), len(rows), sum(bool(row.get("tests")) for row in rows),
           _count(rows), _count(rows, True), _count(rows) - _count(rows, True)),
        '<text x="24" y="84" font-size="15" fill="%s">Rules on the scripts route: %s.</text>' % (_TEXT, tally("scripts")),
        '<text x="24" y="106" font-size="15" fill="%s">Rules on the verified checker: %s.</text>'
        % (_TEXT, tally("verified")),
    ] + _legend(156)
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


def _status_cell(status):
    color = _CORE.get(status)
    style = "background:%s" % color if color else "border:1px dashed %s;box-sizing:border-box" % _RING
    return '<td><span class="s" style="%s"></span>%s</td>' % (style, html.escape(status))


def rule_table(data):
    """One HTML table row per inference rule: its status per route, classes, and unit tests."""
    out = ['<table id="rules"><thead><tr><th>Rule</th><th>Group</th><th>What it proves</th><th>Scripts</th>'
           '<th>Verified checker</th><th>Classes accepted (scripts / verified)</th><th>Unit tests</th></tr></thead><tbody>']
    for row in data["rows"]:
        kinds = row.get("classes") or []
        applicable = [entry for entry in kinds if entry["verified"] != "N/A"]
        tests = [_link(row, "<code%s>%s</code>", test) % (
                     ' class="bad" title="%s"' % html.escape("; ".join(test["problems"])) if test.get("problems")
                     else ' class="shared" title="%s"' % html.escape("input shared with " + ", ".join(test["shared_with"]))
                     if test.get("shared_with") else "", html.escape(test["name"]))
                 for test in row.get("tests") or []]
        out.append("<tr><td><code>%s</code></td><td>%s</td><td>%s</td>%s%s<td>%s</td><td>%s</td></tr>" % (
            html.escape(row["key"]), html.escape(row["group"]), html.escape(row["description"]),
            _status_cell(row["status"]), _status_cell(row.get("verified", "N/A")),
            ("%d/%d" % (sum(entry["status"] == "ACCEPT" for entry in kinds), len(kinds))
             + (" / %d/%d" % (sum(entry["verified"] == "ACCEPT" for entry in applicable), len(applicable))
                if applicable else "")) if kinds else "-",
            (("%d: " % len(tests)) + ", ".join(tests)) if tests else "none yet (<code>%s/%s/TEST/</code>)"
            % (html.escape(_shown(TEST_DIR)), html.escape(row["slug"]))))
    out.append("</tbody></table>")
    return "\n".join(out)


_TABLE_SCRIPT = """
const filter = document.getElementById("filter");
filter.addEventListener("input", () => {
  const words = filter.value.toLowerCase().split(/\\s+/).filter(Boolean);
  for (const row of document.querySelectorAll("#rules tbody tr")) {
    const text = row.textContent.toLowerCase();
    row.style.display = words.every(word => text.includes(word)) ? "" : "none";
  }
});
"""


def page(data):
    """The figure as a self-contained HTML page whose rules and unit tests show their details on
    hover, followed by a searchable table with one row per inference rule."""
    return "\n".join([
        "<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
        "<title>Lean Proof Checker: Z3 inference rules checked in Lean</title>",
        "<style>body{margin:0;background:%s;color:%s;font:14px/1.45 sans-serif}#tip{position:fixed;display:none;"
        "max-width:680px;padding:8px 10px;border-radius:6px;background:#1f2937;color:%s;border:1px solid %s;"
        "font:13px/1.4 ui-monospace,Menlo,monospace;white-space:pre-wrap;pointer-events:none}"
        "svg{display:block;max-width:100%%;height:auto}main{padding:0 24px 32px}"
        "table{border-collapse:collapse;width:100%%}th,td{text-align:left;vertical-align:top;padding:4px 8px;"
        "border-bottom:1px solid #374151}th{position:sticky;top:0;background:%s}"
        ".s{display:inline-block;width:10px;height:10px;border-radius:50%%;margin-right:6px}"
        "main a{color:inherit}code{font-size:12px}code.bad{color:#fca5a5;text-decoration:underline dotted}code.shared{color:%s}"
        "#filter{width:340px;padding:4px 8px;margin:8px 0 12px;background:#1f2937;color:%s;border:1px solid %s;"
        "border-radius:4px}</style>" % (_BACKGROUND, _TEXT, _TEXT, _RING, _BACKGROUND, _MUTED, _TEXT, _RING),
        "</head>", "<body>", picture(data), "<main>",
        "<h2>Inference rules</h2>",
        '<p>One row per inference rule of the catalog (<code>%s</code>); its unit tests are the directories '
        '<code>%s/SLUG/TEST/</code>, each an input (<code>input.smt2</code>) and what the test expects '
        '(<code>test.json</code>). Gray: a test whose input is shared with other rules\' tests, so not '
        'aimed at this rule (hover for which). Underlined in red: a unit test that does not meet its test.json '
        '(hover for why).</p>' % (html.escape(_shown(CATALOG)), html.escape(_shown(TEST_DIR))),
        '<input id="filter" type="search" placeholder="Filter rules: name, group, status, test">',
        rule_table(data), "</main>", '<div id="tip"></div>',
        "<script>%s%s</script>" % (_PAGE_SCRIPT, _TABLE_SCRIPT), "</body>", "</html>", ""])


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
             "[![Z3 proof rules checked in Lean](doc/lean-proof-checker/progress.svg)](%s)" % PUBLIC_PAGE,
             "",
             "Click the figure for the public page, where each rule and each dot leads to its unit tests.",
             "",
             "Each rule's unit tests are directories of their own, `%s/SLUG/TEST/` (an input, `input.smt2`, "
             "and what the test expects, `test.json`); within a rule, steps are "
             "split into classes by their shape: a rewrite by operator and theory, a theory lemma by "
             "arithmetic and size, a congruence by function, and so on. One core per class, clustered by "
             "group. The left half of a core is the "
             "scripts route, the right half the verified checker (dark gray where it does not apply); the small "
             "satellites on each side are the class's unit tests on that route; a dashed circle is a rule no "
             "test exercises yet. "
             "[`doc/lean-proof-checker/progress.html`](doc/lean-proof-checker/progress.html) is the same figure with hover "
             "details: a class's unit tests, their inputs and outcomes on both routes, and the reason a step "
             "does not check. GitHub shows HTML files as source and SVG files as plain images, so download "
             "the HTML file and open it in a browser. It is self-contained and makes no network requests."
             % data.get("test_dir", "lean/python/data/proof_checker/rules"),
             "",
             "| Status | Scripts | Verified checker |", "|---|---:|---:|"]
    lines += ["| %s | %d | %d |" % (status, scripts[status], verified[status]) for status in STATUS_ORDER]
    covered = sum(bool(row["instances"]) for row in rows)
    gaps = [row for row in rows if not row["instances"]]
    not_applicable = sum(row.get("verified", "N/A") == "N/A" for row in rows)
    lines += ["| not applicable | 0 | %d |" % not_applicable,
              "", "Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. "
              "**PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the "
              "route does not handle the formulas or the rule yet (for example quantifiers, or bit-vectors "
              "and constant arrays in the verified checker). **NO CASE**: no test makes Z3 use the "
              "rule yet, a gap of "
              "the catalog. "
              "**UNSOUND**: a mutant was accepted. The verified checker reads clause logs and selected "
              "legacy proof steps. Verified statuses count only the instances sent to that route.", "",
              "Coverage of the catalog: %d of %d inference rules have a unit test (%d tests: %d aimed at their "
              "rule, %d with an input shared by several rules); the scripts accept %d of the rules, the verified "
              "checker %d of the %d applicable rules." % (
                  covered, len(rows), _count(rows), _count(rows, True), _count(rows) - _count(rows, True),
                  scripts["ACCEPT"], verified["ACCEPT"], len(rows) - not_applicable), ""]
    if gaps:
        lines += ["Rules without a unit test (add one to `%s/SLUG/TEST/`): %s." % (
            data.get("test_dir", "lean/python/data/proof_checker/rules"),
            ", ".join("`%s` (`%s`)" % (row["key"], row.get("slug", slug(row["key"]))) for row in gaps)), ""]
    failing = [(row["slug"], problem) for row in rows for test in row.get("tests") or []
               for problem in test.get("problems") or []]
    lines += ["Unit tests that do not meet their `test.json`: %s." % ("; ".join(
        "`%s/%s`" % (slug_, _cell(problem)[:200]) for slug_, problem in failing) if failing else "none"), ""]
    for position, row in enumerate(rows):
        if position == 0 or rows[position - 1]["group"] != row["group"]:
            lines += ["### %s" % row["group"], "",
                      "| Rule | What it proves | Classes accepted | Scripts | Verified checker | "
                      "Unit tests, scripts | Unit tests, verified | Tests |",
                      "|---|---|---:|---|---|---|---|---|"]
        kinds = row.get("classes") or []
        lines.append("| `%s` | %s | %s | %s | %s | %s | %s | %s |" % (
            row["key"], _cell(row["description"]),
            "%d/%d" % (sum(entry["status"] == "ACCEPT" for entry in kinds), len(kinds)) if kinds else "-",
            row["status"], row.get("verified", "N/A"),
            _tests(row, "scripts"), _tests(row, "verified"),
            ", ".join(test["name"] for test in row.get("tests") or []) or "-"))
        if position + 1 == len(rows) or rows[position + 1]["group"] != row["group"]:
            members = [member for member in rows if member["group"] == row["group"]]
            lines += ["", "<details>",
                      "<summary>%d classes of steps in %s</summary>" % (
                          sum(len(member.get("classes") or []) for member in members), html.escape(row["group"])),
                      "", "| Rule | Class | Scripts | Verified checker | Steps | Tests |",
                      "|---|---|---|---|---:|---|"]
            for member in members:
                for entry in member.get("classes") or []:
                    fixtures = sorted({item["test"] for item in member["instances"]
                                       if item.get("kind") == entry["kind"]})
                    lines.append("| `%s` | %s | %s | %s | %d | %s |" % (
                        member["key"], _cell(entry["kind"]), entry["status"], entry["verified"],
                        entry["tests"], ", ".join(fixtures)))
            lines += ["", "</details>", ""]
    lines += ["<details>", "<summary>%d unit tests</summary>" % sum(len(row.get("tests") or []) for row in rows), "",
              "One row per test directory `SLUG/TEST`. Scripts and verified checker: classes of the rule's "
              "steps in the test's input that reach ACCEPT, of those observed. `test.json`: the classes it "
              "expects, and whether the test meets them.", "",
              "| Test | Rule | What it exercises | Input | Scripts | Verified checker | `test.json` |",
              "|---|---|---|---|---|---|---|"]

    def accepted(test, route):
        by_kind = (test.get("observed") or {}).get(route)
        return "%d/%d" % (sum(status == "ACCEPT" for status in by_kind.values()), len(by_kind)) if by_kind else "-"

    for row in rows:
        for test in row.get("tests") or []:
            expected = sum(len(by_kind) for by_kind in (test.get("expect") or {}).values())
            lines.append("| `%s/%s` | `%s` | %s | %s | %s | %s | %s |" % (
                row["slug"], test["name"], row["key"], _cell(test.get("description") or ""),
                "shared with %d" % len(test["shared_with"]) if test.get("shared_with") else "aimed",
                accepted(test, "scripts"), accepted(test, "verified"),
                ("%d classes, " % expected if expected else "") + ("FAILS" if test.get("problems") else "meets")))
    lines += ["", "</details>", ""]
    reasons = []
    for row in rows:
        for route in ROUTES:
            failed = [(item["test"], _route(item, route)) for item in row["instances"]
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
        raise ValueError("LeanProofChecker.md must contain one %s and one %s marker" % (START, END))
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
    look = commands.add_parser("probe", help="list the rules and classes an input makes Z3 use (no Lean)")
    look.add_argument("inputs", nargs="+", type=Path, help="SMT-LIB files")
    keep = commands.add_parser("record", help="write the statuses of results.json into the tests' test.json")
    keep.add_argument("--lower", action="store_true", help="also lower expectations (default: only raise)")
    keep.add_argument("tests", nargs="*", help="SLUG/TEST (default: every test)")
    commands.add_parser("report", help="regenerate LeanProofChecker.md and the picture from results.json")
    args = parser.parse_args(argv)
    if args.command == "run":
        build_z3check()
        rows, unlisted = campaign(args.jobs)
        now = datetime.now(timezone.utc).isoformat()
        data = dict(version=2, timestamp=now, round=args.round or now[:10], revision=_revision(),
                    z3_version="Z3 " + z3.get_version_string(), lean_version=_lean_version(),
                    test_dir=_shown(TEST_DIR), unlisted=unlisted, rows=rows)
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
        for row in rows:
            for test in row["tests"]:
                for problem in test["problems"]:
                    print("does not meet test.json: %s/%s" % (row["slug"], problem))
    elif args.command == "probe":
        for source in args.inputs:
            used, sizes = probe(source.read_text(encoding="utf-8"))
            print("%s: %s" % (source, ", ".join("%s %d" % item for item in sizes.items())))
            for key, kinds in used.items():
                print("  %s: %s" % (key, ", ".join("%s (%d)" % item for item in sorted(kinds.items()))))
    elif args.command == "record":
        data = json.loads(RESULTS.read_text(encoding="utf-8"))
        for name in record(data["rows"], set(args.tests) or None, args.lower):
            print("recorded", name)
        for row in data["rows"]:  # the report shows the tests against their new test.json
            for test in row["tests"]:
                fixture = spec(TEST_DIR / row["slug"] / test["name"])
                test["expect"] = fixture.get("expect") or {}
                test["problems"] = problems(row, test["name"], test["expect"],
                                            fixture.get("verified_instances", ()),
                                            fixture.get("required_classes", ()))
        RESULTS.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
        report()
    else:
        report()


if __name__ == "__main__":
    main()
