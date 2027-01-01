############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Rebuild sat.smt clause logs as native-style proof DAG certificates.
############################################
"""Turn a Z3 sat.smt clause log into the z3-native-proof-dag certificate format.

The log records the assumed clauses after simplification, every inferred
clause with its justification hint, and deletions. This module replays it
with exact bookkeeping: each assumption is tied back to an original assertion
by an explicit rewrite or conjunct selection, each hint becomes one theory
lemma over its own literals, and each reverse-unit-propagation step becomes a
resolution chain under temporary hypotheses. Nothing here verifies the
inferences; the Lean reconstructor does.
"""

from fractions import Fraction
import math
import numbers
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import warnings

import z3

from proof_certificate import (
    DagBuilder, ProofExportError, _ARITH_PREDICATES, _CNF_HINT, _COEFFICIENT_HINTS, _LITERAL_HINTS,
    _NO_PREPROCESSING, _TOKEN, _real_counterpart, array_leaf_sorts, bound_combination_refutes, constant_value,
    expand_polynomial, integer_divisor, integer_tightened, is_array_sort, is_carrier_sort, is_enumeration_sort,
    linear_combination_refutes, numeral_value, polynomial_refutation, RECOGNIZER_KINDS, SET_OPERATORS,
    enumeration_constructors, map_parameters, require_subset,
)


class TrimmedAwayError(ProofExportError):
    """A trimmed log lacks clauses the replay needs; the untrimmed log may have them (_Replay._nonlinear_lemma)."""


class TrimmedLog(str):
    """The text of a trimmed clause log (trim_clause_log), with the log it was cut from as `untrimmed`.

    Z3's trimmer keeps what the empty clause depends on and takes a lemma
    of the nonlinear solver for an axiom, while the replay derives the
    logged clause from the lemma and the unit clauses that make the
    lemma's other literals false: the trimmed log need not have those, and
    build_certificate then replays the untrimmed one.
    """

    def __new__(cls, text, untrimmed):
        log = super().__new__(cls, text)
        log.untrimmed = untrimmed
        return log


_NUMERAL = re.compile(r"^[0-9]+(\.[0-9]+)?$")
# The sort a log term's arguments take, for their numerals: an arithmetic
# operator passes its own on, div, mod, rem, and to_real take Int arguments,
# to_int and is_int Real ones (see _Terms.build).
_SAME_SORT_HEADS = ("+", "-", "*", "/", "abs")
_INT_ARGUMENT_HEADS = ("div", "mod", "rem", "to_real")
_REAL_ARGUMENT_HEADS = ("to_int", "is_int")
# Z3's own functions for a division by zero (of /, of div, and of mod and
# rem), and the operators whose application to a zero numeral is one (see
# _Terms.divides_by_zero).
_DIVISION_BY_ZERO_HEADS = ("/0", "div0", "mod0")
_DIVISION_HEADS = ("/", "div", "mod", "rem")
_ZERO = re.compile(r"^0+(\.0+)?$")
# Z3's set operators by the name the log prints: z3py's constructor and the
# number of sets it takes (proof_certificate.SET_OPERATORS).
_SET_HEADS = {name: (constructor, arity) for (name, arity), constructor in (
    (SET_OPERATORS[z3.Z3_OP_SET_UNION], z3.SetUnion), (SET_OPERATORS[z3.Z3_OP_SET_INTERSECT], z3.SetIntersect),
    (SET_OPERATORS[z3.Z3_OP_SET_DIFFERENCE], z3.SetDifference),
    (SET_OPERATORS[z3.Z3_OP_SET_COMPLEMENT], z3.SetComplement))}
# The hints of Z3's nonlinear solver: nla carries the literals of a lemma and
# a polynomial refutation over the solver's columns, nla-unsupported the
# literals alone or nothing. The literals are read (_Terms.hint): the lemma
# they deny is the logged clause before it lost the literals false at the
# base level. The refutation is not: the lemma, or the logged clause, is
# certified when a polynomial refutation of its literals is found again
# (_Replay._nonlinear_lemma, polynomial_facts), and not otherwise.
_NONLINEAR_HINTS = ("nla", "nla-unsupported")
# The th-lemma of a clause whose literals have a polynomial refutation.
_POLYNOMIAL_HINT = "nla"
_RESULTS = ("sat", "unsat", "unknown")
# What z3 prints when it stops at its -memory limit.
_OUT_OF_MEMORY = '(error "out of memory")'
# Logs of at least this many characters are trimmed before the replay. Trimming
# shrinks every real log measured (a 32 KB QF_UF log from 2,254 nodes to 389, a
# 695 KB one from 204,582 to 6,625) and costs one process launch; below it the
# log has a few dozen commands and the replay is instant.
_TRIM_THRESHOLD = 4096
# Resource limit of the bounded solver calls that tie assumed clauses to assertions.
_RLIMIT = 200000
# Up to this many assertion conjuncts, an assumed clause is checked against all
# of them; above it, only against those sharing a symbol (_candidate_sources).
_SEARCH_ALL_SOURCES = 64
# An and with more sources at and below it than this (the and itself, its
# conjuncts, and those of the ands nested in it, the nested ands counted
# too: 4,097 leaf conjuncts when the ands are binary) is never handed to a
# solver whole, in an equivalence or
# implication check or as a tracked assertion: asserting a deeply nested
# and costs Z3 time and memory that the resource limit of the check does
# not bound (one check of the 41,822 nested binary ands of QF_IDL
# PO4-10-PO4 took 24 s and 10 GB inside Z3_solver_assert; the cause,
# presumably the rewriter flattening the ands a level at a time, was not
# traced).
# Such an and is tied to a clause through its leaf conjuncts instead
# (_implying_leaves). The limit is far above what a check is known to
# decide (QF_IDL FISCHER6-4-ninc's assertion of 3,993 sources is the
# largest seen), so that certificates tied to an and keep their shape.
_CHECKED_CONJUNCTS = 8192
# An and with more sources than this is tied to a clause through the leaf
# conjuncts that imply it (_implying_leaves) before it is checked whole: a
# cnf lemma over the and grows with it, and Lean proves it by projecting
# every level the and nests. A link of a right-nested chain of n links got
# a lemma over the whole assertion, quadratic Lean text (122 MB at 1,000
# links, 2.9 MB over leaves) and one check of the assertion per clause.
# Only when no core is found (the leaves do not imply the clause, or the
# check is cut off) is the and checked whole. An and above
# _CHECKED_CONJUNCTS is never checked, and its leaves are tried as before,
# once: a clause whose leaves were tried that way skips this step.
_LEAF_FIRST_SOURCES = 64
# At most this many disjuncts of a leaf or cut under unit leaves
# (_cut_disjunction): their units and the or come first in the cnf lemma, and
# its direct proof (proof_to_lean._cut_disjunction_proof) takes these sources
# from the first chunk of the clause's definition. The cut disjuncts
# themselves may sit anywhere in the or.
_CUT_DISJUNCTS = 30
# Limits of every z3 run below unless the caller passes its own: seconds (-T)
# and megabytes (-memory). Z3 stops itself at either; a run that outlives its
# time limit by _LIMIT_GRACE seconds anyway is killed.
_TIME_LIMIT = 600
_MEMORY_LIMIT = 8192
_LIMIT_GRACE = 30
# Largest limits accepted (about 11.6 days and 4 TB). Above them the deadline
# overflows subprocess.run, -T overflows z3's 32-bit long on Windows, and
# -memory overflows z3's unsigned parameter (4294967295 MB already makes z3
# report out of memory at once).
_MAX_TIME_LIMIT = 10 ** 6
_MAX_MEMORY_LIMIT = 2 ** 22


def _limits(timeout, memory):
    """Return the whole seconds and megabytes of a z3 run, defaults filled in."""
    if timeout is None:
        seconds = _TIME_LIMIT
    elif isinstance(timeout, numbers.Real) and not isinstance(timeout, bool) and 0 < timeout <= _MAX_TIME_LIMIT:
        seconds = math.ceil(timeout)
    else:
        raise ValueError("timeout must be a positive number of seconds, at most %d" % _MAX_TIME_LIMIT)
    if memory is None:
        megabytes = _MEMORY_LIMIT
    elif isinstance(memory, numbers.Integral) and not isinstance(memory, bool) and 0 < memory <= _MAX_MEMORY_LIMIT:
        megabytes = int(memory)
    else:
        raise ValueError("memory must be a positive integer number of megabytes, at most %d" % _MAX_MEMORY_LIMIT)
    return seconds, megabytes


def _run_limited(z3_executable, arguments, timeout, memory, task):
    """Run z3 with arguments under time and memory limits.

    Raises subprocess.TimeoutExpired, carrying the time limit, when Z3 stops
    at it (it prints "timeout") or outlives it and is killed, and
    ProofExportError naming the limit when Z3 runs out of memory.
    """
    seconds, megabytes = _limits(timeout, memory)
    command = [str(z3_executable), "-T:%d" % seconds, "-memory:%d" % megabytes] + arguments
    try:
        run = subprocess.run(command, capture_output=True, text=True, timeout=seconds + _LIMIT_GRACE)
    except subprocess.TimeoutExpired:
        raise subprocess.TimeoutExpired(command, seconds) from None
    except OSError as error:
        raise ProofExportError("cannot run %s with %s: %s" % (task, z3_executable, error)) from error
    lines = [line.strip() for line in run.stdout.splitlines() if line.strip()]
    if lines and lines[-1] == "timeout":
        raise subprocess.TimeoutExpired(command, seconds)
    if _OUT_OF_MEMORY in run.stderr or _OUT_OF_MEMORY in lines:
        raise ProofExportError("%s exceeded the memory limit of %d MB" % (task, megabytes))
    return run


def run_clause_log(z3_executable, assertion_text, timeout=None, memory=None, options=()):
    """Solve with the sat.smt core and return the clause log text.

    timeout (seconds) and memory (megabytes) bound the z3 run, by default
    _TIME_LIMIT and _MEMORY_LIMIT; hitting either raises ProofExportError.
    options are NAME=VALUE parameters for the command line, such as a search
    heuristic. The problem file's set-option commands come after them, so
    they cannot change the proof-production options set there.
    """
    with tempfile.TemporaryDirectory(prefix="z3_clause_log_") as directory:
        log = os.path.join(directory, "proof.log")
        problem = os.path.join(directory, "input.smt2")
        Path(problem).write_text(
            '(set-option :sat.smt true)\n(set-option :solver.proof.log "%s")\n' % log
            + _NO_PREPROCESSING + assertion_text + "\n(check-sat)\n", encoding="utf-8")
        task = "the clause-log solver run"
        try:
            run = _run_limited(z3_executable, [*options, problem], timeout, memory, task)
        except subprocess.TimeoutExpired as error:
            raise ProofExportError("%s exceeded the time limit of %d s" % (task, error.timeout)) from None
        lines = [line.strip() for line in run.stdout.splitlines() if line.strip()]
        result = lines[-1] if lines else ""
        if result == "sat":
            raise ProofExportError("sat: no unsat proof exists")
        if result != "unsat":
            detail = result if result in _RESULTS else (run.stderr.strip() or result or "no output")[-500:]
            raise ProofExportError("the solver did not report unsat: %s" % detail)
        if not os.path.exists(log):
            raise ProofExportError("the solver did not write a clause log")
        return Path(log).read_text(encoding="utf-8")


def _sexpressions(text):
    """Parse the log into nested lists of tokens, one per top-level command."""
    stack, position = [[]], 0
    while position < len(text):
        match = _TOKEN.match(text, position)
        if match is None:
            raise ProofExportError("unsupported token in the clause log at character %d" % position)
        position = match.end()
        token = match.group()
        if token.isspace() or token.startswith(";"):
            continue
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ProofExportError("unbalanced clause log")
            closed = stack.pop()
            stack[-1].append(closed)
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ProofExportError("unterminated clause log")
    return stack[0]


def _dependency_numbers(sexpr):
    if (not isinstance(sexpr, list) or len(sexpr) < 2 or sexpr[0] != "deps"
            or any(not isinstance(value, str) or not value.isdecimal() for value in sexpr[1:])):
        raise ProofExportError("malformed clause dependency annotation")
    return int(sexpr[1]), tuple(int(value) for value in sexpr[2:])


# Commands of a trimmed log kept whatever the dependency closure.
_DECLARATION_COMMANDS = ("declare-sort", "declare-datatypes", "declare-fun")

# Skip flat subexpressions and runs of ordinary atoms in native code. Quoted
# tokens, comments and bit-vector numerals use the same lexer as replay.
_TRIMMED_PART = re.compile(r'\([^();"|#]*\)|[^\s();"|#][^();"|#]*|'
                           + _TOKEN.pattern + r'|(.)', re.DOTALL)
# The exact dependency spelling emitted by the trimmer.
_NATIVE_DEPS = re.compile(r'\(define-const ([^\s();"|#]+) Proof \(deps (\d+(?: \d+)*)\)\)')


def _trimmed_commands(text):
    """Yield the command span, head, definition or annotation name, and native number span."""
    position = 0
    while position < len(text):
        start = position
        match = _TOKEN.match(text, start)
        if match is None:
            raise ProofExportError("unsupported token in the clause log at character %d" % start)
        position = match.end()
        token = text[start]
        if token.isspace() or token == ";":
            continue
        if token == ")":
            raise ProofExportError("unbalanced clause log")
        if token != "(":
            raise ProofExportError("unsupported trimmed-log command at character %d" % start)
        if text.startswith("define-const ", position):
            native = _NATIVE_DEPS.match(text, start)
            if native:
                position = native.end()
                yield (start, position), "define-const", native[1], native.span(2)
                continue
        depth, head, tail = 1, None, None
        arity, definition_name = 0, None
        for part in _TRIMMED_PART.finditer(text, position):
            offset, end = part.span()
            token = text[offset]
            if part.lastindex:
                raise ProofExportError("unsupported token in the clause log at character %d" % offset)
            if token.isspace() or token == ";":
                continue
            if token == ")":
                depth -= 1
                if not depth:
                    position = end
                    if head is None:
                        raise ProofExportError("empty command in trimmed clause log")
                    name = None
                    if head == "define-const":
                        if arity != 3 or definition_name is None:
                            raise ProofExportError("malformed or duplicate trimmed-log definition")
                        name = definition_name
                    elif head in ("assume", "infer"):
                        name = _annotation_name(text, tail)
                    yield (start, end), head, name, None
                    break
                continue
            if depth == 1:
                if head is None:
                    header = _TOKEN.match(text, offset)
                    head = header.group()
                    if token != "(":
                        offset = header.end()
                if head == "define-const":
                    if token == "(":
                        arity += 1
                    else:
                        # A batched span can contain several top-level atoms.
                        for atom in _TOKEN.finditer(text, offset, end):
                            if not text[atom.start()].isspace():
                                if arity == 0:
                                    definition_name = atom.group()
                                arity += 1
                tail = (offset, end) if token != "(" and offset < end else None
            if token == "(" and end == offset + 1:
                depth += 1
        else:
            raise ProofExportError("unterminated clause log")


def _annotation_name(text, tail):
    if tail is not None:
        start, end = tail
        if text[start] in '"|':
            return text[start:end]
        while start < end and text[end - 1].isspace():
            end -= 1
        offset = end
        while start < offset and not text[offset - 1].isspace():
            offset -= 1
        if offset < end:
            return text[offset:end]
    raise ProofExportError("missing trimmed-log dependency annotation")


def _dependency_core(text):
    """Select the final empty clause's dependency closure, keeping proof hints."""
    def parse(span):
        start, end = span
        return _sexpressions(text[start:end])[0]

    def native_numbers(span):
        start, end = span
        return text[start:end].split()

    definitions, native_definitions, entries = {}, {}, {}
    declarations = []
    last = None
    for span, head, name, numbers_span in _trimmed_commands(text):
        if head == "define-const":
            if name in definitions:
                raise ProofExportError("malformed or duplicate trimmed-log definition")
            definitions[name] = span
            if numbers_span is not None:
                native_definitions[span] = numbers_span
        elif head in ("assume", "infer"):
            definition = definitions.get(name)
            if definition is None:
                raise ProofExportError("undefined trimmed-log dependency annotation")
            numbers_span = native_definitions.get(definition)
            if numbers_span is not None:
                numbers = map(int, native_numbers(numbers_span))
                ident, dependencies = next(numbers), tuple(numbers)
            else:
                command = parse(definition)
                if command[2] != "Proof":
                    raise ProofExportError("undefined trimmed-log dependency annotation")
                ident, dependencies = _dependency_numbers(command[3])
            if ident in entries:
                raise ProofExportError("duplicate clause dependency identifier")
            entries[ident] = span, dependencies
            last = ident
        elif head in _DECLARATION_COMMANDS:
            declarations.append(span)
        else:
            raise ProofExportError("unsupported trimmed-log command: %s" % head)
    final = parse(entries[last][0]) if last is not None else []
    if len(final) != 3 or final[0] != "infer":
        raise ProofExportError("trimmed clause log has no final empty clause")
    needed, visiting, ordered, pending = set(), set(), [], [(last, False)]
    while pending:
        ident, expanded = pending.pop()
        if expanded:
            visiting.remove(ident)
            needed.add(ident)
            ordered.append(ident)
        elif ident not in needed:
            if ident not in entries:
                raise ProofExportError("undefined clause dependency: %d" % ident)
            if ident in visiting:
                raise ProofExportError("cyclic clause dependencies")
            visiting.add(ident)
            pending.append((ident, True))
            pending.extend((dep, False) for dep in reversed(entries[ident][1]))
    preamble, clauses = {span: _text(parse(span)) for span in declarations}, []
    for ident in ordered:
        command = parse(entries[ident][0])
        clauses.append(_text(command))
        pending = command[:]
        while pending:
            part = pending.pop()
            if isinstance(part, list):
                pending.extend(part)
            elif part in definitions:
                definition = definitions[part]
                if definition in preamble:
                    continue
                numbers_span = native_definitions.get(definition)
                if numbers_span is None:
                    alias = parse(definition)
                    preamble[definition] = _text(alias)
                    pending.append(alias[3])
                else:
                    start, end = definition
                    preamble[definition] = text[start:end]
                    # Preserve the generic walk's lookup of every body token.
                    pending.append("deps")
                    pending.extend(native_numbers(numbers_span))
    result = [preamble[span] for span in sorted(preamble)]
    return "\n".join(result + clauses) + "\n"


def trim_clause_log(z3_executable, text, timeout=None, memory=None):
    """Reduce large logs with untrusted native dependencies; replay checks every retained step.

    Trimming only shortens the replay. When the trimmer reports an error (it
    rejects an inference it cannot derive by unit propagation) or writes a
    dependency graph the replay cannot use, the untrimmed log is returned
    with a warning, and the replay checks every step of it instead. A
    trimmed log is returned as a TrimmedLog, which keeps the untrimmed text
    for the replay that needs a clause the trimmer dropped
    (build_certificate). timeout
    (seconds) and memory (megabytes) bound the trimmer, by default
    _TIME_LIMIT and _MEMORY_LIMIT; it stopping at the time limit raises
    subprocess.TimeoutExpired, at the memory limit ProofExportError.
    """
    if len(text) < _TRIM_THRESHOLD:
        return text
    with tempfile.TemporaryDirectory(prefix="z3_clause_trim_") as directory:
        source = Path(directory) / "proof.smt2"
        source.write_text(text, encoding="utf-8")
        run = _run_limited(z3_executable, ["-smt2", "solver.proof.trim=true", str(source)], timeout, memory,
                           "native proof trimming")
        if run.returncode or "(error" in run.stdout:
            failure = "exited with status %d" % run.returncode if run.returncode else "reported an error"
            warnings.warn("native proof trimming %s, replaying the untrimmed log: %s"
                          % (failure, (run.stderr + run.stdout)[-2000:]), RuntimeWarning)
            return text
        if run.stderr.strip():
            warnings.warn("native proof trimming diagnostics:\n" + run.stderr[-2000:], RuntimeWarning)
        try:
            return TrimmedLog(_dependency_core(run.stdout), text)
        except ProofExportError as error:
            warnings.warn("native proof trimming wrote an unusable log, replaying the untrimmed log: %s"
                          % error, RuntimeWarning)
            return text


def _symbol(token):
    if token.startswith("|") and token.endswith("|") and len(token) >= 2:
        return token[1:-1]
    return token


def _epsilon_witness(terms, name, sort):
    """The input constant that stands for the array solver's index epsilon!<n> of `sort`.

    For an index sort of unknown cardinality the array solver relates an
    array's default to its value at a fresh index, default(A) = A[epsilon],
    and instantiates its read-over-write axioms there. The log keeps only
    those instances, such as i = epsilon or store(a, i, e)[epsilon] =
    a[epsilon]: lemmas that hold at every index, about a constant no input
    assertion mentions. Reading the constant as one of the input's (the first
    by name) keeps every such lemma true and the certified statement that of
    the input; Lean checks each instance, so a lemma that held only at a
    particular epsilon would be rejected, not trusted.
    """
    candidates = sorted((key, term) for key, term in terms.constants.items() if str(term.sort()) == sort)
    if not candidates:
        raise ProofExportError("the clause log uses an index %s of a sort without an input constant: %s"
                               % (name, sort))
    return candidates[0][1]


def _text(sexpr):
    """A parsed log term as the log writes it, for error messages."""
    return sexpr if isinstance(sexpr, str) else "(%s)" % " ".join(_text(part) for part in sexpr)


def _number(sexpr):
    if isinstance(sexpr, str):
        if not _NUMERAL.match(sexpr):
            raise ProofExportError("unsupported numeral in the clause log: %s" % sexpr)
        return Fraction(sexpr)
    if len(sexpr) == 2 and sexpr[0] == "-":
        return -_number(sexpr[1])
    if len(sexpr) == 3 and sexpr[0] == "/":
        divisor = _number(sexpr[2])
        if divisor == 0:
            raise ProofExportError("division by zero in the clause log")
        return _number(sexpr[1]) / divisor
    raise ProofExportError("unsupported numeral in the clause log")


def _map_head(sexpr):
    """The function of a logged (_ map f) head: f's token and, when the log gives one, its signature.

    The signature (f (D1 ... Dn) R) is returned as z3py's renderings of the
    domain and range sorts.
    """
    if isinstance(sexpr, str):
        return sexpr, None
    if len(sexpr) == 3 and isinstance(sexpr[0], str) and isinstance(sexpr[1], list) and sexpr[1]:
        return sexpr[0], ([_sort_text(sort) for sort in sexpr[1]], _sort_text(sexpr[2]))
    raise ProofExportError("unsupported map function in the clause log")


def _sort_text(sexpr):
    """z3py's rendering of a logged sort: a name, or (Array I E) as Array(I, E), I and E nested arrays too."""
    if isinstance(sexpr, str):
        return _symbol(sexpr)
    if len(sexpr) == 3 and sexpr[0] == "Array":
        return "Array(%s, %s)" % (_sort_text(sexpr[1]), _sort_text(sexpr[2]))
    raise ProofExportError("unsupported sort in the clause log")


class _Terms:
    """Build z3 expressions for log terms inside the context of the parsed input."""

    def __init__(self, context, assertions):
        self.context = context
        self.defined = {}
        self.hints = {}
        self.constants = {}
        self.functions = {}  # uninterpreted functions and predicates of the input, by name
        self.sorts = set()   # names of the input's uninterpreted sorts and enumerations
        self.enumerations = set()  # names of the input's enumerations
        self.recognizers = {}  # the recognizer of each enumeration constructor, by the constructor's name
        self.array_sorts = {}  # the input's array sorts, by z3py's rendering
        # Whether the log takes a default value over an index sort other than
        # Int and Real, which Lean's _default does not cover (_Replay.run).
        self.uncertified_defaults = False
        # The log prints numerals without a sort; an integer input values them
        # in Int, so that the rebuilt atoms compare Int terms rather than
        # coercing them to Real. An input over both sorts (QF_LIRA, no
        # conversions) reads them by their spelling: Z3 prints a Real numeral
        # with a decimal point (2.0, (/ 3.0 2.0)) and an Int one without. A
        # numeral read with the wrong sort is coerced by z3py into a to_real
        # term or fails to build, which no input atom matches.
        self.integer = self.real = False
        # Names of the definitions that divide by zero (divides_by_zero).
        self.zero_divisions = set()
        pending, seen = list(assertions), set()
        while pending:
            expr = pending.pop()
            if expr.get_id() in seen:
                continue
            seen.add(expr.get_id())
            if is_carrier_sort(expr.sort()):
                self._add_carrier(expr.sort())
            elif is_array_sort(expr.sort()):
                self.array_sorts[str(expr.sort())] = expr.sort()
                # The log declares an array's uninterpreted index and element
                # sorts (and an enumeration of its elements) even when no
                # term of them occurs (QF_AX), through nested arrays.
                for component in array_leaf_sorts(expr.sort()):
                    if is_carrier_sort(component):
                        self._add_carrier(component)
            if z3.is_int(expr):
                self.integer = True
            elif z3.is_real(expr):
                self.real = True
            if expr.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                if z3.is_const(expr):
                    self.constants[str(expr.decl().name())] = expr
                else:
                    self.functions[str(expr.decl().name())] = expr.decl()
            elif expr.decl().kind() == z3.Z3_OP_ARRAY_MAP and map_parameters(expr)[:1] == ("declared",):
                # A function the input maps, possibly never applied to elements.
                self.functions[str(expr.decl().params()[0].name())] = expr.decl().params()[0]
            pending.extend(expr.children())

    def _add_carrier(self, sort):
        """Record an uninterpreted sort or enumeration of the input, with an enumeration's constructors."""
        self.sorts.add(sort.name())
        if is_enumeration_sort(sort) and sort.name() not in self.enumerations:
            # The log names every constructor of an enumeration, used by the
            # input or not (the datatype solver's case splits).
            self.enumerations.add(sort.name())
            for index, constructor in enumerate(enumeration_constructors(sort)):
                self.constants[str(constructor.name())] = constructor()
                self.recognizers[str(constructor.name())] = sort.recognizer(index)

    def _subtract(self, arguments):
        if len(arguments) == 2:
            return arguments[0] - arguments[1]
        array = (z3.Ast * len(arguments))(*[argument.as_ast() for argument in arguments])
        return z3.ArithRef(z3.Z3_mk_sub(self.context.ref(), len(arguments), array), self.context)

    def build(self, sexpr, integer=None):
        """Build a log term; integer, when known, is whether it is Int-valued (for its numerals).

        Definitions of an arithmetic sort pass it down (define). Once an
        assertion folds to false, Z3 logs the remaining assertions
        unprocessed, with Int numerals and their to_real coercions even in a
        QF_LRA input under logic ALL ((define-const $17 Int (- 2)),
        (to_real 3)), where the input reads (- 2.0) and 3.0 (see
        proof_certificate._parse_snapshot).
        """
        if isinstance(sexpr, str):
            if sexpr in self.defined:
                return self.defined[sexpr]
            if sexpr in self.zero_divisions:
                # Not reached from _Replay.run, which leaves out or rejects a
                # clause over such a definition before it builds a literal.
                raise ProofExportError("the clause log uses a term over a division by zero: %s" % sexpr)
            if sexpr == "true":
                return z3.BoolVal(True, self.context)
            if sexpr == "false":
                return z3.BoolVal(False, self.context)
            if _NUMERAL.match(sexpr):
                value = Fraction(sexpr)
                if integer is None:
                    integer = self.integer and not (self.real and "." in sexpr)
                if not integer:
                    return z3.RealVal(str(value), self.context)
                if value.denominator != 1:
                    raise ProofExportError("fractional numeral in an integer clause log: %s" % sexpr)
                return z3.IntVal(value.numerator, self.context)
            name = _symbol(sexpr)
            if name in self.constants:
                return self.constants[name]
            raise ProofExportError("the clause log uses an undeclared or fresh symbol: %s" % sexpr)
        if not sexpr:
            raise ProofExportError("empty application in the clause log")
        head = sexpr[0]
        if head in ("forall", "exists", "lambda"):
            # Z3's rewriter expands an equality between stores over constant
            # arrays whose index sort may be finite into a quantified
            # formula, (forall ((x I)) (= (ite (= x i) w v) v)).
            raise ProofExportError("quantifiers are not supported in the clause log: %s" % head)
        if head == ["_", "array-ext", "0"] and len(sexpr) == 3:
            # The array solver's Skolem function for extensionality: an index
            # where two distinct arrays differ (z3py's Ext).
            left, right = (self.build(argument) for argument in sexpr[1:])
            if not (is_array_sort(left.sort()) and left.sort().eq(right.sort())):
                raise ProofExportError("array-ext over unsupported or different sorts in the clause log")
            return z3.Ext(left, right)
        if (isinstance(head, list) and len(head) == 3 and head[:2] == ["as", "const"] and len(sexpr) == 2
                and isinstance(head[2], list) and len(head[2]) == 3 and head[2][0] == "Array"):
            # A constant array ((as const (Array I E)) v), z3py's K, of an
            # array sort of the input (the exporter rejects array indices).
            sort = self.array_sorts.get(_sort_text(head[2]))
            element = head[2][2]  # a sort name, or an array sort of nested arrays
            value = self.build(sexpr[1], {"Int": True, "Real": False}.get(element) if isinstance(element, str)
                               else None)
            if sort is None or not value.sort().eq(sort.range()):
                raise ProofExportError("constant array of an unsupported sort in the clause log")
            return z3.K(sort.domain(), value)
        if isinstance(head, list) and len(head) == 3 and head[:2] == ["_", "map"]:
            # A map ((_ map f) a b), z3py's Map of f's declaration: an
            # uninterpreted function of the input, or the built-in f applies
            # to fresh elements of the arrays' element sorts; the exporter's
            # map_parameters admits the result or rejects it. Z3 prints a
            # built-in with its signature, (_ map (<= (Int Int) Bool)), which
            # must then be the signature of that application (logs before
            # 2026-11-06 print (_ map <=) without one).
            name, signature = _map_head(head[2])
            arguments = [self.build(argument) for argument in sexpr[1:]]
            if not arguments or not all(is_array_sort(argument.sort()) for argument in arguments):
                raise ProofExportError("map over unsupported sorts in the clause log")
            function = self.functions.get(_symbol(name))
            try:
                if function is None:
                    elements = [z3.Const("_p%d" % index, argument.sort().range())
                                for index, argument in enumerate(arguments)]
                    application = self._apply(name, len(elements), elements)
                    if not (z3.is_app(application) and len(application.children()) == len(elements)
                            and all(child.eq(element) for child, element in zip(application.children(), elements))):
                        raise ProofExportError("unsupported map function in the clause log: %s" % name)
                    function = application.decl()
                if signature is not None and signature != ([str(function.domain(index)) for index
                                                            in range(function.arity())], str(function.range())):
                    raise ProofExportError("map function with another signature in the clause log: %s" % name)
                result = z3.Map(function, *arguments)
            except (z3.Z3Exception, TypeError):
                # z3py raises TypeError for an operator it does not define
                # on the elements (unary - of Bool, <= of an uninterpreted sort).
                raise ProofExportError("ill-sorted map in the clause log") from None
            map_parameters(result)
            return result
        if (isinstance(head, list) and len(head) == 3 and head[:2] == ["_", "is"] and isinstance(head[2], str)
                and _symbol(head[2]) in self.recognizers and len(sexpr) == 2):
            # ((_ is c) t), the recognizer of an enumeration constructor.
            try:
                return self.recognizers[_symbol(head[2])](self.build(sexpr[1]))
            except z3.Z3Exception:
                raise ProofExportError("ill-sorted recognizer application in the clause log") from None
        if (isinstance(head, list) and len(head) == 3 and head[0] == "as" and isinstance(head[1], str)
                and head[1] in _SET_HEADS):
            # A set operator printed with its sort, ((as union (Array I Bool))
            # a b), as Z3 prints union: the application below, of that sort.
            # Z3 qualifies only its own functions, so the head names the
            # operator even when the input declares a function of that name
            # (over other sorts; Z3 rejects one with the operator's own).
            arguments = [self.build(argument) for argument in sexpr[1:]]
            try:
                result = self._apply(head[1], len(arguments), arguments)
            except z3.Z3Exception:
                raise ProofExportError("ill-sorted application of %s in the clause log" % head[1]) from None
            sort = self.array_sorts.get(_sort_text(head[2]))
            if sort is None or not sort.eq(result.sort()):
                raise ProofExportError("set operator of another sort in the clause log: %s" % head[1])
            return result
        if not isinstance(head, str):
            raise ProofExportError("unsupported application head in the clause log")
        sorts = [None] * (len(sexpr) - 1)
        if head in _SAME_SORT_HEADS:
            sorts = [integer] * len(sorts)
        elif head in _INT_ARGUMENT_HEADS:
            sorts = [True] * len(sorts)
        elif head in _REAL_ARGUMENT_HEADS:
            sorts = [False] * len(sorts)
        elif head == "ite":
            sorts = [None] + [integer] * (len(sorts) - 1)
        arguments = [self.build(argument, sort) for argument, sort in zip(sexpr[1:], sorts)]
        count = len(arguments)
        function = self.functions.get(_symbol(head))
        if function is not None and function.arity() != count:
            raise ProofExportError("wrong number of arguments for %s in the clause log" % head)
        try:
            return function(*arguments) if function is not None else self._apply(head, count, arguments)
        except (z3.Z3Exception, AttributeError):
            # z3py raises AttributeError when it casts an array to an
            # arithmetic sort: a function of the input named like a set
            # operator, (declare-fun intersection (Int Int) Int), takes the
            # bare name, so Z3's (intersection a b) of two sets is not built.
            raise ProofExportError("ill-sorted application of %s in the clause log" % head) from None

    def _apply(self, head, count, arguments):
        if head == "to_real" and count == 1 and z3.is_int(arguments[0]):
            # The injection of a term built from numerals is that term over
            # Real numerals, as the input snapshot reads it; to_real of any
            # other Int term is the injection itself (QF_LIRA conversions).
            counterpart = _real_counterpart(arguments[0], self.context)
            return counterpart if counterpart is not None else z3.ToReal(arguments[0])
        if head == "to_int" and count == 1 and z3.is_real(arguments[0]):
            # The floor of a Real term (QF_LIRA conversions).
            return z3.ToInt(arguments[0])
        if head == "is_int" and count == 1 and z3.is_real(arguments[0]):
            return z3.IsInt(arguments[0])
        if head == "not" and count == 1:
            return z3.Not(arguments[0])
        if head == "or":
            return z3.Or(*arguments) if count != 1 else z3.Or(arguments)
        if head == "and":
            return z3.And(*arguments) if count != 1 else z3.And(arguments)
        if head == "=>" and count == 2:
            return z3.Implies(arguments[0], arguments[1])
        if head == "xor" and count == 2:
            return z3.Xor(arguments[0], arguments[1])
        if head == "xor" and count == 1:
            # Z3 accepts (xor p) and reads it as p; the input may state it.
            # Live sat.smt logs simplify the node away before logging, so
            # this branch serves constructed or future logs (see ensure_gates).
            return _unary_xor(arguments[0])
        if head == "ite" and count == 3:
            return z3.If(arguments[0], arguments[1], arguments[2])
        if head == "select" and count == 2 and is_array_sort(arguments[0].sort()):
            return z3.Select(arguments[0], arguments[1])
        if head == "store" and count == 3 and is_array_sort(arguments[0].sort()):
            return z3.Store(arguments[0], arguments[1], arguments[2])
        if head in _SET_HEADS and count == _SET_HEADS[head][1] and all(
                is_array_sort(argument.sort()) for argument in arguments):
            # A set operator of the input, logged as it is written when Z3
            # stops rewriting (the assertions after one that simplifies to
            # false); otherwise the log holds the map its rewriter makes of
            # it. The exporter's map_parameters admits the result or rejects
            # it (sets of one index sort).
            result = _SET_HEADS[head][0](*arguments)
            map_parameters(result)
            return result
        if (head == "subset" and count == 2 and is_array_sort(arguments[0].sort())
                and arguments[0].sort().range().kind() == z3.Z3_BOOL_SORT
                and arguments[1].sort().eq(arguments[0].sort())):
            # Logged as written in the assertions after one that simplifies
            # to false, like the set operators; otherwise the log holds the
            # rewriter's (= (setminus a b) empty) over maps.
            result = z3.IsSubset(arguments[0], arguments[1])
            require_subset(result)
            return result
        if head == "default" and count == 1 and is_array_sort(arguments[0].sort()):
            # The array solver's default value of an array, the value it
            # takes at all but finitely many indices (constant arrays).
            if arguments[0].sort().domain().kind() not in (z3.Z3_INT_SORT, z3.Z3_REAL_SORT):
                self.uncertified_defaults = True
            return z3.Default(arguments[0])
        if head == "=" and count == 2:
            return arguments[0] == arguments[1]
        if head == "distinct" and count >= 2:
            return z3.Distinct(*arguments)
        if head == "+" and count >= 2:
            return z3.Sum(*arguments)
        if head == "*" and count >= 2:
            return z3.Product(*arguments)
        if head in _ONE_ARGUMENT_HEADS and count == 1 and (head == "distinct" or z3.is_arith(arguments[0])):
            # Z3's parser keeps (+ t), (* t), and (distinct t) as applications
            # of one argument, and the log prints them so in the raw tail of
            # the assertions after one that folds to false (the solver no
            # longer simplifies them); the API over one argument rebuilds the
            # input's term (not t, and not true for the distinct).
            return _ONE_ARGUMENT_HEADS[head](self.context, arguments[0])
        if head == "-" and count == 1:
            return -arguments[0]
        if head == "-" and count >= 2:
            return self._subtract(arguments)
        if head == "/" and count == 2:
            return arguments[0] / arguments[1]
        if head in ("div", "mod") and count == 2 and all(z3.is_int(argument) for argument in arguments):
            # z3py builds the integer operators for Int operands: div for /, mod for %.
            return arguments[0] / arguments[1] if head == "div" else arguments[0] % arguments[1]
        if head == "rem" and count == 2 and all(z3.is_int(argument) for argument in arguments):
            return z3.ArithRef(z3.Z3_mk_rem(self.context.ref(), arguments[0].as_ast(), arguments[1].as_ast()),
                               self.context)
        if head == "abs" and count == 1 and z3.is_arith(arguments[0]):
            # The abs application itself, as logged: z3py's Abs builds
            # (ite (> t 0) t (- t)), a different term from the input's abs.
            return z3.ArithRef(z3.Z3_mk_abs(self.context.ref(), arguments[0].as_ast()), self.context)
        if head in ("<=", "<", ">=", ">") and count == 2:
            left, right = arguments
            return {"<=": left <= right, "<": left < right, ">=": left >= right, ">": left > right}[head]
        raise ProofExportError("unsupported operator in the clause log: %s" % head)

    def divides_by_zero(self, sexpr):
        """Whether a log term, literal, or hint mentions a division by zero.

        That is an application of one of Z3's functions for a division by
        zero (/0, div0, mod0), a /, div, mod, or rem by a zero numeral, or a
        definition or hint over one. No assertion has such a term (the
        fragment check rejects a zero divisor and Z3's functions; a function
        the input declares under one of their names, with another signature,
        is not meant: _applies_input_function), so it is the arithmetic
        solver's own: for a div, mod, or rem whose divisor is not a numeral
        when the solver meets it, it states (= (div t d) (div0 t d)),
        (= (mod t 0) (mod0 t 0)), and the rem axioms of (rem t 0). A divisor
        the input writes as a constant expression, (- 3) or (+ 1 2), is not
        a numeral in the assertions Z3 logs unsimplified, those after an
        assertion that folds to false.
        """
        pending, hints = [sexpr], set()
        while pending:
            part = pending.pop()
            if isinstance(part, str):
                if part in self.zero_divisions:
                    return True
                if part in self.hints and part not in hints:
                    hints.add(part)
                    pending.append(self.hints[part])
            elif part:
                head = part[0]
                if isinstance(head, str) and len(part) == 3:
                    if head in _DIVISION_HEADS and isinstance(part[2], str) and _ZERO.match(part[2]):
                        return True
                    if head in _DIVISION_BY_ZERO_HEADS and not self._applies_input_function(part):
                        return True
                pending.extend(part)
        return False

    def _applies_input_function(self, sexpr):
        """Whether (f s t), f named like one of Z3's functions for a division by zero, applies a function of the input.

        The input can declare a binary function under such a name over other
        argument sorts, (declare-fun div0 (U U) U) or (Int U) Int (Z3 rejects
        the declaration over two arithmetic sorts, those of its own), and the
        log prints both by the bare name: the sorts of the arguments tell
        them apart. Arguments that do not build decide nothing: the walk of
        divides_by_zero goes on into them, and building the term then
        reports what is wrong with it.
        """
        function = self.functions.get(sexpr[0])
        if function is None or function.arity() != 2:
            return False
        try:
            arguments = [self.build(argument) for argument in sexpr[1:]]
        except ProofExportError:
            return True
        return all(argument.sort().eq(function.domain(index)) for index, argument in enumerate(arguments))

    def define(self, name, sort, sexpr):
        if name in self.defined or name in self.hints or name in self.zero_divisions:
            raise ProofExportError("duplicate definition in the clause log: %s" % name)
        if sort != "Proof" and self.divides_by_zero(sexpr):
            # Not built: the certificate has no term for a division by zero.
            # The replay leaves out the solver's clauses over the name and
            # rejects an assumed one (_Replay.run); build rejects the name.
            self.zero_divisions.add(name)
            return
        # Definitions stay referenced for the whole replay, so their identifiers are stable.
        if sort == "Proof":
            self.hints[name] = sexpr
            return
        expr = self.build(sexpr, {"Int": True, "Real": False}.get(sort) if isinstance(sort, str) else None)
        if str(expr.sort()) != _sort_text(sort):  # The log quotes sort names the way it quotes symbols.
            raise ProofExportError("definition %s has sort %s, declared %s" % (name, expr.sort(), sort))
        self.defined[name] = expr

    def hint(self, sexpr):
        """Return (name, [(coefficient, literal)]) for a theory hint or None for rup."""
        if sexpr == "rup":
            return None
        if isinstance(sexpr, str) and sexpr not in _NONLINEAR_HINTS:
            if sexpr not in self.hints:
                raise ProofExportError("undefined proof hint in the clause log: %s" % sexpr)
            sexpr = self.hints[sexpr]
        if sexpr in _NONLINEAR_HINTS:
            return sexpr, []  # logged by its name alone when it lists no literal
        if not sexpr or not isinstance(sexpr[0], str):
            raise ProofExportError("malformed proof hint in the clause log")
        name, arguments = sexpr[0], sexpr[1:]
        if name in _NONLINEAR_HINTS:
            # The nonlinear solver's lemma: coefficient-literal pairs, then
            # nla's polynomial refutation, a symbol that is not read. The
            # literals are those the lemma denies, of which the logged
            # clause may have lost the ones false at the base level
            # (_Replay.infer); when they are not read either (a term the
            # replay does not build), the logged clause stands for the lemma.
            try:
                return name, [(_number(arguments[index]), self.build(arguments[index + 1]))
                              for index in range(0, len(arguments) - 1, 2)]
            except ProofExportError:
                return name, []
        if name in _COEFFICIENT_HINTS:
            if len(arguments) % 2:
                raise ProofExportError("%s hint needs coefficient-literal pairs" % name)
            pairs = [(_number(arguments[index]), self.build(arguments[index + 1]))
                     for index in range(0, len(arguments), 2)]
        elif name in _LITERAL_HINTS:
            pairs = []
            for argument in arguments:
                auxiliary = self.hints.get(argument) if isinstance(argument, str) else argument
                if name == "euf" and isinstance(auxiliary, list) and auxiliary[:1] in (["cc"], ["comm"]):
                    if len(auxiliary) != 2 or not z3.is_eq(self.build(auxiliary[1])):
                        raise ProofExportError("malformed euf congruence hint")
                    # These are proof annotations, not premises. Lean must derive
                    # the contradiction from the Boolean literals alone.
                    continue
                pairs.append((Fraction(1), self.build(argument)))
        else:
            raise ProofExportError("unsupported clause-log hint: %s" % name)
        if not pairs and name != "smt":
            raise ProofExportError("%s hint has no literals" % name)
        for _, literal in pairs:
            if not z3.is_bool(literal):
                raise ProofExportError("%s hint literal is not Boolean" % name)
        return name, pairs

    def dependencies(self, sexpr):
        if isinstance(sexpr, str) and sexpr in self.hints:
            hint = self.hints[sexpr]
            if isinstance(hint, list) and hint[:1] == ["deps"]:
                return _dependency_numbers(hint)
        return None


def _store_axiom(literal):
    """Whether literal is an array axiom the array solver propagates as an equality, either way round.

    These are the store axiom (= (select (store a i v) i) v), a read of a
    constant array (= (select (const v) i) v), and the default-value axioms
    (= (default (const v)) v) and (= (default (store a i v)) (default a)).
    """
    if not z3.is_eq(literal):
        return False
    for read, value in (literal.children(), reversed(literal.children())):
        if z3.is_select(read) and z3.is_store(read.arg(0)):
            store = read.arg(0)
            if store.num_args() == 3 and read.arg(1).eq(store.arg(1)) and value.eq(store.arg(2)):
                return True
        if z3.is_select(read) and z3.is_const_array(read.arg(0)) and value.eq(read.arg(0).arg(0)):
            return True
        if z3.is_default(read) and z3.is_const_array(read.arg(0)) and value.eq(read.arg(0).arg(0)):
            return True
        if (z3.is_default(read) and z3.is_store(read.arg(0)) and z3.is_default(value)
                and value.arg(0).eq(read.arg(0).arg(0))):
            return True
        if z3.is_select(read) and _is_set_combinator(read.arg(0)):
            # A read of a map, equal to the function over the reads of the
            # mapped arrays as the rewriter simplifies it (Lean checks that).
            return True
    return False


def _is_set_combinator(expr):
    """Whether expr applies a map or one of Z3's set operators (proof_certificate.map_parameters)."""
    return z3.is_app(expr) and (expr.decl().kind() == z3.Z3_OP_ARRAY_MAP or expr.decl().kind() in SET_OPERATORS)


def _default_map_axiom(literal):
    """Whether literal states the default value of a map, (= (default (map f a b)) (f (default a) (default b))).

    Any equality or disequality with the default value of a map on one
    side counts, and so does that value as a literal of its own (a set's
    is a formula), except the default-value axiom of a store over that map,
    (= (default (store m i v)) (default m)), which holds of every array.
    The reconstructor's test (proof_to_lean._default_map_axiom) reads the
    equalities only: it rejects an array th-lemma with any other literal
    (_check_th_lemma), so a bare default value never reaches it.
    """
    atom = _strip(literal)[0]
    if z3.is_default(atom):
        return _is_set_combinator(atom.arg(0))
    if not z3.is_eq(atom):
        return False
    sides = atom.children()
    for side, other in (sides, reversed(sides)):
        if z3.is_default(side) and _is_set_combinator(side.arg(0)):
            if not (z3.is_default(other) and z3.is_store(other.arg(0)) and other.arg(0).arg(0).eq(side.arg(0))):
                return True
    return False


def _names_default(expr):
    """Whether a default value (default a) occurs in expr (one traversal of the DAG, as _symbols)."""
    seen, pending = set(), [expr]
    while pending:
        node = pending.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        if z3.is_default(node):
            return True
        pending.extend(node.children())
    return False


def _same_equality(left, right):
    """Whether two equalities compare the same two terms, in either order."""
    if not (z3.is_eq(left) and z3.is_eq(right)):
        return False
    return {child.get_id() for child in left.children()} == {child.get_id() for child in right.children()}


def _unary_xor(argument):
    """The one-argument application of xor, which z3py's Xor does not build."""
    # Z3 shares one OP_XOR declaration (binary domain) between its arities;
    # the throwaway binary application is only a way to obtain it.
    decl = z3.Xor(argument, argument).decl()
    return z3.BoolRef(z3.Z3_mk_app(argument.ctx.ref(), decl.ast, 1, (z3.Ast * 1)(argument.as_ast())),
                      argument.ctx)


def _one_argument(make, wrap):
    """A builder of the one-argument application of an n-ary operator through the API's make."""
    return lambda context, argument: wrap(make(context.ref(), 1, (z3.Ast * 1)(argument.as_ast())), context)


# The n-ary operators whose one-argument applications Z3's parser keeps
# (see _Terms._apply); z3py's Sum, Product, and Distinct need two arguments.
_ONE_ARGUMENT_HEADS = {
    "+": _one_argument(z3.Z3_mk_add, z3.ArithRef),
    "*": _one_argument(z3.Z3_mk_mul, z3.ArithRef),
    "distinct": _one_argument(z3.Z3_mk_distinct, z3.BoolRef),
}


def _strip(literal):
    """Return (atom, polarity) for a literal with any number of negations."""
    polarity = True
    while z3.is_not(literal):
        literal, polarity = literal.arg(0), not polarity
    return literal, polarity


def _key(literal):
    atom, polarity = _strip(literal)
    return atom.get_id(), polarity


def _complement(literal):
    return literal.arg(0) if z3.is_not(literal) else z3.Not(literal)


def _distinct_gate(literals):
    """Whether a clause is a gate clause of a distinct over terms, valid on its own.

    The sat.smt core relates a distinct below the root to the disjunction of
    its pairwise equalities by two alldiff clauses, (or d some_eq) and
    (or (not d) (not some_eq)). The positive clause holds when every pair of
    arguments of d is equated by a disjunct; the negated one when every
    disjunct equates two arguments of d. Both are required here, as in Z3's
    own checker; the reconstructor proves exactly these shapes.
    """
    if len(literals) != 2:
        return False
    for first, second in ((literals[0], literals[1]), (literals[1], literals[0])):
        distinct, polarity = _strip(first)
        if not z3.is_distinct(distinct) or distinct.num_args() < 2 or z3.is_bool(distinct.arg(0)):
            continue
        some_eq, other_polarity = _strip(second)
        if polarity != other_polarity:
            return False
        arguments = distinct.children()
        pairs = {frozenset((left.get_id(), right.get_id()))
                 for index, left in enumerate(arguments) for right in arguments[index + 1:]}
        disjuncts = some_eq.children() if z3.is_or(some_eq) else [some_eq]
        covered = set()
        for disjunct in disjuncts:
            if not z3.is_eq(disjunct):
                return False
            pair = frozenset(argument.get_id() for argument in disjunct.children())
            if pair not in pairs:
                return False
            covered.add(pair)
        return not polarity or covered == pairs
    return False


def _tautology(literals):
    """A clause with true, not false, or complementary literals needs no source."""
    seen = {}
    for literal in literals:
        atom, polarity = _strip(literal)
        if z3.is_true(atom) and polarity or z3.is_false(atom) and not polarity:
            return True
        if seen.setdefault(atom.get_id(), polarity) != polarity:
            return True
    return False


def _linear(expr, terms=None, scale=Fraction(1)):
    """Return (variables -> coefficient, constant) for a linear Real or Int term.

    An ite term is an opaque variable here, as in Z3's arithmetic solver: the
    clause log relates it to its branches through explicit gate clauses. So
    are an integer div, mod, or rem by a nonzero numeral, which the solver's
    arith axioms relate to their operands, abs, a read of an array, and an
    array's default value. So is a product of two or more nonconstant
    factors, the term as it is written: Z3's simplex solver has one
    variable for it, and its linear lemmas never use what a product is of
    ((* x y) and (* y x) are two atoms here; Z3's rewriter orders the
    factors before the solver sees them). The input has such products over
    Int only (proof_certificate._require_linear_arithmetic); the log may
    state one over Real, of to_real terms, in a step Lean checks.
    """
    terms = {} if terms is None else terms
    kind = expr.decl().kind()
    value = constant_value(expr)
    if value is not None:
        return terms, scale * value
    if kind in (z3.Z3_OP_IDIV, z3.Z3_OP_MOD, z3.Z3_OP_REM):
        integer_divisor(expr)
    if kind in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ITE, z3.Z3_OP_IDIV, z3.Z3_OP_MOD, z3.Z3_OP_REM, z3.Z3_OP_ABS,
                z3.Z3_OP_TO_INT, z3.Z3_OP_SELECT, z3.Z3_OP_ARRAY_EXT, z3.Z3_OP_ARRAY_DEFAULT):
        terms[expr.get_id()] = terms.get(expr.get_id(), Fraction(0)) + scale
        return terms, Fraction(0)
    constant = Fraction(0)
    if kind == z3.Z3_OP_ADD:
        for child in expr.children():
            terms, part = _linear(child, terms, scale)
            constant += part
    elif kind == z3.Z3_OP_SUB:
        terms, constant = _linear(expr.arg(0), terms, scale)
        for child in expr.children()[1:]:
            terms, part = _linear(child, terms, -scale)
            constant += part
    elif kind == z3.Z3_OP_UMINUS:
        terms, constant = _linear(expr.arg(0), terms, -scale)
    elif kind == z3.Z3_OP_MUL:
        factor, variable = Fraction(1), None
        for child in expr.children():
            child_value = constant_value(child)
            if child_value is not None:
                factor *= child_value
            elif variable is None:
                variable = child
            else:
                # A second nonconstant factor: the product is an atom, its
                # numeral factors included.
                terms[expr.get_id()] = terms.get(expr.get_id(), Fraction(0)) + scale
                return terms, Fraction(0)
        terms, constant = _linear(variable, terms, scale * factor)
    elif kind == z3.Z3_OP_DIV:
        divisor = constant_value(expr.arg(1))
        if divisor is None or divisor == 0:
            raise ProofExportError("division is supported only by a nonzero constant")
        terms, constant = _linear(expr.arg(0), terms, scale / divisor)
    elif kind == z3.Z3_OP_TO_REAL:
        # The injection of Int into Real commutes with sums and numeral
        # products, so (to_real t) has t's linear form: Int and Real
        # constraints over shared Int terms combine over the rationals.
        terms, constant = _linear(expr.arg(0), terms, scale)
    else:
        raise ProofExportError("unsupported arithmetic term: %s" % expr.decl().name())
    return terms, constant


def _constraint(literal):
    """Return (relation, terms, constant) with sum(terms) + constant <relation> 0.

    Over Int a strict constraint is tightened to its non-strict form, as Z3's
    checker does, so the canonical keys identify (< t 5), (<= t 4), and
    (not (<= 5 t)) and the Farkas combinations work with the rounded bounds.
    """
    atom, polarity = _strip(literal)
    kind = atom.decl().kind()
    if kind not in _ARITH_PREDICATES and kind != z3.Z3_OP_EQ:
        raise ProofExportError("hint literal is not an arithmetic atom")
    left, right = atom.arg(0), atom.arg(1)
    if not z3.is_arith(left):
        raise ProofExportError("hint literal is not an arithmetic atom")
    if kind == z3.Z3_OP_EQ:
        if not polarity:
            raise ProofExportError("negated equalities cannot enter a linear combination")
        relation, first, second = "=", left, right
    else:
        if kind in (z3.Z3_OP_GE, z3.Z3_OP_GT):
            left, right, kind = right, left, {z3.Z3_OP_GE: z3.Z3_OP_LE, z3.Z3_OP_GT: z3.Z3_OP_LT}[kind]
        strict = kind == z3.Z3_OP_LT
        if polarity:
            relation, first, second = ("<" if strict else "<="), left, right
        else:
            relation, first, second = ("<=" if strict else "<"), right, left
    terms, constant = _linear(first)
    terms, offset = _linear(second, terms, Fraction(-1))
    terms = {k: v for k, v in terms.items() if v != 0}
    if z3.is_int(left):
        return integer_tightened(relation, terms, constant + offset)
    return relation, terms, constant + offset


def _integer_valued(expr):
    """Whether the atoms of an arithmetic term's linear form are all Int: an Int term, or Real over to_real.

    A Real atom over the injections of Int terms and numerals alone, such
    as (= (to_real n) (/ 9.0 4.0)), is an integer constraint in disguise,
    which the integer solver's cuts round like an Int atom.
    """
    if z3.is_int(expr) or constant_value(expr) is not None:
        return True
    kind = expr.decl().kind()
    if kind == z3.Z3_OP_TO_REAL:
        return True
    if kind in (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS, z3.Z3_OP_MUL, z3.Z3_OP_DIV):
        return all(_integer_valued(child) for child in expr.children())
    return False


def _mentions_int(expr):
    """Whether an arithmetic term's linear form (see _linear) has an Int atom.

    That is an Int term, or a Real one reaching an Int term through sums,
    numeral products and quotients, and to_real; an ite, a variable, or any
    other atom of Real sort has none, whatever it contains (an Int term
    under a Real ite is opaque to the cut, as in proof_to_lean). Atoms that
    cancel are still counted; the reconstructor rejects such a cut.
    Numerals, Int ones included, are constants, not atoms.
    """
    if constant_value(expr) is not None:
        return False
    if z3.is_int(expr):
        return True
    if expr.decl().kind() in (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS, z3.Z3_OP_MUL, z3.Z3_OP_DIV,
                              z3.Z3_OP_TO_REAL):
        return any(_mentions_int(child) for child in expr.children())
    return False


def check_linear_hint(name, pairs):
    """Check Farkas combinations and the shapes of implied-equality and cut hints.

    Returns whether the hint's coefficients certify the lemma. Over Real they
    must: a farkas or bound combination that does not refute its literals is
    rejected. Over Int the solver's explanations may rest on cuts it made
    along the way (Z3's own checker fails on those too, "maybe follows from a
    cut"), so a farkas or bound whose coefficients do not refute the
    tightened and, for bound, rounded literals is kept without coefficients,
    and a cut hint never carries any: the clause is shape-checked here
    (linear atoms, some reaching an Int term) and proved by Lean alone, as
    for euf.
    """
    if name == "implied-eq":
        atom, polarity = _strip(pairs[-1][1])
        if polarity or not z3.is_eq(atom) or not z3.is_arith(atom.arg(0)):
            raise ProofExportError("implied-eq hint must end in an arithmetic disequality")
        _constraint(atom)
        pairs = pairs[:-1]
    constraints, integer = [], False
    for coefficient, literal in pairs:
        relation, terms, constant = _constraint(literal)
        constraints.append((coefficient, relation, terms, constant))
        integer = integer or all(_integer_valued(side) for side in _strip(literal)[0].children())
    if name == "cut":
        if not pairs:
            raise ProofExportError("cut hint without literals")
        # A cut rounds by integrality, so some literal must reach an Int
        # term: an Int atom, or a Real one through to_real or to_int, whose
        # floor is an Int term over a Real one (x = 5 against (/ x 2.0) =
        # (to_real (to_int (/ x 2.0))), see proof_to_lean's _projection_facts).
        if not integer and not any(_mentions_int(side) for _, literal in pairs
                                   for side in _strip(literal)[0].children()):
            raise ProofExportError("cut hint over Real atoms")
        return False
    if name == "implied-eq":
        # Not a Farkas contradiction: Lean proves that the preceding literals
        # imply the equality complementary to the last literal.
        return False
    if linear_combination_refutes(constraints) or (
            name == "bound" and integer and bound_combination_refutes(constraints)):
        return True
    if not integer:
        raise ProofExportError("%s hint coefficients do not refute its literals" % name)
    return False


def polynomial_facts(literals):
    """The facts that hold when every literal of a clause over Int atoms is false, as polynomials, or None.

    Each is (equality, polynomial) for 0 <= polynomial or polynomial = 0
    (proof_certificate.polynomial_refutation), a strict bound tightened and
    the products multiplied out over the atoms of the linear forms that are
    no products (_linear). A clause with a literal that is no bound or
    equality over Int terms (a disequality's complement is an equality; an
    equality's is not a fact of this kind) has none.
    """
    products, pending, facts = {}, [_strip(literal)[0] for literal in literals], []
    if any(atom.num_args() != 2 or not z3.is_int(atom.arg(0)) for atom in pending):
        return None
    while pending:
        expr = pending.pop()
        if expr.get_id() not in products:
            products[expr.get_id()] = expr if expr.decl().kind() == z3.Z3_OP_MUL else None
            pending.extend(expr.children())

    def factors(atom):
        product = products.get(atom)
        return None if product is None else [_linear(child) for child in product.children()]

    try:
        for literal in literals:
            relation, terms, constant = _constraint(_complement(literal))  # sum(terms) + constant <= 0, or = 0
            polynomial = expand_polynomial(terms, constant, factors)
            facts.append((relation == "=", {monomial: -value for monomial, value in polynomial.items()}))
    except ProofExportError:
        return None
    return facts


def _same_constraint(first, second):
    """Whether two literals state one linear constraint: an equality either way round, a bound and its tightening."""
    if first.get_id() == second.get_id():
        return True
    if z3.is_not(first) and z3.is_not(second):
        first, second = first.arg(0), second.arg(0)
    try:
        relation, terms, constant = _constraint(first)
        other, other_terms, other_constant = _constraint(second)
    except ProofExportError:
        return False
    if relation != other:
        return False
    if terms == other_terms and constant == other_constant:
        return True
    return (relation == "=" and constant == -other_constant
            and terms == {atom: -value for atom, value in other_terms.items()})


def check_arith_hint(pairs):
    """Shape-check the arithmetic solver's axiom hints: every literal is a linear arithmetic atom.

    The sat.smt arithmetic solver labels the clauses it adds on its own arith
    (the definitions of an integer div and mod by a numeral k: k * (div t k)
    + (mod t k) = t, 0 <= mod t k, and mod t k <= |k| - 1; and of rem:
    k < 0 or rem t k = mod t k, k >= 0 or rem t k = -(mod t k); of to_int:
    (to_real (to_int t)) <= t < (to_real (to_int t)) + 1; and of is_int:
    (is_int t) iff (= (to_real (to_int t)) t)). The literals are not a
    Farkas combination, so only their shape is checked (an arithmetic
    equality or inequality whose sides are linear, with div, mod, and rem by
    a nonzero numeral and to_int as atoms, or is_int of a linear term); Lean
    proves the clause. Each literal is
    checked as its atom, whatever its polarity: the equality axiom reaches
    the hint as a negated equality, which the combination paths (cut among
    them) refuse because a disequality cannot be summed, while here nothing
    is summed and Lean must prove the clause under either polarity.
    """
    for _, literal in pairs:
        atom, _ = _strip(literal)
        if z3.is_app_of(atom, z3.Z3_OP_IS_INT):
            _linear(atom.arg(0))
        else:
            _constraint(atom)


def _parameter_names(decl):
    """The parameters of a built-in declaration as text: a function by its
    signature, (declare-fun f (Int) Int), and a sort by its name, so that
    ((_ map and) a b) and ((_ map or) a b), or the constant arrays of two
    array sorts, get different replay keys."""
    return " ".join(parameter.sexpr() if isinstance(parameter, z3.AstRef) else str(parameter)
                    for parameter in decl.params())


_WORD = 2 ** 64 - 1


def _mix(value):
    """A permutation of the 64-bit integers that scatters consecutive ones (the splitmix64 finalizer)."""
    value = (value + 0x9E3779B97F4A7C15) & _WORD
    value = ((value ^ (value >> 30)) * 0xBF58476D1CE4E5B9) & _WORD
    value = ((value ^ (value >> 27)) * 0x94D049BB133111EB) & _WORD
    return value ^ (value >> 31)


class _KeySets:
    """Sets of keys named by integers: two sets are equal exactly when their names are.

    The operands of a flattened and or or. A set is a search tree over its
    keys in which every key's priority (_mix, a permutation, so no two
    keys tie) is above those of the keys below it; the keys determine that
    tree, and its nodes are interned, so equal sets built in any order are
    one node and a set that extends another shares all but a path of it.
    The union of a set of n keys with one more key adds about log n nodes.
    As sorted tuples, the sets of a conjunction nested n levels deep held
    n * n / 2 keys in all: 8.7e8 for the 41,822 levels of QF_IDL
    PO4-10-PO4, about 7 GB.
    """

    def __init__(self):
        self.ids = {}        # (lower keys, key, higher keys) -> name
        self.nodes = [None]  # name -> (lower keys, key, higher keys); 0 names the empty set

    def _node(self, lower, key, higher):
        node = (lower, key, higher)
        name = self.ids.get(node)
        if name is None:
            name = self.ids[node] = len(self.nodes)
            self.nodes.append(node)
        return name

    def single(self, key):
        return self._node(0, key, 0)

    def only(self, name):
        """The key of a set of one key, None for any other set."""
        lower, key, higher = self.nodes[name]
        return None if lower or higher else key

    def _split(self, name, key):
        """The sets of the keys of a set below key and above key."""
        if not name:
            return 0, 0
        lower, root, higher = self.nodes[name]
        if key == root:
            return lower, higher
        if key < root:
            below, above = self._split(lower, key)
            return below, self._node(above, root, higher)
        below, above = self._split(higher, key)
        return self._node(lower, root, below), above

    def union(self, first, second):
        """The name of the union of two sets; the depth of the recursion is that of the trees, about log n."""
        if not first or first == second:
            return second
        if not second:
            return first
        if _mix(self.nodes[first][1]) < _mix(self.nodes[second][1]):
            first, second = second, first
        lower, root, higher = self.nodes[first]
        below, above = self._split(second, root)
        return self._node(self.union(lower, below), root, self.union(higher, above))

    def keys(self, name):
        """The keys of a set in increasing order."""
        keys, pending = [], [(name, False)]
        while pending:
            name, expanded = pending.pop()
            if not name:
                continue
            lower, key, higher = self.nodes[name]
            if expanded:
                keys.append(key)
            else:
                pending.extend(((higher, False), (name, True), (lower, False)))
        return keys


class _Normalizer:
    """Canonical keys for Boolean formulas over linear atoms, used to match assumptions.

    A key is an integer naming a canonical form; two formulas get one key
    exactly when their canonical forms are equal. The forms are interned
    (`ids`): a form is a tuple over the keys of its children, so building,
    hashing, and sorting the forms is linear in the formula read as a DAG.
    With the forms nested, a parent's form repeated every child's form and
    the children were sorted by `repr`, which cost two minutes on the
    13,000-node circuit of a QF_IDL bounded model checking input. The form
    of an and or an or is its tag and the name of the set of its operands'
    keys (`sets`), nested ands and ors flattened into one set: an and and
    the and it nests share most of that set, so a conjunction nested n
    levels deep is keyed in about n log n steps (_KeySets).
    """

    def __init__(self):
        self.cache = {}  # (AST identifier, polarity) -> (expression kept alive, key)
        self.failed = {}  # (AST identifier, polarity) -> (expression kept alive, the error its form raised)
        self.traces = {}  # identifier of a failed error -> its traceback where it was first caught
        self.ids = {}  # canonical form -> key
        self.forms = []  # key -> canonical form
        self.sets = _KeySets()  # the operand sets of the and and or forms

    def key(self, expr):
        return self._key(expr, True)

    def _key(self, expr, polarity):
        """The key of expr under polarity, its subformulas' keys computed first without recursion.

        A conjunction a thousand levels deep (QF_IDL FISCHER6-4-ninc, a
        CVC Lite translation) exceeded Python's recursion limit when every
        form computed its children's keys recursively. The children are
        visited bottom up on an explicit stack instead (_requests names the
        ones _compute_form asks for), so _compute_form finds them cached. A
        child whose form raises is not raised at once: its error is kept
        and raised when _compute_form asks for it, as when the keys were
        computed on demand (a conjunction stops at a false conjunct and
        never asks for the later ones).
        """
        index = expr.get_id(), polarity
        if index not in self.cache and index not in self.failed:
            pending = [(expr, polarity, False)]
            while pending:
                node, truth, expanded = pending.pop()
                position = node.get_id(), truth
                if position in self.cache or position in self.failed:
                    continue
                if not expanded:
                    pending.append((node, truth, True))
                    pending.extend((child, sign, False) for child, sign in reversed(self._requests(node, truth)))
                    continue
                try:
                    self.cache[position] = (node, self._intern(self._compute_form(node, truth)))
                except Exception as error:  # noqa: BLE001 - raised again when the form is asked for
                    self.failed[position] = (node, error)
                    self.traces.setdefault(id(error), error.__traceback__)
        if index in self.failed:
            # From the traceback where it was first caught: every failing
            # ancestor raises the same error, which would gather all their frames.
            error = self.failed[index][1]
            raise error.with_traceback(self.traces[id(error)])
        return self.cache[index][1]

    def _requests(self, expr, polarity):
        """The (subformula, polarity) pairs whose keys _compute_form asks for, in its order."""
        kind = expr.decl().kind()
        if kind == z3.Z3_OP_NOT:
            return [(expr.arg(0), not polarity)]
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            return [(child, polarity) for child in expr.children()]
        if kind == z3.Z3_OP_IMPLIES:
            return [(z3.Or(z3.Not(expr.arg(0)), expr.arg(1)), polarity)]
        if kind in (z3.Z3_OP_TRUE, z3.Z3_OP_FALSE) or kind in _ARITH_PREDICATES or (
                kind == z3.Z3_OP_EQ and z3.is_arith(expr.arg(0))) or (
                kind == z3.Z3_OP_DISTINCT and z3.is_arith(expr.arg(0)) and expr.num_args() == 2):
            return []
        return [(child, True) for child in expr.children()]

    def _intern(self, form):
        key = self.ids.get(form)
        if key is None:
            key = self.ids[form] = len(self.forms)
            self.forms.append(form)
        return key

    def _compute_form(self, expr, polarity):
        kind = expr.decl().kind()
        if kind == z3.Z3_OP_NOT:
            return self.forms[self._key(expr.arg(0), not polarity)]
        if kind in (z3.Z3_OP_AND, z3.Z3_OP_OR):
            if (kind == z3.Z3_OP_AND) == polarity:
                tag = "and"
            else:
                tag = "or"
            parts = 0  # the empty set
            identity = ("true",) if tag == "and" else ("false",)
            absorbing = ("false",) if tag == "and" else ("true",)
            for child in expr.children():
                child_key = self._key(child, polarity)
                child_form = self.forms[child_key]
                if child_form == absorbing:
                    return absorbing
                if child_form == identity:
                    continue
                parts = self.sets.union(parts, child_form[1] if child_form[0] == tag
                                        else self.sets.single(child_key))
            if not parts:
                return identity
            only = self.sets.only(parts)
            if only is not None:
                return self.forms[only]
            return (tag, parts)
        if kind == z3.Z3_OP_IMPLIES:
            return self.forms[self._key(z3.Or(z3.Not(expr.arg(0)), expr.arg(1)), polarity)]
        if kind == z3.Z3_OP_TRUE:
            return ("true",) if polarity else ("false",)
        if kind == z3.Z3_OP_FALSE:
            return ("false",) if polarity else ("true",)
        if kind in _ARITH_PREDICATES or (kind == z3.Z3_OP_EQ and z3.is_arith(expr.arg(0))):
            return self._atom(expr, polarity)
        if kind == z3.Z3_OP_DISTINCT and z3.is_arith(expr.arg(0)) and expr.num_args() == 2:
            return self._atom(expr.arg(0) == expr.arg(1), not polarity)
        # Structural form: a numeral (as a function argument) is identified by
        # its value, an uninterpreted symbol or an enumeration constructor by
        # its name, a recognizer by its constructor's, a map by its function's
        # signature, and a constant array by its sort.
        if kind in RECOGNIZER_KINDS:
            kind = z3.Z3_OP_DT_IS  # is-c and (_ is c) are one predicate
        positive = (kind, tuple(self._key(child, True) for child in expr.children()),
                    str(expr.decl().name()) if kind in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_DT_CONSTRUCTOR)
                    else str(expr.decl().params()[0].name()) if kind == z3.Z3_OP_DT_IS
                    else str(numeral_value(expr)) if kind == z3.Z3_OP_ANUM
                    else _parameter_names(expr.decl()) if kind in (z3.Z3_OP_ARRAY_MAP, z3.Z3_OP_CONST_ARRAY)
                    else "")
        return positive if polarity else ("not", positive)

    def _atom(self, expr, polarity):
        relation, terms, constant = _constraint(expr)
        if not polarity and relation == "<=" and z3.is_int(expr.arg(0)):
            # Over Int the complement of t <= 0 is -t + 1 <= 0, so (not (<= 5 x))
            # and (<= x 4) get one key, as the tightened constraints are equal.
            relation, polarity = "<=", True
            terms, constant = {variable: -value for variable, value in terms.items()}, -constant + 1
        if not terms:
            holds = {"<=": constant <= 0, "<": constant < 0, "=": constant == 0}[relation]
            return ("true",) if holds == polarity else ("false",)
        first = min(terms)
        scale = abs(terms[first])
        if relation == "=" and terms[first] < 0:
            scale = -scale
        body = (tuple(sorted((variable, str(value / scale)) for variable, value in terms.items())),
                str(constant / scale))
        if relation == "=":
            key = ("eq", body)
            return key if polarity else ("not", key)
        if relation == "<=":
            return ("le", body) if polarity else ("not", ("le", body))
        # p < 0 is the negation of -p <= 0.
        negated = (tuple(sorted((variable, str(-value / scale)) for variable, value in terms.items())),
                   str(-constant / scale))
        return ("not", ("le", negated)) if polarity else ("le", negated)


def _conjuncts(expr):
    """Yield (formula, parent) for every conjunct reachable through nested ands.

    Depth first, parents before their conjuncts, without recursion: a
    QF_IDL model checking input (FISCHER6-4-ninc) nests a thousand ands.
    parent is the position, in the order yielded, of the and the conjunct
    is an operand of, and None for expr itself: the and-elim path of a
    conjunct is read off the parents above it (_derive_assumption), so all
    of them take memory linear in the number of conjuncts. Written out as
    one tuple of steps per conjunct the paths are quadratic in the nesting
    depth: QF_IDL PO4-10-PO4, one assertion that nests 41,822 binary ands,
    held 1.75e9 steps (about 14 GB), and its replay grew to 17 GB before
    it read the first line of the log.
    """
    pending = [(expr, None)]
    position = 0
    while pending:
        expr, parent = pending.pop()
        yield expr, parent
        if expr.decl().kind() == z3.Z3_OP_AND:
            pending.extend((child, position) for child in reversed(expr.children()))
        position += 1


def _refute_conjuncts(expr, refuted):
    """Add the AST ids of expr and every conjunct below it through nested ands to refuted.

    A model of a conjunct and a clause's negation satisfies every conjunct
    below it, so none of those implies the clause either, and the
    implication pass of assume skips them. The model comes from a failed
    implication check, or from a failed equivalence check whose model makes
    the clause false (so the conjunct true). The pass checked every
    candidate sharing a symbol with the clause, one solver call each: on
    QF_IDL qlock-4-10-8 (one assertion of a thousand nested ands, 196
    assumed clauses, ten of them implied by no single conjunct) a clause
    took up to 680 checks, and the replay 259 s; with the skips it makes
    8,251 checks in 141 s, the same certificate. A conjunct already
    in refuted is not walked again, so each clause walks every conjunct at
    most once.
    """
    pending = [expr]
    while pending:
        expr = pending.pop()
        if expr.get_id() in refuted:
            continue
        refuted.add(expr.get_id())
        if expr.decl().kind() == z3.Z3_OP_AND:
            pending.extend(expr.children())


def _symbols(expr):
    """Return the identifiers of the uninterpreted declarations occurring in expr.

    One traversal of the DAG with its own visited set: nothing is kept per
    subterm, so memory stays linear on deep terms such as ite chains.
    """
    symbols, seen, pending = set(), set(), [expr]
    while pending:
        node = pending.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        if node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            symbols.add(node.decl().get_id())
        pending.extend(node.children())
    return symbols


def _symbol_signature(symbols):
    """A hash of a set of symbols that the union with another set updates a symbol at a time (_index_sources)."""
    return sum(_mix(symbol) for symbol in symbols) & _WORD


class _Replay:
    def __init__(self, source, fragment, assertions, context, timeout=None):
        self.source, self.fragment, self.context = source, fragment, context
        self.time_limit, _ = _limits(timeout, None)
        self.deadline = time.monotonic() + self.time_limit
        self.assertions = list(assertions)
        self.dag = DagBuilder()
        self.assertion_nodes = [self.dag.expression(expr) for expr in self.assertions]
        self.normalizer = _Normalizer()
        self.assertions_by_id = {expr.get_id(): expr for expr in self.assertions}
        # (assertion, conjunct, position in this list), an and before its
        # conjuncts; source_parents[position] is the position of the and the
        # conjunct is an operand of, None for an assertion itself.
        # source_roots[position] is the position of its assertion, and
        # source_leaves[position] whether the conjunct is not an and.
        self.assumption_sources, self.source_parents, self.source_roots, self.source_leaves = [], [], [], []
        for assertion in self.assertions:
            base = len(self.assumption_sources)
            for conjunct, parent in _conjuncts(assertion):
                self.assumption_sources.append((assertion, conjunct, len(self.assumption_sources)))
                self.source_parents.append(None if parent is None else base + parent)
                self.source_roots.append(base)
                self.source_leaves.append(conjunct.decl().kind() != z3.Z3_OP_AND)
        self.source_sizes = [1] * len(self.assumption_sources)  # the sources at and below each (_CHECKED_CONJUNCTS)
        for position in reversed(range(len(self.assumption_sources))):
            if self.source_parents[position] is not None:
                self.source_sizes[self.source_parents[position]] += self.source_sizes[position]
        self.largest_source = max(self.source_sizes, default=0)  # an assertion's: no source is larger than its root
        self.and_elim_nodes = {}  # position of a source below an and -> the and-elim node deriving it
        # first (_all_leaves_core) -> (solver over every leaf conjunct, tracking literal id -> (literal, source))
        self.leaf_solvers = {}
        self.leaves_by_key = None  # literal key -> the first leaf conjunct of that key (_cut_disjunction)
        self.assumptions_by_key = None
        self.equivalence_directions = None  # literal keys of a clause -> the leaf x = y it is a direction of
        self.sources_by_symbol = None  # declaration id (None: no symbol) -> source positions
        self.symbol_signatures = None  # source position -> hash of its symbol set, with the index
        self.clauses = {}        # entry id -> (proof node, literal expressions)
        self.clause_keys = {}    # entry id -> precomputed literal keys for propagation
        self.literal_keys = {}   # AST id -> (literal kept alive, key)
        self.by_key = {}         # frozenset of literal keys -> [entry ids]
        self.occurrences = {}    # atom id -> set of entry ids
        self.units = {}          # atom id -> entry id of a unit clause
        self.empty = set()       # entry ids of empty clauses
        self.next_entry = 0
        self.root = None
        self.logged_clauses = {}
        self.trimmed = False
        self.uncertified = {}    # proof node of an axiom nothing certifies -> why (_require_certified)
        self.nonlinear = False   # whether the nonlinear solver left a lemma in the log (_nonlinear_lemma)
        self.default_maps = set()  # those of them that state the default value of a map
        self.asserted = self.dag.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0)
        self.hypothesis = self.dag.rule(z3.Z3_OP_PR_HYPOTHESIS, "hypothesis", 0)
        self.lemma = self.dag.rule(z3.Z3_OP_PR_LEMMA, "lemma", 1)
        self.mp = self.dag.rule(z3.Z3_OP_PR_MODUS_PONENS, "mp", 2)
        self.rewrite = self.dag.rule(z3.Z3_OP_PR_REWRITE, "rewrite", 0)
        self.and_elim = self.dag.rule(z3.Z3_OP_PR_AND_ELIM, "and-elim", 1)
        self.def_axiom = self.dag.rule(z3.Z3_OP_PR_DEF_AXIOM, "def-axiom", 0)
        self.gates = {}          # atom id -> atom, kept alive because z3 reuses identifiers
        self.gate_entries = {}   # atom id -> independently justified gate clauses
        self.alive = []          # every literal referenced by identifier-keyed tables

    # -- Boolean gate definitions ----------------------------------------

    def ensure_gates(self, literal):
        """Add the Tseitin clauses of every compound Boolean atom inside a literal.

        Z3's clause-log checker propagates through such definitions implicitly,
        so the log's rup steps may rely on them. Each gate clause is justified
        as a def-axiom, which the reconstructor proves independently. A Real
        or uninterpreted-sort ite term inside an atom gets the two clauses
        relating it to its branches, which the log also records as tseitin
        inferences.
        """
        pending = [literal]
        while pending:
            atom, _ = _strip(pending.pop())
            if atom.get_id() in self.gates:
                continue
            self.gates[atom.get_id()] = atom
            kind, args = atom.decl().kind(), atom.children()
            if not z3.is_bool(atom):
                clauses = []
                if kind == z3.Z3_OP_ITE:
                    clauses = [[z3.Not(args[0]), atom == args[1]], [args[0], atom == args[2]]]
                pending.extend(args)
                for clause in clauses:
                    node = self.dag.node(self.def_axiom, [self.dag.expression(self.clause_formula(clause))])
                    self.add_clause(node, clause)
                continue
            if (kind in _ARITH_PREDICATES or kind == z3.Z3_OP_UNINTERPRETED
                    or (kind in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT) and not z3.is_bool(args[0]))):
                pending.extend(args)  # Theory atoms: look for ite terms inside.
                continue
            if kind == z3.Z3_OP_OR:
                clauses = [[z3.Not(atom)] + args] + [[atom, z3.Not(arg)] for arg in args]
            elif kind == z3.Z3_OP_AND:
                clauses = [[atom] + [z3.Not(arg) for arg in args]] + [[z3.Not(atom), arg] for arg in args]
            elif kind == z3.Z3_OP_IMPLIES:
                clauses = [[z3.Not(atom), z3.Not(args[0]), args[1]], [atom, args[0]], [atom, z3.Not(args[1])]]
            elif kind in (z3.Z3_OP_EQ, z3.Z3_OP_IFF) and z3.is_bool(args[0]):
                clauses = [[z3.Not(atom), z3.Not(args[0]), args[1]], [z3.Not(atom), args[0], z3.Not(args[1])],
                           [atom, args[0], args[1]], [atom, z3.Not(args[0]), z3.Not(args[1])]]
            elif kind == z3.Z3_OP_XOR and len(args) == 1:
                # Z3 reads (xor p) as p. Its simplifier removes the node before
                # logging, so only a constructed (or future) log reaches here.
                clauses = [[atom, z3.Not(args[0])], [z3.Not(atom), args[0]]]
            elif kind == z3.Z3_OP_XOR:
                clauses = [[atom, z3.Not(args[0]), args[1]], [atom, args[0], z3.Not(args[1])],
                           [z3.Not(atom), args[0], args[1]], [z3.Not(atom), z3.Not(args[0]), z3.Not(args[1])]]
            elif kind == z3.Z3_OP_ITE:
                clauses = [[z3.Not(atom), z3.Not(args[0]), args[1]], [z3.Not(atom), args[0], args[2]],
                           [atom, z3.Not(args[0]), z3.Not(args[1])], [atom, args[0], z3.Not(args[2])]]
            else:
                continue
            pending.extend(args)
            entries = self.gate_entries[atom.get_id()] = []
            for clause in clauses:
                node = self.dag.node(self.def_axiom, [self.dag.expression(self.clause_formula(clause))])
                entries.append(self.add_clause(node, clause))

    # -- clause database -------------------------------------------------

    def clause_formula(self, literals):
        if not literals:
            return z3.BoolVal(False, self.context)
        if len(literals) == 1:
            return literals[0]
        return z3.Or(*literals)

    def literal_key(self, literal):
        ident = literal.get_id()
        cached = self.literal_keys.get(ident)
        if cached is None:
            cached = self.literal_keys[ident] = literal, _key(literal)
        return cached[1]

    def add_clause(self, node, literals):
        entry = self.next_entry
        self.next_entry += 1
        self.alive.extend(literals)
        self.clauses[entry] = (node, literals)
        self.clause_keys[entry] = tuple(self.literal_key(literal) for literal in literals)
        keys = frozenset(self.clause_keys[entry])
        self.by_key.setdefault(keys, []).append(entry)
        for atom, _ in keys:
            self.occurrences.setdefault(atom, set()).add(entry)
        if len(keys) == 1 and len(literals) == 1:
            self.units.setdefault(next(iter(keys))[0], entry)
        if not literals:
            self.empty.add(entry)
        return entry

    def delete_clause(self, literals):
        keys = frozenset(self.literal_key(literal) for literal in literals)
        entries = self.by_key.get(keys)
        if not entries:
            return  # Deleting an absent clause does not affect soundness.
        entry = entries.pop()
        _, stored = self.clauses.pop(entry)
        self.clause_keys.pop(entry)
        self.empty.discard(entry)
        for atom, _ in keys:
            self.occurrences[atom].discard(entry)
        if self.units.get(next(iter(keys))[0]) == entry:
            del self.units[next(iter(keys))[0]]
            for other in entries:
                if len(self.clauses[other][1]) == 1:
                    self.units[next(iter(keys))[0]] = other
                    break

    # -- assumptions -----------------------------------------------------

    def assume(self, literals):
        """Tie an assumed clause to an original assertion.

        In order of preference: the identical formula, an equivalent formula
        or conjunct (by canonical key, then by a bounded solver check) bridged
        with a rewrite, or an implying formula or conjunct bridged with a cnf
        theory lemma, for assertions that preprocessing split into clauses.
        A two-literal clause that is one direction of a leaf equivalence over
        Bool is tied to it before any check (_equivalence_direction).
        Before the first and above _LEAF_FIRST_SOURCES is checked (unless
        the leaves were tried already), and once an and is not decided (its
        check is cut off, or it is above _CHECKED_CONJUNCTS), leaf
        conjuncts that imply the clause together (_implying_leaves),
        bridged with a cnf theory lemma too.
        Tautological clauses need no source and become def-axiom nodes.
        """
        formula = self.clause_formula(literals)
        if _tautology(literals):
            return self.dag.node(self.def_axiom, [self.dag.expression(formula)])
        assertion = self.assertions_by_id.get(formula.get_id())
        if assertion is not None:
            return self.dag.node(self.asserted, [self.dag.expression(assertion)])
        target = self.normalizer.key(formula)
        if self.assumptions_by_key is None:
            self.assumptions_by_key = {}
            for source in self.assumption_sources:
                self.assumptions_by_key.setdefault(self.normalizer.key(source[1]), source)
        source = self.assumptions_by_key.get(target)
        if source is not None:
            assertion, conjunct, position = source
            return self._derive_assumption(assertion, position, conjunct, formula)
        source = self._equivalence_direction(literals)
        if source is not None:
            assertion, conjunct, position = source
            node = self._derive_assumption(assertion, position, conjunct, conjunct)
            return self._cnf_lemma([(node, conjunct)], literals)
        # A clause Z3 assumed on its nonlinear solver's word (nlsat) is no
        # assertion's: when its literals have a polynomial refutation it is a
        # theorem about the products, an nla th-lemma as in infer.
        lemma = self._polynomial_lemma(literals)
        if lemma is not None:
            return lemma
        candidates = self._candidate_sources(formula)
        # A conjunct a model shows consistent with the clause's negation does
        # not imply the clause, nor does any conjunct below it: such
        # candidates are skipped (_refute_conjuncts), which keeps the source
        # chosen and the order of the checks, and only drops checks that
        # could not succeed.
        refuted = set()
        for assertion, conjunct, position in self._equivalence_candidates(formula, candidates):
            result, solver = self._check(conjunct == formula)
            if result == z3.unsat:
                return self._derive_assumption(assertion, position, conjunct, formula)
            if result == z3.sat and z3.is_false(solver.model().eval(formula, model_completion=True)):
                # The conjunct holds and the clause does not: no implication either.
                _refute_conjuncts(conjunct, refuted)
        leaves_first = undecided = False
        for assertion, conjunct, position in candidates:
            if conjunct.get_id() in refuted:
                continue
            if self.source_sizes[position] > _CHECKED_CONJUNCTS:
                result = z3.unknown  # too large to hand to a solver, see _CHECKED_CONJUNCTS
            else:
                if not leaves_first and not undecided and self.source_sizes[position] > _LEAF_FIRST_SOURCES:
                    # A large and: the lemma is over the leaves that imply
                    # the clause (Z3's core, shrunk; as many as it keeps),
                    # each and-eliminated, or over the assertion when they
                    # are more than a quarter of it (_leaf_sources), not
                    # over the and. Without a core the search goes on as
                    # before this step, its own try of the leaves included.
                    # Once that try has run (an and above _CHECKED_CONJUNCTS
                    # or a cut-off check came first), the leaves are not
                    # tried again for the clause.
                    # The step has a solver over all leaves of its own: a
                    # check of them near the resource limit is decided or
                    # not depending on what that solver checked before, and
                    # sharing it cut off the core of a clause of QF_IDL
                    # qlock-4-10-9 that the search finds without the step.
                    leaves_first = True
                    sources = self._implying_leaves(formula, literals, candidates, first=True)
                    if sources is not None:
                        return self._cnf_lemma(sources, literals)
                result, _ = self._check(z3.Implies(conjunct, formula))
            if result == z3.unsat:
                source = self._derive_assumption(assertion, position, conjunct, conjunct)
                return self._cnf_lemma([(source, conjunct)], literals)
            if result == z3.sat:
                _refute_conjuncts(conjunct, refuted)
            elif not undecided and not self.source_leaves[position]:
                # An and too large to decide within the limit, and so, most
                # likely, is every and below it down to a small one: a
                # conjunction nested n levels deep cost up to n cut-off
                # checks per clause. An unsat core over the leaf conjuncts
                # settles the clause in a few checks, and with a lemma
                # over the leaves that imply it rather than over an and.
                undecided = True
                sources = self._implying_leaves(formula, literals, candidates)
                if sources is not None:
                    return self._cnf_lemma(sources, literals)
        # Preprocessing may combine several assertions, for example into the
        # empty clause, or simplify an ite inside one assertion under a unit
        # asserted by another.
        sources = self._implying_assertions(formula)
        if sources is not None:
            return self._cnf_lemma(sources, literals)
        raise ProofExportError("assumed clause does not match any original assertion: %s" % formula)

    def _equivalence_direction(self, literals):
        """The first leaf conjunct x = y over Bool of which a two-literal clause is one direction, or None.

        The clauses (or (not x) y) and (or x (not y)), in either order of
        the literals, follow from the leaf alone. Z3 logs one of them as
        assumed for an asserted q = (or a0 ...) or q = (and a0 ...): a
        bounded check of the implication costs in proportion to the width,
        and _RLIMIT cut it off from about 18,500 atoms (iter-165), so the
        clause is found by its literal keys in an index built once over
        the leaves, in time linear in them. Nothing is trusted: Lean proves
        the cnf lemma over the leaf, the one the solver's check makes.
        """
        if len(literals) != 2:
            return None
        keys = frozenset(self.literal_key(literal) for literal in literals)
        if len(keys) != 2:
            return None
        if self.equivalence_directions is None:
            self.equivalence_directions = {}
            for source in self.assumption_sources:
                conjunct = source[1]
                if (self.source_leaves[source[2]] and z3.is_eq(conjunct) and conjunct.num_args() == 2
                        and z3.is_bool(conjunct.arg(0))):
                    (x, px), (y, py) = _key(conjunct.arg(0)), _key(conjunct.arg(1))
                    self.equivalence_directions.setdefault(frozenset({(x, not px), (y, py)}), source)
                    self.equivalence_directions.setdefault(frozenset({(x, px), (y, not py)}), source)
        return self.equivalence_directions.get(keys)

    def _candidate_sources(self, formula):
        """Return the assumption sources that can be equivalent to formula or imply it.

        A satisfiable conjunct implies a non-valid clause only if the two share
        an uninterpreted symbol (an interpolant over no shared symbol is true
        or false), so the per-source solver checks skip the other conjuncts;
        a source or clause without symbols is always a candidate. The order
        of the sources is kept, an and before its conjuncts. Nothing is
        trusted by skipping: a clause no candidate ties to an assertion goes
        to the unsat-core fallback. A few sources are all searched: indexing
        them traverses every assertion, which costs more than the checks it
        saves.
        """
        if len(self.assumption_sources) <= _SEARCH_ALL_SOURCES:
            return self.assumption_sources
        if self.sources_by_symbol is None:
            self._index_sources()
        symbols = _symbols(formula)
        if not symbols:
            return self.assumption_sources
        positions = set(self.sources_by_symbol.get(None, ()))
        for symbol in symbols:
            for position in self.sources_by_symbol.get(symbol, ()):
                # A leaf over the symbol, and every and above it up to one
                # already taken. Of the ands no solver is given
                # (_CHECKED_CONJUNCTS) only the assertion stands for all:
                # the search does the same at each, and listing every
                # level above every leaf is the depth per clause.
                while position is not None and position not in positions:
                    positions.add(position)
                    position = self.source_parents[position]
                    if position is not None and self.source_sizes[position] > _CHECKED_CONJUNCTS:
                        positions.add(self.source_roots[position])
                        break
        return [self.assumption_sources[position] for position in sorted(positions)]

    def _index_sources(self):
        """Index the sources by symbol for _candidate_sources and _equivalence_candidates.

        sources_by_symbol lists, per symbol, the leaf conjuncts (not ands)
        over it, and under None the sources without symbols, ands included.
        An and shares a symbol with a clause exactly when a leaf below it
        does, so the ands are found from the leaves (source_parents) and
        are not listed: an and nested n levels deep is over the symbols of
        all n levels, and listing every and under each of its symbols took
        memory quadratic in the depth, as did the set of symbols kept for
        every and while the index was built (on QF_IDL PO4-10-PO4, 41,822
        levels, the replay peaked at 3.7 GB with them and at 0.5 GB
        without). symbol_signatures gives each conjunct a
        hash of its symbol set (_symbol_signature). Sources list an and
        before its conjuncts, so in reverse every conjunct is read before
        the and above it, which takes over the largest symbol set among its
        conjuncts and adds the others' symbols to it: no set is copied, and
        a symbol moves to a larger set about log n times.
        """
        self.sources_by_symbol = {}
        self.symbol_signatures = [0] * len(self.assumption_sources)
        gathered = {}  # position of an and -> [symbols of its conjuncts read so far, their signature]
        for position in reversed(range(len(self.assumption_sources))):
            if not self.source_leaves[position]:
                symbols, signature = gathered.pop(position, (set(), 0))
                if not symbols:
                    self.sources_by_symbol.setdefault(None, []).append(position)
            else:
                symbols = _symbols(self.assumption_sources[position][1])
                signature = _symbol_signature(symbols)
                for symbol in symbols or (None,):
                    self.sources_by_symbol.setdefault(symbol, []).append(position)
            self.symbol_signatures[position] = signature
            parent = self.source_parents[position]
            if parent is None:
                continue
            above = gathered.get(parent)
            if above is None:
                gathered[parent] = [symbols, signature]
                continue
            if len(above[0]) < len(symbols):
                symbols, above[0] = above[0], symbols
                signature, above[1] = above[1], signature
            for symbol in symbols:
                if symbol not in above[0]:
                    above[0].add(symbol)
                    above[1] = (above[1] + _mix(symbol)) & _WORD

    def _equivalence_candidates(self, formula, candidates):
        """Return the candidates worth a solver check for equivalence with formula.

        Those are the conjuncts over exactly its symbols, and the leaf
        conjuncts (not ands) over at least them: Z3's preprocessing may
        simplify a symbol away, as (f (* 0 y)) to (f 0). The skipped ones
        are the ands over more symbols, which were only ever refuted, one
        solver call each over the whole conjunct: a QF_IDL model checking
        input (FISCHER6-4-ninc) nesting a thousand ands checked seven
        clauses against every suffix conjunction, 12,207 calls of a 459 s
        export, before the first candidate, the whole assertion, implied
        each. A leaf is checked at most once per clause, so the checks stay
        linear in the size of the assertions. A conjunct equivalent to
        formula also implies it, so the implication pass of assume still
        ties a skipped one (through a cnf lemma rather than a rewrite);
        nothing is trusted by skipping. Symbol sets are compared by hash
        (_symbol_signature); a collision costs one check. A few sources are
        not indexed and are all checked. An and above _CHECKED_CONJUNCTS
        is not checked either; the implication pass ties it by its leaves.
        """
        if self.symbol_signatures is None:
            return candidates
        symbols = _symbols(formula)
        signature = _symbol_signature(symbols)
        if symbols:
            positions = set(self.sources_by_symbol.get(next(iter(symbols)), ()))
            for symbol in symbols:
                positions.intersection_update(self.sources_by_symbol.get(symbol, ()))
            covering = positions  # of leaves: the index lists no and under a symbol
        else:
            covering = None  # every source covers no symbols
        return [source for source in candidates
                if (self.symbol_signatures[source[2]] == signature
                    and self.source_sizes[source[2]] <= _CHECKED_CONJUNCTS)
                or (self.source_leaves[source[2]] and (covering is None or source[2] in covering))]

    def _implying_leaves(self, formula, literals, candidates, first=False):
        """Return (proof node, formula) sources from leaf conjuncts (not ands) that imply formula together, or None.

        A clause that is a leaf disjunction with disjuncts cut whose
        negations are leaves is tied to those leaves without a solver
        (_cut_disjunction). Otherwise an unsat core of the candidates' leaves with the negated formula
        or, when those do not imply it, of all leaves: a clause Z3
        simplified under a unit conjunct shares no symbol with that unit.
        None when no core is found (the leaves do not imply the formula,
        or a check is cut off): the search then goes on as before. Lean
        proves the lemma over the sources returned (_leaf_sources), or the
        certificate fails. first: the leaves-first step of assume.
        """
        core = self._cut_disjunction(literals, candidates)
        if core is not None:
            return self._core_sources(core)
        leaves = {}
        for source in candidates:
            if self.source_leaves[source[2]]:
                leaves.setdefault(source[1].get_id(), source)
        core = self._leaf_core(formula, list(leaves.values()))
        if core is None and len(candidates) < len(self.assumption_sources):
            core = self._all_leaves_core(formula, first)[1]
        return None if core is None else self._leaf_sources(formula, core)

    def _leaf_sources(self, formula, core):
        """The (proof node, formula) sources for a core of leaves implying formula, after shrinking it.

        Z3's cores are not minimal: the core is checked again on its own
        for as long as that leaves a smaller one. Each leaf of the core is
        and-eliminated from its assertion, unless the core is a large part
        of the assertions it draws on (more than a quarter of their
        sources): then those assertions are the sources, as they imply
        what their leaves do, and the lemma has one premise each instead
        of one per leaf (the empty clause of a chain of implications needs
        every conjunct).
        """
        while len(core) > 1:
            smaller = self._leaf_core(formula, core)
            if smaller is None or len(smaller) >= len(core):
                break
            core = smaller
        return self._core_sources(core)

    def _core_sources(self, core):
        """The (proof node, formula) sources of a core of leaves: each and-eliminated, or their assertions (_leaf_sources)."""
        roots = sorted({self.source_roots[position] for _, _, position in core})
        if 4 * len(core) > sum(self.source_sizes[root] for root in roots):
            assertions = dict.fromkeys(self.assumption_sources[root][1] for root in roots)
            return [(self.dag.node(self.asserted, [self.dag.expression(assertion)]), assertion)
                    for assertion in assertions]
        return [(self._derive_assumption(assertion, position, conjunct, conjunct), conjunct)
                for assertion, conjunct, position in core]

    def _cut_disjunction(self, literals, candidates):
        """The leaves [an or, units] that imply a clause Z3 cut out of the or under the units, or None.

        Z3 simplifies a disjunction under the unit conjuncts that refute some
        of its disjuncts before it logs it: a leaf conjunct (or b L1 ... Ln)
        next to the leaf (not b) is logged as the clause L1 ... Ln. The
        clause is implied by the or and one leaf negating each disjunct it
        lacks, and those are found by their literal keys, in time linear in
        the or: the solver's unsat core over every leaf (_leaf_core) found the
        same two leaves of wide_clause_under_a_unit up to about 6,400 bounds
        and was cut off by _RLIMIT beyond. The candidates are the leaf ors
        over the clause's symbols with at most _CUT_DISJUNCTS more disjuncts
        than the clause has literals. Nothing is trusted: the cnf lemma over
        the leaves is proved in Lean (proof_to_lean._cut_disjunction_proof).
        """
        keys = {self.literal_key(literal) for literal in literals}
        if not keys:
            return None
        for source in candidates:
            disjunction = source[1]
            if (not self.source_leaves[source[2]] or not z3.is_or(disjunction)
                    or not len(keys) < disjunction.num_args() <= len(keys) + _CUT_DISJUNCTS):
                continue
            disjuncts = {self.literal_key(disjunct) for disjunct in disjunction.children()}
            if not keys <= disjuncts:
                continue
            if self.leaves_by_key is None:
                self.leaves_by_key = {}
                for leaf in self.assumption_sources:
                    if self.source_leaves[leaf[2]]:
                        self.leaves_by_key.setdefault(self.literal_key(leaf[1]), leaf)
            units = [self.leaves_by_key.get((atom, not polarity)) for atom, polarity in disjuncts - keys]
            if all(units):
                return [source] + list({unit[2]: unit for unit in units}.values())
        return None

    def _leaf_core(self, formula, leaves):
        """The sources among leaves in an unsat core of them and the negated formula, None without one."""
        if not leaves:
            return None
        self._check_deadline()
        solver = z3.Solver(ctx=self.context)
        solver.set("rlimit", _RLIMIT)
        tracking = [z3.FreshBool("cnf_source", self.context) for _ in leaves]
        for literal, source in zip(tracking, leaves):
            solver.assert_and_track(source[1], literal)
        solver.add(z3.Not(formula))
        if solver.check() != z3.unsat:
            return None
        core = {literal.get_id() for literal in solver.unsat_core()}
        return [source for literal, source in zip(tracking, leaves) if literal.get_id() in core]

    def _all_leaves_core(self, formula, first=False):
        """The result of checking the negated formula with every leaf conjunct, and the sources in its unsat core.

        One solver holds the leaves for the whole replay, each tracked;
        a formula is checked between a push and a pop. The leaves-first
        step of assume (first) has a solver of its own, so that its checks
        are not in the history of the other one.
        """
        self._check_deadline()
        if self.leaf_solvers.get(first) is None:
            leaves = {}
            for source in self.assumption_sources:
                if self.source_leaves[source[2]]:
                    leaves.setdefault(source[1].get_id(), source)
            solver = z3.Solver(ctx=self.context)
            solver.set("rlimit", _RLIMIT)
            tracked = {}
            for source in leaves.values():
                literal = z3.FreshBool("cnf_source", self.context)
                solver.assert_and_track(source[1], literal)
                tracked[literal.get_id()] = (literal, source)
            self.leaf_solvers[first] = solver, tracked
        solver, tracked = self.leaf_solvers[first]
        solver.push()
        try:
            solver.add(z3.Not(formula))
            result = solver.check()
            if result != z3.unsat:
                return result, None
            core = {literal.get_id() for literal in solver.unsat_core()}
        finally:
            solver.pop()
        return result, [source for ident, (_, source) in tracked.items() if ident in core]

    def _implying_assertions(self, formula):
        """Return (asserted node, assertion) pairs for an unsat core of assertions implying formula, or None.

        The core keeps the cnf lemma small: Lean must prove it, and for an
        unsatisfiable input every clause follows from all assertions together.
        """
        assertions = list(dict.fromkeys(self.assertions, None))
        if not assertions:
            return None
        if self.largest_source > _CHECKED_CONJUNCTS:
            # An assertion too large to hand to a solver whole: a core of the leaves instead.
            result, core = self._all_leaves_core(formula)
            if result == z3.unknown:
                raise ProofExportError("resource limit reached while tying an assumed clause to the assertions: %s"
                                       % formula)
            return self._leaf_sources(formula, core) if result == z3.unsat else None
        self._check_deadline()
        solver = z3.Solver(ctx=self.context)
        solver.set("rlimit", _RLIMIT)
        tracking = [z3.FreshBool("cnf_source", self.context) for _ in assertions]
        for literal, assertion in zip(tracking, assertions):
            solver.assert_and_track(assertion, literal)
        solver.add(z3.Not(formula))
        result = solver.check()
        if result == z3.unknown:
            # This is the last resort, so a cut-off check must not read as a mismatch.
            raise ProofExportError("resource limit reached while tying an assumed clause to the assertions: %s"
                                   % formula)
        if result != z3.unsat:
            return None
        core = {literal.get_id() for literal in solver.unsat_core()}
        return [(self.dag.node(self.asserted, [self.dag.expression(assertion)]), assertion)
                for literal, assertion in zip(tracking, assertions) if literal.get_id() in core]

    def _cnf_lemma(self, sources, literals):
        """Derive a clause from source formulas that imply it, through a cnf theory lemma."""
        # A source whose negation is already a literal of the clause stays a
        # literal: resolving it away would also remove it from the clause.
        clause_keys = {_key(literal) for literal in literals}
        sources = [(node, formula) for node, formula in sources if _key(z3.Not(formula)) not in clause_keys]
        declaration = self.dag.rule(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", 0, [_CNF_HINT])
        lemma_literals = [z3.Not(formula) for _, formula in sources] + list(literals)
        lemma = self.dag.node(declaration, [self.dag.expression(self.clause_formula(lemma_literals))])
        self.alive.extend(lemma_literals)
        return self._resolve(lemma, [node for node, _ in sources], lemma_literals, list(literals))

    def _check_deadline(self):
        """Stop the replay once it has run for its time limit.

        Checked before every log command and every bounded solver call (the
        assumption search makes thousands on a deeply nested assertion), so
        the replay overruns its limit by at most one of either.
        """
        if time.monotonic() > self.deadline:
            raise ProofExportError("the clause-log replay exceeded the time limit of %d s" % self.time_limit)

    def _check(self, claim):
        """A bounded check of the negated claim: its result (unsat when the claim is valid) and the solver."""
        self._check_deadline()
        solver = z3.Solver(ctx=self.context)
        solver.set("rlimit", _RLIMIT)
        solver.add(z3.Not(claim))
        return solver.check(), solver

    def _derive_assumption(self, assertion, position, conjunct, formula):
        # One and-elim step per and above the conjunct (source_parents),
        # each made once: a conjunct starts from the nearest source above it
        # that an earlier one reached, so tying every conjunct of a deeply
        # nested assertion makes one step per conjunct, not one per level
        # each. The nodes and their order are those of walking each path
        # from the assertion.
        steps = []
        while self.source_parents[position] is not None and position not in self.and_elim_nodes:
            steps.append(position)
            position = self.source_parents[position]
        if self.source_parents[position] is None:
            node = self.dag.node(self.asserted, [self.dag.expression(assertion)])
        else:
            node = self.and_elim_nodes[position]
        for position in reversed(steps):
            node = self.and_elim_nodes[position] = self.dag.node(
                self.and_elim, [node, self.dag.expression(self.assumption_sources[position][1])])
        if conjunct.get_id() != formula.get_id():
            equivalence = self.dag.node(self.rewrite, [self.dag.expression(conjunct == formula)])
            node = self.dag.node(self.mp, [node, equivalence, self.dag.expression(formula)])
        return node

    # -- inferences ------------------------------------------------------

    def infer(self, literals, hint, dependencies=None):
        """Justify one logged clause.

        farkas, bound, implied-eq, euf, and arith hints list literals that are
        jointly contradictory, so the lemma is the clause of their complements.
        tseitin hints list the gate clause itself and become def-axiom nodes.
        alldiff hints list one of the two gate clauses relating a distinct
        below the root to the disjunction of its pairwise equalities; those
        of the right shape (_distinct_gate) become def-axiom nodes too. Any
        other alldiff clause (a root distinct, logged as assumed clauses since
        2026-10-20 but as alldiff inferences by older logs) is tied to the
        original assertions, never taken from the hint. A bare smt hint
        claims the logged clause is a theory tautology, and so does a
        datatype hint (an enumeration's case split or constructor clash).
        An nla or nla-unsupported hint marks a lemma of the nonlinear
        solver, certified by a polynomial refutation found again or not at
        all (_nonlinear_lemma).
        Whenever the lemma differs from the logged clause, the latter is
        derived from the lemma and the clause database by unit propagation.
        """
        if hint is None:
            return self.rup(literals, dependencies)
        name, pairs = hint
        if name in _NONLINEAR_HINTS:
            return self._nonlinear_lemma(name, pairs, literals)
        if name in ("tseitin", "alldiff"):
            lemma_literals = [literal for _, literal in pairs]
            if name == "alldiff" and not _distinct_gate(lemma_literals):
                lemma = self.assume(lemma_literals)
            else:
                lemma = self.dag.node(self.def_axiom, [self.dag.expression(self.clause_formula(lemma_literals))])
        else:
            # The arithmetic solver's axiom for a Real division by a numeral,
            # q = 0 or q * (p / q) = p, reaches the log with its first literal
            # as the constant true (the negation of the false disequality
            # (= q 0), elided from the clause). A true literal adds nothing to
            # a jointly contradictory set, so it is dropped before the shape
            # checks, which read linear atoms; a hint of nothing else stays
            # rejected.
            pairs = [(coefficient, literal) for coefficient, literal in pairs if not z3.is_true(literal)]
            if not pairs and name not in ("smt", "datatype"):
                raise ProofExportError("%s hint has no literals besides true" % name)
            if name == "arith":
                check_arith_hint(pairs)
            # (= (default (map f a b)) (f (default a) (default b))) holds
            # only for arrays constant at all but finitely many indices,
            # which Lean's _default cannot assume of a map's arguments. The
            # array solver states the axiom for every map it meets, whether
            # or not a conflict comes to rest on it, so the axiom is judged
            # only once the refutation is known to use it (_require_certified).
            default_map = name == "array" and any(_default_map_axiom(literal) for _, literal in pairs)
            certified = check_linear_hint(name, pairs) if name in _COEFFICIENT_HINTS else False
            parameters = [name]
            if certified or name == "implied-eq":
                # Coefficients that re-derive the lemma are kept for the
                # reconstructor to check again (implied-eq keeps its
                # placeholders); an integer lemma whose coefficients do not,
                # and a cut, carry none, which marks it as Lean's alone.
                parameters.extend(str(coefficient) for coefficient, _ in pairs)
            # A datatype hint lists the clause's complements, but may state
            # an equality the other way around ((= c0 blue) for the logged
            # (= blue c0)); Lean proves the logged clause from the
            # enumeration fields whichever way it is written.
            lemma_literals = (list(literals) if name in ("smt", "datatype")
                              else [_complement(literal) for _, literal in pairs])
            if name == "array" and len(pairs) == 1 and _store_axiom(pairs[0][1]):
                # The store axiom (= (select (store a i v) i) v), and the
                # constant-array and default-value axioms, list the equality
                # they propagate, not its complement (the array solver's
                # propagate_axiom); the log may state it the other way round,
                # as its one clause literal.
                equality = pairs[0][1]
                lemma_literals = (list(literals) if len(literals) == 1 and _same_equality(literals[0], equality)
                                  else [equality])
            if default_map:
                # The hint lists the equality the axiom propagates, like the
                # axioms above; the node stands for the logged clause as it is.
                lemma_literals = list(literals)
            declaration = self.dag.rule(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", 0, parameters)
            lemma = self.dag.node(declaration, [self.dag.expression(self.clause_formula(lemma_literals))])
            if default_map:
                self.uncertified[lemma] = "the default value of a map is not certified"
                self.default_maps.add(lemma)
        if {self.literal_key(literal) for literal in lemma_literals} == {self.literal_key(literal) for literal in literals}:
            return lemma, lemma_literals
        entry = self.add_clause(lemma, lemma_literals)
        try:
            return self.rup(literals, None if dependencies is None else dependencies + [entry])
        finally:
            self.delete_clause(self.clauses[entry][1]) if entry in self.clauses else None

    def _polynomial_lemma(self, literals):
        """An nla th-lemma node for a clause whose literals have a polynomial refutation, or None.

        The clause is then a theorem about the products of its Int terms:
        the reconstructor finds the refutation again and Lean proves the
        clause from the products of the bounds it denies.
        """
        facts = polynomial_facts(literals)
        if facts is None:
            return None
        self._check_deadline()
        if polynomial_refutation(facts) is None:
            return None
        self.nonlinear = True
        declaration = self.dag.rule(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", 0, [_POLYNOMIAL_HINT])
        return self.dag.node(declaration, [self.dag.expression(self.clause_formula(literals))])

    def _nonlinear_lemma(self, name, pairs, literals):
        """Justify a clause the nonlinear solver (nla_core) inferred: hint nla or nla-unsupported.

        The lemma is the logged clause, or the clause of the complements of
        the hint's literals, of which the logged one may have lost those
        false at the base level; it is then derived from the lemma by unit
        propagation over the whole clause database. When the literals of
        either have a polynomial refutation (products of two of the facts
        they deny and a linear combination, the evidence Z3 itself looks
        for; it is found again, the hint's is not read) the lemma is an nla
        th-lemma (_polynomial_lemma). Otherwise Lean has no proof of it: the
        node stands for the logged clause, a refutation that uses it is
        rejected (_require_certified), and one that does not leaves it out
        of the certificate.
        """
        self.nonlinear = True
        candidates = [list(literals)]
        if pairs and all(z3.is_bool(literal) for _, literal in pairs):
            # A literal the lemma rests on twice (an equality, as its two
            # bounds) is listed twice, and one may be written another way
            # than in the logged clause ((= x 1) for (= 1 x)): the logged
            # literal is kept, for the unit propagation.
            complements = {}
            for _, literal in pairs:
                complement = _complement(literal)
                complement = next((logged for logged in literals if _same_constraint(logged, complement)),
                                  complement)
                complements[complement.get_id()] = complement
            candidates.append(list(complements.values()))
        for lemma_literals in candidates:
            lemma = self._polynomial_lemma(lemma_literals)
            if lemma is None:
                continue
            if {self.literal_key(literal) for literal in lemma_literals} == {
                    self.literal_key(literal) for literal in literals}:
                return lemma, lemma_literals
            entry = self.add_clause(lemma, lemma_literals)
            try:
                return self.rup(literals)
            except ProofExportError as error:
                # Z3's trimmer takes the logged clause for an axiom, so a
                # trimmed log need not keep the unit clauses that make the
                # other literals false; the untrimmed log has them
                # (build_certificate replays it).
                if self.trimmed:
                    raise TrimmedAwayError(
                        "the trimmed log lacks the unit clauses under a lemma of the nonlinear solver "
                        "(the untrimmed log has them): %s" % error) from None
            finally:
                self.delete_clause(self.clauses[entry][1]) if entry in self.clauses else None
        declaration = self.dag.rule(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", 0, [name])
        lemma = self.dag.node(declaration, [self.dag.expression(self.clause_formula(literals))])
        self.uncertified[lemma] = ("the refutation uses a lemma of the nonlinear solver, "
                                   "which is not certified: %s" % name)
        return lemma, list(literals)

    def rup(self, literals, dependencies=None):
        """Derive a clause by unit propagation, as hypotheses, resolutions, and a lemma."""
        assigned = {}  # atom id -> (polarity, proof node)
        queue = []
        units, empty, occurrences = self.units, self.empty, self.occurrences
        if dependencies is not None:
            units, empty, occurrences = {}, set(), {}
            selected = set(dependencies)
            pending = ([self.literal_key(literal)[0] for literal in literals]
                       + [key[0] for entry in selected for key in self.clause_keys[entry]])
            seen = set()
            while pending:
                atom = pending.pop()
                if atom in seen:
                    continue
                seen.add(atom)
                for entry in self.gate_entries.get(atom, ()):
                    if entry not in selected:
                        selected.add(entry)
                        pending.extend(key[0] for key in self.clause_keys[entry])
            for entry in sorted(selected):
                _, stored = self.clauses[entry]
                if not stored:
                    empty.add(entry)
                elif len(stored) == 1:
                    units.setdefault(self.clause_keys[entry][0][0], entry)
                for atom, _ in self.clause_keys[entry]:
                    occurrences.setdefault(atom, set()).add(entry)

        def assign(atom, polarity, node):
            assigned[atom] = (polarity, node)
            queue.append(atom)

        conflict = None
        if empty:
            conflict = self.clauses[min(empty)][0]
        for literal in literals:
            if conflict is not None:
                break
            complement = _complement(literal)
            atom, polarity = self.literal_key(complement)
            node = self.dag.node(self.hypothesis, [self.dag.expression(complement)])
            if atom in assigned:
                if assigned[atom][0] != polarity:
                    # The clause contains complementary literals.
                    conflict = self._resolve(node, [assigned[atom][1]], [complement], [])
                    break
                continue
            assign(atom, polarity, node)
        for atom, entry in list(units.items()):
            if conflict is not None:
                break
            node, stored = self.clauses[entry]
            polarity = self.clause_keys[entry][0][1]
            if atom not in assigned:
                assign(atom, polarity, node)
            elif assigned[atom][0] != polarity:
                conflict = self._resolve(node, [assigned[atom][1]], stored, [])
        while conflict is None and queue:
            atom = queue.pop()
            for entry in list(occurrences.get(atom, ())):
                node, stored = self.clauses[entry]
                false_nodes, open_literal, open_key = [], None, None
                for literal, key in zip(stored, self.clause_keys[entry]):
                    state = assigned.get(key[0])
                    if state is None:
                        if open_key is not None and open_key != key:
                            open_literal = None
                            break
                        open_literal, open_key = literal, key
                    elif state[0] == key[1]:
                        break  # satisfied clause
                    else:
                        false_nodes.append(state[1])
                else:
                    if open_key is None:
                        conflict = self._resolve(node, false_nodes, stored, [])
                        break
                    if open_literal is not None and false_nodes:
                        derived = self._resolve(node, false_nodes, stored, [open_literal])
                        assign(open_key[0], open_key[1], derived)
                    continue
                if conflict is not None:
                    break
        if conflict is None:
            raise ProofExportError("inferred clause is not derivable by unit propagation: %s"
                                   % self.clause_formula(literals))
        formula = self.clause_formula(literals)
        return self.dag.node(self.lemma, [conflict, self.dag.expression(formula)]), literals

    def _resolve(self, clause_node, unit_nodes, clause_literals, remaining):
        units = list(dict.fromkeys(unit_nodes))
        declaration = self.dag.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 1 + len(units))
        conclusion = self.clause_formula(remaining)
        return self.dag.node(declaration, [clause_node] + units + [self.dag.expression(conclusion)])

    def _require_certified(self):
        """Reject a refutation that rests on an axiom nothing certifies (self.uncertified).

        One logged on the way but left unused (an untrimmed log keeps every
        clause the solver derived) is left out of the certificate instead
        (see run).

        The default-map axiom is certified when no assertion names a default
        value: the default values are then the array solver's own terms, and
        the reconstructor reads them all at one index that no store of the
        certificate writes (proof_to_lean's _generic_defaults), where the
        axiom holds of every map. An input that names one keeps Lean's
        _default, of which the axiom is not a theorem.
        """
        if not self.uncertified:
            return
        named = any(_names_default(assertion) for assertion in self.assertions)
        used, pending = set(), [self.root]
        while pending:
            node = pending.pop()
            if node not in used:
                used.add(node)
                pending.extend(self.dag.nodes[node]["arguments"])
        rejected = {node for node in used.intersection(self.uncertified)
                    if named or node not in self.default_maps}
        if rejected:
            raise ProofExportError(self.uncertified[min(rejected)])

    # -- driver ----------------------------------------------------------

    def run(self, text):
        terms = _Terms(self.context, self.assertions)
        # Boolean variables of the sat core that have no expression are logged
        # as fresh constants k!<n>, for example goal2sat's internal true literal
        # when a Boolean unit is asserted. The clauses assuming them are not
        # tied to any assertion and are dropped; dropping a clause only
        # removes support for later propagation steps, so every remaining
        # inference is still justified, and any inference mentioning such a
        # literal is rejected when it is built.
        phantoms = set()
        for command in _sexpressions(text):
            self._check_deadline()
            if not command or not isinstance(command[0], str):
                raise ProofExportError("malformed clause log command")
            head = command[0]
            annotation, dependencies = None, None
            if head in ("assume", "infer") and len(command) > 1:
                annotation = terms.dependencies(command[-1])
                if annotation is not None:
                    self.trimmed = True
                    ident, ids = annotation
                    if ident in self.logged_clauses or any(i not in self.logged_clauses for i in ids):
                        raise ProofExportError("duplicate or forward clause dependency")
                    dependencies = [self.logged_clauses[i] for i in ids]
                    command = command[:-1]
            if head == "declare-fun":
                if len(command) != 4 or not isinstance(command[1], str) or not isinstance(command[2], list):
                    raise ProofExportError("malformed declaration in the clause log")
                if command[3] == "Proof":
                    continue
                name = _symbol(command[1])
                if command[2] == []:
                    declared = name in terms.constants
                else:
                    declared = name in terms.functions and terms.functions[name].arity() == len(command[2])
                if not declared and command[2] == [] and command[3] == "Bool" and name.startswith("k!"):
                    phantoms.add(name)
                    continue
                if not declared and command[2] == [] and re.fullmatch(r"epsilon!\d+", name):
                    terms.constants[name] = _epsilon_witness(terms, name, command[3])
                    continue
                if not declared:
                    raise ProofExportError("the clause log declares a symbol absent from the input: %s"
                                           % command[1])
            elif head == "declare-sort":
                if len(command) != 3 or not isinstance(command[1], str) or command[2] != "0":
                    raise ProofExportError("malformed sort declaration in the clause log")
                if _symbol(command[1]) not in terms.sorts:
                    raise ProofExportError("the clause log declares a sort absent from the input: %s"
                                           % command[1])
            elif head == "declare-datatypes":
                # (declare-datatypes ((S 0) ...) (constructors ...)): only the
                # input's enumerations, whose constructors _Terms already knows.
                if (len(command) != 3 or not isinstance(command[1], list)
                        or any(not isinstance(entry, list) or len(entry) != 2 or not isinstance(entry[0], str)
                               or entry[1] != "0" for entry in command[1])):
                    raise ProofExportError("malformed datatype declaration in the clause log")
                for entry in command[1]:
                    if _symbol(entry[0]) not in terms.enumerations:
                        raise ProofExportError("the clause log declares a datatype that is not an enumeration "
                                               "of the input: %s" % entry[0])
            elif head == "define-const":
                if len(command) != 4 or not isinstance(command[1], str) or not isinstance(command[2], (str, list)):
                    raise ProofExportError("malformed definition in the clause log")
                terms.define(command[1], command[2], command[3])
            elif head in ("assume", "del") and phantoms and any(
                    isinstance(part, str) and _symbol(part) in phantoms
                    or isinstance(part, list) and part[:1] == ["not"] and len(part) == 2
                    and isinstance(part[1], str) and _symbol(part[1]) in phantoms
                    for part in command[1:]):
                continue  # a clause over a phantom literal is never tied to an assertion
            elif head in ("infer", "del") and any(terms.divides_by_zero(part) for part in command[1:]):
                # A clause the arithmetic solver states about a division by
                # zero (_Terms.divides_by_zero): the certificate has no term
                # for one, and the clause is left out. Like a clause over a
                # phantom literal, that only removes support for later
                # steps: an inference that needs it is not derivable by unit
                # propagation and rejects the log (in a trimmed log, a
                # clause that depends on it does, as a forward dependency).
                continue
            elif head == "assume":
                for part in command[1:]:
                    if terms.divides_by_zero(part):
                        # No assertion has such a term, so no assertion
                        # gives the clause.
                        raise ProofExportError("the clause log assumes a clause over a division by zero: %s"
                                               % _text(part))
                literals = [terms.build(part) for part in command[1:]]
                node = self.assume(literals)
                for literal in literals:
                    self.ensure_gates(literal)
                entry = self.add_clause(node, literals)
            elif head == "infer":
                if len(command) < 2:
                    raise ProofExportError("malformed inference in the clause log")
                hint = terms.hint(command[-1])
                literals = [terms.build(part) for part in command[1:-1]]
                for literal in literals + ([pair[1] for pair in hint[1]] if hint else []):
                    self.ensure_gates(literal)
                node, stored = self.infer(literals, hint, dependencies)
                if not literals:
                    self.root = node
                entry = self.add_clause(node, stored)
            elif head == "del":
                self.delete_clause([terms.build(part) for part in command[1:]])
            elif head in ("proofs", "set-option", "set-info", "set-logic"):
                continue
            else:
                raise ProofExportError("unsupported clause log command: %s" % head)
            if annotation is not None:
                self.logged_clauses[annotation[0]] = entry
        if self.root is None:
            # A contradiction found while asserting or during preprocessing is not
            # logged as an inference, and the log may even be empty. Derive the
            # empty clause by propagation, or tie it to the assertions directly.
            try:
                self.root, _ = self.rup([])
            except ProofExportError:
                self.root = self.assume([])
        self._require_certified()
        # A trimmed log keeps only the nodes the refutation uses; so does an
        # untrimmed one with an unused axiom nothing certifies, or whose
        # unused clauses mention default values over an index sort the
        # certificate cannot carry (the gates of the default values the array
        # solver introduces for maps over any index sort). If the refutation
        # uses one of the latter, the reconstructor rejects it. So does one
        # with lemmas of the nonlinear solver: the clauses it leaves unused
        # (assumed on nlsat's word, or tied to the assertions by a cnf
        # lemma) need not have a proof Lean finds.
        return self.dag.certificate(self.source, self.fragment, self.assertion_nodes, self.root,
                                    compact=(self.trimmed or terms.uncertified_defaults or bool(self.uncertified)
                                             or self.nonlinear))


def build_certificate(source, fragment, assertions, text, context, timeout=None):
    """Rebuild a clause log as an unverified z3-native-proof-dag bundle.

    timeout (seconds, default _TIME_LIMIT) bounds the replay's wall-clock
    time; exceeding it raises ProofExportError. When text is a TrimmedLog
    without the unit clauses a lemma of the nonlinear solver rests on
    (TrimmedAwayError), the log it was cut from is replayed instead, with a
    warning and within the same time; a trimmed log given as a plain string
    raises the error.
    """
    replay = _Replay(source, fragment, assertions, context, timeout)
    try:
        return replay.run(text)
    except TrimmedAwayError as error:
        untrimmed = getattr(text, "untrimmed", None)
        if untrimmed is None:
            raise
        warnings.warn("replaying the untrimmed log: %s" % error, RuntimeWarning)
        second = _Replay(source, fragment, assertions, context, timeout)
        second.deadline = replay.deadline
        return second.run(untrimmed)
