############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Export native Boolean, linear real arithmetic, and uninterpreted-function
# refutations for independent proof consumers.
############################################
"""Export an unverified native proof DAG for one propositional, QF_LRA, QF_LIA, QF_LIRA, QF_UF, QF_UFLRA, or QF_UFLIA SMT-LIB problem.

Two proof sources: the legacy proof object of the smt core and the sat.smt
clause log, both for every fragment; the integer ones (QF_LIA, QF_UFLIA,
including div and mod by a numeral and abs, and QF_LIRA, Int and Real
variables without conversions) are opt-in on both, since the
integer solver's cuts are certified by Lean alone. An incremental script
(push, pop, reset, several check-sat queries, assumptions) is certified one
query at a time: the certificate is about the assertions in scope at the
selected query (see query_snapshot).
"""

import argparse
from collections import Counter
from fractions import Fraction
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time

import z3


class ProofExportError(Exception):
    """The input or native proof is outside the exporter's supported fragment."""


_TOKEN = re.compile(
    r'\s+|;[^\r\n]*|"(?:[^"]|"")*"|\|[^|\\]*\||[()]|[^\s();"|#]+|#[xb][0-9a-fA-F]+',
    re.DOTALL,
)
_ASSERTION_COMMANDS = {
    "set-logic", "set-info", "declare-sort", "define-sort", "declare-const", "declare-fun", "define-fun",
    "define-const", "assert", "declare-datatype", "declare-datatypes",
}
# The queries a certificate can be about; a script may have several (see
# query_snapshot), and Z3 reads the arguments of check-sat as assumptions.
_QUERIES = {"check-sat", "check-sat-using", "check-sat-assuming"}
# Queries that only print: accepted anywhere (one argument), or after the
# check-sat they report on (no arguments), and dropped like get-proof. The
# exporter runs its own solver, so they are never answered here.
_INFORMATION_QUERIES = {"get-info", "get-option", "echo"}
_RESULT_QUERIES = {"get-proof", "get-model", "get-unsat-core", "get-assignment"}
# Commands that only print terms: values in the last model (get-value,
# eval), a term's simplification (simplify), the goals a tactic produces
# from the assertions (apply), a term (display), or the assertions
# (get-assertions). Z3 runs none of them on the assertion stack, so they are
# accepted anywhere with any arguments and dropped; after unsat or before any
# check-sat Z3 answers get-value and eval with an error and goes on.
# Dropping a command is sound only if it defines no names. The one way these
# can is a :named label, which Z3 keeps even when the command itself fails;
# a later definition of the same name is then an error in Z3 but would be the
# definition in the snapshot, so a dropped command with :named is rejected.
_OUTPUT_COMMANDS = {"get-value", "eval", "simplify", "apply", "display", "get-assertions"}
# Optimization commands: soft assertions (assert-soft), objectives (minimize,
# maximize), and get-objectives, which prints the objectives' values. With a
# soft assertion or an objective in scope, Z3's check-sat runs the
# optimization context over the assertions and assumptions as its hard
# constraints (cmd_context::check_sat), and neither a soft assertion nor an
# objective is one of them, so they are dropped like the output commands
# (:named inside one is rejected the same way). The certified theorem stays
# that the assertions in scope and the assumptions are contradictory. That is
# what the optimization context's unsat means when its first check of the
# hard constraints fails (opt::context::optimize); an unsat that reports an
# exhausted Pareto front or box (the hard constraints satisfiable) has no
# certificate, as the exporter's own solver finds the snapshot satisfiable.
_OPTIMIZATION_COMMANDS = {"assert-soft", "minimize", "maximize", "get-objectives"}
# set-option commands accepted and ignored, by Z3's parameter name with "-"
# and "_" identified. The certificate is a statement about the parsed
# assertions that Lean checks, so an option that only configures Z3's output,
# model production, resource limits, or search cannot change what is
# certified; these are the ones seen in SMT-LIB benchmarks and z3test's
# regressions. Anything else is rejected rather than ignored: options that
# change how the input is read (numeral-as-real, int-real-coercions,
# smtlib2_compliant, which makes Z3's scanner read "-1.0" as a symbol and
# disables Int/Real coercions, and rewriter.*) would certify a different
# reading of the input than Z3's, and the proof-production options the
# exporter sets itself (sat.smt, solver.proof.*, smt.clause_proof, the
# preprocessing switches of _NO_PREPROCESSING, combined_solver.*) select the
# evidence the exporter controls.
_IGNORED_OPTIONS = frozenset({
    # Output, models, and cores.
    "print_success", "print_warning", "produce_models", "produce_assignments", "produce_unsat_cores",
    "unsat_core", "produce_proofs", "proof", "model", "model_validate", "interactive_mode",
    "verbose", "stats", "type_check", "trace", "trace_file_name",
    # Resource limits and search configuration.
    "auto_config", "random_seed", "timeout", "rlimit", "reproducible_resource_limit",
    "smt.auto_config", "smt.arith.solver", "smt.random_seed", "smt.phase_selection",
    "smt.arith.random_initial_value", "smt.arith.eager_eq_axioms", "smt.arith.propagation_mode",
    "smt.mbqi", "smt.ematching", "smt.macro_finder", "smt.relevancy", "smt.theory_aware_branching",
    "smt.threads", "smt.case_split", "smt.delay_units", "smt.delay_units_threshold",
    "smt.restart_factor", "smt.restart_strategy", "smt.qi.cost", "smt.qi.eager_threshold",
    "smt.core.minimize", "sat.local_search", "sat.prob_search", "sat.random_seed",
    "nlsat.inline_vars", "nlsat.randomize", "parallel.enable", "tactic.default_tactic",
})
# Printing and model-presentation families, every member output-only, and the
# optimization context's parameters, which select how it searches for optima
# once the hard constraints are satisfiable (see _OPTIMIZATION_COMMANDS).
_IGNORED_OPTION_PREFIXES = ("pp.", "model.", "opt.")
_INPUT_READING_OPTIONS = ("numeral_as_real", "int_real_coercions", "smtlib2_compliant", "rewriter.")
# Z3's two names of the switch between scoped (false, the default) and global
# declarations; only false is accepted (see _check_option).
_SCOPED_DECLARATION_OPTIONS = ("global_decls", "global_declarations")
# Certificate sort names with a fixed meaning; an uninterpreted sort keeps its
# own name, which Z3's parser already keeps distinct from the built-in sorts.
_RESERVED_SORTS = ("Bool", "Real", "Int", "Proof")
_BOOLEAN_OPERATORS = {
    z3.Z3_OP_TRUE, z3.Z3_OP_FALSE, z3.Z3_OP_NOT, z3.Z3_OP_AND, z3.Z3_OP_OR,
    z3.Z3_OP_IMPLIES, z3.Z3_OP_XOR, z3.Z3_OP_IFF, z3.Z3_OP_EQ,
    z3.Z3_OP_DISTINCT, z3.Z3_OP_ITE,
}
# Pseudo-Boolean constraints over Boolean literals: ((_ at-most k) l1 ... ln)
# and ((_ at-least k) ...) count the true literals, ((_ pble k c1 ... cn) l1
# ... ln), pbge, and pbeq compare the sum of the coefficients of the true
# literals with k. Propositional input only, through the legacy proof object:
# theory_pb proves its propagations and conflicts as (_ th-lemma pb) steps,
# which Lean proves over the literals' 0/1 values, while the sat.smt core
# compiles the constraints away before its clause log starts (the log cites
# none of them, only bare smt clauses it would rest on).
_PSEUDO_BOOLEAN = {z3.Z3_OP_PB_AT_MOST, z3.Z3_OP_PB_AT_LEAST, z3.Z3_OP_PB_LE, z3.Z3_OP_PB_GE, z3.Z3_OP_PB_EQ}
# Linear real arithmetic: atoms over Real terms built from variables, numerals,
# sums, differences, negation, scaling by a numeral, division by a numeral,
# and Real-valued ite, whose value is a linear term under either branch, and
# abs, which SMT-LIB defines on Int only but Z3 accepts over Real with the
# same definition (ite (>= t 0) t (- t)).
# Linear integer arithmetic is the same fragment over Int without Real
# division, plus the integer div, mod, and rem by a nonzero numeral or a term
# (require_divisor) and abs, which are opaque atoms of the linear forms (Z3's
# arithmetic solver axiomatizes div, mod, and rem by explicit clauses, see
# proof_clause_log, and rewrites abs to an ite; rem, a Z3 extension, is mod
# by a nonnegative divisor and its negation by a negative one). Int and Real meet in qf_lira, where
# to_real injects Int terms into Real, to_int takes the floor of a Real term
# (an opaque Int atom, which Z3's arithmetic solver bounds by two axioms),
# and is_int tests a Real term (an integer numeral Z3 coerces to Real is
# read as a Real numeral, see _parse_snapshot).
# A product of two or more nonconstant Int terms, (* m n) or (* m (+ n 1)),
# is accepted as one more opaque atom of the linear forms: Z3's simplex
# solver has a variable for it, so its farkas, bound, implied-eq, and cut
# lemmas are linear combinations over the products, which the checks here
# re-derive and Lean proves (its Int * is the product, and grind normalizes
# polynomials). What Z3's nonlinear solver adds about a product from its
# factors (nla lemmas, bounds it propagates, clauses nlsat decides) is
# certified when a polynomial refutation of the clause is found again
# (polynomial_refutation); proof_clause_log rejects a refutation that uses
# a lemma of that solver without one. A product of
# Real terms stays rejected in the input: Real variables are Rat in Lean,
# which is faithful for linear constraints (a system with rational
# coefficients has a real solution exactly when it has a rational one) but
# not for polynomial ones ((= (* x x) 2.0) has a real solution and no
# rational one), so a theorem over Rat would not say that the input is
# unsatisfiable. An Int product has the same value under a real and a
# rational solution, which agree on the Int terms.
_ARITH_PREDICATES = {z3.Z3_OP_LE, z3.Z3_OP_GE, z3.Z3_OP_LT, z3.Z3_OP_GT}
_ARITH_OPERATORS = {z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS, z3.Z3_OP_MUL, z3.Z3_OP_DIV}
_ARITH_NAMES = {
    z3.Z3_OP_LE: "<=", z3.Z3_OP_GE: ">=", z3.Z3_OP_LT: "<", z3.Z3_OP_GT: ">",
    z3.Z3_OP_ADD: "+", z3.Z3_OP_SUB: "-", z3.Z3_OP_UMINUS: "-", z3.Z3_OP_MUL: "*",
    z3.Z3_OP_DIV: "/", z3.Z3_OP_IDIV: "div", z3.Z3_OP_MOD: "mod", z3.Z3_OP_REM: "rem", z3.Z3_OP_ABS: "abs",
}
# Clause-log hint encodings; replay handles each hint's clause convention.
# cut is the integer solver's hint for a Gomory cut or a gcd conflict: its
# pairs name the bounds the cut rests on, but no coefficients certify the
# rounding, so the clause is shape-checked here and proved by Lean alone,
# like euf.
_COEFFICIENT_HINTS = ("farkas", "bound", "implied-eq", "cut")
# The fragments over Int, certified through the clause log and Lean alone
# (see parse_assertions).
_INTEGER_FRAGMENTS = ("qf_lia", "qf_uflia", "qf_lira", "qf_uflira")
# arith is the hint of the arithmetic solver's own axioms (the div and mod
# definitions): like euf it lists jointly contradictory literals, and like cut
# it is shape-checked here and proved by Lean alone. array is the array
# solver's hint (QF_AX): its select-store and extensionality axioms list the
# complements of their clause like euf, while its store axiom lists the
# equality it propagates (see proof_clause_log._Replay.infer). datatype is the
# hint of the datatype solver over an enumeration: its case splits and
# constructor clashes, clauses of equalities between its terms and
# constructors, proved by Lean from the enumeration's fields.
_LITERAL_HINTS = ("euf", "tseitin", "smt", "alldiff", "arith", "array", "datatype")
# Synthesized by the exporter, not logged by Z3: an original assertion implies
# one of the clauses it was split into.
_CNF_HINT = "cnf"
# Hints of the legacy core's (_ th-lemma arith <hint> coefficients...) steps
# and the certificate hint each becomes. theory_lra labels LP conflicts
# farkas, bound propagations bound, and equality propagations implied-eq, with
# one coefficient per premise and per literal of the concluding clause;
# arith_eq_adapter's axioms tying an equality to its two inequalities are
# triangle-eq. The older theory_arith (smt.arith.solver=2, which the
# frontend's tactic preamble used to select for difference-logic input)
# labels its propagations assign-bounds and eq-propagate and weights the
# antecedents only, so the propagated literal's weight of 1 is added here.
# Over Int, theory_lra's cuts and its div/mod axioms are bare (_ th-lemma
# arith) steps, kept as the arith hint, and a conflict whose coefficients
# theory_lra could not certify itself is (_ th-lemma arith unsupported),
# kept as a coefficient-free farkas (see _th_lemma_parameters); any other
# hint name (nla, gomory-cut, gcd-test) is rejected.
_LEGACY_HINTS = {
    "farkas": "farkas", "bound": "bound", "assign-bounds": "bound",
    "implied-eq": "implied-eq", "eq-propagate": "implied-eq", "triangle-eq": "triangle-eq",
}
# The clause log starts after preprocessing, so every pass that rewrites one
# assertion using another is disabled. bound_simplifier runs solve_eqs and
# propagate_values internally regardless of their own options. The smt.*
# options reach the core's own simplifiers only: for a non-incremental
# check-sat the frontend's combined solver first runs the tactic of the
# input's logic (simplify, propagate-values, ctx-simplify, solve-eqs, and
# elim-uncnstr for logics without a dedicated tactic, QF_UFLRA among them),
# whose passes ignore the smt.* options, introduce fresh k!N constants for
# unconstrained subterms, and Ackermannize uninterpreted predicates over
# Bool. combined_solver.ignore_solver1 sends the assertions to the sat.smt
# core directly, so the log refers to the input's own symbols. The legacy
# exporter sets the same option on its solver (see export_certificate).
_NO_PREPROCESSING = (
    "(set-option :combined_solver.ignore_solver1 true)\n"
    "(set-option :smt.solve_eqs false)\n(set-option :smt.propagate_values false)\n"
    "(set-option :smt.elim_unconstrained false)\n(set-option :smt.bound_simplifier false)\n"
)


def _commands(source):
    position, depth, start = 0, 0, 0
    tokens = []
    while position < len(source):
        match = _TOKEN.match(source, position)
        if match is None:
            raise ProofExportError("unsupported or unterminated token at character %d" % position)
        position = match.end()
        token = match.group()
        if token.isspace() or token.startswith(";"):
            continue
        if depth == 0:
            if token != "(":
                raise ProofExportError("expected a top-level SMT-LIB command")
            start, tokens = match.start(), []
        tokens.append(token)
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
        if depth == 0:
            if len(tokens) < 3:
                raise ProofExportError("expected an SMT-LIB command name")
            yield tokens, source[start:position]
    if depth:
        raise ProofExportError("unterminated SMT-LIB command")


def _check_option(tokens):
    """Reject a set-option command unless ignoring it leaves the certified statement unchanged."""
    if len(tokens) != 5 or not tokens[2].startswith(":"):
        raise ProofExportError("set-option takes one keyword and one value")
    option = tokens[2][1:].replace("-", "_")
    if option.startswith(_INPUT_READING_OPTIONS):
        raise ProofExportError("option %s changes how the input is read and is not supported" % tokens[2])
    if option in _SCOPED_DECLARATION_OPTIONS:
        # false is Z3's default, the scoping query_snapshot replays; true
        # would keep declarations made inside a popped scope.
        if tokens[3] != "false":
            raise ProofExportError("option %s %s makes declarations global and is not supported"
                                   % (tokens[2], tokens[3]))
        return
    if option not in _IGNORED_OPTIONS and not option.startswith(_IGNORED_OPTION_PREFIXES):
        raise ProofExportError("option %s is not supported; only output, model, resource, and search "
                               "options are ignored" % tokens[2])


def _scope_count(tokens):
    """Return the numeral argument of a push or pop command (1 when absent)."""
    if len(tokens) == 3:
        return 1
    if len(tokens) == 4 and tokens[2].isdigit():
        return int(tokens[2])
    raise ProofExportError("%s takes at most one numeral" % tokens[1])


def _is_symbol(token):
    """Whether a token is an SMT-LIB symbol (simple or quoted), not a numeral, keyword, string, or parenthesis."""
    return token not in ("(", ")") and not token.startswith((":", '"', "#")) and not token[0].isdigit()


def _check_sort_definition(tokens):
    """Reject a define-sort command that is not (define-sort name (parameters) sort).

    Z3's parser expands every use of the alias, substituting the parameters,
    so the parsed assertions, the clause log, and the certificate mention
    only the expanded sorts, which are checked like any other; Z3 also rejects
    an unknown sort in the body and a name already declared or defined. The
    shape is checked here so that the exporter, not a later stage, rejects a
    malformed definition, and repeated parameters are rejected because Z3
    accepts them without a defined meaning.
    """
    malformed = ProofExportError("define-sort takes a name, a parenthesized list of parameters, and one sort")
    if len(tokens) < 7 or not _is_symbol(tokens[2]) or tokens[3] != "(" or ")" not in tokens[4:]:
        raise malformed
    close = tokens.index(")", 4)
    parameters, body = tokens[4:close], tokens[close + 1:-1]
    if not all(_is_symbol(parameter) for parameter in parameters):
        raise malformed
    if len(set(parameters)) != len(parameters):
        raise ProofExportError("define-sort %s repeats a parameter" % tokens[2])
    if len(body) == 1:
        if not _is_symbol(body[0]):
            raise malformed
        return
    # A parenthesized sort application: the command is balanced, so the body
    # is one sort exactly when its first parenthesis closes at its last token.
    depth = 0
    for index, token in enumerate(body):
        depth += {"(": 1, ")": -1}.get(token, 0)
        if depth <= 0 and index != len(body) - 1:
            raise malformed
    if not body or body[0] != "(" or depth != 0:
        raise malformed


def _assumption_commands(tokens):
    """Return the assumptions of a check-sat query as assert commands.

    check-sat-assuming lists them in parentheses; Z3 also takes them as the
    arguments of check-sat. The exporter does not restrict them to literals:
    Z3's parser type-checks each one as an assertion of the snapshot, and the
    certified theorem states them next to the asserted formulas.
    """
    terms = tokens[2:-1]
    if tokens[1] == "check-sat-assuming":
        if len(terms) < 2 or terms[0] != "(" or terms[-1] != ")":
            raise ProofExportError("check-sat-assuming takes a parenthesized list of assumptions")
        terms = terms[1:-1]
    commands, start, depth = [], 0, 0
    for index, token in enumerate(terms):
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0:
                # "(check-sat-assuming (p) (q))": the list closed early.
                raise ProofExportError("check-sat-assuming takes a parenthesized list of assumptions")
        if depth == 0:
            commands.append("(assert %s)" % " ".join(terms[start:index + 1]))
            start = index + 1
    return commands


def query_snapshot(source, query=None):
    """Return the assertion snapshot of one check-sat query of an SMT-LIB script.

    The result is (commands, index, count): the declarations, definitions,
    and assertions in scope at the selected query, as SMT-LIB text without
    the queries, the zero-based index of that query among the script's
    check-sat, check-sat-using, and check-sat-assuming commands, and the
    number of such commands. push, pop, reset, and reset-assertions are
    replayed as Z3 does with its default of scoped declarations: a
    declaration or define-sort alias made inside a popped scope is gone with
    its assertions,
    reset-assertions removes every assertion but keeps the declarations and
    the open scopes (cmd_context::reset_assertions), and reset clears
    everything. The assumptions
    of a query are part of its snapshot, so the certified theorem is that
    the assertions in scope together with the assumptions are contradictory.
    With query None the script must have at most one query; a script
    without any is one query over its final state. The certificate records
    the index, and the reconstructor rebuilds the same snapshot from the
    original input, so the statement Lean checks is a statement about the
    selected query, never about the certificate's own copy of it. Commands
    that only print (_INFORMATION_QUERIES, _RESULT_QUERIES, _OUTPUT_COMMANDS)
    and the optimization commands (_OPTIMIZATION_COMMANDS) are dropped, and
    the script ends at exit, as Z3's parser stops there.
    """
    if query is not None and (type(query) is not int or query < 0):
        raise ProofExportError("the query index must be a nonnegative integer")
    scopes = [[]]
    snapshot, count = None, 0
    checked, requested_proof = False, False
    for tokens, text in _commands(source):
        name = tokens[1]
        if name in _QUERIES:
            # The tactic only configures Z3's search; the exporter runs its own
            # solver and Lean checks the result, so it is validated no further.
            if name == "check-sat-using" and len(tokens) < 4:
                raise ProofExportError("check-sat-using must name a tactic")
            if query is None or query == count:
                commands = [command for scope in scopes for _, command in scope]
                if name != "check-sat-using":
                    commands.extend(_assumption_commands(tokens))
                snapshot = "\n".join(commands)
            count += 1
            checked, requested_proof = True, False
        elif name in _RESULT_QUERIES or name == "exit":
            if tokens != ["(", name, ")"]:
                raise ProofExportError("%s must have no arguments" % name)
            if name == "exit":
                # Z3's parser stops at exit (stop_parser_exception) without
                # reading further, so neither does the snapshot: a later
                # command, even a malformed one, is no part of the script.
                break
            if name == "get-proof":
                if not checked or requested_proof:
                    raise ProofExportError("get-proof must occur once, after check-sat")
                requested_proof = True
            elif not checked:
                raise ProofExportError("%s must occur after check-sat" % name)
        elif name in _INFORMATION_QUERIES:
            if len(tokens) != 4:
                raise ProofExportError("%s takes one argument" % name)
        elif name in _OUTPUT_COMMANDS or name in _OPTIMIZATION_COMMANDS:
            if ":named" in tokens:
                raise ProofExportError("a :named label inside %s defines a name and is not supported" % name)
        elif name == "push":
            scopes.extend([] for _ in range(_scope_count(tokens)))
        elif name == "pop":
            depth = _scope_count(tokens)
            if depth >= len(scopes):
                raise ProofExportError("pop %d exceeds the %d open scopes" % (depth, len(scopes) - 1))
            del scopes[len(scopes) - depth:]
        elif name == "reset":
            if tokens != ["(", name, ")"]:
                raise ProofExportError("reset must have no arguments")
            # Z3 forgets the last result too: get-model after reset fails.
            scopes, checked, requested_proof = [[]], False, False
        elif name == "reset-assertions":
            # As in Z3 (not SMT-LIB's "pop every scope"): the assertions go,
            # the declarations and the scope stack stay, and a later pop
            # still drops the declarations of its scope.
            if tokens != ["(", name, ")"]:
                raise ProofExportError("reset-assertions must have no arguments")
            scopes = [[entry for entry in scope if entry[0] != "assert"] for scope in scopes]
        elif name == "set-option":
            _check_option(tokens)
        elif name in _ASSERTION_COMMANDS:
            if name == "declare-sort" and tokens[3:] not in ([")"], ["0", ")"]):
                raise ProofExportError("only uninterpreted sorts of arity 0 are supported")
            if name == "define-sort":
                _check_sort_definition(tokens)
            if name in ("declare-datatype", "declare-datatypes") and (
                    "par" in tokens or (name == "declare-datatypes" and tokens[3:4] not in (["("], [")"]))):
                # An instance of a parametric datatype keeps the datatype's own
                # name, so (E Int) and (E Bool) would share one certificate sort.
                # SMT-LIB 2.6 writes the parameters with par; 2.5 lists them
                # first, (declare-datatypes (T) ((E A B))), where the
                # non-parametric form starts with () and 2.6 with ((E 0) ...).
                raise ProofExportError("parametric datatypes are not supported")
            scopes[-1].append((name, text))
        else:
            raise ProofExportError("unsupported SMT-LIB command: %s" % name)
    if count == 0 and query in (None, 0):
        # Z3's assertion parser ignores queries; validate them before removing them.
        return "\n".join(command for scope in scopes for _, command in scope), 0, 0
    if query is None and count > 1:
        raise ProofExportError("the script has %d check-sat queries; select one by its zero-based index "
                               "(--query)" % count)
    if snapshot is None:
        raise ProofExportError("the script has %d check-sat %s, so query %d does not exist"
                               % (count, "query" if count == 1 else "queries", query))
    return snapshot, (0 if query is None else query), count


def _assertion_commands(source, query=None):
    return query_snapshot(source, query)[0]


# The Int operators _real_counterpart rebuilds over Real, by their Z3 API constructors.
_REAL_COUNTERPARTS = {
    z3.Z3_OP_ADD: z3.Z3_mk_add, z3.Z3_OP_SUB: z3.Z3_mk_sub, z3.Z3_OP_MUL: z3.Z3_mk_mul,
    z3.Z3_OP_UMINUS: lambda reference, size, array: z3.Z3_mk_unary_minus(reference, array[0]),
    z3.Z3_OP_ABS: lambda reference, size, array: z3.Z3_mk_abs(reference, array[0]),
}


def _parse_snapshot(source, context, query=None):
    """Parse the assertion snapshot of a query, with integer numerals coerced to Real read as Real numerals.

    Under a logic with both Int and Real (none declared, or ALL), Z3 reads an
    integer numeral where a Real is expected as an Int term under to_real,
    around the largest Int subterm: (* 2 x) over a Real x is
    (* (to_real 2) x), (/ 1 5) is (/ (to_real 1) (to_real 5)), and (- 5 1) is
    (to_real (- 5 1)), where QF_LRA reads 2.0, (/ 1.0 5.0), and (- 5.0 1.0).
    SMT-LIB defines to_real as the injection of the integers into the reals,
    so (to_real t) of a term t built from numerals is replaced by t over Real
    (_real_counterpart) before anything else reads the assertions: the
    fragment, the exporter's solver and replay, and the reconstructor's
    statement all see the input as QF_LRA reads it, and the z3 executable's
    rewriter folds such a coercion to a Real numeral before logging. A
    to_real of such a term written explicitly, under any logic, is read the
    same way. to_real of any other Int term (a variable, an application, an
    ite, whose coercion the log keeps) stays: the input relates the sorts
    (qf_lira).
    """
    assertions = list(z3.parse_smt2_string(_assertion_commands(source, query), ctx=context))
    pending, seen, coerced = list(assertions), set(), []
    while pending:
        expr = pending.pop()
        if not z3.is_app(expr) or expr.get_id() in seen:
            continue
        seen.add(expr.get_id())
        if expr.decl().kind() == z3.Z3_OP_TO_REAL and z3.is_int(expr.arg(0)):
            counterpart = _real_counterpart(expr.arg(0), context)
            if counterpart is not None:
                coerced.append((expr, counterpart))
                continue
        pending.extend(expr.children())
    if not coerced:
        return assertions
    return [z3.substitute(assertion, *coerced) for assertion in assertions]


def _real_counterpart(expr, context):
    """The Real term QF_LRA reads for (to_real expr), or None unless expr is built from numerals.

    Numerals become Real numerals of the same value, and sums, differences,
    products, negations, and abs over such terms the same operation over
    their counterparts (the injection commutes with each, abs included:
    QF_LRA reads (abs 3) as the Real abs of 3.0), so the statement keeps the
    input's structure. Any other Int term (a variable, an application, an
    ite, div, mod) has none.
    """
    counterparts = {}
    pending = [(expr, False)]
    while pending:
        node, expanded = pending.pop()
        if node.get_id() in counterparts:
            continue
        kind = node.decl().kind()
        if kind == z3.Z3_OP_ANUM:
            counterparts[node.get_id()] = z3.RealVal(node.as_long(), ctx=context)
        elif kind not in _REAL_COUNTERPARTS:
            counterparts[node.get_id()] = None
        elif not expanded:
            pending.append((node, True))
            pending.extend((child, False) for child in node.children())
        else:
            children = [counterparts[child.get_id()] for child in node.children()]
            if any(child is None for child in children):
                counterparts[node.get_id()] = None
            else:
                array = (z3.Ast * len(children))(*(child.as_ast() for child in children))
                counterparts[node.get_id()] = z3.ArithRef(
                    _REAL_COUNTERPARTS[kind](context.ref(), len(children), array), context)
    return counterparts[expr.get_id()]


def _is_numeral(expr):
    return z3.is_app(expr) and expr.decl().kind() == z3.Z3_OP_ANUM


def numeral_value(expr):
    """Return the exact rational value of a Real or Int numeral."""
    if not _is_numeral(expr):
        raise ProofExportError("expected a numeral")
    if z3.is_int_value(expr):
        return Fraction(int(expr.as_string()))
    return Fraction(str(expr.as_fraction()))


def constant_value(expr, memo=None):
    """Return the rational value of a variable-free Real or Int term, or None.

    Iterative over an explicit stack (at 2,000 levels of (+ t 1) the
    recursion overflowed Python's stack). memo, a dict by AST id the caller
    keeps for one walk over a term it holds (so no id is reused meanwhile),
    shares the values of subterms between calls: the clause-log replay asks
    it of every subterm of a linear form (proof_clause_log's _linear), 161,214
    calls on a chain of 400 (+ t 1) without one. A memo kept across walks
    would keep every term and its context alive (a module-level one ran the
    test process past its z3 memory limit).
    """
    values = {} if memo is None else memo
    pending = [(expr, False)]
    while pending:
        current, expanded = pending.pop()
        key = current.get_id()
        if key in values:
            continue
        kind = current.decl().kind()
        if kind == z3.Z3_OP_ANUM:
            values[key] = numeral_value(current)
            continue
        if kind not in _ARITH_OPERATORS:
            values[key] = None
            continue
        children = current.children()
        if not expanded:
            pending.append((current, True))
            pending.extend((child, False) for child in children)
            continue
        parts = [values[child.get_id()] for child in children]
        if any(part is None for part in parts):
            value = None
        elif kind == z3.Z3_OP_ADD:
            value = sum(parts, Fraction(0))
        elif kind == z3.Z3_OP_SUB:
            value = parts[0] - sum(parts[1:], Fraction(0))
        elif kind == z3.Z3_OP_UMINUS:
            value = -parts[0]
        elif kind == z3.Z3_OP_MUL:
            value = Fraction(1)
            for factor in parts:
                value *= factor
        elif parts[1] == 0:
            raise ProofExportError("division by zero")
        else:
            value = parts[0] / parts[1]
        values[key] = value
    return values[expr.get_id()]


def integer_divisor(expr):
    """Return the nonzero constant divisor of an Int div, mod, or rem term, rejecting any other.

    SMT-LIB leaves div and mod by zero uninterpreted, while Lean's Int
    division and remainder are total functions (x / 0 = 0), so a proof over
    them would cover one interpretation only; a nonconstant divisor is
    nonlinear. Away from zero the two agree: SMT-LIB's div and mod are
    Euclidean (0 <= mod < |divisor|), as Lean's Int / and % are.
    """
    divisor = constant_value(expr.arg(1))
    if divisor is None or divisor == 0:
        raise ProofExportError("integer %s is supported only by a nonzero constant" % expr.decl().name())
    return divisor


def require_divisor(expr):
    """Check the divisor of an Int div, mod, or rem term: its nonzero constant value, or None for a term.

    div, mod, and rem by an Int term are accepted: SMT-LIB's div and mod
    by a nonzero divisor are Lean's Euclidean / and %, and by zero any
    function of the dividend, which the Lean encoding quantifies over
    (proof_to_lean's _div0 and _mod0), never Lean's x / 0 = 0; Z3's rem is
    (ite (>= y 0) (mod x y) (- (mod x y))) over that mod, at a zero divisor
    too, never Lean's truncating Int.tmod. A divisor that is the constant
    zero (a dead division the certificate would have to state as such)
    stays rejected (integer_divisor).
    """
    if constant_value(expr.arg(1)) is None:
        return None
    return integer_divisor(expr)


def _require_linear_arithmetic(expr):
    """Reject Real or Int terms outside the arithmetic fragment: linear forms over atoms.

    A product by constants scales a linear form; one of several nonconstant
    factors is an atom over Int and rejected over Real, where the Rat
    encoding is faithful for linear constraints only (see the comment above
    _ARITH_PREDICATES). Real division by a term stays rejected (x / 0 is
    uninterpreted in SMT-LIB and 0 in Lean), and so does a power.
    Real division is accepted by a nonzero constant, integer div and mod by
    a nonzero constant or an Int term (require_divisor), rem too, abs over
    Int or Real, to_real of an Int term
    (the injection, linear in its argument), and to_int of a Real term (the
    floor, an atom of the linear forms like div). is_int, a predicate, is
    accepted by classify_fragment.
    """
    kind = expr.decl().kind()
    # abs over Real is accepted too: SMT-LIB defines abs on Int only, but Z3
    # reads a Real abs by the same definition, (ite (>= t 0) t (- t)), which
    # the reconstructor states over Rat.
    if kind in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ANUM, z3.Z3_OP_ABS, z3.Z3_OP_SELECT):
        # Variables, applications of uninterpreted functions, reads of arrays
        # (their arrays are checked as they are visited), and abs are the
        # atoms of linear forms.
        pass
    elif kind == z3.Z3_OP_MUL:
        if not z3.is_int(expr) and sum(1 for child in expr.children() if constant_value(child) is None) > 1:
            raise ProofExportError("nonlinear multiplication is supported over Int only: a product of Real terms "
                                   "is not certified")
    elif kind == z3.Z3_OP_DIV:
        divisor = constant_value(expr.arg(1))
        if divisor is None or divisor == 0:
            raise ProofExportError("division is supported only by a nonzero constant")
    elif kind in (z3.Z3_OP_IDIV, z3.Z3_OP_MOD, z3.Z3_OP_REM):
        require_divisor(expr)
    elif kind in (z3.Z3_OP_TO_REAL, z3.Z3_OP_TO_INT):
        pass  # Its argument is checked like any other term.
    elif kind not in (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS, z3.Z3_OP_ITE):
        raise ProofExportError("unsupported arithmetic operator: %s" % expr.decl().name())


def pseudo_boolean_parameters(decl):
    """Return a pseudo-Boolean declaration's bound and coefficients as decimal strings.

    at-most and at-least take the bound alone; pble, pbge, and pbeq take the
    bound and one coefficient per argument. Z3's parser accepts numerals
    only, but its rewriter could produce other rationals; anything but
    integers is rejected.
    """
    parameters = decl.params()
    expected = 1 if decl.kind() in (z3.Z3_OP_PB_AT_MOST, z3.Z3_OP_PB_AT_LEAST) else 1 + decl.arity()
    if len(parameters) != expected:
        raise ProofExportError("invalid pseudo-Boolean declaration: %s" % decl.name())
    values = []
    for parameter in parameters:
        try:
            value = Fraction(str(parameter))
        except (ValueError, ZeroDivisionError):
            value = None
        if isinstance(parameter, (bool, float)) or value is None or value.denominator != 1:
            raise ProofExportError("pseudo-Boolean coefficients must be integers: %s" % decl.name())
        values.append(str(value.numerator))
    return values


def _require_pseudo_boolean(expr):
    """Check a pseudo-Boolean constraint: integer parameters over Boolean variables and their negations.

    Lean reads each argument as its 0/1 value and proves the constraint's
    steps by integer arithmetic over the variables' values (see
    proof_to_lean), so an argument may not be any other formula.
    """
    pseudo_boolean_parameters(expr.decl())
    for argument in expr.children():
        # One negation at most: the legacy core rewrites (not (not a)) inside
        # the constraint by a congruence step the reconstruction does not take.
        if z3.is_not(argument):
            argument = argument.arg(0)
        if not (z3.is_const(argument) and argument.decl().kind() == z3.Z3_OP_UNINTERPRETED):
            raise ProofExportError("pseudo-Boolean arguments must be Boolean variables or their negations: %s" % expr)


def _mentions_pseudo_boolean(assertions):
    pending, seen = list(assertions), set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        if expr.decl().kind() in _PSEUDO_BOOLEAN:
            return True
        pending.extend(expr.children())
    return False


def is_uninterpreted_sort(sort):
    return sort.kind() == z3.Z3_UNINTERPRETED_SORT


def is_enumeration_sort(sort):
    """Whether a sort is a datatype all of whose constructors are nullary (an enumeration)."""
    return (sort.kind() == z3.Z3_DATATYPE_SORT
            and all(sort.constructor(i).arity() == 0 for i in range(sort.num_constructors())))


def is_field_datatype_sort(sort):
    """Whether a sort is a datatype with a constructor that takes arguments (a record, a list, a tree)."""
    return sort.kind() == z3.Z3_DATATYPE_SORT and not is_enumeration_sort(sort)


def is_carrier_sort(sort):
    """Whether a sort is uninterpreted or a datatype: a sort of the certificate's own, not Bool or arithmetic.

    Lean renders an uninterpreted sort's values in the carrier _m.U. An
    enumeration is one more sort of that disjoint union: its constructors
    are distinct elements and every value is one of them, which the Lean
    encoding states as fields of the interpretation (see proof_to_lean). A
    datatype with fields is an inductive type of its own instead
    (proof_to_lean._datatype_declarations).
    """
    return is_uninterpreted_sort(sort) or sort.kind() == z3.Z3_DATATYPE_SORT


def datatype_fields(sort):
    """The constructors of a datatype with fields, in declaration order, each with its accessors."""
    return [(sort.constructor(i), [sort.accessor(i, j) for j in range(sort.constructor(i).arity())])
            for i in range(sort.num_constructors())]


def enumeration_constructors(sort):
    """The constructor declarations of an enumeration sort, in declaration order."""
    return [sort.constructor(i) for i in range(sort.num_constructors())]


# The recognizer of a constructor: (_ is c) (OP_DT_IS) and SMT-LIB 2.5's is-c
# (OP_DT_RECOGNISER) are two declarations of one predicate; the certificate
# and the replay keys write both as OP_DT_IS, named by the constructor.
RECOGNIZER_KINDS = (z3.Z3_OP_DT_IS, z3.Z3_OP_DT_RECOGNISER)
# The largest distinct with more arguments than its enumeration has
# constructors (a pigeonhole). Z3 refutes such a distinct by counting, which
# no clause hint carries, so with proofs it searches the pigeonhole instead
# (src/sat/smt/euf_internalize.cpp, add_distinct_axiom). The bounds are set
# by the Lean check (scripts/check_lean.sh, 8 GB), which costs more than Z3's
# search. The constructors make the search grow exponentially: 6 constructors
# and 7 arguments give 6.5 MB of Lean (18 s, 2 GB), and 7 and 8 give 59 MB,
# which exhausts the kernel's memory. Each clause that uses the distinct
# unfolds all of its pairwise disequalities, so the arguments matter as well:
# with 5 constructors, 16 arguments check in 7 s (1.5 GB) and 32 exhaust the
# kernel's memory. With 4 constructors, 32 arguments take 76 s (4.3 GB).
_PIGEONHOLE_MAX_CONSTRUCTORS = 5
_PIGEONHOLE_MAX_ARGUMENTS = 16


def _require_small_pigeonhole(distinct):
    """Reject a distinct over an enumeration whose refutation by proof is too expensive to check in Lean."""
    count = distinct.arg(0).sort().num_constructors()
    if distinct.num_args() > count and (count > _PIGEONHOLE_MAX_CONSTRUCTORS
                                        or distinct.num_args() > _PIGEONHOLE_MAX_ARGUMENTS):
        raise ProofExportError("a distinct of %d terms over an enumeration of %d constructors is a pigeonhole "
                               "search under proofs; at most %d constructors and %d terms are supported"
                               % (distinct.num_args(), count, _PIGEONHOLE_MAX_CONSTRUCTORS,
                                  _PIGEONHOLE_MAX_ARGUMENTS))


def _is_array_component(sort):
    """Whether sort may index an array or be its element sort: an uninterpreted sort, Int, or Real."""
    return is_uninterpreted_sort(sort) or sort.kind() in (z3.Z3_INT_SORT, z3.Z3_REAL_SORT)


def is_array_sort(sort):
    """Whether sort is an array sort with one index, over uninterpreted, Int, Real, or Bool index and element sorts.

    Lean renders such an array as a function between the types of its index
    and element sorts (_m.U for every uninterpreted sort, Int, Rat), so
    select is application, store a classical update, and extensionality
    funext (QF_AX, QF_ALIA, QF_AUFLIA). The element sort may also be Bool
    (sets, I -> Prop in Lean; a read is a formula), and so may the index
    sort (Prop -> E; an index is a formula, and two indices are equal as
    propositions). Either may itself be such an array sort, at any depth
    (nested arrays: a read of (Array I (Array J E)) is an array, a function
    I -> (J -> E) in Lean). The element sort may be an enumeration (_m.U
    in Lean, whose interpretation states that every read is one of its
    constructors, see is_enumeration_array_sort). Arrays of several indices
    are not supported (see array_sort_name); default values need an
    infinite index sort (Int or Real), and constant arrays an index sort
    that is not an array.
    """
    def component(candidate):
        return (_is_array_component(candidate) or candidate.kind() == z3.Z3_BOOL_SORT
                or (candidate.kind() == z3.Z3_ARRAY_SORT and is_array_sort(candidate)
                    and not is_enumeration_array_sort(candidate)))

    return (sort.kind() == z3.Z3_ARRAY_SORT and z3.Z3_get_array_arity(sort.ctx.ref(), sort.ast) == 1
            and component(sort.domain()) and (component(sort.range()) or is_enumeration_sort(sort.range())))


def is_enumeration_array_sort(sort):
    """Whether sort is an array sort whose element sort is an enumeration, (Array I Color).

    Lean's interpretation states, for every array constant and function into
    such a sort, that each of its reads is one of the enumeration's
    constructors (proof_to_lean's enumeration fields); a read of a store or
    an ite of such arrays is one by the cases of the arrays and values below
    it. So an enumeration is the element sort of an array only: not its index
    sort (whose finitely many values extensionality would have to range
    over), and such an array is not itself the index or element of another
    array (whose rows and witnesses no field covers). Maps over them are
    rejected too, and so is the default value of one unless the array is
    built from constant arrays by store and ite (_require_default); a read
    or the default value of a constant array is its value.
    """
    return sort.kind() == z3.Z3_ARRAY_SORT and is_enumeration_sort(sort.range())


def array_leaf_sorts(sort):
    """The index and element sorts of an array sort that are not arrays themselves, through nested arrays."""
    leaves, pending = [], [sort]
    while pending:
        candidate = pending.pop()
        if candidate.kind() == z3.Z3_ARRAY_SORT:
            pending.extend((candidate.range(), candidate.domain()))
        else:
            leaves.append(candidate)
    return leaves


# Maps ((_ map f) a ...) apply a function pointwise to arrays of one index
# sort; Z3's set operators are maps of connectives over sets (arrays with
# Bool elements), which its rewriter turns into maps. Lean defines them as
# _map1/_map2/_map3 of a Lean function (proof_to_lean). The functions, by
# kind: the certificate's name and the numbers of arguments it takes, the
# Boolean connectives, equality and distinct of two elements of one sort,
# Int or Real addition, subtraction, negation, and comparison, and ite;
# besides these, uninterpreted functions and predicates of up to
# MAP_ARITY arguments, named ("declared", name) in the certificate. Their
# element sorts are uninterpreted, Int, Real, or Bool (not arrays). Other
# functions (multiplication, conversions, n-ary connectives) are rejected;
# Z3 nests n-ary unions and intersections into binary ones as it parses them.
MAP_FUNCTIONS = {z3.Z3_OP_NOT: ("not", (1,)), z3.Z3_OP_AND: ("and", (2,)), z3.Z3_OP_OR: ("or", (2,)),
                 z3.Z3_OP_IMPLIES: ("=>", (2,)), z3.Z3_OP_XOR: ("xor", (2,)), z3.Z3_OP_EQ: ("=", (2,)),
                 z3.Z3_OP_DISTINCT: ("distinct", (2,)), z3.Z3_OP_ADD: ("+", (2,)), z3.Z3_OP_SUB: ("-", (2,)),
                 z3.Z3_OP_UMINUS: ("-", (1,)), z3.Z3_OP_LE: ("<=", (2,)), z3.Z3_OP_LT: ("<", (2,)),
                 z3.Z3_OP_GE: (">=", (2,)), z3.Z3_OP_GT: (">", (2,)), z3.Z3_OP_ITE: ("ite", (3,))}
MAP_ARITY = 3
SET_OPERATORS = {z3.Z3_OP_SET_UNION: ("union", 2), z3.Z3_OP_SET_INTERSECT: ("intersection", 2),
                 z3.Z3_OP_SET_DIFFERENCE: ("setminus", 2), z3.Z3_OP_SET_COMPLEMENT: ("complement", 1)}


def map_parameters(expr):
    """The certificate parameters of a supported map or set operator application; reject any other.

    For (_ map f) they name f: (name,) for a function of MAP_FUNCTIONS,
    ("declared", name) for an uninterpreted one; a set operator has none
    (its parameter, if any, is its own sort).
    """
    decl = expr.decl()
    if decl.kind() == z3.Z3_OP_ARRAY_MAP:
        parameters = decl.params()
        function = parameters[0] if len(parameters) == 1 and isinstance(parameters[0], z3.FuncDeclRef) else None
        kind = function.kind() if function is not None else None
        if kind == z3.Z3_OP_UNINTERPRETED and 1 <= function.arity() <= MAP_ARITY:
            result = ("declared", str(function.name()))
        elif kind in MAP_FUNCTIONS and function.arity() in MAP_FUNCTIONS[kind][1]:
            result = (MAP_FUNCTIONS[kind][0],)
        else:
            raise ProofExportError("maps are supported over connectives, equality, distinct, linear arithmetic, "
                                   "comparisons, ite, and uninterpreted functions only: %s" % expr.sexpr())
        arity = function.arity()
        elements = [function.domain(index) for index in range(arity)] + [function.range()]
    else:
        name, arity = SET_OPERATORS[decl.kind()]
        if len(decl.params()) > 1 or (decl.params() and not decl.params()[0].eq(expr.sort())):
            raise ProofExportError("unsupported set operator parameters: %s" % decl.name())
        if expr.sort().range().kind() != z3.Z3_BOOL_SORT:
            raise ProofExportError("unsupported set operator over %s: %s" % (expr.sort(), name))
        result, elements = (), [expr.sort().range()] * (arity + 1)
    arrays = list(expr.children()) + [expr]
    if expr.num_args() != arity or any(
            not is_array_sort(array.sort()) or not array.sort().domain().eq(expr.sort().domain())
            or not array.sort().range().eq(element)
            for array, element in zip(arrays, elements)):
        raise ProofExportError("unsupported map or set operator (%d arrays of one index sort are supported): %s" % (
            arity, decl.name()))
    if any(element.kind() == z3.Z3_ARRAY_SORT for element in elements):
        raise ProofExportError("maps over arrays of arrays are not supported: %s" % expr.sexpr())
    if any(is_enumeration_sort(element) for element in elements):
        raise ProofExportError("maps over arrays of an enumeration are not supported: %s" % expr.sexpr())
    if expr.sort().domain().kind() == z3.Z3_ARRAY_SORT:
        # A model's arrays over array indices embed in Lean as functions
        # fixed off the embedded indices, which a pointwise function does not
        # commute with (proof_to_lean's nested arrays).
        raise ProofExportError("maps and set operators over arrays indexed by arrays are not supported: %s"
                               % expr.sort())
    return result


def require_subset(expr):
    """Check a (subset a b): two sets (arrays with Bool elements) of one sort, not indexed by arrays.

    Z3's rewriter makes (= (setminus a b) empty) of it, so the sets are
    those a set operator takes (map_parameters).
    """
    sort = expr.arg(0).sort() if expr.num_args() == 2 else None
    if (sort is None or expr.decl().params() or sort.kind() != z3.Z3_ARRAY_SORT or not expr.arg(1).sort().eq(sort)
            or sort.range().kind() != z3.Z3_BOOL_SORT):
        raise ProofExportError("unsupported subset (two sets of one sort are supported): %s" % expr.sexpr())
    array_sort_name(sort)  # Sets over another index sort (a bit-vector, an enumeration) are an unsupported sort.
    if sort.domain().kind() == z3.Z3_ARRAY_SORT:
        raise ProofExportError("maps and set operators over arrays indexed by arrays are not supported: %s" % sort)


def _require_default(expr):
    """Check an input's (default a): the array solver's value of a at all but finitely many indices.

    Lean proves the default-value axioms over an infinite index type only
    (proof_to_lean._default), as for constant arrays: Int and Real indices.
    """
    if expr.arg(0).sort().domain().kind() not in (z3.Z3_INT_SORT, z3.Z3_REAL_SORT):
        raise ProofExportError("default values are supported over Int and Real indices only: %s" % expr.arg(0).sort())
    if is_enumeration_array_sort(expr.arg(0).sort()):
        # Lean proves the default value of an array of an enumeration a
        # constructor only through constant arrays (the value of one, the
        # default of a store is that of the array below, both branches of an
        # ite); the default value of an array constant or a function's value
        # is an arbitrary value of _m.U (proof_to_lean._read_cases). Shared
        # subterms are visited once, so a DAG of ites over stores is linear.
        pending, seen = [expr.arg(0)], set()
        while pending:
            array = pending.pop()
            if array.get_id() in seen:
                continue
            seen.add(array.get_id())
            if z3.is_store(array):
                pending.append(array.arg(0))
            elif z3.is_app(array) and array.decl().kind() == z3.Z3_OP_ITE:
                pending.extend(array.children()[1:])
            elif not z3.is_const_array(array):
                raise ProofExportError("default values of arrays of an enumeration are supported over constant "
                                       "arrays only: %s" % expr.sexpr())


def array_sort_name(sort, sorts=None):
    """The certificate's name of a supported array sort, (Array I E); reject any other array sort.

    With sorts (a set), the uninterpreted index and element sorts (and an
    enumeration element sort) are checked and recorded as sorts of the
    input. An index or element sort that is an array is named the same way,
    (Array Int (Array Int Int)).
    """
    if not is_array_sort(sort):
        raise ProofExportError("unsupported sort: %s (only arrays over uninterpreted sorts, Int, Real, "
                               "Bool, and such arrays, and arrays of an enumeration)" % sort)
    names = []
    for component in (sort.domain(), sort.range()):
        name = component.name()
        if component.kind() == z3.Z3_ARRAY_SORT:
            names.append(array_sort_name(component, sorts))
            continue
        if not is_carrier_sort(component):
            names.append(name)  # Int, Real, or Bool.
            continue
        if name in _RESERVED_SORTS or re.search(r"[\s()|]", name):
            raise ProofExportError("unsupported array index or element sort name: %s" % name)
        if sorts is not None:
            _require_uninterpreted_sort(component, sorts)
        names.append(name)
    return "(Array %s %s)" % tuple(names)


def mentions_arrays(assertions):
    """Whether any assertion has a subterm of an array sort."""
    pending, seen = list(assertions), set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        if expr.sort().kind() == z3.Z3_ARRAY_SORT:
            return True
        pending.extend(expr.children())
    return False


def _require_uninterpreted_sort(candidate, sorts):
    """Check an uninterpreted sort's name and record it in sorts.

    Any number of uninterpreted sorts is accepted: the Lean encoding renders
    them all as one type, which is sound for unsatisfiability (see the
    exporter README), while the certificate keeps every sort name so the
    reconstructor can check that the proof is well-sorted. A name with a
    parenthesis (a quoted symbol) is rejected: the certificate names an
    array sort (Array I E), which such a name could imitate.
    """
    if candidate.name() in _RESERVED_SORTS or "(" in candidate.name() or ")" in candidate.name():
        raise ProofExportError("unsupported uninterpreted sort name: %s" % candidate.name())
    sorts.add(candidate.name())


def _require_uninterpreted_signature(decl, sorts):
    """Check that a function or predicate ranges over uninterpreted sorts, Bool, Real, Int, and arrays only.

    Arguments may be Bool, Real, Int, or a supported array sort as well as
    uninterpreted sorts (Lean injects a Boolean, numeric, or array argument
    into the carrier); the result is Bool, Real, Int, a sort, or a supported
    array sort. Returns (real, integer): whether the signature
    mentions Real, which makes the input QF_UFLRA, or Int, which makes it
    QF_UFLIA (both, in one signature or across several, make it QF_UFLIRA).
    """
    candidates = [decl.domain(i) for i in range(decl.arity())] + [decl.range()]
    real = integer = False
    for candidate in candidates:
        if candidate.kind() == z3.Z3_BOOL_SORT:
            continue
        if candidate.kind() == z3.Z3_ARRAY_SORT and is_array_sort(candidate):
            # An array argument (Lean injects it into the carrier like a
            # numeric one) or result (a family of array-valued functions,
            # like the numeric ones).
            array_sort_name(candidate, sorts)
            components = [leaf.kind() for leaf in array_leaf_sorts(candidate)]
            real, integer = real or z3.Z3_REAL_SORT in components, integer or z3.Z3_INT_SORT in components
            continue
        if candidate.kind() == z3.Z3_REAL_SORT:
            real = True
            continue
        if candidate.kind() == z3.Z3_INT_SORT:
            integer = True
            continue
        if not is_carrier_sort(candidate):
            raise ProofExportError("uninterpreted functions over %s are not supported: %s" % (
                candidate, decl.name()))
        _require_uninterpreted_sort(candidate, sorts)
    return real, integer


def _require_unique_symbol(decl, symbols):
    """Reject one symbol name declared with several signatures.

    Z3 accepts such overloading and tells the declarations apart by sort, but
    the certificate binds symbols by name: the reconstructor's comparison with
    the input is faithful only if every name denotes one symbol of the input.
    """
    name = str(decl.name())
    if not symbols.setdefault(name, decl).eq(decl):
        raise ProofExportError("symbol declared with several signatures: %s" % name)


def classify_fragment(assertions):
    """Return the fragment name, rejecting everything else.

    The fragments are "propositional", "qf_lra", "qf_lia", "qf_lira", "qf_uf",
    "qf_uflra", "qf_uflia", and "qf_uflira". An enumeration datatype counts as
    an uninterpreted sort (with its constructors as elements), so an input
    with one is in a UF fragment. So does a datatype with fields (not
    parametric, its fields of uninterpreted, enumeration, datatype, Bool,
    Int, or Real sorts; no arrays next to it, no field updates): the
    Lean encoding makes it an inductive type, whose term-algebra properties
    are theorems (proof_to_lean._datatype_declarations).
    """
    pending, seen, real, integer, sorts, symbols = list(assertions), set(), False, False, set(), {}
    enumerations = {}  # the enumeration sorts of the input, by name
    datatypes = {}  # the datatype sorts with fields of the input, by name
    functions = False  # whether any uninterpreted function or predicate is applied
    arrays = False  # whether any term has an array sort
    pseudo_boolean = False
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen:
            continue
        seen.add(expr.get_id())
        if not z3.is_app(expr):
            raise ProofExportError("only quantifier-free expressions are supported")
        decl = expr.decl()
        if decl.kind() == z3.Z3_OP_DT_UPDATE_FIELD:
            raise ProofExportError("datatype field updates are not supported: %s" % decl.name())
        if decl.kind() == z3.Z3_OP_DT_ACCESSOR:
            # A selector of a datatype with fields, whatever the sort of the
            # field (checked with the datatype's declaration below).
            datatypes[expr.arg(0).sort().name()] = expr.arg(0).sort()
        if decl.kind() == z3.Z3_OP_DISTINCT and is_enumeration_sort(expr.arg(0).sort()):
            _require_small_pigeonhole(expr)
        if decl.kind() == z3.Z3_OP_UNINTERPRETED:
            _require_unique_symbol(decl, symbols)
            if decl.arity() != 0:
                functions = True
                signature_real, signature_integer = _require_uninterpreted_signature(decl, sorts)
                real, integer = real or signature_real, integer or signature_integer
        if z3.is_bool(expr):
            if decl.kind() == z3.Z3_OP_UNINTERPRETED:
                pass
            elif decl.kind() == z3.Z3_OP_SELECT:
                # A read of an array with Bool elements (checked as the array
                # is visited): an atom, a proposition in Lean.
                pass
            elif decl.kind() == z3.Z3_OP_ARRAY_DEFAULT:
                _require_default(expr)  # The default value of a set, an atom too.
            elif decl.kind() == z3.Z3_OP_SET_SUBSET:
                # (subset a b) over two sets (checked as arrays when visited):
                # every member of a is one of b.
                require_subset(expr)
            elif decl.kind() == z3.Z3_OP_IS_INT:
                # (is_int t) is (= (to_real (to_int t)) t) by SMT-LIB's definition.
                real = integer = True
            elif decl.kind() in RECOGNIZER_KINDS:
                # ((_ is c) t) over an enumeration is (= t c); over a datatype
                # with fields, a test of t's constructor.
                pass
            elif decl.kind() == z3.Z3_OP_DT_ACCESSOR:
                # A read of a Bool field (checked with its datatype below): an
                # atom, a proposition in Lean, like a read of a set.
                pass
            elif decl.kind() in _PSEUDO_BOOLEAN:
                _require_pseudo_boolean(expr)
                pseudo_boolean = True
            elif decl.kind() not in _ARITH_PREDICATES and decl.kind() not in _BOOLEAN_OPERATORS:
                raise ProofExportError("unsupported propositional operator: %s" % decl.name())
            if decl.kind() in _ARITH_PREDICATES or decl.kind() in (z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT):
                real = real or z3.is_real(expr.arg(0))
                integer = integer or z3.is_int(expr.arg(0))
        elif z3.is_arith(expr):
            real, integer = real or z3.is_real(expr), integer or z3.is_int(expr)
            if decl.kind() == z3.Z3_OP_ARRAY_DEFAULT:
                _require_default(expr)  # An atom of the linear forms, like a read.
            elif decl.kind() != z3.Z3_OP_DT_ACCESSOR:  # A numeric field: an atom of the linear forms.
                _require_linear_arithmetic(expr)
        elif is_uninterpreted_sort(expr.sort()):
            # Constants, function applications, and ite, whose branches are
            # terms of the sort and whose condition is any formula, and reads
            # of arrays (QF_AX, checked as the array is visited).
            if decl.kind() in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ITE, z3.Z3_OP_SELECT, z3.Z3_OP_ARRAY_DEFAULT,
                               z3.Z3_OP_DT_ACCESSOR):
                if decl.kind() == z3.Z3_OP_ARRAY_DEFAULT:
                    _require_default(expr)
                _require_uninterpreted_sort(expr.sort(), sorts)
            else:
                raise ProofExportError("unsupported operator over an uninterpreted sort: %s" % decl.name())
        elif is_enumeration_sort(expr.sort()):
            # Constants, function applications, and ite of the sort, its
            # constructors, and reads of arrays of the enumeration (checked
            # as the array is visited) and default values of them.
            if decl.kind() in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ITE, z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_SELECT,
                               z3.Z3_OP_ARRAY_DEFAULT, z3.Z3_OP_DT_ACCESSOR):
                if decl.kind() == z3.Z3_OP_ARRAY_DEFAULT:
                    _require_default(expr)
                _require_uninterpreted_sort(expr.sort(), sorts)
                enumerations[expr.sort().name()] = expr.sort()
            else:
                raise ProofExportError("unsupported operator over an enumeration: %s" % decl.name())
        elif is_field_datatype_sort(expr.sort()):
            # Constants, functions, and ite of a datatype with fields, its
            # constructors, and selectors into it; no arrays of it.
            if decl.kind() in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ITE, z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_DT_ACCESSOR):
                datatypes[expr.sort().name()] = expr.sort()
            else:
                raise ProofExportError("unsupported operator over a datatype: %s" % decl.name())
        elif expr.sort().kind() == z3.Z3_ARRAY_SORT:
            # Arrays over uninterpreted sorts, Int, and Real (QF_AX, QF_ALIA,
            # QF_AUFLIA): array constants, store, and ite; select is read
            # above, and equality and distinct compare arrays. Their
            # uninterpreted index and element sorts join the input's sorts,
            # and arrays put the input in a UF fragment (Lean's array
            # constants are a family of the interpretation, and so are the
            # functions into each array sort).
            array_sort_name(expr.sort(), sorts)
            arrays = True
            for component in array_leaf_sorts(expr.sort()):
                real = real or component.kind() == z3.Z3_REAL_SORT
                integer = integer or component.kind() == z3.Z3_INT_SORT
                if is_enumeration_sort(component):
                    enumerations[component.name()] = component
                if is_field_datatype_sort(component):
                    raise ProofExportError("arrays over datatypes with fields are not supported: %s" % expr.sort())
            if decl.kind() == z3.Z3_OP_CONST_ARRAY:
                # ((as const (Array I E)) v), the constant function in Lean.
                # Over Int and Real indices the array solver relates it to
                # the other arrays through default values (the value an
                # array takes at all but finitely many indices), which Lean
                # proves over an infinite index type (see
                # proof_to_lean._default). An uninterpreted index sort may
                # be finite, so it has no default values (_require_default,
                # and the reconstructor rejects those of the solver's own);
                # Lean reads it as a type of its own, exactly the model's
                # (proof_to_lean._index_sorts), and Bool indices as Prop.
                # Over array indices a model's constant array is not Lean's
                # constant function (proof_to_lean's nested arrays).
                if expr.sort().domain().kind() == z3.Z3_ARRAY_SORT:
                    raise ProofExportError("constant arrays indexed by arrays are not supported: %s" % expr.sort())
            elif decl.kind() == z3.Z3_OP_ARRAY_MAP or decl.kind() in SET_OPERATORS:
                if map_parameters(expr)[:1] == ("declared",):
                    # A map of an uninterpreted function: a symbol of the
                    # input like an applied one, with the same signatures.
                    function = decl.params()[0]
                    _require_unique_symbol(function, symbols)
                    functions = True
                    signature_real, signature_integer = _require_uninterpreted_signature(function, sorts)
                    real, integer = real or signature_real, integer or signature_integer
            elif decl.kind() not in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_ITE, z3.Z3_OP_STORE, z3.Z3_OP_SELECT):
                # A read is an array only of an array whose elements are
                # arrays (nested arrays, a function into functions in Lean).
                raise ProofExportError("unsupported array operator: %s" % decl.name())
        else:
            raise ProofExportError("unsupported sort: %s" % expr.sort())
        pending.extend(expr.children())
    if datatypes and arrays:
        # The Lean model of the interpretation (proof_to_lean's
        # interpretation_nonempty) covers no array family.
        raise ProofExportError("arrays next to datatypes with fields are not supported")
    pending = list(datatypes.values())
    while pending:
        # A datatype with fields, and the datatypes its fields reach: every
        # constructor and selector is a symbol of the input (the datatype
        # solver's lemmas name them, used by the input or not), and the
        # Lean encoding states the term algebra over all of them.
        sort = pending.pop()
        _require_uninterpreted_sort(sort, sorts)
        for constructor, accessors in datatype_fields(sort):
            _require_unique_symbol(constructor, symbols)
            for accessor in accessors:
                _require_unique_symbol(accessor, symbols)
                field = accessor.range()
                if field.kind() == z3.Z3_BOOL_SORT:
                    pass  # A proposition in Lean (proof_to_lean._datatype_field_type).
                elif field.kind() == z3.Z3_INT_SORT:
                    integer = True
                elif field.kind() == z3.Z3_REAL_SORT:
                    real = True
                elif is_uninterpreted_sort(field):
                    _require_uninterpreted_sort(field, sorts)
                elif is_enumeration_sort(field):
                    _require_uninterpreted_sort(field, sorts)
                    enumerations[field.name()] = field
                elif is_field_datatype_sort(field):
                    if field.name() not in datatypes:
                        datatypes[field.name()] = field
                        pending.append(field)
                else:
                    raise ProofExportError("datatype fields of sort %s are not supported: %s"
                                           % (field, accessor.name()))
    for sort in enumerations.values():
        # Every constructor is a symbol of the input, used or not: the
        # certificate and the clause log name them, and the Lean encoding
        # states that the sort has exactly these values.
        for constructor in enumeration_constructors(sort):
            _require_unique_symbol(constructor, symbols)
    if pseudo_boolean and (integer or real or sorts or functions or arrays):
        raise ProofExportError("pseudo-Boolean constraints are supported in propositional input only")
    if integer:
        # Linear integer arithmetic: the Lean encoding values the variables in
        # Int and the integer solver's rounding steps are proved there, on its
        # own (QF_LIA) or next to uninterpreted sorts and functions (QF_UFLIA,
        # the Int valuation next to the carrier, into which Int arguments are
        # injected like Bool ones). Int and Real side by side (QF_LIRA) are
        # two valuations, one per sort, related by to_real, to_int, and
        # is_int. Next to uninterpreted sorts and functions both sorts are
        # QF_UFLIRA: both valuations next to the carrier, into which Int and
        # Real arguments are injected by one map per sort.
        if real:
            return "qf_uflira" if sorts or functions or arrays else "qf_lira"
        return "qf_uflia" if sorts or functions or arrays else "qf_lia"
    if sorts or functions or arrays:
        # Uninterpreted sorts and functions mixed with linear real arithmetic
        # are QF_UFLRA: the Lean encoding carries the Rat valuation next to the
        # carrier, into which Real arguments are injected like Bool ones.
        # Predicates over Bool alone are the qf_uf fragment without a sort: the
        # Lean encoding injects their arguments into the carrier like any other
        # Bool argument.
        return "qf_uflra" if real else "qf_uf"
    return "qf_lra" if real else "propositional"


def _require_legacy_fragment(assertions, integer=False):
    """Return the fragment if the legacy proof object can certify it.

    The legacy core's equality proofs (congruence, transitivity, symmetry) are
    complete, and theory_lra records the Farkas coefficients of its conflicts
    and bound propagations as th-lemma parameters, so every real-valued
    fragment is supported; a th-lemma without coefficients is rejected when
    the proof is encoded. The integer fragments are opt-in as in
    parse_assertions: the integer solver's cuts are bare (_ th-lemma arith)
    steps without coefficients, certified by Lean alone.
    """
    fragment = classify_fragment(assertions)
    if mentions_arrays(assertions):
        # The legacy core's array steps are th-lemma array axioms and
        # rewrites the reconstructor has no encoding for; the sat.smt array
        # solver logs each axiom instance as an array clause.
        raise ProofExportError("arrays are certified through the clause log only")
    if _mentions_enumeration(assertions):
        # The legacy proof object's datatype steps (theory_datatype's case
        # splits and conflicts) are not encoded; the clause log's datatype
        # hints are.
        raise ProofExportError("enumeration datatypes are certified through the clause log only")
    if _mentions_datatype(assertions):
        raise ProofExportError("datatypes are certified through the clause log only")
    if fragment in _INTEGER_FRAGMENTS and not integer:
        raise ProofExportError("integer arithmetic (%s) is certified by Lean alone; "
                               "the consumer must accept the fragment explicitly" % fragment)
    return fragment


def _mentions_datatype(assertions):
    """Whether any assertion has a subterm of a datatype sort with fields."""
    pending, seen = list(assertions), set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        if is_field_datatype_sort(expr.sort()):
            return True
        pending.extend(expr.children())
    return False


def _mentions_enumeration(assertions):
    """Whether any assertion has a subterm of an enumeration sort."""
    pending, seen = list(assertions), set()
    while pending:
        expr = pending.pop()
        if expr.get_id() in seen or not z3.is_app(expr):
            continue
        seen.add(expr.get_id())
        if is_enumeration_sort(expr.sort()):
            return True
        pending.extend(expr.children())
    return False


def parse_legacy_assertions(source, context, integer=False, query=None):
    """Parse the assertion snapshot for the legacy proof object, with its fragment name."""
    assertions = _parse_snapshot(source, context, query)
    return assertions, _require_legacy_fragment(assertions, integer)


def parse_propositional_assertions(source, context, query=None):
    """Parse a propositional assertion snapshot without running solver search."""
    assertions, fragment = parse_legacy_assertions(source, context, query=query)
    if fragment != "propositional":
        raise ProofExportError("uninterpreted functions are not propositional (fragment %s)" % fragment)
    return assertions


def parse_assertions(source, context, integer=False, query=None):
    """Parse the assertion snapshot and return it with its fragment name.

    The snapshot is that of the script's only check-sat query, or of the
    query selected by its zero-based index (see query_snapshot). The integer
    fragments (qf_lia, qf_uflia, qf_lira, qf_uflira) are opt-in: the integer solver's
    cut steps (and Farkas steps resting on cuts) carry no coefficient
    certificate that the replay can re-derive, so they are certified by Lean
    alone and a consumer accepts them explicitly. The exporter and the
    reconstructor do; a harness that classifies input for other proof
    checkers keeps the previous fragments.
    """
    assertions = _parse_snapshot(source, context, query)
    fragment = classify_fragment(assertions)
    if fragment in _INTEGER_FRAGMENTS and not integer:
        raise ProofExportError("integer arithmetic (%s) is certified through the clause log and Lean alone; "
                               "the consumer must accept the fragment explicitly" % fragment)
    return assertions, fragment


def _th_lemma_parameters(decl, premise_count, conclusion=None, integer=False):
    """Return the certificate parameters of a native th-lemma declaration applied to premise_count premises.

    premise_count is the number of proof arguments before the conclusion.

    The legacy core labels the step (_ th-lemma arith <hint> c1 ... cn). In
    the certificate, farkas and bound coefficients weight the premises in
    order and then the literals of the concluding clause; implied-eq and
    triangle-eq steps carry none, since Lean proves those implications
    outright. Only magnitudes enter a Farkas combination (theory_arith records
    the sign of the row coefficient), and the reconstructor re-derives the
    combination, so the coefficients are hints, not trusted. A bare
    (_ th-lemma arith) records no evidence: over Real it is rejected; over
    Int it is theory_lra's own axiom (a div or mod definition, a clause
    without premises) or a cut (the bound literal a Gomory or Hermite cut
    derives from the premises it lists), both shape-checked by the
    reconstructor and proved by Lean alone like the clause log's arith and
    cut hints. Indexed LP steps use their local weights; input and discharge
    bridges and integer rounding steps are re-proved by Lean. The label
    (_ th-lemma arith unsupported) is theory_lra's own verdict that it could
    not certify an LP conflict's Farkas coefficients (set_proof_params: its
    check failed or the explanation did not linearize), which happens on
    lattice conflicts over Int; the step lists the held literals and
    concludes false, so over Int it is the coefficient-free farkas step the
    reconstructor shape-checks and Lean proves alone. Over Real a conflict
    Z3 could not check stays rejected, as does the nla variant.
    """
    parameters = decl.params()
    if parameters == ["pb"]:
        # theory_pb's propagations, conflicts, and constraint axioms: the
        # premises and the clause are literals and pseudo-Boolean constraints
        # over Boolean variables, which Lean decides over their 0/1 values.
        return ["pb"]
    if integer and len(parameters) == 1 and parameters[0] == "arith":
        return ["arith"]
    if integer and len(parameters) == 2 and parameters[0] == "arith" and parameters[1] == "unsupported":
        if conclusion is None or not z3.is_false(conclusion) or not premise_count:
            raise ProofExportError("th-lemma arith unsupported must refute at least one premise")
        return ["farkas"]
    if (len(parameters) >= 2 and parameters[0] == "arith"
            and isinstance(parameters[1], str) and parameters[1].startswith("lp-")):
        rule = parameters[1]
        integer_rule = integer and rule in ("lp-integer-tighten", "lp-integer-lattice", "lp-gomory")
        if rule not in ("lp-input", "lp-linear", "lp-discharge") and not integer_rule:
            raise ProofExportError("th-lemma without a replayable theory hint: %s" % rule)
        try:
            index = Fraction(str(parameters[2]))
            if index.denominator != 1 or not 0 <= index < 2**32 - 1:
                raise ValueError()
        except (IndexError, ValueError, ZeroDivisionError):
            raise ProofExportError("invalid LP step index") from None
        if integer_rule:
            if len(parameters) != 3 or conclusion is None:
                raise ProofExportError("invalid %s inference" % rule)
            return ["farkas" if z3.is_false(conclusion) else "arith"]
        if rule != "lp-linear":
            if len(parameters) != 3 or (premise_count not in (0, 1) if rule == "lp-input" else premise_count != 1):
                raise ProofExportError("invalid %s inference" % rule)
            return ["smt"]
        if conclusion is None:
            raise ProofExportError("missing LP linear conclusion")
        if len(parameters) != 3 + premise_count + (not z3.is_false(conclusion)):
            raise ProofExportError("invalid LP linear coefficient count")
        hint = ("farkas" if z3.is_false(conclusion) else
                "implied-eq" if z3.is_eq(conclusion) else "bound")
        parameters = ["arith", hint] + parameters[3:]
    if len(parameters) < 2 or parameters[0] != "arith" or parameters[1] not in _LEGACY_HINTS:
        raise ProofExportError("th-lemma without a replayable theory hint: %s" % " ".join(
            str(parameter) for parameter in parameters))
    coefficients = []
    for parameter in parameters[2:]:
        try:
            coefficients.append(abs(Fraction(str(parameter))))
        except (ValueError, ZeroDivisionError):
            raise ProofExportError("th-lemma coefficient is not a rational: %s" % parameter) from None
    hint = _LEGACY_HINTS[parameters[1]]
    if parameters[1] == "assign-bounds" and coefficients:
        # theory_arith weights the antecedents only. The propagated literal
        # has weight 1; it is the first clause literal when the step has no
        # premises and the conclusion when it has.
        coefficients = coefficients + [Fraction(1)] if premise_count else [Fraction(1)] + coefficients
    if hint == "implied-eq":
        coefficients = []  # never summed; the reconstructor checks shapes and Lean proves the equality
        if not premise_count and conclusion is not None and z3.is_eq(conclusion):
            hint = "smt"
    return [hint] + [str(coefficient) for coefficient in coefficients]


def _integer_coefficients_certify(step, hint, coefficients):
    """Whether a legacy farkas or bound step over Int re-derives from its coefficients.

    theory_lra labels every LP conflict farkas and every LP bound propagation
    bound, over Int too, where the explanation may rest on bounds the solver
    tightened to the integer lattice or on a lattice conflict (no integer
    point on the rationally feasible region), which no rational combination
    of the premises shows. As for the clause log (check_linear_hint), such a
    step keeps no coefficients: the reconstructor shape-checks it and Lean
    proves it alone. A step whose literals are not linear atoms keeps its
    coefficients, so that the reconstructor rejects it with its own message.
    """
    import proof_clause_log
    arguments = _proof_arguments(step)
    premises, conclusion = arguments[:-1], arguments[-1]
    literals = ([] if z3.is_false(conclusion) else list(conclusion.children()) if z3.is_or(conclusion)
                else [conclusion])
    if len(coefficients) != len(premises) + len(literals):
        return True
    constraints = []  # _constraint takes a literal that holds: a premise, or a denied clause literal's complement
    try:
        for coefficient, premise in zip(coefficients, premises):
            constraints.append((coefficient,) + proof_clause_log._constraint(premise.arg(premise.num_args() - 1)))
        for coefficient, literal in zip(coefficients[len(premises):], literals):
            constraints.append((coefficient,) + proof_clause_log._constraint(proof_clause_log._complement(literal)))
    except (ProofExportError, proof_clause_log.ProofExportError, z3.Z3Exception):
        return True
    return linear_combination_refutes(constraints) or (hint == "bound" and bound_combination_refutes(constraints))


def _leading_symbols(decl, count):
    """The first count parameters of decl, each the string of a string symbol or None, read one at a time.

    FuncDeclRef.params reads every parameter. The lp-context th-lemma
    encodes the LP's columns in its parameters, about 8 per column, and is
    the first premise of every LP step citing it, so reading all its
    parameters per citing step made the legacy export cost the citing steps
    times the columns (BART-PT-002 RF-00: a context of 10,283 parameters
    read 299 times, 14 s for an input Z3 solves in 0.05 s). The theory and
    the hint are the first two parameters.
    """
    ctx, ast = decl.ctx_ref(), decl.as_ast()
    symbols = []
    for index in range(min(count, z3.Z3_get_decl_num_parameters(ctx, ast))):
        symbol = None
        if z3.Z3_get_decl_parameter_kind(ctx, ast, index) == z3.Z3_PARAMETER_SYMBOL:
            symbol = z3.Z3_get_decl_symbol_parameter(ctx, ast, index)
            symbol = (z3.Z3_get_symbol_string(ctx, symbol)
                      if z3.Z3_get_symbol_kind(ctx, symbol) == z3.Z3_STRING_SYMBOL else None)
        symbols.append(symbol)
    return symbols


def _proof_arguments(expr):
    """Remove the nonlogical LP context; Lean re-proves every remaining inference.

    Only the theory and hint parameters of the step and of its context are
    read (_leading_symbols), never the context's columns.
    """
    arguments = expr.children()
    if expr.decl().kind() != z3.Z3_OP_PR_TH_LEMMA:
        return arguments
    parameters = _leading_symbols(expr.decl(), 2)
    if (len(parameters) < 2 or parameters[0] != "arith"
            or parameters[1] is None or not parameters[1].startswith("lp-")):
        return arguments
    if len(arguments) < 2:
        raise ProofExportError("missing LP context")
    context = arguments[0]
    if (context.decl().kind() != z3.Z3_OP_PR_TH_LEMMA
            or _leading_symbols(context.decl(), 2) != ["arith", "lp-context"]
            or context.num_args() != 1 or not z3.is_true(context.arg(0))):
        raise ProofExportError("invalid LP context")
    return arguments[1:]


def _encode_proof(assertions, proof, integer=False):
    declarations, nodes = [], []
    declaration_ids, node_ids = {}, {}
    rule_counts = Counter()
    proof_sort = proof.sort()

    def sort_name(sort):
        if sort.kind() == z3.Z3_BOOL_SORT:
            return "Bool"
        if sort.kind() == z3.Z3_REAL_SORT:
            return "Real"
        if sort.kind() == z3.Z3_INT_SORT:
            return "Int"
        if sort.eq(proof_sort):
            return "Proof"
        if is_uninterpreted_sort(sort) and sort.name() not in _RESERVED_SORTS:
            return sort.name()  # The certificate keeps the input's own sort name.
        raise ProofExportError("unsupported native proof sort: %s" % sort)

    roots = list(assertions) + [proof]
    pending = [(expr, False) for expr in reversed(roots)]
    while pending:
        expr, expanded = pending.pop()
        if expr.get_id() in node_ids:
            continue
        if not z3.is_app(expr):
            raise ProofExportError("non-application terms in native proofs are not supported")
        arguments = _proof_arguments(expr)
        if not expanded:
            pending.append((expr, True))
            pending.extend((child, False) for child in reversed(arguments))
            continue
        decl = expr.decl()
        name, parameters = str(decl.name()), []
        if decl.kind() == z3.Z3_OP_ANUM:
            name = str(numeral_value(expr))  # The numeral is the declaration's parameter.
        elif decl.kind() == z3.Z3_OP_PR_TH_LEMMA:
            parameters = _th_lemma_parameters(decl, len(arguments) - 1, arguments[-1], integer=integer)
            if integer and parameters[0] in ("farkas", "bound") and len(parameters) > 1 and \
                    not _integer_coefficients_certify(expr, parameters[0], [Fraction(c) for c in parameters[1:]]):
                parameters = parameters[:1]  # One declaration per step shape: Lean alone proves this one.
        elif decl.kind() in _PSEUDO_BOOLEAN:
            parameters = pseudo_boolean_parameters(decl)
        elif decl.params():
            raise ProofExportError("native declaration parameters are not supported: %s" % decl.name())
        key = (decl.get_id(), tuple(parameters))
        if key not in declaration_ids:
            declaration_ids[key] = len(declarations)
            declarations.append({
                "kind": decl.kind(),
                "name": name,
                "domain": [sort_name(decl.domain(i))
                           for i in range(expr.num_args() - len(arguments), decl.arity())],
                "range": sort_name(decl.range()),
                "parameters": parameters,
            })
        node_ids[expr.get_id()] = len(nodes)
        nodes.append({
            "declaration": declaration_ids[key],
            "arguments": [node_ids[child.get_id()] for child in arguments],
        })
        if expr.sort().eq(proof_sort):
            rule_counts[str(decl.name())] += 1
    return {
        "declarations": declarations,
        "nodes": nodes,
        "assertions": [node_ids[expr.get_id()] for expr in assertions],
        "proof": node_ids[proof.get_id()],
        "rule_counts": dict(sorted(rule_counts.items())),
    }


class DagBuilder:
    """Encode z3 expressions and synthesized proof steps as one shared DAG.

    Declarations are keyed by kind, name, domain, range, and parameters; nodes
    by their z3 identity or by declaration and arguments. Both are therefore
    hash-consed, so repeated literals, clauses, and steps share one node.
    """

    _SORTS = {z3.Z3_BOOL_SORT: "Bool", z3.Z3_REAL_SORT: "Real", z3.Z3_INT_SORT: "Int"}

    def __init__(self):
        self.declarations, self.nodes = [], []
        self.rule_counts = Counter()
        self._declaration_ids, self._expression_nodes, self._synthetic_nodes = {}, {}, {}
        # z3 reuses AST identifiers once an expression is garbage collected, so
        # every expression keyed by identifier is kept alive here.
        self._alive = []

    def sort_name(self, sort):
        name = self._SORTS.get(sort.kind())
        if name is None and is_carrier_sort(sort) and sort.name() not in _RESERVED_SORTS:
            name = sort.name()  # The certificate keeps the input's own sort name.
        if name is None and sort.kind() == z3.Z3_ARRAY_SORT:
            name = array_sort_name(sort)
        if name is None:
            raise ProofExportError("unsupported native proof sort: %s" % sort)
        return name

    def declaration(self, kind, name, domain, range_name, parameters=()):
        key = (kind, name, tuple(domain), range_name, tuple(parameters))
        index = self._declaration_ids.get(key)
        if index is None:
            index = self._declaration_ids[key] = len(self.declarations)
            self.declarations.append({
                "kind": kind, "name": name, "domain": list(domain), "range": range_name,
                "parameters": list(parameters),
            })
        return index

    def rule(self, kind, name, premises, parameters=()):
        return self.declaration(kind, name, ("Proof",) * premises + ("Bool",), "Proof", parameters)

    def node(self, declaration, arguments):
        key = (declaration, tuple(arguments))
        index = self._synthetic_nodes.get(key)
        if index is None:
            index = self._synthetic_nodes[key] = len(self.nodes)
            self.nodes.append({"declaration": declaration, "arguments": list(arguments)})
            if self.declarations[declaration]["range"] == "Proof":
                self.rule_counts[self.declarations[declaration]["name"]] += 1
        return index

    def expression(self, root):
        """Add a Bool, Real, or uninterpreted-sort z3 expression and return its node index."""
        nodes = self._expression_nodes
        if root.get_id() in nodes:
            return nodes[root.get_id()]
        pending = [(root, None)]
        while pending:
            expr, children = pending.pop()
            if children is None:
                if expr.get_id() in nodes:
                    continue
                if not z3.is_app(expr):
                    raise ProofExportError("non-application terms are not supported")
                # The children are read once, and only those not yet nodes are visited.
                children = expr.children()
                pending.append((expr, children))
                pending.extend((child, None) for child in reversed(children) if child.get_id() not in nodes)
                continue
            if expr.get_id() in nodes:
                continue
            self._alive.append(expr)
            decl = expr.decl()
            name, parameters = str(decl.name()), ()
            if decl.kind() == z3.Z3_OP_ANUM:
                name = str(numeral_value(expr))  # The numeral is the declaration's parameter.
            elif decl.kind() == z3.Z3_OP_ARRAY_EXT and decl.params() == [0]:
                pass  # The parameter is the index position, always 0 for one-index arrays.
            elif decl.kind() == z3.Z3_OP_CONST_ARRAY and len(decl.params()) == 1 and decl.params()[0].eq(expr.sort()):
                pass  # The parameter is the array sort, which is the declaration's range.
            elif decl.kind() == z3.Z3_OP_ARRAY_MAP:
                parameters = map_parameters(expr)  # The mapped function's name.
            elif decl.kind() in SET_OPERATORS:
                map_parameters(expr)  # A parameter (union's) is the array sort, the declaration's range.
            elif decl.kind() in RECOGNIZER_KINDS:
                name = str(decl.params()[0].name())  # A recognizer is named by its constructor.
            elif decl.params() and decl.kind() not in (z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_DT_ACCESSOR):
                # (A constructor's parameter is the constructor itself, named by the declaration;
                # a selector's are its name and its constructor's, named by the input's declaration.)
                raise ProofExportError("native declaration parameters are not supported: %s" % decl.name())
            domain = tuple(self.sort_name(decl.domain(i)) for i in range(decl.arity()))
            kind = z3.Z3_OP_DT_IS if decl.kind() in RECOGNIZER_KINDS else decl.kind()
            declaration = self.declaration(kind, name, domain, self.sort_name(expr.sort()), parameters)
            arguments = [nodes[child.get_id()] for child in children]
            nodes[expr.get_id()] = self.node(declaration, arguments)
        return nodes[root.get_id()]

    def certificate(self, source, fragment, assertions, root, compact=False, query=0):
        nodes, declarations, counts = self.nodes, self.declarations, self.rule_counts
        if compact:
            needed, pending = set(), list(assertions) + [root]
            while pending:
                node = pending.pop()
                if node not in needed:
                    needed.add(node)
                    pending.extend(nodes[node]["arguments"])
            node_ids = {node: index for index, node in enumerate(sorted(needed))}
            used_decls = sorted({nodes[node]["declaration"] for node in needed})
            decl_ids = {decl: index for index, decl in enumerate(used_decls)}
            declarations = [declarations[decl] for decl in used_decls]
            nodes = [{"declaration": decl_ids[nodes[node]["declaration"]],
                      "arguments": [node_ids[arg] for arg in nodes[node]["arguments"]]}
                     for node in sorted(needed)]
            assertions = [node_ids[node] for node in assertions]
            root = node_ids[root]
            counts = Counter(declarations[node["declaration"]]["name"] for node in nodes
                             if declarations[node["declaration"]]["range"] == "Proof")
        return {
            "format": "z3-native-proof-dag",
            "format_version": 2,
            "z3_version": z3.get_full_version(),
            "fragment": fragment,
            "result": "unsat",
            "verification": "unverified",
            "source_smt2": source,
            "query": query,
            "declarations": declarations,
            "nodes": nodes,
            "assertions": list(assertions),
            "proof": root,
            "rule_counts": dict(sorted(counts.items())),
        }


def linear_combination_refutes(constraints):
    """Decide whether linear constraints combine into a contradiction.

    Each constraint is (coefficient, relation, terms, constant) meaning
    sum(terms) + constant <relation> 0 with relation in "<=", "<", or "=".
    terms maps variable identifiers to rational coefficients. Inequalities are
    scaled by their nonnegative coefficients and added. Equalities may be used
    with any rational multiplier, as in Z3's own arithmetic checker, so their
    multipliers are solved for by exact Gaussian elimination rather than read
    from the hint.
    """
    total, constant, strict, equalities = {}, Fraction(0), False, []
    for coefficient, relation, terms, offset in constraints:
        if relation == "=":
            equalities.append((dict(terms), offset))
            continue
        if coefficient < 0:
            return False
        for variable, value in terms.items():
            total[variable] = total.get(variable, Fraction(0)) + coefficient * value
        constant += coefficient * offset
        strict = strict or (relation == "<" and coefficient != 0)
    pivots = _echelon(equalities)
    if pivots is None:
        return True  # The equalities alone are inconsistent.
    total, constant = _eliminate(pivots, total, constant)
    if total:
        return False
    if not any(relation != "=" for _, relation, _, _ in constraints):
        return False  # Consistent equalities only.
    return constant > 0 or (strict and constant == 0)


def _echelon(equalities):
    """Reduce (terms, offset) equalities to row echelon form; None if they are inconsistent."""
    pivots = []
    for terms, offset in equalities:
        terms, offset = _eliminate(pivots, dict(terms), offset)
        if not terms:
            if offset != 0:
                return None
            continue
        pivot = min(terms)
        scale = terms[pivot]
        terms = {variable: value / scale for variable, value in terms.items()}
        pivots.append((pivot, terms, offset / scale))
    return pivots


def _eliminate(pivots, terms, constant):
    """Substitute every pivot variable out of terms + constant; zero coefficients are dropped."""
    terms = dict(terms)
    for pivot, row_terms, row_offset in pivots:
        factor = terms.get(pivot, Fraction(0))
        if factor:
            for variable, value in row_terms.items():
                terms[variable] = terms.get(variable, Fraction(0)) - factor * value
            constant -= factor * row_offset
    return {variable: value for variable, value in terms.items() if value != 0}, constant


def integer_tightened(relation, terms, constant):
    """Strengthen a strict constraint over integer-valued terms: t < 0 is t + 1 <= 0.

    The step is sound only when every coefficient and the constant are
    integers, so that t takes integer values; the integer fragment has no
    division and integer numerals only, and anything else is rejected.
    """
    if relation != "<":
        return relation, terms, constant
    if constant.denominator != 1 or any(value.denominator != 1 for value in terms.values()):
        raise ProofExportError("strict integer constraint with fractional coefficients")
    return "<=", terms, constant + 1


def _rounded(terms, constant):
    """Round sum(terms) + constant <= 0 to the integer lattice.

    With integer coefficients of gcd g and integer-valued variables, the sum
    is a multiple of g, so the constant can be raised to the next multiple of
    g and the row divided by g (Z3's checker calls this step cut).
    """
    scale = 1
    for value in list(terms.values()) + [constant]:
        scale = scale * value.denominator // math.gcd(scale, value.denominator)
    terms = {variable: value * scale for variable, value in terms.items()}
    constant *= scale
    divisor = 0
    for value in terms.values():
        divisor = math.gcd(divisor, abs(int(value)))
    if divisor <= 1:
        return terms, constant
    return ({variable: value / divisor for variable, value in terms.items()},
            Fraction(math.ceil(constant / divisor)))


def bound_combination_refutes(constraints):
    """Decide an integer bound propagation, mirroring Z3's clause-log checker.

    constraints are as in linear_combination_refutes, already tightened to
    non-strict form, with the denied consequent last. The other inequalities
    are summed with their coefficients, the equalities eliminated from the
    sum and from the consequent, the sum rounded to the integer lattice, and
    the consequent added with the multiplier that cancels one shared
    variable (Z3 recomputes it rather than reading it from the hint). Every
    step is a consequence over integer-valued variables, so no variable left
    and a positive constant is a contradiction.
    """
    if len(constraints) < 2 or any(relation == "<" for _, relation, _, _ in constraints):
        return False
    *premises, (_, consequent_relation, consequent_terms, consequent_constant) = constraints
    if consequent_relation == "=":
        return False
    equalities = [(dict(terms), offset) for _, relation, terms, offset in premises if relation == "="]
    total, constant = {}, Fraction(0)
    for coefficient, relation, terms, offset in premises:
        if relation == "=":
            continue
        if coefficient < 0:
            return False
        for variable, value in terms.items():
            total[variable] = total.get(variable, Fraction(0)) + coefficient * value
        constant += coefficient * offset
    pivots = _echelon(equalities)
    if pivots is None:
        return True
    total, constant = _eliminate(pivots, total, constant)
    consequent_terms, consequent_constant = _eliminate(pivots, consequent_terms, consequent_constant)
    if not consequent_terms:
        return consequent_constant > 0
    if not total:
        return constant > 0
    total, constant = _rounded(total, constant)
    for variable in sorted(total):
        if variable not in consequent_terms:
            continue
        multiplier = abs(consequent_terms[variable] / total[variable])
        combined = dict(consequent_terms)
        for other, value in total.items():
            combined[other] = combined.get(other, Fraction(0)) + multiplier * value
        if all(value == 0 for value in combined.values()) and consequent_constant + multiplier * constant > 0:
            return True
    return False


# Two bounds of Z3's own search for a polynomial refutation (nla_lemma.cpp,
# prove): the facts it derives and the monomials of one. The resource limit
# of the solver call that looks for the linear combination is deterministic,
# unlike a timeout.
_POLYNOMIAL_FACTS = 384
_POLYNOMIAL_MONOMIALS = 512
_POLYNOMIAL_RLIMIT = 20000000


def multiply_polynomials(left, right):
    """The product of two polynomials, each a map from a monomial (a sorted tuple of atoms) to its coefficient."""
    product = {}
    for first, coefficient in left.items():
        for second, factor in right.items():
            monomial = tuple(sorted(first + second))
            product[monomial] = product.get(monomial, Fraction(0)) + coefficient * factor
    return {monomial: value for monomial, value in product.items() if value}


def expand_polynomial(terms, constant, factors):
    """The polynomial of the linear form sum(terms) + constant, its product atoms multiplied out.

    factors(atom) is None for an atom that is no product, and the linear
    forms (terms, constant) of the factors of one that is (a product of two
    or more nonconstant factors is an atom of the linear forms, see
    proof_clause_log._linear). A polynomial of more than
    _POLYNOMIAL_MONOMIALS monomials is rejected.
    """
    polynomial = {(): Fraction(constant)} if constant else {}
    for atom, coefficient in terms.items():
        parts = factors(atom)
        product = {(atom,): Fraction(1)} if parts is None else {(): Fraction(1)}
        for part_terms, part_constant in parts or ():
            product = multiply_polynomials(product, expand_polynomial(part_terms, part_constant, factors))
            if len(product) > _POLYNOMIAL_MONOMIALS:
                raise ProofExportError("a product of more than %d monomials" % _POLYNOMIAL_MONOMIALS)
        for monomial, value in product.items():
            polynomial[monomial] = polynomial.get(monomial, Fraction(0)) + coefficient * value
    return {monomial: value for monomial, value in polynomial.items() if value}


def polynomial_refutation(facts):
    """Refute polynomial facts by products of two of them and a linear combination, or return None.

    facts are (equality, polynomial) pairs stating 0 <= polynomial, or
    polynomial = 0 for an equality, over atoms that take integer (or any
    ordered ring's) values. The search follows that of Z3's nonlinear solver
    for the evidence of an nla lemma (nla_lemma.cpp, prove) in its main
    derived facts: the given ones, the square of every atom, an equality
    times an atom, and, in as many rounds as the degree of the facts, the
    product of a fact derived in the last round with one of the first, as
    long as its degree is at most theirs. It is not the same search: Z3
    also weakens a fact with a negative constant, takes disequalities, and
    gives up above 64 given facts, so a lemma Z3 has evidence for may have
    no refutation here. A product is nonnegative when both
    factors are, and zero when one is. z3 looks for multipliers,
    nonnegative but for an equality's, that sum the derived facts to the
    constant -1 with every monomial cancelled; nothing it returns is trusted:
    the sum is checked here.

    Two given facts 0 <= p and 0 <= -p (one polynomial up to sign) state
    the equality p = 0, derived as ("pinned", first, second) and used like a
    given equality (z3test nl13: m <= -1 and m >= -1 make m + 1 = 0, which
    times n is m n + n = 0).

    Returns the (multiplier, derivation) pairs of the sum. A derivation is
    ("fact", position), ("pinned", position, position), ("square", atom),
    or ("product", derivation, derivation), in which an equality may be
    multiplied by ("atom", atom). Facts of degree one have no polynomial
    refutation that is not a linear one, the business of the linear checks:
    None.
    """
    degree = max((len(monomial) for _, polynomial in facts for monomial in polynomial), default=0)
    if degree < 2:
        return None
    atoms = sorted({atom for _, polynomial in facts for monomial in polynomial for atom in monomial})
    derived = [(("fact", position), equality, polynomial) for position, (equality, polynomial) in enumerate(facts)]
    derived += [(("square", atom), False, {(atom, atom): Fraction(1)}) for atom in atoms]
    equalities = [(("fact", position), polynomial) for position, (equality, polynomial) in enumerate(facts)
                  if equality]
    for first, (first_equality, first_polynomial) in enumerate(facts):
        for second in range(first + 1, len(facts)):
            second_equality, second_polynomial = facts[second]
            if (not first_equality and not second_equality and first_polynomial
                    and second_polynomial == {monomial: -value for monomial, value in first_polynomial.items()}):
                derived.append((("pinned", first, second), True, first_polynomial))
                equalities.append((("pinned", first, second), first_polynomial))
    for derivation, polynomial in equalities:
        derived += [(("product", derivation, ("atom", atom)), True,
                     multiply_polynomials(polynomial, {(atom,): Fraction(1)})) for atom in atoms]
    derived = derived[:_POLYNOMIAL_FACTS]
    seen = {(equality, frozenset(polynomial.items())) for _, equality, polynomial in derived}
    seeds, begin = len(derived), 0
    for _ in range(degree):
        refutation = _polynomial_combination(derived)
        if refutation is not None:
            return refutation
        end = len(derived)
        for first, first_equality, first_polynomial in derived[begin:end]:
            for second, second_equality, second_polynomial in derived[:seeds]:
                if len(derived) >= _POLYNOMIAL_FACTS:
                    break
                if (max(map(len, first_polynomial), default=0)
                        + max(map(len, second_polynomial), default=0) > degree):
                    continue
                equality = first_equality or second_equality
                polynomial = multiply_polynomials(first_polynomial, second_polynomial)
                key = (equality, frozenset(polynomial.items()))
                if polynomial and len(polynomial) <= _POLYNOMIAL_MONOMIALS and key not in seen:
                    seen.add(key)
                    derived.append((("product", first, second), equality, polynomial))
        if end == len(derived):
            return None
        begin = end
    return _polynomial_combination(derived)


def _polynomial_combination(derived):
    """Multipliers summing derived facts (polynomial_refutation) to the constant -1, by z3, or None."""
    context = z3.Context()
    solver = z3.Solver(ctx=context)
    solver.set("rlimit", _POLYNOMIAL_RLIMIT)
    multipliers = [z3.Real("m%d" % position, context) for position in range(len(derived))]
    rows = {}
    for position, (_, equality, polynomial) in enumerate(derived):
        if not equality:
            solver.add(multipliers[position] >= 0)
        for monomial, value in polynomial.items():
            rows.setdefault(monomial, []).append(multipliers[position] * z3.RealVal(str(value), context))
    if () not in rows:
        return None
    for monomial, summands in rows.items():
        solver.add(z3.Sum(summands) == (0 if monomial else -1))
    if solver.check() != z3.sat:
        return None
    model = solver.model()
    total, refutation = {}, []
    for (derivation, equality, polynomial), multiplier in zip(derived, multipliers):
        value = model.eval(multiplier, model_completion=True)
        value = Fraction(value.numerator_as_long(), value.denominator_as_long())
        if value < 0 and not equality:
            return None
        if value:
            refutation.append((value, derivation))
            for monomial, factor in polynomial.items():
                total[monomial] = total.get(monomial, Fraction(0)) + value * factor
    if {monomial: value for monomial, value in total.items() if value} != {(): Fraction(-1)}:
        return None
    return refutation


def _certificate_from_proof(source, assertions, proof, query=0):
    if (not z3.is_app(proof) or z3.is_bool(proof) or proof.num_args() == 0
            or not z3.is_false(proof.arg(proof.num_args() - 1))):
        raise ProofExportError("the native proof does not conclude false")
    fragment = _require_legacy_fragment(assertions, integer=True)
    certificate = _encode_proof(assertions, proof, fragment in _INTEGER_FRAGMENTS)
    certificate.update({
        "format": "z3-native-proof-dag",
        "format_version": 2,
        "z3_version": z3.get_full_version(),
        "fragment": fragment,
        "result": "unsat",
        "verification": "unverified",
        "source_smt2": source,
        "query": query,
    })
    return certificate


def export_certificate(source, query=None, timeout=None, memory=None):
    """Return a native proof bundle, not an independently verified verdict.

    The source is an SMT-LIB script; the certificate is about the assertion
    snapshot of its only check-sat query, or of the query selected by its
    zero-based index (see query_snapshot). Unsupported input, sat, and
    unknown are errors.
    This is the legacy proof-object path (the smt core, sat.smt=false) and
    supports every fragment; theory_lra's th-lemma steps carry their Farkas
    coefficients as declaration parameters, except over Int, where cuts, the
    div/mod axioms, and lattice conflicts carry none and Lean proves them.
    timeout (seconds) and memory (megabytes) bound the solver run, by default
    as in export_clause_log_certificate; hitting either raises
    ProofExportError naming it.
    """
    import proof_clause_log
    seconds, megabytes = proof_clause_log._limits(timeout, memory)
    context = z3.Context(proof=True)
    assertions, _ = parse_legacy_assertions(source, context, integer=True, query=query)
    _, index, _ = query_snapshot(source, query)
    solver = z3.Solver(ctx=context)
    # The default solver runs the tactic of the input's logic first (see
    # _NO_PREPROCESSING); its elim-uncnstr pass names unconstrained subterms
    # by intro-def steps over fresh k!N constants, which the certificate
    # rejects. Send the assertions to the smt core directly.
    solver.set("combined_solver.ignore_solver1", True)
    solver.set("timeout", seconds * 1000)
    solver.add(assertions)
    # The solve runs in this process, so the memory limit is z3's high
    # watermark: a global parameter the smt core polls during the search,
    # stopping with "memout" once z3's allocations in this process exceed it.
    # (memory_max_size would throw from the allocator and leave z3 marked out
    # of memory for the rest of the process.) It is restored afterwards.
    previous = z3.get_param("memory_high_watermark_mb")
    z3.set_param("memory_high_watermark_mb", megabytes)
    start = time.monotonic()
    try:
        result = solver.check()
    finally:
        elapsed = time.monotonic() - start
        z3.set_param("memory_high_watermark_mb", previous)
    if result == z3.sat:
        raise ProofExportError("sat: no unsat proof exists")
    if result == z3.unknown:
        reason = solver.reason_unknown()
        # The smt core reports its timer as "canceled", as it does an
        # external interrupt; only a check that lasted the limit hit the timer.
        if reason in ("canceled", "timeout") and elapsed >= seconds:
            raise ProofExportError("the legacy solver run exceeded the time limit of %d s" % seconds)
        if reason == "memout":
            raise ProofExportError("z3's memory in this process exceeded the limit of %d MB during the legacy "
                                   "solver run" % megabytes)
        raise ProofExportError("unknown: %s" % reason)
    return _certificate_from_proof(source, assertions, solver.proof(), index)


def default_z3_executable():
    """Locate the z3 executable: $Z3_EXE, then build/z3 next to this checkout, then PATH."""
    candidate = os.environ.get("Z3_EXE")
    if candidate:
        return candidate
    build = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                         "build", "z3")
    if os.access(build, os.X_OK):
        return build
    return "z3"


def export_clause_log_certificate(source, z3_executable=None, timeout=None, query=None, memory=None, options=()):
    """Return a native-style proof bundle built from a sat.smt clause log.

    The z3 executable solves the assertions of the selected query (see
    export_certificate) with sat.smt=true, the frontend's
    tactic preamble bypassed, and preprocessing disabled (_NO_PREPROCESSING),
    logging every assumed, inferred, and deleted clause. The log is rebuilt
    into the proof DAG format: theory hints become th-lemma nodes and
    reverse-unit-propagation steps become explicit resolution chains. The
    bundle is unverified; the Lean reconstructor must check it. timeout
    (seconds) and memory (megabytes) bound each z3 run, the solver's and the
    trimmer's (default: 600 s and 8192 MB), and timeout also bounds the
    replay of the log; a stage that hits either limit raises
    ProofExportError naming it. options are NAME=VALUE parameters of the
    solver run (run_clause_log), such as a search heuristic.
    """
    import proof_clause_log
    context = z3.Context()
    assertions, fragment = parse_assertions(source, context, integer=True, query=query)
    if _mentions_pseudo_boolean(assertions):
        raise ProofExportError("pseudo-Boolean constraints are certified through the legacy proof object only: "
                               "the sat.smt clause log does not record them")
    commands, index, _ = query_snapshot(source, query)
    executable = z3_executable or default_z3_executable()
    try:
        text = proof_clause_log.run_clause_log(executable, commands, timeout, memory, options)
        text = proof_clause_log.trim_clause_log(executable, text, timeout, memory)
        # A trimmed log that dropped the unit clauses a lemma of the
        # nonlinear solver rests on is replayed untrimmed (build_certificate).
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, text, context, timeout)
        certificate["query"] = index
        return certificate
    except subprocess.TimeoutExpired as error:
        raise ProofExportError("native proof trimming exceeded the time limit of %d s" % error.timeout) from None
    except proof_clause_log.ProofExportError as error:
        # Running this file as a script imports it twice; unify the error class.
        raise ProofExportError(str(error)) from None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", help="SMT-LIB input file, or - for standard input")
    parser.add_argument("--core", choices=("auto", "legacy", "clause-log"), default="auto",
                        help="proof source: the legacy proof object (propositional, QF_UF, QF_LRA, or QF_UFLRA "
                             "input) or the sat.smt clause log via the z3 executable (default: legacy when "
                             "propositional, clause log otherwise)")
    parser.add_argument("--z3", help="z3 executable for the clause log (default: $Z3_EXE, build/z3, or z3)")
    parser.add_argument("--timeout", type=float,
                        help="seconds allowed for the legacy solver run, or for each stage of the clause log: "
                             "the solver run, the trimmer run, and the replay (default: 600)")
    parser.add_argument("--memory", type=int,
                        help="megabytes allowed for each z3 run of the clause log, or for z3's memory in this "
                             "process during the legacy solver run (default: 8192)")
    parser.add_argument("--query", type=int,
                        help="zero-based index of the check-sat query to certify in an incremental script "
                             "(push, pop, reset, several queries); default: the script's only query")
    args = parser.parse_args()
    import proof_clause_log
    if args.timeout is not None and not 0 < args.timeout <= proof_clause_log._MAX_TIME_LIMIT:
        parser.error("--timeout must be a positive number of seconds, at most %d"
                     % proof_clause_log._MAX_TIME_LIMIT)
    if args.memory is not None and not 0 < args.memory <= proof_clause_log._MAX_MEMORY_LIMIT:
        parser.error("--memory must be a positive number of megabytes, at most %d"
                     % proof_clause_log._MAX_MEMORY_LIMIT)
    try:
        if args.file == "-":
            source = sys.stdin.read()
        else:
            with open(args.file, encoding="utf-8", newline="") as stream:
                source = stream.read()
        core = args.core
        if core == "auto":
            _, fragment = parse_assertions(source, z3.Context(), integer=True, query=args.query)
            core = "legacy" if fragment == "propositional" else "clause-log"
        if core == "legacy":
            certificate = export_certificate(source, args.query, args.timeout, args.memory)
        else:
            certificate = export_clause_log_certificate(source, args.z3, args.timeout, args.query, args.memory)
        json.dump(certificate, sys.stdout, indent=2, sort_keys=True)
        sys.stdout.write("\n")
    except (ProofExportError, z3.Z3Exception, OSError, UnicodeError) as error:
        parser.exit(2, "%s: error: %s\n" % (parser.prog, error))


if __name__ == "__main__":
    main()
