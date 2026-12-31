############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for native Boolean proof certificate export.
############################################
from fractions import Fraction
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tracemalloc
import unittest
from unittest.mock import Mock, patch
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log


_CONTRADICTION = """\
(declare-const p Bool)
(assert p)
(assert (not p))
(check-sat)
(get-proof)
"""
# Front matter and queries that configure Z3's output, models, and search
# without changing the assertions, in the shapes z3test's regressions use
# (3220.smt2, core.smt2, strategy-par-or-2.smt2): a tactic in check-sat-using,
# a named assertion for the unsat core, and output queries after the check.
_CONFIGURED = """\
(set-logic QF_UF)
(set-option :print-success false)
(set-option :produce-models true)
(set-option :produce-unsat-cores true)
(set-option :produce-proofs false)
(set-option :proof true)
(set-option :model_validate true)
(set-option :model.compact true)
(set-option :pp.max-depth 100)
(set-option :auto-config true)
(set-option :smt.arith.solver 2)
(set-option :smt.phase-selection 3)
(set-option :smt.random_seed 7)
(set-option :sat.local_search true)
(set-option :timeout 10000)
(get-info :version)
(declare-fun a () Bool)
(declare-fun b () Bool)
(assert (! (and (xor a b) a) :named left))
(assert b)
(check-sat-using (par-or (then simplify smt) smt))
(get-model)
(get-unsat-core)
(echo "done")
(get-option :produce-models)
(exit)
"""
# An incremental script in the shapes z3test's regressions use (incsat.smt2,
# t143.smt2, unsatcore.smt2, 3732.smt2): push and pop with counts, scoped
# declarations, assumptions as a check-sat-assuming list and as Z3's
# check-sat arguments, reset-assertions, and reset. Queries 1, 2, 3, and 5
# are unsat; 0 and 4 are sat.
_INCREMENTAL = """\
(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(push)
(declare-const r Bool)
(assert (not p))
(assert (=> q r))
(check-sat)
(push 2)
(assert (not r))
(check-sat)
(get-model)
(pop 2)
(check-sat-assuming ((not r) (not q)))
(get-proof)
(pop)
(check-sat (not p) (not q))
(get-proof)
(reset-assertions)
(check-sat)
(assert (not p))
(reset)
(declare-const p Bool)
(assert p)
(assert (not p))
(check-sat)
(get-proof)
(exit)
"""


def _proof_nodes(proof):
    """Every proof step reachable from a native proof object."""
    seen, pending, nodes = set(), [proof], []
    while pending:
        node = pending.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        if z3.is_app(node) and node.sort().eq(proof.sort()):
            nodes.append(node)
            pending.extend(node.children())
    return nodes


class _FakeDecl:
    """Stands in for a native th-lemma declaration with the given parameters."""

    def __init__(self, parameters):
        self._parameters = parameters

    def params(self):
        return self._parameters


def _pigeonhole(holes):
    """holes + 1 pigeons in holes holes: unsat, and hard for resolution."""
    source = "".join("(declare-const p%d_%d Bool)" % (p, h) for p in range(holes + 1) for h in range(holes))
    source += "".join("(assert (or %s))" % " ".join("p%d_%d" % (p, h) for h in range(holes))
                      for p in range(holes + 1))
    source += "".join("(assert (or (not p%d_%d) (not p%d_%d)))" % (p, h, q, h)
                      for h in range(holes) for p in range(holes + 1) for q in range(p + 1, holes + 1))
    return source


def _z3_available():
    try:
        return subprocess.run([proof_certificate.default_z3_executable(), "--version"],
                              capture_output=True).returncode == 0
    except OSError:
        return False


class TestProofCertificate(unittest.TestCase):
    def assert_well_formed(self, certificate):
        declarations = certificate["declarations"]
        nodes = certificate["nodes"]
        proof_counts = {}
        for index, node in enumerate(nodes):
            self.assertGreaterEqual(node["declaration"], 0)
            self.assertLess(node["declaration"], len(declarations))
            decl = declarations[node["declaration"]]
            self.assertIn(decl["range"], ("Bool", "Proof"))
            self.assertEqual(decl["parameters"], [])
            for argument in node["arguments"]:
                self.assertGreaterEqual(argument, 0)
                self.assertLess(argument, index)
            if decl["range"] == "Proof":
                proof_counts[decl["name"]] = proof_counts.get(decl["name"], 0) + 1
        self.assertEqual(certificate["rule_counts"], proof_counts)
        for index in certificate["assertions"]:
            self.assertEqual(declarations[nodes[index]["declaration"]]["range"], "Bool")
        root = nodes[certificate["proof"]]
        self.assertEqual(declarations[root["declaration"]]["range"], "Proof")
        conclusion = nodes[root["arguments"][-1]]
        self.assertEqual(declarations[conclusion["declaration"]]["kind"], z3.Z3_OP_FALSE)

    def test_unsat_certificate_is_explicitly_unverified(self):
        certificate = proof_certificate.export_certificate(_CONTRADICTION)
        self.assertEqual(certificate["format"], "z3-native-proof-dag")
        self.assertEqual(certificate["format_version"], 2)
        self.assertEqual(certificate["z3_version"], z3.get_full_version())
        self.assertEqual(certificate["fragment"], "propositional")
        self.assertEqual(certificate["result"], "unsat")
        self.assertEqual(certificate["verification"], "unverified")
        self.assertEqual(certificate["source_smt2"], _CONTRADICTION)
        self.assertEqual(certificate["query"], 0)
        self.assertEqual(len(certificate["assertions"]), 2)
        self.assert_well_formed(certificate)
        self.assertEqual(json.loads(json.dumps(certificate)), certificate)

    def test_all_boolean_connectives(self):
        expressions = [
            "true", "false", "p", "(not p)", "(and p q r)", "(or p q r)",
            "(=> p q)", "(xor p q)", "(= p q)", "(distinct p q)",
            "(ite p q r)",
        ]
        prefix = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        for expression in expressions:
            with self.subTest(expression=expression):
                source = prefix + "(assert %s)(assert (not %s))" % (expression, expression)
                self.assert_well_formed(proof_certificate.export_certificate(source))

    def test_native_dag_is_preserved_exactly(self):
        context = z3.Context(proof=True)
        assertions = z3.parse_smt2_string("""
            (declare-const p Bool)(declare-const q Bool)
            (assert (or p q))(assert (=> p q))(assert (not q))
        """, ctx=context)
        solver = z3.Solver(ctx=context)
        solver.add(assertions)
        self.assertEqual(solver.check(), z3.unsat)
        proof = solver.proof()
        certificate = proof_certificate._encode_proof(assertions, proof)
        self.assert_well_formed(certificate)
        pending = list(zip(assertions, certificate["assertions"]))
        pending.append((proof, certificate["proof"]))
        seen_nodes, seen_declarations = {}, {}
        while pending:
            expr, index = pending.pop()
            if expr.get_id() in seen_nodes:
                self.assertEqual(index, seen_nodes[expr.get_id()])
                continue
            seen_nodes[expr.get_id()] = index
            node = certificate["nodes"][index]
            decl = expr.decl()
            declaration_index = node["declaration"]
            if decl.get_id() in seen_declarations:
                self.assertEqual(declaration_index, seen_declarations[decl.get_id()])
            seen_declarations[decl.get_id()] = declaration_index
            declaration = certificate["declarations"][declaration_index]
            self.assertEqual(declaration["name"], str(decl.name()))
            self.assertEqual(declaration["kind"], decl.kind())
            self.assertEqual(declaration["domain"], [str(decl.domain(i)) for i in range(decl.arity())])
            self.assertEqual(declaration["range"], str(decl.range()))
            self.assertEqual(declaration["parameters"], decl.params())
            self.assertEqual(len(node["arguments"]), expr.num_args())
            pending.extend(zip(expr.children(), node["arguments"]))
        self.assertEqual(len(seen_nodes), len(certificate["nodes"]))
        self.assertEqual(len(set(seen_nodes.values())), len(seen_nodes))
        self.assertEqual(len(seen_declarations), len(certificate["declarations"]))
        self.assertEqual(len(set(seen_declarations.values())), len(seen_declarations))

    def test_duplicate_assertions_share_nodes(self):
        source = "(declare-const p Bool)(assert p)(assert p)(assert (not p))"
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(len(certificate["assertions"]), 3)
        self.assertEqual(certificate["assertions"][0], certificate["assertions"][1])
        self.assert_well_formed(certificate)

    def test_deep_assertions_do_not_require_python_recursion(self):
        depth = 1200
        source = "(declare-const p Bool)(assert " + "(not " * depth + "p"
        source += ")" * depth + ")(assert false)"
        certificate = proof_certificate.export_certificate(source)
        self.assertGreater(len(certificate["nodes"]), depth)
        self.assert_well_formed(certificate)

    def test_named_assertions_do_not_introduce_tracking_assumptions(self):
        source = """\
(declare-const p Bool)
(assert (! p :named positive))
(assert (! (not p) :named negative))
"""
        certificate = proof_certificate.export_certificate(source)
        declarations = certificate["declarations"]
        names = {decl["name"] for decl in declarations}
        self.assertNotIn("positive", names)
        self.assertNotIn("negative", names)
        for node in certificate["nodes"]:
            decl = declarations[node["declaration"]]
            if decl["kind"] == z3.Z3_OP_PR_ASSERTED:
                self.assertIn(node["arguments"][-1], certificate["assertions"])
        self.assert_well_formed(certificate)

    def test_quoted_tokens_comments_and_definitions(self):
        source = '''\
; (push 1) is only a comment
(set-option :produce-proofs true)
(set-logic QF_UF)
(set-info :source "Text with ""quotes"", (check-sat), and ; comments")
(declare-const |p; (push 1)| Bool)
(define-fun negate ((x Bool)) Bool (not x))
(assert |p; (push 1)|)
(assert (negate |p; (push 1)|))
(check-sat)
(get-proof)
(exit)
'''
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["source_smt2"], source)
        self.assert_well_formed(certificate)

    def test_unsupported_commands_are_rejected(self):
        # include reads another file, get-consequences runs a query of its
        # own, and declare-rel and define-fun-rec are not replayed.
        commands = [
            '(include "other.smt2")', "(declare-const p Bool)(get-consequences (p) (p))",
            "(declare-rel R (Int))", "(define-fun-rec f ((x Int)) Int x)",
            '(set-option :regular-output-channel "output.txt")',
        ]
        for command in commands:
            with self.subTest(command=command):
                with self.assertRaises(proof_certificate.ProofExportError):
                    proof_certificate.export_certificate(command + "(assert false)")

    def test_define_sort_aliases_are_expanded_and_malformed_ones_rejected(self):
        # Z3's parser expands the alias, so the certificate is about Bool.
        certificate = proof_certificate.export_certificate(
            "(define-sort B () Bool)(define-sort Id (T) T)(declare-const p B)"
            "(declare-const q (Id Bool))(assert (= p q))(assert p)(assert (not q))")
        self.assertEqual(certificate["fragment"], "propositional")
        self.assert_well_formed(certificate)
        malformed = [
            "(define-sort B ())", "(define-sort B () Bool Bool)", "(define-sort B Bool)",
            "(define-sort (B) () Bool)", "(define-sort B (1) Bool)", "(define-sort B ((T)) T)",
            "(define-sort B () (Array Bool Bool) Bool)", "(define-sort 1 () Bool)",
        ]
        for command in malformed:
            with self.subTest(command=command):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "define-sort takes"):
                    proof_certificate.export_certificate(command + "(assert false)")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "repeats a parameter"):
            proof_certificate.export_certificate("(define-sort B (T T) T)(assert false)")
        # An alias of an unsupported sort is rejected where it is used, and
        # one defined in a popped scope is gone, as Z3 scopes it.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "unsupported sort"):
            proof_certificate.export_certificate(
                "(define-sort A () (Array Bool Bool Bool))(declare-const x A)(assert (= x x))(assert false)")
        with self.assertRaises(z3.Z3Exception):
            proof_certificate.export_certificate(
                "(push)(define-sort B () Bool)(pop)(declare-const p B)(assert p)(assert (not p))")
        # reset-assertions keeps aliases like declarations; reset drops them.
        snapshot, _, _ = proof_certificate.query_snapshot(
            "(define-sort B () Bool)(assert false)(reset-assertions)(check-sat)")
        self.assertEqual(snapshot, "(define-sort B () Bool)")
        snapshot, _, _ = proof_certificate.query_snapshot("(define-sort B () Bool)(reset)(check-sat)")
        self.assertEqual(snapshot, "")

    def test_configuration_options_and_output_queries_are_ignored(self):
        # The certificate is a statement about the parsed assertions, so
        # options that configure output, models, limits, or search (by Z3's
        # name with - and _ identified, and the pp.* and model.* families), a
        # tactic in check-sat-using, and output queries leave it unchanged.
        certificate = proof_certificate.export_certificate(_CONFIGURED)
        self.assertEqual(certificate["source_smt2"], _CONFIGURED)
        self.assertEqual(certificate["fragment"], "propositional")
        self.assert_well_formed(certificate)
        # The named assertion is the plain term: Z3's parser drops the label.
        declarations = certificate["declarations"]
        names = [declarations[certificate["nodes"][node]["declaration"]]["name"]
                 for node in certificate["assertions"]]
        self.assertEqual(names, ["and", "b"])
        self.assertNotIn("left", {declaration["name"] for declaration in declarations})
        commands = proof_certificate._assertion_commands(_CONFIGURED)
        self.assertNotIn("set-option", commands)
        self.assertNotIn("check-sat", commands)
        self.assertNotIn("get-", commands)
        self.assertNotIn("echo", commands)
        self.assertIn("(assert (! (and (xor a b) a) :named left))", commands)
        for option in ["produce-assignments true", "unsat_core true", "pp.decimal true", "model.v2 true",
                       "smt.mbqi false", "smt.auto-config false", "nlsat.inline_vars false",
                       "tactic.default_tactic smt", "rlimit 1000", "random-seed 3", "verbose 1", "trace true",
                       'trace_file_name "z3.log"']:
            with self.subTest(option=option):
                proof_certificate.export_certificate("(set-option :%s)(assert false)" % option)
        for query in ["(check-sat-using smt)(get-model)(get-model)", "(check-sat-using aig)(get-assignment)",
                      "(check-sat-using (! smt :random-seed 1))(get-proof)(get-unsat-core)(exit)",
                      '(get-info :status)(echo "x")(check-sat)']:
            with self.subTest(query=query):
                proof_certificate.export_certificate("(assert false)" + query)

    def test_commands_that_only_print_are_dropped(self):
        # get-value, eval, simplify, apply, display, and get-assertions print
        # without touching the assertion stack, anywhere and with any
        # arguments (Z3 answers get-value and eval after unsat with an error).
        source = ("(declare-const p Bool)(simplify (and p p) :elim-and true)(display p)(get-assertions)"
                  "(get-value (p))(eval p)(apply (then simplify solve-eqs) :print false)"
                  "(assert p)(assert (not p))(check-sat)(get-value (p (not p)))(eval (not p) :completion true)")
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["source_smt2"], source)
        self.assert_well_formed(certificate)
        self.assertEqual(proof_certificate._assertion_commands(source),
                         "(declare-const p Bool)\n(assert p)\n(assert (not p))")
        # define-const is a definition like a nullary define-fun.
        snapshot, _, _ = proof_certificate.query_snapshot(
            "(declare-const x Int)(define-const y Int (+ x 1))(assert (< y x))(check-sat)")
        self.assertEqual(snapshot, "(declare-const x Int)\n(define-const y Int (+ x 1))\n(assert (< y x))")
        self.assert_well_formed(proof_certificate.export_certificate(
            "(declare-const p Bool)(define-const q Bool (not p))(assert p)(assert q)"))
        # A :named label inside a dropped command defines a name in Z3, even
        # when the command fails (get-value before check-sat). A later
        # definition of that name is then an error in Z3, which keeps the
        # label: on the first script Z3 answers sat, while the snapshot without
        # the label would read p as true and be unsat. Such commands are
        # rejected.
        named = [
            "(declare-const x Bool)(simplify (! x :named p))(define-fun p () Bool true)(assert (not p))(check-sat)",
            "(declare-const x Bool)(get-value ((! x :named p)))(define-const p Bool false)(assert p)(check-sat)",
            "(declare-const p Bool)(simplify (! (not p) :named n))(assert p)(assert n)",
            "(declare-const p Bool)(eval (! p :named n))(assert p)(assert (not p))",
            "(declare-const p Bool)(display (! p :named n))(assert p)(assert (not p))",
        ]
        for source in named:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, ":named label inside"):
                    proof_certificate.query_snapshot(source)

    def test_optimization_commands_are_dropped(self):
        # With a soft assertion or an objective, Z3's check-sat optimizes over
        # the assertions as hard constraints; the snapshot is those, so a
        # certificate states that the hard assertions are contradictory.
        source = ("(set-option :opt.priority lex)(set-option :opt.maxsat_engine wmax)(declare-const x Int)"
                  "(minimize x)(assert-soft (> x 5) :weight 3 :id goal)(assert (> x 2))(maximize (- x))"
                  "(check-sat)(get-objectives)(assert-soft (< x 0))(assert (< x 1))(check-sat)(get-objectives)")
        self.assertEqual(proof_certificate.query_snapshot(source, 1),
                         ("(declare-const x Int)\n(assert (> x 2))\n(assert (< x 1))", 1, 2))
        certificate = proof_certificate.export_certificate(source, query=1)
        self.assertEqual(certificate["source_smt2"], source)
        self.assertEqual((certificate["fragment"], certificate["query"]), ("qf_lia", 1))
        # An unsat answer may also report an exhausted Pareto front (Z3
        # answers sat, sat, unsat here) while the hard assertions are
        # satisfiable; the exporter's own solver finds them so.
        pareto = ("(set-option :opt.priority pareto)(declare-const x Int)(declare-const y Int)"
                  "(assert (and (<= 0 x) (<= 0 y) (<= (+ x y) 1)))(maximize x)(maximize y)"
                  "(check-sat)(check-sat)(check-sat)")
        for export in (proof_certificate.export_certificate, proof_certificate.export_clause_log_certificate):
            with self.subTest(export=export.__name__):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "^sat: no unsat proof exists"):
                    export(pareto, query=2)
        # A :named label inside one defines a name, as for the output commands.
        for command in ["(assert-soft (! p :named n))", "(minimize (! x :named n))"]:
            with self.subTest(command=command):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, ":named label inside"):
                    proof_certificate.query_snapshot(
                        "(declare-const p Bool)(declare-const x Int)%s(assert p)(assert (not p))" % command)

    def test_scripts_end_at_exit(self):
        # Z3's parser stops at exit, so nothing after it is read: neither
        # commands that would change the snapshot or the query count nor
        # text that does not parse.
        cases = [
            "(assert false)(check-sat)(exit)(get-model)",
            "(assert false)(exit)(assert true)(check-sat)(check-sat)",
            "(assert false)(check-sat)(exit)(pop 5)",
            '(assert false)(exit) ) (unbalanced "string',
            "(assert false)(exit)(set-option :sat.smt true)(include \"x\")",
        ]
        for source in cases:
            with self.subTest(source=source):
                self.assertEqual(proof_certificate.query_snapshot(source)[0], "(assert false)")
                certificate = proof_certificate.export_certificate(source)
                self.assertEqual(certificate["source_smt2"], source)
        # A query after exit does not exist.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "query 1 does not exist"):
            proof_certificate.query_snapshot("(assert false)(check-sat)(exit)(check-sat)", 1)

    def test_scoped_declarations_option(self):
        # :global-decls false (also :global-declarations) is Z3's default
        # scoping, the one the snapshot replays; true would keep a
        # declaration made in a popped scope.
        for option in ["global-decls false", "global-declarations false", "global_decls false"]:
            with self.subTest(option=option):
                proof_certificate.export_certificate("(set-option :%s)(assert false)" % option)
        with self.assertRaises(z3.Z3Exception):
            proof_certificate.export_certificate(
                "(set-option :global-decls false)(push)(declare-const p Bool)(pop)(assert p)(assert (not p))")
        for option in ["global-decls true", "global-declarations true", "global-decls 1"]:
            with self.subTest(option=option):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "makes declarations global"):
                    proof_certificate.export_certificate("(set-option :%s)(assert false)" % option)

    def test_options_changing_the_input_or_the_proof_evidence_are_rejected(self):
        # numeral-as-real, int-real-coercions, smtlib2_compliant, and
        # rewriter.* change how the input is read; the proof-production and
        # preprocessing options are the exporter's own (z3test's matrix
        # harness pins the sat.smt rejection); anything not on the allowlist
        # is rejected rather than ignored.
        cases = [
            ("numeral-as-real true", "changes how the input is read"),
            ("int-real-coercions false", "changes how the input is read"),
            ("smtlib2_compliant true", "changes how the input is read"),
            ("smtlib2-compliant false", "changes how the input is read"),
            ("rewriter.flat false", "changes how the input is read"),
            ("rewriter.hi-div0 true", "changes how the input is read"),
            ("sat.smt true", "option :sat.smt is not supported"),
            ("smt.clause_proof true", "not supported"),
            ('solver.proof.log "proof.log"', "not supported"),
            ("combined_solver.ignore_solver1 true", "not supported"),
            ("smt.solve_eqs true", "not supported"),
            ("smt.bound_simplifier false", "not supported"),
            ("global-declarations true", "not supported"),
            ("encoding unicode", "not supported"),
            ("produce-models", "one keyword and one value"),
            ("produce-models true true", "one keyword and one value"),
        ]
        for option, message in cases:
            with self.subTest(option=option):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.export_certificate("(set-option :%s)(assert false)" % option)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "one keyword and one value"):
            proof_certificate.export_certificate("(set-option produce-models true)(assert false)")
        # Under smtlib2_compliant Z3's scanner reads -1.0 as the symbol
        # declared below and answers sat; the exporter reads the numeral and
        # would certify a refutation of a different reading of the input.
        with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                    "option :smtlib2_compliant changes how the input is read"):
            proof_certificate.export_certificate("""\
(set-option :smtlib2_compliant true)
(declare-const x Real)
(declare-const |-1.0| Real)
(assert (< x -1.0))
(assert (> x 0.0))
(check-sat)
""")

    def test_query_shapes_are_checked(self):
        cases = [
            ("(get-model)(assert false)", "get-model must occur after check-sat"),
            ("(assert false)(get-unsat-core)", "get-unsat-core must occur after check-sat"),
            ("(assert false)(check-sat-using)", "check-sat-using must name a tactic"),
            ("(assert false)(check-sat)(check-sat-using smt)", "has 2 check-sat queries; select one"),
            ("(assert false)(check-sat-using smt)(check-sat)", "has 2 check-sat queries; select one"),
            # The snapshot of the only query is empty: the assertion after it
            # belongs to no query.
            ("(check-sat-using smt)(assert false)", "sat: no unsat proof"),
            ("(assert false)(check-sat-assuming false)", "parenthesized list of assumptions"),
            ("(declare-const p Bool)(assert p)(check-sat-assuming (p) (p))", "parenthesized list of assumptions"),
            # reset forgets the last result, as in Z3 ("model is not available").
            ("(assert false)(check-sat)(reset)(get-model)", "get-model must occur after check-sat"),
            ("(assert false)(push x)", "push takes at most one numeral"),
            ("(assert false)(pop 2 3)", "pop takes at most one numeral"),
            ("(assert false)(push)(pop 2)", "pop 2 exceeds the 1 open scope"),
            ("(assert false)(reset 1)", "reset must have no arguments"),
            ("(assert false)(reset-assertions 1)", "reset-assertions must have no arguments"),
            ("(assert false)(check-sat-using smt)(get-model a)", "get-model must have no arguments"),
            ("(assert false)(get-info)", "get-info takes one argument"),
            ('(assert false)(echo "a" "b")', "echo takes one argument"),
        ]
        for source, message in cases:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.export_certificate(source)

    def test_quoted_symbols_match_the_z3_scanner(self):
        for name in ["||", "|p with spaces|", "|p; (push 1)|", "|p\nq|"]:
            with self.subTest(name=name):
                source = "(declare-const %s Bool)(assert %s)(assert (not %s))" % (name, name, name)
                self.assert_well_formed(proof_certificate.export_certificate(source))

    def test_backslashes_in_quoted_symbols_are_rejected(self):
        for name in [r"|p\|;(push 1)|", r"|p\\|", r"|p\q|"]:
            with self.subTest(name=name):
                source = "(declare-const %s Bool)(assert %s)(assert (not %s))" % (name, name, name)
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "unsupported or unterminated token"):
                    proof_certificate.export_certificate(source)

    def test_nonstandard_block_comments_are_rejected(self):
        with self.assertRaises(proof_certificate.ProofExportError):
            proof_certificate.export_certificate("(assert #| comment |# false)")

    def test_invalid_query_sequences_are_rejected(self):
        suffixes = [
            "(check-sat)(check-sat)", "(get-proof)",
            "(check-sat)(get-proof)(get-proof)",
            "(check-sat)(get-proof p)", "(exit now)",
        ]
        for suffix in suffixes:
            with self.subTest(suffix=suffix):
                with self.assertRaises(proof_certificate.ProofExportError):
                    proof_certificate.export_certificate("(assert false)" + suffix)

    def test_incremental_scripts_certify_one_query(self):
        # The certificate is about the assertions in scope at one query, with
        # the query's assumptions; the index is recorded and both cores take it.
        snapshots = [
            "(set-logic QF_UF)\n(declare-const p Bool)\n(declare-const q Bool)\n(assert (or p q))\n"
            "(declare-const r Bool)\n(assert (not p))\n(assert (=> q r))",
            None, None,
            "(set-logic QF_UF)\n(declare-const p Bool)\n(declare-const q Bool)\n(assert (or p q))\n"
            "(assert ( not p ))\n(assert ( not q ))",
            "(set-logic QF_UF)\n(declare-const p Bool)\n(declare-const q Bool)",
            "(declare-const p Bool)\n(assert p)\n(assert (not p))",
        ]
        snapshots[1] = snapshots[0] + "\n(assert (not r))"
        snapshots[2] = snapshots[0] + "\n(assert ( not r ))\n(assert ( not q ))"
        for index, snapshot in enumerate(snapshots):
            with self.subTest(query=index):
                self.assertEqual(proof_certificate.query_snapshot(_INCREMENTAL, index), (snapshot, index, 6))
                if index in (0, 4):
                    with self.assertRaisesRegex(proof_certificate.ProofExportError, "sat: no unsat proof"):
                        proof_certificate.export_certificate(_INCREMENTAL, index)
                    continue
                certificate = proof_certificate.export_certificate(_INCREMENTAL, index)
                self.assert_well_formed(certificate)
                self.assertEqual(certificate["query"], index)
                self.assertEqual(certificate["source_smt2"], _INCREMENTAL)
                self.assertEqual(certificate["fragment"], "propositional")
                self.assertEqual(len(certificate["assertions"]), snapshot.count("(assert "))
        result = self.run_cli("--query", "3", "-", source=_INCREMENTAL)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["query"], 3)
        # Selecting a query is required when there are several and an error
        # when it does not exist; a script without any query is query 0 over
        # its final state.
        cases = [
            (None, "has 6 check-sat queries; select one"), (6, "has 6 check-sat queries, so query 6 does not"),
            (-1, "nonnegative integer"), ("0", "nonnegative integer"), (True, "nonnegative integer"),
        ]
        for query, message in cases:
            with self.subTest(query=query):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.query_snapshot(_INCREMENTAL, query)
        self.assertEqual(proof_certificate.query_snapshot("(assert false)"), ("(assert false)", 0, 0))
        self.assertEqual(proof_certificate.query_snapshot("(assert false)", 0), ("(assert false)", 0, 0))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "has 0 check-sat queries, so query 1"):
            proof_certificate.query_snapshot("(assert false)", 1)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "has 1 check-sat query, so query 1"):
            proof_certificate.query_snapshot(_CONTRADICTION, 1)
        self.assertEqual(proof_certificate.query_snapshot(_CONTRADICTION, 0)[1:], (0, 1))
        # Declarations are scoped, as in Z3's default: a constant declared
        # inside a popped scope is unknown afterwards. reset-assertions is
        # Z3's (cmd_context::reset_assertions), not SMT-LIB's "pop every
        # scope": the assertions of every scope go, the declarations and the
        # open scopes stay, and a later pop still drops its scope's
        # declarations. Z3 answers unsat, unsat, unsat, and "unknown
        # constant q" to these four scripts.
        with self.assertRaisesRegex(z3.Z3Exception, "unknown constant q"):
            proof_certificate.export_certificate("(push)(declare-const q Bool)(assert q)(pop)(assert q)(check-sat)")
        scoped = ("(declare-const p Bool)(push 1)(declare-const q Bool)(assert q)(reset-assertions)"
                  "(assert q)(assert (not q))(check-sat)(pop 1)(assert (not p))(assert p)(check-sat)")
        self.assertEqual(proof_certificate.query_snapshot(scoped, 0),
                         ("(declare-const p Bool)\n(declare-const q Bool)\n(assert q)\n(assert (not q))", 0, 2))
        self.assertEqual(proof_certificate.query_snapshot(scoped, 1),
                         ("(declare-const p Bool)\n(assert (not p))\n(assert p)", 1, 2))
        for index in (0, 1):
            self.assert_well_formed(proof_certificate.export_certificate(scoped, index))
        popped = "(declare-const p Bool)(push)(assert p)(reset-assertions)(pop)(assert (not p))(assert p)(check-sat)"
        self.assertEqual(proof_certificate.query_snapshot(popped),
                         ("(declare-const p Bool)\n(assert (not p))\n(assert p)", 0, 1))
        self.assert_well_formed(proof_certificate.export_certificate(popped))
        with self.assertRaisesRegex(z3.Z3Exception, "unknown constant q"):
            proof_certificate.export_certificate("(declare-const p Bool)(push)(declare-const q Bool)(assert p)"
                                                 "(reset-assertions)(pop)(assert q)(check-sat)")
        # Z3 still answers get-model after reset-assertions (reset is the one
        # that forgets the result, see test_query_shapes_are_checked).
        self.assert_well_formed(proof_certificate.export_certificate(
            "(assert false)(check-sat)(reset-assertions)(get-model)(get-proof)"))
        # Assumptions need not be literals: Z3's parser checks them as assertions.
        assumed = "(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat-assuming ((not (or q p))))"
        self.assertEqual(proof_certificate.query_snapshot(assumed)[0].splitlines()[-1], "(assert ( not ( or q p ) ))")
        self.assert_well_formed(proof_certificate.export_certificate(assumed))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "sat: no unsat proof"):
            proof_certificate.export_certificate("(declare-const p Bool)(assert p)(check-sat-assuming ())")

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_incremental_scripts_certify_one_query_through_the_clause_log(self):
        certificate = proof_certificate.export_clause_log_certificate(_INCREMENTAL, query=2)
        self.assertEqual((certificate["query"], certificate["fragment"], len(certificate["assertions"])),
                         (2, "propositional", 5))
        result = self.run_cli("--core", "clause-log", "--query", "5", "-", source=_INCREMENTAL)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["query"], 5)

    def test_malformed_input_is_rejected(self):
        for source in ["(", ")", "()", "assert false", '(set-info :source "broken)',
                       "(declare-const |broken Bool)", "(assert false"]:
            with self.subTest(source=source):
                with self.assertRaises(proof_certificate.ProofExportError):
                    proof_certificate.export_certificate(source)
        with self.assertRaises(z3.Z3Exception):
            proof_certificate.export_certificate("(assert undeclared)")

    def test_unsupported_input_is_rejected_even_with_false(self):
        problems = [
            "(declare-fun f (Int) Int)(declare-const y Real)(assert (= (f 1) (to_int (* y y))))",
            "(declare-const x Real)(assert (< (* x x) 0.0))",
            "(declare-const x (_ BitVec 8))(assert (= x #x00))",
            "(declare-const a (Array Bool Bool))(assert (select a true))",
            "(declare-fun f (Int) Bool)(declare-const x Real)(assert (and (f (div 1 0)) (> x 1.0)))",
            "(assert (forall ((p Bool)) p))",
            "(declare-const p Bool)(declare-const q Bool)(assert ((_ at-most 1) (and p q)))",
        ]
        for problem in problems:
            with self.subTest(problem=problem):
                with self.assertRaises(proof_certificate.ProofExportError):
                    proof_certificate.export_certificate(problem + "(assert false)")

    def test_parameterized_declarations_are_not_silently_dropped(self):
        context = z3.Context(proof=True)
        p = z3.Bool("p", ctx=context)
        solver = z3.Solver(ctx=context)
        solver.add(p, z3.Not(p))
        self.assertEqual(solver.check(), z3.unsat)
        # A pseudo-Boolean constraint keeps its bound and coefficients, the
        # only parameterized declarations besides th-lemma.
        encoded = proof_certificate._encode_proof([z3.PbLe([(p, 3)], 2)], solver.proof())
        self.assertIn(["2", "3"], [declaration["parameters"] for declaration in encoded["declarations"]
                                   if declaration["name"] == "pble"])

    def test_sat_has_no_certificate(self):
        for source in ["", "(assert true)", "(declare-const p Bool)(assert p)"]:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "^sat:"):
                    proof_certificate.export_certificate(source)

    def test_unknown_preserves_reason_and_never_requests_a_proof(self):
        with patch.object(z3.Solver, "check", return_value=z3.unknown), \
                patch.object(z3.Solver, "reason_unknown", return_value="resource limit"), \
                patch.object(z3.Solver, "proof") as proof:
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "unknown: resource limit"):
                proof_certificate.export_certificate(_CONTRADICTION)
            proof.assert_not_called()

    def test_missing_proof_is_an_error(self):
        with patch.object(z3.Solver, "proof", side_effect=z3.Z3Exception("no current proof")):
            with self.assertRaisesRegex(z3.Z3Exception, "no current proof"):
                proof_certificate.export_certificate(_CONTRADICTION)

    def test_nonproof_or_wrong_conclusion_is_rejected(self):
        with patch.object(z3.Solver, "proof", return_value=z3.And(True, False)):
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not conclude false"):
                proof_certificate.export_certificate(_CONTRADICTION)

    def test_other_contexts_are_unaffected(self):
        context = z3.Context(proof=False)
        solver = z3.Solver(ctx=context)
        solver.add(z3.BoolVal(False, ctx=context))
        proof_certificate.export_certificate(_CONTRADICTION)
        self.assertEqual(solver.check(), z3.unsat)
        with self.assertRaises(z3.Z3Exception):
            solver.proof()

    def run_cli(self, *args, source=None):
        return subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), *args],
            input=source, text=True, capture_output=True, check=False,
        )

    def test_cli_standard_input(self):
        result = self.run_cli("-", source=_CONTRADICTION)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        certificate = json.loads(result.stdout)
        self.assertEqual(certificate["source_smt2"], _CONTRADICTION)
        self.assert_well_formed(certificate)

    def test_cli_file_preserves_source(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.smt2"
            source = _CONTRADICTION.replace("\n", "\r\n")
            path.write_bytes(source.encode("utf-8"))
            result = self.run_cli(str(path))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["source_smt2"], source)

    def test_cli_failures_have_no_certificate(self):
        cases = [
            ("(assert true)", "sat:"),
            ('(include "other.smt2")', "unsupported SMT-LIB command"),
            ("(assert undeclared)", "undeclared"),
            ("(assert false)(check-sat)(check-sat)", "select one by its zero-based index (--query)"),
        ]
        for source, message in cases:
            with self.subTest(source=source):
                result = self.run_cli("-", source=source)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn(message, result.stderr)
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_cli(str(Path(directory) / "missing.smt2"))
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, "")
        self.assertIn("missing.smt2", result.stderr)



_LRA = """\
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (>= (+ (* 2.0 x) y) 5.0))
(assert (<= (+ x (* 3.0 z)) 1.0))
(assert (<= (- y (* 6.0 z)) 2.0))
(assert (<= x 0.0))
(check-sat)
"""
# The clause log Z3 writes for _LRA with sat.smt=true and preprocessing off.
_LRA_LOG = """\
(declare-fun y () Real)
(declare-fun x () Real)
(define-const $7 Real (* 2.0 x))
(define-const $9 Real (+ $7 y))
(define-const $11 Bool (>= $9 5.0))
(assume $11)
(declare-fun z () Real)
(define-const $14 Real (* 3.0 z))
(define-const $15 Real (+ x $14))
(define-const $17 Bool (<= $15 1.0))
(assume $17)
(define-const $19 Real (* 6.0 z))
(define-const $20 Real (- y $19))
(define-const $21 Bool (<= $20 2.0))
(assume $21)
(define-const $23 Bool (<= x 0.0))
(assume $23)
(declare-fun farkas (Int Bool Int Bool Int Bool) Proof)
(define-const $27 Proof (farkas 1 $11 2 $17 1 $21))
(infer (not $11) (not $17) (not $21) $27)
(declare-fun rup () Proof)
(infer rup)
"""


_ITE = """\
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const p Bool)
(assert (> (ite p x y) 3.0))
(assert (< x 1.0))
(assert (< y 2.0))
(check-sat)
"""
# The clause log for _ITE: the Real ite is tied to its branches by tseitin
# clauses and otherwise treated as an opaque arithmetic variable.
_ITE_LOG = """\
(declare-fun p () Bool)
(declare-fun x () Real)
(declare-fun y () Real)
(define-const $8 Real (ite p x y))
(define-const $25 Bool (= $8 x))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $24 Bool (not p))
(define-const $27 Proof (tseitin $24 $25))
(infer (not p) $25 $27)
(define-const $26 Bool (= $8 y))
(define-const $28 Proof (tseitin p $26))
(infer p $26 $28)
(define-const $15 Bool (<= $8 3.0))
(assume (not $15))
(define-const $17 Bool (<= 1.0 x))
(assume (not $17))
(define-const $19 Bool (<= 2.0 y))
(assume (not $19))
(define-const $29 Bool (= y $8))
(declare-fun farkas (Int Bool Int Bool Int Bool) Proof)
(define-const $16 Bool (not $15))
(define-const $20 Bool (not $19))
(define-const $30 Proof (farkas 1 $29 1 $20 1 $16))
(infer $19 $15 (not $29) $30)
(declare-fun euf (Bool Bool) Proof)
(define-const $31 Bool (not $29))
(define-const $32 Proof (euf $31 $26))
(infer (not $26) $29 $32)
(declare-fun rup () Proof)
(infer (not $26) rup)
(infer p rup)
(infer $25 rup)
(define-const $34 Bool (= x $8))
(define-const $18 Bool (not $17))
(define-const $35 Proof (farkas 1 $34 1 $18 1 $16))
(infer $17 $15 (not $34) $35)
(define-const $36 Bool (not $34))
(define-const $37 Proof (euf $36 $25))
(infer (not $25) $34 $37)
(infer rup)
"""


_UF = """\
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
"""
# Uninterpreted predicates over Bool without any uninterpreted sort.
_BOOLEAN_PREDICATES = """\
(declare-fun r (Bool) Bool)
(declare-fun s (Bool Bool) Bool)
(declare-const p Bool)
(declare-const q Bool)
(assert (= p q))
(assert (or (r p) (s p q)))
(assert (not (r q)))
(assert (not (s q q)))
(check-sat)
"""
# QF_UFLRA in which y occurs in a single function argument: the frontend's
# elim-uncnstr tactic would replace (- x y) by a fresh constant.
_SINGLE_OCCURRENCE = """\
(set-logic QF_UFLRA)
(declare-fun f (Real) Real)
(declare-fun q (Real) Bool)
(declare-const x Real)
(declare-const y Real)
(assert (q (f (- x y))))
(assert (or (not (q (f (+ x (* (- 1.0) y))))) (< (f (+ 2.0 2.0)) 4.0)))
(assert (>= (f 4.0) (f (- x x))))
(assert (= (f 0.0) 4.0))
(check-sat)
"""
# QF_UFLRA: an uninterpreted sort next to Real variables, functions between
# the sort and Real, a Real-valued function, and a predicate over Real.
_UFLRA = """\
(set-logic QF_UFLRA)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (Real) Real)
(declare-fun g (U) Real)
(declare-fun h (Real) U)
(declare-fun q (Real) Bool)
(declare-const x Real)
(declare-const y Real)
(assert (= a b))
(assert (<= x y))
(assert (>= x y))
(assert (or (> (g a) (+ (g b) 1.0)) (q (f x))))
(assert (or (not (q (f y))) (not (= (h x) (h y))) (< (f (g a)) 0.0)))
(assert (>= (f (g b)) 0.0))
(check-sat)
"""
# The clause log for _UF: euf hints list jointly contradictory literals and
# carry (cc ...) congruence claims as Proof-sorted arguments.
_STORE_ELSEWHERE = """\
(declare-sort Index 0)
(declare-sort Element 0)
(declare-fun a () (Array Index Element))
(declare-fun b () (Array Index Element))
(declare-fun i () Index)
(declare-fun j () Index)
(declare-fun e () Element)
(assert (= (store a i e) (store b i e)))
(assert (not (= i j)))
(assert (not (= (select a j) (select b j))))
(check-sat)
"""

# Its clause log since the array solver relates defaults to a fresh index over
# sorts of unknown cardinality (#11944): read-over-write instances at epsilon!0.
_STORE_ELSEWHERE_LOG = """\
(declare-sort Index 0)
(declare-sort Element 0)
(declare-fun e () Element)
(declare-fun i () Index)
(declare-fun b () (Array Index Element))
(declare-fun a () (Array Index Element))
(define-const $10 (Array Index Element) (store b i e))
(define-const $8 (Array Index Element) (store a i e))
(define-const $11 Bool (= $8 $10))
(assume $11)
(declare-fun j () Index)
(define-const $13 Bool (= i j))
(assume (not $13))
(define-const $16 Element (select b j))
(define-const $15 Element (select a j))
(define-const $17 Bool (= $15 $16))
(assume (not $17))
(define-const $21 Element (select $8 j))
(define-const $22 Bool (= $21 $15))
(declare-fun array (Bool Bool) Proof)
(define-const $23 Bool (not $22))
(define-const $14 Bool (not $13))
(define-const $24 Proof (array $14 $23))
(infer $22 $24)
(define-const $28 Element (select $10 j))
(define-const $31 Bool (= $28 $16))
(define-const $32 Bool (not $31))
(define-const $33 Proof (array $14 $32))
(infer $31 $33)
(declare-fun epsilon!0 () Index)
(define-const $40 Bool (= i epsilon!0))
(define-const $30 Element (select a epsilon!0))
(define-const $29 Element (select $8 epsilon!0))
(define-const $36 Bool (= $29 $30))
(define-const $41 Bool (not $36))
(define-const $39 Bool (not $40))
(define-const $42 Proof (array $39 $41))
(infer $40 $36 $42)
(define-const $38 Element (select b epsilon!0))
(define-const $37 Element (select $10 epsilon!0))
(define-const $43 Bool (= $37 $38))
(define-const $44 Bool (not $43))
(define-const $45 Proof (array $39 $44))
(infer $40 $43 $45)
(declare-fun euf (Bool Bool Bool Bool Proof Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $48 Bool (= $31 $17))
(define-const $49 Proof (cc $48))
(define-const $46 Bool (= $28 $21))
(define-const $47 Proof (cc $46))
(define-const $18 Bool (not $17))
(define-const $50 Proof (euf $31 $18 $22 $11 $47 $49))
(infer (not $31) $17 (not $22) (not $11) $50)
(declare-fun rup () Proof)
(infer rup)
"""

_UF_LOG = """\
(declare-sort U 0)
(declare-fun b () U)
(declare-fun a () U)
(define-const $7 Bool (= a b))
(assume $7)
(declare-fun f (U) U)
(define-const $9 U (f b))
(define-const $8 U (f a))
(define-const $10 Bool (= $8 $9))
(declare-fun p (U) Bool)
(declare-fun g (U U) U)
(declare-fun c () U)
(define-const $13 U (g a c))
(define-const $14 Bool (p $13))
(assume (not $10) $14)
(define-const $16 U (g b c))
(define-const $17 Bool (p $16))
(assume (not $17))
(declare-fun euf (Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $19 Bool (= $9 $8))
(define-const $20 Proof (cc $19))
(define-const $11 Bool (not $10))
(define-const $21 Proof (euf $11 $7 $20))
(infer (not $7) $10 $21)
(declare-fun rup () Proof)
(infer $10 rup)
(declare-fun euf (Bool Bool Bool Proof Proof) Proof)
(define-const $25 Bool (= $14 $17))
(define-const $26 Proof (cc $25))
(define-const $23 Bool (= $16 $13))
(define-const $24 Proof (cc $23))
(define-const $18 Bool (not $17))
(define-const $27 Proof (euf $14 $7 $18 $24 $26))
(infer (not $7) $17 (not $14) $27)
(infer (not $14) rup)
(infer rup)
"""

_UF_TWO_SORTS = """\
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
"""
# The clause log for _UF_TWO_SORTS: every sort is declared, and the functions
# between sorts are declared and applied exactly as functions over one sort.
_UF_TWO_SORTS_LOG = """\
(declare-sort B 0)
(declare-sort A 0)
(declare-fun b () B)
(declare-fun f (A) B)
(declare-fun a1 () A)
(define-const $6 B (f a1))
(define-const $8 Bool (= $6 b))
(assume $8)
(declare-fun a2 () A)
(define-const $11 B (f a2))
(define-const $12 Bool (= $11 b))
(assume $12)
(declare-fun q () Bool)
(assume (not q))
(define-const $15 Bool (= $6 $11))
(declare-fun p (B) Bool)
(declare-fun g (B A) A)
(define-const $17 A (g b a1))
(define-const $18 B (f $17))
(define-const $19 Bool (p $18))
(assume (not $15) $19)
(define-const $21 A (g $6 a1))
(define-const $22 B (f $21))
(define-const $23 Bool (p $22))
(assume (not $23))
(declare-fun euf (Bool Bool Bool Proof) Proof)
(declare-fun comm (Bool) Proof)
(define-const $27 Bool (= $15 $12))
(define-const $25 Proof (comm $27))
(define-const $16 Bool (not $15))
(define-const $28 Proof (euf $16 $8 $12 $25))
(infer (not $8) (not $12) $15 $28)
(declare-fun rup () Proof)
(infer $15 rup)
(declare-fun euf (Bool Bool Bool Proof Proof Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $34 Bool (= $19 $23))
(define-const $35 Proof (cc $34))
(define-const $32 Bool (= $22 $18))
(define-const $33 Proof (cc $32))
(define-const $30 Bool (= $17 $21))
(define-const $31 Proof (cc $30))
(define-const $24 Bool (not $23))
(define-const $36 Proof (euf $19 $8 $24 $31 $33 $35))
(infer (not $8) $23 (not $19) $36)
(infer (not $19) rup)
(infer rup)
"""

_UF_ITE = """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-const p Bool)
(assert (= c (ite p a b)))
(assert (not (= (f c) (f a))))
(assert (not (= (f c) (f b))))
(check-sat)
"""
# The clause log for _UF_ITE: the ite over the sort is tied to its branches
# by tseitin clauses, exactly as a Real ite, and is otherwise an opaque element.
_UF_ITE_LOG = """\
(declare-fun p () Bool)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(define-const $9 U (ite p a b))
(define-const $19 Bool (= $9 a))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $18 Bool (not p))
(define-const $21 Proof (tseitin $18 $19))
(infer (not p) $19 $21)
(define-const $20 Bool (= $9 b))
(define-const $22 Proof (tseitin p $20))
(infer p $20 $22)
(declare-fun c () U)
(define-const $10 Bool (= c $9))
(assume $10)
(declare-fun f (U) U)
(define-const $12 U (f a))
(define-const $11 U (f c))
(define-const $13 Bool (= $11 $12))
(assume (not $13))
(define-const $15 U (f b))
(define-const $16 Bool (= $11 $15))
(assume (not $16))
(declare-fun euf (Bool Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $23 Proof (cc $16))
(define-const $17 Bool (not $16))
(define-const $24 Proof (euf $17 $10 $20 $23))
(infer (not $10) (not $20) $16 $24)
(declare-fun rup () Proof)
(infer (not $20) $16 rup)
(infer (not $20) rup)
(infer p rup)
(infer $19 rup)
(define-const $26 Proof (cc $13))
(define-const $14 Bool (not $13))
(define-const $27 Proof (euf $14 $10 $19 $26))
(infer (not $10) (not $19) $13 $27)
(infer $13 rup)
(infer rup)
"""

_UF_ITE_ALLDIFF = """\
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
"""
# The clause log for _UF_ITE_ALLDIFF: Z3 internalizes the distinct after q is
# asserted, so its alldiff clauses mention a where the input has the ite, and
# the last one is the empty clause because (= c a) is already asserted.
_UF_ITE_ALLDIFF_LOG = """\
(declare-fun q () Bool)
(assume q)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun c () U)
(define-const $8 Bool (= c a))
(assume $8)
(declare-fun g (U U) U)
(define-const $9 U (g c a))
(define-const $22 Bool (= $9 a))
(declare-fun alldiff (Bool) Proof)
(define-const $17 Bool (not $22))
(define-const $20 Proof (alldiff $17))
(infer (not $22) $20)
(define-const $24 Bool (= $9 c))
(define-const $23 Bool (not $24))
(define-const $25 Proof (alldiff $23))
(infer (not $24) $25)
(define-const $26 Bool (not $8))
(define-const $27 Proof (alldiff $26))
(infer $27)
(declare-fun rup () Proof)
(infer rup)
"""

# A one-argument xor, which Z3 accepts and reads as its argument. Z3's
# simplifier removes it before logging (the live log assumes (or q p)), so
# this constructed log keeps the literal to exercise the replay's building of
# the application and its two gate clauses, (or (xor p) (not p)) and (or (not
# (xor p)) p), on which the final rup step depends. Public for the Lean
# integration tests.
UNARY_XOR_GATES = "(declare-const p Bool)(declare-const q Bool)(assert (or q (xor p)))(assert (not p))(assert (not q))"
UNARY_XOR_GATES_LOG = """\
(declare-fun q () Bool)
(declare-fun p () Bool)
(define-const $5 Bool (xor p))
(assume q $5)
(assume (not p))
(assume (not q))
(declare-fun rup () Proof)
(infer $5 rup)
(infer rup)
"""

# Inputs whose first assertion folds to false, followed by one-argument
# applications of +, *, and distinct, which Z3's parser keeps. Once an
# assertion is false the clause log prints the later ones unsimplified (an
# empty (assume) and then the raw assertions), so the replay meets (+ t),
# (* t), and (distinct t); until 2026-11-07 it rejected them ("unsupported
# operator in the clause log"), about one in ten unsat inputs of a random
# QF_LIA generator with Boolean structure. Public for the Lean tests.
ONE_ARGUMENT_INPUTS = {
    "lia": """\
(declare-const x Int)
(declare-const y Int)
(declare-const c Bool)
(assert (= c (not c)))
(assert (> (+ (* -2 x)) 2))
(assert (< (+ x y) (* (+ y))))
""",
    "lra": """\
(declare-const x Real)
(declare-const y Real)
(declare-const p Bool)
(declare-const c Bool)
(assert (= c (not c)))
(assert (=> p (<= (- x y) (+ (* x) 1.0))))
""",
    "lira": """\
(declare-const x Real)
(declare-const n Int)
(declare-const c Bool)
(assert (= c (not c)))
(assert (< (* 2 n) (+ x)))
""",
    "uflia": """\
(declare-const x Int)
(declare-fun g (Int) Int)
(declare-const c Bool)
(assert (= c (not c)))
(assert (> (g (+ x)) (* (g x))))
""",
    "arrays": """\
(declare-const a (Array Int Int))
(declare-const x Int)
(declare-const c Bool)
(assert (= c (not c)))
(assert (> (select a (* x)) (+ (select a 0))))
""",
    "uf": """\
(declare-sort U 0)
(declare-const u U)
(declare-const v U)
(declare-const b Bool)
(declare-const c Bool)
(assert (= c (not c)))
(assert (= b (distinct u)))
(assert (or (not b) (= u v)))
""",
}

# Inputs whose first assertion folds to false, followed by an Int div, mod,
# or rem whose divisor is a constant expression. The rewriter would make
# the divisor a numeral; in the assertions Z3 logs unsimplified it is not
# one when the arithmetic solver meets the term, which then states its
# clauses for a division that may be by zero: (= (div t d) (div0 t d)),
# (= (mod t 0) (mod0 t 0)), and the rem axioms of (rem t 0), next to the
# axioms of the division guarded by (= d 0). Until 2026-11-12 the replay
# rejected div0 and mod0 ("unsupported operator in the clause log") and the
# zero divisors: 25 of 244 unsat inputs of a random QF_UFLIA generator with
# such divisors (test_proof_to_lean_uflia.random_instance). Only a log
# short enough to be replayed untrimmed shows it: a trimmed one keeps the
# folded assertion alone. Public for the Lean tests.
_INT_PREFIX = "(declare-const x Int)\n(declare-const y Int)\n(declare-const c Bool)\n(assert (= c (not c)))\n"
ZERO_DIVISION_INPUTS = {
    "div": _INT_PREFIX + "(assert (= (div x (- 3)) y))\n",
    "mod": _INT_PREFIX + "(assert (= (mod x (- 3)) y))\n",
    "rem": _INT_PREFIX + "(assert (= (rem x (- 3)) y))\n",
    "numerals": _INT_PREFIX + "(assert (= (+ (div 7 (- 2)) (rem 7 (- 2))) y))\n",
    "zero_dividend": _INT_PREFIX + "(assert (= (div 0 (- 2)) y))\n",
    # Accepted without set-logic only (Z3 takes the divisor for a term under QF_LIA).
    "sum_divisor": _INT_PREFIX + "(assert (= (mod x (+ 1 2)) y))\n",
    "applications": ("(declare-fun f (Int) Int)\n(declare-fun p (Int) Bool)\n" + _INT_PREFIX
                     + "(assert (p (f (div (f x) (- 2)))))\n"),
    "abs": "(declare-fun f (Int) Int)\n" + _INT_PREFIX + "(assert (= (abs (div y (- 5))) (f y)))\n",
}
# The same with a binary function the input declares under the name of one
# of Z3's functions for a division by zero, over other argument sorts (Z3
# rejects the declaration over two arithmetic sorts, those of its own). The
# log prints the input's applications and the solver's by the same bare
# name; the sorts of the arguments tell them apart, and only the solver's
# clauses are left out. Each entry is (source, name, argument sorts).
_SORT_PREFIX = "(declare-sort U 0)\n(declare-const a U)\n"
ZERO_DIVISION_NAMESAKE_INPUTS = {
    "div0_sort": (_SORT_PREFIX + "(declare-fun div0 (U U) U)\n" + _INT_PREFIX
                  + "(assert (= (div0 a a) a))\n(assert (= (div x (- 3)) y))\n", "div0", ["U", "U"]),
    "mod0_predicate": (_SORT_PREFIX + "(declare-fun mod0 (U U) Bool)\n" + _INT_PREFIX
                       + "(assert (mod0 a a))\n(assert (= (mod x (- 3)) y))\n", "mod0", ["U", "U"]),
    "div0_mixed": (_SORT_PREFIX + "(declare-fun div0 (Int U) Int)\n" + _INT_PREFIX
                   + "(assert (= (div0 x a) (div x (- 3))))\n", "div0", ["Int", "U"]),
}
# The same after a false assertion for ites whose condition is a constant
# under its negations: Z3 logs the one gate that is not trivially true with
# its guard, the negation of a constant, stated as false: (tseitin false (=
# (ite true a b) a)). The reconstructor took the clause for an invalid
# def-axiom when the constant was true (the guard false is the condition of
# an (ite false a b) itself, which proved).
DECIDED_ITE_INPUTS = {
    "true": ("(declare-fun f (Int) Int)\n" + _INT_PREFIX + "(assert (= (f (ite true 0 1)) x))\n", True),
    "true_flipped": (_INT_PREFIX + "(assert (< (ite true x y) (ite false y x)))\n", True),
    "not_true": (_INT_PREFIX + "(assert (< (ite (not true) x y) x))\n", True),
    "real": ("(declare-const u Real)\n(declare-const v Real)\n(declare-fun g (Real) Real)\n(declare-const c Bool)\n"
             "(assert (= c (not c)))\n(assert (< (g (ite true u v)) (ite false 1.0 v)))\n", True),
    "sort": ("(declare-sort U 0)\n(declare-const a U)\n(declare-const b U)\n(declare-fun p (U) Bool)\n"
             "(declare-const c Bool)\n(assert (= c (not c)))\n(assert (p (ite true a b)))\n", True),
    # Proved before: the guard of an (ite false a b) is its condition, and
    # equal branches are split on the condition.
    "false": (_INT_PREFIX + "(assert (< (ite false x y) x))\n", False),
    "same_branches": (_INT_PREFIX + "(assert (< (ite true x x) y))\n", False),
}

# The log of ZERO_DIVISION_INPUTS["div"], as written on 2026-11-12.
_ZERO_DIVISION_LOG = """\
(assume (not false))
(assume)
(declare-fun x () Int)
(define-const $10 Int (- 3))
(define-const $18 Int (div0 x $10))
(define-const $11 Int (div x $10))
(define-const $20 Bool (= $11 $18))
(declare-fun arith (Bool) Proof)
(define-const $19 Bool (not $20))
(define-const $21 Proof (arith $19))
(infer $20 $21)
(define-const $24 Int (mod0 x 0))
(define-const $23 Int (mod x 0))
(define-const $26 Bool (= $23 $24))
(define-const $25 Bool (not $26))
(define-const $27 Proof (arith $25))
(infer $26 $27)
(define-const $33 Bool (>= $10 0))
(define-const $34 Int (- $10))
(define-const $35 Int (ite $33 $10 $34))
(define-const $40 Bool (= $35 $10))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $39 Bool (not $33))
(define-const $42 Proof (tseitin $39 $40))
(infer (not $33) $40 $42)
(define-const $41 Bool (= $35 $34))
(define-const $43 Proof (tseitin $33 $41))
(infer $33 $41 $43)
(define-const $22 Int (mod x $10))
(define-const $28 Int (* $10 $11))
(define-const $29 Int (+ $28 $22))
(define-const $31 Bool (= $29 x))
(define-const $36 Bool (= $10 0))
(declare-fun arith (Bool Bool) Proof)
(define-const $45 Bool (not $31))
(define-const $44 Bool (not $36))
(define-const $46 Proof (arith $44 $45))
(infer $31 $36 $46)
(define-const $30 Bool (>= $22 0))
(define-const $47 Bool (not $30))
(define-const $48 Proof (arith $44 $47))
(infer $30 $36 $48)
(define-const $37 Int (- $22 $35))
(define-const $38 Bool (<= $37 (- 1)))
(define-const $49 Bool (not $38))
(define-const $50 Proof (arith $44 $49))
(infer $36 $38 $50)
(define-const $51 Bool (<= $28 x))
(define-const $53 Bool (not $51))
(define-const $54 Proof (arith $44 $53))
(infer $36 $51 $54)
(declare-fun y () Int)
(define-const $13 Bool (= $11 y))
(assume $13)
(declare-fun rup () Proof)
(infer rup)
"""

# A constructed log: two clauses over div0 whose resolvent, (>= x 0), is
# then inferred by rup and refutes the assertion. Without them it is not
# derivable.
_ZERO_DIVISION_RESOLVENT = "(declare-const x Int)(assert (not (>= x 0)))"
_ZERO_DIVISION_RESOLVENT_LOG = """\
(declare-fun x () Int)
(define-const $3 Bool (>= x 0))
(assume (not $3))
(define-const $1 Int (div0 x 2))
(define-const $2 Bool (= x $1))
(declare-fun arith (Bool Bool) Proof)
(define-const $4 Bool (not $2))
(define-const $5 Bool (not $3))
(define-const $6 Proof (arith $4 $5))
(infer $2 $3 $6)
(define-const $7 Proof (arith $2 $5))
(infer (not $2) $3 $7)
(declare-fun rup () Proof)
(infer $3 rup)
(infer rup)
"""

# A distinct below the root: Z3 relates it to the disjunction of its pairwise
# equalities by two alldiff gate clauses, (or d some_eq) and (or (not d) (not
# some_eq)), next to the tseitin clauses of the disjunction. d is unused.
_UF_DISTINCT_GATES = (
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)"
    "(declare-const p Bool)(assert (or p (distinct a b c)))(assert (or (not p) (distinct a b c)))"
    "(assert (= a c))")
_UF_DISTINCT_GATES_LOG = """\
(declare-sort U 0)
(declare-fun b () U)
(declare-fun a () U)
(define-const $15 Bool (= a b))
(declare-fun c () U)
(define-const $16 Bool (= b c))
(define-const $13 Bool (= a c))
(define-const $14 Bool (or $15 $13 $16))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $17 Bool (not $15))
(define-const $18 Proof (tseitin $17 $14))
(infer (not $15) $14 $18)
(define-const $19 Bool (not $13))
(define-const $20 Proof (tseitin $19 $14))
(infer (not $13) $14 $20)
(define-const $21 Bool (not $16))
(define-const $22 Proof (tseitin $21 $14))
(infer (not $16) $14 $22)
(declare-fun tseitin (Bool Bool Bool Bool) Proof)
(define-const $23 Bool (not $14))
(define-const $24 Proof (tseitin $15 $13 $16 $23))
(infer $15 $13 $16 (not $14) $24)
(define-const $9 Bool (distinct a b c))
(declare-fun alldiff (Bool Bool) Proof)
(define-const $25 Bool (not $9))
(define-const $26 Proof (alldiff $25 $23))
(infer (not $9) (not $14) $26)
(define-const $27 Proof (alldiff $9 $14))
(infer $9 $14 $27)
(declare-fun p () Bool)
(assume p $9)
(assume (not p) $9)
(assume $13)
(declare-fun rup () Proof)
(infer $14 rup)
(infer (not $9) rup)
(infer p rup)
(infer rup)
"""

_UF_BOOL_ARGS = """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun f (Bool) U)
(declare-const q Bool)
(declare-const r Bool)
(declare-const s Bool)
(assert q)
(assert (= (f q) a))
(assert (or s r))
(assert (or (not s) r))
(assert (not (= (f r) a)))
(check-sat)
"""
# The clause log for _UF_BOOL_ARGS: with q asserted, Z3 internalizes (f q) as
# (f true) and assumes the true literal itself; r is decided during search and
# the euf hint lists it as a premise of the congruence (f r) = (f true).
_UF_BOOL_ARGS_LOG = """\
(declare-fun q () Bool)
(assume q)
(assume true)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun f (Bool) U)
(define-const $18 U (f true))
(define-const $19 Bool (= $18 a))
(assume $19)
(declare-fun s () Bool)
(declare-fun r () Bool)
(assume s r)
(assume (not s) r)
(define-const $14 U (f r))
(define-const $15 Bool (= $14 a))
(assume (not $15))
(declare-fun rup () Proof)
(infer r rup)
(declare-fun euf (Bool Bool Bool Proof Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $23 Bool (= $19 $15))
(define-const $24 Proof (cc $23))
(define-const $21 Bool (= $14 $18))
(define-const $22 Proof (cc $21))
(define-const $16 Bool (not $15))
(define-const $25 Proof (euf $19 $16 r $22 $24))
(infer (not $19) $15 (not r) $25)
(infer rup)
"""

_UF_NEGATIVE_UNIT = """\
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun p (U) Bool)
(declare-const s Bool)
(assert (or s (p a)))
(assert (not s))
(assert (= a b))
(assert (not (p b)))
(check-sat)
"""
# The clause log for _UF_NEGATIVE_UNIT: the negated unit makes the sat core
# log its internal true literal, a Boolean variable without an expression,
# as the fresh constant k!0; the clause assuming it is used by nothing. The
# input carries no set-logic line: with (set-logic QF_UF) the same
# assertions are logged without the phantom.
_UF_NEGATIVE_UNIT_LOG = """\
(declare-sort U 0)
(declare-fun p (U) Bool)
(declare-fun a () U)
(define-const $7 Bool (p a))
(assume $7)
(declare-fun k!0 () Bool)
(assume k!0)
(declare-fun b () U)
(define-const $11 Bool (= a b))
(assume $11)
(define-const $12 Bool (p b))
(assume (not $12))
(declare-fun euf (Bool Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $16 Bool (= $12 $7))
(define-const $17 Proof (cc $16))
(define-const $13 Bool (not $12))
(define-const $18 Proof (euf $13 $7 $11 $17))
(infer $12 (not $7) (not $11) $18)
(declare-fun rup () Proof)
(infer rup)
"""


# The Int twin of _UFLRA, plus a gcd conflict through an application: two
# congruences and Farkas steps over Int-valued applications as opaque atoms.
_UFLIA = """\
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
"""


def wide_distinct_source(count, sort, negated=False):
    """An unsatisfiable input around a distinct of count constants of sort U or Int.

    Positive: the distinct, plus constraints that contradict a few of its
    pairs (two U constants related through f, or four Int constants in
    [0, 2]), so the proof uses a few pairs of many. Negated: (not (distinct
    ...)) under a strict order (Int) or distinct images under f (U), so
    every pair is refuted.
    """
    names = ["c%d" % index for index in range(count)]
    head = ("(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun f (U) U)\n" if sort == "U"
            else "(set-logic QF_LIA)\n")
    lines = [head] + ["(declare-const %s %s)\n" % (name, sort) for name in names]
    if negated:
        lines.append("(assert (not (distinct %s)))\n" % " ".join(names))
        if sort == "U":
            lines.append("(assert (distinct %s))\n" % " ".join("(f %s)" % name for name in names))
        else:
            lines.extend("(assert (< %s %s))\n" % pair for pair in zip(names, names[1:]))
    else:
        lines.append("(assert (distinct %s))\n" % " ".join(names))
        if sort == "U":
            lines.append("(assert (= (f c3) c7))\n(assert (= (f c5) c7))\n(assert (= c3 (f c5)))\n"
                         "(assert (= c5 (f c3)))\n")
        else:
            lines.extend("(assert (and (<= 0 %s) (<= %s 2)))\n" % (name, name) for name in names[:4])
    return "".join(lines) + "(check-sat)\n"


def reordered_distinct_source(count, sort):
    """(distinct c0 ... cn-1) and (not (distinct cn-1 ... c0)) over constants of sort U, Int, or Real.

    Z3's rewriter sorts a distinct's arguments, so the two assertions
    simplify to false before the log, and the exporter ties them by one cnf
    lemma (not (distinct c0 ...)) or (not (not (distinct cn-1 ...))).
    """
    names = ["c%d" % index for index in range(count)]
    head = {"U": "(set-logic QF_UF)\n(declare-sort U 0)\n", "Int": "(set-logic QF_LIA)\n",
            "Real": "(set-logic QF_LRA)\n"}[sort]
    lines = [head] + ["(declare-const %s %s)\n" % (name, sort) for name in names]
    lines.append("(assert (distinct %s))\n" % " ".join(names))
    lines.append("(assert (not (distinct %s)))\n" % " ".join(reversed(names)))
    return "".join(lines) + "(check-sat)\n"


# A Gomory cut: rationally feasible, integer infeasible, refuted by one cut
# hint over the four bounds. The log is the sat.smt core's output verbatim.
_LIA = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ (* 2 x) (* 2 y)) 3))
(assert (>= (+ (* 2 x) (* 2 y)) 1))
(assert (>= (- (* 4 x) (* 2 y)) 1))
(assert (<= (- (* 4 x) (* 2 y)) 3))
(check-sat)
"""

# A lattice conflict: eliminating x from the last two equalities leaves
# 2 (z - w + 3 y) = -17, no integer point on a rationally feasible region.
# theory_lra's own Farkas check fails on it, so the legacy core labels the
# conflict (_ th-lemma arith unsupported) instead of farkas with coefficients.
# The same text is LIA_INPUTS["lia_lattice_conflict"] in
# test_proof_to_lean_lia.py (which imports from this module, so the input is
# repeated here rather than imported); keep the two in step.
_LIA_LATTICE = """\
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const w Int)
(assert (= (+ y z) 3))
(assert (= (+ (* 3 x) (* 2 z)) (- (* 2 w) 5)))
(assert (= (* 2 y) (- x 4)))
(check-sat)
"""

_LIA_LOG = """\
(declare-fun y () Int)
(declare-fun x () Int)
(define-const $9 Int (* 2 y))
(define-const $7 Int (* 2 x))
(define-const $10 Int (+ $7 $9))
(define-const $12 Bool (<= $10 3))
(assume $12)
(define-const $14 Bool (>= $10 1))
(assume $14)
(define-const $24 Int (* (- 2) y))
(define-const $16 Int (* 4 x))
(define-const $25 Int (+ $16 $24))
(define-const $26 Bool (>= $25 1))
(assume $26)
(define-const $27 Bool (<= $25 3))
(assume $27)
(declare-fun cut (Int Bool Int Bool Int Bool Int Bool) Proof)
(define-const $31 Proof (cut 1 $12 1 $14 1 $26 1 $27))
(infer (not $12) (not $14) (not $26) (not $27) $31)
(declare-fun rup () Proof)
(infer rup)
"""


# Integer div and mod by a numeral: the sat.smt arithmetic solver adds their
# defining clauses itself (3 (div x 3) + (mod x 3) = x, 0 <= mod x 3 <= 2)
# under the hint arith, whose argument is the negated clause literal; the
# euf step carries a comm annotation.
_LIA_DIV = """\
(declare-const x Int)
(assert (not (= x (+ (* 3 (div x 3)) (mod x 3)))))
(check-sat)
"""

_LIA_DIV_LOG = """\
(declare-fun x () Int)
(define-const $9 Int (mod x 3))
(define-const $7 Int (div x 3))
(define-const $8 Int (* 3 $7))
(define-const $10 Int (+ $8 $9))
(define-const $17 Bool (= $10 x))
(declare-fun arith (Bool) Proof)
(define-const $20 Bool (not $17))
(define-const $21 Proof (arith $20))
(infer $17 $21)
(define-const $18 Bool (>= $9 0))
(define-const $22 Bool (not $18))
(define-const $23 Proof (arith $22))
(infer $18 $23)
(define-const $24 Bool (<= $9 2))
(define-const $25 Bool (not $24))
(define-const $26 Proof (arith $25))
(infer $24 $26)
(define-const $11 Bool (= x $10))
(assume (not $11))
(declare-fun euf (Bool Bool Proof) Proof)
(declare-fun comm (Bool) Proof)
(define-const $27 Bool (= $11 $17))
(define-const $28 Proof (comm $27))
(define-const $12 Bool (not $11))
(define-const $29 Proof (euf $12 $17 $28))
(infer (not $17) $11 $29)
(declare-fun rup () Proof)
(infer $11 rup)
(infer rup)
"""


# A Real division by a numeral inside a ground atom, next to a conflict at
# level zero: the sat.smt arithmetic solver logs its axiom q = 0 or
# q * (p / q) = p for the quotient (/ 1.0 2.0) under the hint arith, with the
# first literal as the constant true (the negation of the false disequality
# (= 2.0 0.0), elided from the clause) and the second as the negated equality.
_LRA_DIV = """\
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (< x x))
(assert (or (< y z) (< (/ 1.0 2.0) 3.0)))
(check-sat)
"""

_LRA_DIV_LOG = """\
(assume (not false))
(assume)
(define-const $12 Real (/ 1.0 2.0))
(define-const $23 Real (* 2.0 $12))
(define-const $25 Bool (= $23 1.0))
(declare-fun arith (Bool Bool) Proof)
(define-const $24 Bool (not $25))
(define-const $26 Proof (arith true $24))
(infer $25 $26)
(declare-fun z () Real)
(declare-fun y () Real)
(define-const $9 Bool (< y z))
(define-const $14 Bool (< $12 3.0))
(assume $9 $14)
(declare-fun rup () Proof)
(infer rup)
"""


class TestFragmentClassification(unittest.TestCase):
    def classify(self, source):
        assertions, fragment = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
        return fragment

    def test_propositional_and_linear_real_inputs_are_classified(self):
        self.assertEqual(self.classify(_CONTRADICTION), "propositional")
        self.assertEqual(self.classify(_LRA), "qf_lra")
        mixed = "(declare-const p Bool)(declare-const x Real)(assert (or p (< (/ x 2.0) (- 1.5))))"
        self.assertEqual(self.classify(mixed), "qf_lra")
        # A Real ite with linear branches is a linear term; the condition may be any formula.
        ite = ("(declare-const p Bool)(declare-const x Real)"
               "(assert (> (* 2.0 (ite (and p (< x 1.0)) x (ite p 1.0 (- x)))) 2.0))")
        self.assertEqual(self.classify(ite), "qf_lra")
        # SMT-LIB defines abs on Int only; Z3 accepts it over Real, as the
        # same ite, of any linear term, nested, and next to functions.
        for source, fragment in [
            ("(declare-const x Real)(assert (< (abs x) 0.0))", "qf_lra"),
            ("(declare-const x Real)(declare-const y Real)(declare-const p Bool)"
             "(assert (> (abs (- (* 2.0 x) (ite p y (abs y)))) (/ (abs (abs x)) 3.0)))", "qf_lra"),
            ("(declare-fun f (Real) Real)(declare-const x Real)(assert (< (abs (f x)) (f (abs x))))", "qf_uflra"),
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), fragment)

    def test_integer_numerals_coerced_to_real_read_as_under_qf_lra(self):
        # Without a logic, or under ALL, Z3 reads an integer numeral where a
        # Real is expected as an Int term under to_real, around the largest
        # Int subterm ((to_real (- 5 1 (* 2 (- 1))))); the snapshot replaces
        # each by the Real term QF_LRA reads, structure kept.
        for source, logic, fragment in [
            ("(declare-const x Real)(declare-const y Real)"
             "(assert (<= (* 2 x) 1))(assert (> (+ x y) (/ 1 3)))(assert (< y (- 2)))", "QF_LRA", "qf_lra"),
            ("(declare-const x Real)(declare-const y Real)(declare-const p Bool)"
             "(assert (= y (ite (> x 1) 1 (ite p x (- 5 1 (* 2 (- 1)))))))"
             "(assert (distinct x 1 (+ 1 2)))", "QF_LRA", "qf_lra"),
            ("(set-logic ALL)(declare-fun f (Real) Real)(declare-const x Real)"
             "(assert (= (f 1) 3))(assert (< (f x) (- x 2)))", "QF_UFLRA", "qf_uflra"),
            # (abs 3) in a Real position is (to_real (abs 3)): QF_LRA reads the
            # Real abs of 3.0.
            ("(declare-const x Real)(assert (< (abs (- x 1)) (* 2 (abs (- 1 3)))))(assert (> x (abs 3)))",
             "QF_LRA", "qf_lra"),
        ]:
            with self.subTest(source=source):
                context = z3.Context()
                assertions, classified = proof_certificate.parse_assertions(source, context, integer=True)
                self.assertEqual(classified, fragment)
                expected = z3.parse_smt2_string("(set-logic %s)" % logic + source.replace("(set-logic ALL)", ""),
                                                ctx=context)
                self.assertEqual([assertion.sexpr() for assertion in assertions],
                                 [assertion.sexpr() for assertion in expected])
                self.assertNotIn("to_real", " ".join(assertion.sexpr() for assertion in assertions))
        # An explicit to_real of numerals is read the same way under any logic.
        assertions, classified = proof_certificate.parse_assertions(
            "(set-logic QF_LIRA)(declare-const x Real)(assert (> x (to_real (+ 2 1))))(assert (< x 1.0))",
            z3.Context(), integer=True)
        self.assertEqual(classified, "qf_lra")
        self.assertEqual([assertion.sexpr() for assertion in assertions], ["(> x (+ 2.0 1.0))", "(< x 1.0)"])
        # to_real of an Int variable, of div, or of an Int ite relates the
        # sorts: qf_lira, the z3 executable keeps (to_real (ite p 1 2)) over
        # an Int ite in its log. Next to an uninterpreted function it is
        # qf_uflira.
        for source in [
            "(declare-const x Real)(declare-const p Bool)(assert (= x (ite p 1 2)))",
            "(declare-const x Real)(declare-const i Int)(assert (= x (+ i 1)))",
            "(declare-const x Real)(assert (= x (div 7 2)))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_lira")
        self.assertEqual(self.classify("(declare-fun g (Real) Int)(declare-const x Real)(assert (= x (g 1)))"),
                         "qf_uflira")

    def test_linear_integer_inputs_are_classified(self):
        self.assertEqual(self.classify("(declare-const x Int)(assert (> x 1))"), "qf_lia")
        self.assertEqual(self.classify(_LIA), "qf_lia")
        # Scaling, negation, nested sums, a Boolean condition, an Int ite, and
        # distinct over Int all stay in the fragment; a numeral comparison too.
        shapes = ("(declare-const x Int)(declare-const y Int)(declare-const p Bool)"
                  "(assert (or p (< (- (* 2 x) (- y)) 1)))"
                  "(assert (= (ite (and p (< x 1)) x (ite p 1 (- x))) (+ y 2)))"
                  "(assert (distinct x y 3))(assert (<= 1 2))")
        self.assertEqual(self.classify(shapes), "qf_lia")
        # An unused Real declaration does not mix the sorts.
        self.assertEqual(self.classify("(declare-const r Real)(declare-const x Int)(assert (> x 1))"), "qf_lia")
        # Integer div and mod by a nonzero numeral (negative too, and written
        # as a negated numeral), of any linear term, variable-free as well,
        # and abs are opaque atoms of the linear forms, and so is Z3's rem.
        division = ("(declare-const x Int)(declare-const y Int)"
                    "(assert (= y (div x 3)))(assert (> (mod (+ x y) (- 2)) 0))(assert (< (div (* 2 x) -4) y))"
                    "(assert (= (mod (abs (- x y)) 7) (div 7 2)))(assert (> (* 2 (div (ite (> x 0) x y) 3)) 1))"
                    "(assert (< (rem (+ x y) -3) (rem x 5)))")
        self.assertEqual(self.classify(division), "qf_lia")
        self.assertEqual(self.classify(_LIA_DIV), "qf_lia")

    def test_integer_arithmetic_with_uninterpreted_symbols_is_qf_uflia(self):
        # Uninterpreted sorts or functions together with linear integer
        # arithmetic are QF_UFLIA, the Int twin of QF_UFLRA: functions and
        # predicates may take and return Int, a function whose signature
        # mentions Int makes the input arithmetic even without any Int atom,
        # and a Bool-only predicate over Int atoms belongs here too.
        declarations = "(declare-sort U 0)(declare-fun a () U)"
        for source in [
            "(declare-fun f (Int) Int)(declare-const x Int)(assert (> (f x) 1))",
            declarations + "(declare-const x Int)(assert (and (= a a) (> x 1)))",
            "(declare-fun p (Bool) Bool)(declare-const x Int)(assert (and (p true) (> x 1)))",
            "(declare-fun r (Bool) Bool)(declare-const x Int)(assert (r (> x 1)))",
            declarations + "(declare-fun h (U) Int)(assert (= (h a) (h a)))",
            declarations + "(declare-fun h (Int) U)(declare-fun q (Int) Bool)(assert (and (= (h 1) a) (q 2)))",
            declarations + "(declare-fun r (Bool Int) Bool)(assert (r true 1))",
            "(declare-fun f (Int Int) Int)(declare-const x Int)(declare-const p Bool)"
            "(assert (> (f (ite p x (- x)) (* 2 x)) (f 1 (+ x 1))))",
            declarations + "(declare-fun h (Int) U)(declare-const p Bool)(assert (= (ite p (h 1) a) a))",
            "(declare-fun h (Bool) Int)(declare-const p Bool)(assert (distinct (h p) (h (not p)) 3))",
            "(declare-fun f (Int) Int)(declare-const x Int)(assert (> (f (div x 2)) (mod (f x) 3)))",
            "(declare-fun f (Int) Int)(declare-const x Int)(assert (> (f (rem x 2)) (rem (f x) (- 3))))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_uflia")
        self.assertEqual(self.classify(_UFLIA), "qf_uflia")

    def test_int_and_real_atoms_side_by_side_are_qf_lira(self):
        # Int and Real variables without a conversion between them: every
        # atom is over one sort, each sort has its own valuation in Lean.
        for source in [
            "(declare-const x Int)(declare-const y Real)(assert (and (> x 1) (> y 1.0)))",
            "(declare-const x Int)(declare-const y Real)(declare-const p Bool)"
            "(assert (or p (= (mod (+ x 1) 3) (ite p 1 2))))(assert (=> p (< (abs y) (/ y 3.0))))",
            # An integer numeral where a Real is expected is still a Real numeral.
            "(declare-const x Int)(declare-const y Real)(assert (or (> x 1) (> y (+ 1 2))))",
            # to_real, explicit or coerced, of Int variables, sums, and abs.
            "(declare-const x Int)(declare-const y Real)(assert (> (+ x 0.5) y))",
            "(declare-const x Int)(declare-const y Real)(assert (> (to_real x) y))",
            "(declare-const x Real)(declare-const n Int)(assert (< x (abs n)))",
            # to_int (the floor) and is_int out of Real, by themselves and
            # under to_real.
            "(declare-const x Int)(declare-const y Real)(assert (= x (to_int y)))",
            "(declare-const x Int)(declare-const y Real)(assert (and (> x 1) (is_int y)))",
            "(declare-const y Real)(assert (not (is_int (+ y 0.5))))",
            "(declare-const x Int)(declare-const y Real)(assert (> (to_real x) (to_int y)))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_lira")
        mixed = "(declare-const x Int)(declare-const y Real)(assert (and (> x 1) (> y 1.0)))"
        for parse in (proof_certificate.parse_assertions, proof_certificate.parse_legacy_assertions):
            with self.subTest(parse=parse.__name__):
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            r"\(qf_lira\).*accept the fragment explicitly"):
                    parse(mixed, z3.Context())

    def test_both_arithmetic_sorts_with_uninterpreted_symbols_are_qf_uflira(self):
        # Both sorts next to uninterpreted symbols, through a conversion, a
        # signature over both sorts, or neither.
        for source in [
            "(declare-fun f (Int) Int)(declare-const x Int)(declare-const y Real)(assert (and (> (f x) 1) (> y 1.0)))",
            "(declare-fun f (Int) Int)(declare-const y Real)(assert (> (f (to_int y)) 1))",
            "(declare-fun p (Real) Bool)(declare-const y Real)(assert (and (p y) (is_int y)))",
            "(declare-fun f (Int) Real)(declare-const x Int)(assert (> (f x) 1.0))",
            # Z3's parser coerces a Real argument of an Int-domain function with to_int.
            "(declare-fun f (Int) Real)(declare-const x Real)(assert (> (f x) 1.0))",
            "(declare-fun f (Real) Int)(declare-const x Real)(assert (> (f x) 1))",
            "(declare-sort U 0)(declare-fun p (Int Real U) Bool)(declare-const u U)(assert (p 1 1.0 u))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_uflira")
        source = "(declare-fun f (Int) Real)(declare-const x Int)(assert (> (f x) 1.0))"
        for parse in (proof_certificate.parse_assertions, proof_certificate.parse_legacy_assertions):
            with self.subTest(parse=parse.__name__):
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            r"\(qf_uflira\).*accept the fragment explicitly"):
                    parse(source, z3.Context())

    def test_products_of_int_terms_are_classified(self):
        # A product of nonconstant Int terms is an atom of the linear forms
        # in every integer fragment (see test_proof_to_lean_nonlinear.py).
        for source, fragment in [
            ("(declare-const x Int)(declare-const y Int)(assert (> (* x y) 1))", "qf_lia"),
            ("(declare-const x Int)(assert (> (* x (ite (> x 0) x 1) (abs x)) 1))", "qf_lia"),
            ("(declare-const x Real)(declare-const n Int)(assert (< x (to_real (* n n))))", "qf_lira"),
            ("(declare-const y Real)(declare-const n Int)(assert (> (* n (to_int y)) 1))", "qf_lira"),
            ("(declare-fun f (Int) Int)(declare-const x Int)(assert (> (* x (f x)) (f (* x x))))", "qf_uflia"),
            ("(declare-const a (Array Int Int))(declare-const i Int)(assert (> (select a (* i i)) (* i 2)))",
             "qf_uflia"),
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), fragment)

    def test_nonlinear_integer_and_other_inputs_are_rejected(self):
        nonlinear = "^nonlinear multiplication is supported over Int only: a product of Real terms is not certified$"
        for source, message in [
            # Real is Rat in Lean, which is faithful for linear constraints only.
            ("(declare-const x Real)(assert (> (* x x) 1.0))", nonlinear),
            ("(declare-const x Real)(declare-const y Real)(assert (> (/ x y) 1.0))", "division"),
            ("(declare-const y Real)(assert (> (to_int (* y y)) 1))", nonlinear),
            ("(declare-const x Real)(declare-const y Real)(assert (< (abs (* x y)) 1.0))", nonlinear),
            ("(declare-fun f (Real) Real)(declare-const x Real)(assert (> (* x (f x)) 1.0))", nonlinear),
            ("(declare-const p Bool)(declare-const x Real)(assert (> (* x (ite p x 1.0)) 2.0))", nonlinear),
            ("(declare-const x Real)(declare-const n Int)(assert (> (* x (to_real n)) 1.0))", nonlinear),
            ("(declare-const m Int)(declare-const n Int)(assert (> (* (to_real m) (to_real n)) 1.0))", nonlinear),
            ("(declare-const x Real)(declare-const y Real)(assert (> (/ x (* x y)) 1.0))", "division"),
            ("(declare-const x Real)(assert (> (^ x 2.0) 1.0))", r"unsupported arithmetic operator: \^"),
            # A power stays out over Int too (Z3 names the Int one **).
            ("(declare-const x Int)(assert (> (^ x 2) 1))", r"unsupported arithmetic operator: \*\*"),
            # Integer div and mod by zero are uninterpreted in SMT-LIB and
            # total in Lean, by a term nonlinear; so is Z3's rem.
            ("(declare-const x Int)(assert (> (div x 0) 1))", "integer div is supported only by a nonzero constant"),
            ("(declare-const x Int)(assert (> (mod x (- 1 1)) 1))", "integer mod is supported only by a nonzero constant"),
            ("(declare-const x Int)(declare-const y Int)(assert (> (div x y) 1))",
             "integer div is supported only by a nonzero constant"),
            ("(declare-fun f (Int) Int)(declare-const x Int)(assert (> (mod x (f 2)) 1))",
             "integer mod is supported only by a nonzero constant"),
            ("(declare-const x Int)(assert (> (rem x 0) 1))", "integer rem is supported only by a nonzero constant"),
            ("(declare-const x Int)(declare-const y Int)(assert (> (rem x y) 1))",
             "integer rem is supported only by a nonzero constant"),
            ("(declare-const x Int)(declare-const y Int)(assert (> (mod x (* y y)) 1))",
             "integer mod is supported only by a nonzero constant"),
            ("(declare-fun f (Real) Real)(declare-const x Real)(assert (> (/ 1.0 (f x)) 1.0))", "division"),
            ("(declare-const p Bool)(declare-const x Real)(assert (> (/ 1.0 (ite p x 1.0)) 2.0))", "division"),
        ]:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.classify(source)

    def test_uninterpreted_function_inputs_are_classified(self):
        self.assertEqual(self.classify(_UF), "qf_uf")
        # (declare-sort U) without an arity, chained equality, and distinct over the sort.
        chained = ("(declare-sort U)(declare-fun b (U U) U)(declare-fun c () U)(declare-fun d () U)"
                   "(declare-fun e () U)(assert (= e d (b e c)))(assert (distinct e (b d c)))")
        self.assertEqual(self.classify(chained), "qf_uf")
        # A declared sort that no assertion uses does not change the fragment.
        self.assertEqual(self.classify("(declare-sort U 0)(declare-const p Bool)(assert p)"), "propositional")
        # An ite over the sort, nested and under any supported condition, stays in the fragment;
        # an ite is also enough to use the sort.
        ite = ("(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)(declare-fun p (U) Bool)"
               "(declare-const q Bool)(assert (not (= (ite (and q (p a)) (f a) (ite (= a (f a)) a (f (f a)))) a)))")
        self.assertEqual(self.classify(ite), "qf_uf")
        self.assertEqual(self.classify("(declare-sort U 0)(declare-fun a () U)(declare-const q Bool)"
                                       "(assert (not (= (ite q a a) a)))"), "qf_uf")
        # Several uninterpreted sorts, with functions between them, predicates
        # over several of them, and ite over each, are one fragment.
        declarations = "(declare-sort U 0)(declare-sort V 0)(declare-fun a () U)(declare-fun v () V)"
        for source in [
            declarations + "(assert (and (= a a) (= v v)))",
            declarations + "(declare-fun h (U) V)(assert (= (h a) v))",
            declarations + "(declare-fun h (V U) U)(declare-fun r (U V) Bool)(assert (and (= (h v a) a) (r a v)))",
            declarations + "(declare-const p Bool)(assert (and (= a a) (= (ite p v v) v)))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_uf")
        # Functions and predicates may take Bool arguments, including formulas;
        # predicates over Bool alone are the fragment without a sort.
        for source in [
            declarations + "(declare-fun h (Bool) U)(assert (= (h true) a))",
            declarations + "(declare-fun h (U Bool) V)(declare-fun r (Bool) Bool)"
                           "(assert (= (h a (r (= v v))) v))",
            declarations + "(declare-fun r (Bool Bool) Bool)(declare-const p Bool)(assert (and (= a a) (r p (not p))))",
            "(declare-fun r (Bool) Bool)(declare-const p Bool)(assert (r p))",
            "(declare-sort U 0)(declare-fun r (Bool Bool) Bool)(declare-const p Bool)(assert (r p p))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_uf")
        # Uninterpreted sorts or functions together with linear real arithmetic
        # are QF_UFLRA: functions and predicates may take and return Real, and
        # a function whose signature mentions Real makes the input arithmetic
        # even without any Real atom.
        for source in [
            declarations + "(declare-const x Real)(assert (and (= a a) (> x 1.0)))",
            "(declare-fun r (Bool) Bool)(declare-const x Real)(assert (r (> x 1.0)))",
            declarations + "(declare-fun h (U) V)(declare-const x Real)(assert (and (= (h a) v) (> x 1.0)))",
            declarations + "(declare-fun h (U) Real)(assert (> (h a) 1.0))",
            declarations + "(declare-fun r (Bool Real) Bool)(assert (r true 1.0))",
            declarations + "(declare-fun q (Real) Bool)(assert (q 1.0))",
            "(declare-fun f (Real) Real)(declare-const x Real)(assert (> (f (f x)) (+ (f x) 1.0)))",
            "(declare-fun f (Real Real) Real)(declare-fun q (Real) Bool)(assert (q (f 1.0 2.0)))",
            declarations + "(declare-fun h (Real) U)(declare-const p Bool)(assert (= (ite p (h 1.0) a) a))",
            "(declare-fun h (Bool) Real)(declare-const p Bool)(assert (= (h p) (h (not p))))",
        ]:
            with self.subTest(source=source):
                self.assertEqual(self.classify(source), "qf_uflra")
        self.assertEqual(self.classify(
            declarations + "(declare-fun h (U) Int)(declare-const x Real)(assert (and (= (h a) (h a)) (> x 1.0)))"),
            "qf_uflira")
        for source, message in [
            ("(declare-fun f (Real) Real)(declare-const x Real)(assert (> (* (f x) (f x)) 1.0))", "nonlinear"),
            ("(declare-sort W 1)(declare-fun w () (W Bool))(assert (= w w))", "arity 0"),
            # Z3 accepts one name declared with several signatures and tells the
            # declarations apart by sort; the certificate binds symbols by name.
            (declarations + "(declare-fun a () V)(declare-fun h (U) V)(assert (= (h (as a U)) (as a V)))",
             "several signatures: a"),
            (declarations + "(declare-fun r (U) Bool)(declare-fun r (V) Bool)(assert (and (r a) (r v)))",
             "several signatures: r"),
            ("(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)(declare-fun f (U U) U)"
             "(assert (= (f a) (f a a)))", "several signatures: f"),
            ("(declare-const x Bool)(declare-const x Real)(assert (and (as x Bool) (> (as x Real) 1.0)))",
             "several signatures: x"),
        ]:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.classify(source)

    def test_integer_fragments_are_opt_in_on_both_paths(self):
        # Both classifications accept the input once the consumer opts in to
        # the fragment; by default it stays unsupported, since the integer
        # solver's cut steps are certified by Lean alone. The exporters opt in.
        for parse in (proof_certificate.parse_assertions, proof_certificate.parse_legacy_assertions):
            with self.subTest(parse=parse.__name__):
                self.assertEqual(parse(_LIA, z3.Context(), integer=True)[1], "qf_lia")
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            r"\(qf_lia\).*accept the fragment explicitly"):
                    parse(_LIA, z3.Context())
                # The same for integers next to uninterpreted functions.
                self.assertEqual(parse(_UFLIA, z3.Context(), integer=True)[1], "qf_uflia")
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            r"\(qf_uflia\).*accept the fragment explicitly"):
                    parse(_UFLIA, z3.Context())
        with self.assertRaisesRegex(proof_certificate.ProofExportError, r"\(qf_lia\).*accept the fragment explicitly"):
            proof_certificate.parse_propositional_assertions(_LIA, z3.Context())
        self.assertEqual(proof_certificate.export_certificate(_LIA)["fragment"], "qf_lia")
        self.assertEqual(proof_certificate.export_certificate(_UFLIA)["fragment"], "qf_uflia")

    def test_legacy_exporter_exports_linear_real_arithmetic(self):
        # theory_lra records the Farkas coefficients of its LP conflicts as
        # th-lemma parameters, which the certificate keeps as the hint and its
        # coefficients; numerals are declared by value like the clause log does.
        certificate = proof_certificate.export_certificate(_LRA)
        self.assertEqual(certificate["fragment"], "qf_lra")
        declarations = certificate["declarations"]
        th_lemmas = [(d, [n for n in certificate["nodes"] if declarations[n["declaration"]] is d])
                     for d in declarations if d["name"] == "th-lemma"]
        self.assertTrue(th_lemmas)
        for declaration, nodes in th_lemmas:
            self.assertEqual(declaration["range"], "Proof")
            self.assertEqual(declaration["domain"][-1], "Bool")
            self.assertTrue(all(sort == "Proof" for sort in declaration["domain"][:-1]))
            self.assertIn(declaration["parameters"][0], ("farkas", "bound", "smt"))
            if declaration["parameters"][0] == "smt":
                self.assertEqual(declaration["parameters"], ["smt"])
                continue
            coefficients = [Fraction(c) for c in declaration["parameters"][1:]]
            self.assertTrue(all(c > 0 for c in coefficients))
            for node in nodes:
                premises = node["arguments"][:-1]
                conclusion = certificate["nodes"][node["arguments"][-1]]
                clause = (0 if declarations[conclusion["declaration"]]["kind"] == z3.Z3_OP_FALSE
                          else len(conclusion["arguments"]) if declarations[conclusion["declaration"]]["kind"] == z3.Z3_OP_OR
                          else 1)
                self.assertEqual(len(coefficients), len(premises) + clause)
        # Numerals are declared by value (the exact set depends on the smt
        # core's rewriting of the assertions, so only the form is checked).
        numerals = {d["name"] for d in declarations if d["kind"] == z3.Z3_OP_ANUM}
        self.assertTrue(numerals)
        self.assertEqual({str(Fraction(name)) for name in numerals}, numerals)
        self.assertTrue(all(d["range"] == "Real" for d in declarations if d["kind"] == z3.Z3_OP_ANUM))
        self.assertTrue(all(d["parameters"] == [] for d in declarations if d["name"] != "th-lemma"))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not propositional.*qf_uf"):
            proof_certificate.parse_propositional_assertions(_UF, z3.Context())
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not propositional.*qf_lra"):
            proof_certificate.parse_propositional_assertions(_LRA, z3.Context())

    def test_legacy_th_lemma_parameters_are_validated(self):
        context = z3.Context(proof=True)
        x = z3.Real("x", ctx=context)
        solver = z3.Solver(ctx=context)
        solver.add(x > 1, x < 0)
        self.assertEqual(solver.check(), z3.unsat)
        proof = solver.proof()
        th_lemma = next(node for node in _proof_nodes(proof) if node.decl().name() == "th-lemma")
        self.assertEqual([str(p) for p in th_lemma.decl().params()][:2], ["arith", "farkas"])
        # A th-lemma declaration with a hint the reconstructor cannot replay is rejected at export.
        arith = th_lemma.decl().params()[0]
        for parameters, message in [
            ([], "without a replayable theory hint"),
            (["arith"], "without a replayable theory hint"),
            (["arith", "nla", 1], "without a replayable theory hint"),
            (["arith", "gomory-cut", 1], "without a replayable theory hint"),
            (["farkas", "arith", 1], "without a replayable theory hint"),
            (["arith", "farkas", "x"], "not a rational"),
        ]:
            with self.subTest(parameters=parameters):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate._th_lemma_parameters(_FakeDecl(parameters), 2)
        parameters = proof_certificate._th_lemma_parameters
        self.assertEqual(parameters(_FakeDecl([arith, "farkas", 1, "1/2"]), 2), ["farkas", "1", "1/2"])
        self.assertEqual(parameters(_FakeDecl(["arith", "bound", "2", "1"]), 1), ["bound", "2", "1"])
        # theory_arith's sign and antecedent-only conventions are normalized.
        self.assertEqual(parameters(_FakeDecl(["arith", "farkas", "-1", "2"]), 2), ["farkas", "1", "2"])
        self.assertEqual(parameters(_FakeDecl(["arith", "assign-bounds", "-1", "1"]), 0), ["bound", "1", "1", "1"])
        self.assertEqual(parameters(_FakeDecl(["arith", "assign-bounds", "3", "1"]), 2), ["bound", "3", "1", "1"])
        self.assertEqual(parameters(_FakeDecl(["arith", "implied-eq"]), 3), ["implied-eq"])
        self.assertEqual(parameters(_FakeDecl(["arith", "eq-propagate", "1", "1"]), 2), ["implied-eq"])
        self.assertEqual(parameters(_FakeDecl(["arith", "triangle-eq"]), 0), ["triangle-eq"])

    def test_lp_inference_parameters_are_normalized(self):
        parameters = proof_certificate._th_lemma_parameters
        x = z3.Real("x")
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-input", "0"]), 1), ["smt"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-input", "0"]), 0), ["smt"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-discharge", "7"]), 1), ["smt"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-linear", "3", "1/2", "1", "1/2"]),
                                    3, z3.BoolVal(False)), ["farkas", "1/2", "1", "1/2"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-linear", "5", "-2", "1"]),
                                    1, x <= 2), ["bound", "2", "1"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-linear", "5", "-2", "1"]),
                                    1, x == 2), ["implied-eq"])
        self.assertEqual(parameters(_FakeDecl(["arith", "lp-linear", "5", "1"]),
                                    0, x == x), ["smt"])
        for raw, premises, message in [
            (["lp-input"], 1, "step index"),
            (["lp-input", "-1"], 1, "step index"),
            (["lp-input", "1/2"], 1, "step index"),
            (["lp-input", "4294967295"], 1, "step index"),
            (["lp-input", "x"], 1, "step index"),
            (["lp-input", "0", "1"], 1, "invalid lp-input"),
            (["lp-input", "0"], 2, "invalid lp-input"),
            (["lp-discharge", "0"], 0, "invalid lp-discharge"),
            (["lp-linear", "0", "1"], 2, "coefficient count"),
            (["lp-linear", "0", "x"], 1, "not a rational"),
            (["lp-integer-tighten", "0"], 1, "without a replayable theory hint"),
            (["lp-monomial-interval", "0"], 1, "without a replayable theory hint"),
            (["lp-unknown", "0"], 1, "without a replayable theory hint"),
        ]:
            with self.subTest(parameters=raw):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    parameters(_FakeDecl(["arith"] + raw), premises, z3.BoolVal(False))

    def test_integer_lp_inferences_are_left_to_lean(self):
        parameters = proof_certificate._th_lemma_parameters
        x = z3.Int("x")
        for rule in ("lp-integer-tighten", "lp-integer-lattice", "lp-gomory"):
            with self.subTest(rule=rule):
                declaration = _FakeDecl(["arith", rule, "1"])
                self.assertEqual(parameters(declaration, 1, x <= 2, integer=True), ["arith"])
                self.assertEqual(parameters(declaration, 1, z3.BoolVal(False), integer=True), ["farkas"])
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
                    parameters(declaration, 1, x <= 2)
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "invalid .* inference"):
                    parameters(_FakeDecl(["arith", rule, "1", "2"]), 1, x <= 2, integer=True)
        for rule in ("lp-monomial-substitute", "lp-monomial-interval", "lp-unknown"):
            with self.subTest(rule=rule):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
                    parameters(_FakeDecl(["arith", rule, "1"]), 1, x <= 2, integer=True)

    def test_lp_context_is_not_a_logical_premise(self):
        context = z3.Context(proof=True)
        assertions = z3.parse_smt2_string(_LRA, ctx=context)
        solver = z3.Solver(ctx=context)
        solver.add(assertions)
        self.assertEqual(solver.check(), z3.unsat)
        proof = solver.proof()
        linear = next(node for node in _proof_nodes(proof)
                      if node.decl().params()[:2] == ["arith", "lp-linear"])
        arguments = proof_certificate._proof_arguments(linear)
        self.assertEqual([arg.get_id() for arg in arguments],
                         [arg.get_id() for arg in linear.children()[1:]])
        lp_context = linear.arg(0)
        invalid_context = lp_context.decl()(z3.BoolVal(False, ctx=context))
        invalid_linear = linear.decl()(invalid_context, *linear.children()[1:])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "invalid LP context"):
            proof_certificate._certificate_from_proof(_LRA, assertions, invalid_linear)
        certificate = proof_certificate._certificate_from_proof(_LRA, assertions, proof)
        self.assertFalse(any(parameter.startswith("lp-")
                             for decl in certificate["declarations"] for parameter in decl["parameters"]))
        self.assertTrue(all(sort != "Int" for decl in certificate["declarations"]
                            for sort in decl["domain"] + [decl["range"]]))

    def test_legacy_exporter_exports_uninterpreted_functions(self):
        # The smt core's proof object carries complete equality proofs, so QF_UF
        # goes through the legacy path too; the certificate keeps the sort name.
        certificate = proof_certificate.export_certificate(_UF)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertEqual(certificate["result"], "unsat")
        self.assertEqual(certificate["verification"], "unverified")
        declarations = certificate["declarations"]
        self.assertEqual({d["range"] for d in declarations} - {"Bool", "Proof"}, {"U"})
        self.assertEqual({(d["name"], tuple(d["domain"]), d["range"]) for d in declarations
                          if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {("a", (), "U"), ("b", (), "U"), ("c", (), "U"), ("f", ("U",), "U"),
                          ("g", ("U", "U"), "U"), ("p", ("U",), "Bool")})
        self.assertTrue(all(d["parameters"] == [] for d in declarations))
        self.assertIn("monotonicity", certificate["rule_counts"])
        root = certificate["nodes"][certificate["proof"]]
        self.assertEqual(declarations[root["declaration"]]["range"], "Proof")
        conclusion = certificate["nodes"][root["arguments"][-1]]
        self.assertEqual(declarations[conclusion["declaration"]]["kind"], z3.Z3_OP_FALSE)

    def test_boolean_predicates_without_a_sort_export_through_the_legacy_core(self):
        # Predicates over Bool alone are qf_uf; the smt core's proof object
        # proves their congruences by monotonicity like any other predicate's.
        context = z3.Context()
        certificate = proof_certificate.export_certificate(_BOOLEAN_PREDICATES)
        self.assertEqual(certificate["fragment"], "qf_uf")
        declarations = certificate["declarations"]
        self.assertEqual({d["range"] for d in declarations}, {"Bool", "Proof"})
        self.assertEqual({(d["name"], tuple(d["domain"]), d["range"]) for d in declarations
                          if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {("r", ("Bool",), "Bool"), ("s", ("Bool", "Bool"), "Bool"),
                          ("p", (), "Bool"), ("q", (), "Bool")})
        self.assertIn("monotonicity", certificate["rule_counts"])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not propositional.*qf_uf"):
            proof_certificate.parse_propositional_assertions(_BOOLEAN_PREDICATES, context)

    def test_legacy_exporter_exports_uninterpreted_functions_with_arithmetic(self):
        # QF_UFLRA through the legacy proof object: the sort name is kept, the
        # functions keep their Real arguments and results, numerals are declared
        # by value, and theory_lra's th-lemma steps carry their coefficients.
        certificate = proof_certificate.export_certificate(_UFLRA)
        self.assertEqual(certificate["fragment"], "qf_uflra")
        declarations = certificate["declarations"]
        self.assertEqual({d["range"] for d in declarations} - {"Bool", "Proof"}, {"U", "Real"})
        self.assertEqual({(d["name"], tuple(d["domain"]), d["range"]) for d in declarations
                          if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {("a", (), "U"), ("b", (), "U"), ("x", (), "Real"), ("y", (), "Real"),
                          ("f", ("Real",), "Real"), ("g", ("U",), "Real"), ("h", ("Real",), "U"), ("q", ("Real",), "Bool")})
        self.assertLessEqual({"0", "1"}, {d["name"] for d in declarations if d["kind"] == z3.Z3_OP_ANUM})
        self.assertIn("monotonicity", certificate["rule_counts"])
        self.assertIn("th-lemma", certificate["rule_counts"])
        hints = set()
        for declaration in declarations:
            if declaration["name"] == "th-lemma":
                hints.add(declaration["parameters"][0])
                self.assertIn(declaration["parameters"][0], ("farkas", "bound", "implied-eq", "triangle-eq"))
                self.assertTrue(all(Fraction(c) > 0 for c in declaration["parameters"][1:]))
                if declaration["parameters"][0] == "triangle-eq":
                    # arith_eq_adapter's axiom tying x = y to its bounds: no premises, no coefficients.
                    self.assertEqual(declaration["parameters"], ["triangle-eq"])
                    self.assertEqual(declaration["domain"], ["Bool"])
                elif declaration["parameters"][0] == "implied-eq":
                    # theory_lra's equality propagation x = y from x <= y and
                    # x >= y, needed here for the congruence (h x) = (h y):
                    # premises, no coefficients, and a Real equality as conclusion.
                    self.assertEqual(declaration["parameters"], ["implied-eq"])
                    self.assertGreaterEqual(len(declaration["domain"]), 3)
                    for node in certificate["nodes"]:
                        if declarations[node["declaration"]] is declaration:
                            conclusion = certificate["nodes"][node["arguments"][-1]]
                            self.assertEqual(declarations[conclusion["declaration"]]["name"], "=")
                            self.assertEqual(declarations[conclusion["declaration"]]["domain"], ["Real", "Real"])
                else:
                    # One coefficient per premise and per literal of the concluding clause.
                    self.assertGreaterEqual(len(declaration["parameters"]) - 1, len(declaration["domain"]) - 1)
        self.assertIn("implied-eq", hints)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not propositional.*qf_uflra"):
            proof_certificate.parse_propositional_assertions(_UFLRA, z3.Context())

    def test_legacy_exporter_exports_integer_arithmetic(self):
        # The indexed LP proof separates integer rounding, proved by Lean
        # alone, from linear combinations whose local coefficients certify.
        certificate = proof_certificate.export_certificate(_LIA)
        self.assertEqual(certificate["fragment"], "qf_lia")
        declarations = certificate["declarations"]
        self.assertEqual({d["range"] for d in declarations}, {"Bool", "Int", "Proof"})
        self.assertTrue(all(d["range"] == "Int" and Fraction(d["name"]).denominator == 1
                            for d in declarations if d["kind"] == z3.Z3_OP_ANUM))
        parameters = [d["parameters"] for d in declarations if d["name"] == "th-lemma"]
        self.assertIn(["arith"], parameters)
        self.assertTrue(any(p[0] == "farkas" and len(p) > 1 for p in parameters), parameters)
        self.assertFalse(any(p.startswith("lp-") for d in declarations for p in d["parameters"]))
        # The div and mod definitions are bare (_ th-lemma arith) axioms
        # stated as (or false l) and resolved with the unit true. The exact
        # conflict proof can vary, and is covered separately for Farkas hints.
        certificate = proof_certificate.export_certificate(_LIA_DIV)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assertEqual(certificate["rule_counts"]["true-axiom"], 1)
        hints = {tuple(d["parameters"]) for d in certificate["declarations"] if d["name"] == "th-lemma"}
        self.assertIn(("arith",), hints)
        # QF_UFLIA: the sort name and the Int signatures are kept.
        certificate = proof_certificate.export_certificate(_UFLIA)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        self.assertEqual({(d["name"], tuple(d["domain"]), d["range"]) for d in certificate["declarations"]
                          if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {("a", (), "U"), ("b", (), "U"), ("x", (), "Int"), ("y", (), "Int"),
                          ("f", ("Int",), "Int"), ("g", ("U",), "Int"), ("h", ("Int",), "U"), ("q", ("Int",), "Bool")})
        self.assertLessEqual({d["parameters"][0] for d in certificate["declarations"] if d["name"] == "th-lemma"},
                             {"farkas", "bound", "implied-eq", "triangle-eq", "arith", "smt"})

    def test_legacy_integer_coefficients_are_kept_only_when_they_certify(self):
        context = z3.Context(proof=True)
        x, y = z3.Ints("x y", ctx=context)
        solver = z3.Solver(ctx=context)
        solver.set("combined_solver.ignore_solver1", True)
        # Rationally infeasible: the LP conflict's coefficients re-derive.
        solver.add(x + y <= 1, x + y >= 2)
        self.assertEqual(solver.check(), z3.unsat)
        step = next(node for node in _proof_nodes(solver.proof()) if node.decl().name() == "th-lemma")
        parameters = [str(p) for p in step.decl().params()]
        self.assertEqual(parameters[:2], ["arith", "farkas"])
        coefficients = [Fraction(p) for p in parameters[2:]]
        self.assertTrue(proof_certificate._integer_coefficients_certify(step, "farkas", coefficients))
        # Wrong coefficients, or the wrong number of them (left to the reconstructor), are not certified.
        self.assertFalse(proof_certificate._integer_coefficients_certify(step, "farkas", [Fraction(1), Fraction(2)]))
        self.assertTrue(proof_certificate._integer_coefficients_certify(step, "farkas", coefficients[:1]))
        # Indexed LP coefficients weight logical premises, not the context.
        solver = z3.Solver(ctx=context)
        solver.set("combined_solver.ignore_solver1", True)
        solver.add(z3.parse_smt2_string(proof_certificate._assertion_commands(_LIA), ctx=context))
        self.assertEqual(solver.check(), z3.unsat)
        step = next(node for node in _proof_nodes(solver.proof())
                    if node.decl().params()[:2] == ["arith", "lp-linear"]
                    and z3.is_false(node.arg(node.num_args() - 1)))
        arguments = proof_certificate._proof_arguments(step)
        self.assertEqual(len(arguments), step.num_args() - 1)
        parameters = proof_certificate._th_lemma_parameters(
            step.decl(), len(arguments) - 1, arguments[-1], integer=True)
        coefficients = [Fraction(p) for p in parameters[1:]]
        self.assertTrue(proof_certificate._integer_coefficients_certify(step, "farkas", coefficients))
        coefficients[0] *= 2
        self.assertFalse(proof_certificate._integer_coefficients_certify(step, "farkas", coefficients))
        # Real steps are never stripped: the exporter calls this over Int only.
        self.assertEqual(proof_certificate._th_lemma_parameters(_FakeDecl(["arith"]), 0, integer=True), ["arith"])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
            proof_certificate._th_lemma_parameters(_FakeDecl(["arith"]), 0)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
            proof_certificate._th_lemma_parameters(_FakeDecl(["arith", "gomory-cut", 1]), 1, integer=True)

    def test_legacy_unsupported_conflicts_are_left_to_lean_over_int(self):
        # theory_lra labels an LP conflict (_ th-lemma arith unsupported) when
        # its own Farkas check fails or the explanation does not linearize,
        # which is what a lattice conflict looks like from inside the solver.
        # Over Int it becomes the coefficient-free farkas step Lean proves
        # alone; it must list premises and conclude false. Over Real a
        # conflict Z3 could not check stays rejected, as does the nla variant.
        parameters = proof_certificate._th_lemma_parameters
        unsupported = _FakeDecl(["arith", "unsupported"])
        false = z3.BoolVal(False)
        self.assertEqual(parameters(unsupported, 4, false, integer=True), ["farkas"])
        self.assertEqual(parameters(unsupported, 1, false, integer=True), ["farkas"])
        for premises, conclusion, integer, message in [
            (4, false, False, "without a replayable theory hint: arith unsupported"),
            (0, false, True, "must refute at least one premise"),
            (4, None, True, "must refute at least one premise"),
            (4, z3.Int("x") <= 2, True, "must refute at least one premise"),
            (4, z3.Or(z3.Int("x") <= 2, z3.Int("x") >= 3), True, "must refute at least one premise"),
        ]:
            with self.subTest(premises=premises, conclusion=conclusion, integer=integer):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    parameters(unsupported, premises, conclusion, integer=integer)
        # (arith assumed nlsat labels a clause nlsat decided; with arith
        # unsupported nla it is what the legacy core's proof holds of a
        # refutation that rests on the nonlinear solver, see
        # test_proof_to_lean_nonlinear.py.)
        for raw in (["arith", "unsupported", "nla"], ["arith", "unsupported", "1"], ["unsupported"],
                    ["unsupported", "arith"], ["arith", "assumed", "nlsat"], ["arith", "assumed"]):
            with self.subTest(parameters=raw):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
                    parameters(_FakeDecl(raw), 4, false, integer=True)
        # Live: the legacy core's proof of the lattice conflict carries the
        # label, its step lists the held equalities' bounds and concludes
        # false, and the certificate keeps it as a farkas step without
        # coefficients whose premises the reconstructor shape-checks.
        context = z3.Context(proof=True)
        solver = z3.Solver(ctx=context)
        solver.set("combined_solver.ignore_solver1", True)
        solver.add(z3.parse_smt2_string(proof_certificate._assertion_commands(_LIA_LATTICE), ctx=context))
        self.assertEqual(solver.check(), z3.unsat)
        steps = [node for node in _proof_nodes(solver.proof())
                 if node.decl().name() == "th-lemma" and [str(p) for p in node.decl().params()] == ["arith", "unsupported"]]
        self.assertTrue(steps, "theory_lra no longer labels the lattice conflict unsupported: if it now "
                        "emits farkas or lp-integer-lattice, drop the label assertions here and in "
                        "test_proof_to_lean_lia.py and keep the certificate checks; the mapping itself "
                        "stays covered by the _FakeDecl cases above")
        for step in steps:
            self.assertTrue(z3.is_false(step.arg(step.num_args() - 1)))
            self.assertGreater(step.num_args(), 1)
        certificate = proof_certificate.export_certificate(_LIA_LATTICE)
        self.assertEqual(certificate["fragment"], "qf_lia")
        declarations = certificate["declarations"]
        stripped = [d for d in declarations if d["name"] == "th-lemma" and d["parameters"] == ["farkas"]]
        self.assertTrue(stripped, [d["parameters"] for d in declarations if d["name"] == "th-lemma"])
        self.assertTrue(all(d["domain"][:-1] and set(d["domain"][:-1]) == {"Proof"} for d in stripped))
        # Real input never reaches the integer mapping: the same label is rejected.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "without a replayable theory hint"):
            parameters(unsupported, 4, false)


class TestLinearCombination(unittest.TestCase):
    def test_farkas_sum_refutes(self):
        F = Fraction
        constraints = [  # 2x + y >= 5, x + 3z <= 1, y - 6z <= 2 with coefficients 1, 2, 1
            (F(1), "<=", {"x": F(-2), "y": F(-1)}, F(5)),
            (F(2), "<=", {"x": F(1), "z": F(3)}, F(-1)),
            (F(1), "<=", {"y": F(1), "z": F(-6)}, F(-2)),
        ]
        self.assertTrue(proof_certificate.linear_combination_refutes(constraints))
        self.assertFalse(proof_certificate.linear_combination_refutes(constraints[:2]))
        # Wrong coefficients leave a variable or make the constant harmless.
        wrong = [(F(1),) + constraint[1:] for constraint in constraints]
        self.assertFalse(proof_certificate.linear_combination_refutes(wrong))
        self.assertFalse(proof_certificate.linear_combination_refutes(
            [(F(-1),) + constraints[0][1:]] + constraints[1:]))

    def test_strictness_and_equalities(self):
        F = Fraction
        # x <= 0 and x >= 0 are consistent, x < 0 and x >= 0 are not.
        weak = [(F(1), "<=", {"x": F(1)}, F(0)), (F(1), "<=", {"x": F(-1)}, F(0))]
        self.assertFalse(proof_certificate.linear_combination_refutes(weak))
        strict = [(F(1), "<", {"x": F(1)}, F(0)), (F(1), "<=", {"x": F(-1)}, F(0))]
        self.assertTrue(proof_certificate.linear_combination_refutes(strict))
        # Equality multipliers are solved for: 15 * (x3 - x4 = 1) is needed here.
        hint = [
            (F(1), "=", {"x3": F(2), "x4": F(-2)}, F(-2)),
            (F(1), "<", {"x2": F(-3), "x1": F(2)}, F(-1)),
            (F(8), "<=", {"x1": F(2), "x4": F(3)}, F(3)),
            (F(10), "<", {"x3": F(-3), "x1": F(-1)}, F(5)),
            (F(1), "<=", {"x2": F(3), "x5": F(2)}, F(-1)),
            (F(2), "<=", {"x5": F(-1), "x1": F(-3), "x0": F(-3)}, F(-5)),
            (F(2), "<=", {"x4": F(3), "x0": F(3), "x1": F(-1)}, F(0)),
        ]
        self.assertTrue(proof_certificate.linear_combination_refutes(hint))
        inconsistent = [(F(1), "=", {"x": F(1)}, F(-1)), (F(1), "=", {"x": F(1)}, F(-2))]
        self.assertTrue(proof_certificate.linear_combination_refutes(inconsistent))
        consistent = [(F(1), "=", {"x": F(1)}, F(-1)), (F(1), "=", {"y": F(1)}, F(-2))]
        self.assertFalse(proof_certificate.linear_combination_refutes(consistent))


    def test_integer_tightening_and_bound_rounding(self):
        F = Fraction
        tighten = proof_certificate.integer_tightened
        # x < 3 over Int is x - 2 <= 0; non-strict constraints are unchanged.
        self.assertEqual(tighten("<", {"x": F(1)}, F(-3)), ("<=", {"x": F(1)}, F(-2)))
        self.assertEqual(tighten("<=", {"x": F(1)}, F(-3)), ("<=", {"x": F(1)}, F(-3)))
        self.assertEqual(tighten("=", {"x": F(1)}, F(-3)), ("=", {"x": F(1)}, F(-3)))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "fractional coefficients"):
            tighten("<", {"x": F(1, 2)}, F(-3))
        bound = proof_certificate.bound_combination_refutes
        # 3x <= 4 propagates x <= 1: the denied consequent is x >= 2, which the
        # given coefficients (1, 1) do not refute rationally.
        rounded = [(F(1), "<=", {"x": F(3)}, F(-4)), (F(1), "<=", {"x": F(-1)}, F(2))]
        self.assertFalse(proof_certificate.linear_combination_refutes(rounded))
        self.assertTrue(bound(rounded))
        # A consequent that the rounded bound does not cancel (x <= 0 denied,
        # so the propagated literal would be x >= 1) is rejected.
        self.assertFalse(bound([(F(1), "<=", {"x": F(3)}, F(-4)), (F(1), "<=", {"x": F(1)}, F(0))]))
        # Premises with a shared gcd: 2x + 2y <= 3 rounds to x + y <= 1, denying x + y >= 2.
        gcd = [(F(1), "<=", {"x": F(2), "y": F(2)}, F(-3)), (F(1), "<=", {"x": F(-1), "y": F(-1)}, F(2))]
        self.assertTrue(bound(gcd))
        # An equality is eliminated first: y = x + 1 and 2x + 2y <= 3 give 4x <= 1, so x <= 0.
        equality = [(F(1), "=", {"y": F(1), "x": F(-1)}, F(-1)), (F(1), "<=", {"x": F(2), "y": F(2)}, F(-3)),
                    (F(1), "<=", {"x": F(-1)}, F(1))]
        self.assertTrue(bound(equality))
        # A consequent over other variables, a strict row, or a negative weight is rejected.
        self.assertFalse(bound([(F(1), "<=", {"x": F(3)}, F(-4)), (F(1), "<=", {"y": F(-1)}, F(2))]))
        self.assertFalse(bound([(F(1), "<", {"x": F(3)}, F(-4)), (F(1), "<=", {"x": F(-1)}, F(2))]))
        self.assertFalse(bound([(F(-1), "<=", {"x": F(3)}, F(-4)), (F(1), "<=", {"x": F(-1)}, F(2))]))
        self.assertFalse(bound(rounded[:1]))


class TestClauseLogReplay(unittest.TestCase):
    def replay(self, source, log):
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
        return proof_clause_log.build_certificate(source, fragment, assertions, log, context)

    def test_replay_stops_at_its_time_limit(self):
        # The replay is Python and in-process: QF_IDL qlock-4-10-8 replayed for
        # ten minutes under a 60 s z3 timeout. It now has a deadline, checked
        # before every log command and every bounded solver call.
        def clock(*readings):
            fake = Mock()
            fake.monotonic.side_effect = itertools.chain(readings, itertools.repeat(readings[-1]))
            return fake

        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(_LRA, context, integer=True)
        for timeout, seconds in [(None, proof_clause_log._TIME_LIMIT), (2.5, 3)]:
            with self.subTest(timeout=timeout), patch.object(proof_clause_log, "time", clock(0.0, seconds + 1.0)):
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            "the clause-log replay exceeded the time limit of %d s" % seconds):
                    proof_clause_log.build_certificate(_LRA, fragment, assertions, _LRA_LOG, context, timeout)
        # Within the limit nothing changes.
        with patch.object(proof_clause_log, "time", clock(0.0, 3.0)):
            certificate = proof_clause_log.build_certificate(_LRA, fragment, assertions, _LRA_LOG, context, 3)
        self.assertEqual(certificate, self.replay(_LRA, _LRA_LOG))
        # The solver calls of the assumption search check it too.
        replay = proof_clause_log._Replay(_LRA, fragment, assertions, context, 5)
        replay.deadline -= 6
        for call in (replay._check, replay._implying_assertions):
            with self.subTest(call=call.__name__), \
                    self.assertRaisesRegex(proof_certificate.ProofExportError, "replay exceeded the time limit of 5 s"):
                call(z3.BoolVal(True, context))
        for timeout in (0, -1, float("nan"), True):
            with self.subTest(timeout=timeout), self.assertRaises(ValueError):
                proof_clause_log.build_certificate(_LRA, fragment, assertions, _LRA_LOG, context, timeout)
        # The export passes its timeout to the replay.
        with patch.object(proof_clause_log, "run_clause_log", return_value=_LRA_LOG), \
                patch.object(proof_clause_log, "time", clock(0.0, 8.0)), \
                self.assertRaisesRegex(proof_certificate.ProofExportError,
                                       "the clause-log replay exceeded the time limit of 7 s"):
            proof_certificate.export_clause_log_certificate(_LRA, timeout=7)

    def test_recorded_log_becomes_a_well_formed_dag(self):
        certificate = self.replay(_LRA, _LRA_LOG)
        self.assertEqual(certificate["fragment"], "qf_lra")
        self.assertEqual(certificate["verification"], "unverified")
        self.assertEqual(certificate["source_smt2"], _LRA)
        self.assertEqual(len(certificate["assertions"]), 4)
        counts = certificate["rule_counts"]
        self.assertEqual(counts["th-lemma"], 1)
        self.assertEqual(counts["asserted"], 4)
        self.assertEqual(counts["lemma"], 1)  # the final rup step
        self.assertIn("unit-resolution", counts)
        th_lemma = [d for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual(th_lemma[0]["parameters"], ["farkas", "1", "2", "1"])
        self.assertEqual(th_lemma[0]["domain"], ["Bool"])
        sorts = {d["range"] for d in certificate["declarations"]}
        self.assertEqual(sorts, {"Bool", "Real", "Proof"})
        numerals = sorted(d["name"] for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_ANUM)
        self.assertEqual(numerals, ["1", "2", "3", "5", "6", "0"][:0] + sorted(["0", "1", "2", "3", "5", "6"]))
        root = certificate["nodes"][certificate["proof"]]
        conclusion = certificate["nodes"][root["arguments"][-1]]
        self.assertEqual(certificate["declarations"][conclusion["declaration"]]["kind"], z3.Z3_OP_FALSE)
        for index, node in enumerate(certificate["nodes"]):
            self.assertTrue(all(argument < index for argument in node["arguments"]))

    def test_integer_log_is_replayed_over_int_with_cut_hints(self):
        certificate = self.replay(_LIA, _LIA_LOG)
        self.assertEqual(certificate["fragment"], "qf_lia")
        sorts = {d["range"] for d in certificate["declarations"]}
        self.assertEqual(sorts, {"Bool", "Int", "Proof"})
        numerals = sorted(d["name"] for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_ANUM)
        self.assertEqual(numerals, ["1", "2", "3", "4"])  # (- 2) is unary minus applied to 2
        th_lemma = [d for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual([d["parameters"] for d in th_lemma], [["cut"]])  # no coefficients certify a cut
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 1)
        self.assertEqual(certificate["rule_counts"]["asserted"], 4)
        # The Real twin of the input never takes a cut, and an Int log cannot
        # carry a fractional numeral.
        twin = _LIA.replace(" Int)", " Real)")
        for digit in "1234":
            twin = twin.replace(" %s " % digit, " %s.0 " % digit).replace(" %s)" % digit, " %s.0)" % digit)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "cut hint over Real atoms"):
            self.replay(twin, _LIA_LOG.replace(" Int", " Real"))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "fractional numeral in an integer"):
            self.replay(_LIA, _LIA_LOG.replace("(<= $10 3)", "(<= $10 3.5)"))
        # A cut over a Boolean literal has no linear shape.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not an arithmetic atom"):
            self.replay(_LIA, _LIA_LOG.replace("(cut 1 $12 1 $14", "(cut 1 false 1 $14"))
        # Relabelled as farkas, the coefficients are summed exactly and do not
        # refute the literals; over Int that drops them (Lean alone proves the
        # clause) instead of rejecting the log, as the Real slice would.
        relabelled = self.replay(_LIA, _LIA_LOG.replace("cut", "farkas"))
        self.assertEqual([d["parameters"] for d in relabelled["declarations"] if d["name"] == "th-lemma"],
                         [["farkas"]])

    def test_arith_axiom_hints_become_coefficient_free_lemmas(self):
        certificate = self.replay(_LIA_DIV, _LIA_DIV_LOG)
        self.assertEqual(certificate["fragment"], "qf_lia")
        names = {d["name"]: d for d in certificate["declarations"] if d["range"] == "Int" and d["domain"]}
        self.assertEqual(set(names), {"div", "mod", "*", "+"})
        self.assertEqual((names["div"]["kind"], names["div"]["domain"]), (z3.Z3_OP_IDIV, ["Int", "Int"]))
        self.assertEqual((names["mod"]["kind"], names["mod"]["domain"]), (z3.Z3_OP_MOD, ["Int", "Int"]))
        th_lemma = [d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual(sorted(map(tuple, th_lemma)), [("arith",), ("euf",)])
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 4)  # three axioms and the euf step
        # The lemma of an arith hint is the clause of its complements: the
        # three axioms are the unit clauses themselves.
        axioms = []
        for node in certificate["nodes"]:
            declaration = certificate["declarations"][node["declaration"]]
            if declaration["parameters"] == ["arith"]:
                clause = certificate["nodes"][node["arguments"][-1]]
                axioms.append(certificate["declarations"][clause["declaration"]]["name"])
        self.assertEqual(sorted(axioms), ["<=", "=", ">="])
        # The literals must be arithmetic atoms over linear terms: a Boolean
        # literal, a division by a term, and an empty hint are rejected. The
        # axioms of a division by zero are left out, and the assumed clause
        # over it is rejected, rem's too (see
        # test_clauses_over_a_division_by_zero_are_left_out).
        for tampered, message in [
            (_LIA_DIV_LOG.replace("(arith $22)", "(arith true)"), "arith hint has no literals besides true"),
            (_LIA_DIV_LOG.replace("(arith $22)", "(arith false)"), "not an arithmetic atom"),
            (_LIA_DIV_LOG.replace("(div x 3)", "(div x 0)"),
             r"assumes a clause over a division by zero: \(not \$11\)"),
            (_LIA_DIV_LOG.replace("(mod x 3)", "(mod x x)"), "integer mod is supported only by a nonzero constant"),
            (_LIA_DIV_LOG.replace("(arith $22)", "(arith)"), "arith hint has no literals"),
            (_LIA_DIV_LOG.replace("(mod x 3)", "(rem x 0)"),
             r"assumes a clause over a division by zero: \(not \$11\)"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_LIA_DIV, tampered)

    def test_real_division_axiom_hints_drop_their_true_literal(self):
        certificate = self.replay(_LRA_DIV, _LRA_DIV_LOG)
        self.assertEqual(certificate["fragment"], "qf_lra")
        th_lemma = [d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual(th_lemma, [["arith"]])
        # The lemma is the unit equality 2 * (1 / 2) = 1 itself: the true
        # literal contributes nothing to the contradictory set, so its
        # complement false is not a literal of the clause.
        axioms = []
        for node in certificate["nodes"]:
            declaration = certificate["declarations"][node["declaration"]]
            if declaration["parameters"] == ["arith"]:
                clause = certificate["nodes"][node["arguments"][-1]]
                axioms.append(certificate["declarations"][clause["declaration"]]["name"])
        self.assertEqual(axioms, ["="])
        # Nothing but true is rejected, and false is not an arithmetic atom.
        for tampered, message in [
            (_LRA_DIV_LOG.replace("(arith true $24)", "(arith true)"), "arith hint has no literals besides true"),
            (_LRA_DIV_LOG.replace("(arith true $24)", "(arith false $24)"), "not an arithmetic atom"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_LRA_DIV, tampered)
        # A true literal in a coefficient hint goes with its coefficient.
        padded = _LRA_LOG.replace("(farkas 1 $11 2 $17 1 $21)", "(farkas 3 true 1 $11 2 $17 1 $21)")
        parameters = [[d["parameters"] for d in self.replay(_LRA, log)["declarations"] if d["name"] == "th-lemma"]
                      for log in (_LRA_LOG, padded)]
        self.assertEqual(parameters[0], parameters[1])
        self.assertEqual(parameters[0], [["farkas", "1", "2", "1"]])

    def test_integer_bound_hints_may_round(self):
        # 3x <= 4 (logged as x <= 1 by the rewriter normally; here kept as a
        # term) propagates x <= 1: the bound hint's unit coefficients do not
        # refute the literals rationally, the rounded combination does.
        source = "(declare-const x Int)(assert (<= (* 3 x) 4))(assert (>= x 2))"
        log = """\
(declare-fun x () Int)
(define-const $1 Int (* 3 x))
(define-const $2 Bool (<= $1 4))
(assume $2)
(define-const $3 Bool (>= x 2))
(assume $3)
(define-const $4 Bool (<= x 1))
(declare-fun bound (Int Bool Int Bool) Proof)
(define-const $5 Bool (not $4))
(define-const $6 Proof (bound 1 $2 1 $5))
(infer (not $2) $4 $6)
(declare-fun farkas (Int Bool Int Bool) Proof)
(define-const $7 Proof (farkas 1 $3 1 $4))
(infer (not $3) (not $4) $7)
(declare-fun rup () Proof)
(infer rup)
"""
        certificate = self.replay(source, log)

        def parameters(certificate):
            return sorted(d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma")

        self.assertEqual(parameters(certificate), [["bound", "1", "1"], ["farkas", "1", "1"]])
        # A farkas gets no rounding, and a bound whose consequent the rounded
        # row does not cancel is not certified either: both keep the lemma
        # but drop the coefficients, leaving the clause to Lean.
        self.assertEqual(parameters(self.replay(source, log.replace("bound", "farkas"))),
                         [["farkas"], ["farkas", "1", "1"]])
        self.assertEqual(parameters(self.replay(source, log.replace("(<= x 1)", "(<= x 0)"))),
                         [["bound"], ["farkas", "1", "1"]])
        # The Real twin rejects the same hint outright.
        real_source = "(declare-const x Real)(assert (<= (* 3.0 x) 4.0))(assert (>= x 2.0))"
        real_log = """\
(declare-fun x () Real)
(define-const $1 Real (* 3.0 x))
(define-const $2 Bool (<= $1 4.0))
(assume $2)
(define-const $3 Bool (>= x 2.0))
(assume $3)
(define-const $4 Bool (<= x 1.0))
(declare-fun bound (Int Bool Int Bool) Proof)
(define-const $5 Bool (not $4))
(define-const $6 Proof (bound 1 $2 1 $5))
(infer (not $2) $4 $6)
"""
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "bound hint coefficients do not refute"):
            self.replay(real_source, real_log)

    def test_euf_congruence_annotations_are_not_assumptions(self):
        source = ("(declare-const x Real)(declare-const y Real)"
                  "(assert (= x y))(assert (<= x 0.0))(assert (not (<= y 0.0)))")
        log = """\
(declare-fun x () Real)
(declare-fun y () Real)
(define-const $1 Bool (= x y))
(define-const $2 Bool (<= x 0.0))
(define-const $3 Bool (<= y 0.0))
(define-const $4 Proof (cc (= $2 $3)))
(assume $1)
(assume $2)
(assume (not $3))
(define-const $5 Proof (euf $1 $2 (not $3) $4))
(infer (not $1) (not $2) $3 $5)
(infer rup)
"""
        for name in ("cc", "comm"):
            with self.subTest(annotation=name):
                certificate = self.replay(source, log.replace("(cc ", "(%s " % name))
                hints = [d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"]
                self.assertEqual(hints, [["euf"]])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "malformed euf congruence"):
            self.replay(source, log.replace("(cc (= $2 $3))", "(cc true)"))

    def test_assumption_index_normalizes_boolean_constants_without_search(self):
        source = ("(declare-const x Real)"
                  "(assert (and true (or false (<= (+ (* 1.0 x) 0.0) 1.0))))")
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        replay = proof_clause_log._Replay(source, fragment, assertions, context)
        x = z3.Real("x", context)
        with patch.object(replay, "_check", side_effect=AssertionError("unnecessary solver search")):
            replay.assume([x <= 1])
            index = replay.assumptions_by_key
            cache_size = len(replay.normalizer.cache)
            replay.assume([x <= 1])
        self.assertIs(replay.assumptions_by_key, index)
        self.assertEqual(len(replay.normalizer.cache), cache_size)

    def test_assumption_search_checks_only_conjuncts_sharing_a_symbol(self):
        # The solver search for an equivalent or implying conjunct used to
        # check every conjunct of every assertion, one solver per check: on
        # z3test's QF_UF cambridge (1,876 assertions, 90 assumed clauses each
        # implied by one of them) that was 274,092 checks and 90 s.
        # Only conjuncts sharing an uninterpreted symbol with the clause can
        # tie it, plus conjuncts without symbols; a clause without symbols,
        # or an input with few conjuncts, still searches everything.
        def replay_of(count):
            source = ("(declare-sort U 0)(declare-fun f (U) U)(declare-fun a () U)(declare-fun b () U)"
                      "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
                      + "".join("(declare-const x%d Bool)(declare-const y%d Bool)" % (i, i) for i in range(count))
                      + "".join("(assert (or x%d y%d))" % (i, i) for i in range(count))
                      + "(assert (and (or p q) r))(assert (not false))(assert (or p (= (f a) b)))")
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            return proof_clause_log._Replay(source, fragment, assertions, context)

        context = z3.Context()
        small = replay_of(10)
        self.assertLessEqual(len(small.assumption_sources), proof_clause_log._SEARCH_ALL_SOURCES)
        self.assertIs(small._candidate_sources(z3.Bool("p", context)), small.assumption_sources)
        replay = replay_of(proof_clause_log._SEARCH_ALL_SOURCES)
        self.assertGreater(len(replay.assumption_sources), proof_clause_log._SEARCH_ALL_SOURCES)
        p, q, r = z3.Bools("p q r", context)
        U = z3.DeclareSort("U", context)
        a = z3.Const("a", U)
        f = z3.Function("f", U, U)
        conjuncts = lambda formula: [str(source[1]) for source in replay._candidate_sources(formula)]  # noqa: E731
        self.assertEqual(conjuncts(z3.Or(q, r)), ["And(Or(p, q), r)", "Or(p, q)", "r", "Not(False)"])
        self.assertEqual(conjuncts(f(a) == a), ["Not(False)", "Or(p, f(a) == b)"])
        self.assertEqual(len(replay._candidate_sources(z3.BoolVal(False, context))), len(replay.assumption_sources))
        checked = []
        original = proof_clause_log._Replay._check

        def check(replay, claim):
            checked.append(str(claim))
            return original(replay, claim)

        with patch.object(proof_clause_log._Replay, "_check", check):
            node = replay.assume([p, q, r])
        self.assertTrue(checked and not any("x" in claim for claim in checked), checked)
        # One equivalence (the only candidate over exactly p, q, r), then the
        # whole assertion implies the clause.
        self.assertEqual(len(checked), 2)
        self.assertEqual(replay.dag.rule_counts["th-lemma"], 1)  # the cnf lemma from the assertion
        self.assertEqual(replay.dag.rule_counts["asserted"], 1)
        self.assertIsNotNone(node)

    def test_equivalence_search_checks_only_conjuncts_over_the_clause_symbols(self):
        # A right-nested conjunction shares its symbols with every suffix:
        # QF_IDL FISCHER6-4-ninc checked seven clauses for equivalence
        # against all 1,743 suffixes and conjuncts sharing a symbol, 12,207
        # solver calls over the whole conjunction (459 s), before its first
        # candidate implied each. Only conjuncts over exactly the clause's
        # symbols, and leaf conjuncts (not ands) over at least its symbols,
        # are checked for equivalence now; the suffixes are skipped.
        width = 300
        body = "(or p%d q)" % (width - 1)
        for i in reversed(range(width - 1)):
            operand = {5: "(not (and (not p5) (not q) (or p5 (not p5))))",
                       7: "(not (and (not p7) (not q) (or r (not r))))"}.get(i, "(or p%d q)" % i)
            body = "(and %s %s)" % (operand, body)
        source = ("(declare-const q Bool)(declare-const r Bool)"
                  + "".join("(declare-const p%d Bool)" % i for i in range(width)) + "(assert %s)" % body)
        context = z3.Context()
        q = z3.Bool("q", context)
        p = [z3.Bool("p%d" % i, context) for i in range(width)]
        checked = []
        original = proof_clause_log._Replay._check

        def check(replay, claim):
            checked.append(claim.decl().kind())
            return original(replay, claim)

        def assume(literals, leaf_first_sources=proof_clause_log._LEAF_FIRST_SOURCES):
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            replay = proof_clause_log._Replay(source, fragment, assertions, context)
            self.assertGreater(len(replay.assumption_sources), 2 * width - 2)
            checked.clear()
            with patch.object(proof_clause_log._Replay, "_check", check), \
                    patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", leaf_first_sources):
                self.assertIsNotNone(replay.assume(literals))
            return replay.dag.rule_counts

        # Implied by the assertion, equivalent to no conjunct: no check for
        # equivalence. The assertion (599 sources) is above
        # _LEAF_FIRST_SOURCES, so the leaves that imply the clause, (or p0 q)
        # or (or p1 q), are found before it is checked: no solver check, and
        # a lemma over one leaf.
        counts = assume([p[0], q, p[1]])
        self.assertEqual(checked, [])
        self.assertEqual((counts["th-lemma"], counts["asserted"]), (1, 1))
        self.assertIn(counts["and-elim"], (1, 2))
        # With the assertion checked before its leaves: one check, the
        # implication, and a lemma over the assertion.
        counts = assume([p[0], q, p[1]], proof_clause_log._CHECKED_CONJUNCTS)
        self.assertEqual(checked, [z3.Z3_OP_IMPLIES])
        self.assertEqual((counts["th-lemma"], counts["and-elim"]), (1, 0))
        # Equivalent to the conjunct over p5 and q, which the keys do not
        # see: found by the one equivalence check over the same symbols.
        counts = assume([p[5], q])
        self.assertEqual(checked, [z3.Z3_OP_EQ])
        self.assertEqual((counts["th-lemma"], counts["rewrite"], counts["and-elim"]), (0, 1, 6))
        # Equivalent to the leaf conjunct over p7, q and an irrelevant r:
        # still a rewrite on that conjunct, not a cnf lemma over the whole
        # assertion (which Lean may fail to prove for theory leaves).
        counts = assume([p[7], q])
        self.assertEqual(checked, [z3.Z3_OP_EQ])
        self.assertEqual((counts["th-lemma"], counts["rewrite"], counts["and-elim"]), (0, 1, 8))

    def test_implication_search_skips_conjuncts_a_model_refutes(self):
        # The implication pass checked every candidate sharing a symbol with
        # the clause, one solver call each: on QF_IDL qlock-4-10-8 (one
        # assertion of a thousand nested ands) a clause no single conjunct
        # implies took 680 checks, and the replay 259 s (141 s now). A model of a
        # conjunct and the clause's negation, from a failed implication
        # check or a failed equivalence check that makes the clause false,
        # refutes that conjunct and every conjunct below it, and those are
        # skipped; the order of the checks, so the source chosen, is kept
        # while every check is decided. The whole assertion is checked
        # before its leaves here (_LEAF_FIRST_SOURCES raised above its 599
        # sources) up to the last part, which is the default.
        width = 300
        body = "(or p%d q)" % (width - 1)
        for i in reversed(range(width - 1)):
            body = "(and %s %s)" % ("(or p7 q r)" if i == 7 else "(or p%d q)" % i, body)
        source = ("(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)"
                  + "".join("(declare-const p%d Bool)" % i for i in range(width))
                  + "(assert %s)(assert (or (not p3) s))(assert (not r))" % body)
        context = z3.Context()
        q, s = z3.Bools("q s", context)
        p = [z3.Bool("p%d" % i, context) for i in range(width)]
        checked = []
        implications = []
        original = proof_clause_log._Replay._check
        # When set, every implication check from an and comes back unknown,
        # as on qlock, where those checks hit the resource limit.
        cut_off_ands = []

        def check(replay, claim):
            checked.append((claim.decl().kind(), claim.arg(0).decl().kind()))
            if claim.decl().kind() == z3.Z3_OP_IMPLIES:
                if claim.arg(0).decl().kind() == z3.Z3_OP_AND:
                    implications.append("and")
                    if cut_off_ands:
                        return z3.unknown, None
                else:
                    implications.append(str(claim.arg(0)))
            return original(replay, claim)

        def assume(literals, leaf_first_sources=proof_clause_log._CHECKED_CONJUNCTS):
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            replay = proof_clause_log._Replay(source, fragment, assertions, context)
            self.assertGreater(len(replay._candidate_sources(z3.Or(literals))), 2 * width - 4)
            checked.clear()
            implications.clear()
            with patch.object(proof_clause_log._Replay, "_check", check), \
                    patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", leaf_first_sources):
                self.assertIsNotNone(replay.assume(literals))
            return replay.dag.rule_counts

        # Implied by no single conjunct: the leaf over p7, q, r is checked
        # for equivalence, and every model of that check makes the clause
        # false; the whole assertion's failed implication refutes all 597
        # conjuncts below it. Two checks, then the unsat-core fallback (a
        # cnf lemma from the chain and (not r)).
        counts = assume([p[7], q])
        self.assertEqual(checked, [(z3.Z3_OP_EQ, z3.Z3_OP_OR), (z3.Z3_OP_IMPLIES, z3.Z3_OP_AND)])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 0))
        # Implied by the conjunct over p3 and q with the second assertion
        # only: the whole assertion, then the second one, then the fallback.
        counts = assume([q, s])
        self.assertEqual(checked, [(z3.Z3_OP_IMPLIES, z3.Z3_OP_AND), (z3.Z3_OP_IMPLIES, z3.Z3_OP_OR)])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 0))
        # A clause a conjunct implies is still tied to the first candidate
        # that does: the whole assertion, before the leaf over p7, q, r.
        counts = assume([p[7], q, z3.Bool("r", context), s])
        self.assertEqual(checked, [(z3.Z3_OP_IMPLIES, z3.Z3_OP_AND)])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 0))
        cut_off_ands.append(True)
        # With the first and undecided the search no longer walks the ands
        # and leaves below it, a solver call each (on qlock about 89 per
        # clause, 116 s of its replay): an unsat core over the leaf
        # conjuncts ties the clause. Here the leaves sharing a symbol with
        # the clause do not imply it, all leaves do, and the lemma is over
        # the two that are needed, each and-eliminated from its assertion,
        # where the fallback gave one over both whole assertions.
        counts = assume([p[7], q])
        self.assertEqual(checked, [(z3.Z3_OP_EQ, z3.Z3_OP_OR), (z3.Z3_OP_IMPLIES, z3.Z3_OP_AND)])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 8))
        # A clause one leaf implies: the core is over the candidates' leaves,
        # one check after the undecided and, and the lemma has at most the
        # two sources of the other derivation (through p3 and s).
        counts = assume([p[5], q, s])
        self.assertEqual(checked, [(z3.Z3_OP_IMPLIES, z3.Z3_OP_AND)])
        self.assertEqual(counts["th-lemma"], 1)
        self.assertIn(counts["asserted"], (1, 2))
        self.assertGreater(counts["and-elim"], 0)
        cut_off_ands.clear()
        # By default the assertion, above _LEAF_FIRST_SOURCES, is not
        # checked at all when leaves imply the clause: the same lemma over
        # two leaves after the one equivalence check, and the clause the
        # whole assertion was found to imply first is tied to the leaves
        # that imply it (the leaf over p7, q, r, or the two through p3).
        default = proof_clause_log._LEAF_FIRST_SOURCES
        counts = assume([p[7], q], default)
        self.assertEqual(checked, [(z3.Z3_OP_EQ, z3.Z3_OP_OR)])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 8))
        counts = assume([p[7], q, z3.Bool("r", context), s], default)
        self.assertEqual(checked, [])
        self.assertEqual(counts["th-lemma"], 1)
        self.assertGreater(counts["and-elim"], 0)

    def test_assumption_search_index_is_linear_on_deep_terms(self):
        # The index first kept the symbol set of every subterm, quadratic on
        # a right-nested ite chain over distinct atoms (5.5 GB at depth
        # 16,000). Sets are now computed per conjunct, by one traversal.
        depth, count = 3000, proof_clause_log._SEARCH_ALL_SOURCES
        chain = "q"
        for i in range(depth):
            chain = "(ite v%d p %s)" % (i, chain)
        source = ("(declare-const p Bool)(declare-const q Bool)"
                  + "".join("(declare-const v%d Bool)" % i for i in range(depth))
                  + "".join("(declare-const x%d Bool)" % i for i in range(count))
                  + "".join("(assert x%d)" % i for i in range(count))
                  + "(assert %s)(assert (or p q))" % chain)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        replay = proof_clause_log._Replay(source, fragment, assertions, context)
        p, q = z3.Bools("p q", context)
        tracemalloc.start()
        try:
            candidates = replay._candidate_sources(z3.Or(p, q))
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        self.assertEqual(len(candidates), 2)  # the chain and (or p q)
        self.assertEqual(sum(len(positions) for positions in replay.sources_by_symbol.values()),
                         count + (depth + 2) + 2)
        self.assertLess(peak, 16 * 2 ** 20)

    def test_assumption_keys_are_interned_forms_over_child_keys(self):
        # A key names an interned canonical form; forms refer to their
        # children by key, so a deep circuit is keyed in time linear in its
        # DAG (the nested forms of a 13,000-node bounded model checking
        # circuit took two minutes to sort by repr). Equal formulas built
        # apart get one key; and/or are flattened and sorted; a negation
        # keys as the complement's form; the Int complement is tightened.
        context = z3.Context()
        x, y = z3.Ints("x y", context)
        p, q, r = z3.Bools("p q r", context)
        normalizer = proof_clause_log._Normalizer()
        key = normalizer.key(z3.And(p, z3.Or(q, r), x <= 4))
        self.assertEqual(key, normalizer.key(z3.And(z3.Or(r, q), z3.Not(z3.IntVal(5, context) <= x), p)))
        self.assertEqual(key, normalizer.key(z3.And(p, z3.And(z3.Or(q, r), x <= 4))))
        self.assertNotEqual(key, normalizer.key(z3.And(p, z3.Or(q, r), x <= 5)))
        self.assertEqual(normalizer.key(z3.Not(z3.And(p, q))), normalizer.key(z3.Or(z3.Not(p), z3.Not(q))))
        self.assertEqual(normalizer.key(z3.Implies(p, q)), normalizer.key(z3.Or(q, z3.Not(p))))
        form = normalizer.forms[key]
        self.assertEqual(form[0], "and")
        # The operands are a set of keys named by one integer (_KeySets).
        self.assertIsInstance(form[1], int)
        operands = normalizer.sets.keys(form[1])
        self.assertEqual(len(operands), 3)
        self.assertEqual(operands, sorted(operands))
        self.assertEqual(sorted(operands), sorted(normalizer.key(formula) for formula in (p, z3.Or(q, r), x <= 4)))
        self.assertEqual(normalizer.ids[form], key)
        # A chain of 200 nested gates sharing a subformula (the recursion
        # over the formula bounds the depth, as before): every node is keyed
        # once, and the forms stay small.
        chain = p
        for index in range(200):
            chain = z3.And(z3.Or(chain, q), z3.Bool("b%d" % index, context))
        deep = normalizer.key(chain)
        self.assertEqual(normalizer.key(chain), deep)
        self.assertTrue(all(len(form) <= 3 and all(len(part) <= 3 for part in form if isinstance(part, tuple))
                            for form in normalizer.forms), "a form grew with its subtree")
        self.assertGreater(len(normalizer.forms), 400)

    def test_key_sets_name_equal_sets_alike(self):
        # The operands of a flattened and or or are a set named by one
        # integer (_KeySets): built in any order, or as the union of two
        # overlapping sets built apart, equal sets get one name.
        sets = proof_clause_log._KeySets()
        keys = list(range(1, 400))
        scattered = sorted(keys, key=proof_clause_log._mix)
        names = set()
        for order in (keys, keys[::-1], scattered, scattered[::-1]):
            name = 0
            for key in order:
                name = sets.union(name, sets.single(key))
            names.add(name)
        low = high = 0
        for key in keys[:250]:
            low = sets.union(low, sets.single(key))
        for key in reversed(keys[150:]):
            high = sets.union(sets.single(key), high)
        names.update((sets.union(low, high), sets.union(high, low)))
        self.assertEqual(len(names), 1)
        name = names.pop()
        self.assertEqual(sets.keys(name), keys)
        self.assertEqual((sets.union(name, low), sets.union(low, name), sets.union(name, name)), (name,) * 3)
        self.assertNotEqual(low, name)
        self.assertEqual(sets.keys(low), keys[:250])
        self.assertEqual((sets.only(sets.single(7)), sets.only(name), sets.keys(0)), (7, None, []))
        # A set that extends another by one key shares all but a path of
        # it: 20,000 sets, each the one before and one more key, take
        # about 2 log n nodes each (as sorted tuples, 200 million keys),
        # and the trees stay shallow whatever the order of the keys.
        chain = proof_clause_log._KeySets()
        count = 20000
        name = 0
        for key in range(count):
            name = chain.union(name, chain.single(key))
        self.assertLess(len(chain.nodes), 40 * count)
        self.assertEqual(chain.keys(name), list(range(count)))
        depth, level = 0, [name]
        while level:
            depth += 1
            level = [child for node in level for child in chain.nodes[node][::2] if child]
        self.assertLess(depth, 80)

    def test_assumption_sources_of_a_deep_conjunction_are_linear(self):
        # QF_IDL PO4-10-PO4 is one assertion of 41,822 nested binary ands.
        # Three tables of the replay were quadratic in that depth: the
        # and-elim path of every conjunct as a tuple of steps (1.75e9
        # steps, about 14 GB), the flattened operands of every and's key
        # as a sorted tuple (8.7e8 keys), and every and listed under each
        # of its symbols in the search index. The replay passed 17 GB
        # before it read the log. Now a conjunct holds the position of the and above
        # it, the operand sets share their common part, and the index
        # lists the leaf conjuncts only.
        def measure(depth):
            leaves = ["(or (not x%d) y%d)" % (i, i) for i in range(depth)]
            body = leaves[-1]
            for leaf in reversed(leaves[:-1]):
                body = "(and %s %s)" % (leaf, body)
            source = ("".join("(declare-const x%d Bool)(declare-const y%d Bool)" % (i, i) for i in range(depth))
                      + "(assert %s)" % body)
            context = z3.Context()
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            clauses = [[z3.Not(z3.Bool("x%d" % i, context)), z3.Bool("y%d" % i, context)] for i in range(depth)]
            tracemalloc.start()
            try:
                replay = proof_clause_log._Replay(source, fragment, assertions, context)
                # Every leaf is tied by its key, deepest first; no solver.
                with patch.object(replay, "_check", side_effect=AssertionError("unnecessary solver search")):
                    for clause in reversed(clauses):
                        replay.assume(clause)
                candidates = replay._candidate_sources(z3.Or(clauses[0]))
                peak = tracemalloc.get_traced_memory()[1]
            finally:
                tracemalloc.stop()
            self.assertEqual(len(replay.assumption_sources), 2 * depth - 1)
            self.assertEqual(replay.source_parents[:4], [None, 0, 0, 2])
            self.assertEqual(replay.source_sizes[:3], [2 * depth - 1, 1, 2 * depth - 3])
            # One and-elim step per conjunct, however deep.
            self.assertEqual(replay.dag.rule_counts["and-elim"], 2 * depth - 2)
            self.assertEqual(replay.dag.rule_counts["asserted"], 1)
            # The first leaf and the assertion above it; two symbols a leaf.
            self.assertEqual([source[2] for source in candidates], [0, 1])
            self.assertEqual(sum(len(positions) for positions in replay.sources_by_symbol.values()), 2 * depth)
            self.assertLess(len(replay.normalizer.sets.nodes), 60 * depth)
            return peak

        small, large = measure(1000), measure(4000)
        # Four times the depth: four times the memory, not sixteen (12 and
        # 47 MB of Python objects; before, 71 MB and 1,013 MB).
        self.assertLess(large, 6 * small)
        self.assertLess(large, 160 * 2 ** 20)

    def test_and_above_the_solver_limit_is_tied_through_its_leaves(self):
        # Asserting a deeply nested and costs Z3 time and memory that the
        # resource limit of a check does not bound: one implication check
        # from the 41,822 nested ands of QF_IDL PO4-10-PO4 took 24 s and
        # 10 GB inside Z3_solver_assert. An and with more than
        # _CHECKED_CONJUNCTS sources at and below it is never handed to a
        # solver; a clause is tied to it by an unsat core of leaf conjuncts.
        width, limit = 300, 100
        leaves = ["(or p%d q)" % i for i in range(width)]
        leaves[2], leaves[7] = "(not w)", "(or p7 q r)"
        body = leaves[-1]
        for leaf in reversed(leaves[:-1]):
            body = "(and %s %s)" % (leaf, body)
        source = ("".join("(declare-const %s Bool)" % name for name in "c q r s t w".split())
                  + "".join("(declare-const p%d Bool)" % i for i in range(width))
                  + "(assert %s)(assert (or (not p3) s))(assert (not r))(assert (or c w))" % body)
        context = z3.Context()
        c, q, r, s, t, w = z3.Bools("c q r s t w", context)
        p = [z3.Bool("p%d" % i, context) for i in range(width)]
        checked, tracked, cores = [], [], []
        original_check = proof_clause_log._Replay._check
        original_track = z3.Solver.assert_and_track
        original_core = proof_clause_log._Replay._leaf_core

        def check(replay, claim):
            checked.append(sum(1 for _ in proof_clause_log._conjuncts(claim.arg(0))))
            return original_check(replay, claim)

        def track(solver, formula, literal):
            tracked.append(formula.decl().kind())
            return original_track(solver, formula, literal)

        def padded_core(replay, formula, given):
            # The first core comes back with five leaves it does not need,
            # as a core of Z3's may: _leaf_sources has to shrink it.
            core = original_core(replay, formula, given)
            cores.append((len(given), len(core)))
            if len(cores) == 1:
                kept = {position for _, _, position in core}
                core = core + [leaf for leaf in given if leaf[2] not in kept][:5]
            return core

        def assume(literals, candidate=True):
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            replay = proof_clause_log._Replay(source, fragment, assertions, context)
            self.assertEqual(replay.source_sizes[0], 2 * width - 1)
            # Of the ands above the limit only the assertion is a candidate,
            # when the clause shares a symbol with it.
            bound = proof_clause_log._CHECKED_CONJUNCTS
            large = [position for _, _, position in replay._candidate_sources(z3.Or(literals))
                     if replay.source_sizes[position] > bound]
            self.assertEqual(large, [0] if bound == limit and candidate else [])
            checked.clear()
            tracked.clear()
            try:
                with patch.object(proof_clause_log._Replay, "_check", check), \
                        patch.object(z3.Solver, "assert_and_track", track):
                    replay.assume(literals)
            finally:
                # Also of a clause that is rejected: no and above the limit
                # was checked, and no and was tracked.
                self.assertTrue(all(size <= bound for size in checked), checked)
                self.assertNotIn(z3.Z3_OP_AND, tracked)
            return replay.dag.rule_counts

        with patch.object(proof_clause_log, "_CHECKED_CONJUNCTS", limit):
            # Needs the leaf over p7, q, r and the assertion (not r), which
            # shares no symbol with the clause: a core over all leaves, and
            # a lemma over those two, the leaf and-eliminated in 8 steps.
            # (The counts pinned here and below are those of the one
            # smallest core each clause has; which core Z3 returns is its
            # choice, so where there are several the pins are looser.)
            counts = assume([p[7], q])
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 8))
            self.assertEqual(checked, [1])  # the equivalence check of the leaf over p7, q, r
            # Needs the leaf over p3 and q and the second assertion: a core
            # over the leaves sharing a symbol with the clause.
            counts = assume([q, s])
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 4))
            self.assertEqual(checked, [])
            # A core with leaves it does not need is checked again on its
            # own until that stops shrinking it: the same lemma from a
            # first core of seven leaves.
            with patch.object(proof_clause_log._Replay, "_leaf_core", padded_core):
                counts = assume([q, s])
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 4))
            self.assertEqual(cores[1:], [(7, 2), (2, 2)])
            self.assertEqual(cores[0], (width, 2))  # the leaves over q or s: all but (not w), and (or (not p3) s)
            # One leaf implies it.
            counts = assume([p[5], q, t])
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 6))
            # A clause that needs 200 of the 300 leaves, more than a quarter
            # of the assertion's 599 sources: the assertion is the lemma's
            # one source, as when a solver decided it, not 200 leaves.
            counts = assume([q, z3.And(p[8:208])])
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 0))
            # A clause over exactly the symbols of the assertion is not
            # checked for equivalence with it (the symbol sets agree, which
            # below the limit earns the and that check): no check at all,
            # and a lemma over a leaf, any but (not w) implying the clause.
            counts = assume([p[i] for i in range(width) if i != 2] + [q, r, w])
            self.assertEqual(checked, [])
            self.assertEqual((counts["th-lemma"], counts["asserted"]), (1, 1))
            self.assertGreater(counts["and-elim"], 0)
            # A clause that shares no symbol with the large assertion and
            # needs its unit (not w), with (or c w): the one candidate, that
            # small assertion, does not imply it, no and is undecided, and
            # the last resort, which tracked whole assertions, takes the
            # core over the leaves: the unit, and-eliminated in 3 steps,
            # and the small assertion.
            counts = assume([c], candidate=False)
            self.assertEqual(checked, [1])  # the equivalence check of (or c w)
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 2, 3))
            self.assertEqual(len(tracked), width + 3 + 2)  # every leaf, then the core of two again
            # A clause the assertions do not imply is still rejected, by
            # the leaves: the last resort tracks no assertion above the
            # limit (assume checks what was tracked when the replay raises
            # too).
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original assertion"):
                assume([p[9], t])
            self.assertTrue(tracked)
        # Below the limit the assertion, above _LEAF_FIRST_SOURCES, is not
        # checked either when its leaves imply the clause: the same lemma
        # over the leaf (or p5 q).
        counts = assume([p[5], q, t])
        self.assertEqual(checked, [])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 6))
        # With the assertion checked before its leaves, it is checked whole,
        # and implies the clause.
        with patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", proof_clause_log._CHECKED_CONJUNCTS):
            counts = assume([p[5], q, t])
        self.assertEqual(checked, [2 * width - 1])
        self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 0))

    def test_leaves_first_step_has_its_own_solver_and_falls_back_to_the_and(self):
        # Before an and above _LEAF_FIRST_SOURCES is checked, assume looks
        # for leaves that imply the clause (_implying_leaves), over all
        # leaves when those sharing a symbol with the clause do not. That
        # check runs on a solver of its own, not on the search's: a check
        # near the resource limit is decided or not depending on what its
        # solver checked before, and with one solver for both QF_IDL
        # qlock-4-10-9 no longer exported (a core over all leaves that the
        # search finds without the step was cut off, 2026-12-04). A clause
        # whose leaves the search has tried (an and above _CHECKED_CONJUNCTS
        # came first) skips the step, and a step that finds no core leaves
        # the search as it was: the and is checked whole. The input of
        # test_and_above_the_solver_limit_is_tied_through_its_leaves, one
        # assertion of 599 sources.
        width, limit = 300, 100
        leaves = ["(or p%d q)" % i for i in range(width)]
        leaves[2], leaves[7] = "(not w)", "(or p7 q r)"
        body = leaves[-1]
        for leaf in reversed(leaves[:-1]):
            body = "(and %s %s)" % (leaf, body)
        source = ("".join("(declare-const %s Bool)" % name for name in "c q r s t w".split())
                  + "".join("(declare-const p%d Bool)" % i for i in range(width))
                  + "(assert %s)(assert (or (not p3) s))(assert (not r))(assert (or c w))" % body)
        context = z3.Context()
        q, t = z3.Bools("q t", context)
        p = [z3.Bool("p%d" % i, context) for i in range(width)]
        calls, checked = [], []
        original_all = proof_clause_log._Replay._all_leaves_core
        original_leaf = proof_clause_log._Replay._leaf_core
        original_implying = proof_clause_log._Replay._implying_leaves
        original_check = proof_clause_log._Replay._check
        original_solver_check = z3.Solver.check
        solvers = []  # the solvers that checked all leaves, in their order of first use

        def all_leaves_core(replay, formula, first=False):
            used = []

            def solver_check(solver, *assumptions):
                if not any(solver is seen for seen in solvers):
                    solvers.append(solver)
                used.append(next(index for index, seen in enumerate(solvers) if seen is solver))
                return original_solver_check(solver, *assumptions)

            with patch.object(z3.Solver, "check", solver_check):
                result = original_all(replay, formula, first)
            calls.append(("all leaves", first) + tuple(used))
            return result

        def leaf_core(replay, formula, given):
            calls.append(("leaves", len(given)))
            return original_leaf(replay, formula, given)

        def check(replay, claim):
            checked.append(sum(1 for _ in proof_clause_log._conjuncts(claim.arg(0))))
            return original_check(replay, claim)

        def replay_of_source():
            assertions, fragment = proof_certificate.parse_assertions(source, context)
            replay = proof_clause_log._Replay(source, fragment, assertions, context)
            self.assertEqual(replay.source_sizes[0], 2 * width - 1)
            return replay

        def assume(replay, literals):
            calls.clear()
            checked.clear()
            # (or p7 q) is the leaf (or p7 q r) cut under the unit (not r),
            # which _cut_disjunction ties without a solver: off here, so that
            # the solvers' steps are what is tied.
            with patch.object(proof_clause_log._Replay, "_all_leaves_core", all_leaves_core), \
                    patch.object(proof_clause_log._Replay, "_leaf_core", leaf_core), \
                    patch.object(proof_clause_log._Replay, "_check", check), \
                    patch.object(proof_clause_log._Replay, "_cut_disjunction", lambda *_: None):
                return replay.assume(literals)

        replay = replay_of_source()
        # (or p7 q) needs the leaf over p7, q, r and the assertion (not r),
        # which shares no symbol with the clause: the leaves-first step
        # finds no core among the 299 leaves over p7 or q, then one over all
        # leaves on its own solver, and shrinks it. The assertion is not
        # checked; the one check is for equivalence with the leaf over p7,
        # q, r.
        self.assertIsNotNone(assume(replay, [p[7], q]))
        self.assertEqual(checked, [1])
        self.assertEqual(calls, [("leaves", 299), ("all leaves", True, 0), ("leaves", 2)])
        with patch.object(proof_clause_log, "_CHECKED_CONJUNCTS", limit):
            # Above the limit, on the same replay, the search's own try of
            # the leaves ties (or p7 q t) the same way, on another solver
            # (1, not the step's 0).
            self.assertIsNotNone(assume(replay, [p[7], q, t]))
            self.assertEqual(calls, [("leaves", 299), ("all leaves", False, 1), ("leaves", 2)])
            # (or q t) is implied by no assertion. Its leaves are tried once:
            # after the search's try, the ands of 65 to 100 sources below
            # the assertion are checked whole without the step trying them
            # again, and the last resort uses the search's solver.
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original assertion"):
                assume(replay, [q, t])
            self.assertEqual([call for call in calls if call[0] == "leaves"], [("leaves", 299)])
            self.assertEqual({call[1:] for call in calls if call[0] == "all leaves"}, {(False, 1)})
            self.assertTrue(any(limit >= size > proof_clause_log._LEAF_FIRST_SOURCES for size in checked), checked)

        # When the step finds no core (its checks cut off), the assertion
        # is checked whole and implies (or p5 q t), as before the step: a
        # lemma over the assertion.
        def implying_leaves(replay, formula, literals, candidates, first=False):
            calls.append(("implying leaves", first))
            return None if first else original_implying(replay, formula, literals, candidates, first)

        with patch.object(proof_clause_log._Replay, "_implying_leaves", implying_leaves):
            replay = replay_of_source()
            self.assertIsNotNone(assume(replay, [p[5], q, t]))
            self.assertEqual(calls, [("implying leaves", True)])
            self.assertEqual(checked, [2 * width - 1])
            counts = replay.dag.rule_counts
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 0))
            # When that check is cut off too, the search tries the leaves
            # itself and ties the clause to the leaf (or p5 q).
            replay = replay_of_source()
            calls.clear()
            with patch.object(proof_clause_log._Replay, "_check", lambda replay, claim: (z3.unknown, None)):
                self.assertIsNotNone(replay.assume([p[5], q, t]))
            self.assertEqual(calls, [("implying leaves", True), ("implying leaves", False)])
            counts = replay.dag.rule_counts
            self.assertEqual((counts["th-lemma"], counts["asserted"], counts["and-elim"]), (1, 1, 6))

    def test_rewritten_assumptions_are_tied_to_their_assertions(self):
        source = ("(declare-const x Real)(declare-const y Real)"
                  "(assert (and (> x 5.0) (< y 2.0)))(assert (= x (+ y 1.0)))")
        log = """\
(declare-fun x () Real)
(define-const $1 Bool (<= x 5.0))
(assume (not $1))
(declare-fun y () Real)
(define-const $2 Bool (>= y 2.0))
(assume (not $2))
(define-const $3 Real (+ 1.0 y))
(define-const $4 Bool (= x $3))
(assume $4)
(declare-fun farkas (Int Bool Int Bool Int Bool) Proof)
(define-const $5 Bool (not $1))
(define-const $6 Bool (not $2))
(define-const $7 Proof (farkas 1 $4 1 $6 1 $5))
(infer $1 $2 (not $4) $7)
(declare-fun rup () Proof)
(infer rup)
"""
        certificate = self.replay(source, log)
        counts = certificate["rule_counts"]
        self.assertEqual(counts["and-elim"], 2)
        self.assertEqual(counts["rewrite"], 3)
        self.assertEqual(counts["mp"], 3)
        self.assertEqual(counts["th-lemma"], 1)

    def test_split_assertions_use_a_cnf_lemma_and_tautologies_need_no_source(self):
        source = "(declare-const p Bool)(declare-const q Bool)(assert (xor p q))(assert (= p q))"
        log = """\
(declare-fun p () Bool)
(declare-fun q () Bool)
(assume p q)
(assume (not p) (not q))
(assume (not p) q)
(assume p (not q))
(assume (not false))
(assume p (not p))
(declare-fun rup () Proof)
(infer p rup)
(infer q rup)
(infer rup)
"""
        certificate = self.replay(source, log)
        counts = certificate["rule_counts"]
        cnf = [d for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual([d["parameters"] for d in cnf], [["cnf"]])
        self.assertEqual(counts["th-lemma"], 4)
        self.assertEqual(counts["def-axiom"], 2)
        self.assertEqual(counts["lemma"], 3)

    def test_tseitin_hints_are_gate_clauses_and_gates_support_propagation(self):
        source = ("(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
                  "(assert (or p (and q r)))(assert (not p))(assert (not q))")
        log = """\
(declare-fun p () Bool)
(declare-fun q () Bool)
(declare-fun r () Bool)
(define-const $1 Bool (and q r))
(assume p $1)
(assume (not p))
(assume (not q))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $2 Proof (tseitin (not $1) q))
(infer (not $1) q $2)
(declare-fun rup () Proof)
(infer rup)
"""
        certificate = self.replay(source, log)
        counts = certificate["rule_counts"]
        self.assertGreaterEqual(counts["def-axiom"], 1)
        self.assertNotIn("th-lemma", counts)
        self.assertEqual(counts["lemma"], 1)

    def test_real_ite_terms_are_opaque_in_hints_and_get_gate_clauses(self):
        certificate = self.replay(_ITE, _ITE_LOG)
        counts = certificate["rule_counts"]
        self.assertEqual(counts["th-lemma"], 4)  # two farkas and two euf hints
        self.assertEqual(counts["def-axiom"], 2)  # the two ite gate clauses
        ite = [d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_ITE]
        self.assertEqual([(d["name"], d["domain"], d["range"]) for d in ite], [("if", ["Bool", "Real", "Real"], "Real")])
        # A combination that refutes only if the ite were replaced by a branch is not a Farkas proof.
        log = _ITE_LOG.replace("(farkas 1 $29 1 $20 1 $16)", "(farkas 1 $20 1 $16)")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "do not refute"):
            self.replay(_ITE, log)
        # The log's ite must be built from declared symbols like any other term.
        log = _ITE_LOG.replace("(ite p x y)", "(ite q x y)")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "undeclared or fresh symbol"):
            self.replay(_ITE, log)

    def test_congruence_claims_in_euf_hints_are_not_literals(self):
        # Z3 guides its own checker with (cc (= a b)) or (comm (= a b)) proof
        # arguments; the lemma clause consists of the Boolean arguments only.
        claim = ("(declare-fun cc (Bool) Proof)\n(define-const $40 Bool (= $29 $26))\n"
                 "(define-const $41 Proof (cc $40))\n")
        log = _ITE_LOG.replace("(define-const $32 Proof (euf $31 $26))",
                               claim + "(define-const $32 Proof (euf $31 $26 $41 (comm (= $29 $26))))")
        certificate = self.replay(_ITE, log)
        self.assertEqual(certificate["rule_counts"], self.replay(_ITE, _ITE_LOG)["rule_counts"])
        for broken in ["(cc $15)", "(cc $40 $40)", "(cc)"]:
            with self.subTest(broken=broken):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "malformed euf congruence"):
                    self.replay(_ITE, log.replace("(cc $40)", broken))
        # Only euf hints carry claims; in any other literal hint they are not literals either.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "undeclared or fresh symbol"):
            self.replay(_ITE, log.replace("(tseitin $24 $25)", "(tseitin $24 $25 $41)"))

    def test_the_array_solvers_epsilon_index_reads_as_an_input_constant(self):
        certificate = self.replay(_STORE_ELSEWHERE, _STORE_ELSEWHERE_LOG)
        names = {d["name"] for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_UNINTERPRETED}
        self.assertEqual(names, {"a", "b", "i", "j", "e"})
        # The first input constant of the sort by name stands for it: i = epsilon!0 is i = i.
        declarations = certificate["declarations"]
        i = next(index for index, node in enumerate(certificate["nodes"])
                 if declarations[node["declaration"]]["name"] == "i")
        self.assertIn([i, i], [node["arguments"] for node in certificate["nodes"]
                               if declarations[node["declaration"]]["name"] == "="])
        for log, message in [
            (_STORE_ELSEWHERE_LOG.replace("(declare-fun epsilon!0 () Index)",
                                          "(declare-fun epsilon!0 () (Array Index Element))"),
             "index epsilon!0 of a sort without an input constant"),
            (_STORE_ELSEWHERE_LOG.replace("epsilon!0", "delta!0"), "absent from the input: delta!0"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, re.escape(message)):
                    self.replay(_STORE_ELSEWHERE, log)

    def test_uninterpreted_functions_in_the_clause_log(self):
        certificate = self.replay(_UF, _UF_LOG)
        self.assertEqual(certificate["fragment"], "qf_uf")
        counts = certificate["rule_counts"]
        self.assertEqual(counts["th-lemma"], 2)  # the two euf hints, their cc claims dropped
        self.assertEqual(counts["asserted"], 3)
        self.assertNotIn("def-axiom", counts)
        signatures = {(d["name"], tuple(d["domain"]), d["range"]) for d in certificate["declarations"]
                      if d["kind"] == z3.Z3_OP_UNINTERPRETED}
        self.assertEqual(signatures, {("a", (), "U"), ("b", (), "U"), ("c", (), "U"), ("f", ("U",), "U"),
                                      ("g", ("U", "U"), "U"), ("p", ("U",), "Bool")})
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "U", "Proof"})
        equality = [d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_EQ]
        self.assertEqual([tuple(d["domain"]) for d in equality], [("U", "U")])
        for log, message in [
            (_UF_LOG.replace("(declare-fun f (U) U)", "(declare-fun h (U) U)"), "absent from the input"),
            (_UF_LOG.replace("(declare-fun f (U) U)", "(declare-fun f (U U) U)"), "absent from the input"),
            (_UF_LOG.replace("(declare-fun f (U) U)", "(declare-fun f U U)"), "malformed declaration"),
            (_UF_LOG.replace("(declare-sort U 0)", "(declare-sort V 0)"), "sort absent from the input"),
            (_UF_LOG.replace("(declare-sort U 0)", "(declare-sort U 1)"), "malformed sort declaration"),
            (_UF_LOG.replace("(f b)", "(f b a)"), "wrong number of arguments"),
            (_UF_LOG.replace("(g b c)", "(g b $7)"), "ill-sorted application"),
            (_UF_LOG.replace("(g b c)", "(h b c)"), "unsupported operator in the clause log"),
            (_UF_LOG.replace("(define-const $9 U (f b))", "(define-const $9 Bool (f b))"), "has sort U, declared Bool"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_UF, log)
        # The log quotes a sort name the way it quotes symbols; the certificate keeps the bare name.
        quoted = self.replay(re.sub(r"\bU\b", "|my sort|", _UF), re.sub(r"\bU\b", "|my sort|", _UF_LOG))
        self.assertEqual({d["range"] for d in quoted["declarations"]}, {"Bool", "my sort", "Proof"})
        self.assertEqual(quoted["rule_counts"], certificate["rule_counts"])

    def test_several_uninterpreted_sorts_in_the_clause_log(self):
        certificate = self.replay(_UF_TWO_SORTS, _UF_TWO_SORTS_LOG)
        self.assertEqual(certificate["fragment"], "qf_uf")
        # Two euf hints, plus a cnf lemma: Z3 assumed (= (f a2) b) with q already false.
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 3)
        self.assertEqual({tuple(d["parameters"]) for d in certificate["declarations"] if d["name"] == "th-lemma"},
                         {("euf",), ("cnf",)})
        # The certificate keeps every sort name: declarations stay many-sorted.
        signatures = {(d["name"], tuple(d["domain"]), d["range"]) for d in certificate["declarations"]
                      if d["kind"] == z3.Z3_OP_UNINTERPRETED}
        self.assertEqual(signatures, {("a1", (), "A"), ("a2", (), "A"), ("b", (), "B"), ("f", ("A",), "B"),
                                      ("g", ("B", "A"), "A"), ("p", ("B",), "Bool"), ("q", (), "Bool")})
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "A", "B", "Proof"})
        self.assertEqual({tuple(d["domain"]) for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_EQ},
                         {("B", "B")})
        for log, message in [
            (_UF_TWO_SORTS_LOG.replace("(declare-sort A 0)", "(declare-sort C 0)"), "sort absent from the input"),
            (_UF_TWO_SORTS_LOG.replace("(f a1)", "(f b)"), "ill-sorted application"),
            (_UF_TWO_SORTS_LOG.replace("(g b a1)", "(g a1 b)"), "ill-sorted application"),
            (_UF_TWO_SORTS_LOG.replace("(define-const $6 B (f a1))", "(define-const $6 A (f a1))"),
             "has sort B, declared A"),
            (_UF_TWO_SORTS_LOG.replace("(= $6 b)", "(= $6 a1)"), "ill-sorted application"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_UF_TWO_SORTS, log)

    def test_ite_over_the_uninterpreted_sort_in_the_clause_log(self):
        certificate = self.replay(_UF_ITE, _UF_ITE_LOG)
        self.assertEqual(certificate["fragment"], "qf_uf")
        counts = certificate["rule_counts"]
        self.assertEqual(counts["def-axiom"], 2)  # the two ite gate clauses
        self.assertEqual(counts["th-lemma"], 2)   # the two euf hints
        ite = [d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_ITE]
        self.assertEqual([(d["name"], d["domain"], d["range"]) for d in ite], [("if", ["Bool", "U", "U"], "U")])
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "U", "Proof"})
        # The gate clauses are def-axiom nodes, not assumptions and not theory lemmas, so
        # a log that never records them still replays: rup steps find them as gates.
        trimmed = _UF_ITE_LOG.replace("(infer (not p) $19 $21)\n", "").replace("(infer p $20 $22)\n", "")
        self.assertEqual(self.replay(_UF_ITE, trimmed)["rule_counts"], counts)
        # The log's ite must be built from declared symbols with the input's sort.
        for log, message in [
            (_UF_ITE_LOG.replace("(ite p a b)", "(ite q a b)"), "undeclared or fresh symbol"),
            (_UF_ITE_LOG.replace("(ite p a b)", "(ite a a b)"), "ill-sorted application of ite"),
            (_UF_ITE_LOG.replace("(ite p a b)", "(ite p a p)"), "ill-sorted application of ite"),
            (_UF_ITE_LOG.replace("(define-const $9 U (ite p a b))", "(define-const $9 Bool (ite p a b))"),
             "has sort U, declared Bool"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_UF_ITE, log)

    def test_boolean_arguments_in_the_clause_log(self):
        certificate = self.replay(_UF_BOOL_ARGS, _UF_BOOL_ARGS_LOG)
        self.assertEqual(certificate["fragment"], "qf_uf")
        counts = certificate["rule_counts"]
        self.assertEqual(counts["asserted"], 5)
        self.assertEqual(counts["def-axiom"], 1)  # (assume true) is a tautology
        f = [d for d in certificate["declarations"] if d["name"] == "f" and d["kind"] == z3.Z3_OP_UNINTERPRETED]
        self.assertEqual([(d["domain"], d["range"]) for d in f], [(["Bool"], "U")])
        # (= (f true) a) is not an assertion: it is (= (f q) a) under the unit q,
        # tied to both by a cnf lemma; the euf hint becomes the other th-lemma.
        self.assertEqual(sorted(tuple(d["parameters"]) for d in certificate["declarations"] if d["name"] == "th-lemma"),
                         [("cnf",), ("euf",)])
        self.assertEqual(counts["th-lemma"], 2)
        # Without the tautological unit the certificate only loses the def-axiom.
        trimmed = self.replay(_UF_BOOL_ARGS, _UF_BOOL_ARGS_LOG.replace("(assume true)\n", ""))
        self.assertEqual(trimmed["rule_counts"], {k: v for k, v in counts.items() if k != "def-axiom"})
        for log, message in [
            (_UF_BOOL_ARGS_LOG.replace("(f true)", "(f a)"), "ill-sorted application of f"),
            (_UF_BOOL_ARGS_LOG.replace("(f r)", "(f r r)"), "wrong number of arguments"),
            (_UF_BOOL_ARGS_LOG.replace("(define-const $14 U (f r))", "(define-const $14 Bool (f r))"),
             "has sort U, declared Bool"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_UF_BOOL_ARGS, log)

    def test_phantom_literals_of_the_sat_core_are_dropped(self):
        certificate = self.replay(_UF_NEGATIVE_UNIT, _UF_NEGATIVE_UNIT_LOG)
        self.assertEqual(certificate["rule_counts"]["asserted"], 4)
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 2)  # euf, and cnf for (p a) under (not s)
        self.assertFalse([d for d in certificate["declarations"] if d["name"].startswith("k!")])
        # Only nullary Bool constants named k!<n> are phantoms, and only in
        # assumed or deleted clauses: an inference over one is rejected.
        for log, message in [
            (_UF_NEGATIVE_UNIT_LOG.replace("(infer rup)", "(infer k!0 rup)\n(infer rup)"), "undeclared or fresh symbol"),
            (_UF_NEGATIVE_UNIT_LOG.replace("(define-const $7 Bool (p a))", "(define-const $7 Bool (and k!0 (p a)))"),
             "undeclared or fresh symbol"),
            (_UF_NEGATIVE_UNIT_LOG.replace("(declare-fun k!0 () Bool)", "(declare-fun k!0 () U)"),
             "absent from the input"),
            (_UF_NEGATIVE_UNIT_LOG.replace("(declare-fun k!0 () Bool)", "(declare-fun k!0 (Bool) Bool)"),
             "absent from the input"),
            (_UF_NEGATIVE_UNIT_LOG.replace("k!0", "j!0"), "absent from the input"),
            (_UF_NEGATIVE_UNIT_LOG.replace("(assume k!0)", "(assume (not k!0))"), None),
            (_UF_NEGATIVE_UNIT_LOG.replace("(assume k!0)", "(assume k!0 $7)\n(del k!0 $7)"), None),
        ]:
            with self.subTest(message=message, log=log):
                if message is None:
                    self.assertEqual(self.replay(_UF_NEGATIVE_UNIT, log)["rule_counts"], certificate["rule_counts"])
                else:
                    with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                        self.replay(_UF_NEGATIVE_UNIT, log)

    def test_alldiff_clauses_simplified_under_a_unit_are_tied_to_their_sources(self):
        certificate = self.replay(_UF_ITE_ALLDIFF, _UF_ITE_ALLDIFF_LOG)
        declarations = certificate["declarations"]
        hints = [tuple(d["parameters"]) for d in declarations if d["name"] == "th-lemma"]
        self.assertEqual(set(hints), {("cnf",)})
        self.assertEqual(certificate["rule_counts"]["asserted"], 3)
        self.assertNotIn("def-axiom", certificate["rule_counts"])
        # Each cnf lemma negates an unsat core of the assertions, not all of them:
        # (not (= (g c a) a)) follows from the distinct and q alone.
        nodes = certificate["nodes"]
        for index, node in enumerate(nodes):
            if declarations[node["declaration"]]["name"] == "th-lemma":
                clause = nodes[node["arguments"][0]]
                literals = clause["arguments"] if declarations[clause["declaration"]]["name"] == "or" else [clause]
                self.assertLessEqual(len(literals), 3, "cnf lemma %d over all assertions" % index)
        # The empty alldiff clause's literal (not (= c a)) is the negation of an
        # assertion; it stays a literal of the lemma instead of being resolved away.
        empty = [index for index, node in enumerate(nodes)
                 if declarations[node["declaration"]]["name"] == "unit-resolution"
                 and declarations[nodes[node["arguments"][-1]]["declaration"]]["name"] == "false"]
        self.assertTrue(empty)
        # Without q the input is satisfiable and no assertion subset implies the
        # empty clause's literal, so the replay rejects the log instead of guessing.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original assertion"):
            self.replay(_UF_ITE_ALLDIFF.replace("(assert q)\n", ""), _UF_ITE_ALLDIFF_LOG.replace("(assume q)\n", ""))
        # A core check cut off by the resource limit is reported as such, not as a mismatch.
        with patch.object(proof_clause_log, "_RLIMIT", 1):
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "resource limit reached"):
                self.replay(_UF_ITE_ALLDIFF, _UF_ITE_ALLDIFF_LOG)

    def test_deleted_and_repeated_empty_clauses_are_handled(self):
        log = _LRA_LOG.replace("(infer rup)\n", "(del (not $11) (not $17) (not $21))\n(infer rup)\n(infer rup)\n")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not derivable"):
            self.replay(_LRA, log)
        log = _LRA_LOG + "(infer rup)\n"
        certificate = self.replay(_LRA, log)
        self.assertEqual(certificate["rule_counts"]["lemma"], 2)

    def test_raw_assertions_after_an_assumed_empty_clause_read_as_the_input(self):
        # Once an assertion folds to false, Z3 logs the remaining ones
        # unprocessed: Int numerals and to_real coercions in a QF_LRA input
        # (logic ALL), which the reader once failed on ("definition $17 has
        # sort Real, declared Int"). Numerals take the sort of their
        # definition, and to_real of a numeral term is that term over Real,
        # as the input snapshot reads (* (- 2) y) and (* 3 x).
        source = ("(declare-const x Real)(declare-const y Real)(assert (> x 1.0))(assert (= (* 0 y) 1.0))"
                  "(assert (< (+ (* 3 x) (* (- 2) y)) 1.0))")
        log = """\
(declare-fun x () Real)
(define-const $22 Bool (<= x 1.0))
(assume (not $22))
(assume (not false))
(assume)
(declare-fun y () Real)
(define-const $17 Int (- 2))
(define-const $18 Real (to_real $17))
(define-const $19 Real (* $18 y))
(define-const $14 Real (to_real 3))
(define-const $15 Real (* $14 x))
(define-const $20 Real (+ $15 $19))
(define-const $21 Bool (< $20 1.0))
(assume $21)
(declare-fun rup () Proof)
(infer rup)
"""
        certificate = self.replay(source, log)
        self.assertEqual(certificate["fragment"], "qf_lra")
        self.assertNotIn("to_real", json.dumps(certificate["declarations"]))
        self.assertEqual({d["range"] for d in certificate["declarations"]} & {"Int"}, set())
        self.assertEqual(certificate["rule_counts"]["asserted"], 3)  # the raw clause is bound to the input
        # to_real of an Int term other than a numeral term is the injection
        # itself, which an input over both sorts may contain (qf_lira).
        mixed = source.replace("(declare-const y Real)", "(declare-const y Real)(declare-const n Int)").replace(
            "(* (- 2) y)", "(+ (to_real n) y)")
        certificate = self.replay(mixed, log.replace(
            "(define-const $17 Int (- 2))\n(define-const $18 Real (to_real $17))\n(define-const $19 Real (* $18 y))",
            "(declare-fun n () Int)\n(define-const $18 Real (to_real n))\n(define-const $19 Real (+ $18 y))"))
        self.assertEqual(certificate["fragment"], "qf_lira")
        self.assertIn({"kind": z3.Z3_OP_TO_REAL, "name": "to_real", "domain": ["Int"], "range": "Real",
                       "parameters": []}, certificate["declarations"])
        if _z3_available():
            self.assertEqual(proof_certificate.export_clause_log_certificate(source)["fragment"], "qf_lra")

    def test_implied_equality_hints_end_in_a_disequality(self):
        source = ("(declare-const x Real)(declare-const y Real)"
                  "(assert (<= x y))(assert (>= x y))(assert (not (= x y)))")
        log = """\
(declare-fun x () Real)
(declare-fun y () Real)
(define-const $1 Bool (<= x y))
(define-const $2 Bool (>= x y))
(define-const $3 Bool (= x y))
(assume $1)
(assume $2)
(assume (not $3))
(define-const $4 Proof (implied-eq 1 $1 1 $2 1 (not $3)))
(infer (not $1) (not $2) $3 $4)
(infer rup)
"""
        certificate = self.replay(source, log)
        hints = [d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual(hints, [["implied-eq", "1", "1", "1"]])
        malformed = log.replace("(implied-eq 1 $1 1 $2 1 (not $3))", "(implied-eq 1 $1 1 $2 1 $3)")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "must end in an arithmetic disequality"):
            self.replay(source, malformed)

    def test_alldiff_clauses_are_bound_to_original_assertions(self):
        declarations = "(declare-const x Real)(declare-const y Real)(declare-const z Real)"
        source = declarations + "(assert (distinct x y z))(assert (= x y))"
        log = """\
(declare-fun x () Real)
(declare-fun y () Real)
(define-const $1 Bool (= x y))
(define-const $2 Proof (alldiff (not $1)))
(infer (not $1) $2)
(assume $1)
(infer rup)
"""
        certificate = self.replay(source, log)
        hints = [d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"]
        self.assertEqual(hints, [["cnf"]])
        self.assertNotIn("def-axiom", certificate["rule_counts"])
        unrelated = declarations + "(assert (= x y))(assert (>= z 0.0))"
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original"):
            self.replay(unrelated, log)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_root_distinct_clauses_are_logged_as_assumptions(self):
        # A distinct asserted at the root is clausified like any other root
        # assertion, so Z3 logs the clauses as assumptions. Until 2026-10-20
        # they were alldiff inferences, which the native checker trusted
        # without a check (the replay here ties them to the assertions either
        # way). The alldiff hint is left to the two gate clauses of a distinct
        # below the root, which the native checker verifies as tautologies.
        z3_executable = proof_certificate.default_z3_executable()
        declarations = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)"
        negated = (declarations + "(assert (not (distinct a b c)))"
                   "(assert (not (= a b)))(assert (not (= a c)))(assert (not (= b c)))")
        log = proof_clause_log.run_clause_log(z3_executable, negated)
        self.assertNotIn("alldiff", log)
        assumed = sorted(line for line in log.splitlines() if line.startswith("(assume"))
        self.assertEqual(len(assumed), 4, assumed)
        self.assertRegex(assumed[0], r"^\(assume \$\d+ \$\d+ \$\d+\)$")
        for unit in assumed[1:]:
            self.assertRegex(unit, r"^\(assume \(not \$\d+\)\)$")
        certificate = self.replay(negated, log)
        self.assertEqual(certificate["rule_counts"]["asserted"], 4)
        self.assertNotIn("th-lemma", certificate["rule_counts"])

        positive = "(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (distinct x y z))(assert (= x y))"
        log = proof_clause_log.run_clause_log(z3_executable, positive)
        self.assertNotIn("alldiff", log)
        self.assertIn("(assume (not $", log)
        certificate = self.replay(positive, log)
        self.assertEqual(certificate["rule_counts"]["asserted"], 2)

        below_root = (declarations + "(declare-const p Bool)(assert (or p (distinct a b c)))"
                      "(assert (or (not p) (distinct a b c)))(assert (= a c))")
        log = proof_clause_log.run_clause_log(z3_executable, below_root)
        hints = re.findall(r"\(alldiff ([^)]*)\)", log)
        self.assertEqual(len(hints), 2)
        self.assertTrue(all(len(hint.split()) == 2 for hint in hints), hints)
        certificate = self.replay(below_root, log)
        self.assertEqual(certificate["rule_counts"]["asserted"], 3)
        # The two gate clauses are def-axiom nodes, not cnf lemmas over the assertions.
        self.assertNotIn("th-lemma", certificate["rule_counts"])
        self.assertGreaterEqual(certificate["rule_counts"]["def-axiom"], 2)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_native_checker_verifies_boolean_arguments_and_constant_gates(self):
        # Until 2026-10-28 Z3's own replay sent these euf and tseitin steps to
        # its SMT fallback ("verified-smt"): congruence through (pb (not q))
        # when only q is a literal, and gate clauses over the constants true
        # and false, with complementary literals, or over (ite c a a). The
        # export below checks every step itself either way.
        z3_executable = proof_certificate.default_z3_executable()
        boolean = "(declare-const q Bool)(declare-fun pb (Bool) Bool)"
        predicates = ("(declare-fun r (Bool) Bool)(declare-fun s (Bool Bool) Bool)"
                      "(declare-const b0 Bool)(declare-const b1 Bool)(declare-const b2 Bool)")
        inputs = [
            boolean + "(assert (not q))(assert (pb true))(assert (not (pb (not q))))",
            boolean + "(assert q)(assert (pb (not q)))(assert (not (pb false)))",
            # random_boolean_predicate_instance seeds 68 and 52
            predicates + "(assert (not (ite (s b0 b1) (r b2) (r b1))))(assert (not true))"
            "(assert (or false (not true)))(assert (=> (not false) (s (s b2 b0) true)))"
            "(assert (= b1 (r b2)))(assert (= true b1))(assert (s (not b2) (= false true)))"
            "(assert (not (r (r b2))))(assert (or (not (r b1)) (not b1)))(assert (=> (r b0) (not b1)))",
            predicates + "(assert false)(assert (r (= true b2)))(assert (or (r (r b1)) b2))"
            "(assert (=> (not b0) (not (= (ite b2 b1 false) (s b2 true)))))"
            "(assert (= (r b0) (s (r b0) (not false))))"
            "(assert (or (not (s b1 (s b1 b1))) (r (ite b1 true b1))))(assert (= (not false) (r b0)))"
            "(assert false)(assert b2)(assert (or (r (not b1)) b2))",
        ]
        for source in inputs:
            with self.subTest(source=source):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertRegex(log, r"\((euf|tseitin) ")
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "proof.log"
                    path.write_text(log, encoding="utf-8")
                    replay = subprocess.run([z3_executable, "-smt2", str(path)], capture_output=True, text=True)
                totals = [line for line in replay.stdout.splitlines() if line.startswith("(proofs")]
                self.assertTrue(totals, replay.stdout)
                self.assertNotIn("(verified-smt", replay.stdout)
                self.assertNotRegex(totals[-1], r" -\w", totals[-1])
                self.replay(source, log)

    def test_native_checker_verifies_arithmetic_axioms(self):
        # Until 2026-10-29 Z3's own replay had no checker for the arithmetic
        # solver's axioms, logged with a bare arith hint, and sent every one to
        # its SMT fallback: the div and mod identity and bounds for a numeral
        # divisor, the two abs cases, and q * (p / q) = p for a numeral q (its
        # false q = 0 literal shows up as a leading true). The export below
        # checks every step itself either way.
        z3_executable = proof_certificate.default_z3_executable()
        inputs = [
            # random_division_instance seed 69 of test_proof_to_lean_lia.py, the
            # only input here whose log has the abs cases (the solver rewrites
            # abs away in smaller ones)
            "(declare-const x0 Int)(declare-const x1 Int)(declare-const x2 Int)(declare-const x3 Int)"
            "(assert (= (+ (* -3 x1) 0) 1))"
            "(assert (not (and (> (+ (* -1 x3) (* -2 (div (+ x2 x0) 3)) 0) -1) (= (+ (* -2 x1) 0) -2))))"
            "(assert (or (>= (+ (* 3 x0) (* -3 (div x1 -3)) 0) -2) (< (+ (* -2 x2) 0) 5)))"
            "(assert (or (>= (+ (* -3 x3) (* 1 x0) (* -2 x1) 0) -1) (< (+ (* -2 x1) (* 1 x2) (* 3 x3) 0) 5)))"
            "(assert (> (+ (* 1 x3) (* -3 x0) (* -2 (div x2 3)) 0) -2))"
            "(assert (= (+ (* -1 (div x1 4)) (* -3 (div (+ x0 x1) 3)) 0) 3))"
            "(assert (= (+ (* 1 x0) 0) -4))(assert (= (+ (* -2 x3) 0) 3))"
            "(assert (>= (+ (* 1 (abs x0)) (* 1 (mod x1 -3)) 0) -4))(assert (>= (+ (* 3 x0) 0) -4))",
            "(declare-const x Int)(declare-const y Int)"
            "(assert (< (+ (* 2 (abs x)) y) 1))(assert (> y 0))(assert (> (mod x 3) 0))",
            "(declare-fun f (Real) Real)(declare-const r Real)"
            "(assert (= 2.0 (/ 3.0 2.0)))(assert (= (f (/ 1.0 2.0)) (+ r r)))",
            # lia_rem of test_proof_to_lean_lia.py: the two rem axioms per term
            # (rem u k) = (mod u k) under k >= 0 and (rem u k) = -(mod u k)
            # otherwise; until 2026-10-31 the one whose guard is false fell back
            # (280 steps in the 37 unsat logs of random_remainder_instance
            # seeds 1 to 40)
            "(declare-const x Int)(declare-const y Int)"
            "(assert (> (rem (+ x y) (- 3)) 0))(assert (> (rem (+ x y) 3) 0))(assert (= (mod (+ x y) 3) 1))",
        ]
        for index, source in enumerate(inputs):
            with self.subTest(source=source):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertRegex(log, r"\(arith ")
                if index == 0:
                    # the case (abs x0) = x0, which only an abs axiom introduces
                    absolute = re.search(r"\(define-const (\$\d+) Int \(abs x0\)\)", log)
                    self.assertIsNotNone(absolute, log)
                    self.assertIn("Bool (= %s x0))" % absolute.group(1), log)
                if index == 3:
                    # both signs of the divisor, each with its rem = -mod case
                    for divisor in ("3", "(- 3)"):
                        rem = re.search(r"\(define-const (\$\d+) Int \(rem (\$\d+) %s\)\)" % re.escape(divisor), log)
                        self.assertIsNotNone(rem, log)
                        mod = re.search(r"\(define-const (\$\d+) Int \(mod %s %s\)\)" % (
                            re.escape(rem.group(2)), re.escape(divisor)), log)
                        self.assertIsNotNone(mod, log)
                        negated = re.search(r"\(define-const (\$\d+) Int \(- %s\)\)" % re.escape(mod.group(1)), log)
                        self.assertIsNotNone(negated, log)
                        self.assertIn("Bool (= %s %s))" % (rem.group(1), negated.group(1)), log)
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "proof.log"
                    path.write_text(log, encoding="utf-8")
                    replay = subprocess.run([z3_executable, "-smt2", str(path)], capture_output=True, text=True)
                totals = [line for line in replay.stdout.splitlines() if line.startswith("(proofs")]
                self.assertTrue(totals, replay.stdout)
                self.assertNotIn("(verified-smt", replay.stdout)
                self.assertRegex(totals[-1], r" \+arith \d+")
                self.assertNotRegex(totals[-1], r" -\w", totals[-1])
                self.replay(source, log)

    def test_one_argument_xor_is_built_with_its_gate_clauses(self):
        context = z3.Context()
        p = z3.Bool("p", ctx=context)
        unary = proof_clause_log._unary_xor(p)
        self.assertEqual((unary.decl().kind(), unary.num_args()), (z3.Z3_OP_XOR, 1))
        self.assertTrue(z3.eq(z3.simplify(unary), p))  # Z3 reads (xor p) as p
        certificate = self.replay(UNARY_XOR_GATES, UNARY_XOR_GATES_LOG)
        self.assertEqual(certificate["rule_counts"]["asserted"], 3)
        self.assertEqual(certificate["rule_counts"]["def-axiom"], 2)
        self.assertNotIn("th-lemma", certificate["rule_counts"])  # the assumed clauses are the assertions
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        xor = [index for index, node in enumerate(nodes)
               if declarations[node["declaration"]]["kind"] == z3.Z3_OP_XOR]
        self.assertEqual([len(nodes[node]["arguments"]) for node in xor], [1])
        gates = [nodes[nodes[index]["arguments"][0]] for index, node in enumerate(nodes)
                 if declarations[node["declaration"]]["name"] == "def-axiom"]
        self.assertTrue(all(declarations[gate["declaration"]]["name"] == "or" and len(gate["arguments"]) == 2
                            for gate in gates))
        # Without the gates the final step is not derivable; a zero-argument
        # xor is rejected.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not derivable"):
            with patch.object(proof_clause_log._Replay, "ensure_gates", lambda self, literal: None):
                self.replay(UNARY_XOR_GATES, UNARY_XOR_GATES_LOG)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "unsupported operator"):
            self.replay(UNARY_XOR_GATES, UNARY_XOR_GATES_LOG.replace("(xor p)", "(xor)"))

    def test_one_argument_builders_make_the_parsers_terms(self):
        # Needs only the bindings: the API over one argument builds the
        # hash-consed term the parser makes for (+ x), (* x), and (distinct x).
        context = z3.Context()
        x = z3.Int("x", ctx=context)
        for head, kind in [("+", z3.Z3_OP_ADD), ("*", z3.Z3_OP_MUL), ("distinct", z3.Z3_OP_DISTINCT)]:
            with self.subTest(head=head):
                term = proof_clause_log._ONE_ARGUMENT_HEADS[head](context, x)
                self.assertEqual((term.decl().kind(), term.num_args()), (kind, 1))
                parsed = z3.parse_smt2_string("(declare-const x Int)(assert (= (%s x) (%s x)))" % (head, head),
                                              ctx=context)[0].arg(0)
                self.assertTrue(term.eq(parsed))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_one_argument_sums_products_and_distincts_after_a_false_assertion(self):
        z3_executable = proof_certificate.default_z3_executable()
        fragments = {"lia": "qf_lia", "lra": "qf_lra", "lira": "qf_lira", "uflia": "qf_uflia",
                     "arrays": "qf_uflia", "uf": "qf_uf"}
        one_argument = re.compile(r"\(define-const \$\d+ \w+ \((\+|\*|distinct) [^ ()]+\)\)")
        for name, source in ONE_ARGUMENT_INPUTS.items():
            with self.subTest(name=name):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertIn("(assume)", log)  # the folded assertion
                logged = {match.group(1) for match in one_argument.finditer(log)}
                self.assertTrue(logged, log)
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"], fragments[name])
                declarations, nodes = certificate["declarations"], certificate["nodes"]
                # The one-argument applications stay nodes of their own.
                built = {declarations[node["declaration"]]["name"] for node in nodes
                         if len(node["arguments"]) == 1}
                self.assertLessEqual(logged, built)
        # A zero-argument sum and a sum of a Boolean are still rejected.
        source = ONE_ARGUMENT_INPUTS["lia"]
        log = proof_clause_log.run_clause_log(z3_executable, source)
        sum_of_one = re.search(r"Int \(\+ (\$\d+)\)\)", log)
        self.assertIsNotNone(sum_of_one, log)
        self.replay(source, log)
        for tampered in ("Int (+))", "Int (+ c))"):
            with self.subTest(tampered=tampered), self.assertRaisesRegex(proof_certificate.ProofExportError,
                                                                           "unsupported operator"):
                self.replay(source, log.replace(sum_of_one.group(0), tampered, 1))

    def assert_no_division_by_zero(self, certificate):
        """The certificate names none of Z3's division-by-zero functions and divides by no zero numeral."""
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        self.assertEqual({d["name"] for d in declarations} & {"/0", "div0", "mod0"}, set())
        for node in nodes:
            declaration = declarations[node["declaration"]]
            if declaration["kind"] in (z3.Z3_OP_DIV, z3.Z3_OP_IDIV, z3.Z3_OP_MOD, z3.Z3_OP_REM):
                divisor = declarations[nodes[node["arguments"][1]]["declaration"]]
                self.assertNotEqual((divisor["kind"], Fraction(divisor["name"]) if divisor["kind"] == z3.Z3_OP_ANUM
                                     else None), (z3.Z3_OP_ANUM, 0))

    def test_clauses_over_a_division_by_zero_are_left_out(self):
        source = ZERO_DIVISION_INPUTS["div"]
        certificate = self.replay(source, _ZERO_DIVISION_LOG)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assert_no_division_by_zero(certificate)
        # Of the six arith clauses the two definitions by div0 and mod0 are
        # left out; the four axioms of the division guarded by (= (- 3) 0)
        # stay, over the input's div and its mod, and Lean proves them.
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 4)
        names = {d["name"] for d in certificate["declarations"] if d["range"] == "Int" and d["domain"]}
        self.assertLessEqual({"div", "mod"}, names)
        # The refutation is the folded assertion, whatever follows it.
        root = certificate["nodes"][certificate["proof"]]
        self.assertEqual(certificate["declarations"][root["declaration"]]["name"], "lemma")
        # Deleting such a clause is ignored as well.
        self.assert_no_division_by_zero(self.replay(source, _ZERO_DIVISION_LOG + "(del $20)\n(del $26)\n"))
        # Only the solver's inferences are left out: an assumed clause over
        # a division by zero is tied to no assertion (no assertion has one),
        # by a definition's name or written out.
        for assumed in ("$20", "$26", "(not $20)", "(= $11 (div0 x $10))", "(= (mod x 0) y)"):
            message = "assumes a clause over a division by zero: %s$" % re.escape(assumed)
            with self.subTest(assumed=assumed), self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                self.replay(source, _ZERO_DIVISION_LOG.replace("(assume $13)", "(assume %s)" % assumed))
        # The replay rejects or leaves out every clause over such a
        # definition before it builds a literal; a term built over one
        # otherwise is rejected by its name.
        terms = proof_clause_log._Terms(z3.Context(), [])
        terms.define("$1", "Int", ["div0", "1", "2"])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, r"uses a term over a division by zero: \$1$"):
            terms.build(["=", "$1", "1"])
        # A clause left out supports no later step: the resolvent of two
        # clauses over div0 is not derivable, and in a trimmed log the
        # clause depending on them is a forward dependency. With the input's
        # div in place of div0 the same log replays (Lean would then refuse
        # the two false axioms).
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not derivable by unit propagation"):
            self.replay(_ZERO_DIVISION_RESOLVENT, _ZERO_DIVISION_RESOLVENT_LOG)
        self.assertEqual(self.replay(_ZERO_DIVISION_RESOLVENT, _ZERO_DIVISION_RESOLVENT_LOG.replace("div0", "div"))
                         ["rule_counts"]["th-lemma"], 2)
        trimmed = _ZERO_DIVISION_RESOLVENT_LOG
        for position, (clause, dependencies) in enumerate([
                ("(assume (not $3)", ""), ("(infer $2 $3 $6", ""), ("(infer (not $2) $3 $7", ""),
                ("(infer $3 rup", " 1 2"), ("(infer rup", " 0 3")]):
            trimmed = trimmed.replace(clause + ")", "(define-const d%d Proof (deps %d%s))\n%s d%d)" % (
                position, position, dependencies, clause, position))
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "forward clause dependency"):
            self.replay(_ZERO_DIVISION_RESOLVENT, trimmed)

    def test_divisions_by_zero_are_recognized_in_log_terms(self):
        context = z3.Context()
        declared = "(declare-fun mod0 (Int) Int)(declare-const x Int)(assert (> (mod0 x) 0))"
        terms = proof_clause_log._Terms(context, z3.parse_smt2_string("(declare-const x Int)(assert (> x 0))",
                                                                      ctx=context))
        own = proof_clause_log._Terms(context, z3.parse_smt2_string(declared, ctx=context))
        for sexpr, expected in [
            (["div0", "x", "$1"], True), (["mod0", "x", "0"], True), (["/0", "x", "0.0"], True),
            (["div", "x", "0"], True), (["mod", "x", "0"], True), (["rem", "x", "0"], True),
            (["/", "x", "0.0"], True), (["/", "x", "0"], True), (["mod", "x", "00"], True),
            (["=", ["+", "x", ["mod", "x", "0"]], "x"], True), (["not", ["=", "x", ["div0", "x", "x"]]], True),
            # A nonzero divisor, a zero dividend, a divisor that is a term.
            (["div", "x", "10"], False), (["mod", "x", "0.5"], False), (["div", "0", "x"], False),
            (["mod", "x", ["-", "0"]], False), (["rem", "x", "x"], False), (["+", "x", "0"], False),
            ("div0", False), ("0", False), ([], False),
        ]:
            with self.subTest(sexpr=sexpr):
                self.assertEqual(terms.divides_by_zero(sexpr), expected)
        # Definitions and hints over one carry it; the definition is not built.
        terms.define("$1", "Int", ["mod0", "x", "0"])
        terms.define("$2", "Bool", ["=", "x", "$1"])
        terms.define("$3", "Bool", [">=", "x", "0"])
        terms.define("$4", "Proof", ["arith", "$2"])
        terms.define("$5", "Proof", ["arith", "$3"])
        self.assertEqual(terms.zero_divisions, {"$1", "$2"})
        self.assertEqual(set(terms.defined), {"$3"})
        self.assertEqual([terms.divides_by_zero(clause) for clause in (["$3", "$4"], ["$3", "$5"], ["$2", "rup"])],
                         [True, False, True])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "duplicate definition"):
            terms.define("$1", "Int", "x")
        # A function the input declares under one of the names, with another
        # signature, is its own; Z3's binary mod0 next to it still is not.
        self.assertFalse(own.divides_by_zero(["mod0", "x"]))
        self.assertTrue(own.divides_by_zero(["mod0", "x", "0"]))
        self.assertTrue(own.divides_by_zero(["mod0", "x", "1"]))
        # A binary one is told from Z3's by the sorts of the arguments.
        binary = proof_clause_log._Terms(context, z3.parse_smt2_string(
            "(declare-sort U 0)(declare-fun div0 (U U) U)(declare-fun mod0 (Int U) Int)(declare-const a U)"
            "(declare-const x Int)(assert (= (div0 a a) a))(assert (> (mod0 x a) x))", ctx=context))
        binary.define("$1", "Int", ["-", "3"])
        for sexpr, expected in [
            (["div0", "a", "a"], False), (["div0", "a", ["div0", "a", "a"]], False), (["mod0", "x", "a"], False),
            (["mod0", ["+", "x", "$1"], "a"], False),
            (["div0", "x", "$1"], True), (["mod0", "x", "0"], True), (["div0", "x", "a"], True),
            (["mod0", "a", "a"], True), (["=", "a", ["div0", "a", ["div0", "x", "x"]]], True),
            # Arguments that do not build decide nothing: the walk goes on
            # into them, and building the term reports them.
            (["div0", "a", "b"], False), (["div0", ["div0", "x", "$1"], "a"], True),
            (["mod0", ["mod", "x", "0"], "a"], True),
        ]:
            with self.subTest(sexpr=sexpr):
                self.assertEqual(binary.divides_by_zero(sexpr), expected)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "undeclared or fresh symbol: b"):
            binary.build(["div0", "a", "b"])

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_divisions_by_constant_expressions_after_a_false_assertion(self):
        z3_executable = proof_certificate.default_z3_executable()
        zero_division = re.compile(r"\((?:div0|mod0) |\((?:div|mod|rem) \S+ 0\)")
        logged = set()
        for name, source in ZERO_DIVISION_INPUTS.items():
            with self.subTest(name=name):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertIn("(assume)", log)  # the folded assertion
                found = {match.group(0).split()[0][1:] for match in zero_division.finditer(log)}
                self.assertTrue(found, log)
                logged |= found
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"],
                                 "qf_uflia" if name in ("applications", "abs") else "qf_lia")
                self.assert_no_division_by_zero(certificate)
                # The guarded axioms of the divisions stay.
                self.assertGreaterEqual(certificate["rule_counts"]["th-lemma"], 3)
                # The log is replayed as it is: a longer one is trimmed to
                # the folded assertion, and nothing of this is met.
                self.assertLess(len(log), proof_clause_log._TRIM_THRESHOLD)
        self.assertEqual(logged, {"div0", "mod0", "mod", "rem"})
        # When no assertion folds to false the rewriter makes the divisor a
        # numeral before the solver meets it: nothing is left out.
        live = "(declare-const x Int)(assert (= (div x (- 3)) 2))(assert (> x 0))"
        self.assertIsNone(zero_division.search(proof_clause_log.run_clause_log(z3_executable, live)))
        # A Real division by a constant expression is simplified by the
        # solver itself, also after a false assertion.
        real = ("(declare-const u Real)(declare-const c Bool)(assert (= c (not c)))"
                "(assert (= (/ u (- 3.0)) (/ u (+ 1.0 2.0))))")
        self.assertNotIn("/0", proof_clause_log.run_clause_log(z3_executable, real))
        self.assertEqual(proof_certificate.export_clause_log_certificate(real)["fragment"], "qf_lra")
        # Symbols the input declares under the names of Z3's functions are
        # its own: a unary mod0 next to the solver's binary one, whose
        # clause is left out, and Boolean constants in inferred clauses.
        function = ("(declare-fun mod0 (Int) Int)(declare-const x Int)(declare-const c Bool)(assert (= c (not c)))"
                    "(assert (> (mod0 (div x (- 3))) (mod0 x)))")
        self.assertIn("(mod0 x 0)", proof_clause_log.run_clause_log(z3_executable, function))
        certificate = proof_certificate.export_clause_log_certificate(function)
        self.assertEqual([d["domain"] for d in certificate["declarations"] if d["name"] in ("mod0", "div0")],
                         [["Int"]])
        # A binary function of the input under such a name is applied in
        # the log next to the solver's own, whose clauses alone are left out
        # (until 2026-11-12: "ill-sorted application of div0").
        for name, (source, function, domain) in ZERO_DIVISION_NAMESAKE_INPUTS.items():
            with self.subTest(name=name):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertIn("(declare-fun %s (%s) " % (function, " ".join(domain)), log)
                applications = set(re.findall(r"\(%s (\S+) " % function, log))
                self.assertLessEqual({"a", "x"} if domain[0] == "U" else {"x"}, applications)
                self.assertRegex(log, r"\(%s x (?:0|\$\d+)\)" % function)  # the solver's
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"], "qf_uflia")
                self.assertEqual([d["domain"] for d in certificate["declarations"] if d["name"] in ("mod0", "div0")],
                                 [domain])
                self.assertGreaterEqual(certificate["rule_counts"]["th-lemma"], 3)
        constants = ("(declare-const mod0 Bool)(declare-const div0 Bool)(declare-const p Bool)"
                     "(assert (or mod0 div0 p))(assert (or (not mod0) p))(assert (or (not div0) p))(assert (not p))")
        self.assertRegex(proof_clause_log.run_clause_log(z3_executable, constants), r"\(infer [^\n]*(mod0|div0)")
        certificate = proof_certificate.export_clause_log_certificate(constants)
        self.assertEqual(sorted(d["name"] for d in certificate["declarations"] if d["name"] in ("mod0", "div0")),
                         ["div0", "mod0"])

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_decided_ite_gates_after_a_false_assertion_have_a_false_guard_and_reconstruct(self):
        import proof_to_lean  # the reconstructor, without a Lean run
        z3_executable = proof_certificate.default_z3_executable()
        lemma = re.compile(r"private theorem def_axiom_\d+ [^\n]*\n    : [^\n]* :=\n"
                           r"  \(fun \(_hc : [^\n]*\) => [^\n]*\) True\.intro\n")
        for name, (source, decided) in DECIDED_ITE_INPUTS.items():
            with self.subTest(name=name):
                log = proof_clause_log.run_clause_log(z3_executable, source)
                self.assertIn("(assume)", log)
                self.assertLess(len(log), proof_clause_log._TRIM_THRESHOLD)  # replayed as it is
                gates = re.findall(r"Proof \(tseitin false (\$\d+)\)\)", log)
                if decided:
                    # The gate (or false (= (ite true a b) a)), over the
                    # condition true itself or a negation Z3 logs by name.
                    self.assertTrue(gates, log)
                    self.assertRegex(log, r"\(ite (?:true|\$\d+) ")
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertGreaterEqual(certificate["rule_counts"]["def-axiom"], 1)
                # The reconstructor proves that gate from the case that
                # holds (until 2026-11-12: "invalid def-axiom clause"); Lean
                # checks the lemma in test_proof_to_lean_arith.py.
                self.assertEqual(bool(lemma.search(proof_to_lean.reconstruct(source, certificate))), decided)

    def test_distinct_gate_clauses_become_def_axioms(self):
        def distinct_gates(certificate):
            declarations, nodes = certificate["declarations"], certificate["nodes"]

            def name(node):
                return declarations[nodes[node]["declaration"]]["name"]

            def mentions_distinct(literal):
                literal = nodes[literal]["arguments"][0] if name(literal) == "not" else literal
                return name(literal) == "distinct"

            return [index for index, node in enumerate(nodes) if name(index) == "def-axiom"
                    and any(mentions_distinct(literal) for literal in nodes[node["arguments"][0]]["arguments"])]

        certificate = self.replay(_UF_DISTINCT_GATES, _UF_DISTINCT_GATES_LOG)
        self.assertEqual(len(distinct_gates(certificate)), 2)
        self.assertNotIn("th-lemma", certificate["rule_counts"])
        self.assertEqual(certificate["rule_counts"]["asserted"], 3)
        # Either orientation of a disjunct equates the pair.
        flipped = _UF_DISTINCT_GATES_LOG.replace("(define-const $16 Bool (= b c))", "(define-const $16 Bool (= c b))")
        self.assertEqual(self.replay(_UF_DISTINCT_GATES, flipped)["rule_counts"], certificate["rule_counts"])
        # Any other alldiff clause is never a def-axiom: it is tied to the
        # assertions like a root distinct (here by a cnf lemma over an unsat
        # core, since the input is unsatisfiable). A positive clause missing
        # the pair (a, c), a disjunct that is no pair, a three-literal clause.
        for tampered in [
            _UF_DISTINCT_GATES_LOG.replace("(define-const $14 Bool (or $15 $13 $16))", "(define-const $14 Bool (or $15 $16))"),
            _UF_DISTINCT_GATES_LOG.replace("(define-const $14 Bool (or $15 $13 $16))",
                                           "(define-const $30 Bool (= a a))\n(define-const $14 Bool (or $15 $13 $16 $30))"),
            _UF_DISTINCT_GATES_LOG.replace("(define-const $27 Proof (alldiff $9 $14))\n(infer $9 $14 $27)",
                                           "(declare-fun alldiff (Bool Bool Bool) Proof)\n"
                                           "(define-const $27 Proof (alldiff $9 $15 $13))\n(infer $9 $15 $13 $27)"),
        ]:
            with self.subTest(tampered=tampered):
                replayed = self.replay(_UF_DISTINCT_GATES, tampered)
                self.assertLess(len(distinct_gates(replayed)), 2)
                hints = {tuple(d["parameters"]) for d in replayed["declarations"] if d["name"] == "th-lemma"}
                self.assertEqual(hints, {("cnf",)})

    def test_bad_hints_and_logs_are_rejected(self):
        cases = [
            (_LRA_LOG.replace("(farkas 1 $11 2 $17 1 $21)", "(farkas 1 $11 1 $17 1 $21)"), "do not refute"),
            (_LRA_LOG.replace("(assume $23)\n", "(assume $23)\n(infer (not $23) rup)\n"), "not derivable"),
            (_LRA_LOG.replace("(declare-fun z () Real)", "(declare-fun w () Real)"), "absent from the input"),
            (_LRA_LOG.replace("(farkas 1 $11 2 $17 1 $21)", "(simplex 1 $11)"), "unsupported clause-log hint"),
            # A lemma of the nonlinear solver the refutation uses (see
            # test_proof_to_lean_nonlinear.py for one it does not use).
            (_LRA_LOG.replace("(farkas 1 $11 2 $17 1 $21)", "(nla 1 $11)"),
             "lemma of the nonlinear solver, which is not certified: nla"),
            ("(assume $9)", "undeclared or fresh symbol"),
        ]
        for log, message in cases:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    self.replay(_LRA, log)

    def test_contradictions_outside_the_log_are_tied_to_the_assertions(self):
        # Without the final rup step, propagation still closes the database.
        certificate = self.replay(_LRA, _LRA_LOG.replace("(infer rup)\n", ""))
        self.assertEqual(certificate["rule_counts"]["lemma"], 1)
        # An empty log: the contradiction was found while asserting.
        source = "(declare-const p Bool)(assert p)(assert (not p))"
        certificate = self.replay(source, "")
        self.assertEqual(certificate["fragment"], "propositional")
        self.assertEqual([d["parameters"] for d in certificate["declarations"] if d["name"] == "th-lemma"],
                         [["cnf"]])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original"):
            self.replay("(declare-const p Bool)(assert p)", "")

    def test_unrelated_assumptions_are_rejected(self):
        source = "(declare-const x Real)(assert (>= x 1.0))"
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "does not match any original"):
            self.replay(source, "(declare-fun x () Real)\n(define-const $1 Bool (<= x 5.0))\n(assume $1)\n")

    def test_log_terms_are_parsed_exactly(self):
        self.assertEqual(proof_clause_log._number("5"), 5)
        self.assertEqual(proof_clause_log._number(["-", ["/", "13.0", "2.0"]]), Fraction(-13, 2))
        with self.assertRaises(proof_certificate.ProofExportError):
            proof_clause_log._number(["/", "1.0", "0.0"])
        commands = proof_clause_log._sexpressions("(a (b c) |d e|) ; comment\n(f)")
        self.assertEqual(commands, [["a", ["b", "c"], "|d e|"], ["f"]])
        with self.assertRaises(proof_certificate.ProofExportError):
            proof_clause_log._sexpressions("(a (b)")

    def test_logged_abs_is_rebuilt_as_the_input_abs(self):
        # z3py's Abs builds (ite (> t 0) t (- t)); a logged (abs t) must be
        # the abs application itself, the same term as the input's.
        for sort in ("Int", "Real"):
            with self.subTest(sort=sort):
                context = z3.Context()
                source = "(declare-const x %s)(assert (< (abs x) (- 1)))" % sort
                assertions = z3.parse_smt2_string(source, ctx=context)
                terms = proof_clause_log._Terms(context, list(assertions))
                built = terms.build(["abs", "x"])
                self.assertEqual(built.decl().kind(), z3.Z3_OP_ABS)
                self.assertTrue(built.eq(assertions[0].arg(0)), built)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_executable_export_and_cli(self):
        certificate = proof_certificate.export_clause_log_certificate(_LRA)
        self.assertEqual(certificate["fragment"], "qf_lra")
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 1)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "sat: no unsat proof"):
            proof_certificate.export_clause_log_certificate(
                "(declare-const x Real)(assert (> x 1.0))")
        # Ignored options, a check-sat-using tactic, and output queries never
        # reach the executable; the log is produced under the exporter's own
        # options and the certificate keeps the source verbatim.
        certificate = proof_certificate.export_clause_log_certificate(_CONFIGURED)
        self.assertEqual(certificate["fragment"], "propositional")
        self.assertEqual(certificate["source_smt2"], _CONFIGURED)
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--core", "clause-log", "-"],
            input=_CONFIGURED, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["source_smt2"], _CONFIGURED)
        # A negated unit used to make the frontend's tactic preamble log the
        # core's internal true variable as the phantom k!0; with the preamble
        # bypassed the raw log assumes the unit itself (the replay still drops
        # clauses over such phantom constants, see
        # test_phantom_literals_of_the_sat_core_are_dropped).
        log = proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(),
                                              proof_certificate._assertion_commands(_UF_NEGATIVE_UNIT))
        self.assertIn("(assume (not s))", log)
        self.assertNotIn("k!", log)
        certificate = proof_certificate.export_clause_log_certificate(_UF_NEGATIVE_UNIT)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertNotIn("k!", json.dumps(certificate))
        # Boolean input through the clause log, selected explicitly.
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--core", "clause-log", "-"],
            input=_CONTRADICTION, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["fragment"], "propositional")
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "-"],
            input=_LRA, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["fragment"], "qf_lra")
        # Predicates over Bool alone: --core auto takes the clause log like for
        # any other theory input (euf hints), --core legacy the proof object.
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "-"],
            input=_BOOLEAN_PREDICATES, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        certificate = json.loads(result.stdout)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertIn("th-lemma", certificate["rule_counts"])
        self.assertNotIn("monotonicity", certificate["rule_counts"])
        self.assertNotIn("!", json.dumps(certificate["declarations"]))
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--core", "legacy", "-"],
            input=_BOOLEAN_PREDICATES, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        certificate = json.loads(result.stdout)
        self.assertIn("monotonicity", certificate["rule_counts"])
        self.assertNotIn("th-lemma", certificate["rule_counts"])

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_frontend_tactic_preamble_is_bypassed(self):
        # For a non-incremental check-sat the frontend's combined solver runs
        # the tactic of the input's logic before either core. Its elim-uncnstr
        # pass replaces a subterm whose variable occurs nowhere else by a fresh
        # k!N constant (the smt core's proof names it by intro-def), and its
        # passes Ackermannize predicates over Bool alone; neither can be tied
        # to the input. Both exporters send the assertions to the core directly.
        bypass = "(set-option :combined_solver.ignore_solver1 true)\n"
        self.assertTrue(proof_certificate._NO_PREPROCESSING.startswith(bypass))
        z3_executable = proof_certificate.default_z3_executable()
        for source, fragment in ((_SINGLE_OCCURRENCE, "qf_uflra"), (_BOOLEAN_PREDICATES, "qf_uf")):
            with self.subTest(source=source):
                commands = proof_certificate._assertion_commands(source)
                with patch.object(proof_clause_log, "_NO_PREPROCESSING",
                                  proof_certificate._NO_PREPROCESSING.replace(bypass, "")):
                    tactic_log = proof_clause_log.run_clause_log(z3_executable, commands)
                # This half pins Z3's preamble (elim-uncnstr, Ackermannization),
                # not the exporter: if it fails, the preamble no longer rewrites
                # this input and the bypass needs a new witness.
                self.assertTrue("!" in tactic_log or "(infer" not in tactic_log,
                                "the tactic preamble (elim-uncnstr / Ackermannization) left the input's symbols "
                                "intact; pick another witness for the bypass:\n" + tactic_log)
                log = proof_clause_log.run_clause_log(z3_executable, commands)
                self.assertIn("(infer", log)
                self.assertNotIn("!", log)
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"], fragment)
                self.assertIn("th-lemma", certificate["rule_counts"])
                self.assertNotIn("!", json.dumps(certificate["declarations"]))
        # The same input through the smt core: the default solver's proof has
        # the intro-def step, the exporter's has none.
        context = z3.Context(proof=True)
        solver = z3.Solver(ctx=context)
        solver.add(z3.parse_smt2_string(_SINGLE_OCCURRENCE, ctx=context))
        self.assertEqual(solver.check(), z3.unsat)
        self.assertIn("intro-def", solver.proof().sexpr())
        certificate = proof_certificate.export_certificate(_SINGLE_OCCURRENCE)
        self.assertEqual(certificate["fragment"], "qf_uflra")
        self.assertNotIn("intro-def", certificate["rule_counts"])
        self.assertIn("monotonicity", certificate["rule_counts"])
        self.assertNotIn("!", json.dumps(certificate["declarations"]))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_executable_exports_integer_arithmetic_with_uninterpreted_functions(self):
        # QF_UFLIA through the clause log: the sort name is kept, the functions
        # keep their Int arguments and results, numerals are Int, and the
        # integer solver's hints appear next to the euf congruences (the
        # gcd conflict through (f (g a)) is a cut, kept without coefficients).
        certificate = proof_certificate.export_clause_log_certificate(_UFLIA)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        declarations = certificate["declarations"]
        self.assertEqual({d["range"] for d in declarations}, {"Bool", "Int", "U", "Proof"})
        self.assertEqual({(d["name"], tuple(d["domain"]), d["range"]) for d in declarations
                          if d["kind"] == z3.Z3_OP_UNINTERPRETED},
                         {("a", (), "U"), ("b", (), "U"), ("x", (), "Int"), ("y", (), "Int"),
                          ("f", ("Int",), "Int"), ("g", ("U",), "Int"), ("h", ("Int",), "U"), ("q", ("Int",), "Bool")})
        self.assertTrue(all(Fraction(d["name"]).denominator == 1 for d in declarations if d["kind"] == z3.Z3_OP_ANUM))
        hints = {}
        for declaration in declarations:
            if declaration["name"] == "th-lemma":
                hints.setdefault(declaration["parameters"][0], []).append(declaration["parameters"][1:])
        self.assertLessEqual({"cut", "euf", "farkas"}, set(hints))
        self.assertEqual(hints["cut"], [[]])
        self.assertTrue(all(Fraction(c) > 0 for c in sum(hints["farkas"], [])))
        # --core auto takes the clause log; --core legacy the proof object.
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "-"],
            input=_UFLIA, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["fragment"], "qf_uflia")
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--core", "legacy", "-"],
            input=_UFLIA, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        certificate = json.loads(result.stdout)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        self.assertIn("monotonicity", certificate["rule_counts"])  # the legacy core's congruences
        self.assertEqual({d["range"] for d in certificate["declarations"]}, {"Bool", "Int", "U", "Proof"})

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_wide_distincts_are_clausified_pairwise_under_proofs(self):
        # Above 32 arguments the sat.smt core encoded a root distinct over a
        # fresh sort and function (distinct-elems, dist-f, and an at-least-2
        # constraint for a negated one), which the replay rejects ("declares
        # a sort absent from the input"): every such input failed to export.
        # With proofs it now logs the pairwise clauses at any width.
        z3_executable = proof_certificate.default_z3_executable()
        for count, sort, negated, fragment in ((33, "U", False, "qf_uf"), (40, "Int", False, "qf_lia"),
                                               (33, "Int", True, "qf_lia"), (33, "U", True, "qf_uf")):
            with self.subTest(count=count, sort=sort, negated=negated):
                source = wide_distinct_source(count, sort, negated)
                log = proof_clause_log.run_clause_log(z3_executable, proof_certificate._assertion_commands(source))
                self.assertNotIn("distinct-elems", log)
                self.assertNotIn("dist-f", log)
                assumed = [line for line in log.splitlines() if line.startswith("(assume")]
                pairs = count * (count - 1) // 2
                if negated:
                    # One clause of every pair's equality.
                    self.assertEqual(max(line.count("$") for line in assumed), pairs)
                else:
                    # One disequality per pair.
                    self.assertGreaterEqual(len(assumed), pairs)
                certificate = proof_certificate.export_clause_log_certificate(source)
                self.assertEqual(certificate["fragment"], fragment)
                self.assertLessEqual({d["range"] for d in certificate["declarations"]},
                                     {"Bool", "Int", "U", "Proof"})


_DEPENDENCY_LOG = """\
(declare-fun p () Bool)
(declare-fun q () Bool)
(declare-fun rup () Proof)
(define-const d0 Proof (deps 0))
(define-const d1 Proof (deps 1))
(define-const d2 Proof (deps 2))
(define-const d3 Proof (deps 3 4))
(define-const d4 Proof (deps 4 0 1))
(define-const d5 Proof (deps 5 3))
(assume p d0)
(assume (not p) d1)
(assume q d2)
(infer rup d3)
(infer rup d4)
(infer rup d5)
"""


class TestClauseLogDependencies(unittest.TestCase):
    def test_dependency_core_orders_forward_references_and_keeps_assertion_roots(self):
        core = proof_clause_log._dependency_core(_DEPENDENCY_LOG)
        self.assertNotIn("(assume q", core)
        self.assertLess(core.index("(infer rup d4)"), core.index("(infer rup d3)"))
        source = "(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(assert q)"
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, core, context)
        self.assertEqual(len(certificate["assertions"]), 3)
        reachable, pending = set(), certificate["assertions"] + [certificate["proof"]]
        while pending:
            node = pending.pop()
            if node not in reachable:
                reachable.add(node)
                pending.extend(certificate["nodes"][node]["arguments"])
        self.assertEqual(len(reachable), len(certificate["nodes"]))

    def test_dependency_core_keeps_sort_declarations(self):
        # The trimmer prints (declare-sort U 0) before the declarations over
        # U; the core used to reject it, and every trimmed QF_UF log fell back
        # to the untrimmed replay (z3test smtlib-sample NEQ004_size4).
        log = ("(declare-sort U 0)\n(declare-fun a () U)\n(declare-fun b () U)\n(declare-fun rup () Proof)\n"
               "(define-const d0 Proof (deps 0))\n(define-const d1 Proof (deps 1))\n"
               "(define-const d2 Proof (deps 2 0 1))\n"
               "(assume (= a b) d0)\n(assume (not (= a b)) d1)\n(infer rup d2)\n")
        core = proof_clause_log._dependency_core(log)
        self.assertTrue(core.startswith("(declare-sort U 0)\n(declare-fun a () U)\n"))
        source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(assert (= a b))(assert (not (= a b)))"
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, core, context)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertEqual(len(certificate["assertions"]), 2)

    def test_invalid_dependency_graphs_are_rejected(self):
        for bad, message in [
            (_DEPENDENCY_LOG.replace("(deps 4 0 1)", "(deps 4 3)"), "cyclic"),
            (_DEPENDENCY_LOG.replace("(deps 4 0 1)", "(deps 4 99)"), "undefined clause"),
            (_DEPENDENCY_LOG.replace("(deps 4 0 1)", "(deps 4 -1)"), "malformed"),
            (_DEPENDENCY_LOG.replace("(deps 4 0 1)", "(deps 0)"), "duplicate"),
            (_DEPENDENCY_LOG.replace("(infer rup d5)", "(infer p rup d5)"), "final empty"),
        ]:
            with self.subTest(message=message):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_clause_log._dependency_core(bad)

    def test_dependency_core_preserves_quoted_names_and_nested_aliases(self):
        log = _DEPENDENCY_LOG.replace("(assume p d0)", """\
(define-const |base ; ()| Bool p)
(define-const |alias )| Bool (or |base ; ()|))
(define-const |d 7 (| Proof (deps 7))
(assume |alias )| ; ignore unmatched )(
  |d 7 (| )
""").replace("(deps 4 0 1)", "(deps 4 7 1)").replace(
            "(assume q d2)", '(assume (f (g "a"";(" #x0)) d2)')
        core = proof_clause_log._dependency_core(log)
        self.assertIn("(define-const |base ; ()| Bool p)\n"
                      "(define-const |alias )| Bool (or |base ; ()|))\n"
                      "(define-const |d 7 (| Proof (deps 7))\n"
                      "(assume |alias )| |d 7 (|)\n", core)
        self.assertNotIn("(assume (f", core)
        self.assertNotIn("(define-const d0 ", core)

    def test_dependency_core_preserves_symbol_discovery_in_native_dependency_bodies(self):
        log = _DEPENDENCY_LOG.replace("(define-const d0 Proof (deps 0))", """\
(define-const |base alias| Bool p)
(define-const deps Bool |base alias|)
(define-const 00 Bool q)
(define-const d0 Proof (deps 00))""")
        core = proof_clause_log._dependency_core(log)
        self.assertIn("(define-const |base alias| Bool p)\n"
                      "(define-const deps Bool |base alias|)\n"
                      "(define-const 00 Bool q)\n"
                      "(define-const d0 Proof (deps 00))\n", core)

    def test_dependency_core_validates_even_discarded_commands(self):
        for discarded, message in [
            ("(assume (f #z) d2)", "unsupported token"),
            ("(assume (f |bad\\symbol|) d2)", "unsupported token"),
            ("(assume (f q) d2", "unterminated"),
            ("(assume q (d2))", "missing trimmed-log dependency annotation"),
            ("(assume ; d2\n )", "missing trimmed-log dependency annotation"),
        ]:
            with self.subTest(discarded=discarded):
                log = _DEPENDENCY_LOG.replace("(assume q d2)", discarded)
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_clause_log._dependency_core(log)

    def test_dependency_core_validates_even_unused_definitions(self):
        prefix = "(define-const |unused alias| (Array Int Bool) ; definition body follows\n"
        for definition in [
            prefix + ")",
            prefix + "((as const (Array Int Bool)) true) false)",
            "(define-const (unused) Bool true)",
            "(define-const unused Bool (f #z))",
        ]:
            with self.subTest(definition=definition):
                with self.assertRaises(proof_certificate.ProofExportError):
                    proof_clause_log._dependency_core(definition + "\n" + _DEPENDENCY_LOG)

    def test_dependencies_do_not_authorize_invalid_rup(self):
        log = _DEPENDENCY_LOG.replace("(assume (not p) d1)", "(assume q d1)")
        source = "(declare-const p Bool)(declare-const q Bool)(assert p)(assert q)"
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "not derivable"):
            proof_clause_log.build_certificate(source, fragment, assertions,
                                                proof_clause_log._dependency_core(log), context)

    def test_small_logs_do_not_invoke_native_trimming(self):
        with patch.object(proof_clause_log.subprocess, "run", side_effect=AssertionError("native trimming")):
            self.assertEqual(proof_clause_log.trim_clause_log("unused", _LRA_LOG), _LRA_LOG)

    def test_logs_of_a_few_kilobytes_are_trimmed(self):
        # Trimming used to start at 1 MB; a 32 KB QF_UF log then certified
        # the whole search, 2,254 nodes against 389 trimmed.
        log = _LRA_LOG + "; padding\n" * (proof_clause_log._TRIM_THRESHOLD // 10)
        self.assertLessEqual(proof_clause_log._TRIM_THRESHOLD, len(log))
        self.assertLess(len(log), 16384)
        trimmed = subprocess.CompletedProcess([], 0, _DEPENDENCY_LOG, "")
        with patch.object(proof_clause_log.subprocess, "run", return_value=trimmed) as run:
            core = proof_clause_log.trim_clause_log("unused", log)
        self.assertEqual(run.call_count, 1)
        self.assertIn("(deps 5 3)", core)
        # The trimmed text keeps the log it was cut from, for the replay that needs a clause the
        # trimmer dropped (build_certificate; test_proof_to_lean_nla.py).
        self.assertIsInstance(core, proof_clause_log.TrimmedLog)
        self.assertEqual(core, proof_clause_log._dependency_core(_DEPENDENCY_LOG))
        self.assertIs(core.untrimmed, log)

    def test_trimming_failures_fall_back_to_the_untrimmed_log_with_a_warning(self):
        # Trimming only shortens the replay; a trimmer error (an inference it
        # cannot derive) or an unusable dependency graph leaves the untrimmed
        # log, which the replay checks step by step, and says so.
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            failed = subprocess.CompletedProcess([], 1, "", "trimmer failed")
            with patch.object(proof_clause_log.subprocess, "run", return_value=failed):
                with self.assertWarnsRegex(RuntimeWarning, "trimming exited with status 1.*trimmer failed"):
                    self.assertEqual(proof_clause_log.trim_clause_log("unused", _LRA_LOG), _LRA_LOG)
            rejected = subprocess.CompletedProcess(
                [], 0, '(error "line 3 column 10: proof trimming: the inferred clause 5 is not derivable by '
                       'unit propagation from the preceding clauses")\n', "")
            with patch.object(proof_clause_log.subprocess, "run", return_value=rejected):
                with self.assertWarnsRegex(RuntimeWarning, "trimming reported an error.*not derivable by unit propagation"):
                    self.assertEqual(proof_clause_log.trim_clause_log("unused", _LRA_LOG), _LRA_LOG)
            cyclic = subprocess.CompletedProcess([], 0, _DEPENDENCY_LOG.replace("(deps 4 0 1)", "(deps 4 3)"), "")
            with patch.object(proof_clause_log.subprocess, "run", return_value=cyclic):
                with self.assertWarnsRegex(RuntimeWarning, "unusable log.*cyclic"):
                    self.assertEqual(proof_clause_log.trim_clause_log("unused", _LRA_LOG), _LRA_LOG)
            warned = subprocess.CompletedProcess([], 0, _DEPENDENCY_LOG, "diagnostic")
            with patch.object(proof_clause_log.subprocess, "run", return_value=warned):
                with self.assertWarnsRegex(RuntimeWarning, "diagnostic"):
                    core = proof_clause_log.trim_clause_log("unused", _LRA_LOG)
            self.assertIn("(deps 5 3)", core)

    def test_every_z3_run_of_the_export_is_bounded(self):
        # On 2026-10-30 a sweep that exported without a timeout left eleven
        # clause-log z3 processes running after its own deadlines killed the
        # Python workers (220 GB in total). Every run now carries -T and
        # -memory, by default too, and a wall-clock deadline as a backstop.
        unsat = subprocess.CompletedProcess([], 0, "unsat\n", "")
        limits = proof_clause_log._TIME_LIMIT, proof_clause_log._MEMORY_LIMIT
        for timeout, memory, seconds, megabytes in [(None, None) + limits, (2.5, 100, 3, 100), (0.01, 1, 1, 1)]:
            with self.subTest(timeout=timeout, memory=memory):
                with patch.object(proof_clause_log.subprocess, "run", return_value=unsat) as run:
                    with self.assertRaisesRegex(proof_certificate.ProofExportError, "did not write a clause log"):
                        proof_clause_log.run_clause_log("z3", "(assert false)", timeout, memory)
                    with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0), \
                            self.assertWarnsRegex(RuntimeWarning, "unusable log"):
                        proof_clause_log.trim_clause_log("z3", _LRA_LOG, timeout, memory)
                self.assertEqual(run.call_count, 2)
                for call in run.call_args_list:
                    self.assertEqual(call.args[0][:3], ["z3", "-T:%d" % seconds, "-memory:%d" % megabytes])
                    self.assertEqual(call.kwargs["timeout"], seconds + proof_clause_log._LIMIT_GRACE)
        # Other real and integral numbers count; values beyond what
        # subprocess.run and z3's parameters can hold do not.
        largest = proof_clause_log._MAX_TIME_LIMIT, proof_clause_log._MAX_MEMORY_LIMIT
        for timeout, memory, limits in [(Fraction(5, 2), None, (3, proof_clause_log._MEMORY_LIMIT)),
                                        largest + (largest,)]:
            with self.subTest(timeout=timeout, memory=memory):
                with patch.object(proof_clause_log.subprocess, "run", return_value=unsat) as run:
                    with self.assertRaisesRegex(proof_certificate.ProofExportError, "did not write a clause log"):
                        proof_clause_log.run_clause_log("z3", "(assert false)", timeout, memory)
                self.assertEqual(run.call_args.args[0][1:3], ["-T:%d" % limits[0], "-memory:%d" % limits[1]])
        for timeout, memory in [(0, None), (-1, None), (True, None), ("10", None), (float("inf"), None),
                                (float("nan"), None), (None, 0), (None, 1.5), (None, True),
                                (proof_clause_log._MAX_TIME_LIMIT + 0.5, None), (1e20, None),
                                (None, proof_clause_log._MAX_MEMORY_LIMIT + 1), (None, 2 ** 40)]:
            with self.subTest(timeout=timeout, memory=memory):
                with patch.object(proof_clause_log.subprocess, "run", side_effect=AssertionError("ran")):
                    with self.assertRaises(ValueError):
                        proof_clause_log.run_clause_log("z3", "(assert false)", timeout, memory)

    def test_limit_hits_are_reported_by_name(self):
        # Z3 prints "timeout" (status 0) at its -T limit and (error "out of
        # memory") (status 101) at its -memory limit. A trimmer stopped at
        # either used to read as an unusable log and send the export to the
        # untrimmed replay; the solver's timeout read as "did not report unsat".
        timeout = subprocess.CompletedProcess([], 0, "timeout\n", "")
        memory = subprocess.CompletedProcess([], 101, "", '(error "out of memory")\n')
        killed = subprocess.TimeoutExpired(["z3"], 7 + proof_clause_log._LIMIT_GRACE)
        solver = "the clause-log solver run exceeded the %s limit of %s"
        for outcome, message in [(timeout, solver % ("time", "7 s")), (memory, solver % ("memory", "64 MB")),
                                 (killed, solver % ("time", "7 s"))]:
            with self.subTest(outcome=outcome), self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                patched = {"side_effect": outcome} if isinstance(outcome, Exception) else {"return_value": outcome}
                with patch.object(proof_clause_log.subprocess, "run", **patched):
                    proof_clause_log.run_clause_log("z3", "(assert false)", 7, 64)
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0), warnings.catch_warnings():
            warnings.simplefilter("error")
            for outcome in (timeout, killed):
                with self.subTest(outcome=outcome), self.assertRaises(subprocess.TimeoutExpired) as raised:
                    patched = {"side_effect": outcome} if isinstance(outcome, Exception) else {"return_value": outcome}
                    with patch.object(proof_clause_log.subprocess, "run", **patched):
                        proof_clause_log.trim_clause_log("z3", _LRA_LOG, 7, 64)
                self.assertEqual(raised.exception.timeout, 7)
            with patch.object(proof_clause_log.subprocess, "run", return_value=memory), \
                    self.assertRaisesRegex(proof_certificate.ProofExportError,
                                           "native proof trimming exceeded the memory limit of 64 MB"):
                proof_clause_log.trim_clause_log("z3", _LRA_LOG, 7, 64)
        # The export names the trimmer's time limit too.
        with patch.object(proof_clause_log, "run_clause_log", return_value=_LRA_LOG), \
                patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0), \
                patch.object(proof_clause_log.subprocess, "run", return_value=timeout), \
                self.assertRaisesRegex(proof_certificate.ProofExportError,
                                       "native proof trimming exceeded the time limit of 7 s"):
            proof_certificate.export_clause_log_certificate(_LRA, timeout=7)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_hard_inputs_stop_at_the_limits(self):
        # Pigeonhole for eleven holes runs for minutes and keeps growing; under
        # small limits the export ends promptly in an error naming the limit.
        hard = _pigeonhole(11)
        for limits, message in [({"timeout": 1}, "solver run exceeded the time limit of 1 s"),
                                ({"timeout": 60, "memory": 20}, "solver run exceeded the memory limit of 20 MB")]:
            with self.subTest(**limits), self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                proof_certificate.export_clause_log_certificate(hard, **limits)
        result = subprocess.run(
            [sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--core", "clause-log", "--timeout", "1", "-"],
            input=hard, capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 2)
        self.assertIn("solver run exceeded the time limit of 1 s", result.stderr)
        for flag, value in [("--timeout", "0"), ("--timeout", "nan"), ("--timeout", "1e7"), ("--memory", "0"),
                            ("--memory", "4294967296")]:
            with self.subTest(flag=flag, value=value):
                result = subprocess.run(
                    [sys.executable, str(_EXAMPLES / "proof_certificate.py"), flag, value, "-"],
                    input=_LRA, capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 2)
                self.assertIn("must be a positive number", result.stderr)
        # The trimmer: pigeonhole for nine holes solves in seconds into a
        # 6.7 MB log that takes the trimmer longer than a second to reduce.
        log = proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), _pigeonhole(9), 120)
        with self.assertRaises(subprocess.TimeoutExpired) as raised:
            proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log, 1)
        self.assertEqual(raised.exception.timeout, 1)
        with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                    "native proof trimming exceeded the memory limit of 20 MB"):
            proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log, 120, 20)
        # Small inputs export under explicit limits.
        certificate = proof_certificate.export_clause_log_certificate(_LRA, timeout=60, memory=1024)
        self.assertEqual(certificate["fragment"], "qf_lra")

    def test_legacy_solve_stops_at_the_limits(self):
        # The legacy core solves in this process: proof_certificate.py
        # --timeout 1 on a hard propositional input (auto selects legacy) ran
        # unbounded. Its smt core now gets the time limit as the solver's
        # timeout and the memory limit as z3's high watermark, both by
        # default too, and reports either by name.
        hard = _pigeonhole(11)
        watermark = z3.get_param("memory_high_watermark_mb")
        for limits, message in [({"timeout": 1}, "legacy solver run exceeded the time limit of 1 s"),
                                ({"timeout": 5, "memory": 20},
                                 "memory in this process exceeded the limit of 20 MB during the legacy solver run")]:
            with self.subTest(**limits), self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                proof_certificate.export_certificate(hard, **limits)
            self.assertEqual(z3.get_param("memory_high_watermark_mb"), watermark)
        result = subprocess.run([sys.executable, str(_EXAMPLES / "proof_certificate.py"), "--timeout", "1", "-"],
                                input=hard, capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 2)
        self.assertIn("legacy solver run exceeded the time limit of 1 s", result.stderr)
        # The limits reach the solver, the defaults included, and the
        # watermark is restored even when the check raises.
        small = _pigeonhole(3)
        for limits, seconds, megabytes in [({}, proof_clause_log._TIME_LIMIT, proof_clause_log._MEMORY_LIMIT),
                                           ({"timeout": 2.5, "memory": 1024}, 3, 1024)]:
            with self.subTest(**limits), patch.object(z3.Solver, "set", autospec=True, side_effect=z3.Solver.set) \
                    as solver_set, patch.object(z3, "set_param", side_effect=z3.set_param) as set_param:
                certificate = proof_certificate.export_certificate(small, **limits)
            self.assertEqual(certificate["fragment"], "propositional")
            self.assertIn(("timeout", seconds * 1000), [call.args[1:] for call in solver_set.call_args_list])
            self.assertEqual([call.args for call in set_param.call_args_list],
                             [("memory_high_watermark_mb", megabytes), ("memory_high_watermark_mb", watermark)])
        with patch.object(z3.Solver, "check", side_effect=z3.Z3Exception("check failed")), \
                self.assertRaisesRegex(z3.Z3Exception, "check failed"):
            proof_certificate.export_certificate(small, memory=20)
        self.assertEqual(z3.get_param("memory_high_watermark_mb"), watermark)
        # An interrupt is also "canceled"; before the limit has passed it is
        # not blamed on the timer.
        with patch.object(z3.Solver, "check", return_value=z3.unknown), \
                patch.object(z3.Solver, "reason_unknown", return_value="canceled"), \
                self.assertRaisesRegex(proof_certificate.ProofExportError, "^unknown: canceled$"):
            proof_certificate.export_certificate(small, timeout=60)
        for limits in ({"timeout": 0}, {"timeout": float("inf")}, {"memory": 0}, {"memory": 1.5}):
            with self.subTest(**limits), patch.object(z3.Solver, "check", side_effect=AssertionError("solved")), \
                    self.assertRaises(ValueError):
                proof_certificate.export_certificate(small, **limits)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimmed_certificate_replays(self):
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            certificate = proof_certificate.export_clause_log_certificate(_LRA)
        self.assertEqual(certificate["fragment"], "qf_lra")
        self.assertEqual(len(certificate["assertions"]), 4)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_keeps_facts_implied_by_duplicate_binary_clauses(self):
        # The clause (or (not a) b) is logged twice, as Z3 does when a theory
        # lemma is re-derived. The trimmer walks the log backwards; removing
        # the second copy must not unassign b (the first copy still implies
        # it) nor, through b, the fact u, whose own clause the log deleted
        # and which the rup step (or (not d) c) needs. Before 2026-10-22 the
        # trimmer lost both, the probe of that step found no conflict, and the
        # dependencies it reported were incomplete (z3test hard16.smt2).
        source = ("(declare-const a Bool)(declare-const b Bool)(declare-const u Bool)"
                  "(declare-const c Bool)(declare-const d Bool)(declare-const e Bool)"
                  "(assert a)(assert (or (not a) b))(assert (or (not b) (not a) u))"
                  "(assert (or (not u) (not d) c (not e)))(assert (or (not u) (not d) c e))"
                  "(assert d)(assert (not c))")
        log = """\
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun u () Bool)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun e () Bool)
(declare-fun rup () Proof)
(assume a)
(assume (not a) b)
(assume (not b) (not a) u)
(del (not b) (not a) u)
(infer u rup)
(assume (not u) (not d) c (not e))
(assume (not u) (not d) c e)
(infer (not d) c rup)
(assume (not a) b)
(assume d)
(assume (not c))
(infer rup)
"""
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # a fallback to the untrimmed log would hide a trimmer defect
                trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
        self.assertNotEqual(trimmed, log)
        self.assertEqual(trimmed.count("(assume (not a) b"), 1)
        self.assertIn("(infer (not d) c rup", trimmed)
        self.assertIn("(assume (not b) (not a) u", trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertNotIn("th-lemma", certificate["rule_counts"])
        self.assertEqual(len(certificate["assertions"]), 7)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_reads_map_logs(self):
        # Z3 logged ((_ map f) a) without declaring f, and a built-in as
        # (_ map <=), without the signature the SMT-LIB parser needs to read
        # it back; the trimmer rejected every such log ("unknown function f",
        # "must provide signature for builtin symbol <="), and each map log of
        # 4 KB or more was replayed untrimmed (iter-078 sweep, 2026-11-05).
        # On macOS this input's search also derives the default-value axiom
        # of a map, which the replay rejects; the refutation does not need
        # it, so only the trimmed log certifies. Z3's search differs by
        # platform (on Linux the untrimmed log has no such axiom), so the
        # rejection is checked only where the untrimmed replay fails.
        source = """(declare-fun f (Int) Int)
(declare-fun g (Int Int) Int)
(declare-fun i () Int)
(declare-fun j () Int)
(declare-fun a0 () (Array Int Int))
(declare-fun a1 () (Array Int Int))
(declare-fun a2 () (Array Int Int))
(declare-fun a3 () (Array Int Int))
(declare-fun p0 () (Array Int Bool))
(declare-fun p1 () (Array Int Bool))
(assert (not (select ((_ map (<= (Int Int) Bool)) ((_ map (ite (Bool Int Int) Int)) p1 a0 a3) a3) i)))
(assert (not (select p0 0)))
(assert (= a1 ((_ map f) ((_ map g) a1 a2))))
(assert (not (select ((_ map (<= (Int Int) Bool)) ((_ map (ite (Bool Int Int) Int)) p1 a2 a1)
                      ((_ map (- (Int) Int)) a1)) i)))
(assert (select ((_ map (<= (Int Int) Bool)) (store a3 1 0) (store a0 1 2)) i))
(assert (> (select (store a3 1 0) i) (select (store a0 1 2) i)))
(check-sat)
"""
        executable = proof_certificate.default_z3_executable()
        log = proof_clause_log.run_clause_log(executable, source, 60)
        self.assertGreater(len(log), proof_clause_log._TRIM_THRESHOLD)
        self.assertLess(log.index("(declare-fun f (Int) Int)"), log.index("((_ map f) "))
        self.assertLess(log.index("(declare-fun g (Int Int) Int)"), log.index("((_ map g) "))
        self.assertIn("((_ map (<= (Int Int) Bool)) ", log)
        self.assertNotIn("(_ map <=)", log)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
        try:
            proof_clause_log.build_certificate(source, fragment, assertions, log, context)
        except proof_certificate.ProofExportError as error:
            self.assertIn("default value of a map is not certified", str(error))
        with warnings.catch_warnings():
            warnings.simplefilter("error")  # a fallback to the untrimmed log would hide a printer defect
            certificate = proof_certificate.export_clause_log_certificate(source, timeout=60)
        self.assertEqual(certificate["fragment"], "qf_uflia")
        # The trimmer prints the maps its core keeps the same way, and the
        # replay checks a logged signature against the application.
        source = """(declare-fun f (Int) Int)
(declare-fun a1 () (Array Int Int))
(declare-fun a2 () (Array Int Int))
(assert (= a1 ((_ map f) ((_ map (- (Int) Int)) a2))))
(assert (not (= (select a1 1) (select ((_ map f) ((_ map (- (Int) Int)) a2)) 1))))
(check-sat)
"""
        log = proof_clause_log.run_clause_log(executable, source, 60)
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0), warnings.catch_warnings():
            warnings.simplefilter("error")
            trimmed = proof_clause_log.trim_clause_log(executable, log, 60)
        self.assertNotEqual(trimmed, log)
        self.assertLess(trimmed.index("(declare-fun f (Int) Int)"), trimmed.index("((_ map f) "))
        self.assertIn("((_ map (- (Int) Int)) a2)", trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertEqual(sorted(declaration["parameters"] for declaration in certificate["declarations"]
                                if declaration["kind"] == z3.Z3_OP_ARRAY_MAP), [["-"], ["declared", "f"]])
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "map function with another signature"):
            proof_clause_log.build_certificate(source, fragment, assertions,
                                                trimmed.replace("(_ map (- (Int) Int))", "(_ map (- (Int Int) Int))"),
                                                context)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for clause logs")
    def test_clause_logs_print_datatype_heads_without_signatures(self):
        # Only a map's function gets its signature in the clause log; testers
        # and field updates keep the standard (_ is C) and (_ update-field a).
        executable = proof_certificate.default_z3_executable()
        log = proof_clause_log.run_clause_log(executable, """(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(declare-const x L)
(assert (not ((_ is nil) x)))
(assert (not ((_ is cons) x)))
""", 60)
        self.assertIn("((_ is nil) x)", log)
        self.assertNotIn("(_ is (", log)
        log = proof_clause_log.run_clause_log(executable, """(declare-datatypes ((R 0)) (((mk (a Int) (b Int)))))
(declare-const r R)
(declare-const s R)
(declare-const k Int)
(assert (= s ((_ update-field a) r k)))
(assert (not (= (a s) k)))
""", 60)
        self.assertIn("((_ update-field a) r k)", log)
        self.assertIn("((_ is mk) r)", log)
        self.assertNotIn("(_ update-field (", log)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_ignores_deletions_of_clauses_it_never_added(self):
        # The trimmer's propagation finds the conflict at (assume (not c)),
        # before the solver logs its empty clause; the resolvent it derives
        # in between is ignored. Its deletion used to be recorded anyway, and
        # the backward pass revived a clause the proof never had, which the
        # probe of (infer c rup) then chased: "the clause ... used by the
        # proof was never added" (z3test LassoRanker HarrisLalNoriRajamani
        # 4-pieceTemplate, iter-032). A deletion before the conflict of a
        # clause never logged as added (a theory lemma deleted under other
        # literals than the trimmer assumed) revived one the same way.
        source = ("(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)"
                  "(declare-const x Bool)(declare-const d Bool)"
                  "(assert a)(assert (or (not a) b))(assert (or (not b) c x))"
                  "(assert (or (not x) d))(assert (or (not x) (not d)))(assert (not c))")
        head = """\
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun c () Bool)
(declare-fun x () Bool)
(declare-fun d () Bool)
(declare-fun rup () Proof)
(assume a)
(assume (not a) b)
(assume (not b) c x)
(assume (not x) d)
(assume (not x) (not d))
(infer c rup)
"""
        after_conflict = head + "(assume (not c))\n(infer (not b) c d rup)\n(del (not b) c d)\n(infer rup)\n"
        before_conflict = head + "(del (not b) c d)\n(assume (not c))\n(infer rup)\n"
        for name, log in [("after", after_conflict), ("before", before_conflict)]:
            with self.subTest(deletion=name):
                with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
                    with warnings.catch_warnings():
                        warnings.simplefilter("error")  # a fallback to the untrimmed log would hide the defect
                        trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
                self.assertNotEqual(trimmed, log)
                self.assertNotIn("(not b) c d", trimmed)
                self.assertIn("(infer c rup", trimmed)
                for clause in ["(assume (not b) c x", "(assume (not x) d", "(assume (not x) (not d)"]:
                    self.assertIn(clause, trimmed)
                context = z3.Context()
                assertions, fragment = proof_certificate.parse_assertions(source, context)
                certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
                self.assertNotIn("th-lemma", certificate["rule_counts"])
                self.assertEqual(len(certificate["assertions"]), 6)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_finds_conflicts_of_clauses_added_over_false_literals(self):
        # At base level the solver watches a clause's first two literals as
        # given. The trimmer added (or (not a) (not b) c d) in that order after
        # a and b, so both watches were false, (not c) and (not d) never woke
        # the clause, and the trimmer missed the conflict: the core of the
        # empty clause was the empty clause alone, depending on itself, and
        # the export fell back to the untrimmed log ("cyclic clause
        # dependencies", random_instance(1, 10, 30, ite=True) of
        # test_proof_to_lean_arith.py, iter-040).
        source = ("(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)"
                  "(declare-const d Bool)(declare-const e Bool)"
                  "(assert a)(assert b)(assert e)(assert (or (not a) (not b) c d))"
                  "(assert (not c))(assert (not d))")
        log = """\
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun e () Bool)
(declare-fun rup () Proof)
(assume a)
(assume b)
(assume e)
(assume (not a) (not b) c d)
(assume (not c))
(assume (not d))
(infer rup)
"""
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # a fallback to the untrimmed log would hide the defect
                trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
        self.assertNotIn("(assume e", trimmed)
        for clause in ["(assume a", "(assume b", "(assume (not a) (not b) c d", "(assume (not c)",
                       "(assume (not d)", "(infer rup"]:
            self.assertIn(clause, trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertEqual(len(certificate["assertions"]), 6)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_of_an_assumed_empty_clause(self):
        # An assertion that preprocessing reduces to false is logged as an
        # empty assumption, the conflict itself. The trimmer took it for no
        # conflict at all, went on adding the clauses after it, and wrote a
        # core whose empty clause depended on itself (the "cyclic clause
        # dependencies" fallback of most random QF_UF ite and QF_LIA division
        # instances once logs above 4 KB were trimmed).
        source = ("(declare-const a Bool)(declare-const b Bool)"
                  "(assert a)(assert (or (not a) b))(assert false)")
        log = """\
(declare-fun a () Bool)
(declare-fun b () Bool)
(assume a)
(assume (not a) b)
(assume (not false))
(assume)
(assume b)
(declare-fun rup () Proof)
(infer rup)
"""
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # a fallback to the untrimmed log would hide the defect
                trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
        self.assertEqual(trimmed.count("(assume"), 1)  # the empty assumption, step 3
        self.assertIn("(deps 5 3)", trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertEqual(len(certificate["assertions"]), 3)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_accepts_hints_without_a_checker(self):
        # Z3 logs the div/mod axioms under a bare `arith` hint, for which the
        # native checker had no plugin. The trimmer looked the hint's clause up
        # anyway and crashed (SIGBUS or SIGSEGV, no output), so every trimmed
        # log with integer division fell back to the untrimmed replay
        # (random_division_instance of test_proof_to_lean_lia.py, iter-040).
        # Such a step is a theory axiom over its logged clause. `arith` has a
        # plugin since 2026-10-29, so the same log with the hint renamed to one
        # without a plugin keeps the guard covered.
        source = ("(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)"
                  "(assert (= (+ (* 2 y) (mod x 2)) 7))(assert (or (= x 0) (= x 2)))")
        unchecked_log = _DIV_LOG.replace("arith", "unchecked")
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # a fallback to the untrimmed log would hide the defect
                unchecked = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), unchecked_log)
                trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), _DIV_LOG)
        self.assertNotEqual(unchecked, unchecked_log)
        self.assertIn("(unchecked ", unchecked)
        self.assertNotEqual(trimmed, _DIV_LOG)
        self.assertIn("(arith ", trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assertEqual(len(certificate["assertions"]), 2)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for proof trimming")
    def test_native_trimming_strips_every_negation(self):
        # The Boolean argument (not q) of (pb (not q)) is a solver variable of
        # its own, and the log prints its literals as (not q), here $6 of the
        # tseitin step, and (not (not q)), (not $6) of the euf lemma: the same
        # text as q negated and q. The trimmer stripped one negation per
        # literal, so (not $6) became a variable unrelated to q, the final
        # conflict was missed, and the export replayed the untrimmed log
        # ("the empty clause is not derivable": random_bool_argument_instance
        # seeds 347 and 2088 of test_proof_to_lean_uf.py, iter-041).
        source = ("(declare-fun pb (Bool) Bool)(declare-const q Bool)"
                  "(assert (not q))(assert (pb true))(assert (not (pb (not q))))")
        log = """\
(declare-fun q () Bool)
(assume (not q))
(assume true)
(declare-fun pb (Bool) Bool)
(define-const $7 Bool (pb true))
(assume $7)
(define-const $6 Bool (not q))
(declare-fun tseitin (Bool Bool) Proof)
(define-const $10 Proof (tseitin q $6))
(infer $6 $10)
(define-const $8 Bool (pb $6))
(assume (not $8))
(declare-fun euf (Bool Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $11 Bool (= $7 $8))
(define-const $12 Proof (cc $11))
(define-const $9 Bool (not $8))
(define-const $13 Proof (euf $7 $9 $6 $12))
(infer (not $7) $8 (not $6) $13)
(declare-fun rup () Proof)
(infer rup)
"""
        with patch.object(proof_clause_log, "_TRIM_THRESHOLD", 0):
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # a fallback to the untrimmed log would hide the defect
                trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
        self.assertIn("(deps 6 ", trimmed)
        self.assertNotIn("(assume true", trimmed)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context)
        certificate = proof_clause_log.build_certificate(source, fragment, assertions, trimmed, context)
        self.assertEqual(certificate["fragment"], "qf_uf")
        self.assertIn("th-lemma", certificate["rule_counts"])


# Z3's clause log of the division input of
# test_native_trimming_accepts_hints_without_a_checker.
_DIV_LOG = """\
(declare-fun x () Int)
(define-const $9 Int (mod x 2))
(define-const $20 Int (div x 2))
(define-const $21 Int (* 2 $20))
(define-const $22 Int (+ $21 $9))
(define-const $24 Bool (= $22 x))
(declare-fun arith (Bool) Proof)
(define-const $25 Bool (not $24))
(define-const $26 Proof (arith $25))
(infer $24 $26)
(define-const $23 Bool (>= $9 0))
(define-const $27 Bool (not $23))
(define-const $28 Proof (arith $27))
(infer $23 $28)
(define-const $29 Bool (<= $9 1))
(define-const $30 Bool (not $29))
(define-const $31 Proof (arith $30))
(infer $29 $31)
(declare-fun y () Int)
(define-const $7 Int (* 2 y))
(define-const $10 Int (+ $7 $9))
(define-const $12 Bool (= $10 7))
(assume $12)
(define-const $14 Bool (= x 0))
(define-const $15 Bool (= x 2))
(assume $14 $15)
(declare-fun euf (Bool Bool) Proof)
(define-const $32 Proof (euf $15 $14))
(infer (not $15) (not $14) $32)
(declare-fun rup () Proof)
(infer (not $15) (not $14) rup)
(define-const $34 Bool (= x $22))
(declare-fun cut (Int Bool Int Bool Int Bool Int Bool Int Bool Int Bool) Proof)
(define-const $35 Proof (cut 1 $34 1 $34 1 $12 1 $12 1 $14 1 $14))
(infer (not $34) (not $34) (not $12) (not $12) (not $14) (not $14) $35)
(define-const $36 Bool (not $34))
(define-const $37 Proof (euf $36 $24))
(infer (not $24) $34 $37)
(infer (not $24) $34 $37)
(define-const $38 Bool (not $12))
(define-const $39 Proof (euf $38 $12))
(infer (not $12) $12 $39)
(infer (not $12) $12 $39)
(define-const $40 Bool (not $14))
(define-const $41 Proof (euf $40 $14))
(infer (not $14) $14 $41)
(infer (not $14) $14 $41)
(infer (not $14) rup)
(infer $15 rup)
(define-const $42 Bool (= 2 x))
(define-const $43 Proof (cut 1 $34 1 $42 1 $42 1 $34 1 $12 1 $12))
(infer (not $34) (not $42) (not $42) (not $34) (not $12) (not $12) $43)
(infer (not $24) $34 $37)
(define-const $44 Bool (not $42))
(define-const $45 Proof (euf $44 $15))
(infer (not $15) $42 $45)
(infer (not $15) $42 $45)
(infer (not $24) $34 $37)
(infer (not $12) $12 $39)
(infer (not $12) $12 $39)
(infer rup)
"""


if __name__ == "__main__":
    unittest.main()
