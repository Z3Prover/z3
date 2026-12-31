############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Lean's cost on a wide euf lemma. An euf th-lemma of the clause log is a
# congruence-closure conflict of Z3's egraph: its clause is the negation of
# the equalities the egraph merged and of the one disequality they refute.
# proof_to_lean._grind_lemma proves it by unfolding every definition the
# clause reaches, stating the body of every store it reaches (`_t` facts),
# and calling grind (_CONGRUENCE_TACTIC). Over a conflict of n literals
# grind's heartbeats grow with about the square of n: the store chain below
# (a0 = (store a1 j0 w0), ..., i distinct from every jk, (select a0 i) /=
# (select an i)) gives one euf lemma of 2n + 3 literals, which needs about
# 5,000 thousand heartbeats at n = 40, about 50,000 at 120, and more than
# the lemma's own 1,000,000 at 480. The same lemmas are most of the Lean
# time of the array benchmarks of z3test's smtlib-sample (QF_AUFLIA and
# QF_AX storecomm and swap): 1,189 euf lemmas of up to 243 literals take
# 35.6 of the 49.5 s of storecomm_t3_pp_sf_ai_00060_005.
############################################
from pathlib import Path
import random
import re
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
import test_proof_to_lean_lia as lia

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Heartbeats (thousands, as `maxHeartbeats` counts them) an euf lemma of w
# literals may cost: its declaration_closure is checked under this budget
# times w. Measured on 2026-12-05 by bisecting the closure's budget: grind
# (today) needs 4,972 to 5,167 at 83 literals (60 a literal), 49,972 to
# 50,750 at 243 (206 a literal; storecomm's widest lemma, also of 243
# literals, 36,120 to 40,022), and fails within the lemma's own 1,000,000 at
# 963. A scratch prototype that proves the conflict as a path of the
# egraph's merges (Eq.trans over the hypotheses, congrArg with an explicit
# function per argument a congruence changes, every refuted literal bound
# by one classical_or_intro chain; state/iter-152/scratch/cc_proto.py) needs
# 2,635 to 2,907 at 243 literals (11 to 12 a literal), 2,748 to 2,904 on
# storecomm's widest lemma, and 13,373 to 13,763 at 963 (14 a literal).
_HEARTBEATS_PER_LITERAL = 40


def store_chain_source(count):
    """QF_AX: a0 = (store a1 j0 w0), ..., a(n-1) = (store an j(n-1) w(n-1)), i distinct from every jk,
    and (select a0 i) = x, (select an i) = y, x /= y. Z3 refutes it by one congruence conflict: each
    (select ak i) equals (select a(k+1) i) by the read-over-write lemma of the store at jk /= i, and
    the egraph chains these equalities with the store equations by congruence."""
    lines = ["(set-logic QF_AX)", "(declare-sort Index 0)", "(declare-sort Element 0)"]
    lines += ["(declare-fun a%d () (Array Index Element))" % k for k in range(count + 1)]
    lines += ["(declare-fun i () Index)", "(declare-fun x () Element)", "(declare-fun y () Element)"]
    lines += ["(declare-fun j%d () Index)" % k for k in range(count)]
    lines += ["(declare-fun w%d () Element)" % k for k in range(count)]
    lines += ["(assert (= a%d (store a%d j%d w%d)))" % (k, k + 1, k, k) for k in range(count)]
    lines += ["(assert (not (= i j%d)))" % k for k in range(count)]
    lines += ["(assert (= (select a0 i) x))", "(assert (= (select a%d i) y))" % count, "(assert (not (= x y)))",
              "(check-sat)"]
    return "\n".join(lines) + "\n"


def value_conflict_chain_source(count, seed=1, values=(0, 1)):
    """QF_UFLIA: x0 = x1, ..., x(n-1) = xn (each equality either way round, all of them shuffled), and
    f(x0) = v, f(xn) = w for two different Int values. Z3 refutes it by one euf lemma of n + 2 literals,
    every one a refuted equality: congruence merges f(x0) with f(xn), so the egraph merges the numerals
    v and w, a conflict of two values. The clause has no positive equality for a path to end in."""
    generator = random.Random(seed)
    lines = ["(set-logic QF_UFLIA)", "(declare-fun f (Int) Int)"]
    lines += ["(declare-const x%d Int)" % index for index in range(count + 1)]
    assertions = ["(assert (= x%d x%d))" % ((index, index + 1) if generator.random() < 0.5 else (index + 1, index))
                  for index in range(count)]
    assertions += ["(assert (= (f x0) %s))" % lia_numeral(values[0]), "(assert (= (f x%d) %s))" % (
        count, lia_numeral(values[1]))]
    generator.shuffle(assertions)
    return "\n".join(lines + assertions + ["(check-sat)"]) + "\n"


def lia_numeral(value):
    return str(value) if value >= 0 else "(- %d)" % -value


def value_conflict_read_source(count):
    """QF_AUFLIA: i0 = i1, ..., i(n-1) = in, and (select a i0) = 0, (select a in) = 1: the two reads are
    merged by congruence over the indices, and with them the values 0 and 1."""
    lines = ["(set-logic QF_AUFLIA)", "(declare-fun a () (Array Int Int))"]
    lines += ["(declare-fun i%d () Int)" % index for index in range(count + 1)]
    lines += ["(assert (= i%d i%d))" % (index, index + 1) for index in range(count)]
    lines += ["(assert (= (select a i0) 0))", "(assert (= (select a i%d) 1))" % count, "(check-sat)"]
    return "\n".join(lines) + "\n"


def euf_lemmas(graph):
    """The euf th-lemmas of a certificate as (width of the clause, node), widest first."""
    lemmas = [(len(graph.clause(graph.conclusion(node))), node) for node in range(len(graph.nodes))
              if graph.decl(node).name == "th-lemma" and tuple(graph.decl(node).parameters[:1]) == ("euf",)]
    return sorted(lemmas, reverse=True)


class TestWideCongruenceLemmas(unittest.TestCase):
    """An euf lemma over hundreds of literals: Lean's cost on it must grow with the conflict, not faster."""

    @classmethod
    def setUpClass(cls):
        if not lia._z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def assert_standard_axioms(self, report, theorem):
        if "%s' does not depend on any axioms" % theorem in report:
            return
        axioms = report.split("%s' depends on axioms: [" % theorem, 1)[1].split("]", 1)[0]
        self.assertLessEqual({axiom.strip() for axiom in axioms.split(",")}, _STANDARD_AXIOMS, report)

    def check_widest_within_budget(self, source, certificate, minimum_width, count=1):
        """The `count` widest euf lemmas, each in its declaration_closure under _HEARTBEATS_PER_LITERAL
        times its width; returns the reconstructed text and the lemmas."""
        graph = proof_to_lean._validate_graph(source, certificate)
        lemmas = euf_lemmas(graph)
        self.assertTrue(lemmas, "no euf lemma in the certificate")
        self.assertGreaterEqual(lemmas[0][0], minimum_width)
        text = proof_to_lean.reconstruct(source, certificate)
        for width, node in lemmas[:count]:
            root = "th_lemma_%d" % node
            cut = lia.declaration_closure(text, root, _HEARTBEATS_PER_LITERAL * width)
            _, report = lean_test_support.check(self, source, text=cut, theorems=(root,), timeout=900)
            self.assert_standard_axioms(report, root)
        return text, lemmas

    def test_a_congruence_conflict_of_243_literals_stays_within_a_linear_heartbeat_budget(self):
        # store_chain_source(120): one euf lemma of 243 literals (120 store
        # equations, 120 read-over-write equalities, the two reads, and the
        # disequality). Today it is `unfold` of 730 names, 120 `_t` facts,
        # and grind: 49,972 to 50,750 thousand heartbeats, so the budget of 40
        # a literal (9,720) stops it (2026-12-05: `grind` failed after 1.9 s
        # of Lean). The whole certificate verifies today in 3.1 s at 0.81 GB
        # (export 0.3 s, 0.32 MB of Lean); with the scratch prototype in 1.4 s
        # at 0.63 GB.
        source = store_chain_source(120)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, _ = self.check_widest_within_budget(source, certificate, 2 * 120)
        _, report = lean_test_support.check(self, source, text=text, timeout=900)
        self.assert_standard_axioms(report, "unsat")

    @lean_test_support.slow("store_chain_source(480): export 1 s, 1.5 MB of Lean; today about 200 s of Lean "
                            "before the euf lemma fails, about 8 s once it is linear")
    def test_a_congruence_conflict_of_963_literals_verifies(self):
        # store_chain_source(480): one euf lemma of 963 literals. Today the
        # whole certificate (1.46 MB) FAILS after 199.3 s at 2.56 GB: the
        # lemma's grind runs out of its own 1,000,000 thousand heartbeats
        # ("(deterministic) timeout at `isDefEq`", 2026-12-05); the scratch
        # prototype verifies it in 7.6 s at 1.63 GB, its lemma within 13,763.
        # The budget (38,520) is checked first, so that the test fails fast.
        source = store_chain_source(480)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, _ = self.check_widest_within_budget(source, certificate, 2 * 480)
        _, report = lean_test_support.check(self, source, text=text, timeout=900)
        self.assert_standard_axioms(report, "unsat")

    @lean_test_support.slow("QF_AUFLIA storecomm_t3_pp_sf_ai_00060_005: export 3 s, 5.2 MB of Lean, about 50 s "
                            "of Lean today and about 20 s once its euf lemmas are linear")
    def test_storecomm_congruence_lemmas_stay_within_a_linear_heartbeat_budget(self):
        # SMT-LIB QF_AUFLIA storecomm/storecomm_t3_pp_sf_ai_00060_005 (61 KB,
        # z3test smtlib-sample): 1,429 th-lemmas, 1,189 of them euf lemmas of
        # up to 243 literals (1.07 of the 5.21 MB of Lean). Measured on
        # 2026-12-05: the file verifies in 49.5 s at 3.60 GB, 35.6 s of it
        # the euf lemmas (a cut of them and the definitions they name takes
        # 38.0 s at 2.69 GB, the definitions alone 2.4 s); the widest lemma
        # needs 36,120 to 40,022 thousand heartbeats, so the budget of 40 a
        # literal (9,720) stops it. With every euf lemma proved by the scratch
        # prototype (no grind fallback) the file is 5.64 MB and verifies in
        # 20.5 s at 2.35 GB, its widest lemma within 2,904.
        source = (_EXAMPLES / "data" / "QF_AUFLIA_storecomm_t3_pp_sf_ai_00060_005.cvc.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, lemmas = self.check_widest_within_budget(source, certificate, 200, count=3)
        self.assertGreater(len(lemmas), 1000)
        _, report = lean_test_support.check(self, source, text=text, timeout=900)
        self.assert_standard_axioms(report, "unsat")

    # A conflict of two values. value_conflict_chain_source(n) gives one euf
    # lemma of n + 2 refuted equalities and no positive one, so
    # _congruence_proof writes no path ("a conflict over ... values" keeps
    # grind) and the lemma is `unfold` and grind alone. Measured on
    # 2026-12-12, build of 5240c0082 (state/iter-166/scratch: value.py
    # exports, hb_closure.py bisects the lemma's declaration_closure, one
    # Lean at a time):
    #
    #   n      Lean text   whole certificate          the lemma's heartbeats
    #   100    0.06 MB     0.8 s, 0.46 GB
    #   200    0.12 MB     1.8 s, 0.58 GB             31,250 to 34,375
    #   400    0.25 MB     10.7 s, 0.96 GB
    #   800    0.67 MB     FAILS after 76.9 s,        more than its own 1,000,000
    #                      1.64 GB ("(deterministic) timeout at `grind`")
    #
    # (thousands, as `maxHeartbeats` counts them; about 160 a literal at 202).
    # A scratch prototype (state/iter-166/scratch/proto) runs the same
    # union-find, finds two numerals of different values in one class, and
    # refutes the path between them, ascribed `(v : Int) = (w : Int)`, by
    # `absurd ... (by decide)`: 1,250 to 1,500 at 202 literals and 3,000 to
    # 4,000 at 802 (4 to 7 a literal); the certificate of 800 verifies in
    # 2.0 s at 0.77 GB with the grind fallback removed.

    def test_a_value_conflict_of_202_literals_stays_within_a_linear_heartbeat_budget(self):
        # value_conflict_chain_source(200): one euf lemma of 202 literals,
        # budget 40 a literal (8,080). Today the lemma needs 31,250 to 34,375
        # (values 0 and 1), and with the values -2 and 3 the budget is gone
        # within its `unfold` ("(deterministic) timeout at `transform`",
        # about 1 s of Lean, 2026-12-12). The whole certificate verifies
        # today in 1.8 s (export 0.1 s).
        source = value_conflict_chain_source(200, values=(-2, 3))
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, _ = self.check_widest_within_budget(source, certificate, 200)
        _, report = lean_test_support.check(self, source, text=text, timeout=900)
        self.assert_standard_axioms(report, "unsat")

    @lean_test_support.slow("value_conflict_chain_source(800): export 0.4 s, 0.7 MB of Lean; today the euf lemma "
                            "fails within the closure's budget in seconds (the whole text after 77 s); about 4 s "
                            "once the value conflict has a path")
    def test_a_value_conflict_of_802_literals_verifies(self):
        # value_conflict_chain_source(800): one euf lemma of 802 literals,
        # above _CHUNKED_OPERANDS. Today the whole certificate FAILS after
        # 76.9 s at 1.64 GB (the lemma out of its 1,000,000 heartbeats in
        # grind); the budget (32,080) is checked first, so that the test
        # fails fast. The prototype: 3,000 to 4,000 for the lemma, 2.0 s for
        # the whole certificate.
        source = value_conflict_chain_source(800)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, _ = self.check_widest_within_budget(source, certificate, 800)
        _, report = lean_test_support.check(self, source, text=text, timeout=900)
        self.assert_standard_axioms(report, "unsat")


# QF_UF: e = f(a, g(b)) and e /= f(c, g(d)) under a = c and d = b. The euf
# lemma's path goes through a congruence of f in both arguments, the second
# a congruence of g over a refuted equality written the other way round.
_NESTED_SOURCE = """(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U U) U)
(declare-fun g (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(declare-fun e () U)
(assert (= a c))
(assert (= d b))
(assert (= (f a (g b)) e))
(assert (not (= e (f c (g d)))))
(check-sat)
"""
# QF_UFLIA: congruences of functions with Int arguments (injected by
# _m.int) and a Boolean one, which both sides share.
_INTEGER_SOURCE = """(set-logic QF_UFLIA)
(declare-fun h (Int Bool) Int)
(declare-fun k (Int) Int)
(declare-fun p () Bool)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (or (= x y) (> z 3)))
(assert (< z 2))
(assert (= z (k y)))
(assert (not (= (h (k x) p) (h z p))))
(check-sat)
"""
# QF_UF: p(a) and not p(f(b)) under a = f(b). The conflict is over a
# Boolean application, with no positive equality for a path to explain.
_PREDICATE_SOURCE = """(set-logic QF_UF)
(declare-sort U 0)
(declare-fun p (U) Bool)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(assert (= a (f b)))
(assert (p a))
(assert (not (p (f b))))
(check-sat)
"""
# The first alternative of a th-lemma that proof_to_lean._congruence_proof wrote, and the
# alternatives after it (the grind fallback).
_ATTEMPT = re.compile(r"\n  first\n    \| \((exact \((?:classical_(?:or_intro|not_intro|by_contradiction|not_last) |"
                      r"congruence_\d+_p0 )[^\n]*)\)\n(?:    \| [^\n]*\n(?:       [^\n]*\n)*)+")


class TestCongruenceProofs(unittest.TestCase):
    """The path of the egraph's merges proves an euf lemma without grind; what it cannot explain keeps grind."""

    @classmethod
    def setUpClass(cls):
        if not lia._z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_congruence_paths_check_without_the_grind_fallback(self):
        # Every euf lemma of the three certificates gets the attempt, and
        # Lean accepts each with its grind fallback removed (the fallback
        # would mask a wrong path), with only the standard axioms.
        for source in (_NESTED_SOURCE, _INTEGER_SOURCE, store_chain_source(3)):
            with self.subTest(source=source.split("\n", 1)[0]):
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                text = proof_to_lean.reconstruct(source, certificate)
                alone, count = _ATTEMPT.subn(lambda match: "\n  %s\n" % match.group(1), text)
                self.assertTrue(euf_lemmas(graph))
                self.assertEqual(count, len(euf_lemmas(graph)))
                for _, node in euf_lemmas(graph):
                    start = alone.index("private theorem th_lemma_%d " % node)
                    self.assertNotIn("grind", alone[start:alone.index("\n\n", start)])
                _, report = lean_test_support.check(self, source, text=alone)
                self.assert_standard_axioms(report)
        # The nested certificate's path: a congruence of f in its two
        # arguments, inside it a congruence of g over a refuted equality
        # reversed. Each refuted equality it uses is bound as the equality
        # (classical_not_intro), the positive literal as its refutation.
        text = proof_to_lean.reconstruct(_NESTED_SOURCE, proof_certificate.export_clause_log_certificate(
            _NESTED_SOURCE))
        (attempt,) = [match.group(1) for match in _ATTEMPT.finditer(text)]
        self.assertEqual(attempt.count("(congrArg (fun (_x : _m.U) => _m.funs "), 3)
        self.assertIn("(Eq.symm _h", attempt)
        self.assertIn("(classical_not_intro ", attempt)
        self.assertNotIn("classical_by_contradiction", attempt)

    def test_value_conflicts_check_without_the_grind_fallback(self):
        # A conflict of two values has no positive equality: the egraph
        # merged two numerals of different values. Today _congruence_proof
        # returns ([], None) for it and the lemma is grind alone, so the
        # count of lemmas that keep grind once the attempts are stripped
        # is not 0 (value chain: 1 of 1; storecomm: 118 of the 139 euf
        # lemmas, two literals each, `i = 3` against `i = 5` and the like).
        # Each certificate is then checked by Lean with every attempt alone
        # (the grind fallback would mask a wrong path): about 2 s in all.
        # SMT-LIB QF_AUFLIA storecomm/storecomm_t1_np_sf_ni_00020_006 (4 KB,
        # z3test smtlib-sample): 0.63 MB of Lean, verifies in 1.3 s today.
        storecomm = (_EXAMPLES / "data" / "QF_AUFLIA_storecomm_t1_np_sf_ni_00020_006.cvc.smt2").read_text()
        for label, source in (("chain", value_conflict_chain_source(20)),
                              ("negative values", value_conflict_chain_source(30, seed=2, values=(-2, 3))),
                              ("array reads", value_conflict_read_source(12)), ("storecomm", storecomm)):
            with self.subTest(source=label):
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                lemmas = euf_lemmas(graph)
                self.assertTrue(lemmas)
                text = proof_to_lean.reconstruct(source, certificate)
                alone = _ATTEMPT.sub(lambda match: "\n  %s\n" % match.group(1), text)
                grind = [node for _, node in lemmas if "grind" in alone[
                    alone.index("private theorem th_lemma_%d " % node):alone.index(
                        "\n\n", alone.index("private theorem th_lemma_%d " % node))]]
                self.assertEqual(grind, [], "%d of the %d euf lemmas are proved by grind alone"
                                 % (len(grind), len(lemmas)))
                _, report = lean_test_support.check(self, source, text=alone, timeout=300)
                self.assert_standard_axioms(report)

    def assert_standard_axioms(self, report):
        if "'unsat' does not depend on any axioms" in report:
            return
        axioms = report.split("unsat' depends on axioms: [", 1)[1].split("]", 1)[0]
        self.assertLessEqual({axiom.strip() for axiom in axioms.split(",")}, _STANDARD_AXIOMS, report)

    def test_a_path_above_the_chunked_operands_is_written_in_pieces(self):
        # store_chain_source(130): one euf lemma of 263 literals, above
        # _CHUNKED_OPERANDS (256), so its clause is written in pieces of
        # _AND_ELIM_STRIDE literals (congruence_N_rK/tK/pK, top-level
        # declarations before the lemma, outside its first: one Lean rejects
        # fails the certificate whatever grind does). All but one of its
        # literals are refuted equalities the path uses (2026-12-05: the
        # positive one first), so the pieces' levels are classical_not_intro,
        # and the last piece ends in classical_not_last when the clause's
        # last literal is one of them. Lean accepts the text with the grind
        # fallback removed (2026-12-05: 0.5 s of export and text, 0.43 MB).
        source = store_chain_source(130)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        ((width, node),) = euf_lemmas(graph)
        self.assertGreater(width, proof_to_lean._CHUNKED_OPERANDS)
        text = proof_to_lean.reconstruct(source, certificate)
        pieces = -(-width // proof_to_lean._AND_ELIM_STRIDE)
        for piece in range(pieces):
            for kind in ("def congruence_%d_r%d ", "def congruence_%d_t%d ", "theorem congruence_%d_p%d "):
                self.assertIn("\nprivate " + kind % (node, piece), text)
        self.assertNotIn("congruence_%d_p%d" % (node, pieces), text)
        self.assertGreaterEqual(text.count("(classical_not_intro "), width - 2)
        last = text.index("\nprivate theorem congruence_%d_p%d " % (node, pieces - 1))
        negated = graph.kind(graph.clause(graph.conclusion(node))[-1]) == proof_to_lean.z3.Z3_OP_NOT
        self.assertIn(" classical_not_last)" if negated else " classical_by_contradiction)",
                      text[last:text.index("\n\n", last)])
        alone, count = _ATTEMPT.subn(lambda match: "\n  %s\n" % match.group(1), text)
        self.assertEqual(count, 1)
        start = alone.index("private theorem th_lemma_%d " % node)
        self.assertIn("\n  exact (congruence_%d_p0 " % node, alone[start:alone.index("\n\n", start)])
        self.assertNotIn("grind", alone[start:alone.index("\n\n", start)])
        _, report = lean_test_support.check(self, source, text=alone, timeout=900)
        self.assert_standard_axioms(report)

    def test_conflicts_without_a_path_or_over_the_limits_keep_grind(self):
        # A conflict over a Boolean application has no positive equality:
        # its lemma is grind's alone, and the certificate verifies.
        certificate = proof_certificate.export_clause_log_certificate(_PREDICATE_SOURCE)
        graph = proof_to_lean._validate_graph(_PREDICATE_SOURCE, certificate)
        self.assertTrue(euf_lemmas(graph))
        self.assertEqual(proof_to_lean._congruence_proof(graph, euf_lemmas(graph)[0][1], {}), ([], None))
        text, report = lean_test_support.check(self, _PREDICATE_SOURCE, certificate)
        self.assertNotIn("classical_or_intro", text)
        self.assertIn("grind (splits := 64)", text)
        self.assert_standard_axioms(report)
        # A path nesting congruences deeper than _CONGRUENCE_DEPTH is not
        # written (no Lean: the text is grind's, as before).
        certificate = proof_certificate.export_clause_log_certificate(_NESTED_SOURCE)
        self.assertIn("(congrArg ", proof_to_lean.reconstruct(_NESTED_SOURCE, certificate))
        depth = proof_to_lean._CONGRUENCE_DEPTH
        proof_to_lean._CONGRUENCE_DEPTH = 0
        try:
            text = proof_to_lean.reconstruct(_NESTED_SOURCE, certificate)
        finally:
            proof_to_lean._CONGRUENCE_DEPTH = depth
        self.assertNotIn("(congrArg ", text)
        self.assertIn("grind (splits := 64)", text)


if __name__ == "__main__":
    unittest.main()
