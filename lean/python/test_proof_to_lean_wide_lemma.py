############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Lean's cost on a `lemma` step over a wide clause. The clause log turns
# every learned clause into a `lemma` step whose clause is the learned one;
# in an outlined classical lemma, proof_to_lean._cases_lemma proves that
# clause literal by literal, as one chain of classical_or_intro over the
# function that takes the refutations of all its literals. The family is
# the negated distinct of n pinned Int constants
# (test_proof_to_lean_lia.pinned_negated_distinct_source), whose widest
# `lemma` step has n(n-1)/2 - 1 literals: 779 at 40 terms, 1,539 at 56,
# 3,159 at 80, 4,949 at 100. Z3 answers each in seconds and the exporter
# writes it in seconds; Lean is what did not scale. Since iter-150 a clause
# of more than _CHUNKED_OPERANDS literals is proved in pieces of
# _AND_ELIM_STRIDE instead (proof_to_lean._cases_lemma_pieces).
############################################
from pathlib import Path
import re
import sys
import tempfile
import types
import unittest

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
import test_proof_to_lean_lia as lia

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
# Heartbeats (thousands, as `maxHeartbeats` counts them) a literal of the
# widest `lemma` step may cost its own declarations (lemma_step_cut). Today's
# chain needs 6.7 a literal at 779 literals, 9.4 at 1,539, 16.3 at 3,159, and
# more than 8 at 4,949: its elaboration grows with the width, and the work
# after it (pre-definitions, kernel) faster still. Two scratch prototypes
# (text rewrites of the reconstructed chain) that define the clause's tail
# and the refutation's type every 32 literals, `R_j` = Not L(32j) -> ... ->
# Not L(32j+31) -> R_(j+1) and `T_j` = L(32j) \/ ... \/ L(32j+31) \/
# T_(j+1), needed 2.2 a literal at 779, 1,539, and 4,949 literals (a theorem
# R_j -> T_j per piece, 32 classical_or_intro over the next one) and 6.5,
# 5.1, and 6.6 (the chain in one line, ascribed `R_j -> T_j` every 32
# levels), and both verify the cuts in about the time the step takes with
# its chain stubbed.
_HEARTBEATS_PER_LITERAL = 8
# Heartbeats (thousands) each declaration of a wide step's pieces
# (proof_to_lean._cases_lemma_pieces: clause_N_rK, clause_N_tK, clause_N_pK)
# may cost, whatever the clause's width. The budget above is set on each of
# the step's own declarations, so with the clause in pieces it bounds only
# the heaviest of them, the step's theorem or the clause's definition: n/32
# pieces of a cost linear in n each would pass it. Measured on 2026-12-05,
# bisecting one budget for all the pieces of the widest step at once: 137 to
# 143 at 779 literals, 140 to 144 at 1,539, 135 to 146 at 4,949.
_HEARTBEATS_PER_PIECE = 400


def widest_lemma(graph):
    """The `lemma` step with the widest clause, its premise, and the clause's width."""
    lemmas = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_LEMMA]
    lemma = max(lemmas, key=lambda node: len(graph.clause(graph.conclusion(node))))
    return lemma, graph.arguments(lemma)[0], len(graph.clause(graph.conclusion(lemma)))


def lemma_step_cut(text, lemma, premise, heartbeats):
    """The text cut down to the theorem of the `lemma` step and every declaration it names
    (test_proof_to_lean_lia.declaration_closure, Lean's default budget for each), where each
    declaration that the cut of its premise's theorem does not hold, that is the lemma step's
    own theorem and whatever it alone names, gets `set_option maxHeartbeats heartbeats in`.
    Returns (cut, names of those declarations)."""
    root, below = "proof_step_%d" % lemma, "proof_step_%d" % premise
    head = re.compile(r"^(?:noncomputable )?(?:theorem|def|structure|abbrev) (\S+)", re.M)
    cut = lia.declaration_closure(text, root, 200000)
    under = set(head.findall(lia.declaration_closure(text, below, 200000)))
    own = [name for name in head.findall(cut) if name not in under]

    def budget(match):
        if match.group(1) not in own:
            return match.group(0)
        return "set_option maxHeartbeats %d in\n%s" % (heartbeats, match.group(0))

    return head.sub(budget, cut), own


class TestWideLemmaSteps(unittest.TestCase):
    """A `lemma` step over thousands of literals: Lean's cost on it must grow with the clause, not faster."""

    @classmethod
    def setUpClass(cls):
        if not lia._z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def check_lemma_step_budget(self, count, width):
        source = lia.pinned_negated_distinct_source(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lemma, premise, found = widest_lemma(graph)
        self.assertEqual(found, width)
        text = proof_to_lean.reconstruct(source, certificate)
        cut, own = lemma_step_cut(text, lemma, premise, _HEARTBEATS_PER_LITERAL * width)
        root = "proof_step_%d" % lemma
        self.assertIn(root, own)
        self.assertNotIn("proof_step_%d" % premise, own)
        _, report = lean_test_support.check(self, source, text=cut, theorems=(root,), timeout=900)
        self.assertIn("%s' depends on axioms: %s" % (root, _STANDARD_AXIOMS), report)

    def test_a_lemma_step_over_fifteen_hundred_literals_stays_within_a_linear_heartbeat_budget(self):
        # The negated 56-term distinct: its widest `lemma` step discharges
        # 1,539 hypotheses into a clause of 1,539 literals, proved today as
        # one chain of 1,538 classical_or_intro, each of whose implicit
        # arguments is the rest of the clause and the type of the rest of the
        # refutation. Measured on 2026-12-05 (bisecting this budget): the
        # step's own declarations (its theorem, the clause's definition, the
        # helpers) need 14,140 to 14,901 thousand heartbeats, 9.4 a literal,
        # where the 779-literal step of 40 terms needs 5,086 to 5,477 (6.7 a
        # literal) and the 3,159-literal one of 80 terms 50,533 to 52,638
        # (16.3), so the budget here, 8 a literal (12,312), is reached today.
        # The cut takes 14 s of Lean at 1.94 GB, 11.5 s of them the chain
        # (2.5 s with the chain stubbed), most of it after elaboration (5.0 s
        # processing the pre-definitions, 3.1 s in the kernel). The scratch
        # prototypes need 3,288 to 3,444 (a theorem per piece; the cut takes
        # 2.4 s) and 7,781 to 8,000 (one line; 2.6 s).
        self.check_lemma_step_budget(56, 1539)

    def test_each_piece_of_a_wide_lemma_step_stays_within_a_budget_independent_of_the_width(self):
        # The cut of the test above, where each declaration of the 1,539-
        # literal step's 49 pieces gets _HEARTBEATS_PER_PIECE instead of 8 a
        # literal of the clause (12,312), and the step's other declarations
        # keep that.
        source = lia.pinned_negated_distinct_source(56)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lemma, premise, width = widest_lemma(graph)
        self.assertEqual(width, 1539)
        text = proof_to_lean.reconstruct(source, certificate)
        cut, own = lemma_step_cut(text, lemma, premise, _HEARTBEATS_PER_LITERAL * width)
        pieces = [name for name in own if name.startswith("clause_%d_" % lemma)]
        self.assertEqual(len(pieces), 3 * 49)
        cut, budgeted = re.subn(
            r"^set_option maxHeartbeats %d in\n((?:theorem|def) clause_%d_)" % (_HEARTBEATS_PER_LITERAL * width, lemma),
            r"set_option maxHeartbeats %d in\n\1" % _HEARTBEATS_PER_PIECE, cut, flags=re.M)
        self.assertEqual(budgeted, len(pieces))
        root = "proof_step_%d" % lemma
        _, report = lean_test_support.check(self, source, text=cut, theorems=(root,), timeout=900)
        self.assertIn("%s' depends on axioms: %s" % (root, _STANDARD_AXIOMS), report)

    @lean_test_support.slow("a negated 100-term distinct: export 21 s, a cut of 2.9 MB, about 15 s of Lean")
    def test_a_lemma_step_over_five_thousand_literals_stays_within_a_linear_heartbeat_budget(self):
        # The negated 100-term distinct, 4,950 pairs: its widest `lemma`
        # step has 4,949 literals. With the budget of 8 thousand heartbeats
        # a literal (39,592) Lean stops today after 11 s at `isDefEq` in the
        # chain; unbudgeted that cut fails after 187 s at 10.9 GB, "(kernel)
        # excessive memory consumption detected" (2026-12-05). The scratch
        # prototypes need 10,500 to 10,906 (a theorem per piece; the cut
        # verifies in 12.7 s at 1.67 GB) and 31,875 to 33,437 (one line; 12.8
        # s at 1.76 GB).
        self.check_lemma_step_budget(100, 4949)

    @lean_test_support.slow("a negated 100-term distinct: 8.8 MB of Lean, about 50 s as a chain of modules")
    def test_a_negated_hundred_term_distinct_verifies(self):
        # (not (distinct x0 ... x99)) with every xi pinned to i, QF_LIA: Z3
        # answers unsat and the clause-log export takes 3.5 s, the Lean text
        # (8.8 MB, a chain of 9 modules) 17.6 s. Measured on 2026-12-05: Lean
        # rejects it after 206 s, "(kernel) excessive memory consumption
        # detected" (101 errors) in the module of the `lemma` step over 4,949
        # literals, at a 10.0 GB peak; the module took 180 s. Its other wide
        # steps are chains of 3,297, 1,645, and 646 literals. The negated
        # 80-term distinct (3,160 pairs, 5.58 MB) verifies in 126.7 s at 5.79
        # GB, 66 s of it in its 3,159-literal chain (closure of that step:
        # 72.3 s at 5.04 GB, 5.9 s with the chain stubbed), 56 terms in 18.3 s
        # at 3.06 GB, 40 terms in 4.5 s at 1.41 GB. With every chain of the
        # texts in pieces of 32 literals over named tails (the first scratch
        # prototype above, a theorem per piece): 3.1 s at 1.01 GB, 5.6 s at
        # 1.62 GB, 26.2 s at 2.54 GB, and the 100-term text verifies as 10
        # modules in 48.9 s at a 1.06 GB peak (this test: 70.5 s; with the
        # one-line prototype 70.8 s).
        source = lia.pinned_negated_distinct_source(100)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lia")
        self.assertEqual(certificate["rule_counts"]["th-lemma"], 4950)
        graph = proof_to_lean._validate_graph(source, certificate)
        self.assertEqual(widest_lemma(graph)[2], 4949)
        _, report = lean_test_support.check(self, source, certificate, timeout=1500)
        self.assertIn(".unsat' depends on axioms: " + _STANDARD_AXIOMS, report)


class TestLemmaStepPieces(unittest.TestCase):
    """proof_to_lean._cases_lemma_pieces on its own, over clauses of propositions."""

    def test_pieces_prove_their_clause_whatever_the_last_piece(self):
        # Clauses one literal wider than _CHUNKED_OPERANDS (a last piece of
        # one literal, a tail and a refutation of that literal alone), of a
        # whole number of pieces, and with a last piece of all but one
        # stride. Every other literal is a negation, whose hypothesis is its
        # argument (proved by contradiction from the refutation), one
        # literal discharges nothing, one discharges two hypotheses. Lean
        # accepts each clause with the standard axioms, and rejects the
        # pieces for a clause short of its last literal.
        stride, base = proof_to_lean._AND_ELIM_STRIDE, proof_to_lean._CHUNKED_OPERANDS
        graph = types.SimpleNamespace(valuation="", fragment="")  # declarations over _atoms alone
        counts = (base + 1, base + stride, base + 2 * stride - 1)
        # The recursion limit every reconstructed text raises for its wide
        # connectives (proof_to_lean.reconstruct), here for the clauses.
        lines = ["set_option maxRecDepth 100000"] + proof_to_lean._CLASSICAL_CONTRADICTION_LEMMA
        lines += proof_to_lean._CLASSICAL_DISJUNCT_LEMMA + [""]
        lines += ["def formula_%d (_atoms : Nat -> Prop) : Prop := %s" % (
            index, "(Not (_atoms %d))" % index if index % 2 else "(_atoms %d)" % index)
            for index in range(max(counts))]

        def theorem(count, clause_count):
            literals = list(range(count))
            discharges = [(position, position % 2 == 1) for position in reversed(literals) if position != 5]
            discharges.append((8, False))
            hypotheses = ["(_atoms %d)" % position if negated else "(Not (formula_%d _atoms))" % position
                          for position, negated in discharges]
            clause = 10 ** 6 + count
            pieces, term = proof_to_lean._cases_lemma_pieces(graph, clause, 1, literals, discharges)
            self.assertEqual(sum(line.count("private theorem clause_") for line in pieces), -(-count // stride))
            self.assertEqual(sum(line.count("(classical_or_intro ") for line in pieces), count - 1)
            return pieces + [
                "def formula_%d (_atoms : Nat -> Prop) : Prop := %s" % (
                    clause, proof_to_lean._fold("Or", ["(formula_%d _atoms)" % index for index in range(clause_count)],
                                                "False")),
                "theorem wide_%d (_atoms : Nat -> Prop) (_step_1 : %s -> False) : (formula_%d _atoms) :=" % (
                    count, " -> ".join(hypotheses), clause),
                "  " + term, "#print axioms wide_%d" % count, ""]

        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "accepted.lean"
            path.write_text("\n".join(lines + [line for count in counts for line in theorem(count, count)]))
            result = lean_test_support.run_check_lean(path, timeout=600)
            self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-3000:])
            report = " ".join(result.stdout.split())
            for count in counts:
                self.assertIn("'wide_%d' depends on axioms: %s" % (count, _STANDARD_AXIOMS), report)
            path = Path(directory) / "short.lean"
            path.write_text("\n".join(lines + theorem(counts[0], counts[0] - 1)))
            result = lean_test_support.run_check_lean(path, timeout=600)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("type mismatch", (result.stdout + result.stderr).lower())


if __name__ == "__main__":
    unittest.main()
