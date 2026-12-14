############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the cost of the hypotheses of the clause log's unit-propagation
# lemmas in the generated Lean. _Replay.rup derives a learned clause by
# assuming the negation of each of its literals (a `hypothesis` step, shared
# by formula), propagating to a conflict, and discharging the hypotheses by
# a `lemma` step. A propagated step used twice is an outlined lemma
# (_outline_boundaries), and an outlined lemma under hypotheses states them:
# its statement restates every hypothesis formula it depends on, its proof
# binds them by `fun _hyp... =>`, and every lemma importing it passes them
# again (`proof_step_N _inputs _hyp...`). The text per step grows with the
# width of the learned clauses.
#
# Measured 2026-12-09 on the build of cc7ceb2d1 (state/iter-160/TESTS.md):
# most of those outlined lemmas are used inside one `lemma` step's
# derivation only, where the hypotheses are already bound:
#
#   SMT-LIB QF_IDL planning/plan-21 (120,727 proof steps, 6,273 lemma
#   steps discharging up to 56 hypotheses each): 85,968,907 bytes of Lean,
#   38.8 MB of them hypothesis premises, binders, and arguments (45%); of
#   the 39,849 outlined lemmas under hypotheses 32,846 are reached by one
#   lemma step's derivation alone (457,000 of their 484,457 restated
#   hypotheses). In iter-136's text (20.4 MB, before upstream 1d1e75344
#   changed z3's proof) these were 3.7 MB (18%): they grew ten times, the
#   rest of the text 2.8 times. Its slow test took 893 s and was removed
#   (2026-12-07).
#   QF_IDL DTP_k2_n35_c245_s9: 33,414,610 bytes, 27.8% of it hypotheses;
#   14,898 of 19,067 outlined lemmas under hypotheses are reached by one
#   lemma step's derivation.
#
# A scratch prototype that binds those steps once inside the lemma step's
# derivation, where its hypotheses are in scope, took plan-21 to 47,993,183
# bytes, DTP to 24,302,654 (verified, 156.6 s, 1.88 GB as 25 modules), and
# disjunctive_temporal_instance(2) from 975,486 to 830,647 (verified, 4.2 s).
############################################
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_lia import _STANDARD_AXIOMS, _z3_available, disjunctive_temporal_instance


def restated_hypotheses(source, certificate, text):
    """(occurrences, discharged): how often the text names a hypothesis formula, and the hypotheses discharged.

    occurrences counts the hypothesis formulas, as the reconstruction writes
    them (`(formula_N _atoms _vars)`), wherever they appear outside the
    definitions: in statements, in binders, in terms. discharged is the sum
    over the `lemma` steps of the hypotheses each discharges, the binders a
    proof of each lemma step's clause needs at the least. The ratio does not
    depend on how a binder or a lemma is named.
    """
    graph = proof_to_lean._validate_graph(source, certificate)
    dependencies, discharged, formulas = {}, 0, set()
    for node in range(len(graph.nodes)):
        if graph.decl(node).range != "Proof":
            continue
        if graph.kind(node) == z3.Z3_OP_PR_HYPOTHESIS:
            dependencies[node] = frozenset([graph.conclusion(node)])
            formulas.add(proof_to_lean._formula(graph, graph.conclusion(node)))
        elif graph.kind(node) == z3.Z3_OP_PR_LEMMA:
            discharged += len(dependencies[graph.arguments(node)[0]])
            dependencies[node] = frozenset()
        else:
            dependencies[node] = frozenset().union(*[dependencies[premise] for premise in graph.arguments(node)[:-1]])
    body = "\n".join(line for line in text.split("\n") if not line.startswith("def "))
    return sum(body.count(formula) for formula in formulas), discharged


class TestHypothesesOfOneDerivationAreBoundOnce(unittest.TestCase):
    """Steps under hypotheses used only inside one lemma step's derivation do not restate them."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_random_difference_clauses_restate_few_hypotheses(self):
        # disjunctive_temporal_instance(2): 4,678 proof nodes, 114
        # hypothesis formulas, 594 hypotheses discharged by its lemma steps.
        # Today the hypothesis formulas occur 2,384 times outside the
        # definitions (4.01 per discharged hypothesis; the prototype: 786,
        # 1.32) in 975,486 bytes of Lean (the prototype: 830,647).
        source = disjunctive_temporal_instance(2)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertGreater(certificate["rule_counts"]["lemma"], 100)
        text, report = lean_test_support.check(self, source, certificate)
        self.assertIn(_STANDARD_AXIOMS, report)
        occurrences, discharged = restated_hypotheses(source, certificate, text)
        self.assertGreater(discharged, 500)
        self.assertLessEqual(occurrences, 2 * discharged, (occurrences, discharged))
        self.assertLess(len(text), 900000)

    def test_bound_derivations_are_still_cut_into_chunks(self):
        # The steps of one lemma step's derivation are bound inside the
        # block of its premise, but a chunk end among them stays an outlined
        # lemma: no lemma binds more than _OUTLINE_CHUNK_STEPS steps
        # (largest at 500: 491 steps in DTP_k2_n35_c245_s9, 500 in plan-21).
        # At a chunk of 100 steps, disjunctive_temporal_instance(2) cuts
        # derivations it binds whole at 500 (349 steps in one lemma); the
        # chunk ends restate their hypotheses (1,243 occurrences of their
        # formulas against 786 at 500).
        source = disjunctive_temporal_instance(2)
        certificate = proof_certificate.export_clause_log_certificate(source)
        with patch.object(proof_to_lean, "_OUTLINE_CHUNK_STEPS", 100):
            text, report = lean_test_support.check(self, source, certificate)
        self.assertIn(_STANDARD_AXIOMS, report)
        lemmas = text.split("\nprivate theorem proof_step_")[1:]
        steps = [len(re.findall(r"^ +let _step_\d+(?: :=$| : | \()", lemma, re.MULTILINE)) for lemma in lemmas]
        self.assertLessEqual(max(steps), 100)
        unpatched = proof_to_lean.reconstruct(source, certificate).split("\nprivate theorem proof_step_")[1:]
        self.assertGreater(max(len(re.findall(r"^ +let _step_\d+(?: :=$| : | \()", lemma, re.MULTILINE))
                               for lemma in unpatched), 300)

    @lean_test_support.slow("QF_IDL DTP_k2_n35_c245_s9: export 16 s, Lean about 160 s as a chain of 25 modules")
    def test_disjunctive_temporal_refutation_restates_few_hypotheses(self):
        # SMT-LIB QF_IDL DTP/DTP_k2_n35_c245_s9: 104,666 proof steps, 690
        # hypothesis formulas, 32,586 hypotheses discharged. Today 33,414,610
        # bytes of Lean (verified as 34 modules, 165.8 s, 1.87 GB) and
        # 163,803 occurrences of the hypothesis formulas (5.03 per discharged
        # hypothesis); the prototype: 24,302,654 bytes, 50,687 (1.56).
        source = (_EXAMPLES / "data" / "QF_IDL_DTP_k2_n35_c245_s9.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text, report = lean_test_support.check(self, source, certificate)
        self.assertIn(_STANDARD_AXIOMS, report)
        occurrences, discharged = restated_hypotheses(source, certificate, text)
        self.assertLessEqual(occurrences, 2 * discharged, (occurrences, discharged))
        self.assertLess(len(text), 28000000)

    @lean_test_support.slow("QF_IDL plan-21: export and reconstruction about 65 s, no Lean")
    def test_planning_refutation_restates_few_hypotheses(self):
        # SMT-LIB QF_IDL planning/plan-21 (one assertion, a disjunction of
        # cases per time step): 120,727 proof steps, 1,277 hypothesis
        # formulas, 90,670 hypotheses discharged (lemma steps of up to 56).
        # Today 85,968,907 bytes of Lean and 627,659 occurrences of the
        # hypothesis formulas (6.92 per discharged hypothesis); the prototype:
        # 47,993,183 bytes, 138,313 (1.53). Lean is not run here: the whole
        # text took 893 s on 2026-12-07, past the 10-minute limit of a test.
        source = (_EXAMPLES / "data" / "QF_IDL_plan-21.cvc.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        occurrences, discharged = restated_hypotheses(source, certificate, text)
        self.assertGreater(discharged, 50000)
        self.assertLessEqual(occurrences, 2 * discharged, (occurrences, discharged))
        self.assertLess(len(text), 60000000)


if __name__ == "__main__":
    unittest.main()
