############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Scale tests for the clause of an asserted equivalence q = S over a wide
# connective S that Z3 logs as assumed: (or (not q) S) of q = (or a0 ...
# a(n-1)) (true_disjunction_of_false_atoms) and (or q (not S)) of q = (and a0
# ... a(n-1)) (false_conjunction_of_true_atoms). The replay ties it to the
# equivalence, a leaf conjunct, through a cnf lemma, and the reconstruction
# proves that lemma.
############################################
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import false_conjunction_of_true_atoms, true_disjunction_of_false_atoms

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class TestClauseOfAWideEquivalence(unittest.TestCase):
    """The clause (or (not q) S) of the asserted q = S, S an or of n atoms, beyond about 18,500 atoms.

    Measured 2026-12-11 on the build of 8ac051c40 (no C++ change since; one
    Lean at a time, `scripts/check_lean.sh` on the chain of modules;
    state/iter-165):

        atoms           3,200     6,400     12,800    16,000   18,000   19,000         20,000           25,600
        export          1.9 s     3.9 s     8.4 s     10.6 s   13.3 s   -              FAILS after      FAILS after
                                                                                       186 s            284 s
        reconstruct     1.1 s     3.3 s     2.5 s     -        -        -              -                -
        Lean text       1.65 MB   3.34 MB   6.76 MB   -        -        -              -                -
        the tie         decided   decided   decided   decided  decided  cut off        cut off          cut off

    Z3 logs the clause as assumed, and _Replay.assume ties it to the
    equivalence by one bounded solver check of `Implies(q == S, clause)`
    under the fixed proof_clause_log._RLIMIT (200,000): asserting the
    equivalence and the negated clause costs the check in proportion to n,
    and from about 18,500 atoms it comes back unknown. The replay then
    checks every other leaf alone against the clause (20,000 checks, each
    over the whole clause, cut off too: 168 of the 208 s at 20,000 atoms),
    and the last resort, an unsat core over all leaves, is cut off as well:
    "resource limit reached while tying an assumed clause to the
    assertions". Nothing else stops the input: with the clause tied to the
    equivalence (emulated in scratch by _RLIMIT ten times larger, and by a
    prototype that ties it without a solver, the same text byte for byte)
    the 20,000 atoms export in 12.5 to 13.8 s, reconstruct in 4.2 s to
    10.65 MB, and Lean verifies it as 10 modules in 88.8 s at 3.01 GB.

    The and side, (or q (not S)) of q = (and ...), is still decided at 20,000
    atoms; both are one shape, a two-literal clause of a leaf equivalence,
    and with the solver's budget cut to nothing (the fast test) both fail
    today the same way.
    """

    def export(self, source, timeout=None):
        return proof_certificate.export_clause_log_certificate(source, timeout=timeout)

    def assert_verifies(self, source, certificate, text, timeout):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=timeout)
        self.assertNotIn("sorryAx", report)
        if "does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",") if name.strip()}, _STANDARD_AXIOMS)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_clause_of_an_equivalence_leaf_is_tied_without_the_solver(self):
        # A model of the cliff at 400 atoms: with the bounded checks' budget
        # at 1 every check of the replay is cut off, as the tie's check is
        # from about 18,500 atoms at the default budget. The clause is one of
        # the two of a leaf equivalence q = S, whatever S's width; a tie that
        # needs no solver does not depend on the budget, and Lean proves the
        # lemma it makes (nothing is trusted). Today both exports fail:
        # "resource limit reached while tying an assumed clause to the
        # assertions: Or(Not(q), Or(a0, ...))" and "...: Or(q, Not(And(a0,
        # ...)))". Export about 0.2 s and Lean about 1 s each once tied.
        for name, make in (("or", true_disjunction_of_false_atoms), ("and", false_conjunction_of_true_atoms)):
            with self.subTest(gate=name):
                source = make(400)
                with patch.object(proof_clause_log, "_RLIMIT", 1):
                    certificate = self.export(source)
                self.assertEqual(certificate["fragment"], "propositional")
                text = proof_to_lean.reconstruct(source, certificate)
                self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("q = (or a0 ... a19999), about 11 MB of Lean: today the replay cannot tie the clause "
                            "(or (not q) S) within its fixed rlimit and the export fails; about 14 s of export, "
                            "4 s of reconstruction, and 90 s of Lean once it is tied to the equivalence")
    def test_the_clause_of_an_equivalence_over_twenty_thousand_atoms_exports_and_verifies(self):
        # The export's own limit, 120 s for each z3 run and for the replay,
        # about nine times the 13.8 s it takes once the clause is tied; today
        # the replay checks every leaf alone after the cut-off check and fails
        # after 120 s ("the clause-log replay exceeded the time limit") or
        # with "resource limit reached while tying an assumed clause" (186 s
        # with the default limits). Emulated fix: 88.8 s of Lean at 3.01 GB,
        # 10 modules. A wide margin for Lean.
        count = 20000
        source = true_disjunction_of_false_atoms(count)
        certificate = self.export(source, timeout=120)
        self.assertEqual(certificate["fragment"], "propositional")
        text = proof_to_lean.reconstruct(source, certificate)
        # 533 characters an atom with the emulated tie (528 at 12,800 today).
        self.assertLessEqual(len(text), 700 * count, "%d characters for %d atoms" % (len(text), count))
        self.assert_verifies(source, certificate, text, timeout=480)


if __name__ == "__main__":
    unittest.main()
