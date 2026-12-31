############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Scale tests for a wide clause that Z3 simplified under a unit before it
# logged it (wide_clause_under_a_unit): one assertion `not b`, `b or 1 <= x0
# or ... or 1 <= x(n-1)`, and every `xi < 1`. The replay ties the logged
# clause (b cut) to the conjuncts that imply it through a cnf lemma, and the
# reconstruction proves that lemma structurally (_PropositionalProver), with
# grind over the unfolded statement as its fallback.
############################################
from pathlib import Path
import re
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import lemma_texts, wide_clause_under_a_unit

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The grind fallback of a structural proof, `| (unfold ...` with its names over
# as many lines as they take (_unfold_tactic), then `grind (splits := 64))`.
_FALLBACK = re.compile(r"\n    \| \(unfold .*?\n\s+grind \(splits := 64\)\)", re.S)


class TestWideClauseUnderAUnitAtScale(unittest.TestCase):
    """The clause of wide_clause_under_a_unit(n) beyond about 7,000 bounds.

    Measured 2026-12-11 on the build of 1f1108568 (one Lean at a time,
    `scripts/check_lean.sh` on the chain of modules; state/iter-163):

        bounds              1,600     6,400      8,000          12,800
        export              1.8 s     7.1 s      8.9 s          FAILS: replay over its time limit
        reconstruct         0.9 s     7.5 s      6.6 s          -
        Lean text           2.56 MB   10.40 MB   12.07 MB       -
        cnf lemma           249 kB    1,006 kB   316 kB, grind  -
                                                 fallback alone
        Lean                          51.3 s     FAILS 110.5 s  -
          peak                        1.69 GB    7.62 GB        -

    Two fixed limits meet a cost that grows with the width:

    - The replay (proof_clause_log._Replay.assume) ties the clause to its two
      leaves, `not b` and the disjunction, by an unsat core of every leaf
      conjunct (_leaf_core). That check runs under the fixed _RLIMIT and comes
      back without a core somewhere between 6,400 and 8,000 leaves. Up to
      _CHECKED_CONJUNCTS (8,192) the and is checked whole and the clause is
      tied to it instead; above, the replay checks each conjunct alone against
      the clause, every check over all n bounds and cut off by the rlimit
      (unknown): 2,899 checks in 55 s at 8,400 bounds, 0.12 s a check at
      12,800, about 25 minutes in all, past the replay's limit (600 s by
      default; 300 s measured).
    - The cnf lemma's structural proof costs about 156 characters a bound in
      all (154 at 400 bounds, 157 at 6,400; 132 of them the prover's
      refutations and resolve_second steps), so near 6,400 bounds it reaches
      the prover's fixed budget (_STRUCTURAL_REWRITE_CHARS, 1,000,000) and is
      not written: the lemma is its fallback alone, `unfold` of every
      definition of the statement (24,000 names at 8,000 bounds) and grind,
      which runs out of 1,000,000 heartbeats "at `transform`" (the unfold is
      quadratic in the statement), then the kernel's memory.

    With both emulated in a scratch exporter (state/iter-163/scratch
    gen_text.py: _RLIMIT ten times larger, so the leaf core is found, and
    the prover's character budget four times larger; not the fix, which must
    not raise either), both sizes verify: 8,000 bounds 13.02 MB, 67.8 s, 1.95
    GB; 12,800 bounds export 14.5 s, reconstruct 25.0 s, 20.90 MB, 126.0 s,
    3.03 GB (the module of the cnf lemma 49.1 s).
    """

    # Characters of the cnf lemma (statement, structural proof, and fallback
    # if any) per bound at most: 156 today. At 12,800 bounds that is 1,024,000
    # characters in all, about the prover's budget today; a literal, not the
    # budget constant, so that raising the constant does not loosen it.
    CHARACTERS_A_BOUND = 80

    def cnf_lemma(self, text, count):
        """The one cnf lemma of the text, which must keep a structural proof and be at most CHARACTERS_A_BOUND a bound."""
        lemmas = lemma_texts(text)
        self.assertEqual(len(lemmas), 1, count)
        lemma = lemmas[0]
        proof = lemma.split(":= by\n", 1)[1]
        if proof.lstrip().startswith("unfold "):
            self.fail("the cnf lemma of %d bounds is its grind fallback alone (%d characters): %s ..."
                      % (count, len(lemma), lemma[:200]))
        self.assertLessEqual(len(lemma), self.CHARACTERS_A_BOUND * count,
                             "the cnf lemma of %d bounds takes %d characters, %.1f a bound"
                             % (count, len(lemma), len(lemma) / count))
        return lemma

    def certify(self, count, export_timeout, lean_timeout):
        source = wide_clause_under_a_unit(count)
        certificate = proof_certificate.export_clause_log_certificate(source, timeout=export_timeout)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text = proof_to_lean.reconstruct(source, certificate)
        self.cnf_lemma(text, count)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=lean_timeout)
        self.assertNotIn("sorryAx", report)
        axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0] if "depends on axioms" in report else ""
        self.assertLessEqual({name.strip() for name in axioms.split(",") if name.strip()}, _STANDARD_AXIOMS)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_cnf_lemma_of_a_clause_under_a_unit_takes_at_most_eighty_characters_a_bound(self):
        # Today 249,362 characters at 1,600 bounds (155.9 a bound; 211,635 of
        # them the structural attempt, 37,613 the fallback): at that rate the
        # structural proof is over the prover's budget from about 6,400 bounds.
        # Export and reconstruction take about 3 s.
        count = 1600
        source = wide_clause_under_a_unit(count)
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        self.cnf_lemma(text, count)
        # The structural proof alone (the fallback, if any, dropped) is checked
        # by Lean on a narrower clause, about 5 s: the fallback would prove the
        # lemma whatever the structural attempt is.
        narrow = wide_clause_under_a_unit(400)
        certificate = proof_certificate.export_clause_log_certificate(narrow)
        text = proof_to_lean.reconstruct(narrow, certificate)
        self.cnf_lemma(text, 400)
        structural = _FALLBACK.sub("", text)
        self.assertNotRegex(structural, r"\n\s+\| \(unfold ")
        _, report = lean_test_support.check(self, narrow, certificate, text=structural, timeout=300)
        self.assertNotIn("sorryAx", report)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("8,000 bounds under a unit, about 12 MB of Lean: today the cnf lemma is its grind fallback "
                            "alone and Lean fails after 110 s at 7.6 GB; about 70 s once it keeps a structural proof")
    def test_a_clause_of_eight_thousand_bounds_under_a_unit_verifies(self):
        # Export 8.9 s and reconstruction 6.6 s today; then the cnf lemma
        # assertion fails (316 kB, the fallback alone). Emulated fix: 67.8 s
        # of Lean at 1.95 GB. A wide margin for Lean.
        self.certify(8000, export_timeout=120, lean_timeout=420)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("12,800 bounds under a unit, about 20 MB of Lean: today the replay checks every conjunct "
                            "alone and exceeds its time limit; about 15 s of export and 130 s of Lean once tied to "
                            "its two leaves with a structural cnf lemma")
    def test_a_clause_of_twelve_thousand_eight_hundred_bounds_under_a_unit_exports_and_verifies(self):
        # The export's own limit, 120 s for each z3 run and for the replay,
        # eight times the 14.5 s it takes once the clause is tied to its
        # leaves; today the replay needs about 25 minutes and the export fails
        # after 120 s ("the clause-log replay exceeded the time limit").
        self.certify(12800, export_timeout=120, lean_timeout=480)


def clause_under_units(count, units, position=0):
    """One assertion: not b0 ... not b(units-1), an or of the b's (from position on) and count bounds 1 <= xi, every xi < 1."""
    lines = ["(set-logic QF_LRA)"] + ["(declare-const b%d Bool)" % index for index in range(units)]
    lines += ["(declare-const x%d Real)" % index for index in range(count)]
    disjuncts = ["(<= 1.0 x%d)" % index for index in range(count)]
    disjuncts[position:position] = ["b%d" % index for index in range(units)]
    lines.append("(assert (and %s (or %s) %s))" % (
        " ".join("(not b%d)" % index for index in range(units)), " ".join(disjuncts),
        " ".join("(< x%d 1.0)" % index for index in range(count))))
    return "\n".join(lines + ["(check-sat)", ""])


def units_scattered(count, positions):
    """As clause_under_units, but the b's at the given positions of the final or, one unit each."""
    lines = ["(set-logic QF_LRA)"] + ["(declare-const b%d Bool)" % index for index in range(len(positions))]
    lines += ["(declare-const x%d Real)" % index for index in range(count)]
    disjuncts = ["(<= 1.0 x%d)" % index for index in range(count)]
    for unit, position in sorted(enumerate(positions), key=lambda pair: pair[1]):
        disjuncts.insert(position, "b%d" % unit)
    lines.append("(assert (and %s (or %s) %s))" % (
        " ".join("(not b%d)" % index for index in range(len(positions))), " ".join(disjuncts),
        " ".join("(< x%d 1.0)" % index for index in range(count))))
    return "\n".join(lines + ["(check-sat)", ""])


class TestCutDisjunctionProof(unittest.TestCase):
    """The direct proof of a cnf lemma tying a clause cut under units (proof_to_lean._cut_disjunction_proof).

    The replay ties the clause to the or and the units by their literal keys
    (proof_clause_log._Replay._cut_disjunction); the lemma resolves the cut
    disjuncts off the or and, over an or defined in chunks, relays its chunks
    to the clause's, one theorem th_lemma_N_rK a chunk. Lean checks each
    text with the lemma's grind fallback dropped, so the direct proof is what
    is checked (about a second each).
    """

    def structural(self, source):
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        lemmas = lemma_texts(text)
        self.assertEqual(len(lemmas), 1)
        structural, dropped = _FALLBACK.subn("", text)
        self.assertEqual(dropped, 1)
        return certificate, text, structural

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_cut_disjuncts_are_resolved_and_the_chunks_relayed(self):
        # 255 bounds: the or (256 disjuncts) is written out, the clause's
        # lemma (257) in chunks, so no relay. Two units at 300 bounds: three
        # sources before the clause, the or in chunks from its third disjunct.
        for source, units, relays in ((wide_clause_under_a_unit(255), 1, 0), (clause_under_units(300, 2), 2, 9)):
            certificate, text, structural = self.structural(source)
            lemma = lemma_texts(text)[0]
            self.assertIn("refine Classical.byContradiction", lemma)
            self.assertEqual(lemma.count("(Or.resolve_left "), units)
            self.assertNotIn("(mt ", lemma)
            self.assertEqual(len(re.findall(r"^private theorem th_lemma_\d+_r\d+ ", text, re.M)), relays)
            _, report = lean_test_support.check(self, source, certificate, text=structural, timeout=300)
            self.assertNotIn("sorryAx", report)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_cnf_lemma_with_its_relays_takes_at_most_eighty_characters_a_bound(self):
        # TestWideClauseUnderAUnitAtScale.cnf_lemma measures the lemma alone;
        # its relay theorems th_lemma_N_rK carry the chunks of the proof, so
        # the same bound holds for both together (1,600 bounds: about 24 + 22
        # characters a bound). Export and reconstruction, about 3 s, no Lean.
        count = 1600
        source = wide_clause_under_a_unit(count)
        text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
        lemmas = lemma_texts(text)
        self.assertEqual(len(lemmas), 1)
        relays = re.findall(r"^private theorem th_lemma_\d+_r\d+ .*?(?=^\S)", text, flags=re.M | re.S)
        self.assertGreater(len(relays), 40)  # 50 today, one a chunk of the or
        size = len(lemmas[0]) + sum(len(relay) for relay in relays)
        self.assertLessEqual(size, TestWideClauseUnderAUnitAtScale.CHARACTERS_A_BOUND * count,
                             "the cnf lemma of %d bounds and its relays take %d characters, %.1f a bound"
                             % (count, size, size / count))



class TestDisjunctCutInsideTheOr(unittest.TestCase):
    """A clause Z3 cut out of a leaf or under a unit whose disjunct is not the or's first.

    The replay ties the clause to the or and the units by their literal keys
    wherever the cut disjuncts are (proof_clause_log._Replay._cut_disjunction),
    but the direct proof of the cnf lemma (proof_to_lean._cut_disjunction_proof)
    takes cut disjuncts off the front of the or only. With b anywhere else
    (wide_clause_under_a_unit(n, position), position > 0) the lemma goes to the
    propositional prover, about 162 characters a bound, and above its budget
    (_STRUCTURAL_REWRITE_CHARS) near 6,400 bounds it is the grind fallback
    alone. Measured 2026-12-11 on the build of d49246751 (state/iter-164):

        bounds, position of b    1,600, 800    8,000, 4,000
        export                   1.8 s         9.4 s
        reconstruct              1.3 s         5.2 s
        Lean text                2.57 MB       11.96 MB
        cnf lemma                259,209       198,994 characters, the grind
                                 (162.0 a      fallback alone
                                 bound)
        Lean                                   see the slow test

    With b first (position 0) the same lemma takes the direct proof since
    iter-163: about 24 characters a bound and 22 more in its relay theorems
    th_lemma_N_rK; 8,000 bounds verify in 48.2 s at 1.52 GB.

    This class replaces iter-163's test_a_disjunct_cut_inside_the_or_keeps_the_prover_proof
    of TestCutDisjunctionProof, which asserted that limit (the prover's `(mt `
    proof for b at position 50 of 100).
    """

    def lemma_and_relays(self, text, count):
        """The cnf lemma with its relay theorems: a structural proof of at most CHARACTERS_A_BOUND a bound in all."""
        lemmas = lemma_texts(text)
        self.assertEqual(len(lemmas), 1, count)
        proof = lemmas[0].split(":= by\n", 1)[1]
        if proof.lstrip().startswith("unfold "):
            self.fail("the cnf lemma of %d bounds is its grind fallback alone (%d characters): %s ..."
                      % (count, len(lemmas[0]), lemmas[0][:200]))
        relays = re.findall(r"^private theorem th_lemma_\d+_r\d+ .*?(?=^\S)", text, flags=re.M | re.S)
        size = len(lemmas[0]) + sum(len(relay) for relay in relays)
        self.assertLessEqual(size, TestWideClauseUnderAUnitAtScale.CHARACTERS_A_BOUND * count,
                             "the cnf lemma of %d bounds and its relays take %d characters, %.1f a bound"
                             % (count, size, size / count))
        return lemmas[0]

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_cnf_lemma_of_a_disjunct_cut_inside_the_or_takes_at_most_eighty_characters_a_bound(self):
        # Today 259,209 characters at 1,600 bounds for b at 800 (162.0 a
        # bound), the prover's proof; the same at position 1. Export and
        # reconstruction about 3 s each, no Lean.
        count = 1600
        for position in (1, count // 2, count - 1, count):
            source = wide_clause_under_a_unit(count, position)
            text = proof_to_lean.reconstruct(source, proof_certificate.export_clause_log_certificate(source))
            with self.subTest(position=position):
                self.lemma_and_relays(text, count)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_disjunct_cut_inside_the_or_is_proved_without_the_prover(self):
        # The structural proof alone (the grind fallback, if any, dropped) is
        # checked by Lean, about a second each: b in the middle and last of an
        # or written out (100 bounds), in a chunk after the first of an or in
        # chunks (300 bounds, b at 150), and two units together inside it
        # (clause_under_units). Today each lemma is the prover's proof, 162
        # characters a bound, and the size assertion fails first.
        for source, count in ((wide_clause_under_a_unit(100, 50), 100), (wide_clause_under_a_unit(100, 100), 100),
                              (wide_clause_under_a_unit(300, 150), 300), (clause_under_units(300, 2, 170), 300)):
            certificate = proof_certificate.export_clause_log_certificate(source)
            text = proof_to_lean.reconstruct(source, certificate)
            self.lemma_and_relays(text, count)
            structural = _FALLBACK.sub("", text)
            self.assertNotRegex(structural, r"\n\s+\| \(unfold ")
            _, report = lean_test_support.check(self, source, certificate, text=structural, timeout=300)
            self.assertNotIn("sorryAx", report)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_cut_disjuncts_at_the_edges_of_the_chunks_are_proved_without_the_prover(self):
        # The walk's edges, each checked by Lean with the fallback dropped
        # (about 2 s each): units on both sides of a chunk boundary of the or
        # (300 bounds: b's at 31, 32, 63, 64); b alone in the or's last chunk,
        # which the walk refutes without a relay (288 bounds, b at 288); and an
        # or of 256 disjuncts, written out, against a clause of 257 in chunks
        # (254 bounds, b's at 10 and 100).
        for count, positions in ((300, [31, 32, 63, 64]), (288, [288]), (254, [10, 100])):
            source = units_scattered(count, positions)
            certificate = proof_certificate.export_clause_log_certificate(source)
            text = proof_to_lean.reconstruct(source, certificate)
            with self.subTest(count=count, positions=positions):
                self.assertNotIn("(mt ", self.lemma_and_relays(text, count))
                structural = _FALLBACK.sub("", text)
                self.assertNotRegex(structural, r"\n\s+\| \(unfold ")
                _, report = lean_test_support.check(self, source, certificate, text=structural, timeout=300)
                self.assertNotIn("sorryAx", report)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("8,000 bounds with b in the middle of the or, about 12 MB of Lean: today the cnf lemma is "
                            "its grind fallback alone and Lean fails; about 50 s once it keeps a direct proof")
    def test_a_clause_of_eight_thousand_bounds_cut_in_the_middle_verifies(self):
        # Export 9.4 s, reconstruction 5.2 s; then today the cnf lemma
        # assertion fails (198,994 characters, the fallback alone). With b
        # first the same size verifies in 48.2 s at 1.52 GB (iter-163). A wide
        # margin for Lean.
        count = 8000
        source = wide_clause_under_a_unit(count, count // 2)
        certificate = proof_certificate.export_clause_log_certificate(source, timeout=120)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text = proof_to_lean.reconstruct(source, certificate)
        self.lemma_and_relays(text, count)
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=420)
        self.assertNotIn("sorryAx", report)
        axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0] if "depends on axioms" in report else ""
        self.assertLessEqual({name.strip() for name in axioms.split(",") if name.strip()}, _STANDARD_AXIOMS)


if __name__ == "__main__":
    unittest.main()
