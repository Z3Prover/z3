############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for wide and gates refuted in the classical slices, at thousands of
# operands. The and gate's clause (or S (not a1) ... (not an)) of a wide and
# S is proved by one chain over its operands (`proof_to_lean._and_gate_lemma`,
# `and_gate_step _df1 (... (and_gate_last _dfn))`), each step deciding its
# operand by that operand's decidability witness. The propositional slice
# passes its witnesses in one bundle (test_proof_to_lean_witnesses); the
# arithmetic and uninterpreted slices take them classically where they are
# used: every outlined lemma binds each witness it names by a `let _dfN :=
# Classical.propDecidable (formula_N ..)` of its own, one line under the
# other. So the lemma applying the def_axiom of an and of n operands nests n
# lets, and Lean's time on it grows faster than the square of n. Separately,
# the reconstruction matches each literal of a unit resolution against every
# unit (`proof_to_lean._resolution`), and the refutation resolves that clause
# against all n units: quadratic in Python.
############################################
from pathlib import Path
import re
import sys
import time
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import (denied_conjunction_of_true_equalities, false_conjunction_of_true_atoms,
                                     widest_def_axiom)

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def witness_bindings(text):
    """The most decidability witnesses one outlined lemma binds by a `let` or `have` of its own.

    Each such binding is a line of the lemma's term (`  let _df12 :=
    Classical.propDecidable (formula_12 _atoms _m)`), and each scopes over
    all the lines after it: n of them nest n binders, which Lean elaborates
    and checks each under all the ones before it.
    """
    most = 0
    for block in re.split(r"\n(?=(?:private )?theorem )", text):
        if block.startswith(("theorem proof_step_", "private theorem proof_step_")):
            most = max(most, len(re.findall(r"^\s*(?:let|have) _df?\d+\b", block, re.M)))
    return most


class _WideAndGate(unittest.TestCase):
    def certified(self, source, width, fragment):
        """Export and reconstruct source; return the certificate, the text, and the seconds of each stage.

        Checks that the refutation still resolves the and gate's clause over
        all width operands (a def-axiom of width + 1 literals) and that the
        text is outlined.
        """
        start = time.perf_counter()
        certificate = proof_certificate.export_clause_log_certificate(source)
        exported = time.perf_counter()
        text = proof_to_lean.reconstruct(source, certificate)
        reconstructed = time.perf_counter()
        self.assertEqual(certificate["fragment"], fragment)
        self.assertEqual(widest_def_axiom(certificate), width + 1,
                         "the refutation no longer uses the and gate's clause over all %d operands" % width)
        self.assertIn("theorem proof_step_", text, "the certificate is no longer outlined")
        return certificate, text, exported - start, reconstructed - exported

    def assert_verifies(self, source, certificate, text, timeout):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=timeout)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    def assert_reconstructed_within_export(self, export, reconstruct, what):
        # Exporting is z3's solve and trim and the Python replay of the log,
        # linear in these families; on the sample files the reconstruction
        # takes less (QF_IDL qlock-4-10-9 28.3 s export, 13.5 s reconstruct;
        # QF_UF NEQ004_size4 2.4 s, 1.1 s; 2026-12-06). Both are timed in the
        # same process, so the bound does not depend on the machine's speed.
        self.assertLessEqual(reconstruct, export,
                             "%s: the reconstruction took %.1f s, the export %.1f s" % (what, reconstruct, export))


class TestClassicalWitnessBindings(_WideAndGate):
    """A wide and gate in the uninterpreted slice: one `let` a decidability witness, nested.

    denied_conjunction_of_true_equalities(n): (or p (not (and (= x0 y0) ...
    (= x(n-1) y(n-1))))), (not p), every equality asserted (fragment
    qf_uf). The refutation is the and gate's clause of the conjunction, a
    def_axiom over n + 1 literals, resolved against the n asserted
    equalities. The def_axiom lemma takes the n witnesses as instance
    arguments; the outlined lemma applying it binds each by its own `let
    _dfN := Classical.propDecidable (formula_N _atoms _m)`, n lines one
    under the other, then applies `@def_axiom_M _atoms _m _df3 _df6 ...`.

    Measured 2026-12-06 on the build of 39d4b9a6d, one Lean at a time
    (`lake env lean --trust=0 -DwarningAsError=true --memory=8192` with the
    profiler on, one file; above 8 MB the chain of 1 MB modules
    `lean_test_support.check` writes, no profiler):

        equalities              1,600      3,200      6,400          12,800
        Lean text               1.56 MB    3.15 MB    6.38 MB        12.88 MB (14 modules)
        witness lets in a lemma 1,601      3,201      6,401          12,801
        Lean                    6.5 s      30.2 s     FAILS 131.0 s  FAILS 268.3 s
          that lemma            3.09 s     22.7 s     97.6 s, out    224.3 s its module, out
          peak                  1.69 GB    3.69 GB    5.06 GB        3.53 GB

    ("out": "(deterministic) timeout at `isDefEq`, maximum number of
    heartbeats (200000)" in that lemma.) A scratch rewrite of the same
    texts (state/iter-158/scratch/proto.py; not the fix) drops a lemma's
    witness lets and writes each use as `(Classical.propDecidable
    (formula_N _atoms _m))`:

        equalities              1,600      3,200      6,400          12,800
        Lean text               1.52 MB    3.08 MB    6.23 MB        12.57 MB (14 modules)
        Lean                    4.0 s      9.0 s      32.1 s         104.1 s
          that lemma            0.10 s     0.23 s     0.42 s
          peak                  1.20 GB    2.07 GB    3.86 GB        2.34 GB

    In the sample texts a lemma binds at most 240 such lets (QF_LRA
    simple_startup_15nodes; 11 lemmas of all the saved texts bind more than
    64). The tests assert what any fix that does not nest a binder a
    witness gives: few witness bindings in a lemma, and Lean's verdict where
    it fails today.
    """

    # Bindings a lemma may nest: the chunk of _AND_ELIM_STRIDE twice, as the
    # `fun` nesting bounds of test_proof_to_lean_wide and _witnesses.
    NESTING = 2 * proof_to_lean._AND_ELIM_STRIDE
    # The whole text, an operand: 970 to 1,010 bytes today, 950 to 980 in the
    # scratch rewrite (TestWideAndGateClauses.BYTES_AN_OPERAND).
    BYTES_AN_OPERAND = 1500

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_denied_and_of_eight_hundred_equalities_binds_few_witnesses_in_a_lemma(self):
        # Today the lemma applying the def_axiom binds all 801 witnesses by a
        # let each (Lean 2.4 s for the whole text, 0.94 GB); the scratch
        # rewrite none (2.0 s, 0.79 GB).
        count = 800
        source = denied_conjunction_of_true_equalities(count)
        certificate, text, _, _ = self.certified(source, count, "qf_uf")
        self.assertLessEqual(witness_bindings(text), self.NESTING,
                             "decidability witnesses bound one under the other in a lemma of the certificate of a "
                             "denied and of %d equalities" % count)
        self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a denied and of 6,400 equalities: Lean fails today after about 130 s (heartbeats in the "
                            "lemma nesting 6,401 witness lets); about 32 s in the scratch rewrite")
    def test_a_denied_and_of_sixty_four_hundred_equalities_verifies(self):
        # Export and reconstruction take about 18 s today. A wide margin: the
        # scratch rewrite's 6.23 MB verified in 32.1 s at 3.86 GB.
        count = 6400
        source = denied_conjunction_of_true_equalities(count)
        certificate, text, _, _ = self.certified(source, count, "qf_uf")
        self.assert_verifies(source, certificate, text, timeout=600)
        self.assertLessEqual(len(text), self.BYTES_AN_OPERAND * count,
                             "the certificate of a denied and of %d equalities is %d characters" % (count, len(text)))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a denied and of 12,800 equalities, a chain of 14 modules: Lean fails today after about "
                            "270 s and the reconstruction takes 50 s against a 9 s export; about 104 s of Lean and a "
                            "5 s reconstruction with both prototypes")
    def test_a_denied_and_of_twelve_thousand_eight_hundred_equalities_certifies(self):
        # Today: export 9.3 s, reconstruction 50.5 s (TestWideUnitResolution),
        # Lean out of heartbeats in module 10 of 14 after 268.3 s. With the
        # scratch rewrite and the indexed unit matching: reconstruction 4.6 s,
        # Lean 104.1 s at 2.34 GB.
        count = 12800
        source = denied_conjunction_of_true_equalities(count)
        certificate, text, export, reconstruct = self.certified(source, count, "qf_uf")
        self.assert_verifies(source, certificate, text, timeout=900)
        self.assertLessEqual(len(text), self.BYTES_AN_OPERAND * count,
                             "the certificate of a denied and of %d equalities is %d characters" % (count, len(text)))
        self.assert_reconstructed_within_export(export, reconstruct, "a denied and of %d equalities" % count)


class TestWideUnitResolution(_WideAndGate):
    """The reconstruction of a unit resolution of a wide clause against all its units.

    `proof_to_lean._resolution` finds the unit eliminating each literal of
    the clause by comparing the literal with every unit (`for literal ...:
    for unit in units`), so a clause of n literals resolved against n units
    costs n squared comparisons, each a few `graph.kind`, `graph.conclusion`
    and `terms` lookups (123 million `kind` calls at 6,400 atoms). No Lean.

    Measured 2026-12-06 on the build of 39d4b9a6d, wall time of
    `export_clause_log_certificate` and of `reconstruct` in one process:

        false_conjunction_of_true_atoms(n)   3,200      6,400      12,800
        export                               1.7 s      3.5 s      7.1 s
        reconstruct                          3.2 s      12.1 s     47.4 s
          with an index of the units         0.4 s      0.7 s      1.6 s

        denied_conjunction_of_true_equalities(n)   1,600   3,200   6,400    12,800
        export                                     1.2 s   2.2 s   4.5 s    9.3 s
        reconstruct                                1.2 s   3.8 s   13.3 s   50.5 s
          with an index of the units               0.5 s   1.0 s   2.1 s    4.6 s

    (cProfile at 6,400 atoms: 42.2 of 44.5 s in three `_resolution` calls.)
    The index (state/iter-158/scratch/proto.py, `install`; not the fix) maps
    each unit's term and negated term to the units in order and gives the
    same eliminations, so the same text. The tests assert that the
    reconstruction takes no longer than the export.
    """

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_an_and_of_sixty_four_hundred_true_atoms_reconstructs_within_its_export_time(self):
        # Today 12.1 s against a 3.5 s export; 0.7 s with an index of the units.
        count = 6400
        _, _, export, reconstruct = self.certified(false_conjunction_of_true_atoms(count), count, "propositional")
        self.assert_reconstructed_within_export(export, reconstruct, "an and of %d true atoms" % count)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_denied_and_of_sixty_four_hundred_equalities_reconstructs_within_its_export_time(self):
        # Today 13.3 s against a 4.5 s export; 2.1 s with an index of the units.
        count = 6400
        _, _, export, reconstruct = self.certified(denied_conjunction_of_true_equalities(count), count, "qf_uf")
        self.assert_reconstructed_within_export(export, reconstruct, "a denied and of %d equalities" % count)


class TestClassicalWitnessesInPlace(unittest.TestCase):
    """`proof_to_lean._classical_witnesses_in_place` on hand-written lemma lines (atom witnesses `_dN`; no graph)."""

    LIMIT = proof_to_lean._CLASSICAL_WITNESS_LETS

    def lemma(self, count):
        names = ["_d%d" % atom for atom in range(count)]
        body = ["  let _step_%d := (@def_axiom_9 _atoms _m %s)" % (index, name) for index, name in enumerate(names)]
        return body, ["  _step_0"], names

    def test_a_lemma_naming_many_witnesses_writes_them_in_place(self):
        body, conclusion, names = self.lemma(self.LIMIT + 1)
        new_body, new_conclusion, kept = proof_to_lean._classical_witnesses_in_place(None, body, conclusion, names)
        self.assertEqual(kept, [])
        self.assertEqual(new_conclusion, conclusion)
        self.assertEqual(new_body[3], "  let _step_3 := (@def_axiom_9 _atoms _m (Classical.propDecidable (_atoms 3)))")
        self.assertNotRegex("\n".join(new_body), r"\b_d\d+\b")

    def test_a_lemma_naming_few_witnesses_keeps_its_lets(self):
        body, conclusion, names = self.lemma(self.LIMIT)
        self.assertEqual(proof_to_lean._classical_witnesses_in_place(None, body, conclusion, names),
                         (body, conclusion, names))

    def test_a_lemma_binding_a_name_of_a_witness_shape_keeps_its_lets(self):
        # An array default fact is named like an atom's witness; written in
        # place it would become `have (Classical.propDecidable ..) := ..`.
        body, conclusion, names = self.lemma(self.LIMIT + 1)
        for binder in ("  have _d70 := _default_const _h 3", "  have _d70 : _default g a = v := rfl",
                       "  fun _hyp1 _d70 =>"):
            lines = body + [binder]
            self.assertEqual(proof_to_lean._classical_witnesses_in_place(None, lines, conclusion, names),
                             (lines, conclusion, names), binder)


if __name__ == "__main__":
    unittest.main()
