############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for propositional certificates with thousands of decidability
# witnesses. A propositional refutation stays free of Classical.choice where
# its lemmas allow (test_proof_to_lean_integration): its outlined lemmas take
# the decidability of each formula they decide by contradiction as a
# parameter, `(_dfN : Decidable (formula_N _atoms))`, pass on those of the
# lemmas they import, and the theorem `unsat` introduces each one
# constructively, `refute_with_decidable (formula_N _atoms) fun _dfN =>`, one
# line a witness, each `fun` scoping over the rest of the theorem. A circuit
# of gates has witnesses in proportion to its gates, so both the binders the
# theorem nests and the parameters the chain of lemmas restates grow with the
# input: the first costs Lean the square of the witnesses (time, heartbeats,
# and kernel memory), the second makes the text the product of the lemmas
# and the witnesses.
############################################
from pathlib import Path
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import false_conjunction_of_true_atoms

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def and_gate_chain(count):
    """q0 = a0, q(i) = (and q(i-1) a(i)) for i up to count, every a(i) asserted, and (not q(count)).

    A chain of count two-input and gates, the shape of a circuit's Tseitin
    encoding. Z3's clause log refutes it gate by gate; the propositional
    reconstruction decides q(i), a(i) and (and q(i-1) a(i)) by contradiction,
    so the certificate has three decidability witnesses a gate (1,200 at 400
    gates, 9,600 at 3,200; 2026-12-05) and is outlined at 200 gates already.
    """
    lines = ["(declare-const a%d Bool)\n(declare-const q%d Bool)\n" % (index, index) for index in range(count + 1)]
    lines.append("(assert (= q0 a0))\n")
    lines += ["(assert (= q%d (and q%d a%d)))\n" % (index, index - 1, index) for index in range(1, count + 1)]
    lines += ["(assert a%d)\n" % index for index in range(count + 1)]
    lines.append("(assert (not q%d))\n(check-sat)\n" % count)
    return "".join(lines)


def opened_binders(text):
    """The most binders a text opens line after line, each scoping over all the lines after it.

    A line that ends in `=>` opens a `fun` whose body is the lines below it
    (the reconstruction writes the theorem's witnesses so, one a line), and
    consecutive such lines nest: Lean elaborates and checks each binder under
    all those before it. `test_proof_to_lean_wide.fun_nesting` counts the
    nesting inside one line; this counts it across lines.
    """
    deepest = run = 0
    for line in text.split("\n"):
        run = run + 1 if line.rstrip().endswith("=>") else 0
        deepest = max(deepest, run)
    return deepest


class TestManyDecidabilityWitnesses(unittest.TestCase):
    """Certificates of thousands of decidability witnesses, through the clause log.

    Measured 2026-12-05 on the build of 121520554 (no C++ change since),
    one Lean at a time (`scripts/check_lean.sh` as `lean_test_support.check`
    runs it, a chain of modules above 8 MB; peak resident memory of Lean):

        and_gate_chain(n)       400        800        1,600      2,134      3,200
        witnesses               1,200      2,400      4,800      6,402      9,600
        Lean text               1.56 MB    3.58 MB    8.70 MB    13.19 MB   24.12 MB
          witness parameters    0.21 MB    0.79 MB    2.84 MB    5.12 MB    11.31 MB
        bytes a gate            3,899      4,476      5,438      6,180      7,539
        Lean                    4.1 s      10.9 s     63.6 s     110.6 s    FAILS 218.2 s
          peak                  1.31 GB    2.76 GB    4.36 GB    7.33 GB    7.27 GB

    The last outlined lemma takes every witness as a parameter (9,600 at
    3,200 gates) and each lemma before it those of the gates below it, so the
    witness parameters (with the imports passing them, 2.22 MB more at 3,200)
    are the square of the gates. At 3,200 gates Lean runs out of the default
    200,000 heartbeats at `isDefEq` in the theorem `unsat`, on the line
    introducing its 2,037th witness of 9,600.

        false_conjunction_of_true_atoms(n)   800        3,200      6,400
        witnesses                            801        3,201      6,401
        Lean text                            0.65 MB    2.65 MB    5.36 MB
        Lean                                 2.3 s      16.3 s     FAILS 67.5 s
          the theorem unsat                  -          8.2 s      35.6 s, then kernel memory
          peak                               0.80 GB    3.24 GB    8.01 GB

    At 6,400 atoms the kernel stops at `theorem unsat` with "(kernel)
    excessive memory consumption detected" (the 8 GB cap). The witness chain
    alone, in a file of its own (a root lemma taking n witnesses, the theorem
    introducing them as today), takes 6.5 s and 2.28 GB at 3,200 witnesses
    and 24.0 s and 6.63 GB at 6,400.

    A scratch rewrite of the same texts (state/iter-157/scratch/proto.py; not
    the fix): the witnesses in structures of 32, `Witnesses_cK`, those in one
    structure `Witnesses`; a lemma takes `(_witnesses : Witnesses _atoms)`,
    imports pass it, a use of a witness is its projection; the theorem
    introduces a chunk at a time through a theorem nesting the chunk's 32
    `refute_with_decidable`, one `fun _wK` a chunk:

        and_gate_chain(n)       400        1,600      3,200
        Lean text               1.40 MB    5.74 MB    11.57 MB
        bytes a gate            3,510      3,585      3,615
        Lean                    3.9 s      34.4 s     86.4 s
          peak                  1.10 GB    2.80 GB    1.85 GB (12 modules)

        false_conjunction_of_true_atoms(n)   800        6,400
        Lean text                            0.57 MB    4.77 MB
        Lean                                 2.1 s      28.0 s
          peak                               0.71 GB    2.86 GB

    (A point-free chain instead, `refute_lift p0 (refute_lift p1 (... id))`
    applied to the root lemma, was killed by the watchdog at 14.8 GB after
    213 s at 6,400 witnesses.) The tests assert what any such fix gives:
    Lean's verdict at sizes that fail today, few binders opened in a row, and
    text linear in the gates.
    """

    # Binders opened line after line: a chunk of 32 witnesses nests 32 deep,
    # and the theorem one binder a chunk, under this at 1,200 witnesses.
    NESTING = 2 * proof_to_lean._AND_ELIM_STRIDE
    # The whole text, a gate: 3,510 to 3,615 bytes in the scratch rewrite
    # (about 3,100 without any witness), 5,438 today at 1,600 gates.
    BYTES_A_GATE = 4500
    # The whole text, an operand (test_proof_to_lean_wide.TestWideAndGateClauses).
    BYTES_AN_OPERAND = 1500

    def certified(self, source):
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "propositional")
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("\nprivate theorem proof_step_", text, "the certificate is no longer outlined")
        return certificate, text

    def assert_verifies(self, source, certificate, text, timeout):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=timeout)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_chain_of_four_hundred_and_gates_opens_few_binders_in_a_row(self):
        # Today the theorem opens 1,200 binders in a row, one a witness (4.1 s
        # of Lean in all); the scratch rewrite 38, one a chunk (3.9 s).
        source = and_gate_chain(400)
        certificate, text = self.certified(source)
        self.assertLessEqual(opened_binders(text), self.NESTING,
                             "binders opened line after line in the certificate of 400 and gates")
        self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_witnesses_of_a_chain_of_sixteen_hundred_and_gates_are_not_restated_by_every_lemma(self):
        # No Lean: export and reconstruction take about 6 s. Today 8.70 MB,
        # 2.84 MB of it witness parameters (58,689 lines over 23 lemmas, up to
        # 4,800 in one); the scratch rewrite 5.74 MB.
        gates = 1600
        _, text = self.certified(and_gate_chain(gates))
        self.assertLessEqual(len(text), self.BYTES_A_GATE * gates,
                             "the certificate of %d and gates is %d characters" % (gates, len(text)))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_an_and_of_eight_hundred_true_atoms_opens_few_binders_in_a_row(self):
        # The and gate's chain decides every operand (and_gate_step _dfK ...),
        # so the root lemma takes 801 witnesses and the theorem opens 801
        # binders in a row today (2.3 s of Lean); the scratch rewrite 32, its
        # chunks' own (2.1 s).
        source = false_conjunction_of_true_atoms(800)
        certificate, text = self.certified(source)
        self.assertLessEqual(opened_binders(text), self.NESTING,
                             "binders opened line after line in the certificate of an and of 800 atoms")
        self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("a chain of 3,200 and gates, 9,600 witnesses: Lean fails today after about 4 minutes "
                            "(heartbeats in the theorem unsat); about 90 s as 12 modules in the scratch rewrite")
    def test_a_chain_of_thirty_two_hundred_and_gates_verifies(self):
        # Export and reconstruction take about 12 s. A wide margin: the scratch
        # rewrite's 11.57 MB verified in 86.4 s at 1.85 GB.
        gates = 3200
        source = and_gate_chain(gates)
        certificate, text = self.certified(source)
        self.assert_verifies(source, certificate, text, timeout=900)
        self.assertLessEqual(len(text), self.BYTES_A_GATE * gates,
                             "the certificate of %d and gates is %d characters" % (gates, len(text)))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("an and of 6,400 true atoms, 6,401 witnesses: Lean fails today after about 70 s (kernel "
                            "memory in the theorem unsat); about 30 s in the scratch rewrite")
    def test_an_and_of_sixty_four_hundred_true_atoms_verifies(self):
        # Export and reconstruction take about 15 s. A wide margin: the scratch
        # rewrite's 4.77 MB verified in 28.0 s at 2.86 GB.
        atoms = 6400
        source = false_conjunction_of_true_atoms(atoms)
        certificate, text = self.certified(source)
        self.assert_verifies(source, certificate, text, timeout=300)
        self.assertLessEqual(len(text), self.BYTES_AN_OPERAND * atoms,
                             "the certificate of an and of %d atoms is %d characters" % (atoms, len(text)))


if __name__ == "__main__":
    unittest.main()
