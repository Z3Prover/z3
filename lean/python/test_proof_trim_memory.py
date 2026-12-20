############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Scale tests for z3's native proof trimmer (`solver.proof.trim=true`,
# sat::proof_trim), which proof_clause_log.trim_clause_log runs on every
# clause log above _TRIM_THRESHOLD characters under the exporter's memory
# limit (8,192 MB by default). The memory z3 accounts for the trimmer must
# grow linearly with the log: a clause log with one wide clause followed by
# many short ones must not cost the product of the two.
############################################
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import false_conjunction_of_true_atoms

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _z3_executable():
    return os.environ.get("Z3_EXE") or proof_certificate.default_z3_executable()


def wide_clause_then_units(count):
    """A clause log: the clause (or (not a0) ... (not a(n-1))), then the n units a0 ... a(n-1), then the
    empty clause by unit propagation. The last unit contradicts the clause, so the trimmer keeps every line."""
    lines = ["(declare-fun a%d () Bool)" % index for index in range(count)]
    lines.append("(declare-fun rup () Proof)")
    lines.append("(assume %s)" % " ".join("(not a%d)" % index for index in range(count)))
    lines += ["(assume a%d)" % index for index in range(count)]
    lines.append("(infer rup)")
    return "\n".join(lines) + "\n"


def trimmer_memory(test, log):
    """Run z3's trimmer on a clause log with -st and return z3's accounted peak memory (`:max-memory`, MB).

    z3's memory limit (-memory, the exporter's 8,192 MB) is checked against the same accounting. The run
    has its own session and is killed as a whole if it outlives its time."""
    with tempfile.TemporaryDirectory(prefix="z3_trim_memory_") as directory:
        path = Path(directory) / "proof.smt2"
        path.write_text(log, encoding="utf-8")
        process = subprocess.Popen([_z3_executable(), "-T:120", "-memory:20000", "-st", "-smt2",
                                    "solver.proof.trim=true", str(path)],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                   start_new_session=True)
        try:
            stdout, stderr = process.communicate(timeout=180)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            test.fail("z3's trimmer did not finish in 180 s")
    test.assertEqual(process.returncode, 0, stderr[-2000:] + stdout[-2000:])
    test.assertNotIn("(error", stdout[-20000:])
    match = re.search(r":max-memory\s+([0-9.]+)", stdout[-3000:])
    test.assertIsNotNone(match, "no :max-memory statistic in z3's output: " + stdout[-1000:])
    return float(match.group(1))


def family_log(count):
    """The clause log of false_conjunction_of_true_atoms(count), as the exporter writes and trims it."""
    source = false_conjunction_of_true_atoms(count).replace("(check-sat)\n", "")
    return proof_clause_log.run_clause_log(_z3_executable(), source, timeout=120, memory=8192)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestProofTrimmerMemory(unittest.TestCase):
    """z3's trimmer accounts memory in the product of a wide clause's width and the clauses after it.

    Measured 2026-12-12 on the build of 5571becea (state/iter-167/scratch: trim_variants.py,
    family_trim.py), z3's `:max-memory` of `z3 -st -smt2 solver.proof.trim=true LOG`:

        wide_clause_then_units      2,000     4,000     8,000
          before iter-167           59 MB     226 MB    568 MB
          units first (same log
          with the wide clause last) 20 MB    38 MB     66 MB

        false_conjunction_of_true_atoms   4,000    8,000    16,000     28,000
          before iter-167:
          max-memory                       235 MB   586 MB   2,665 MB   9,807 MB
          resident peak                    191 MB   365 MB   723 MB     1,118 MB
          trim time                        0.13 s   0.29 s   0.67 s     1.39 s

    The forward pass alone does it (the same log without its conflict: 531 MB at 8,000, and 35 MB with
    solver.proof.trim=false). sat::proof_trim reads each clause into the one literal_vector m_clause and
    stores copies of it (the trail's entry, the key of m_clauses); z3's vector copy keeps the source's
    capacity, so after an n-literal clause every short clause copied is n literals of allocation (most
    of it never touched, hence the resident peak below the accounted one). The exporter runs the
    trimmer under -memory:8192, which z3 checks against the accounted size: the export of
    false_conjunction_of_true_atoms(28000) failed "native proof trimming exceeded the memory limit of
    8192 MB" after 2.4 s (true_disjunction_of_false_atoms(40000) the same). Since iter-167 the trimmer
    copies m_clause at its size (clause_copy): 20 / 39 / 68 MB on wide_clause_then_units, 48 / 86 / 165 /
    182 MB on the family (resident 65 / 114 / 211 / 267 MB), and both exports succeed (14.2 s and 30.7 s).
    """

    def test_a_wide_clause_does_not_cost_its_width_for_every_later_clause(self):
        # Before iter-167 568 MB at 8,000; 68 MB with the clause copied at its
        # size, the same as the log with the wide clause last (66 MB).
        memory = trimmer_memory(self, wide_clause_then_units(8000))
        self.assertLess(memory, 200, "z3 accounts %.1f MB to trim a clause of 8,000 literals and 8,000 units"
                        % memory)

    def test_trimmer_memory_grows_linearly_on_a_wide_and_gate(self):
        # Before iter-167 235 -> 2,665 MB (11.3 times) from 4,000 to 16,000 atoms; 48 ->
        # 165 MB (3.5 times) with the clause copied at its size.
        small = trimmer_memory(self, family_log(4000))
        large = trimmer_memory(self, family_log(16000))
        self.assertLess(large, 600, "z3 accounts %.1f MB to trim the log of 16,000 atoms" % large)
        self.assertLess(large / small, 6.0, "4,000 atoms: %.1f MB, 16,000 atoms: %.1f MB" % (small, large))

    @lean_test_support.slow("q = (and a0 ... a27999), about 20 MB of Lean as a chain of modules: until iter-167 the "
                            "export failed in z3's trimmer, which accounted 9.8 GB for a 1.1 GB process")
    def test_false_conjunction_of_twenty_eight_thousand_atoms_exports_and_verifies(self):
        # The exporter's default limits (8,192 MB and 600 s for each z3 run).
        # Before iter-167: "native proof trimming exceeded the memory limit of 8192 MB"
        # after 2.4 s. With the clause copied at its size (scratch build,
        # 2026-12-12): export 14.0 s (the trimmer 182 MB), reconstruct 4.6 s,
        # 21,489,607 characters (767 an atom), Lean 296.6 s as a chain of
        # modules, peak 6.98 GB of one process; 315 s in all.
        count = 28000
        source = false_conjunction_of_true_atoms(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "propositional")
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLessEqual(len(text), 900 * count, "%d characters for %d atoms" % (len(text), count))
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=540)
        self.assertNotIn("sorryAx", report)
        if "does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",") if name.strip()}, _STANDARD_AXIOMS)


if __name__ == "__main__":
    unittest.main()
