"""Bound duplicate theory-lemma output before compiled certificate checking."""

from pathlib import Path
import tempfile
import unittest

import lean_arena
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check


class NativeTrimCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()

    def test_duplicate_euf_lemmas_do_not_inflate_native_trim_output(self):
        declarations = """\
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
"""
        source = declarations + """\
(assert (= a b))
(assert (= b c))
(assert (not (= a c)))
(check-sat)
"""
        # All copies arrive before the assumptions that make the lemma unit.
        lemma = "(infer (not (= a b)) (not (= b c)) (= a c) (euf (= a b) (= b c) (not (= a c))))\n"
        log = declarations + """\
(declare-fun rup () Proof)
(declare-fun euf (Bool Bool Bool) Proof)
""" + 512 * lemma + """\
(assume (= a b))
(assume (= b c))
(assume (not (= a c)))
(infer rup)
"""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "proof.smt2"
            path.write_text(log, encoding="utf-8")
            run = proof_clause_log._run_limited(
                proof_certificate.default_z3_executable(),
                ["-smt2", "solver.proof.trim=true", str(path)], 110, 4096,
                "native proof trimming",
            )
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[-2000:])
        self.assertNotIn("(error", run.stdout)
        core = proof_clause_log._dependency_core(run.stdout)
        z3cert, _ = checker_modules()
        certificate, stats, done = z3cert.certificate(source, core)
        self.assertTrue(done, stats)
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)

        # Count before Python drops redundant dependencies: the base emits 513
        # inferences for 512 copies, versus two with one copy. Allow some slack
        # for equivalent native proof shapes without retaining the whole run.
        inferences = sum(line.startswith("(infer ") for line in run.stdout.splitlines())
        self.assertLessEqual(inferences, 8,
                             f"native trim emitted {inferences} inferences for one repeated EUF lemma")
