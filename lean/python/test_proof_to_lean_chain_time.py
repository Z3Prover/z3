############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the Lean time of certificates checked as a chain of modules.
#
# A text above proof_to_lean._MODULE_CHARS (8 MB) is checked as a chain of
# modules of at most 1 MB (proof_to_lean.modules), one Lean process each,
# so that no process keeps the info trees of the whole text. Every module
# repeats the options of the text, and every text above
# _SERIAL_ELABORATION_CHARS (5 MB) sets `Elab.async false`, which was
# introduced for single files: NEQ004 as one 21 MB file peaked above 10 GB
# elaborated in parallel and at 7.1 GB serially, at three times the wall
# time. So every module of every chain is elaborated one declaration at a
# time, on one core, although a 1 MB module is far from the memory that
# called for the option.
#
# Measured 2026-12-11 on the build of 746aafd39, one Lean at a time
# (state/iter-161/scratch/chain_async.py: the chain lean_test_support.check
# writes, as it is and with `set_option Elab.async false` dropped from
# every module; CPU is the user and system time of the Lean processes,
# peak the largest resident size of one):
#
#   input                         text      as today                   without the option
#   QF_IDL DTP_k2_n35_c245_s9     24.3 MB   144.6 s, CPU 142.5 s,      88.3 s, CPU 262.9 s,
#                                 25 mods   1.75 GB                    1.89 GB
#   QF_IDL plan-21                49.1 MB   343.7 s, CPU 339.8 s,      200.2 s, CPU 576.0 s,
#                                 50 mods   2.99 GB                    3.07 GB
#
# In both, the modules of proof steps take less than half the time in
# parallel (plan-21: 211 -> 101 s); the three modules of omega th-lemmas
# gain less (133 -> 100 s). plan-21's Lean test was removed on 2026-12-07
# for passing the 10-minute limit of a test (893 s with export, at 86 MB
# of text); its text is 49 MB since fork PR #165, and with its modules
# elaborated in parallel export and Lean take about 260 s.
############################################
from pathlib import Path
import os
import resource
import sys
import time
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_lia import _STANDARD_AXIOMS, _z3_available


def _children():
    """(CPU seconds, peak resident GB) of this process's waited-for descendants so far."""
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = usage.ru_maxrss / (2 ** 30 if sys.platform == "darwin" else 2 ** 20)
    return usage.ru_utime + usage.ru_stime, peak


def timed_check(test, source, text, timeout):
    """Kernel-check a reconstructed text as lean_test_support.check does (a chain of modules above
    proof_to_lean._MODULE_CHARS), killed after `timeout` seconds; returns (report, wall seconds, CPU
    seconds of the Lean processes). Only Lean runs in between, so the children's CPU time is Lean's."""
    cpu_before, _ = _children()
    start = time.monotonic()
    _, report = lean_test_support.check(test, source, text=text, timeout=timeout)
    wall = time.monotonic() - start
    cpu_after, _ = _children()
    return report, wall, cpu_after - cpu_before


class TestChainModulesUseTheCores(unittest.TestCase):
    """The modules of a certificate above the module limit are not elaborated one declaration at a time."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")
        if (os.cpu_count() or 1) < 4:
            raise unittest.SkipTest("parallel elaboration needs a machine with several cores")

    @lean_test_support.slow("QF_IDL DTP_k2_n35_c245_s9: export 15 s, Lean about 145 s as a chain of 25 modules "
                            "today (90 s in parallel)")
    def test_disjunctive_temporal_chain_is_elaborated_in_parallel(self):
        # Today Lean's CPU time is its wall time (142.5 s of 144.6 s): one
        # core. Elaborated in parallel it was 262.9 s of CPU in 88.3 s. The
        # ratio does not depend on the speed of the machine, only on its
        # having cores to spare.
        source = (_EXAMPLES / "data" / "QF_IDL_DTP_k2_n35_c245_s9.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertGreater(len(text), 2 * proof_to_lean._MODULE_CHARS)
        report, wall, cpu = timed_check(self, source, text, 540)
        self.assertIn(_STANDARD_AXIOMS, report)
        self.assertGreater(cpu, 1.5 * wall, "Lean used %.1f s of CPU in %.1f s" % (cpu, wall))

    @lean_test_support.slow("QF_IDL plan-21: export and reconstruction about 62 s, Lean 344 s as a chain of 50 "
                            "modules one declaration at a time (200 s in parallel)")
    def test_planning_refutation_verifies_within_the_time_of_a_test(self):
        # SMT-LIB QF_IDL planning/plan-21: 49,070,895 bytes of Lean today.
        # Its chain took 343.7 s of Lean (CPU 339.8 s, 2.99 GB), 200.2 s
        # with its modules elaborated in parallel (CPU 576.0 s, 3.07 GB).
        # A deadline between the two times would depend on the machine (a
        # Linux server passed 280 s in parallel), so the schedule is checked
        # by the ratio of CPU to wall time, as above: 1.0 one declaration at
        # a time, 2.9 in parallel. The deadline only stops a hung Lean. The
        # peak is bounded too: faster must not mean a module past the memory
        # of the serial schedule's 3 GB by much.
        source = (_EXAMPLES / "data" / "QF_IDL_plan-21.cvc.smt2").read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertGreater(len(text), 4 * proof_to_lean._MODULE_CHARS)
        report, wall, cpu = timed_check(self, source, text, 540)
        self.assertIn(_STANDARD_AXIOMS, report)
        self.assertGreater(cpu, 1.5 * wall, "Lean used %.1f s of CPU in %.1f s" % (cpu, wall))
        _, peak = _children()
        self.assertLess(peak, 6.0, "peak resident memory of one child: %.2f GB" % peak)


if __name__ == "__main__":
    unittest.main()
