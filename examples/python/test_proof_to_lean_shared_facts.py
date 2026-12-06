############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the atom facts and leaf bridges that the clause log's theory and
# cnf lemmas state for grind. A lemma over linear atoms states, for each atom
# it reads, the atom's linear form as a fact proved by grind over the
# atom's definitions (`have _sN : (formula_N ...) -> (linear form) := by
# unfold ...; grind`), and a cnf lemma over the rewriter's form of an
# assertion bridges each leaf to its other form with an Iff proved the same
# way. These statements are closed: they depend on the atom alone, not on
# the lemma. Yet every lemma restates and re-proves them: on z3test's QF_LRA
# clocksynchro_3clocks.main_invar.base, 631 atom facts for 87 distinct atoms
# and 143 bridges for 67 distinct ones (1,004 grind calls in all; 20.8 s of
# Lean, the boundary probe's "Lean checking timed out"); on
# spider_benchmarks/current_frame.base, 351 bridges for 39 distinct ones
# (712 grind calls, 10.9 s). Proving each once, as a theorem the lemmas
# apply, takes the checks to about 16.5 s and 9.9 s.
############################################
from collections import Counter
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

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
# A fact stated in a lemma and proved there by grind: its statement.
_GRIND_FACT = re.compile(r"have _s\d+ : (.*?) := by [^\n]*\bgrind\b")
# A bridge argument proved in place by grind: the definitions it unfolds name it.
_GRIND_BRIDGE = re.compile(r"\(by first \| \(\(unfold ([^;\n]*); grind[^\n]*\); done\) \| fail\)")


def repeated(pattern, text):
    """The statements pattern matches more than once in text, with their counts."""
    return {statement: count for statement, count in Counter(pattern.findall(text)).items() if count > 1}


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestAtomFactsProvedOnce(unittest.TestCase):
    def check(self, name, grind_calls):
        source = (_EXAMPLES / "data" / name).read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text = proof_to_lean.reconstruct(source, certificate)
        facts, bridges = repeated(_GRIND_FACT, text), repeated(_GRIND_BRIDGE, text)
        self.assertEqual(len(facts), 0, "%d atom facts proved by grind more than once (%d proofs)"
                         % (len(facts), sum(facts.values())))
        self.assertEqual(len(bridges), 0, "%d leaf bridges proved by grind more than once (%d proofs)"
                         % (len(bridges), sum(bridges.values())))
        self.assertLess(len(re.findall(r"\bgrind\b", text)), grind_calls)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_clock_synchronization_facts_are_proved_once(self):
        # SMT-LIB QF_LRA clock_synchro/clocksynchro_3clocks.main_invar.base
        # (z3test smtlib-sample, 12.7 kB): 1,004 grind calls, 384 once each
        # fact and bridge is proved once.
        self.check("QF_LRA_clocksynchro_3clocks.main_invar.base.smt2", 450)

    def test_spider_frame_bridges_are_proved_once(self):
        # SMT-LIB QF_LRA spider_benchmarks/current_frame.base (z3test
        # smtlib-sample, 22 kB): 712 grind calls, 370 once each fact and
        # bridge is proved once.
        self.check("QF_LRA_spider_current_frame.base.smt2", 420)


if __name__ == "__main__":
    unittest.main()
