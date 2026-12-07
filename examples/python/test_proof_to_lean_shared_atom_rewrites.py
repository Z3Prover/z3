############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for rewrites of clauses over theory atoms that recur across the
# certificate, in the Lean reconstruction through the sat.smt clause log.
#
# Z3 normalizes every asserted clause before it logs it: it reorders and
# flattens the disjunction, reorients equalities, writes (distinct a b) as
# (not (= a b)), and normalizes each linear atom ((- (* -2 x4) (* 3 x4)) to
# (* -5 x4)). The replay ties each logged clause to its assertion by one
# rewrite, and the reconstructor proves each rewrite by grind over its
# unfolded sides (with its atoms generalized first). On the QF_UFLRA
# RandomDecoupled pb_real benchmarks of the F* checker's sample (the
# probe's largest "Lean checking timed out" family, 22 records, z3 0.03 s)
# that is 327 of 343 rewrites of pb_real_30_75_45_12, 1.6 MB of Lean and
# 124 of its 130 s of Lean CPU; yet its rewrites read only 89 distinct
# atoms, 37 of which the rewriter normalizes, each in about 20 clauses.
# Each atom's equivalence with its normal form is one fact, provable once
# per certificate (as round 9 shares atom facts, _shared_fact), and each
# rewrite is then a propositional regrouping of its leaves with those facts
# (as round 3's _leaf_equivalence proves rewrites over shared atoms),
# without grind.
############################################
from pathlib import Path
import re
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
PB_REAL = {name: lean_test_support.fstar_checker_sample("QF_UFLRA", "mathsat", "RandomDecoupled", name + ".smt2")
           for name in ("pb_real_30_75_45_12", "pb_real_30_75_45_23")}
# Today 549 and 492 grind calls (327 of 343 and 285 of 293 rewrites);
# about one per normalized atom remains once the atoms are shared.
_GRIND_CALLS = 100
_REWRITE_LEMMA = re.compile(r"private theorem rewrite_\d+ .*?(?=\n\n|\Z)", re.S)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestSharedAtomRewrites(unittest.TestCase):
    """Rewrites over recurring atoms regroup their leaves; each atom's normalization is proved once."""

    def test_pb_real_rewrites_are_regroupings(self):
        certificates = {}
        for name, path in PB_REAL.items():
            with self.subTest(name=name, stage="export"):
                if not path.exists():
                    self.skipTest("the z3test checkout has no %s" % path)
                source = path.read_text()
                certificates[name] = (source, _export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                text = proof_to_lean.reconstruct(source, certificate)
                rewrites = _REWRITE_LEMMA.findall(text)
                self.assertGreater(len(rewrites), 250)
                with_grind = sum("grind" in lemma for lemma in rewrites)
                self.assertEqual(with_grind, 0, "%d of %d rewrites call grind" % (with_grind, len(rewrites)))
                self.assertLessEqual(text.count("grind"), _GRIND_CALLS)
                _, report = lean_test_support.check(self, source, certificate, text=text)
                self.assertIn(_STANDARD_AXIOMS, report)


if __name__ == "__main__":
    unittest.main()
