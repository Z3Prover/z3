############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the theory-tactic fallback of cnf lemmas that have a
# propositional refutation, in the Lean reconstruction through the sat.smt
# clause log.
#
# A cnf lemma ties a logged clause to the assertions. _cnf_lemma refutes
# its propositional abstraction over the leaves (with leaf bridges and
# theory clauses where needed) and writes that refutation as the lemma's
# proof, under `first`, followed by the theory tactic over the whole
# unfolded lemma (_grind_lemma's fallback: the folded ite-gate facts, an
# unfold of every definition the lemma reaches, omega and grind). The
# refutation is checked by Lean like any other proof; when it is found the
# fallback is not what proves the lemma, but Lean still parses and
# elaborates the text around it, and it is the lemma's bulk:
#   - QF_IDL Averest MinMax_live_blmc002 (z3test smtlib-sample, the
#     probe's "Lean checking timed out"): 2.78 MB of Lean, 28.4 s; with the
#     11 cnf lemmas' fallbacks dropped, 1.38 MB and 12.8 s, still verified;
#   - QF_NIA digital-stopwatch.locals (the probe's largest certificate,
#     beyond Lean's memory): 75.5 MB, 1,240 cnf lemmas whose fallbacks state
#     188 ite-gate facts and unfold thousands of names each; 28.5 MB
#     without them.
# Dropping them from the documented inputs of the lia, uflia, lira, and
# array modules that have such lemmas, and from QF_UFLIA wisas xs-08-20,
# left every certificate verified. As round 5 did for the euf lemmas, a
# cnf lemma with a refutation should be proved by it alone. The exception is
# a refutation that rests on theory clauses (_theory_clauses), which are
# proved in place by the theory tactic and may not be (their `first` ends in
# `fail`): such a lemma keeps the fallback, which the documented inputs of
# test_proof_to_lean_uflra and test_proof_to_lean_uflira need.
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
from test_proof_to_lean_array import ARRAY_INPUTS
from test_proof_to_lean_congruence import _lemma_text
from test_proof_to_lean_division import DIGITAL_STOPWATCH
from test_proof_to_lean_lia import LIA_INPUTS
from test_proof_to_lean_lira import LIRA_INPUTS
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_uflia import UFLIA_INPUTS

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
# The theory tactic's last line, the end of the fallback alternative.
_FALLBACK = re.compile(r"first \| omega \| grind \(splits := 64\)(?: \[[^\]]*\])?\)$")
MINMAX = _EXAMPLES / "data" / "QF_IDL_Averest_MinMax_live_blmc002.smt2"


def _source(value):
    source = value if isinstance(value, str) else next(item for item in value if isinstance(item, str) and "(" in item)
    return source if "(check-sat)" in source else source + "(check-sat)\n"


# Documented inputs whose certificates have cnf lemmas with a refutation.
FALLBACK_INPUTS = {
    "lia_distinct": _source(LIA_INPUTS["lia_distinct"]),
    "uflia_root_ite_gates": _source(UFLIA_INPUTS["uflia_root_ite_gates"]),
    "uflia_normalized_arguments": _source(UFLIA_INPUTS["uflia_normalized_arguments"]),
    "lira_parity": _source(LIRA_INPUTS["lira_parity"]),
    "lira_abs_mod": _source(LIRA_INPUTS["lira_abs_mod"]),
    "read_of_an_ite_over_a_constant": _source(ARRAY_INPUTS["read_of_an_ite_over_a_constant"]),
    "set_insert_elsewhere": _source(ARRAY_INPUTS["set_insert_elsewhere"]),
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _refuted_cnf_lemmas(certificate, text):
    """The cnf th-lemma nodes whose proof has a propositional refutation, and those that keep the fallback."""
    declarations, nodes = certificate["declarations"], certificate["nodes"]
    refuted, with_fallback = [], []
    for index, node in enumerate(nodes):
        declaration = declarations[node["declaration"]]
        if declaration["name"] != "th-lemma" or declaration["parameters"][:1] != ["cnf"]:
            continue
        lemma = _lemma_text(text, index)
        if "Classical.byContradiction ?_" not in lemma:
            continue
        refuted.append(index)
        # A theory clause stated in place, `(by first | (...) | fail)`, keeps the fallback.
        if _FALLBACK.search(lemma.rstrip()) and "| fail)" not in lemma:
            with_fallback.append(index)
    return refuted, with_fallback


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestCnfLemmasWithoutFallback(unittest.TestCase):
    """A cnf lemma with a propositional refutation is proved by it alone."""

    def test_documented_inputs(self):
        certificates = {name: (source, _export(source)) for name, source in FALLBACK_INPUTS.items()}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                text = proof_to_lean.reconstruct(source, certificate)
                refuted, with_fallback = _refuted_cnf_lemmas(certificate, text)
                self.assertTrue(refuted, "no cnf lemma with a refutation")
                self.assertEqual(with_fallback, [], "%d of %d refuted cnf lemmas keep the theory fallback"
                                 % (len(with_fallback), len(refuted)))
                _, report = lean_test_support.check(self, source, certificate)
                self.assertIn(_STANDARD_AXIOMS, report)

    def test_minmax_live(self):
        source = MINMAX.read_text()
        certificate = _export(source)
        text = proof_to_lean.reconstruct(source, certificate)
        refuted, with_fallback = _refuted_cnf_lemmas(certificate, text)
        self.assertGreaterEqual(len(refuted), 10)
        self.assertEqual(with_fallback, [], "%d of %d refuted cnf lemmas keep the theory fallback"
                         % (len(with_fallback), len(refuted)))
        # 2.78 MB today, 1.38 MB without the fallbacks.
        self.assertLess(len(text), 1800000)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    @lean_test_support.slow("QF_NIA digital-stopwatch.locals: 44 s of export, 54 s of reconstruction")
    def test_digital_stopwatch_text(self):
        source = DIGITAL_STOPWATCH.read_text()
        certificate = _export(source)
        text = proof_to_lean.reconstruct(source, certificate)
        _, with_fallback = _refuted_cnf_lemmas(certificate, text)
        self.assertEqual(with_fallback, [])
        # 75.5 MB today, 28.5 MB without the fallbacks.
        self.assertLess(len(text), 35000000)


if __name__ == "__main__":
    unittest.main()
