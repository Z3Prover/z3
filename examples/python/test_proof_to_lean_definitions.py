############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the number of top-level definitions in the Lean reconstruction.
#
# Every term and formula node of a certificate is a definition of its own,
# `def term_N` or `def formula_N` over the valuation, which the lemmas and
# the theorem's statement name. Lean's cost per definition is about 1.2 ms
# whatever its size (elaboration, linting, parsing, compilation: measured on
# the definitions of QF_IDL MinMax_live_blmc002 alone, 2,500 in 3.2 s,
# 5,000 in 6.1 s, 10,131 in 12.9 s), so a certificate over a large formula
# pays mostly for its definitions. Most of them are read by one other
# definition and named nowhere else: a subformula of an assertion that no
# proof step cites (an operand of a disjunction no step splits, a leaf of
# an unread branch), which could be written inside its parent instead:
#   - QF_IDL Averest MinMax_live_blmc002 (z3test smtlib-sample, the
#     probe's "Lean checking timed out", 13.6 s of Lean, 12.9 s of it the
#     definitions): 10,131 definitions, 8,540 read once by another
#     definition only;
#   - QF_UF cambridge.3.prop1_ab_reg_max 1,898 of 6,167, QF_IDL
#     ckt_PROP1_tf_20 859 of 7,158, QF_LRA Carpark2-ausgabe-6 826 of 4,027;
#   - a formula tree no step reads (below), 813 of 1,415 at depth 10.
# The invariant pinned: no definition is read by exactly one other
# definition and nowhere else in the text (it is inlined into its reader),
# and the certificates still verify.
############################################
import collections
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
MINMAX = _EXAMPLES / "data" / "QF_IDL_Averest_MinMax_live_blmc002.smt2"
_DEFINITION = re.compile(r"^(?:noncomputable )?def ((?:formula|term)_\d+)", re.MULTILINE)
_NAME = re.compile(r"\b((?:formula|term)_\d+)\b")


def unread_tree_source(depth):
    """q, (not q), and a balanced and/or tree of 2^depth difference bounds over 37 Int variables, which no step reads."""
    leaves = [0]

    def build(level, operator):
        if level == 0:
            index = leaves[0]
            leaves[0] += 1
            return "(<= (- x%d x%d) %d)" % (index % 37, (index * 7 + 3) % 37, index % 11 - 5)
        other = "or" if operator == "and" else "and"
        return "(%s %s %s)" % (operator, build(level - 1, other), build(level - 1, other))

    tree = build(depth, "or")
    return ("".join("(declare-const x%d Int)\n" % index for index in range(37))
            + "(declare-const q Bool)\n(assert q)\n(assert (not q))\n(assert %s)\n(check-sat)\n" % tree)


def definition_reads(text):
    """(definitions, those read by exactly one other definition and named nowhere else)."""
    lines = text.split("\n")
    definitions = _DEFINITION.findall(text)
    inside = collections.Counter()
    outside = collections.Counter()
    for line in lines:
        if _DEFINITION.match(line):
            defined = _DEFINITION.match(line).group(1)
            inside.update(name for name in _NAME.findall(line) if name != defined)
        else:
            outside.update(_NAME.findall(line))
    single = [name for name in definitions if outside[name] == 0 and inside[name] == 1]
    return definitions, single


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestSingleReaderDefinitions(unittest.TestCase):
    """A definition read by one other definition only is written inside it."""

    def check(self, source, at_most):
        certificate = _export(source)
        text = proof_to_lean.reconstruct(source, certificate)
        definitions, single = definition_reads(text)
        self.assertEqual(len(single), 0, "%d of %d definitions are read by one other definition only"
                         % (len(single), len(definitions)))
        self.assertLessEqual(len(definitions), at_most)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_an_unread_formula_tree(self):
        # 1,415 definitions today, 813 of them read once; 602 are read more
        # than once (the variables, the differences, the numerals).
        self.check(unread_tree_source(10), 700)

    def test_minmax_live(self):
        # 10,131 definitions today, 8,540 of them read once.
        self.check(MINMAX.read_text(), 2000)


if __name__ == "__main__":
    unittest.main()
