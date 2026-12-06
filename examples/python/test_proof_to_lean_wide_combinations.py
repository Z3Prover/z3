############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the Lean text of Int arithmetic lemmas over wide clauses.
#
# An Int farkas or bound lemma whose coefficients the reconstructor
# re-derived (and a lemma over products refuted by a polynomial
# certificate) is proved by its combination (_farkas_combination,
# _product_combination): every negated clause literal is a fact
# 0 <= upper - lower, proved from the negated clause _hn by selecting the
# literal, and the facts scaled by their multipliers sum to a negative
# constant. _lemma_bounds selects literal i of n as
# (fun _h => _hn (Or.inr (Or.inr ... (Or.inl _h)))), i Or.inr deep
# (_inject), so the proof of one lemma is quadratic in its width: a farkas
# lemma over x0 >= 0, ..., x(n-1) >= 0 and x0 + ... + x(n-1) < 0 is 75 kB
# of Lean at n = 100 and 240 kB at n = 200 (20,100 Or.inr). On the
# boundary probe's QF_NIA LCTES/digital-stopwatch.locals.smt2 such proofs
# are 32.7 of the certificate's 98 MB (a 374-literal lemma alone is a
# 722 kB line with 70,125 Or.inr), and the certificate exceeds Lean's
# memory. The same problem in the lemma steps was solved by let-binding
# tails of the negated clause every 32 literals (_AND_ELIM_STRIDE, see
# "Negated distincts whose every pair is refuted" in the plan): each
# literal is then reached from its tail in at most 32 steps, linear in the
# width. The Real farkas lemmas of the same shape are linear already
# (1.8 kB at n = 50, 6.7 kB at n = 200) and are the controls.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_congruence import _lemma_text
from test_proof_to_lean_division import DIGITAL_STOPWATCH
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"


def wide_farkas_source(width, sort="Int"):
    """x0 >= 0, ..., x(width-1) >= 0 and x0 + ... + x(width-1) < 0: one farkas lemma over width + 1 literals."""
    zero = "0" if sort == "Int" else "0.0"
    names = ["x%d" % index for index in range(width)]
    return ("".join("(declare-const %s %s)\n" % (name, sort) for name in names)
            + "".join("(assert (>= %s %s))\n" % (name, zero) for name in names)
            + "(assert (< (+ %s) %s))\n(check-sat)\n" % (" ".join(names), zero))


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _widest_combination(source, certificate, text):
    """(literals, text) of the widest farkas th-lemma of the certificate."""
    graph = proof_to_lean._validate_graph(source, certificate)
    lemmas = [node for node in range(len(graph.nodes))
              if graph.decl(node).name == "th-lemma" and graph.decl(node).parameters[:1] == ("farkas",)]
    node = max(lemmas, key=lambda node: len(graph.clause(graph.conclusion(node))))
    return len(graph.clause(graph.conclusion(node))), _lemma_text(text, node)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestWideCombinations(unittest.TestCase):
    """The proof of an Int combination lemma grows linearly with its clause."""

    def lemma(self, width, sort="Int"):
        source = wide_farkas_source(width, sort)
        certificate = _export(source)
        text = proof_to_lean.reconstruct(source, certificate)
        literals, lemma = _widest_combination(source, certificate, text)
        self.assertGreaterEqual(literals, width)
        return source, certificate, text, literals, lemma

    def test_an_int_combination_is_linear_in_its_width(self):
        # Today 75 kB at width 100 and 240 kB at 200 (about 1,200 characters
        # per literal, growing): a linear proof stays within a few hundred
        # characters per literal at any width, and four times the width
        # costs at most about four times the text.
        _, _, _, narrow_literals, narrow = self.lemma(100)
        source, certificate, text, literals, wide = self.lemma(400)
        self.assertIn("_hn", wide)  # still proved by its combination over the negated clause
        self.assertLess(len(wide) / literals, 800, "%d characters for %d literals" % (len(wide), literals))
        self.assertLess(len(wide) / len(narrow), 5.0, "width x4: %d -> %d characters" % (len(narrow), len(wide)))
        # No literal is selected from the negated clause through more than
        # a bounded chain of Or.inr.
        self.assertNotIn("(Or.inr " * 64, wide)
        _, report = lean_test_support.check(self, source, certificate, text=text)
        self.assertIn(_STANDARD_AXIOMS, report)

    def test_real_combinations_are_linear_today(self):
        # The control: the same shape over Real.
        _, _, _, literals, lemma = self.lemma(200, "Real")
        self.assertLess(len(lemma) / literals, 600)

    @lean_test_support.slow("QF_NIA digital-stopwatch.locals: 44 s of export, 54 s of reconstruction, 98 MB of Lean")
    def test_digital_stopwatch_combinations_are_linear(self):
        source = DIGITAL_STOPWATCH.read_text()
        text = proof_to_lean.reconstruct(source, _export(source))
        # Today 2,963,425 Or.inr (about 24 MB), 70,125 in one lemma.
        self.assertLess(text.count("Or.inr"), 600000)
        self.assertNotIn("(Or.inr " * 64, text)


if __name__ == "__main__":
    unittest.main()
