############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the length of the lines of the generated Lean, which Lean parses
# in time that grows with the square of a line's length when the line is a
# long list of names (measured below; likely because each name of an
# `unfold` is checked to lie past the column its tactic block starts at,
# and a token's column is found by walking its line from the start). The
# reconstruction writes the fallback of a cnf or theory lemma as `| (unfold
# N1 N2 ...; grind)`, the names of every definition its statement reaches,
# on one line; when the statement reaches a whole wide assertion that line
# holds thousands of names. Measured 2026-12-06, build of d9eb94a2b, one Lean at a time with
# `-Dprofiler=true` (state/iter-159/TESTS.md):
#
#   SMT-LIB QF_IDL Averest/min_max/MinMax_live_blmc002 (2.78 MB of Lean, 11
#   theory lemmas whose fallback unfolds 10,015 to 10,027 names on a line of
#   about 127,000 characters, half of the text): 12.3 s of Lean, 9.2 s of it
#   parsing; the same text with those names 32 to a line: 3.8 s (parsing
#   0.75 s).
#   QF_IDL BubbleSort_safe_bgmc007 (one cnf lemma, 13,130 names on a line of
#   170,474 characters): 8.4 s, parsing 2.6 s; wrapped 7.0 s, parsing 1.2 s.
#   denied_disjunction_of_a_true_last_atom(n), the cnf lemma's fallback
#   unfolding the or's n disjuncts and chunks on one line: parsing that line
#   0.56 / 2.33 / 9.55 s at 8,000 / 16,000 / 32,000 atoms (x4.2 a doubling);
#   the whole check 23.5 s at 32,000, 14.0 s with the names wrapped.
#
# The same names as `;`-separated `unfold` tactics on one line parse as
# slowly (MinMax: 10.4 s): the cost is the line's length, not the tactic.
############################################
from pathlib import Path
import collections
import re
import sys
import unittest
from unittest.mock import patch

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_lia import random_division_instance
from test_proof_to_lean_pb import PB_INPUTS
from test_proof_to_lean_uf import _z3_available
from test_proof_to_lean_wide import denied_disjunction_of_a_true_last_atom

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# The longest line a list of names may take. A line of this length holds
# about 500 definition names, which Lean parses in a few milliseconds. The
# other lines of MinMax_live_blmc002 and BubbleSort_safe_bgmc007 stay under
# it (the longest, a definition, has 1,495 characters). Other long lines of
# other texts (the theorem's application of its root lemma, resolutions over
# many hypotheses) parse far faster per character and are not pinned here:
# QF_LIA ex2360_2400_100's 475,694-character tactic line is part of its 1.4 s
# of parsing.
MAX_LINE = 8192

# Eight definition names or more in a row: a name list of an unfold, or a
# line that continues one.
_NAME_RUN = re.compile(r"(?:\b(?:formula|term)_\d+(?:_[ct]\d+)? +){7}\b(?:formula|term)_\d+")
_NAME_LIST = re.compile(r"\b(?:unfold|delta) [A-Za-z_]")


def long_lines(text, limit=MAX_LINE):
    """The lines of text longer than limit: (line number, length, the line's first 80 characters)."""
    return [(number, len(line), line.strip()[:80]) for number, line in enumerate(text.split("\n"), 1)
            if len(line) > limit]


def name_list_lines(text):
    """The lines of text that hold an unfold or delta tactic or a run of definition names: (line number, line)."""
    return [(number, line) for number, line in enumerate(text.split("\n"), 1)
            if _NAME_LIST.search(line) or _NAME_RUN.search(line)]


def unfolded_names(text):
    """The definition names the name-list lines of text hold, in all."""
    return sum(len(re.findall(r"\b(?:formula|term)_\d+(?:_[ct]\d+)?\b", line)) for _, line in name_list_lines(text))


class _LineLengths(unittest.TestCase):
    def assert_short_lines(self, text, what, lines=None):
        """No line of text (or of the given (line number, line) pairs of it) is longer than MAX_LINE."""
        if lines is None:
            found = long_lines(text)
        else:
            found = [(number, len(line), line.strip()[:80]) for number, line in lines if len(line) > MAX_LINE]
        if found:
            longest = max(found, key=lambda item: item[1])
            self.fail("%s: %d lines longer than %d characters, the longest %d characters (line %s: %s ...)"
                      % (what, len(found), MAX_LINE, longest[1], longest[0], longest[2]))

    def assert_verifies(self, source, certificate, text, timeout):
        _, report = lean_test_support.check(self, source, certificate, text=text, timeout=timeout)
        self.assertNotIn("sorryAx", report)
        if ".unsat' does not depend on any axioms" not in report:
            axioms = report.split("depends on axioms: [", 1)[1].split("]", 1)[0]
            self.assertLessEqual({name.strip() for name in axioms.split(",")}, _STANDARD_AXIOMS)

    def sample(self, name, fragment):
        source = (_EXAMPLES / "data" / name).read_text()
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        return source, certificate, proof_to_lean.reconstruct(source, certificate)


class TestNameListsOnShortLines(_LineLengths):
    """An unfold of thousands of definitions is written over lines of at most MAX_LINE characters.

    Today each such unfold is one line, and the parse of a line of n names
    takes time in n squared: most of the Lean time of MinMax_live_blmc002.
    """

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_the_fallback_unfold_of_a_wide_disjunction_is_on_short_lines(self):
        # 8,000 atoms (1.1 MB of Lean, 2 s to export and reconstruct): the
        # cnf lemma's fallback unfolds 8,258 names (the or's 249 chunks
        # among them), today one line of 107,394 characters (0.56 s of
        # Lean's parsing; 9.55 s at 32,000 atoms, 455,902 characters).
        count = 8000
        source = denied_disjunction_of_a_true_last_atom(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertGreater(unfolded_names(text), count, "the fallback no longer unfolds the wide or")
        self.assert_short_lines(text, "the name lists of denied_disjunction_of_a_true_last_atom(%d)" % count,
                                name_list_lines(text))

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_a_circuit_whose_theory_lemmas_unfold_it_whole_has_no_long_line(self):
        # SMT-LIB QF_IDL Averest/min_max/MinMax_live_blmc002 (142 KB, one
        # assertion: a circuit of 10,000 gates over difference bounds; 3 s
        # to export and reconstruct). Eleven theory lemmas state a clause of
        # the circuit; each is proved structurally and keeps a fallback that
        # unfolds every definition the circuit reaches, today one line of
        # 127,000 characters each, half of the text's 2.78 MB.
        _, _, text = self.sample("QF_IDL_MinMax_live_blmc002.smt2", "qf_lia")
        self.assert_short_lines(text, "MinMax_live_blmc002")

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("MinMax_live_blmc002, 2.78 MB of Lean: 12.3 s today, 9.2 s of it parsing its 11 "
                            "unfold lines; 3.8 s with their names on short lines")
    def test_a_circuit_whose_theory_lemmas_unfold_it_whole_verifies_from_short_lines(self):
        # The text Lean checks is the one with short lines: the names of an
        # unfold over several lines must still parse as that one unfold (a
        # line that continues it is indented past the column its tactic
        # block starts at). A wide margin on the time: about 4 s once the
        # lines are short, 12.3 s today on the long ones.
        source, certificate, text = self.sample("QF_IDL_MinMax_live_blmc002.smt2", "qf_lia")
        self.assert_short_lines(text, "MinMax_live_blmc002")
        self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    @lean_test_support.slow("BubbleSort_safe_bgmc007, 2.95 MB of Lean: 8.4 s today, 2.6 s of it parsing; 7.0 s "
                            "with its fallback's 13,130 names on short lines")
    def test_a_circuit_whose_cnf_lemma_unfolds_it_whole_verifies_from_short_lines(self):
        # SMT-LIB QF_IDL Averest/buble_sort/BubbleSort_safe_bgmc007: one cnf
        # lemma ties a clause to a 13,000-node circuit (see
        # test_bounded_model_checking_circuit_verifies_through_one_cnf_lemma
        # in test_proof_to_lean_lia); its fallback unfolds 13,130
        # definitions, today on one line of 170,474 characters.
        source, certificate, text = self.sample("BubbleSort_safe_bgmc007.smt2", "qf_lia")
        self.assert_short_lines(text, "BubbleSort_safe_bgmc007")
        self.assert_verifies(source, certificate, text, timeout=300)


# A line of names only, which continues the unfold of a line before it.
_CONTINUATION = re.compile(r"^( +)(?:formula|term)_\w+(?: (?:formula|term)_\w+)*$")


def continued_unfolds(text):
    """(column of an unfold, column of the lines that continue it): how often each pair occurs in text."""
    pairs, column = collections.Counter(), None
    for line in text.split("\n"):
        match = _CONTINUATION.match(line)
        if match and column is not None:
            pairs[column, len(match.group(1))] += 1
            continue
        position = line.find("unfold ")
        column = position if position >= 0 else None
    return pairs


class TestWrappedUnfoldContexts(_LineLengths):
    """An unfold written over lines parses as that one unfold in each context it is written in.

    Only unfolds of more than proof_to_lean._UNFOLD_LINE_NAMES names are
    wrapped, which the small inputs of the fast tier do not have; with the
    limit lowered to 2 names nearly every unfold of these texts is wrapped:
    at the top of a lemma (column 2, continued at column 4: the opaque-atom
    and pseudo-Boolean lemmas), in an attempt of `first` (column 7, continued
    at column 9), and as a lemma's only attempt (column 2, continued at column
    9). A continuation at the tactic block's column or before it would be read
    as a tactic of its own, and Lean would reject the text.
    """

    def assert_wrapped_verifies(self, source, certificate, contexts):
        with patch.object(proof_to_lean, "_UNFOLD_LINE_NAMES", 2):
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertLessEqual(contexts, set(continued_unfolds(text)))
        self.assert_verifies(source, certificate, text, timeout=300)

    @unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
    def test_wrapped_unfolds_of_theory_lemmas_verify(self):
        # Opaque div and mod atoms: the lemmas unfold outside the atoms at
        # their top, then try the attempts of first.
        source = random_division_instance(1)
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assert_wrapped_verifies(source, certificate, {(2, 4), (7, 9), (2, 9)})

    def test_wrapped_unfolds_of_pseudo_boolean_lemmas_verify(self):
        source = PB_INPUTS["pb_weighted_mix"]
        certificate = proof_certificate.export_certificate(source, timeout=60)
        self.assert_wrapped_verifies(source, certificate, {(2, 4)})


class TestUnfoldTactic(unittest.TestCase):
    """The lines _unfold_tactic writes at the limit of names a line and one past it."""

    def test_a_list_is_wrapped_only_past_the_limit(self):
        limit = proof_to_lean._UNFOLD_LINE_NAMES
        names = ["formula_%d" % index for index in range(limit + 1)]
        self.assertEqual(proof_to_lean._unfold_tactic(names[:limit], 9), "unfold " + " ".join(names[:limit]))
        self.assertEqual(proof_to_lean._unfold_tactic(names, 9),
                         "unfold " + " ".join(names[:limit]) + "\n" + " " * 9 + names[limit])
        self.assertEqual(proof_to_lean._unfold_tactic(names, 4).split("\n")[1], "    " + names[limit])
        self.assertEqual(proof_to_lean._unfold_tactic([], 4), "unfold ")

    def test_a_full_line_of_long_names_is_short(self):
        # Chunk names of a node in the millions: a full line stays under
        # MAX_LINE, which the pinned tests hold every name-list line to.
        names = ["formula_%d_c%d" % (9000000 + index, index % 100) for index in range(3000)]
        lines = ("  " + proof_to_lean._unfold_tactic(names, 4)).split("\n")
        self.assertEqual(len(lines), -(-len(names) // proof_to_lean._UNFOLD_LINE_NAMES))
        self.assertEqual(" ".join(lines).split(), ["unfold"] + names)
        self.assertTrue(all(line.startswith("    formula_") for line in lines[1:]))
        self.assertLess(max(len(line) for line in lines), MAX_LINE)


if __name__ == "__main__":
    unittest.main()
