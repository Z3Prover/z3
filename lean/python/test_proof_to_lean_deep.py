############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for deeply nested inputs: the exporter and the reconstructor walk
# formulas and proof searches on explicit stacks, so nesting deeper than
# Python's recursion limit is certified like any other input. Translated
# benchmarks nest connectives a thousand levels deep: z3test's QF_IDL
# FISCHER6-4-ninc (a CVC Lite translation) asserts conjunctions of the form
# (and a (and b (and c ...))) nested a thousand levels, and the cnf lemma of
# QF_LRA tta_startup/simple_startup_11nodes searches through a thousand nested
# case splits; both failed with RecursionError.
############################################
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import traceback
import unittest
from unittest.mock import patch

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

# Above Python's default recursion limit (1000), so every walk that recursed
# once per nesting level failed on these inputs.
DEPTH = 1100


def _nested_and(operands):
    """Right-nested binary conjunctions, as CVC Lite translations write them."""
    body = operands[-1]
    for operand in reversed(operands[:-1]):
        body = "(and %s %s)" % (operand, body)
    return body


def deep_implication_chain(depth):
    """p0, p0 => p1, ..., and not pn, asserted as one conjunction nested depth levels deep."""
    source = "(set-logic QF_UF)\n"
    source += "".join("(declare-const p%d Bool)\n" % index for index in range(depth + 1))
    operands = ["p0"] + ["(=> p%d p%d)" % (index, index + 1) for index in range(depth)] + ["(not p%d)" % depth]
    return source + "(assert %s)\n(check-sat)\n" % _nested_and(operands)


def deep_bounds_conjunction(depth):
    """Bounds x0 < 5, ..., and the contradictory x < y and y < x innermost, in one nested conjunction."""
    source = "(set-logic QF_LRA)\n(declare-const x Real)\n(declare-const y Real)\n"
    source += "".join("(declare-const x%d Real)\n" % index for index in range(depth))
    operands = ["(< x%d 5.0)" % index for index in range(depth)] + ["(< x y)", "(< y x)"]
    return source + "(assert %s)\n(check-sat)\n" % _nested_and(operands)


def guarded_chain(count):
    """A chain b0 => b1 => ... of count guarded links in one nested conjunction, QF_IDL PO4-10-PO4 reduced.

    Link i is (not wi) and, after it, (or wi (not bi) bi+1). Z3 drops the
    false guard when it reads the link and logs (or (not bi) bi+1) as
    assumed, a clause that is no conjunct and that the link implies only
    together with the unit (not wi), with which the clause shares no
    symbol (PO4-10-PO4: (not AT4_PO4_WAIT) and a disjunction of 40 atoms).
    b0 and (not bcount) follow from the last four conjuncts by a case
    split, so the refutation resolves through every link.
    """
    source = "(set-logic QF_UF)\n(declare-const c Bool)\n(declare-const d Bool)\n"
    source += "".join("(declare-const w%d Bool)\n" % index for index in range(count))
    source += "".join("(declare-const b%d Bool)\n" % index for index in range(count + 1))
    operands = []
    for index in range(count):
        operands += ["(not w%d)" % index, "(or w%d (not b%d) b%d)" % (index, index, index + 1)]
    operands += ["(or b0 c)", "(or b0 (not c))", "(or (not b%d) d)" % count, "(or (not b%d) (not d))" % count]
    return source + "(assert %s)\n(check-sat)\n" % _nested_and(operands)


def cnf_lemma_texts(text):
    """The th_lemma_* theorems of a reconstructed text, each up to the next declaration."""
    return re.findall(r"^private theorem th_lemma_\d+ .*?(?=^\S)", text, flags=re.M | re.S)


def deep_enumeration_store_chain(depth):
    """A read of an array of an enumeration through depth nested stores, which is none of the constructors.

    The datatype solver splits on the read; Lean gets its cases as one proof
    term built along the chain (_cases_store), down to the array constant.
    """
    constructors = ("red", "green", "blue")
    source = "(set-logic ALL)\n(declare-datatypes ((Color 0)) (((red) (green) (blue))))\n"
    source += "(declare-const a (Array Int Color))\n(declare-const j Int)\n"
    source += "".join("(declare-const k%d Int)\n(declare-const v%d Color)\n" % (index, index)
                      for index in range(depth))
    array = "a"
    for index in range(depth):
        array = "(store %s k%d v%d)" % (array, index, index)
    source += "".join("(assert (not (= (select %s j) %s)))\n" % (array, value) for value in constructors)
    return source + "(check-sat)\n"


def deep_case_split_facts(depth, closed=True):
    """Facts a refutation of (or a0 b0) can only reach through depth nested case splits.

    For every i, (or ai bi), bi => ci and bi => (not ci): no assignment makes
    bi true, but propagation alone never sees it, so the prover splits on
    the disjunction; the bi case closes at once and the ai case goes on to
    the next disjunction. With closed, the facts also deny the right-nested
    conjunction of all ai, which the deepest case contradicts; without, the
    search reaches a satisfying assignment after as many splits.
    """
    a, b, c = ([("atom", 3 * index + offset) for index in range(depth)] for offset in range(3))
    facts = [("or", a[index], b[index]) for index in range(1, depth)]
    facts += [("implies", b[index], c[index]) for index in range(depth)]
    facts += [("implies", b[index], ("not", c[index])) for index in range(depth)]
    if closed:
        conjunction = a[-1]
        for atom in reversed(a[:-1]):
            conjunction = ("and", atom, conjunction)
        facts.append(("not", conjunction))
    return ("or", a[0], b[0]), facts


class TestDeepFormulaWalks(unittest.TestCase):
    def test_conjuncts_are_listed_parents_first(self):
        p, q, r = z3.Bools("p q r")
        inner = z3.And(q, r)
        outer = z3.And(p, inner)
        # Each with the position of the and it is an operand of: the
        # and-elim path of a conjunct is the chain of its parents.
        listed = [(conjunct.sexpr(), parent) for conjunct, parent in proof_clause_log._conjuncts(outer)]
        self.assertEqual(listed, [(outer.sexpr(), None), ("p", 0), (inner.sexpr(), 0), ("q", 2), ("r", 2)])
        deep = z3.BoolVal(True)
        for index in range(DEPTH):
            deep = z3.And(z3.Bool("p%d" % index), deep)
        self.assertEqual(len(list(proof_clause_log._conjuncts(deep))), 2 * DEPTH + 1)

    def test_normalizer_keys_deep_formulas_and_defers_errors(self):
        normalizer = proof_clause_log._Normalizer()
        atoms = [z3.Bool("p%d" % index) for index in range(DEPTH)]
        deep = z3.BoolVal(True)
        for atom in atoms:
            deep = z3.And(atom, deep)
        tag, operands = normalizer.forms[normalizer.key(deep)]
        self.assertEqual((tag, normalizer.sets.keys(operands)),
                         ("and", sorted(normalizer.key(atom) for atom in atoms)))
        # The subformulas are keyed before their parent, but an error is
        # raised only when the parent's form asks for the subformula: a
        # conjunction stops at a false conjunct.
        x, y = z3.Reals("x y")
        unsupported = x / y > 0
        self.assertEqual(normalizer.forms[normalizer.key(z3.And(z3.BoolVal(False), unsupported))], ("false",))
        for formula in (z3.And(x > 0, unsupported), z3.Not(z3.Or(unsupported, x > 0)), unsupported):
            with self.assertRaisesRegex(proof_certificate.ProofExportError, "division"):
                normalizer.key(formula)
        # Every failing ancestor raises the same error again, from the
        # traceback where it was first caught rather than gathering their frames.
        for atom in atoms:
            unsupported = z3.And(atom, unsupported)
        try:  # not assertRaises, which drops the traceback
            normalizer.key(unsupported)
        except proof_certificate.ProofExportError as error:
            self.assertIn("division", str(error))
            self.assertLess(len(traceback.extract_tb(error.__traceback__)), 50)
        else:
            self.fail("the unsupported conjunct was not reported")


class TestDeepCaseSplits(unittest.TestCase):
    def prove(self, closed):
        structure, facts = deep_case_split_facts(DEPTH, closed)
        prover = proof_to_lean._PropositionalProver(structure, *facts, classical=True)
        named = [(fact, "_h%d" % index) for index, fact in enumerate(facts)]
        return structure, named, prover.refutation(structure, named)

    def test_satisfiable_facts_are_not_refuted_after_deep_search(self):
        # The search goes through more nested splits than Python's recursion
        # limit allows and ends in a satisfying assignment: no proof, as for
        # the tta_startup cnf lemma before its theory clauses (see
        # _theory_clauses), whose grind fallback then took over.
        self.assertIsNone(self.prove(closed=False)[2])

    def test_deeply_nested_case_splits_are_checked(self):
        structure, named, lines = self.prove(closed=True)
        self.assertIsNotNone(lines)
        # One bullet level per split: the deepest line is indented DEPTH - 1 times.
        self.assertEqual(max(len(line) - len(line.lstrip("· ")) for line in lines) // 2, DEPTH - 1)
        source = ["set_option maxRecDepth 100000", "",
                  "theorem deep_case_splits (_atoms : Nat -> Prop)"]
        source += ["    (%s : %s)" % (name, proof_to_lean._render_structure(fact)) for fact, name in named]
        source += ["    : Not %s := by" % proof_to_lean._render_structure(structure)]
        source += ["  " + line for line in lines]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "deep.lean"
            path.write_text("\n".join(source) + "\n")
            result = subprocess.run([str(proof_to_lean._CHECK_LEAN), str(path)], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-3000:])


class _LeanChecked(unittest.TestCase):
    def check_lean(self, source, certificate):
        """Check the certificate with Lean and return the Lean text."""
        text, _ = lean_test_support.check(self, source, certificate)
        namespace = "Z3Proofs.NativeCertificate.p" + hashlib.sha256(source.encode()).hexdigest()
        self.assertIn("namespace " + namespace, text)
        return text


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDeepClauseLog(_LeanChecked):
    def check(self, source, fragment):
        certificate = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(certificate["fragment"], fragment)
        self.check_lean(source, certificate)
        return certificate

    def test_deep_conjunction_is_checked(self):
        # The assumption sources (and-elim paths through the nested
        # conjunction), the canonical keys matching assumed clauses to them,
        # and the Boolean structure of the cnf lemma tying the empty clause
        # to the assertion all read the conjunction a level at a time.
        self.check(deep_implication_chain(DEPTH), "propositional")

    def test_deep_arithmetic_conjunction_is_checked(self):
        # The canonical keys of the nested conjunction over arithmetic atoms;
        # each bound and the two contradictory atoms are and-eliminated
        # through the levels above them.
        certificate = self.check(deep_bounds_conjunction(DEPTH), "qf_lra")
        self.assertEqual(certificate["rule_counts"]["and-elim"], DEPTH + 2)

    def test_conjunction_above_the_solver_limit_is_checked(self):
        # QF_IDL PO4-10-PO4 (one assertion of 41,822 nested binary ands)
        # reduced, with the limit above which an and is not handed to a
        # solver (_CHECKED_CONJUNCTS) lowered below the 407 sources of the
        # input: every link's clause is tied by an unsat core over the
        # leaf conjuncts, the link and its guard, each and-eliminated once.
        # The lemma is over those two leaves, as below the limit, where the
        # leaves are tried before an and above _LEAF_FIRST_SOURCES is
        # checked: the default certificate is the same. With the ands
        # checked first, the lemma is over the first and that implies the
        # clause, the conjunction of everything from the guard on, and the
        # certificate is more than four times the text.
        count = 100
        source = guarded_chain(count)
        default = proof_certificate.export_clause_log_certificate(source)
        with patch.object(proof_clause_log, "_LEAF_FIRST_SOURCES", proof_clause_log._CHECKED_CONJUNCTS):
            whole = proof_certificate.export_clause_log_certificate(source)
        with patch.object(proof_clause_log, "_CHECKED_CONJUNCTS", 64):
            certificate = self.check(source, "propositional")
        self.assertEqual(default, certificate)
        counts = certificate["rule_counts"]
        self.assertEqual((counts["th-lemma"], counts["asserted"]), (count, 1))
        self.assertEqual(counts["and-elim"], 4 * count + 6)  # every conjunct but the assertion, once
        self.assertEqual((whole["rule_counts"]["th-lemma"], whole["rule_counts"]["and-elim"]), (count, 2 * count + 6))
        self.assertLess(2 * len(proof_to_lean.reconstruct(source, certificate)),
                        len(proof_to_lean.reconstruct(source, whole)))

    def test_clause_needing_every_conjunct_keeps_the_assertion_as_its_source(self):
        # Z3 refutes the chain of implications while reading it and logs
        # the empty clause as assumed, which follows from all conjuncts
        # only. Above the limit the unsat core over the leaves is all of
        # them, and the lemma is over the assertion as before, not over
        # 1,102 leaves: the certificate is the one exported under the limit
        # (at 8,000 levels, above the limit as it is: 2.6 MB of Lean either
        # way, where a lemma over the leaves wrote 6.2 MB).
        source = deep_implication_chain(DEPTH)
        whole = proof_certificate.export_clause_log_certificate(source)
        with patch.object(proof_clause_log, "_CHECKED_CONJUNCTS", 64):
            limited = proof_certificate.export_clause_log_certificate(source)
        self.assertEqual(limited, whole)
        self.assertEqual((whole["rule_counts"]["th-lemma"], whole["rule_counts"].get("and-elim", 0)), (1, 0))

    @lean_test_support.slow("a conjunction nested 20,003 levels deep with 5,000 clauses tied by leaf cores, "
                            "50 s of export and 15 MB of Lean")
    def test_conjunction_of_20000_levels_is_checked(self):
        # The size of QF_IDL PO4-10-PO4's nesting halved, above the limit
        # as it is: before, the replay of 2,500 links did not end in 300 s
        # and that of PO4-10-PO4 passed 17 GB without reading the log.
        count = 5000
        certificate = self.check(guarded_chain(count), "propositional")
        self.assertEqual(certificate["rule_counts"]["th-lemma"], count)
        self.assertEqual(certificate["rule_counts"]["and-elim"], 4 * count + 6)

    def test_a_clause_its_link_and_guard_imply_gets_a_lemma_of_its_own_size_below_the_limit(self):
        # guarded_chain(n) has 4n + 7 sources, below _CHECKED_CONJUNCTS
        # (8,192) up to 2,046 links. There the solver decides the whole
        # assertion, the first candidate of every link's clause, and each
        # clause got a cnf lemma over all of it, which Lean proves by
        # projecting every level of the conjunction: the text is quadratic
        # in the links. Measured 2026-12-04 (build of 687dc0392): 0.39,
        # 1.33, 5.01, 19.67, and 122.2 MB at 50, 100, 200, 400, and 1,000
        # links, the largest lemma 7.8, 14.9, 29.5, 60.0, and 151.8 kB; at
        # 200 links Lean takes 10.3 s at 1.54 GB. Above the limit, and below
        # it with the limit lowered to 64, the clause is tied by an unsat
        # core over the leaf conjuncts, the link and its guard: 0.13, 0.28,
        # 0.57, 1.14, and 2.88 MB, every lemma under 1.1 kB, and 1.7 s at
        # 0.67 GB of Lean at 200 links. A clause that only the whole
        # assertion implies keeps it as its source
        # (test_clause_needing_every_conjunct_keeps_the_assertion_as_its_source).
        texts, certificates = {}, {}
        for count in (100, 200):
            source = guarded_chain(count)
            certificates[count] = proof_certificate.export_clause_log_certificate(source)
            self.assertEqual(certificates[count]["rule_counts"]["th-lemma"], count)
            texts[count] = proof_to_lean.reconstruct(source, certificates[count])
        lemmas = cnf_lemma_texts(texts[200])
        self.assertEqual(len(lemmas), 200)
        # 29,498 characters today, 983 with leaf cores.
        self.assertLess(max(map(len, lemmas)), 4000)
        # 5,011,106 and 1,334,355 characters today (3.76 times), 567,998 and
        # 283,751 with leaf cores (2.00 times).
        self.assertLess(len(texts[200]), 2.3 * len(texts[100]))
        self.assertLess(len(texts[200]), 1000000)
        lean_test_support.check(self, guarded_chain(200), certificates[200], text=texts[200])

    @lean_test_support.slow("a chain of 2,000 links, 8,007 sources just below the limit: about 10 s of export "
                            "and 6 MB of Lean, 22 s at 2.7 GB")
    def test_chain_of_2000_links_just_below_the_limit_is_checked(self):
        # The cliff at _CHECKED_CONJUNCTS: 2,500 links (10,007 sources,
        # above it) export in 14 s to 7.25 MB of Lean (iter-139), while 1,000
        # links below it take 77 s of export and 27 s of reconstruction to
        # 122.2 MB, and 2,000 links do not export in 600 s (measured
        # 2026-12-04; here the replay stops at its 120 s limit): every
        # link's clause is checked against, and tied to, the whole
        # assertion. With leaf cores below the limit (the limit lowered to
        # 64): 10.1 s of export, 5.79 MB, and Lean verifies it in 21.8 s at
        # 2.74 GB. The exporter's own time limit (each z3 run and the
        # replay) is twelve times that export.
        count = 2000
        source = guarded_chain(count)
        certificate = proof_certificate.export_clause_log_certificate(source, timeout=120)
        self.assertEqual(certificate["rule_counts"]["th-lemma"], count)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertLess(len(text), 8000000)
        self.assertLess(max(map(len, cnf_lemma_texts(text))), 4000)
        lean_test_support.check(self, source, certificate, text=text)

    def test_deep_enumeration_store_chain_is_reconstructed(self):
        # The cases of a read of an array of an enumeration are built along
        # its array (_read_cases), one _cases_store per level. Reconstructed
        # only: a constant of the enumeration per level is a field of the
        # interpretation each, and a structure of a thousand fields runs out
        # of heartbeats before any lemma (the same chain 200 levels deep
        # passes Lean).
        source = deep_enumeration_store_chain(DEPTH)
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        read_cases = [line for line in text.split("\n") if line.startswith("  have _ec")
                      and "_cases_store" in line]
        self.assertEqual(len(read_cases), 1)
        self.assertEqual(read_cases[0].count("(_cases_store "), DEPTH)
        self.assertIn("(_m.enum_acases_", read_cases[0])


class TestDeepLegacyCore(_LeanChecked):
    def test_deep_arithmetic_rewrite_is_checked(self):
        # The legacy core rewrites the nested conjunction into one flat
        # conjunction over the normalized arithmetic atoms (_normalized_rewrite);
        # the rewrite's Boolean structure is read and rendered without
        # recursion, and the prover settles the flat conjunction without
        # rebuilding every projection whenever one operand is assigned (two
        # minutes before at 1,200 operands, a second now). Each atom is
        # normalized by grind in a lemma of its own: as haves of the rewrite
        # lemma, every grind saw the atoms and normalizations before it, and
        # the rewrite ran out of heartbeats about 200 atoms in.
        source = deep_bounds_conjunction(DEPTH)
        certificate = proof_certificate.export_certificate(source)
        self.assertEqual(certificate["fragment"], "qf_lra")
        text = self.check_lean(source, certificate)
        self.assertEqual(text.count("private theorem normalized_rewrite_"), 1)
        self.assertEqual(text.count("private theorem normalized_atom_"), DEPTH + 2)


if __name__ == "__main__":
    unittest.main()
