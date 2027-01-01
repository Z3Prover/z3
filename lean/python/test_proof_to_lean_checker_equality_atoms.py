"""The verified checker z3check on a congruence of `=` over two equality atoms.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. To Z3's congruence closure an equality atom is an application
of `=` like any other: once a and b are one class, (= c a) and (= c b) are congruent, and the
truth value of one is that of the other. When a refutation uses the same pair of atoms ten times,
Z3 states the congruence as a clause of its own (dynamic Ackermannization, sat/smt/
euf_ackerman.cpp, `add_cc`) and logs

    (infer (not (= a b)) (= (= c a) (= c b)) H)      H = (euf (= a b) (not I) (cc I)), I the conclusion

with one negated equality for each pair of arguments that are not one term. The conclusion is a
literal over an equivalence of two formulas; Z3 uses it through the gate clauses of that
equivalence, which it logs as `tseitin` lemmas. The normalizer's congruence step is about
applications of uninterpreted functions and skips a `cc` over `=`; the lemma is no linear lemma
either (its conclusion is no atom), so it ends as `euf lemma not justified`, and the certificate
is rejected: the empty clause rests on a step nobody checked.

Of the 225 files of z3test's smtlib-sample, 13 are rejected for this lemma alone (2 to 11 of
them among thousands of justified steps): 8 of the 12 QF_UF qg5 files, 4 QF_AUFLIA swap files and
one QF_AX swap file. The frozen scripts route accepts the lemma (the two Lean Proof Checker tests below: its
steps are accepted by Lean). With the lemma derived by a scratch prototype (state/iter-186: a case
split over the two atoms with linear lemmas, the steps z3check has today) all 13 certify.

What the tests assert:
- clause logs written by hand as Z3 writes the lemma and the gate clause that uses it, in the
  shapes of the sample logs (the second argument differs, the first, both; the premise in either
  order; over a declared sort, Int terms, reals, arrays; the atom made true is either one): the
  normalizer justifies every step without an obligation, z3check derives the empty clause, and
  refcheck.py reads the certificate the same way. The certificate asserts what the input asserts
  and nothing more: the lemma follows from the meaning of `=`, so a certificate that states it
  as an assertion would have moved it out of what the checker checks;
- each of those inputs with one assertion left out is satisfiable and is not accepted with the
  same log;
- the lemma is derived from its clause alone (added with the fix, iteration 186): the conclusion
  at any place of the clause, the hint without its `cc` term, a premise that is not needed, the
  atoms themselves among the premises; the certificate has input clauses, linear lemmas,
  tautologies and unit propagations, and no other kind of step;
- the lemma is a congruence and nothing more. Logs of clauses that are no congruence are not
  accepted, each with a satisfiable input and with the hint as Z3 writes it and without its `cc`
  term: no premise, a premise about another term, atoms over two different third terms, the
  premise not negated, a shifted Int term, an inequality for a premise, equal values of a
  function for a premise (a function need not be injective), and an equivalence with one side
  negated;
- two sample files of z3test (QF_AX swap, 5 kB; QF_UF qg5 gensys_brn023, 38 kB; copied to data/)
  certify on their trimmed clause logs, each of which has the lemma; each with one assertion
  left out is satisfiable and is not accepted with the same log;
- every such lemma of Z3's own clause log of two small inputs certifies when it is cut out as
  the Lean Proof Checker cuts a step (the input asserts the complements of its literals), and its
  mutant, the clause with its first literal negated, is not accepted. The inputs are those of
  the Lean Proof Checker tests data/proof_checker/rules/log-euf-cc/equality-atoms and equality-atoms-over-int (six
  cells cannot take seven distinct values; Z3's clause log of each, 0.55 MB, has 14 of the
  lemma). The Lean Proof Checker samples the two shortest steps of a class, which are two of these today;
  this test does not depend on which steps it samples, and fails if Z3 stops logging the lemma
  on these inputs. The trimmed logs of these inputs do not have the lemma (Z3's trimmer finds a
  refutation without it), so the whole inputs certify already.
- the lemma logged without a premise (added after the review of iteration 186). Z3 adds the
  clause through sat::solver::mk_clause_core, which leaves out a literal that is false at
  level 0 and logs the rest with the same hint: when a = b is a unit, the log has
  (infer I (euf (= a b) (not I) (cc I))). The normalizer derives the clause the hint lists by
  the same steps and the logged clause from it by unit propagation; nothing the hint says is
  taken on trust. Each genuine lemma with a premise left out of its clause certifies; the same
  log over the input with one assertion left out (the premise among them) is not accepted, nor
  is a clause that is no congruence logged this way. The third Lean Proof Checker input (data/proof_checker/rules/
  log-euf-cc/equality-atoms-without-premise: two of eight applications are asserted equal to a
  third) makes Z3 log 10 of its 21 such lemmas this way; they are the shortest, so the Lean Proof Checker
  test samples two of them, and every one of the 21 certifies with its mutant refused. Only
  untrimmed logs have the form: in trim mode Z3 keeps the clause whole.
"""

import re
import sys
import unittest
from pathlib import Path

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import negated
from test_proof_to_lean_checker_cut import reference
from test_proof_to_lean_checker_sorts import satisfiable, source_of

DECLARATIONS = """
(declare-sort U 0)
(declare-const a U) (declare-const b U) (declare-const c U) (declare-const d U)
(declare-fun op (U U) U)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-fun f (Int) Int)
(declare-const r Real) (declare-const s Real) (declare-const t Real)
(declare-const A (Array Int Int)) (declare-const B (Array Int Int)) (declare-const C (Array Int Int))
"""
LOG_DECLARATIONS = """
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(declare-fun op (U U) U)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(declare-fun f (Int) Int)
(declare-fun r () Real)
(declare-fun s () Real)
(declare-fun t () Real)
(declare-fun A () (Array Int Int))
(declare-fun B () (Array Int Int))
(declare-fun C () (Array Int Int))
"""

# (the equalities of the arguments, the first atom, the second atom): the lemma is
# `premises => (first = second)`. The first five are lemmas of the sample logs with their
# terms renamed (qg5 gensys_brn023: 1, 2; QF_AX swap_t2_np_sf_ai_00009_002: 3, 4; the full log of
# gensys_brn023: 5).
GENUINE = [
    (["(= (op b b) a)"], "(= c a)", "(= c (op b b))"),
    (["(= (op a b) (op (op b c) b))"], "(= (op a b) c)", "(= (op (op b c) b) c)"),
    (["(= a b)"], "(= b c)", "(= a c)"),
    (["(= a b)"], "(= c b)", "(= c a)"),
    (["(= a b)", "(= c d)"], "(= a c)", "(= b d)"),
    (["(= (f x) y)"], "(= (f x) z)", "(= y z)"),
    (["(= x y)"], "(= z x)", "(= z y)"),
    (["(= x (+ y 1))"], "(= (f z) x)", "(= (f z) (+ y 1))"),
    (["(= r s)"], "(= t r)", "(= t s)"),
    (["(= A B)"], "(= C A)", "(= C B)"),
]

# (what the input asserts, the clause, the literals of its hint before the cc term, the gate
# clause that uses the conclusion, a model of the input): the clause is no congruence.
FIRST, SECOND = "(= c a)", "(= c b)"
CONCLUSION = "(= %s %s)" % (FIRST, SECOND)
GATE = ["(not %s)" % CONCLUSION, "(not %s)" % SECOND, FIRST]
ONE_NEGATED = "(= %s (not %s))" % (FIRST, SECOND)


def no_congruence(stated, premises, first, second, model):
    """A row for the clause `premises => (first = second)` and an input that asserts `stated`,
    `second` and the negation of `first`."""
    conclusion = "(= %s %s)" % (first, second)
    return (stated + [second, negated(first)], [negated(premise) for premise in premises] + [conclusion],
            premises + [negated(conclusion)], [negated(conclusion), negated(second), first], model)


FORGED = [
    no_congruence([], [], FIRST, SECOND, "a and b are two elements, c is b"),
    no_congruence(["(= a d)"], ["(= a d)"], FIRST, SECOND, "a and d are one element, b another, c is b"),
    no_congruence(["(= a b)"], ["(= a b)"], FIRST, "(= d b)", "a, b and d are one element, c another"),
    no_congruence(["(not (= a b))"], ["(not (= a b))"], FIRST, SECOND, "a and b are two elements, c is b"),
    no_congruence(["(= x y)"], ["(= x y)"], "(= z x)", "(= z (+ y 1))", "x = y = 0, z = 1"),
    no_congruence(["(<= x y)"], ["(<= x y)"], "(= z x)", "(= z y)", "x = 0, y = z = 1"),
    no_congruence(["(= (f x) (f y))"], ["(= (f x) (f y))"], "(= z x)", "(= z y)",
                  "f is 0 everywhere, x = 0, y = z = 1"),
    (["(= a b)", FIRST, SECOND], ["(not (= a b))", ONE_NEGATED], ["(= a b)", negated(ONE_NEGATED)],
     [negated(ONE_NEGATED), negated(FIRST), negated(SECOND)], "a, b and c are one element"),
]

# Sample files of z3test (regressions/smtlib-sample, copied to data/): (file, how the line of an
# assertion starts whose removal makes the input satisfiable, a model without it). The first
# swaps cells of an array in two orders (QF_AX); the second asks for a quasigroup of five
# elements (QF_UF, qg5). Their trimmed logs have 8 and 5 of the lemma among 1,588 and 3,206 `euf`
# lemmas.
DATA = Path(__file__).resolve().parent / "data"
PROOF_CHECKER_INPUTS = ["equality-atoms", "equality-atoms-over-int"]
WITHOUT_PREMISE = "equality-atoms-without-premise"
BENCHMARKS = [
    ("QF_AX_swap_t2_np_sf_ai_00009_002.cvc.smt2", "(assert (= e_997 (select a_994 i5)))",
     "e_997 is any element: the last write at i2 differs on the two sides"),
    ("QF_UF_QG_gensys_brn023.smt2", "(assert (let ((?v_0 (op e0 e0)) (?v_1 (op e1 e1)) ",
     "the diagonal need not take every value"),
]


def lemma_log(assumed, clause, hinted, conclusion, gate, cc=True):
    """A clause log as Z3 writes the lemma: the input's units, the clause with the hint
    (euf HINTED (cc CONCLUSION)), the gate clause of the conclusion that the units make false,
    and the empty clause by unit propagation."""
    lines = [LOG_DECLARATIONS.strip()]
    lines += ["(assume %s)" % unit for unit in assumed]
    lines.append("(declare-fun cc (Bool) Proof)")
    lines.append("(declare-fun euf (%s) Proof)" % " ".join(["Bool"] * len(hinted) + ["Proof"] * cc))
    lines.append("(define-const $1 Proof (cc %s))" % conclusion)
    lines.append("(define-const $2 Proof (euf %s))" % " ".join(hinted + ["$1"] * cc))
    lines.append("(infer %s $2)" % " ".join(clause))
    lines.append("(declare-fun tseitin (Bool Bool Bool) Proof)")
    lines.append("(define-const $3 Proof (tseitin %s))" % " ".join(gate))
    lines.append("(infer %s $3)" % " ".join(gate))
    lines += ["(declare-fun rup () Proof)", "(infer rup)"]
    return "\n".join(lines) + "\n"


def congruence(premises, first, second, forward):
    """(the assertions of an input, its clause log) for the lemma `premises => (first = second)`:
    the input asserts the premises, one atom and the negation of the other (forward: the second
    atom holds)."""
    conclusion = "(= %s %s)" % (first, second)
    holds, fails = (second, first) if forward else (first, second)
    assertions = premises + [holds, negated(fails)]
    gate = [negated(conclusion), negated(holds), fails]
    clause = [negated(premise) for premise in premises] + [conclusion]
    return assertions, lemma_log(assertions, clause, premises + [negated(conclusion)], conclusion, gate)


def equality_atom_lemmas(log):
    """The number of lemmas of a clause log that Z3 wrote (every term has a name) with the hint
    `euf` and a literal that is an equality of two formulas. (A `cc` term over such an equality
    is not enough: Z3 also writes one into the hint of a plain conflict of three equalities,
    which the congruence step reads already.)"""
    formulas = set(re.findall(r"(?m)^\(define-const (\S+) Bool ", log))
    equalities = {name for name, left, right in
                  re.findall(r"(?m)^\(define-const (\S+) Bool \(= (\S+) (\S+)\)\)$", log)
                  if left in formulas and right in formulas}
    hints = set(re.findall(r"(?m)^\(define-const (\S+) Proof \(euf ", log))
    return sum(1 for step in re.findall(r"(?m)^\(infer (.*)\)$", log)
               if equalities.intersection(step.split()) and hints.intersection(step.split()))


def equality_atom_steps(entries, definitions):
    """The positions of the steps of a parsed clause log (lean_proof_checker._clause_log) that are `euf`
    lemmas with a literal that is an equality of two equality atoms."""
    def body(term):
        return definitions.get(term, term) if isinstance(term, str) else term

    def atom(term):
        return isinstance(body(term), list) and body(term)[0] == "="

    found = []
    for position, entry in enumerate(entries):
        hint = body(entry[-1]) if entry[0] == "infer" and len(entry) > 2 else None
        if isinstance(hint, list) and hint[0] == "euf" \
                and any(atom(literal) and all(atom(side) for side in body(literal)[1:]) for literal in entry[1:-1]):
            found.append(position)
    return found


def asserted(certificate):
    """The number of assertions (`A` lines) of a certificate."""
    return len(re.findall(r"(?m)^A ", certificate))


class CheckerEqualityAtomTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, log):
        """The certificate of an input that the verified route accepts."""
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log if len(log) < 4000 else log[:4000] + " ..."))
        self.assertTrue(reference(result["certificate"]), "refcheck.py does not accept the certificate z3check "
                        "accepts:\n" + result["certificate"][:4000])
        return result["certificate"]

    def not_accepted(self, source, log, model):
        self.assertTrue(satisfiable(source), "the row is to be a satisfiable input (%s):\n%s" % (model, source))
        result = verified(source, log)
        self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s\nclause log:\n%s"
                         % (model, result["detail"], (result["certificate"] or "")[:4000],
                            log if len(log) < 4000 else log[:4000] + " ..."))

    def test_the_lemma_as_z3_logs_it_certifies(self):
        certified = 0
        for premises, first, second in GENUINE:
            for forward in (True, False):
                assertions, log = congruence(premises, first, second, forward)
                source = source_of(assertions, DECLARATIONS)
                with self.subTest(premises=premises, first=first, second=second, forward=forward):
                    self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                    certificate = self.certified(source, log)
                    self.assertEqual(asserted(certificate), len(assertions), "the certificate asserts something "
                                     "beside the assertions of the input:\n" + certificate)
                    certified += 1
        self.assertEqual(certified, 2 * len(GENUINE), "lemmas over two equality atoms are not certified")

    def test_an_input_without_an_assertion_is_not_accepted(self):
        weakened = 0
        for premises, first, second in GENUINE:
            for forward in (True, False):
                assertions, log = congruence(premises, first, second, forward)
                with self.subTest(premises=premises, first=first, second=second, forward=forward):
                    self.certified(source_of(assertions, DECLARATIONS), log)
                for position, left_out in enumerate(assertions):
                    with self.subTest(premises=premises, first=first, second=second, forward=forward,
                                      without=left_out):
                        self.not_accepted(source_of(assertions[:position] + assertions[position + 1:], DECLARATIONS),
                                          log, "one assertion left out")
                        weakened += 1
        self.assertGreaterEqual(weakened, 6 * len(GENUINE), "too few satisfiable variants were tried")

    def test_the_lemma_is_a_congruence_and_nothing_more(self):
        premises, first, second = ["(= a b)"], FIRST, SECOND
        for forward in (True, False):  # the clause the rows below change, as it is
            with self.subTest(genuine=CONCLUSION, forward=forward):
                assertions, log = congruence(premises, first, second, forward)
                self.certified(source_of(assertions, DECLARATIONS), log)
        for assertions, clause, hinted, gate, model in FORGED:
            source = source_of(assertions, DECLARATIONS)
            for cc in (True, False):
                with self.subTest(forged=clause, cc=cc):
                    self.not_accepted(source, lemma_log(assertions, clause, hinted, clause[-1], gate, cc), model)

    def test_the_lemma_is_derived_from_its_clause_alone(self):
        """The derivation reads the clause, not the hint, and uses the steps the checker had: the
        conclusion at any place of the clause, a hint without its `cc` term, a premise the
        congruence does not need, and a lemma that has an atom of its own among its premises
        (the atoms (= a c) and (= b a) under c = b and a = c: no case over the first atom is
        left to split on; with both atoms among the premises the clause is a tautology by its
        keys) all certify, with input clauses, linear lemmas, tautologies and unit propagation
        only."""
        rows = [(premises, first, second, place, cc)
                for premises, first, second in GENUINE for place in range(len(premises) + 1) for cc in (True, False)]
        rows += [(["(= a b)", "(= c d)"], "(= c a)", "(= c b)", 1, True),
                 (["(= x y)", "(<= z 3)"], "(= z x)", "(= z y)", 0, True),
                 (["(= c b)", "(= a c)"], "(= a c)", "(= b a)", 0, True),
                 (["(= c b)", "(= a c)"], "(= a c)", "(= b a)", 2, False),
                 (["(= y z)", "(= x y)"], "(= x y)", "(= z x)", 1, True),
                 (["(= c a)", "(= a b)"], "(= c a)", "(= a b)", 2, True)]
        for premises, first, second, place, cc in rows:
            for forward in (True, False):
                conclusion = "(= %s %s)" % (first, second)
                holds, fails = (second, first) if forward else (first, second)
                assertions = premises + [holds, negated(fails)]
                clause = [negated(premise) for premise in premises]
                clause.insert(place, conclusion)
                log = lemma_log(assertions, clause, premises + [negated(conclusion)], conclusion,
                                [negated(conclusion), negated(holds), fails], cc)
                with self.subTest(clause=clause, cc=cc, forward=forward):
                    certificate = self.certified(source_of(assertions, DECLARATIONS), log)
                    self.assertEqual(asserted(certificate), len(assertions))
                    kinds = set(re.findall(r"(?m)^([a-z]) \d", certificate)) - {"n"}
                    self.assertLessEqual(kinds, {"a", "f", "s", "t", "r"}, "the lemma is to be derived by "
                                         "linear lemmas, tautologies and unit propagation:\n" + certificate)

    def test_the_lemmas_of_z3_on_a_small_input_certify(self):
        for name in PROOF_CHECKER_INPUTS:
            source = (DATA / "proof_checker" / "rules" / "log-euf-cc" / name / "input.smt2").read_text(encoding="utf-8")
            entries, definitions = lean_proof_checker._clause_log(source)[1:]
            steps = equality_atom_steps(entries, definitions)
            self.assertGreaterEqual(len(steps), 2, "Z3's clause log of %s has fewer than two congruences of "
                                    "two equality atoms: the input no longer tests the lemma" % name)
            for position in steps:
                entry = lean_proof_checker._sexpr_text(entries[position])
                with self.subTest(name, step=entry):
                    unit, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, position)
                    self.assertFalse(satisfiable(unit), "the cut-out step is to be an unsatisfiable input")
                    self.certified(unit, log)
                with self.subTest(name, mutant=entry):
                    mutant, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, position, True)
                    self.not_accepted(mutant, log, "the clause with its first literal negated does not hold")

    def test_the_lemma_logged_without_a_premise_certifies(self):
        """The lemma as Z3 logs it when an argument equality is true at level 0: the premise is
        in the hint and not in the clause (one or both of two premises left out). Each
        certifies with the kinds of steps the whole lemma has; the hint is not believed: with
        an assertion left out, the premise among them, the same log is not accepted, and a
        clause that is no congruence stays one when its premise is only in the hint."""
        certified = weakened = 0
        for premises, first, second in GENUINE:
            conclusion = "(= %s %s)" % (first, second)
            for forward in (True, False):
                holds, fails = (second, first) if forward else (first, second)
                assertions = premises + [holds, negated(fails)]
                for kept in ([[]] if len(premises) == 1 else [[], premises[:1], premises[1:]]):
                    clause = [negated(premise) for premise in kept] + [conclusion]
                    log = lemma_log(assertions, clause, premises + [negated(conclusion)], conclusion,
                                    [negated(conclusion), negated(holds), fails])
                    with self.subTest(clause=clause, forward=forward):
                        certificate = self.certified(source_of(assertions, DECLARATIONS), log)
                        self.assertEqual(asserted(certificate), len(assertions))
                        kinds = set(re.findall(r"(?m)^([a-z]) \d", certificate)) - {"n"}
                        self.assertLessEqual(kinds, {"a", "f", "s", "t", "r"}, certificate)
                        certified += 1
                    for position, left_out in enumerate(assertions):
                        with self.subTest(clause=clause, forward=forward, without=left_out):
                            self.not_accepted(source_of(assertions[:position] + assertions[position + 1:],
                                                        DECLARATIONS), log, "one assertion left out")
                            weakened += 1
        self.assertEqual(certified, 2 * (len(GENUINE) + 2), "lemmas logged without a premise are not certified")
        self.assertGreaterEqual(weakened, 6 * len(GENUINE), "too few satisfiable variants were tried")
        forged = 0
        for assertions, clause, hinted, gate, model in FORGED:
            for cc in (True, False) if len(clause) > 1 else ():
                with self.subTest(forged=clause[-1:], hinted=hinted, cc=cc):
                    self.not_accepted(source_of(assertions, DECLARATIONS),
                                      lemma_log(assertions, clause[-1:], hinted, clause[-1], gate, cc), model)
                    forged += 1
        self.assertEqual(forged, 2 * (len(FORGED) - 1))

    def test_the_lemmas_of_z3_logged_without_a_premise_certify(self):
        """Z3's own log of an input whose assertions make argument equalities units: at least
        two of its congruences of two equality atoms have fewer literals than their hints list
        (10 of 21 today). Every one of them, cut out as the Lean Proof Checker cuts a step (the
        premise the clause lacks becomes an assertion of the cut-out input), certifies, and its
        mutant is not accepted."""
        source = (DATA / "proof_checker" / "rules" / "log-euf-cc" / WITHOUT_PREMISE / "input.smt2").read_text(encoding="utf-8")
        entries, definitions = lean_proof_checker._clause_log(source)[1:]
        steps = equality_atom_steps(entries, definitions)
        shortened = [position for position in steps
                     if len(entries[position]) - 2 < sum(lean_proof_checker._is_literal(argument, definitions, entries)
                                                         for argument in definitions[entries[position][-1]][1:])]
        self.assertGreaterEqual(len(shortened), 2, "Z3's clause log of %s has fewer than two congruences of two "
                                "equality atoms logged without a premise: the input no longer tests the form"
                                % WITHOUT_PREMISE)
        for position in steps:
            entry = lean_proof_checker._sexpr_text(entries[position])
            with self.subTest(step=entry, shortened=position in shortened):
                unit, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, position)
                self.assertFalse(satisfiable(unit), "the cut-out step is to be an unsatisfiable input")
                self.certified(unit, log)
            with self.subTest(mutant=entry, shortened=position in shortened):
                mutant, log, _ = lean_proof_checker.isolate_log(source, entries, definitions, position, True)
                self.not_accepted(mutant, log, "the clause with its first literal negated does not hold")

    def test_benchmarks_with_the_lemma_certify(self):
        for name, needed, model in BENCHMARKS:
            source = (DATA / name).read_text(encoding="utf-8")
            log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(),
                                                       clause_log(source), 60, 4096))
            with self.subTest(name):
                self.assertGreaterEqual(equality_atom_lemmas(log), 1, "the trimmed clause log has no congruence "
                                        "of two equality atoms")
                self.certified(source, log)
            with self.subTest(name, without=needed):
                lines = source.splitlines(keepends=True)
                kept = [line for line in lines if not line.startswith(needed)]
                self.assertEqual(len(kept), len(lines) - 1)
                self.not_accepted("".join(kept), log, model)


if __name__ == "__main__":
    unittest.main()
