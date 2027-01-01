"""The verified checker z3check on input clauses that Z3 simplified with an asserted unit.

Direct tests of the verified route (lean/checker/z3cert.py, which is not trusted, then the
executable z3check built from lean/Z3Checker) on whole inputs, next to the per-step tests of the
Lean Proof Checker (test_proof_to_lean_proof_checker.py: `log assume`, the tests or-of-and,
unit-resolved-disjunct and application-unit-resolved-disjunct).

What Z3 does. The sat.smt core adds the clauses of the input one after the other. A unit is
true from the moment it is added, and a literal that is false by then is left out of every
clause added later; the clause log records the clause as it was added:

    (assert p)                          (assume p)
    (assert (or (not p) q r))           (assume q r)        ; not (or (not p) q r)
    (assert (not q))                    (assume (not q))
    (assert (not r))                    (assume (not r))
                                        (infer rup)

`(or q r)` follows from the first two assertions together and from neither alone. (With p
asserted after the disjunction the log has the whole clause, and the route certifies the
input.) A unit that is itself what is left of a clause counts too (s, then (or (not s) p), then
a clause with (not p)). So does a unit that the input states after the clause when the clause
has a connective below its disjunction, which Z3 adds after the plain units: for (or p (and q
r)), (not p), (not r) the log is (assume (not p)), (assume (not r)), (assume q), and (assume q)
is what is left of (or p q).

What the route does with it today (measured 2026-12-22 on cd65a0993):

- The normalizer justifies an input clause by one assertion that implies it by its structure
  (an `a` step), by an input disjunction around it whose other members a Farkas sum of the
  asserted bounds and equalities refutes (`simplified_assumption`), or by a case search over the
  assertions that share an atom with the clause. The unit that removed the disjunct shares no
  atom with what is left, and a Boolean unit, a disequality or an equality over a sort is no
  premise of a Farkas sum. The clause is left as an obligation (`o`, "input clause not
  structurally implied") and the input is not certified: UNIT_SIMPLIFIED below, 15 of 15.
- Where the asserted facts hold two disequalities over one term (y != 1 and y != 2), the Farkas
  search of `refute` takes them for equalities (their key is ("eq", LIN, False)), "sums" them
  to 1 = 0 and writes an `f` step for it. z3check fails that step and the steps after it, so
  nothing unsound is accepted, and the input is not certified: DISEQUALITY_FACTS, 4 of 4.
- Two files of the SMT-LIB sample stop there and nowhere else: QF_UF QG-classification
  qg5/gensys_icl1228 and gensys_icl1079 (data/). Every other step of their certificates checks
  (4,320 and 10,810 steps); five input clauses each are obligations. Each is a member of an
  asserted conjunction of disjunctions over the quasigroup table, (or (= (op e0 e3) e0) ...
  (= (op e4 e3) e4)), logged without its diagonal member (= (op e3 e3) e3) (icl1079: a
  disjunction of ten without two), whose negation is a conjunct of another assertion and a
  unit clause of the log by then. More than 64 assertions share an atom with the clause, so
  the search over them together is not tried either.

The fix belongs in the normalizer: the checker needs nothing new. The certificate of the
example is `a` steps for p and for (or (not p) q r), each implied by one assertion, and a `r`
step for (or q r) from the two.

`SimplifiedInputClauseTests` holds the pins (the three tests that fail today) and two tests
that hold before and after: that every input of the tables makes Z3 log a clause that no single
assertion implies (so the tables stay about this), and that a clause is not justified from a
unit the input does not assert.

Since iteration 182 the normalizer puts the left-out literals back (`unit_resolved_assumption`:
an `a` step for the clause with the complements of the units, which one assertion implies, and
an `r` step that resolves them away; a unit is a unit clause of the certificate or a conjunct
of an assertion), and `refute` and `farkas` give a disequality no multiplier. Three tests added
with that fix are at the end of the class: a unit that the log does not assume (a trimmed log,
a step cut out by the Lean Proof Checker), a disjunct that only a sum of bounds refutes, and `farkas`
itself.

Two more tests come from the review of that fix. A clause that the new step justifies is three
steps, where the case searches used to derive it with clauses of their own that stayed in the
certificate, and a later lemma that the normalizer cannot justify by itself had followed from
those: 9 of 8,500 random inputs that were certified lost their certificate. `certificate` now
normalizes a log that is not justified once more without the step (RESTED_ON_THE_SEARCH). And
`drop_disjuncts`, when it gave up after `refute` had emitted steps, left their ids in the
occurrence lists (PARTLY_REFUTED), which unit propagation then read: KeyError on an edited log.
"""

import re
import sys
import unittest
from pathlib import Path
from unittest import mock

import z3

import lean_proof_checker
import lean_test_support
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_farkas_cost import trimmed_log, z3check

DATA = Path(__file__).resolve().parent / "data"

DECLARATIONS = """
(declare-sort U 0)
(declare-const a U) (declare-const b U) (declare-const c U)
(declare-const p Bool) (declare-const q Bool) (declare-const r Bool) (declare-const s Bool) (declare-const t Bool)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-const u Real) (declare-const v Real)
(declare-fun f (Int) Int) (declare-fun g (U) U)
"""

# Unsatisfiable inputs whose clause log has an input clause without a disjunct that an asserted
# unit refutes. Today each ends with that clause as an obligation of the normalizer (`o`), two
# of them for "a unit left of a clause".
UNIT_SIMPLIFIED = {
    # Boolean units
    "a positive unit": ["p", "(or (not p) q r)", "(not q)", "(not r)"],
    "a negative unit": ["(not s)", "(or s q r)", "(not q)", "(not r)"],
    "two units": ["s", "p", "(or (not s) (not p) (and q r) t)", "(not t)", "(not r)"],
    "a unit left of a clause": ["s", "(or (not s) p)", "(or (not p) (and q r) t)", "(not t)", "(not r)"],
    "a clause used later": ["s", "(or (not s) p q r)", "(or (not p) t)", "(not q)", "(not r)", "(not t)"],
    "under an implication": ["s", "(=> s (or (and q r) t))", "(not t)", "(not r)"],
    "a conjunction beside the unit": ["s", "(or (not s) (and p q) t)", "(not t)", "(not q)"],
    # the unit removes a disjunct and the members of the conjunction beside it are logged
    "members of a conjunction": ["(or p (and q r))", "(not p)", "(not r)"],
    # arithmetic atoms as the unit, with a Boolean unit and with an equality
    "an Int equality": ["(= x 1)", "(or (not (= x 1)) (= y 1) (= z 3))", "(not (= y 1))", "(not (= z 3))"],
    "a Real equality": ["(= u 1.5)", "(or (not (= u 1.5)) (= v 1.0) p)", "(not (= v 1.0))", "(not p)"],
    "a Boolean unit before Int equalities": ["s", "(or (not s) (= y 1) (= y 2))", "(not (= y 1))",
                                             "(not (= y 2))"],
    # applications and a sort
    "an application": ["(= (f x) 1)", "(or (not (= (f x) 1)) (and (= y 1) (= y 2)) (= z 3))", "(not (= z 3))"],
    "applications in every disjunct": ["(= (f x) 1)", "(or (not (= (f x) 1)) (= (f y) 2) (= (f z) 3))",
                                       "(not (= (f y) 2))", "(not (= (f z) 3))"],
    "a disequality over a sort": ["(not (= (g a) a))", "(or (= (g a) a) (= (g b) b) (= (g c) c))",
                                  "(not (= (g b) b))", "(not (= (g c) c))"],
    "equalities over a sort beside the unit": ["s", "(or (not s) (and (= a b) (= b c) (not (= a c))) t)",
                                               "(not t)"],
}

# The same, with two asserted disequalities over one term among the facts. Today the normalizer
# writes a Farkas step for each dropped disjunct that sums the two disequalities as equalities,
# and z3check fails it ("failed 6" or "failed 7"); there is no obligation.
DISEQUALITY_FACTS = {
    "an Int equality": ["(= x 1)", "(or (not (= x 1)) (= y 1) (= y 2))", "(not (= y 1))", "(not (= y 2))"],
    "an Int bound": ["(> x 0)", "(or (<= x 0) (= y 1) (= y 2))", "(not (= y 1))", "(not (= y 2))"],
    "a Real equality": ["(= u 1.5)", "(or (not (= u 1.5)) (= v 1.0) (= v 2.0))", "(not (= v 1.0))",
                        "(not (= v 2.0))"],
    "a Real bound": ["(> u 0.0)", "(or (<= u 0.0) (= v 1.0) (= v 2.5))", "(not (= v 1.0))", "(not (= v 2.5))"],
}

# The Boolean unit of an input above that the test below takes away, from the input and from
# the log: without it the input is satisfiable and the clause it removed a disjunct from is
# not a consequence.
UNITS = {"a positive unit": "p", "two units": "s", "a clause used later": "s", "under an implication": "s",
         "a conjunction beside the unit": "s", "a Boolean unit before Int equalities": "s",
         "equalities over a sort beside the unit": "s"}

# Inputs for a log that lacks a disjunct which no unit refutes by itself and a sum of the
# asserted bounds does (x >= 5 against x <= 0), beside two asserted disequalities over one
# term. Z3's sat.smt core leaves out only what a unit makes false, so the test edits Z3's log.
REFUTED_BY_A_SUM = {
    "an Int bound": (["(>= x 5)", "(or (<= x 0) (= y 1) (= y 2))", "(not (= y 1))", "(not (= y 2))"], "(<= x 0)"),
    "a Real bound": (["(>= u 1.0)", "(or (<= u 0.0) (= v 1.0) (= v 2.0))", "(not (= v 1.0))", "(not (= v 2.0))"],
                     "(<= u 0.0)"),
}

# Inputs of the review's fuzz (Z3's own log, nothing edited) that were certified before the fix
# and not with `unit_resolved_assumption` alone: the step justifies an input clause, and a
# Tseitin lemma that Z3 logged without a literal a unit refutes (the first and the last input),
# or an input clause that Z3 also rewrote (the second), no longer finds the clauses that the
# case search for that input clause had left in the certificate.
RESTED_ON_THE_SEARCH = {
    "a Tseitin lemma of a conjunction": [
        "q", "(or (< v u) (= 1 x))", "(not (> u v))", "(or (= a b) (< v u) (= b a))",
        "(or (<= x 0) (> u v) (= a b) (and q (not (= b a)) (= 1 x)))", "(not (< v u))", "(not q)"],
    "an input clause that Z3 rewrote": [
        "p", "(or (not (not (> x 0))) p)", "(or (not (<= x 0)) (not (not (not p))))",
        "(or (=> (not (<= x 0)) (xor (<= v 0.0) (not (< v u)))) (not (not (not p))) (not (>= 0.0 v)))",
        "(<= v 0.0)", "(or (=> (not p) (not (<= x 0))) (not (not (not p))) (<= v 0.0) (not (= 1 (f x))))",
        "(not (> x 0))", "(not (= 1 (f x)))"],
    "a Tseitin lemma under two conjunctions": [
        "(not t)", "(and (or (and (not (= (g a) a)) (not t)) (not (= x 1))) (and (not (= a (g a))) (= 1 x)))",
        "(= x 1)", "(not (= a b))", "(= (- z x) 1)", "(or (= a (g a)) t)",
        "(and (or (not r) (and (not (= (g a) a)) (not t))) (= (- z x) 1))"],
}

# Inputs for a log that lacks two disjuncts of an input disjunction: one that a sum of the
# asserted bounds refutes (`refute` emits its steps) and a Boolean one that no sum refutes, so
# that `drop_disjuncts` gives up after steps were emitted. The test edits Z3's log.
PARTLY_REFUTED = {
    "an Int bound": ["(>= x 5)", "(or (<= x 0) q (= y 1) (= y 2))", "(not (= y 1))", "(not (= y 2))", "(not q)"],
    "a Real bound": ["(>= u 1.0)", "(or (<= u 0.0) (= v 1.0) t (= v 2.0))", "(not (= v 1.0))", "(not (= v 2.0))",
                     "(not t)"],
}

# QF_UF QG-classification qg5 files of the SMT-LIB sample (copied to data/ in earlier
# iterations). Measured 2026-12-22: Z3's log and its trimming 0.6 and 2.9 s, the normalizer 1.0
# and 2.6 s, z3check 0.03 and 0.08 s; 5 obligations each and no other defect.
SAMPLE_FILES = ("QF_UF_QG_gensys_icl1228.smt2", "QF_UF_QG_gensys_icl1079.smt2")


def source_of(assertions):
    return DECLARATIONS + "".join("(assert %s)\n" % assertion for assertion in assertions) + "(check-sat)\n"


def _text(expr):
    return expr if isinstance(expr, str) else "(" + " ".join(_text(item) for item in expr) + ")"


def restated_clauses(source, log):
    """The input clauses of a clause log (`assume` entries, as SMT-LIB formulas) that no single
    assertion of the source implies: the ones Z3 simplified with something else it knew."""
    entries = proof_clause_log._sexpressions(log)
    definitions = {entry[1]: entry[3] for entry in entries if entry[0] == "define-const"}

    def expand(expr):
        if isinstance(expr, str):
            return expand(definitions[expr]) if expr in definitions else expr
        return [expand(item) for item in expr]

    context = z3.Context()
    assertions = z3.parse_smt2_string(source, ctx=context)
    declarations = lean_proof_checker._declarations_of(source)
    restated = []
    for entry in entries:
        if entry[0] != "assume" or len(entry) == 1:
            continue
        literals = [_text(expand(literal)) for literal in entry[1:]]
        clause = literals[0] if len(literals) == 1 else "(or %s)" % " ".join(literals)
        negation = z3.parse_smt2_string("%s(assert (not %s))" % (declarations, clause), ctx=context)
        for assertion in assertions:
            solver = z3.Solver(ctx=context)
            solver.add(assertion, *negation)
            if solver.check() == z3.unsat:
                break
        else:
            restated.append(clause)
    return restated


def answer(source):
    solver = z3.Solver(ctx=z3.Context())
    solver.from_string(source)
    return str(solver.check())


class SimplifiedInputClauseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def assert_certified(self, table):
        for name, assertions in table.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                result = verified(source, clause_log(source))
                self.assertTrue(
                    result["accepted"],
                    "the verified route does not certify %s: %s" % (" ".join(assertions), result["detail"]))

    def test_a_clause_without_the_disjuncts_that_asserted_units_refute_is_checked(self):
        """Z3 logs an input clause without the disjuncts that units asserted before it refute (a
        Boolean unit, an equality, a disequality over a sort, a conjunct, a unit that is itself
        what is left of a clause). The normalizer justifies every step with no obligation, and
        z3check derives the empty clause from its certificate. Today each of the 15 inputs ends
        with `o`, "input clause not structurally implied"."""
        self.assert_certified(UNIT_SIMPLIFIED)

    def test_disequalities_among_the_asserted_facts_are_not_summed_as_equalities(self):
        """The same with the asserted facts y != 1 and y != 2 beside the unit. Today the
        normalizer refutes the dropped disjunct by a Farkas sum that takes the two disequalities
        for equalities (1 = 0), and z3check fails the step: "steps checked 10, failed 6"."""
        self.assert_certified(DISEQUALITY_FACTS)

    @lean_test_support.slow("two QF_UF quasigroup files through Z3's clause log, its trimming, the normalizer "
                            "and z3check: about 8 s, no Lean")
    def test_the_quasigroup_files_with_a_dropped_diagonal_certify(self):
        """qg5/gensys_icl1228 and gensys_icl1079 of the SMT-LIB sample: the normalizer justifies
        every step of the trimmed log and leaves no obligation, and z3check checks every step.
        Today five input clauses of each are obligations: disjunctions over the quasigroup
        table without the diagonal members that an asserted disequality refutes."""
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
        import z3cert
        for name in SAMPLE_FILES:
            with self.subTest(file=name):
                source = (DATA / name).read_text(encoding="utf-8")
                certificate, stats, done = z3cert.certificate(source, trimmed_log(source))
                self.assertTrue(done and not stats.get("x"), "the normalizer does not justify %s: %s" % (name, stats))
                self.assertEqual(stats.get("o", 0), 0,
                                 "input clauses of %s are left as obligations: %s" % (name, stats))
                derived, failed, obligations, summary = z3check(certificate)
                self.assertTrue(derived and failed == 0 and obligations == 0, "%s: %s" % (name, summary))

    # ------------------------------------------------------------ hold before and after

    def test_every_input_has_a_clause_that_no_single_assertion_implies(self):
        """The tables are about the gap: each input is unsatisfiable, and Z3's log of it has an
        input clause that follows from the assertions together and from none of them alone."""
        inputs = dict(UNIT_SIMPLIFIED)
        inputs.update(("%s, with disequalities" % name, assertions) for name, assertions in DISEQUALITY_FACTS.items())
        for name, assertions in inputs.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                self.assertEqual(answer(source), "unsat")
                self.assertTrue(restated_clauses(source, clause_log(source)),
                                "every input clause of the log is implied by one assertion")

    def test_a_clause_is_not_justified_from_a_unit_that_is_not_asserted(self):
        """The input without its unit is satisfiable; with the log of the whole input, less the
        line that assumes the unit, the clause Z3 simplified is no consequence of the assertions.
        The route must not certify it, whatever the normalizer tries."""
        for name, unit in UNITS.items():
            with self.subTest(input=name):
                assertions = UNIT_SIMPLIFIED[name]
                self.assertIn(unit, assertions)
                log = clause_log(source_of(assertions))
                line = "(assume %s)\n" % unit
                self.assertEqual(log.count(line), 1, log)
                source = source_of([assertion for assertion in assertions if assertion != unit])
                self.assertEqual(answer(source), "sat")
                result = verified(source, log.replace(line, ""))
                self.assertFalse(result["accepted"], "a satisfiable input is certified: %s" % result["detail"])

    # ------------------------------------------------------------ added with the fix

    def test_a_unit_that_the_log_does_not_assume_is_taken_from_its_assertion(self):
        """The log of the whole input less the line that assumes the unit, with the input as it
        is: a trimmed log need not keep the unit, and a step that the Lean Proof Checker cuts out comes
        without the clauses before it. The unit is an assertion, so the normalizer assumes it
        (an `a` step) and the input is certified. (The test above takes the unit away from the
        input too, and nothing certifies that.)"""
        for name, unit in UNITS.items():
            with self.subTest(input=name):
                assertions = UNIT_SIMPLIFIED[name]
                source = source_of(assertions)
                log = clause_log(source)
                line = "(assume %s)\n" % unit
                self.assertEqual(log.count(line), 1, log)
                result = verified(source, log.replace(line, ""))
                self.assertTrue(result["accepted"],
                                "the verified route does not certify %s without the unit's line in the log: %s"
                                % (" ".join(assertions), result["detail"]))

    def test_a_disjunct_that_a_sum_of_bounds_refutes_is_dropped_beside_disequalities(self):
        """A clause logged without a disjunct that no unit refutes by its key and a Farkas sum
        of the asserted bounds does: `refute` writes that sum as an `f` step. With y != 1 and
        y != 2 among the asserted facts it used to hand them to the sum as equalities and
        write a step that z3check fails. Without the bound the input is satisfiable and is
        not certified."""
        for name, (assertions, dropped) in REFUTED_BY_A_SUM.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                log = clause_log(source)
                clause = re.search(r"(?m)^\(assume (\$\d+) (\$\d+ \$\d+)\)$", log)
                self.assertIsNotNone(clause, log)
                self.assertIn("(define-const %s Bool %s)" % (clause.group(1), dropped), log)
                edited = log.replace(clause.group(0), "(assume %s)" % clause.group(2))
                result = verified(source, edited)
                self.assertTrue(result["accepted"], "%s: %s" % (" ".join(assertions), result["detail"]))
                self.assertRegex(result["certificate"], r"(?m)^f \d+ ", "no Farkas step refutes the disjunct")
                weaker = source_of(assertions[1:])
                self.assertEqual(answer(weaker), "sat")
                result = verified(weaker, edited)
                self.assertFalse(result["accepted"], "a satisfiable input is certified: %s" % result["detail"])

    def test_a_farkas_sum_gives_a_disequality_no_multiplier(self):
        """`farkas` on premises with disequalities: y != 1 and y != 2 do not sum to 1 = 0 (as
        the equalities y = 1 and y = 2 do), and a contradiction of the bounds beside them is
        found with multiplier 0 on each disequality."""
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
        import z3cert
        x, y = 2, 4
        apart = [("eq", (((y, 1),), -1), False), ("eq", (((y, 1),), -2), False)]
        equal = [("eq", (((y, 1),), -1), True), ("eq", (((y, 1),), -2), True)]
        bounds = [("le", (((x, 1),), 1)), ("le", (((x, -1),), 0))]  # x + 1 <= 0 and -x <= 0
        self.assertIsNotNone(z3cert.farkas(equal))
        self.assertIsNone(z3cert.farkas(apart))
        self.assertIsNone(z3cert.farkas(apart + bounds[:1]))
        answer = z3cert.farkas([apart[0]] + bounds + [apart[1]])
        self.assertIsNotNone(answer)
        self.assertEqual((answer[0], answer[3]), (0, 0), answer)
        self.assertTrue(answer[1] > 0 and answer[1] == answer[2], answer)

    # ------------------------------------------------------------ added after the review

    def test_a_step_that_rested_on_the_case_search_of_an_input_clause_is_still_justified(self):
        """Inputs that were certified before `unit_resolved_assumption` and are not with it
        alone: a later step followed from clauses that the case search for an input clause
        left in the certificate, and the new step, which takes that clause over, leaves none.
        `certificate` normalizes such a log once more without the step, so the input is
        certified as it was. The step is used on each input (the table stays about this)."""
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
        import z3cert
        for name, assertions in RESTED_ON_THE_SEARCH.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                log = clause_log(source)
                result = verified(source, log)
                self.assertTrue(result["accepted"],
                                "the verified route does not certify %s: %s" % (" ".join(assertions), result["detail"]))
                self.assertGreater(z3cert.normalized(source, log, True)[3], 0,
                                   "no input clause of the log is justified by putting literals back")

    def test_a_failed_refutation_of_left_out_disjuncts_takes_back_its_occurrences(self):
        """`drop_disjuncts` refutes the left-out members of an input disjunction one after the
        other and gives up at the first that `refute` cannot. The steps emitted for the
        members before it are taken back, and so are their entries in the occurrence lists:
        left there, an id names no clause (KeyError in a later unit propagation over all
        clauses) or a later clause that lacks the literal. Here the log lacks x <= 0, which
        x >= 5 refutes by a sum, and q, which no sum refutes."""
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
        import z3cert
        emit, drop_disjuncts = z3cert.Normalizer.emit, z3cert.Normalizer.drop_disjuncts
        emitted, given_up = [0], []

        def counted(self, *args, **kwargs):
            emitted[0] += 1
            return emit(self, *args, **kwargs)

        def state(self):
            return (len(self.out), self.next_id, sorted(self.clauses),
                    {literal: list(ids) for literal, ids in self.occurrences.items() if ids})

        def checked(self, *args):
            before, count = state(self), emitted[0]
            cid = drop_disjuncts(self, *args)
            if cid is None:
                given_up.append((emitted[0] - count, state(self) == before))
            return cid

        for name, assertions in PARTLY_REFUTED.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                log = clause_log(source)
                clause = re.search(r"(?m)^\(assume (\S+) (\S+) (\S+) (\S+)\)$", log)
                self.assertIsNotNone(clause, log)
                definitions = dict(re.findall(r"\(define-const (\S+) Bool (.*)\)", log))
                kept = [literal for literal in clause.groups() if definitions.get(literal, literal).startswith("(= ")]
                self.assertEqual(len(kept), 2, log)
                del given_up[:]
                with mock.patch.object(z3cert.Normalizer, "emit", counted), \
                        mock.patch.object(z3cert.Normalizer, "drop_disjuncts", checked):
                    z3cert.certificate(source, log.replace(clause.group(0), "(assume %s)" % " ".join(kept)))
                self.assertTrue(any(steps for steps, _ in given_up),
                                "no attempt gave up after emitting steps: %s" % given_up)
                self.assertTrue(all(restored for _, restored in given_up),
                                "a failed attempt left steps, clauses or occurrences behind: %s" % given_up)


if __name__ == "__main__":
    unittest.main()
