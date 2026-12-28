"""The verified checker z3check on input clauses over an application whose argument is spelled
another way: by Z3's clause log, or by the input itself in another assertion.

Direct tests of the verified route (lean/checker/z3cert.py, which is not trusted, then the
executable z3check built from lean/Z3Checker) on whole inputs, next to the per-step tests of the
Lean Arena (test_proof_to_lean_arena.py: `log assume`, the tests respelled-argument,
argument-spelled-two-ways and respelled-real-argument).

What Z3 does. It rewrites the terms of the input before its sat.smt core sees them: a sum is
ordered, a difference becomes a sum with a product by -1, numerals are added up. The clause log
has the rewritten terms:

    (assert (= x (+ y 1)))                      (assume (= x (+ 1 y)))
    (assert (not (= (f x) (f (+ y 1)))))        (assume (not (= (f x) (f (+ 1 y)))))

For the checker a linear term is its linear form, so (+ y 1) and (+ 1 y) are one thing wherever
they are compared, added or bounded, and the first clause is the first assertion by its key. An
application is a node of the graph, known by its function and its argument nodes: (f (+ y 1))
and (f (+ 1 y)) are two nodes, two opaque terms of the linear forms, and the second clause has
another key than the second assertion.

What the route does with it today (measured 2026-12-27 on 2faa93fae):

- The normalizer finds no assertion that implies the clause by its keys, and none of its case
  searches relates the two applications (the search with linear lemmas has no equality between
  them). The clause is left as an obligation (`o`, "input clause not structurally implied") and
  the input is not certified: LOG_RESPELLED below, 11 of 11. The scripts route accepts each
  such step (Lean Arena, `log assume`), so this is a gap of the verified route alone.
- The same when the input itself spells one application in two ways, (f (- x y)) in one
  assertion and (f (+ (- y) x)) in another: the two are two nodes of the input, and nothing in
  the certificate says that they are equal. INPUT_RESPELLED, 11 of 11.
- Ten files of the SMT-LIB sample stop there and nowhere else: QF_UFLIA wisas xs_5_5, xs_6_11,
  xs_8_18 and mathsat/Wisa xs-05-11, xs-05-12, xs-07-10, xs-08-15, xs-08-20, xs-10-18,
  xs-11-18. Every other step of their certificates checks (17 to 2,484 steps); one input clause
  each is an obligation, (= arg1 (+ arg0 (* 4 (s_count A)) (* 4 (x_count A)))) with A = (+ (- 2)
  fmt1 (* (- 1) fmt0)) where the input has (- (- fmt1 2) fmt0). Three of them are in data/.

What a certificate of such an input needs is there already. The congruence step `c` proves (=
(f A) (f B)) with no premise when A and B have one linear form (pinned in
test_proof_to_lean_checker_congruence.py, "x + 1 and 1 + x are one linear form: no premise"),
and a log term may be read as a node that the input has: `quotient_argument` does so for the
argument of a quotient, (mod (+ 1 x) 2) of the log being (mod (+ x 1) 2) of the input. So the
fix belongs in the normalizer and the checker needs nothing new.

`RespelledArgumentTests` holds the pins (the three tests that fail today) and tests that hold
before and after:

- the tables stay about this: Z3's log of each input of LOG_RESPELLED has an application that
  the input does not spell, and each input of INPUT_RESPELLED has two spellings of one
  application that Z3 proves equal;
- the input is read as it is spelled: two spellings of one application in the input are two
  application nodes of the graph that `from_z3` builds. The assertions of a certificate are
  what the theorem is about; making one node of the two while reading the input would move the
  comparison of linear forms into the reading, which nothing checks;
- applications with other arguments stay apart: a satisfiable input, run with the log of an
  unsatisfiable one that differs from it in one argument (another constant, another multiple,
  the arguments in other places, another function), is not certified.

Since iteration 188 the normalizer reads an application of the log as the first application of
that function whose arguments have the same linear forms (`Normalizer.representative`), and
where an input clause would become an obligation it makes the applications that an assertion
spells another way equal to the first by congruence steps and searches with those
(`respelled_assumption`). Added with that: more inputs with several spellings, a formula
argument compared by its key (and a Bool `ite` argument, which is not), and a search that fails
and leaves no step behind.

The reading is not right for every log (found in the review of that change). Z3 keeps some
spellings apart: a sum of variables in another order, (f (+ x y)) and (f (+ y x)), and (mod x 3)
against (+ x (* (- 3) (div x 3))). Its log then has both applications and relates them by lemmas
of its own (`comm` and `cc` hints, the definition of mod), from which the normalizer wrote the
congruence steps before there was a reading. Read as one node, such a lemma is (= A A), and a
later congruence, array or input-clause step over the input's other spelling was not justified:
inputs that certified before the reading did not with it (KEPT_APART below, 7 of 7). So
`z3cert.certificate` runs the normalizer once more without the reading when a run that read an
application as another node is not justified, and takes the certificate with every step
justified. KEPT_APART is certified, with the certificate it had before; a log in which nothing
was read as another node is not run again.
"""

import re
import sys
import unittest
from pathlib import Path
from unittest import mock

import z3

import lean_arena
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_cut import reference
from test_proof_to_lean_checker_farkas_cost import trimmed_log, z3check

DATA = Path(__file__).resolve().parent / "data"

DECLARATIONS = """
(declare-sort U 0)
(declare-const a U) (declare-const b U)
(declare-const p Bool)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-const u Real) (declare-const v Real) (declare-const m Real)
(declare-fun f (Int) Int) (declare-fun f2 (Int) Int) (declare-fun h (Int Int) Int)
(declare-fun fr (Real) Real) (declare-fun e (Int) U)
(declare-const M (Array Int Int)) (declare-const N (Array Int Int))
"""
# The functions of the declarations, and the two of arrays: an application is a term with one of
# these heads.
FUNCTIONS = ("f", "f2", "h", "fr", "e", "select", "store")

# Unsatisfiable inputs in which each application is spelled one way, and Z3's clause log spells
# its argument another way. Today each ends with one to three input clauses as obligations of
# the normalizer (`o`).
LOG_RESPELLED = {
    "a sum in another order": ["(= x (+ y 1))", "(not (= (f x) (f (+ y 1))))"],
    "the argument on both sides": ["(= x y)", "(not (= (f (+ x 1)) (f (+ y 1))))"],
    "a difference, in a clause of two": ["(or (= z (h (- x y) (+ y 2))) (= z (+ 1 (h (- x y) (+ y 2)))))",
                                         "(> z (+ 1 (h (- x y) (+ y 2))))"],
    "a difference of reals": ["(or (= m (fr (- u v))) (= m (+ 1.5 (fr (- u v)))))", "(> m (+ 2.0 (fr (- u v))))"],
    "an application of an application": ["(or (= z (f (f (- x y)))) (= z (+ 1 (f (f (- x y))))))",
                                         "(> z (+ 1 (f (f (- x y)))))"],
    "a value of a sort": ["(= (e (- x y)) a)", "(= (e (- x y)) b)", "(distinct a b)"],
    "the index of a store": ["(= N (store M (- x y) 1))", "(> (select N (- x y)) 1)"],
    "the value of a store": ["(= N (store M x (- y z)))", "(> (select N x) (- y z))"],
    # with what Z3 does to a clause beside the rewriting: a disjunct that an asserted unit
    # refutes is left out (test_proof_to_lean_checker_simplified_input_clauses.py), and the
    # members of an ite and of an equivalence are logged as clauses of their own
    "under a unit that removes a disjunct": ["p", "(or (not p) (= z (f (- x y))) (= z (+ 1 (f (- x y)))))",
                                             "(> z (+ 1 (f (- x y))))"],
    "under an ite": ["(ite p (= z (f (- x y))) (= z (+ 1 (f (- x y)))))", "(> z (+ 1 (f (- x y))))"],
    "under an equivalence": ["(= p (= z (f (- x y))))", "p", "(> z (f (- x y)))"],
}

# Unsatisfiable inputs that spell one application in two ways themselves (the log may add more
# ways). The two are two nodes of the input, equal by a congruence step with no premise. Today
# each ends with one or two input clauses as obligations.
INPUT_RESPELLED = {
    "a difference and a sum": ["(>= z (+ 1 (f (- x y))))", "(<= z (f (+ (- y) x)))"],
    "an equality and a bound": ["(= z (+ (f (- x y)) 1))", "(> z (+ 1 (f (+ (- y) x))))"],
    "a term counted twice": ["(= z (f (+ x (* 2 y) (- y))))", "(> z (f (+ x y)))"],
    "in a clause of two": ["(or p (= z (f (- (+ x 2) y))))", "(not p)", "(> z (f (+ x 2 (* (- 1) y))))"],
    "scaled applications": ["(or p (= z (* 4 (f (- (- x y) 2)))))", "(not p)", "(> z (* 4 (f (+ x (- y) (- 2)))))"],
    "a product multiplied out": ["(>= z (+ 1 (f (* 2 (+ x 1)))))", "(<= z (f (+ 2 (* 2 x))))"],
    "a sum of numerals": ["(>= z (+ 1 (f (+ 1 2))))", "(<= z (f 3))"],
    "a term that cancels": ["(>= z (+ 1 (f (- (+ x y) y))))", "(<= z (f x))"],
    "the index of a select": ["(>= z (+ 1 (select M (- x y))))", "(<= z (select M (+ (- y) x)))"],
    # the two spellings are inside the argument of another application: the equality of the
    # inner two is the premise of the congruence of the outer two
    "one inside the other": ["(>= z (+ 1 (f (+ 2 (f (- x y))))))", "(<= z (f (+ (f (+ (- y) x)) 2)))"],
    "a sum of two inside": ["(>= z (+ 1 (f (+ (f (- x y)) (f (- y x))))))",
                            "(<= z (f (+ (f (+ (- x) y)) (f (+ (- y) x)))))"],
}

# (a satisfiable input, an unsatisfiable one that differs from it in the argument of one
# application). The log of the second is run with the first: its clause over that application
# is no consequence of the first input.
APART = {
    "another constant": (["(= z (f (+ x 1)))", "(> z (f (+ x 2)))"], ["(= z (f (+ x 1)))", "(> z (f (+ 1 x)))"]),
    "another multiple": (["(= z (f (+ x x)))", "(> z (f (* 3 x)))"], ["(= z (f (+ x x)))", "(> z (f (* 2 x)))"]),
    "the arguments in other places": (["(= z (h (+ x 1) y))", "(> z (h y (+ 1 x)))"],
                                      ["(= z (h (+ x 1) y))", "(> z (h (+ 1 x) y))"]),
    "another function": (["(= z (f (+ x 1)))", "(> z (f2 (+ 1 x)))"], ["(= z (f (+ x 1)))", "(> z (f (+ 1 x)))"]),
    "inside an application": (["(= z (f (f (+ x 1))))", "(> z (f (f (+ 2 x))))"],
                              ["(= z (f (f (+ x 1))))", "(> z (f (f (+ 1 x))))"]),
    "another index": (["(= z (select M (- x y)))", "(> z (select M (- y x)))"],
                      ["(= z (select M (- x y)))", "(> z (select M (+ (- y) x)))"]),
}

# Added with the fix (iteration 188): more unsatisfiable inputs that spell one application in
# several ways, for what the fix does beyond the tables above.
MORE_SPELLINGS = {
    # each later spelling is equal to the first by a congruence step of its own
    "three spellings in three assertions": ["(>= z (+ 1 (f (- x y))))", "(or p (<= z (f (+ (- y) x))))",
                                            "(or (not p) (<= z (f (+ x (- y)))))"],
    "two applications respelled in one assertion": ["(>= z (+ 1 (f (- x y)) (f2 (+ x 1))))",
                                                    "(<= z (+ (f (+ (- y) x)) (f2 (+ 1 x))))"],
    "both spellings in one assertion": ["(> (f (- x y)) (f (+ (- y) x)))"],
    "both spellings in each member of a clause": ["(or (> (f (- x y)) (f (+ (- y) x)))"
                                                  " (< (f (- x y)) (f (+ (- y) x))))"],
    # the forms of the two arguments have the denominators 2 and 8 as the checker adds them up
    "reals with other denominators": ["(>= m (+ 1.0 (fr (/ (+ u v) 2.0))))",
                                      "(<= m (fr (+ (* 0.5 u) (* 0.25 (* 2.0 v)))))"],
    # the equality of each pair is the premise of the congruence of the pair around it
    "four applications deep": ["(>= z (+ 1 (f (f (f (f (- x y)))))))", "(<= z (f (f (f (f (+ (- y) x))))))"],
}

# (a satisfiable input that spells one application in two ways, an unsatisfiable one that
# differs from it in a constant outside the applications). The log of the second is run with the
# first: its clause over the application is no consequence of the first input, with the two
# spellings equal or without.
SPELLED_TWICE_APART = {
    "a bound": (["(>= z (+ 1 (f (- x y))))", "(<= z (+ 2 (f (+ (- y) x))))"],
                ["(>= z (+ 1 (f (- x y))))", "(<= z (f (+ (- y) x)))"]),
    "one inside the other": (["(>= z (+ 1 (f (+ 2 (f (- x y))))))", "(<= z (+ 3 (f (+ (f (+ (- y) x)) 2))))"],
                             ["(>= z (+ 1 (f (+ 2 (f (- x y))))))", "(<= z (f (+ (f (+ (- y) x)) 2)))"]),
}

# Unsatisfiable inputs with two spellings of one application that Z3's log keeps apart: the
# log has both, and lemmas of Z3's own that relate them (the hints say `comm` and `cc` for a sum
# in another order; for mod against div, its definition). Each certified before the log's
# applications were read as the first of their spelling, by congruence steps written from those
# lemmas; with every application of the log read so, the lemma is (= A A) and a later step is
# not justified (measured 2026-12-27 on 14eee4fd2: "euf lemma not justified" for the first five,
# an obligation for the sixth, "array lemma not justified" for the last).
KEPT_DECLARATIONS = "(declare-const w Int) (declare-const q Bool)\n"
KEPT_APART = {
    "under another application": ["(= x w)", "(>= z (+ 1 (h x (f (+ x y)))))", "(<= z (h w (f (+ y x))))"],
    "under another application, first": ["(= x w)", "(>= z (+ 1 (h (f (+ x y)) x)))", "(<= z (h (f (+ y x)) w))"],
    "inside a sum": ["(= x w)", "(>= z (+ 1 (f (+ x (f (+ x y))))))", "(<= z (f (+ w (f (+ y x)))))"],
    "the index of a store": ["(= N (store M (f (+ x y)) 1))", "(> (select N (f (+ y x))) 1)"],
    "the index of a select": ["(= M N)", "(>= z (+ 1 (select M (f (+ x y)))))", "(<= z (select N (f (+ y x))))"],
    # the clause (= z (h ..)) of the log is over the first spelling and follows from the second
    # assertion only with the unit q of another one
    "under an equivalence with a unit": ["(> z (h (+ z x) y))", "q", "(= q (= z (h (+ x z) y)))"],
    "mod against div": ["(distinct (store M (f (mod x 3)) (f (mod x 3)))"
                        " (store M (f (+ (* (- 3) (div x 3)) x)) (f (mod x 3))))"],
}

# QF_UFLIA files of the SMT-LIB sample (z3test, regressions/smtlib-sample: wisas/xs_5_5,
# mathsat/Wisa/xs-05-11-2-5-3-2 and xs-11-18-3-3-4-1; 3,868, 3,628 and 6,505 bytes). Measured
# 2026-12-27: Z3's log and its trimming 0.03, 0.02 and 0.83 s (trimmed logs of 3,485, 3,686 and
# 464,733 bytes), the normalizer 0.09, 0.08 and 0.28 s, z3check 0.01 to 0.02 s; certificates of
# 17, 18 and 2,484 steps with one obligation each and no other defect.
SAMPLE_FILES = ("QF_UFLIA_wisas_xs_5_5.smt2", "QF_UFLIA_Wisa_xs-05-11-2-5-3-2.smt2",
                "QF_UFLIA_Wisa_xs-11-18-3-3-4-1.smt2")


def source_of(assertions):
    return DECLARATIONS + "".join("(assert %s)\n" % assertion for assertion in assertions) + "(check-sat)\n"


def answer(source):
    solver = z3.Solver(ctx=z3.Context())
    solver.from_string(source)
    return str(solver.check())


def _text(expr):
    return expr if isinstance(expr, str) else "(" + " ".join(_text(item) for item in expr) + ")"


def _applications(expr, found):
    """The applications of FUNCTIONS under an s-expression, as texts, added to `found`."""
    if isinstance(expr, list):
        if len(expr) > 1 and isinstance(expr[0], str) and expr[0] in FUNCTIONS:
            found.add(_text(expr))
        for item in expr:
            _applications(item, found)
    return found


def spelled_by_the_input(assertions):
    """The applications that the assertions spell, as texts."""
    found = set()
    for assertion in assertions:
        _applications(proof_clause_log._sexpressions(assertion)[0], found)
    return found


def spelled_by_the_log(log):
    """The applications that a clause log names, as texts with the log's names expanded."""
    entries = proof_clause_log._sexpressions(log)
    definitions = {entry[1]: entry[3] for entry in entries if entry[0] == "define-const" and entry[2] != "Proof"}

    def expand(expr):
        if isinstance(expr, str):
            return expand(definitions[expr]) if expr in definitions else expr
        return [expand(item) for item in expr]

    found = set()
    for body in definitions.values():
        _applications(expand(body), found)
    return found


def equal_spellings(assertions):
    """The pairs of different applications among those the assertions spell that Z3 proves
    equal with nothing assumed: two spellings of one application."""
    texts = sorted(spelled_by_the_input(assertions))
    pairs = []
    for i, first in enumerate(texts):
        for second in texts[i + 1:]:
            if first.split()[0] != second.split()[0]:
                continue
            if answer(DECLARATIONS + "(assert (not (= %s %s)))\n" % (first, second)) == "unsat":
                pairs.append((first, second))
    return pairs


def application_nodes(certificate):
    """The application nodes of a certificate (`n ID fi|fr F ARG.. ; NAME`), as their lines."""
    return re.findall(r"(?m)^n \d+ (?:fi|fr) .*$", certificate)


def kept_apart_by_the_log(log):
    """The pairs of different applications among those a clause log of an input over
    DECLARATIONS and KEPT_DECLARATIONS spells that Z3 proves equal with nothing assumed: two
    spellings of one application that the log keeps apart."""
    texts = sorted(spelled_by_the_log(log))
    pairs = []
    for i, first in enumerate(texts):
        for second in texts[i + 1:]:
            if first.split()[0] != second.split()[0]:
                continue
            if answer(DECLARATIONS + KEPT_DECLARATIONS + "(assert (not (= %s %s)))\n" % (first, second)) == "unsat":
                pairs.append((first, second))
    return pairs


def recorded_runs(z3cert, source, log):
    """`z3cert.certificate` on an input and a log: its result, and for each run of the
    normalizer that it made (unit_resolution, reading, whether every step was justified)."""
    runs, normalized = [], z3cert.normalized

    def recording(source, log_text, unit_resolution, reading=True):
        run = normalized(source, log_text, unit_resolution, reading)
        runs.append((unit_resolution, reading, bool(run[2]) and not run[1].get("x") and not run[1].get("o")))
        return run

    with mock.patch.object(z3cert, "normalized", recording):
        result = z3cert.certificate(source, log)
    return result, runs


class RespelledArgumentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()
        if str(lean_arena.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_arena.CHECKER_DIR))

    def certified(self, name, assertions):
        """The certificate of an input that the verified route certifies (the test fails when
        it does not): every step justified, no obligation, the empty clause derived by z3check
        and by the reference checker; the variables are constants of the input."""
        source = source_of(assertions)
        self.assertEqual(answer(source), "unsat", name)
        result = verified(source, clause_log(source))
        self.assertTrue(result["accepted"],
                        "the verified route does not certify %s: %s" % (" ".join(assertions), result["detail"]))
        certificate = result["certificate"]
        self.assertTrue(reference(certificate), "refcheck.py does not accept the certificate of %s" % name)
        self.assertEqual(len(re.findall(r"(?m)^A \d+$", certificate)),
                         len(assertions) + len(re.findall(r"(?m)^n \d+ arr ", certificate)),
                         "the certificate of %s asserts something else than the input's assertions" % name)
        self.assertEqual(set(re.findall(r"(?m)^([a-zA-Z]) \d+ ", certificate)) - set("nA") - set("acdfrstw"), set(),
                         "a step of another kind in the certificate of %s" % name)
        return certificate

    # ------------------------------------------------------------ the pins: fail today

    def test_a_clause_over_an_application_that_the_log_respells_is_checked(self):
        """The input spells each application one way and Z3's log another ((f (+ y 1)) against
        (f (+ 1 y)), (- x y) against (+ x (* (- 1) y))). The normalizer justifies every step
        with no obligation, and z3check derives the empty clause from its certificate. Today
        each of the 11 inputs ends with `o`, "input clause not structurally implied"."""
        for name, assertions in LOG_RESPELLED.items():
            with self.subTest(input=name):
                self.certified(name, assertions)

    def test_two_spellings_of_one_application_in_the_input_are_equal_by_congruence(self):
        """The input itself spells one application in two ways, in two assertions. Both stay
        nodes of the certificate (the assertions are read as they are spelled), their equality
        is a congruence step, which needs no premise for arguments with one linear form, and
        the route certifies the input. Today each of the 11 inputs ends with `o`."""
        for name, assertions in INPUT_RESPELLED.items():
            with self.subTest(input=name):
                certificate = self.certified(name, assertions)
                self.assertGreaterEqual(len(application_nodes(certificate)), len(spelled_by_the_input(assertions)),
                                        "an application of the input is no node of the certificate of %s" % name)
                self.assertRegex(certificate, r"(?m)^c \d+ ", "%s: certified without a congruence step" % name)

    def test_the_wisa_files_certify(self):
        """wisas/xs_5_5 and mathsat/Wisa/xs-05-11-2-5-3-2 and xs-11-18-3-3-4-1 of the SMT-LIB
        sample: the normalizer justifies every step of the trimmed log and leaves no obligation,
        and z3check checks every step. Today one input clause of each is an obligation: an
        equality over (s_count A) and (x_count A) with the argument A as Z3 rewrote it."""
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

    def test_the_log_spells_an_application_that_the_input_does_not(self):
        """LOG_RESPELLED stays about the gap: each input is unsatisfiable, spells no application
        in two ways, and Z3's log of it has an application that the input does not spell."""
        for name, assertions in LOG_RESPELLED.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                self.assertEqual(answer(source), "unsat")
                self.assertEqual(equal_spellings(assertions), [])
                self.assertTrue(spelled_by_the_log(clause_log(source)) - spelled_by_the_input(assertions),
                                "Z3's log spells every application as the input does")

    def test_the_input_spells_one_application_in_two_ways(self):
        """INPUT_RESPELLED stays about the gap: each input is unsatisfiable and has two
        applications, spelled differently, that Z3 proves equal with nothing assumed."""
        for name, assertions in INPUT_RESPELLED.items():
            with self.subTest(input=name):
                self.assertEqual(answer(source_of(assertions)), "unsat")
                self.assertTrue(equal_spellings(assertions), "no application is spelled in two ways")

    def test_two_spellings_in_the_input_are_two_nodes_of_its_graph(self):
        """The reading of the input is what a certificate's assertions say, and nothing checks
        it against the input: it stays a reading of the terms as they are spelled. Every
        application that an input of INPUT_RESPELLED spells is a node of its own in the graph
        that `from_z3` builds, so two spellings of one application are two nodes, and their
        equality is the checker's to accept (a congruence step), not the reader's to assume."""
        import proof_certificate
        import refcheck
        import z3cert
        for name, assertions in INPUT_RESPELLED.items():
            with self.subTest(input=name):
                commands, _, _ = proof_certificate.query_snapshot(source_of(assertions), None)
                graph, memo = z3cert.Graph(), {}
                stack = [z3cert.from_z3(graph, assertion, memo)
                         for assertion in z3.parse_smt2_string(commands, ctx=z3.Context())]
                under = set()  # the nodes under the assertions, as the certificate states them
                while stack:
                    node = stack.pop()
                    if node not in under:
                        under.add(node)
                        stack.extend(refcheck.children(*graph.nodes[node]))
                applications = [node for node in under if graph.nodes[node][0] in ("fi", "fr")]
                self.assertEqual(len(applications), len(spelled_by_the_input(assertions)),
                                 "the assertions as read have another number of applications than the input spells")

    def test_applications_with_other_arguments_stay_apart(self):
        """A satisfiable input with the clause log of an unsatisfiable one that differs from it
        in the argument of one application: the log's clause over that application does not
        follow from the input, and the route must not certify it, whatever the normalizer
        reads the log's application as."""
        for name, (satisfiable, unsatisfiable) in APART.items():
            with self.subTest(input=name):
                source = source_of(satisfiable)
                self.assertEqual(answer(source), "sat")
                other = source_of(unsatisfiable)
                self.assertEqual(answer(other), "unsat")
                result = verified(source, clause_log(other))
                self.assertFalse(result["accepted"], "a satisfiable input is certified: %s" % result["detail"])

    # ------------------------------------------------------------ added with the fix

    def test_more_spellings_certify(self):
        """More inputs that spell one application in several ways (MORE_SPELLINGS): three
        spellings, two applications in one assertion, both spellings in one assertion and in
        each member of a clause, arguments whose forms have other denominators, four
        applications deep. Each is certified with a congruence step, and every spelling stays a
        node."""
        for name, assertions in MORE_SPELLINGS.items():
            with self.subTest(input=name):
                self.assertTrue(equal_spellings(assertions), "no application is spelled in two ways")
                certificate = self.certified(name, assertions)
                self.assertGreaterEqual(len(application_nodes(certificate)), len(spelled_by_the_input(assertions)),
                                        "an application of the input is no node of the certificate of %s" % name)
                self.assertRegex(certificate, r"(?m)^c \d+ ", "%s: certified without a congruence step" % name)

    def test_a_formula_argument_is_compared_by_its_key(self):
        """A function with a Bool argument (declared here: the tables above have none). (= x y)
        and (= y x) have one key, and the congruence step takes two formula arguments with one
        key: the two spellings (k (= x y) (- x y)) and (k (= y x) (+ (- y) x)) are equal by one
        step. An `ite` has the full value of a branch, so matching its formula key is not enough.
        The guard-swap check still requires the same branch nodes, so this log's rewritten
        branch leaves an obligation, not a congruence step that z3check would refuse."""
        declarations = "(declare-const q Bool) (declare-const r Bool) (declare-fun k (Bool Int) Int)\n"
        source = declarations + source_of(["(>= z (+ 1 (k (= x y) (- x y))))", "(<= z (k (= y x) (+ (- y) x)))"])
        self.assertEqual(answer(source), "unsat")
        result = verified(source, clause_log(source))
        self.assertTrue(result["accepted"], result["detail"])
        self.assertTrue(reference(result["certificate"]))
        self.assertRegex(result["certificate"], r"(?m)^c \d+ ")
        source = declarations + source_of(["(>= z (+ 1 (k (ite p q r) (- x y))))",
                                           "(<= z (k (ite p q (not (not r))) (+ (- y) x)))"])
        self.assertEqual(answer(source), "unsat")
        result = verified(source, clause_log(source))
        self.assertFalse(result["accepted"])
        self.assertRegex(result["detail"], r"normalizer: empty clause derived, steps .*'o': 1")
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 1, summary)

    def test_a_search_that_fails_leaves_no_step(self):
        """A satisfiable input that spells one application in two ways, with the log of an
        unsatisfiable sibling (SPELLED_TWICE_APART): the congruence of the two spellings does
        not give the log's clause. The clause stays an obligation, the input is not certified,
        and the steps written for the search are taken back: no step of the certificate names
        an equality of two different applications."""
        for name, (satisfiable, unsatisfiable) in SPELLED_TWICE_APART.items():
            with self.subTest(input=name):
                source = source_of(satisfiable)
                self.assertEqual(answer(source), "sat")
                self.assertTrue(equal_spellings(satisfiable), "no application is spelled in two ways")
                other = source_of(unsatisfiable)
                self.assertEqual(answer(other), "unsat")
                result = verified(source, clause_log(other))
                self.assertFalse(result["accepted"], "a satisfiable input is certified: %s" % result["detail"])
                self.assertRegex(result["detail"], r"normalizer: empty clause derived, steps .*'o': 1")
                certificate = result["certificate"]
                applications = set(re.findall(r"(?m)^n (\d+) (?:fi|fr) ", certificate))
                equalities = {int(node) + 1 for node, a, b in re.findall(r"(?m)^n (\d+) = (\d+) (\d+)$", certificate)
                              if a != b and a in applications and b in applications}
                for line in re.findall(r"(?m)^[a-zA-Z] \d+ [^;\n]*", certificate):
                    if line[0] not in "nA":
                        # after the id, an `a`, `d` or `w` step names an assertion or a node
                        named = {abs(int(word)) for word in line.split()[3 if line[0] in "adw" else 2:]}
                        self.assertFalse(named & equalities, "a step of a search that failed is left: %s" % line)

    # ------------------------------------------------------------ added with the review's fix

    def test_the_log_keeps_two_spellings_apart(self):
        """KEPT_APART stays about what it is for: each input is unsatisfiable, and Z3's log of
        it has two applications, spelled differently, that Z3 proves equal with nothing
        assumed. (If Z3's rewriter comes to unify them, this says so, and the rows are then
        rows of LOG_RESPELLED or INPUT_RESPELLED.)"""
        for name, assertions in KEPT_APART.items():
            with self.subTest(input=name):
                source = KEPT_DECLARATIONS + source_of(assertions)
                self.assertEqual(answer(source), "unsat")
                self.assertTrue(kept_apart_by_the_log(clause_log(source)),
                                "Z3's log has one spelling of each application")

    def test_spellings_that_the_log_keeps_apart_certify(self):
        """Inputs that certified before the log's applications were read as the first of their
        spelling still do (KEPT_APART): the run with the reading is not justified, it read an
        application as another node, so the log is normalized without the reading, and that
        certificate, the one such an input had before, is what `certificate` returns. z3check
        and the reference checker accept it. With the reading alone each of the 7 was refused
        ("euf lemma not justified", "array lemma not justified", an obligation)."""
        import z3cert
        for name, assertions in KEPT_APART.items():
            with self.subTest(input=name):
                source = KEPT_DECLARATIONS + source_of(assertions)
                log = clause_log(source)
                result = verified(source, log)
                self.assertTrue(result["accepted"],
                                "the verified route does not certify %s: %s" % (" ".join(assertions), result["detail"]))
                self.assertTrue(reference(result["certificate"]),
                                "refcheck.py does not accept the certificate of %s" % name)
                (certificate, _, _), runs = recorded_runs(z3cert, source, log)
                self.assertEqual(runs, [(True, True, False), (True, False, True)],
                                 "%s: other runs than one with the reading, refused, and one without" % name)
                self.assertGreater(z3cert.normalized(source, log, True)[4], 0,
                                   "%s: no application of the log is read as another node" % name)
                self.assertEqual(certificate, z3cert.normalized(source, log, True, False)[0],
                                 "%s: not the certificate of a run without the reading" % name)

    def test_a_log_is_normalized_again_only_when_the_reading_was_used(self):
        """What the second run costs, and whom. An input that certifies with the reading is one
        run (LOG_RESPELLED, INPUT_RESPELLED). A log that is not justified and in which no
        application was read as another node is one run too: without the reading the
        normalizer would do the same again. A log that is not justified after an application
        was read as another node is run once more without the reading, and stays refused when
        that run is not justified either (a satisfiable input with the log of an unsatisfiable
        sibling)."""
        import z3cert
        for name, assertions in list(LOG_RESPELLED.items())[:3] + list(INPUT_RESPELLED.items())[:3]:
            with self.subTest(certified=name):
                source = source_of(assertions)
                (_, stats, done), runs = recorded_runs(z3cert, source, clause_log(source))
                self.assertEqual(runs, [(True, True, True)])
                self.assertTrue(done and not stats.get("x") and not stats.get("o"), stats)
        # the same function with the same argument, spelled as Z3 logs it: nothing to read
        source = source_of(["(= z (f x))", "(> z (f2 x))"])
        self.assertEqual(answer(source), "sat")
        other = source_of(["(= z (f x))", "(> z (f x))"])
        self.assertEqual(answer(other), "unsat")
        (_, stats, done), runs = recorded_runs(z3cert, source, clause_log(other))
        self.assertEqual(runs, [(True, True, False)], "a log with nothing read as another node is run again")
        self.assertTrue(stats.get("o") or stats.get("x") or not done, stats)
        for name, (satisfiable, unsatisfiable) in list(APART.items()) + list(SPELLED_TWICE_APART.items()):
            with self.subTest(refused=name):
                (_, stats, done), runs = recorded_runs(z3cert, source_of(satisfiable),
                                                       clause_log(source_of(unsatisfiable)))
                self.assertEqual(runs[0], (True, True, False))
                self.assertIn((True, False, False), runs, "no run without the reading")
                self.assertLessEqual(len(runs), 4)
                self.assertFalse(any(run[2] for run in runs), "a satisfiable input has a justified run")
                self.assertTrue(stats.get("o") or stats.get("x") or not done, stats)

    def test_a_wide_conjunction_is_searched_with_the_equalities_of_the_conjuncts_it_assumes(self):
        """Two assertions, each a conjunction of 80 conjuncts (wide: the case search assumes
        only the conjuncts connected to its clause); conjunct i of the first is over (f (- xi
        yi)), of the second over (f (+ (- yi) xi)). Each clause of the second assertion is
        searched with the equality of its own application alone: one clause given, not the 80
        of the whole assertion (with those, every search carried as many clauses as the
        assertion has conjuncts: 5.8 s against 4.1 s at 800 conjuncts, 26 s against 18 s at
        1,600; the base, which leaves every clause an obligation, 2.2 s and 9.8 s). The input
        is certified."""
        import z3cert
        count = 80
        declarations = "".join("(declare-const x%d Int) (declare-const y%d Int) (declare-const z%d Int)\n" % (i, i, i)
                               for i in range(count))
        first = ["(>= z%d (+ %d (f (- x%d y%d))))" % (i, 1 if i == count - 1 else 0, i, i) for i in range(count)]
        second = ["(<= z%d (f (+ (- y%d) x%d)))" % (i, i, i) for i in range(count)]
        source = declarations + source_of(["(and %s)" % " ".join(first), "(and %s)" % " ".join(second)])
        self.assertEqual(answer(source), "unsat")
        given, by_cases = [], z3cert.Normalizer.by_cases

        def recording(self, lits, *args, **kwargs):
            if "given" in kwargs:
                given.append(len(kwargs["given"]))
            return by_cases(self, lits, *args, **kwargs)

        with mock.patch.object(z3cert.Normalizer, "by_cases", recording):
            result = verified(source, clause_log(source))
        self.assertTrue(result["accepted"], result["detail"])
        self.assertTrue(reference(result["certificate"]))
        self.assertEqual(len(given), count, "another number of searches with given equalities than conjuncts")
        self.assertEqual(max(given), 1, "a search is given the equalities of conjuncts that it does not assume")
        self.assertEqual(len(re.findall(r"(?m)^c \d+ ", result["certificate"])), count + 1)

    def test_a_retry_can_trigger_the_fallback_without_respellings(self):
        import z3cert

        with mock.patch.object(z3cert, "normalized", side_effect=[
            ("first", {"o": 1}, True, 1, 0, 0),
            ("without units", {"x": 1}, False, 0, 1, 0),
            ("without respellings", {}, True, 0, 0, 0),
        ]) as run:
            self.assertEqual(z3cert.certificate("input", "log"), ("without respellings", {}, True))
        self.assertEqual(run.call_args_list, [
            mock.call("input", "log", True),
            mock.call("input", "log", False, True),
            mock.call("input", "log", True, False),
        ])


if __name__ == "__main__":
    unittest.main()
