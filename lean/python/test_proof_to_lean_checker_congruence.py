"""The verified checker z3check on refutations that need congruence: x = y gives f(x) = f(y).

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker, whose theorem check_sound is about the certificate's graph.
Since iteration 168 an application of an uninterpreted function is a node of that graph, valued
by an interpretation of its symbol at the values of its arguments, so congruence holds in the
semantics (`value_app` in Z3Checker/Proof/Node.lean). The checker has no step that uses it: an
application is a variable of its own in the linear forms, and nothing relates (f x) to (f y).
Z3's clause log justifies such a lemma with the hint euf and one `cc` term per congruence,

    (define-const $13 Proof (cc (= (f y) (f x))))
    (define-const $14 Proof (euf (not (= (f x) (f y))) (= x y) $13))
    (infer (not (= x y)) (= (f x) (f y)) $14)

and the normalizer writes it as an `x` step, "euf lemma not justified": the input is rejected.
On the SMT-LIB sample that is where six QF_UFLIA files stop (EufLaArithmetic medium12, hard5,
hard16, hard17 among them); the Lean Proof Checker shows it as `log euf cc / with applications` FAIL on
the verified route (test_proof_to_lean_proof_checker, data/proof_checker/rules/log-euf-cc).

What the tests assert, on whole inputs:
- the normalizer justifies every step without an obligation and z3check derives the empty clause
  from its certificate; lean/checker/refcheck.py, the reference checker, reads that certificate
  the same way;
- an application stays a node of the graph over its arguments: the variables of the certificate
  are the constants the input declares. Identifying (f x) and (f y) in the normalizer, or
  renaming them to variables, would move the congruence out of what the theorem covers;
- a certificate whose nodes are changed into a satisfiable problem is not accepted (another
  function symbol, arguments in other positions, a bound where the equality was, an
  application of another kind), and neither is a clause log that claims a congruence that does
  not hold. These pass before the fix for the wrong reason (nothing with a `cc` is accepted);
  they are here for the step the fix adds.

The inputs are over Int and Real arguments and values. Out of this module's reach, and not
asserted: functions with Boolean-valued results or uninterpreted sorts. Bool arguments
that are two nodes (`comm` terms, arguments with one truth value) are in
test_proof_to_lean_checker_bool_arguments; arguments that Z3 rewrites ((+ y 1) of the input is
(+ 1 y) in the log) in test_proof_to_lean_checker_respelled_arguments (iteration 188).
"""

import re
import sys
import unittest
from pathlib import Path

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, variables, verified
from test_proof_to_lean_checker_cut import asserted_nodes, reference, z3check

DECLARATIONS = """
(declare-const p Bool) (declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-const a Real) (declare-const b Real)
(declare-fun f (Int) Int) (declare-fun f2 (Int) Int) (declare-fun g (Int Int) Int)
(declare-fun h (Real) Real) (declare-fun k (Real Int) Real)
"""
CONSTANTS = {"p", "x", "y", "z", "a", "b"}

# One lemma, one congruence: each argument pair is one term twice or an equality the input asserts.
DIRECT = {
    "unary": ["(= x y)", "(not (= (f x) (f y)))"],
    "one argument of two": ["(= x y)", "(not (= (g x z) (g y z)))"],
    "both arguments": ["(= x y)", "(= y z)", "(not (= (g x y) (g y z)))"],
    "Real": ["(= a b)", "(not (= (h a) (h b)))"],
    "mixed sorts": ["(= a b)", "(= x y)", "(not (= (k a x) (k b y)))"],
    "numeral argument": ["(= y 0)", "(not (= (f y) (f 0)))"],
}

# The congruence is one part of the refutation: several `cc` terms in one lemma, argument
# equalities that follow from the lemma's literals by transitivity or from two bounds, a
# conclusion used by transitivity or by a linear-arithmetic lemma, several lemmas.
LONGER = {
    "nested": ["(= x y)", "(not (= (f (f x)) (f (f y))))"],
    "through another function": ["(= x y)", "(not (= (f (g x z)) (f (g y z))))"],
    "arguments equal by transitivity": ["(= x y)", "(= y z)", "(not (= (f x) (f z)))"],
    "conclusion used by transitivity": ["(= x y)", "(= (f x) z)", "(not (= (f y) z))"],
    "strict bound": ["(= x y)", "(< (f x) (f y))"],
    "arguments equal by two bounds": ["(<= x y)", "(>= x y)", "(< (f x) (f y))"],
    "two cases": ["(or (= x y) (= x z))", "(not (= (f x) (f y)))", "(not (= (f x) (f z)))"],
    "two lemmas": ["(= x y)", "(or (not (= (f x) (f y))) (not (= (g x x) (g y y))))"],
    "under a disjunction": ["(or (= x y) p)", "(or (= x y) (not p))", "(< (f y) (f x))"],
}

# A file of the SMT-LIB sample (z3test regressions/smtlib-sample, QF_UFLIA/mathsat/EufLaArithmetic/
# medium, 5,600 bytes): arithmetic modulo 12 over the functions Succ, Pred and Sum. Checked as
# lean/checker/z3log.py prepares it, on the trimmed clause log: 169 euf lemmas of 12 to 15
# literals and 8 or 10 `cc` terms each (congruences of Sum, Pred and Succ, 750, 412 and 169 of
# them, and one of `=` itself per lemma: (= (= x 12) (= z 12))); in none are all the argument
# equalities literals of the lemma. Also 113 unit propagations, 11 Farkas lemmas, 211 input clauses.
# Base (2026-12-18): clause log 0.03 s, trim 0.05 s, normalizer 0.3 s, 169 `x` steps.
BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_UFLIA_EufLaArithmetic_medium12.smt2"

# Clause logs written by hand for satisfiable inputs: PREMISE and LEFT != RIGHT are asserted, and
# the log derives LEFT = RIGHT from PREMISE by an euf lemma with (cc (= LEFT RIGHT)).
LOG = """
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(declare-fun f (Int) Int)
(declare-fun f2 (Int) Int)
(declare-fun g (Int Int) Int)
(define-const $1 Bool {premise})
(define-const $2 Int {left})
(define-const $3 Int {right})
(define-const $4 Bool (= $2 $3))
(define-const $5 Bool (not $4))
(assume $1)
(assume $5)
(declare-fun euf (Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $6 Proof (cc $4))
(define-const $7 Proof (euf $5 $1 $6))
(infer (not $1) $4 $7)
(declare-fun rup () Proof)
(infer $4 rup)
(infer rup)
"""
# The same log for a congruence that holds: the route accepts it, so the ones below are refused
# for what they claim, not for how they are written.
GENUINE = ("(= x y)", "(f x)", "(f y)")
# (premise, left, right, a model of premise and left != right)
FORGED = [
    ("(= x y)", "(f x)", "(f2 y)", "two functions: x = y = 0, f 0 = 0, f2 0 = 1"),
    ("(= x y)", "(g x z)", "(g z y)", "arguments in other positions: x = y = 0, z = 1, g 0 1 = 0, g 1 0 = 1"),
    ("(= x y)", "(g x z)", "(g y x)", "the second arguments differ: x = y = 0, z = 1, g 0 1 = 0, g 0 0 = 1"),
    ("(= x z)", "(f x)", "(f y)", "an equality of other terms: x = z = 0, y = 1, f 0 = 0, f 1 = 1"),
    ("(<= x y)", "(f x)", "(f y)", "a bound, not an equality: x = 0, y = 1, f 0 = 0, f 1 = 1"),
    ("(= (f x) (f y))", "x", "y", "congruence backwards: x = 0, y = 1, f constant"),
]


def source_of(assertions):
    return DECLARATIONS + "\n".join("(assert %s)" % assertion for assertion in assertions) + "\n(check-sat)\n"


def node_lines(certificate):
    """{node id: (kind, [argument texts], the text after ` ; ` or None)} of a certificate."""
    out = {}
    for match in re.finditer(r"(?m)^n (\d+) (\S+)(.*)$", certificate):
        rest, _, name = match.group(3).partition(" ; ")
        out[int(match.group(1))] = (match.group(2), rest.split(), name or None)
    return out


def variable(certificate, name):
    """The node of the variable `name`."""
    found = [node for node, (kind, args, _) in node_lines(certificate).items()
             if kind in ("iv", "rv", "bv") and args == [name]]
    assert len(found) == 1, "%d variable nodes named %s:\n%s" % (len(found), name, certificate)
    return found[0]


def application(certificate, arguments):
    """The application node of the assertions whose arguments are the nodes `arguments` (its line:
    n ID fi|fr F A..)."""
    wanted, asserted = [str(argument) for argument in arguments], asserted_nodes(certificate)
    found = [node for node, (kind, args, _) in node_lines(certificate).items()
             if kind in ("fi", "fr") and args[1:] == wanted and node in asserted]
    assert len(found) == 1, "%d applications to the nodes %s:\n%s" % (len(found), wanted, certificate)
    return found[0]


def with_node(certificate, node, change):
    """The certificate with the line of `node` rewritten: change(kind, args) -> (kind, args)."""
    kind, args, name = node_lines(certificate)[node]
    kind, args = change(kind, list(args))
    line = "n %d %s %s" % (node, kind, " ".join(args)) + (" ; " + name if name is not None else "")
    text, count = re.subn(r"(?m)^n %d .*$" % node, lambda _: line, certificate)
    assert count == 1
    return text


def other_function(certificate, node):
    """The application `node` as an application of a function number the certificate does not use."""
    numbers = [int(args[0]) for kind, args, _ in node_lines(certificate).values() if kind in ("fi", "fr")]
    return with_node(certificate, node, lambda kind, args: (kind, [str(max(numbers) + 1)] + args[1:]))


def bound_for_equality(certificate, left, right):
    """The equality of the variables left and right as the bound left <= right, wherever it is a
    node: (= left right) becomes (<= left right) and (= right left) becomes (>= right left). The
    assertions hold one of them; the normalizer may have added the other for a step of its own,
    and a step that read it as an equality now reads a bound."""
    pair = [str(variable(certificate, left)), str(variable(certificate, right))]
    found = [node for node, (kind, args, _) in node_lines(certificate).items()
             if kind == "=" and sorted(args) == sorted(pair)]
    assert found and set(found) & asserted_nodes(certificate), \
        "no asserted equality of %s and %s:\n%s" % (left, right, certificate)
    for node in found:
        certificate = with_node(certificate, node, lambda kind, args: ("<=" if args == pair else ">=", args))
    return certificate


# Certificates of satisfiable problems, made from the certificate of an input of DIRECT or LONGER
# by rewriting node lines: (input, what is changed, the change, a model of the changed problem).
# Only node lines change, so this does not depend on how the fix writes its steps. Each was
# checked against a prototype of the step with one check left out (iteration 173, scratch/sloppy.py).
CHANGED = [
    ("unary", "(f y) is an application of another function",
     lambda c: other_function(c, application(c, [variable(c, "y")])), "x = y = 0, f 0 = 0, f' 0 = 1"),
    ("unary", "(f y) is Real-valued, (f x) stays Int-valued",
     lambda c: with_node(c, application(c, [variable(c, "y")]), lambda kind, args: ("fr", args)),
     "x = y = 0 and the function's value at 0 is 1/2: (f x) is its integer part, 0"),
    ("unary", "x <= y is asserted, not x = y", lambda c: bound_for_equality(c, "x", "y"),
     "x = 0, y = 1, f 0 = 0, f 1 = 1"),
    ("one argument of two", "(g y z) is (g z y)",
     lambda c: with_node(c, application(c, [variable(c, "y"), variable(c, "z")]),
                         lambda kind, args: (kind, [args[0], args[2], args[1]])),
     "x = y = 0, z = 1, g 0 1 = 0, g 1 0 = 1"),
    ("Real", "a <= b is asserted, not a = b", lambda c: bound_for_equality(c, "a", "b"),
     "a = 0, b = 1, h 0 = 0, h 1 = 1"),
    ("nested", "the inner (f y) is an application of another function",
     lambda c: other_function(c, application(c, [variable(c, "y")])),
     "x = y = 0, f 0 = 0, f 1 = 1, f' 0 = 1: f (f x) = 0, f (f' y) = 1"),
    ("arguments equal by transitivity", "y <= z is asserted, not y = z", lambda c: bound_for_equality(c, "y", "z"),
     "x = y = 0, z = 1, f 0 = 0, f 1 = 1"),
]


class CheckerCongruenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, trim=False):
        """The certificate of an input whose clause log has a congruence and which the verified
        route accepts (on the trimmed clause log if trim)."""
        log = clause_log(source)
        if trim:
            log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log, 60, 4096))
        self.assertRegex(log, r"\(define-const \S+ Proof \(cc ", "the clause log has no congruence:\n" + log[:4000])
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s%s"
                        % (result["detail"], "\nclause log:\n" + log if len(log) < 4000 else ""))
        certificate = result["certificate"]
        self.assertTrue(reference(certificate), "refcheck.py does not accept the certificate z3check accepts")
        return certificate

    def certified_inputs(self, inputs):
        """{name: certificate} of the inputs that certify; a subtest fails for each one that does not."""
        certificates = {}
        for name, assertions in inputs.items():
            with self.subTest(name):
                certificate = self.certified(source_of(assertions))
                self.assertLessEqual(variables(certificate), CONSTANTS,
                                     "an application must be a node of the graph over its arguments, not a variable")
                self.assertRegex(certificate, r"(?m)^n \d+ f[ir] \d+ [\d ]*; [fghk]$")
                certificates[name] = certificate
        return certificates

    def refuses_changed(self, certificates):
        for name, what, change, model in CHANGED:
            if name not in certificates:
                continue  # its subtest failed already
            with self.subTest(changed=name, what=what):
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s; %s): %s\n%s"
                                 % (what, model, summary, certificate))
                self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s; %s)\n%s"
                                 % (what, model, certificate))

    def test_one_congruence_from_asserted_equalities(self):
        certificates = self.certified_inputs(DIRECT)
        self.assertEqual(sorted(certificates), sorted(DIRECT), "inputs that need one congruence are not certified")
        self.refuses_changed(certificates)

    def test_congruence_within_longer_refutations(self):
        certificates = self.certified_inputs(LONGER)
        self.assertEqual(sorted(certificates), sorted(LONGER), "inputs that need congruence are not certified")
        self.refuses_changed(certificates)
        with self.subTest("the hand-written log of a congruence that holds"):
            premise, left, right = GENUINE
            result = verified(source_of([premise, "(not (= %s %s))" % (left, right)]),
                              LOG.format(premise=premise, left=left, right=right))
            self.assertTrue(result["accepted"], result["detail"])
        for premise, left, right, model in FORGED:
            with self.subTest(forged=model):
                result = verified(source_of([premise, "(not (= %s %s))" % (left, right)]),
                                  LOG.format(premise=premise, left=left, right=right))
                self.assertFalse(result["accepted"], "a congruence that does not hold was accepted (%s): %s\n%s"
                                 % (model, result["detail"], result["certificate"]))

    def test_a_benchmark_with_congruence_lemmas_certifies(self):
        source = BENCHMARK.read_text(encoding="utf-8")
        certificate = self.certified(source, trim=True)
        self.assertLessEqual(variables(certificate), {"x", "y", "z"},
                             "Succ, Pred and Sum must stay applications in the certificate")
        self.assertEqual(set(re.findall(r"(?m)^n \d+ fi \d+ [\d ]*; (\w+)$", certificate)), {"Succ", "Pred", "Sum"})


# More whole inputs (iteration 173, the fix): arguments that are arithmetic ites, products, sums
# of applications; conclusions used by distinct, by a sum, by bounds.
MORE = {
    "ite arguments": ["(= x y)", "(not (= (f (ite p x 0)) (f (ite p y 0))))"],
    "an ite that is one branch": ["(= x (ite p y z))", "p", "(not (= (f x) (f y)))"],
    "scaled arguments": ["(= x y)", "(not (= (f (* 2 x)) (f (* 2 y))))"],
    "a Real quotient": ["(= a (/ b 2.0))", "(not (= (h a) (h (/ b 2.0))))"],
    "an application equal to another function's": ["(= (f x) (g y y))", "(not (= (f (f x)) (f (g y y))))"],
    "applications as arguments": ["(= x y)", "(not (= (g (f x) (f2 x)) (g (f y) (f2 y))))"],
    "four levels": ["(= x y)", "(not (= (f (f (f (f x)))) (f (f (f (f y))))))"],
    "distinct": ["(= x y)", "(distinct (f x) (f y) (f z))"],
    "a sum of applications": ["(= x y)", "(= z x)", "(not (= (+ (f x) (f y)) (* 2 (f z))))"],
    "three bounds": ["(<= x y)", "(<= y z)", "(<= z x)", "(not (= (f x) (f z)))"],
}


def step_certificate(nodes, premises, conclusion, clause=None):
    """A certificate over the node lines `nodes` (a node's id is its position) that asserts the
    nodes `premises` and the negation of the node `conclusion`, and refutes them by one
    congruence step, the clause `clause` (default: not premises, conclusion), and unit propagation."""
    negation, count = len(nodes), len(premises)
    lines = ["z3cert 1"] + ["n %d %s" % (i, text) for i, text in enumerate(nodes)]
    lines.append("n %d ! %d" % (negation, conclusion))
    lines += ["A %d" % node for node in premises + [negation]]
    lines += ["a %d %d %d" % (i, i, node + 1) for i, node in enumerate(premises)]
    lines.append("a %d %d %d" % (count, count, -(conclusion + 1)))
    if clause is None:
        clause = [-(node + 1) for node in premises] + [conclusion + 1]
    lines.append("c %d %s" % (count + 1, " ".join(map(str, clause))))
    lines.append("r %d  ; %s" % (count + 2, " ".join(map(str, range(count + 2)))))
    return "\n".join(lines) + "\n"


XY = ["iv x", "iv y", "= 1 0", "fi 0 0 ; f", "fi 0 1 ; f", "= 3 4"]
# (what, nodes, premises, conclusion, clause or None): congruences that hold.
STEPS_ACCEPTED = [
    ("the premise is y = x", XY, [2], 5, None),
    ("the conclusion is not the last literal", XY, [2], 5, [6, -3]),
    ("the premise is x + 1 = y + 1, with the key of x = y",
     ["iv x", "iv y", "k 1", "+ 0 2", "+ 1 2", "= 3 4", "fi 0 0 ; f", "fi 0 1 ; f", "= 6 7"], [5], 8, None),
    ("x + 1 and 1 + x are one linear form: no premise",
     ["iv x", "k 1", "+ 0 1", "+ 1 0", "fi 0 2 ; f", "fi 0 3 ; f", "= 4 5"], [], 6, None),
    ("an arithmetic ite as an argument, equal to y by a premise",
     ["bv p", "iv x", "k 0", "ite 0 1 2", "iv y", "= 3 4", "fi 0 3 ; f", "fi 0 4 ; f", "= 6 7"], [5], 8, None),
    ("a Bool argument that is one node on both sides",
     ["bv p", "iv x", "iv y", "= 1 2", "fi 0 0 1 ; k2", "fi 0 0 2 ; k2", "= 4 5"], [3], 6, None),
    ("Real-valued applications", ["rv a", "rv b", "= 0 1", "fr 0 0 ; h", "fr 0 1 ; h", "= 3 4"], [2], 5, None),
    ("two nodes for (f x)", ["iv x", "fi 0 0 ; f", "fi 0 0 ; f", "= 1 2"], [], 3, None),
]
# The same for satisfiable problems, with a model: the step must fail.
STEPS_REFUSED = [
    ("Bool arguments that are two nodes: p true, q false, k2 true 0 = 0, k2 false 0 = 1",
     ["bv p", "bv q", "iv x", "fi 0 0 2 ; k2", "fi 0 1 2 ; k2", "= 3 4"], [], 5, None),
    ("the conclusion is a negated equality: x = y = 0, any f",
     XY + ["! 5"], [2, 5], 6, None),
    ("the argument of the first application is a later node, read as 0: y = 1, f 0 = 0, f 1 = 1",
     ["iv x", "fi 0 2 ; f", "iv y", "fi 0 2 ; f", "= 1 3"], [], 4, None),
    ("one argument fewer: g [0, 0] = 0, g [0] = 1",
     ["iv x", "iv z", "fi 0 0 1 ; g", "fi 0 0 ; g", "= 2 3"], [], 4, None),
    ("an ite against one of its branches: p false, x = 0, y = 1, f 0 = 0, f 1 = 1",
     ["bv p", "iv x", "iv y", "ite 0 1 2", "fi 0 3 ; f", "fi 0 1 ; f", "= 4 5"], [], 6, None),
    ("the premise is x = y + 1: x = 1, y = 0, f 0 = 0, f 1 = 1",
     ["iv x", "iv y", "k 1", "+ 1 2", "= 0 3", "fi 0 0 ; f", "fi 0 1 ; f", "= 5 6"], [4], 7, None),
    ("the premise is x != y: x = 0, y = 1, f 0 = 0, f 1 = 1",
     ["iv x", "iv y", "= 0 1", "! 2", "fi 0 0 ; f", "fi 0 1 ; f", "= 4 5"], [3], 6, None),
    ("x = y is a literal of the clause, not a premise: x = 0, y = 1, f 0 = 0, f 1 = 1", XY, [], 5, [3, 6]),
    ("an Int-valued and a Real-valued application: x = y = 0, the function's value at 0 is 1/2",
     ["iv x", "iv y", "= 1 0", "fi 0 0 ; f", "fr 0 1 ; f", "= 3 4"], [2], 5, None),
    ("two function numbers: x = y = 0, f 0 = 0, f' 0 = 1",
     ["iv x", "iv y", "= 1 0", "fi 0 0 ; f", "fi 1 1 ; f", "= 3 4"], [2], 5, None),
]


class CheckerCongruenceStepTests(unittest.TestCase):
    """The congruence step by itself, on certificates written by hand, and more whole inputs."""

    certified = CheckerCongruenceTests.certified
    certified_inputs = CheckerCongruenceTests.certified_inputs

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def test_step_on_hand_written_certificates(self):
        import refcheck
        for what, nodes, premises, conclusion, clause in STEPS_ACCEPTED:
            with self.subTest(accepted=what):
                certificate = step_certificate(nodes, premises, conclusion, clause)
                accepted, summary = z3check(certificate)
                self.assertTrue(accepted and " failed 0," in summary, "%s\n%s" % (summary, certificate))
                self.assertEqual(refcheck.check(certificate)[1].get(("c", True)), 1, certificate)
                self.assertTrue(reference(certificate), certificate)
                # the same certificate without the step is not a refutation
                without = certificate.replace("\nc ", "\nx ")
                self.assertFalse(z3check(without)[0], without)
        for what, nodes, premises, conclusion, clause in STEPS_REFUSED:
            with self.subTest(refused=what):
                certificate = step_certificate(nodes, premises, conclusion, clause)
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s): %s\n%s"
                                 % (what, summary, certificate))
                self.assertRegex(summary, r"empty clause NOT derived; steps checked \d+, failed [12],", certificate)
                empty, steps = refcheck.check(certificate)
                self.assertFalse(empty, certificate)
                self.assertEqual((steps.get(("c", False)), steps.get(("a", False))), (1, None),
                                 "only the congruence step is to fail: %s\n%s" % (steps, certificate))

    def test_one_function_number_has_one_name(self):
        """A congruence step identifies applications by their function number, so a certificate
        that shows two names for one number is not read: x = y, f x != f2 y has a model."""
        import refcheck
        named = step_certificate(XY, [2], 5).replace("fi 0 1 ; f\n", "fi 0 1 ; f2\n")
        self.assertIn("; f2", named)
        accepted, summary = z3check(named)
        self.assertFalse(accepted, summary)
        self.assertIn("parse error: function 0 has the names f and f2", summary)
        with self.assertRaisesRegex(ValueError, "function 0 has the names f and f2"):
            refcheck.check(named)
        # two numbers with one name are overloads: read, and not one function
        overloaded = step_certificate(XY, [2], 5).replace("fi 0 1 ; f\n", "fi 1 1 ; f\n")
        self.assertRegex(z3check(overloaded)[1], r"empty clause NOT derived; steps checked \d+, failed 2,")
        self.assertFalse(reference(overloaded))
        # the name is all the text after the first ` ; `: `f ; g` and `f ; h` are two names
        # (iteration 173 review: the first section alone was compared)
        sections = step_certificate(XY, [2], 5).replace("fi 0 0 ; f\n", "fi 0 0 ; f ; g\n") \
            .replace("fi 0 1 ; f\n", "fi 0 1 ; f ; h\n")
        self.assertIn("parse error: function 0 has the names f ; g and f ; h", z3check(sections)[1])
        with self.assertRaisesRegex(ValueError, "function 0 has the names f ; g and f ; h"):
            refcheck.check(sections)
        same = sections.replace("f ; h", "f ; g")
        self.assertTrue(z3check(same)[0] and reference(same), same)

    def test_a_step_line_has_only_the_sections_of_its_kind(self):
        """z3check reads `c ID LIT...` and nothing after it; refcheck.py checked the same line
        with a ` ; text` section and accepted the certificate (iteration 173 review; `t` and
        `a` lines likewise). Both refuse the line now."""
        import refcheck
        plain = step_certificate(XY, [2], 5)
        self.assertTrue(z3check(plain)[0] and reference(plain), plain)
        for kind, line in (("c", "c 2 -3 6"), ("a", "a 0 0 3")):
            with self.subTest(kind):
                self.assertIn("\n%s\n" % line, plain)
                noted = plain.replace("\n%s\n" % line, "\n%s ; note\n" % line)
                accepted, summary = z3check(noted)
                self.assertFalse(accepted, summary)
                self.assertIn("parse error: unknown step: %s ; note" % line, summary)
                with self.assertRaisesRegex(ValueError, "unknown step: %s ; note" % line):
                    refcheck.check(noted)
        tautology = "z3cert 1\nn 0 bv p\nn 1 ! 0\nn 2 & 0 1\nA 2\na 0 0 3\nt 1 -3\nr 2  ; 0 1\n"
        self.assertTrue(z3check(tautology)[0] and reference(tautology), tautology)
        noted = tautology.replace("t 1 -3\n", "t 1 -3 ; note\n")
        self.assertIn("parse error: unknown step: t 1 -3 ; note", z3check(noted)[1])
        with self.assertRaisesRegex(ValueError, "unknown step: t 1 -3 ; note"):
            refcheck.check(noted)

    def test_an_argument_equality_is_derived_from_the_premises_linked_to_it(self):
        """g(x1 .. xn) = g(z1 .. zn) from xi = yi and yi = zi: no premise states xi = zi, so the
        normalizer derives each by a linear step. Its clause has the two premises over xi, yi
        and zi, not the 2n premises of the lemma (iteration 173 review: n linear programs over
        2n premises each and 2n^2 literals; n = 400 took 17 s and 3.1 MB, now 0.5 s and 86 kB).
        The bound is on the shape of the certificate, not on time."""
        import z3cert
        count = 24
        names = ["%s%d" % (letter, i) for letter in "xyz" for i in range(count)]
        source = "".join("(declare-const %s Int)\n" % name for name in names)
        source += "(declare-fun w (%s) Int)\n" % " ".join(["Int"] * count)
        source += "".join("(assert (= x%d y%d))\n(assert (= y%d z%d))\n" % (i, i, i, i) for i in range(count))
        source += "(assert (not (= (w %s) (w %s))))\n(check-sat)\n" % (
            " ".join(names[:count]), " ".join(names[2 * count:]))
        log = clause_log(source)
        self.assertRegex(log, r"\(define-const \S+ Proof \(cc ")
        result = verified(source, log)
        self.assertTrue(result["accepted"], result["detail"])
        self.assertTrue(reference(result["certificate"]))
        splits = re.findall(r"(?m)^s \d+ ([-\d ]*) ; ", result["certificate"])
        self.assertEqual(len(splits), count, "one linear step for each pair of arguments")
        self.assertEqual({len(lits.split()) for lits in splits}, {3},
                         "a derived equality restates premises it does not use")
        # the two helpers by themselves
        mentions = {1: [0], 2: [0, 2], 3: [1], 4: [1], 5: [2], 6: [3]}
        self.assertEqual(z3cert.linked_premises([1], [[1, 2], [3, 4], [2, 5], [6]], mentions), [0, 2])
        self.assertEqual(z3cert.linked_premises([], [[1, 2]], {1: [0], 2: [0]}), [])
        vectors = [[1, 0, 2], [0, 0, 3]]
        self.assertEqual(z3cert.used_premises([5, -6, 7], vectors), ([5, 7], [[1, 2], [0, 3]]))
        self.assertEqual(z3cert.used_premises([5, -6, 7], vectors, 1), ([5, -6, 7], vectors))

    def test_premises_that_contradict_one_another_still_give_the_congruence(self):
        """An euf lemma whose equality premises contradict one another (z = 0, z = 1) and share
        no variable with the arguments x and y of its congruence: x = y follows from all the
        premises, not from the ones linked to x - y. The normalizer tries the pending
        congruences once more with every premise, so the lemma is justified as it was before
        the premises were narrowed (a hand-written log: Z3 was not seen to write such a lemma)."""
        log = """
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(declare-fun f (Int) Int)
(define-const $1 Bool (= z 0))
(define-const $2 Bool (= z 1))
(define-const $3 Int (f x))
(define-const $4 Int (f y))
(define-const $5 Bool (= $3 $4))
(define-const $6 Bool (not $5))
(assume $1)
(assume $2)
(assume $6)
(declare-fun euf (Bool Bool Bool Proof) Proof)
(declare-fun cc (Bool) Proof)
(define-const $7 Proof (cc $5))
(define-const $8 Proof (euf $6 $1 $2 $7))
(infer (not $1) (not $2) $5 $8)
(declare-fun rup () Proof)
(infer $5 rup)
(infer rup)
"""
        result = verified(source_of(["(= z 0)", "(= z 1)", "(not (= (f x) (f y)))"]), log)
        self.assertTrue(result["accepted"], "%s\n%s" % (result["detail"], result["certificate"]))
        self.assertRegex(result["certificate"], r"(?m)^c \d+ ")
        self.assertTrue(reference(result["certificate"]))

    def test_case_search_ends_when_no_clause_mentions_an_atom_of_its_target(self):
        """z3cert.cdcl counted the assigned atoms against the atoms of its clauses: with an atom
        of the target that no clause mentions the count never matched, and the search went on
        to pick a decision among no free atoms (`max() iterable argument is empty`). Inputs with
        a rewritten argument reach it, (+ y 1) of the input being (+ 1 y) in the log, and so did
        the sample file QF_UFLIA wisa xs-10-18 once its euf lemmas were justified (iteration 173:
        an orderly rejection before). The answer is now a reason, not an exception."""
        import z3cert

        class Clauses:
            clauses = {0: [1, 2]}
        self.assertIsNone(z3cert.cdcl(Clauses(), [3], [0], 100))
        for assertions in (["(= x (+ y 1))", "(not (= (f x) (f (+ y 1))))"],
                           ["(= x y)", "(not (= (f (+ x 1)) (f (+ y 1))))"]):
            with self.subTest(assertions):
                source = source_of(assertions)
                result = verified(source, clause_log(source))
                self.assertNotIn("Error", result["detail"])
                # the search ends and the euf lemma is a congruence step. (Not asserted: whether
                # the input clause over the rewritten application is justified. It was an
                # obligation when this test was written, and the detail the normalizer's; since
                # iteration 188 the application is read as the input's and the detail is
                # z3check's: test_proof_to_lean_checker_respelled_arguments.)
                self.assertRegex(result["detail"], r"empty clause derived[,;] steps ")
                self.assertRegex(result["certificate"], r"(?m)^c \d+ ")
                self.assertNotRegex(result["certificate"], r"(?m)^x ")

    def test_more_inputs(self):
        certificates = self.certified_inputs(MORE)
        self.assertEqual(sorted(certificates), sorted(MORE), "inputs that need congruence are not certified")
        for name, certificate in certificates.items():
            self.assertRegex(certificate, r"(?m)^c \d+ ", "%s: certified without a congruence step" % name)


if __name__ == "__main__":
    unittest.main()
