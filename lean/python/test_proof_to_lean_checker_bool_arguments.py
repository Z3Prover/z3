"""The verified checker z3check on congruences whose arguments are Bool: f(x = y) = f(y = x), and
p = q gives f(p) = f(q).

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. Its congruence step (`c`, congrLit and argsEq in Check.lean;
congruence_ok in refcheck.py) takes a pair of arguments that is one node twice, or two terms
with linear forms whose equality is true or a premise. A function may take Bool arguments, and
two formula nodes have no linear form: unless they are one node the step is refused, and the
normalizer does not try (it writes the lemma as an `x` step, "euf lemma not justified"). Z3 logs
two shapes of such lemmas, both with the hint euf and a `cc` term for the applications.

Arguments that are one formula up to the order of an equality's sides, justified with a `comm`
term, the lemma a unit clause:

    (define-const $14 Proof (comm (= (= y x) (= x y))))
    (define-const $15 Proof (cc (= (f (= x y)) (f (= y x)))))
    (define-const $16 Proof (euf (not (= (f (= x y)) (f (= y x)))) $14 $15))
    (infer (= (f (= x y)) (f (= y x))) $16)

The checker gives (= x y) and (= y x) one key (x - y = 0), so they have one truth value.

Arguments with one truth value under the lemma's premises: Z3's congruence closure merges a
Bool term with true or false when it is assigned, so for p = q it logs one lemma for each value,

    (infer q p (= (f p) (f q)) $16)                 both false
    (infer (not q) (not p) (= (f p) (f q)) $18)     both true

and the same for (f (<= x y)) against (f (>= y x)), which are two atoms to Z3 (and one key to
the checker), and for (f p) against (f true) under the premise p.

In the semantics both are congruences: the value of a formula node is (0, its truth value)
(`value` in Basic.lean), so two formula nodes with one truth value are equal arguments. That
holds for every formula kind but `ite`, which takes the value of a branch: the graph has no
sorts, so (ite p x q) with a term x and a formula q is a node, with the key of a formula and
the value of x when p holds. The last test has two such nodes.

The Lean Proof Checker shows the gap as `log euf comm / with applications` FAIL on the verified route
(test_proof_to_lean_proof_checker, data/proof_checker/rules/log-euf-comm/equality-argument).

What the tests assert:
- on whole inputs, the normalizer justifies every step without an obligation, z3check derives
  the empty clause from its certificate, and refcheck.py reads that certificate the same way;
  also when the lemma is more than the congruence (f(p) = x, f(false) = y and not p give x = y:
  a linear step after the congruence step, which the literal that decides p has no part in),
  and, on a log written by hand, when its last step is a tautology over a literal that is not
  linear (not (r = (f p = f true)) or r, after the congruence step);
- the certificate's graph is the input's: its variables are the constants the input declares,
  and the assertions reach as many application nodes as the input has applications. A
  normalizer that turned (= y x) into (= x y), or (f p) and (f q) into one node, would move the
  congruence out of what the checker's theorem covers;
- a clause log written by hand for a congruence that holds is accepted, and one for a
  congruence that does not hold (a satisfiable input) is not;
- a certificate of a satisfiable problem is not accepted: certificates of the inputs with a node
  line changed, and certificates written by hand whose only wrong step is the congruence. These
  pass before the fix for the wrong reason (no step with two Bool argument nodes is accepted);
  they are here for what the fix adds, and each was checked against a prototype with one check
  left out (iteration 176, scratch/tests_on_proto.py --sloppy).

Out of this module's reach, and not asserted: Bool `ite` arguments ((f (ite r p q))); argument
formulas that are equal by a congruence of their own, where neither truth value is known
(x = z gives (f (= x 12)) = (f (= z 12)), the hint has (cc (= (= z 12) (= x 12)))); inputs
whose assertions Z3 rewrites before the log ((f (or p q)) against (f (or q p)), an obligation
for the input clause); congruence with Boolean-valued results or arguments of uninterpreted sorts.
"""

import re
import sys
import unittest

import z3

import lean_proof_checker
from test_proof_to_lean_checker_applications import clause_log, variables, verified
from test_proof_to_lean_checker_congruence import node_lines, step_certificate, with_node
from test_proof_to_lean_checker_cut import asserted_nodes, reference, z3check

DECLARATIONS = """
(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-const a Real) (declare-const b Real)
(declare-fun f (Bool) Int) (declare-fun g (Bool Int) Int) (declare-fun h (Bool Bool) Real)
(declare-fun u (Int) Int)
"""
CONSTANTS = {"p", "q", "r", "x", "y", "z", "a", "b"}

# Arguments that are one equality with its sides in the other order: `comm` terms in the log.
ONE_KEY = {
    "an equality": ["(not (= (f (= x y)) (f (= y x))))"],
    "a Real equality": ["(not (= (f (= a b)) (f (= b a))))"],
    "one argument of two": ["(not (= (g (= x y) z) (g (= y x) z)))"],
    "two Bool arguments": ["(not (= (h (= x y) (= a b)) (h (= y x) (= b a))))"],
    "beside an Int argument equal by a premise": ["(= z x)", "(not (= (g (= x y) z) (g (= y x) x)))"],
    "nested in another application": ["(not (= (u (f (= x y))) (u (f (= y x)))))"],
    "conclusion used by a Farkas lemma": ["(< (f (= x y)) (f (= y x)))"],
    "two lemmas": ["(or (< (f (= x y)) (f (= y x))) (> (g (= x y) z) (g (= y x) z)))"],
    "two cases": ["(or (= x z) (= y z))", "(not (= (g (= x y) x) (g (= y x) z)))",
                  "(not (= (g (= x y) y) (g (= y x) z)))"],
    "Real-valued": ["(< (h p (= a b)) (h p (= b a)))"],
}

# Arguments with one truth value under the premises of the lemma: no `comm`, a lemma per value.
ONE_VALUE = {
    "an asserted equivalence": ["(= p q)", "(not (= (f p) (f q)))"],
    "two implications": ["(=> p q)", "(=> q p)", "(not (= (f p) (f q)))"],
    "a chain of equivalences": ["(= p q)", "(= q r)", "(not (= (f p) (f r)))"],
    "the constant true": ["p", "(not (= (f p) (f true)))"],
    "the constant false": ["(not p)", "(not (= (f p) (f false)))"],
    "a negation": ["(xor p q)", "(not (= (f p) (f (not q))))"],
    "conjunctions": ["(not (= (f (and p q)) (f (and q p))))"],
    "equivalences": ["(not (= (f (= p q)) (f (= q p))))"],
    "two spellings of a bound": ["(not (= (f (<= x y)) (f (>= y x))))"],
    "bounds of terms equal by a premise": ["(= x y)", "(not (= (f (<= x 0)) (f (<= y 0))))"],
    "an atom and a variable": ["(= p (<= x 0))", "(not (= (f p) (f (<= x 0))))"],
    "a Bool and an Int argument": ["(= p q)", "(= x y)", "(not (= (g p x) (g q y)))"],
    "an Int argument equal by transitivity": ["(= p q)", "(= x y)", "(= y z)", "(not (= (g p x) (g q z)))"],
    "two Bool arguments": ["(= p q)", "(= q r)", "(< (h p q) (h q r))"],
    "conjunctions of three": ["(= p q)", "(= q r)", "(not (= (g (and p q r) x) (g (and r q p) x)))"],
    "Real-valued, beside a commuted equality": ["(= p q)", "(< (h p (= a b)) (h q (= b a)))"],
    "conclusion under an implication": ["(= p q)", "(=> (= (f p) (f q)) (< x x))"],
}

# The lemma is not the congruence alone: after the congruence step a linear step ends it, over
# the lemma's equalities and not over the literals that only decide the Bool arguments.
WITH_A_LINEAR_STEP = {
    "transitivity through a congruence decided by a Bool variable":
        ["(not p)", "(= (f p) x)", "(= (f false) y)", "(not (= x y))"],
    "the deciding atom is a false equality, beside the conclusion":
        ["(not (= y 1))", "(= (f (= y 1)) x)", "(= (f false) z)", "(not (= x z))"],
    "the lemma refutes the deciding atom": ["(not (= y 1))", "(= (f (= y 1)) y)", "(= (f false) 1)"],
    "the deciding atom is a true equality that the linear step needs":
        ["(= x y)", "(= (f (= x y)) x)", "(= (f true) z)", "(not (= y z))"],
    "two congruences and a chain": ["p", "q", "(= (f true) 1)", "(not (= (g q 1) (g p (f true))))"],
    "a bound decides, an inequality concludes": ["(<= x 0)", "(< (f (<= x 0)) (f true))"],
    # Two deciding atoms that are false equalities, and the lemma refutes one of them: a linear
    # step takes one disequality, so the step is found with that atom alone, not with both.
    "two deciding false equalities, the lemma refutes the first":
        ["(not (= a 1.0))", "(not (= b 2.0))", "(= (h (= a 1.0) (= b 2.0)) a)", "(= (h false false) 1.0)"],
    "two deciding false equalities, the lemma refutes the second":
        ["(not (= a 1.0))", "(not (= b 2.0))", "(= (h (= a 1.0) (= b 2.0)) b)", "(= (h false false) 2.0)"],
}


def source_of(assertions):
    return DECLARATIONS + "\n".join("(assert %s)" % assertion for assertion in assertions) + "\n(check-sat)\n"


def applications(source):
    """The number of distinct applications of declared functions in an input, as Z3 parses it."""
    seen, count, pending = set(), 0, list(z3.parse_smt2_string(source, ctx=z3.Context()))
    while pending:
        term = pending.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if term.num_args() and term.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            count += 1
        pending.extend(term.children())
    return count


def asserted_applications(certificate):
    """The application nodes of a certificate that its assertions reach."""
    reached = asserted_nodes(certificate)
    return sorted(node for node, (kind, _, _) in node_lines(certificate).items()
                  if kind in ("fi", "fr") and node in reached)


def relation(certificate, kind, left, right):
    """The asserted node `kind left right` over the variables left and right."""
    names = {args[0]: node for node, (k, args, _) in node_lines(certificate).items() if k in ("iv", "rv", "bv")}
    wanted, reached = [str(names[left]), str(names[right])], asserted_nodes(certificate)
    found = [node for node, (k, args, _) in node_lines(certificate).items()
             if k == kind and args == wanted and node in reached]
    assert len(found) == 1, "%d asserted nodes (%s %s %s):\n%s" % (len(found), kind, left, right, certificate)
    return found[0]


# Certificates of satisfiable problems, made from the certificate of an input of ONE_KEY by
# rewriting one node line: (input, what is changed, the change, a model of the changed problem).
# Only a node line changes, so this does not depend on how the fix writes its steps.
CHANGED = [
    ("an equality", "(= y x) is (<= y x)",
     lambda c: with_node(c, relation(c, "=", "y", "x"), lambda kind, args: ("<=", args)),
     "x = 1, y = 0: x = y is false, y <= x is true, f false = 0, f true = 1"),
    ("an equality", "(= y x) is (= y y)",
     lambda c: with_node(c, relation(c, "=", "y", "x"), lambda kind, args: (kind, [args[0], args[0]])),
     "x = 1, y = 0: x = y is false, y = y is true, f false = 0, f true = 1"),
    ("a Real equality", "(= b a) is (>= b a)",
     lambda c: with_node(c, relation(c, "=", "b", "a"), lambda kind, args: (">=", args)),
     "a = 0, b = 1: a = b is false, b >= a is true, f false = 0, f true = 1"),
    ("one argument of two", "(= x y) is (distinct x y)",
     lambda c: with_node(c, relation(c, "=", "x", "y"), lambda kind, args: ("distinct", args)),
     "x = y = z = 0: g false 0 = 0, g true 0 = 1"),
    ("beside an Int argument equal by a premise", "z <= x is asserted, not z = x",
     lambda c: with_node(c, relation(c, "=", "z", "x"), lambda kind, args: ("<=", args)),
     "x = 1, y = z = 0: the Bool arguments are false, g false 0 = 0, g false 1 = 1"),
]

# Clause logs written by hand: the input asserts the literals PREMISES and LEFT != RIGHT; the
# log has one euf lemma, `not PREMISES or LEFT = RIGHT`, with (cc (= LEFT RIGHT)), and for the
# pair COMMUTED of Bool arguments a (comm (= A B)) term, then unit propagation.
LOG_DECLARATIONS = """
(declare-fun p () Bool)
(declare-fun q () Bool)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(declare-fun f (Bool) Int)
(declare-fun g (Bool Int) Int)
"""


def negated(literal):
    match = re.fullmatch(r"\(not (.*)\)", literal)
    return match.group(1) if match else "(not %s)" % literal


def lemma_log(premises, left, right, commuted=None):
    lines = [LOG_DECLARATIONS.strip(), "(define-const $1 Int %s)" % left, "(define-const $2 Int %s)" % right,
             "(define-const $3 Bool (= $1 $2))"]
    lines += ["(assume %s)" % premise for premise in premises] + ["(assume (not $3))"]
    lines += ["(declare-fun euf (Bool Proof) Proof)", "(declare-fun cc (Bool) Proof)",
              "(define-const $4 Proof (cc $3))"]
    justification = ["$4"]
    if commuted:
        lines += ["(declare-fun comm (Bool) Proof)", "(define-const $5 Proof (comm (= %s %s)))" % commuted]
        justification = ["$5", "$4"]
    lines.append("(define-const $6 Proof (euf %s))" % " ".join(["(not $3)"] + premises + justification))
    lines.append("(infer %s)" % " ".join([negated(premise) for premise in premises] + ["$3", "$6"]))
    lines += ["(declare-fun rup () Proof)", "(infer $3 rup)", "(infer rup)"]
    return "\n".join(lines) + "\n"


# (premises, left, right, commuted): congruences that hold.
GENUINE = [
    ([], "(f (= x y))", "(f (= y x))", ("(= y x)", "(= x y)")),
    (["(= z x)"], "(g (= x y) z)", "(g (= y x) x)", ("(= y x)", "(= x y)")),
    (["p", "q"], "(f p)", "(f q)", None),
    (["(not p)", "(not q)"], "(f p)", "(f q)", None),
    (["p"], "(f p)", "(f true)", None),
    (["(not p)"], "(f false)", "(f p)", None),
    (["(= x y)", "(not p)", "(not q)"], "(g p x)", "(g q y)", None),
    (["(<= x y)", "(>= y x)"], "(f (<= x y))", "(f (>= y x))", None),
]
# (premises, left, right, commuted, a model of the premises and left != right)
FORGED = [
    (["p", "(not q)"], "(f p)", "(f q)", None, "p true, q false: f true = 0, f false = 1"),
    (["(not p)", "q"], "(g p x)", "(g q x)", None, "p false, q true: g false x = 0, g true x = 1"),
    (["p"], "(f p)", "(f q)", None, "nothing about q: p true, q false, f true = 0, f false = 1"),
    ([], "(f p)", "(f q)", None, "no premise: p true, q false, f true = 0, f false = 1"),
    (["(or p q)"], "(f p)", "(f q)", None, "one of the two holds: p true, q false, f true = 0, f false = 1"),
    (["p", "q"], "(f p)", "(f (not q))", None, "p and q true: f true = 0, f false = 1"),
    (["p", "q"], "(g p x)", "(g q y)", None, "the Int arguments differ: x = 0, y = 1, g true 0 = 0, g true 1 = 1"),
    ([], "(f (= x y))", "(f (<= x y))", ("(= x y)", "(<= x y)"),
     "an equality against a bound: x = 0, y = 1, f false = 0, f true = 1"),
    ([], "(f (= x y))", "(f (= y z))", ("(= x y)", "(= y z)"),
     "equalities of other terms: x = y = 0, z = 1, f true = 0, f false = 1"),
    (["(= x y)"], "(f (<= x 0))", "(f (<= y 1))", None, "other bounds: x = y = 1, f false = 0, f true = 1"),
    (["(<= x y)"], "(f (<= x 0))", "(f (<= y 0))", None, "a bound, not an equality: x = 0, y = 1, f true = 0, f false = 1"),
]

# Clause logs written by hand whose euf lemma is a congruence and then a propositional step over
# a literal that is not linear: the input asserts PREMISE, (= r (= LEFT RIGHT)) and the complement
# of CONCLUSION; the lemma is `not PREMISE or not (= r (= LEFT RIGHT)) or CONCLUSION`, with
# (cc (= LEFT RIGHT)). With the cc equality the lemma is a tautology by its keys when CONCLUSION
# is r. Z3 clausifies such an equivalence itself and was not seen to log this shape; the
# normalizer accepted it before it read Bool arguments, and has to keep accepting it.
def equivalence_log(premise, left, right, conclusion):
    return "\n".join([
        "(declare-fun p () Bool)", "(declare-fun r () Bool)", "(declare-fun x () Int)", "(declare-fun y () Int)",
        "(declare-fun f (Bool) Int)", "(declare-fun u (Int) Int)",
        "(define-const $1 Int %s)" % left, "(define-const $2 Int %s)" % right,
        "(define-const $3 Bool (= $1 $2))", "(define-const $4 Bool (= r $3))",
        "(assume %s)" % premise, "(assume $4)", "(assume %s)" % negated(conclusion),
        "(declare-fun euf (Bool Bool Bool Proof) Proof)", "(declare-fun cc (Bool) Proof)",
        "(define-const $5 Proof (cc $3))",
        "(define-const $6 Proof (euf %s %s $4 $5))" % (negated(conclusion), premise),
        "(infer %s (not $4) %s $6)" % (negated(premise), conclusion),
        "(declare-fun rup () Proof)", "(infer rup)"]) + "\n"


# (premise, left, right): the lemma with the conclusion r holds.
EQUIVALENCES = [
    ("(= x y)", "(u x)", "(u y)"),   # the congruence from an equality of Int arguments
    ("p", "(f p)", "(f true)"),      # from a Bool argument that the premise makes true
    ("(not p)", "(f false)", "(f p)"),
]
# (premise, left, right, conclusion, a model of the input): the lemma does not hold.
EQUIVALENCES_FORGED = [
    ("(= x y)", "(u x)", "(u y)", "(not r)", "x = y = 0, r true"),
    ("(<= x y)", "(u x)", "(u y)", "r", "x = 0, y = 1, the value of u at 0 is 0, at 1 it is 1, r false"),
    ("p", "(f p)", "(f false)", "r", "p true, f true = 0, f false = 1, r false"),
    ("p", "(f p)", "(f true)", "(not r)", "p true, r true"),
]

# Certificates written by hand, in the shape of test_proof_to_lean_checker_congruence's
# step_certificate: the nodes `premises` and the negation of the node `conclusion` are asserted,
# one congruence step claims `not premises or conclusion`, unit propagation ends it. Each is a
# satisfiable problem, with a model: (what, nodes, premises, conclusion).
STEPS_REFUSED = [
    ("p is true and q is false: f true = 0, f false = 1",
     ["bv p", "bv q", "! 1", "fi 0 0 ; f", "fi 0 1 ; f", "= 3 4"], [0, 2], 5),
    ("p is false and q is true: f true = 0, f false = 1",
     ["bv p", "bv q", "! 0", "fi 0 0 ; f", "fi 0 1 ; f", "= 3 4"], [2, 1], 5),
    ("only p is a premise: p true, q false, f true = 0, f false = 1",
     ["bv p", "bv q", "fi 0 0 ; f", "fi 0 1 ; f", "= 2 3"], [0], 4),
    ("only not q is a premise: p true, q false, f true = 0, f false = 1",
     ["bv p", "bv q", "! 1", "fi 0 0 ; f", "fi 0 1 ; f", "= 3 4"], [2], 5),
    ("the premise is p or q: p true, q false, f true = 0, f false = 1",
     ["bv p", "bv q", "| 0 1", "fi 0 0 ; f", "fi 0 1 ; f", "= 3 4"], [2], 5),
    ("p and q are true, the Int arguments differ: x = 0, y = 1, g true 0 = 0, g true 1 = 1",
     ["bv p", "bv q", "iv x", "iv y", "fi 0 0 2 ; g", "fi 0 1 3 ; g", "= 4 5"], [0, 1], 6),
    ("x = y against x <= y, no premise: x = 0, y = 1, f false = 0, f true = 1",
     ["iv x", "iv y", "= 0 1", "<= 0 1", "fi 0 2 ; f", "fi 0 3 ; f", "= 4 5"], [], 6),
    ("x <= y against y <= x, no premise: x = 0, y = 1, f true = 0, f false = 1",
     ["iv x", "iv y", "<= 0 1", "<= 1 0", "fi 0 2 ; f", "fi 0 3 ; f", "= 4 5"], [], 6),
    ("the argument q of the second application is a later node, read as false: p and q true, "
     "f true = 0, f false = 1",
     ["bv p", "fi 0 0 ; f", "fi 0 3 ; f", "bv q", "= 1 2"], [0, 3], 4),
    # An ite takes the value of a branch, and nothing says that a branch is a formula. Below,
    # (ite p x q) and (and (or (not p) x) (or p q)) have one key, and for p true the first has
    # the value of x, the second the value (0, false).
    ("an ite with a term branch against a formula of the same key: p true, x = 1, the value of "
     "f at 1 is 0, at false 1",
     ["bv p", "iv x", "bv q", "ite 0 1 2", "! 0", "| 4 1", "| 0 2", "& 5 6", "fi 0 3 ; f", "fi 0 7 ; f", "= 8 9"],
     [], 10),
    ("an ite with a term branch against q, both false: p true, x = 1, q false, the value of f at 1 "
     "is 0, at false 1",
     ["bv p", "iv x", "bv q", "ite 0 1 2", "! 3", "! 2", "fi 0 3 ; f", "fi 0 2 ; f", "= 6 7"], [4, 5], 8),
]


class CheckerBoolArgumentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, commuted):
        """The certificate of an input whose clause log has a congruence (with a `comm` term if
        commuted) and which the verified route accepts."""
        log = clause_log(source)
        self.assertRegex(log, r"\(define-const \S+ Proof \(cc ", "the clause log has no congruence:\n" + log)
        if commuted:
            self.assertRegex(log, r"\(define-const \S+ Proof \(comm ", "the clause log has no comm term:\n" + log)
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        certificate = result["certificate"]
        self.assertTrue(reference(certificate), "refcheck.py does not accept the certificate z3check accepts")
        return certificate

    def certified_inputs(self, inputs, commuted):
        """{name: certificate} of the inputs that certify; a subtest fails for each one that does not."""
        certificates = {}
        for name, assertions in inputs.items():
            with self.subTest(name):
                source = source_of(assertions)
                certificate = self.certified(source, commuted)
                self.assertLessEqual(variables(certificate), CONSTANTS,
                                     "an application must be a node of the graph over its arguments, not a variable")
                self.assertEqual(len(asserted_applications(certificate)), applications(source),
                                 "the assertions of the certificate do not have the input's applications:\n"
                                 + certificate)
                certificates[name] = certificate
        return certificates

    def refuses(self, certificate, what):
        accepted, summary = z3check(certificate)
        self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s): %s\n%s" % (what, summary, certificate))
        self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s)\n%s"
                         % (what, certificate))
        return summary

    def test_arguments_that_are_one_formula_up_to_commutativity(self):
        certificates = self.certified_inputs(ONE_KEY, commuted=True)
        self.assertEqual(sorted(certificates), sorted(ONE_KEY),
                         "inputs with a congruence over commuted Bool arguments are not certified")
        with self.subTest("the two equalities stay two nodes"):
            lines = node_lines(certificates["an equality"])
            first, second = [lines[node][1][1] for node in asserted_applications(certificates["an equality"])]
            self.assertNotEqual(first, second)
            self.assertEqual({lines[int(first)][0], lines[int(second)][0]}, {"="})
            self.assertEqual(lines[int(first)][1], lines[int(second)][1][::-1])
        for name, what, change, model in CHANGED:
            with self.subTest(changed=name, what=what):
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                self.refuses(certificate, "%s; %s" % (what, model))

    def test_arguments_with_one_truth_value_under_the_premises(self):
        certificates = self.certified_inputs(ONE_VALUE, commuted=False)
        self.assertEqual(sorted(certificates), sorted(ONE_VALUE),
                         "inputs with a congruence over Bool arguments of one truth value are not certified")

    def test_ite_guard_swap_requires_the_same_branches_and_a_backward_guard(self):
        nodes = ["bv p", "bv q", "bv r", "! 0", "bv s", "ite 3 1 2", "ite 0 2 1",
                 "fi 0 5 ; f", "fi 0 6 ; f", "= 7 8"]
        certificate = step_certificate(nodes, [], 9)
        accepted, summary = z3check(certificate)
        self.assertTrue(accepted, summary)
        self.assertTrue(reference(certificate))
        with self.subTest("negation without a branch swap"):
            mutant = nodes.copy()
            mutant[6] = "ite 0 1 2"  # p and q true, r false
            self.refuses(step_certificate(mutant, [], 9), "negation without a branch swap")
        with self.subTest("negation of a forward reference"):
            mutant = nodes.copy()
            mutant[3] = "! 4"  # reads as true, even when s is true
            mutant[6] = "ite 4 2 1"  # s and q true, r false
            self.refuses(step_certificate(mutant, [], 9), "negation of a forward reference")

    def test_ite_branch_double_negation_preserves_the_full_value(self):
        nodes = ["bv p", "bv q", "bv r", "! 2", "bv s", "! 3", "ite 0 1 2", "ite 0 1 5",
                 "fi 0 6 ; f", "fi 0 7 ; f", "= 8 9"]
        certificate = step_certificate(nodes, [], 10)
        accepted, summary = z3check(certificate)
        self.assertTrue(accepted, summary)
        self.assertTrue(reference(certificate))
        for what, changes in [
                ("different Boolean branch", {6: "ite 0 1 4"}),
                ("numeric branch", {2: "iv x"}),
                ("forward reference inside double negation", {3: "! 4", 6: "ite 0 1 4"}),
        ]:
            with self.subTest(what=what):
                mutant = nodes.copy()
                for i, line in changes.items():
                    mutant[i] = line
                self.assertIn("failed 2, obligations 0", self.refuses(step_certificate(mutant, [], 10), what))

    def test_ite_branch_spelling_rejects_negative_node_references(self):
        # A negative index names different Boolean variables in the two graph prefixes.
        nodes = ["bv p", "bv q", "bv r", "! -1", "! 3", "bv s", "! -1", "! 6",
                 "ite 0 1 4", "ite 0 1 7", "fi 0 8 ; f", "fi 0 9 ; f", "= 10 11"]
        certificate = step_certificate(nodes, [], 12)
        accepted, summary = z3check(certificate)
        self.assertFalse(accepted, summary)
        self.assertIn("not a natural number: -1", summary)
        with self.assertRaisesRegex(ValueError, "not a natural number: -1"):
            reference(certificate)

    def test_lemmas_that_end_with_a_linear_step(self):
        certificates = self.certified_inputs(WITH_A_LINEAR_STEP, commuted=False)
        self.assertEqual(sorted(certificates), sorted(WITH_A_LINEAR_STEP),
                         "inputs whose euf lemma needs a linear step after the congruence are not certified")
        for name, certificate in certificates.items():
            with self.subTest(name):
                self.assertRegex(certificate, r"(?m)^c \d+ ", "no congruence step:\n" + certificate)

    def test_lemmas_that_end_with_a_tautology_over_a_literal_that_is_not_linear(self):
        for premise, left, right in EQUIVALENCES:
            with self.subTest(genuine=(premise, left, right)):
                source = source_of([premise, "(= r (= %s %s))" % (left, right), "(not r)"])
                result = verified(source, equivalence_log(premise, left, right, "r"))
                self.assertTrue(result["accepted"], "a lemma that holds is not accepted: %s\n%s"
                                % (result["detail"], result["certificate"]))
                self.assertTrue(reference(result["certificate"]))
                self.assertRegex(result["certificate"], r"(?m)^c \d+ ", "no congruence step")
                self.assertEqual(len(asserted_applications(result["certificate"])), applications(source))
        for premise, left, right, conclusion, model in EQUIVALENCES_FORGED:
            with self.subTest(forged=model):
                source = source_of([premise, "(= r (= %s %s))" % (left, right), negated(conclusion)])
                result = verified(source, equivalence_log(premise, left, right, conclusion))
                self.assertFalse(result["accepted"], "a lemma that does not hold was accepted (%s): %s\n%s"
                                 % (model, result["detail"], result["certificate"]))

    def test_hand_written_logs_and_certificates(self):
        import refcheck
        for premises, left, right, commuted in GENUINE:
            with self.subTest(genuine=(premises, left, right)):
                source = source_of(premises + ["(not (= %s %s))" % (left, right)])
                result = verified(source, lemma_log(premises, left, right, commuted))
                self.assertTrue(result["accepted"], "a congruence that holds is not accepted: %s\n%s"
                                % (result["detail"], result["certificate"]))
                self.assertTrue(reference(result["certificate"]))
                self.assertEqual(len(asserted_applications(result["certificate"])), applications(source))
        for premises, left, right, commuted, model in FORGED:
            with self.subTest(forged=model):
                source = source_of(premises + ["(not (= %s %s))" % (left, right)])
                result = verified(source, lemma_log(premises, left, right, commuted))
                self.assertFalse(result["accepted"], "a congruence that does not hold was accepted (%s): %s\n%s"
                                 % (model, result["detail"], result["certificate"]))
        for what, nodes, premises, conclusion in STEPS_REFUSED:
            with self.subTest(refused=what):
                certificate = step_certificate(nodes, premises, conclusion)
                summary = self.refuses(certificate, what)
                # the certificate is read, and its one wrong step is the congruence
                self.assertRegex(summary, r"empty clause NOT derived; steps checked \d+, failed [12],", certificate)
                steps = refcheck.check(certificate)[1]
                self.assertEqual((steps.get(("c", False)), steps.get(("a", False))), (1, None),
                                 "only the congruence step is to fail: %s\n%s" % (steps, certificate))


if __name__ == "__main__":
    unittest.main()
