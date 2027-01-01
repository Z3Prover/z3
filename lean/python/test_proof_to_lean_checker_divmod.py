"""The verified checker z3check on integer division: div and mod by a numeral.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker, whose theorem check_sound is about the certificate's graph.
Before these tests the graph had no node for an integer quotient or remainder: z3cert.py
stopped on the first one with "unsupported operator: /" (div) or "unsupported operator: %"
(mod), so every input that mentions (div x 2) or (mod x 2) was refused before any step was
checked. The Lean Proof Checker showed it as three classes of the verified route (test_proof_to_lean_proof_checker, data/proof_checker/rules): `log arith
/ Int, unit` (the rule has no other class), `log euf / equalities` and `log farkas / Int, wide`.

Z3 keeps a quotient or remainder by a numeral as a term of its own and logs what defines it, for
(mod x 2), with the hint `arith` and no premise:

    (define-const $8 Int (mod x 2))
    (define-const $17 Int (div x 2))
    (define-const $21 Bool (= (+ (* 2 $17) $8) x))     (infer $21 (arith (not $21)))
    (define-const $20 Bool (>= $8 0))                  (infer $20 (arith (not $20)))
    (define-const $26 Bool (<= $8 1))                  (infer $26 (arith (not $26)))

and, for a divisor k below 0, the same three with |k| - 1 as the upper bound: SMT-LIB's div and
mod are Euclidean, x = k * (div x k) + (mod x k) and 0 <= (mod x k) < |k|, which is Lean's
Int.ediv and Int.emod (`/` and `%` on Int). Everything else in these logs is what the route
already checks, with the two terms as opaque integer terms: input clauses, Farkas lemmas,
equality lemmas, cuts, unit propagation.

What the tests assert:
- on whole inputs, the normalizer justifies every step without an obligation, z3check derives
  the empty clause from its certificate, and lean/checker/refcheck.py, the reference checker,
  reads that certificate the same way;
- a quotient or a remainder is a term of the graph over its argument, with its meaning in the
  checker: the variables of the certificate are the constants the input declares, and its
  function symbols those the input declares. Renaming (mod x 2) to a fresh variable or to an
  application of a function `mod` in the normalizer would leave its three lemmas outside what
  the theorem covers;
- a clause log that claims a fact that div and mod do not have is not accepted (a remainder
  bound that is one off, a remainder with the sign of the divisor, a quotient rounded toward
  zero or toward minus infinity under a negative divisor, the identity with another divisor,
  argument or factor), and neither is a certificate whose numerals are changed into a
  satisfiable problem. These pass before the fix for the wrong reason (nothing over div or mod
  is accepted); they are here for what the fix adds, next to logs of the same shape that claim
  the facts that do hold and that the route has to accept.

Out of this module's reach, and not asserted: inputs that Z3's preprocessing decides, whose log
is `(assume false)` ((> (mod x 3) 2) alone, (not (= (div (* 2 x) 2) x))); `rem` and `abs`; a
divisor that is not a numeral or is 0, which z3cert.py has to keep refusing; `/` over Real,
which is a product with the inverse today and stays one.

Added with the fix: arguments that Z3 rewrites ((mod (+ x 1) 2) of the input is (mod (+ 1 x) 2)
in the log) and the bounds Z3 derives from a quotient's definition
(test_rewritten_arguments_and_derived_bounds_certify), and what a certificate may claim in the
node line of a quotient or a remainder (test_node_lines_of_div_and_mod_are_checked).
"""

import re
import sys
import tempfile
import unittest
from pathlib import Path

import lean_proof_checker
from test_proof_to_lean_checker_applications import clause_log, variables, verified
from test_proof_to_lean_checker_cut import reference, z3check

DECLARATIONS = """
(declare-const p Bool) (declare-const x Int) (declare-const y Int) (declare-const z Int)
(declare-fun f (Int) Int)
"""
CONSTANTS = {"p", "x", "y", "z"}
FUNCTIONS = {"f"}

# One quotient or remainder: its three lemmas, input clauses, one linear lemma.
ONE_TERM = {
    "a remainder above its divisor": ["(= y (mod x 2))", "(> y 1)"],
    "a remainder below zero": ["(= y (mod x 3))", "(< y 0)"],
    "a remainder of five and two bounds": ["(= (mod x 5) 4)", "(>= x 0)", "(< x 4)"],
    "both parities": ["(= (mod x 2) 1)", "(= (mod x 2) 0)"],
    "the quotient times the divisor above x": ["(> (* 2 (div x 2)) x)"],
    "the quotient times the divisor far below x": ["(< (* 2 (div x 2)) (- x 1))"],
    "a quotient given": ["(= (div x 2) 3)", "(< x 5)"],
    "a quotient named": ["(= (div x 4) y)", "(>= x (* 4 (+ y 1)))"],
    "a negative quotient of a nonnegative term": ["(>= x 0)", "(< (div x 5) 0)"],
    "a nonnegative quotient of a negative term": ["(< x 0)", "(>= (div x 5) 0)"],
    "the identity": ["(not (= x (+ (* 3 (div x 3)) (mod x 3))))"],
    "the identity over named parts": ["(= (div x 2) y)", "(= (mod x 2) z)", "(not (= x (+ (* 2 y) z)))"],
    "a remainder and a quotient": ["(= (mod x 7) 6)", "(= (div x 7) y)", "(< x (+ (* 7 y) 6))"],
}

# A divisor below zero: the remainder is still between 0 and |k| - 1, and the quotient has the
# other sign (Euclidean division: (div 1 (- 3)) is 0 and (div (- 1) (- 3)) is 1).
NEGATIVE_DIVISOR = {
    "a remainder above |k| - 1": ["(= y (mod x (- 5)))", "(> y 4)"],
    "a remainder below zero": ["(= y (mod x (- 5)))", "(< y 0)"],
    "the quotient times the divisor above x": ["(> (* (- 3) (div x (- 3))) x)"],
    "the quotient times the divisor far below x": ["(< (* (- 3) (div x (- 3))) (- x 2))"],
    "a quotient given": ["(= (div x (- 2)) 3)", "(> x (- 5))"],
}

# Several terms, terms under terms, and the lemmas of the rest of the route over them: cuts,
# cases, an arithmetic ite, a congruence.
LONGER = {
    "the quotient of a sum": ["(= (div (+ x y) 2) z)", "(< (+ x y) (* 2 z))"],
    "a quotient of a quotient": ["(>= x 0)", "(> (div (div x 2) 2) x)"],
    "a chain of quotients": ["(= y (div x 2))", "(= z (div y 2))", "(> (* 4 z) x)"],
    "equal quotients of terms two apart": ["(= (div x 2) (div y 2))", "(> x (+ y 1))"],
    "quotients against the order": ["(<= x y)", "(> (div x 3) (div y 3))"],
    "two remainders of one term": ["(= y (mod x 3))", "(= z (mod x 5))", "(> (+ y z) 6)"],
    "odd and a multiple of four": ["(= (mod x 2) 1)", "(= (mod x 4) 0)"],
    "an odd sum of two odd terms": ["(= (mod x 2) 1)", "(= (mod y 2) 1)", "(= (mod (+ x y) 2) 1)"],
    "three distinct remainders by two": ["(distinct (mod x 2) 0 1)"],
    "two cases of a remainder": ["(or (< y 0) (> y 2))", "(= y (mod x 3))"],
    "an ite of two remainders": ["(> (ite p (mod x 2) (mod y 2)) 1)"],
    "a function of a remainder": ["(= y (mod x 2))", "(> (f y) (f (mod x 2)))"],
}

# What Z3 does beyond the three lemmas of a term. It rewrites the argument of a quotient: (mod (+ x
# 1) 2) of the input is (mod (+ 1 x) 2) in the log, and (- x y) is (+ x (* (- 1) y)); for the
# checker the quotients of two nodes are two variables, so the normalizer has to read the log's
# quotient as the input's. And it logs consequences of a quotient's bounds as lemmas with the
# hint `arith` and premises: (mod y 10) >= 0 implies (div (mod y 10) 3) >= 0.
REWRITTEN_OR_DERIVED = {
    "the successor of an even term": ["(= (mod x 2) 0)", "(= (mod (+ x 1) 2) 0)"],
    "the quotient of a sum of three": ["(= (div (+ x y 1) 2) z)", "(< (+ x y 1) (* 2 z))"],
    "two remainders of a difference": ["(= (mod (- x y) 3) 2)", "(= (mod (- x y) 3) 1)"],
    "a quotient of a remainder below zero": ["(= x 1)", "(> (div x 2) (div (mod y 10) 3))"],
}

# The log's quotient is read as the input's by the divisor too. Each input has a quotient by 2 of
# x and a quotient or a remainder by 3 of a term with the linear form of x that is another node:
# (- (+ x z) z), (+ x 0), 2 * (div x 2) + (mod x 2). Read as the quotient of x by 3, a node the
# input does not have, the log's clause over it matches no assertion and is left as an
# obligation.
SAME_FORM_OTHER_DIVISOR = {
    "a remainder by 3 of x plus z minus z": ["(= (div x 2) z)", "(= y (mod (- (+ x z) z) 3))", "(> y 2)"],
    "a remainder by 3 of x plus 0": ["(= (mod x 2) 1)", "(= y (mod (+ x 0) 3))", "(> y 2)"],
    "a quotient by 3 of x in its parts by 2": ["(= y (div (+ (* 2 (div x 2)) (mod x 2)) 3))", "(> (* 3 y) x)"],
}

# A divisor that is 0 or not a numeral is outside the fragment. The normalizer says `unsupported`,
# the word by which the Lean Proof Checker tells UNSUPPORTED from a rejection (lean_proof_checker._check_verified).
OTHER_DIVISORS = {
    "a remainder by a variable": ["(= y 2)", "(> (mod x y) 5)"],
    "a quotient by a variable": ["(= y 2)", "(> (* 2 (div x y)) x)"],
    "a quotient by zero": ["(> (div x 0) (div x 0))"],
    "a remainder by zero": ["(> (mod x 0) (mod x 0))"],
}

# Clause logs written by hand: the clause CLAIM is inferred with the hint `arith` from nothing,
# the way Z3 logs the defining lemmas of div and mod, and the input asserts the complement of
# each of its literals. A claim is a list of (atom, positive).
IDENTITY = "(= (+ (* %s (div x %s)) (mod x %s)) x)"
# The facts that hold: the inputs are unsatisfiable and the route has to accept these logs, so
# the ones below are refused for what they claim, not for how they are written.
GENUINE = {
    "the remainder by 3 is at most 2": [("(<= (mod x 3) 2)", True)],
    "the remainder by 3 is at least 0": [("(>= (mod x 3) 0)", True)],
    "x is 3 times its quotient by 3, plus the remainder": [(IDENTITY % ("3", "3", "3"), True)],
    "the remainder by -3 is at most 2": [("(<= (mod x (- 3)) 2)", True)],
    "the remainder by -3 is at least 0": [("(>= (mod x (- 3)) 0)", True)],
    "x is -3 times its quotient by -3, plus the remainder": [(IDENTITY % ("(- 3)", "(- 3)", "(- 3)"), True)],
}
# Claims that are false, each with a model of the input (checked with Z3 in the test).
FORGED = {
    "the remainder by 3 is at most 1 (x = 2)": [("(<= (mod x 3) 1)", True)],
    "the remainder by 3 is at least 1 (x = 0)": [("(>= (mod x 3) 1)", True)],
    "the remainder by -3 has the sign of the divisor (x = 1)": [("(<= (mod x (- 3)) 0)", True)],
    "the remainder by -3 is at most k - 1 = -4 (x = 0)": [("(<= (mod x (- 3)) (- 4))", True)],
    "the remainder by -3 is at most 1 (x = 2)": [("(<= (mod x (- 3)) 1)", True)],
    "the identity is off by one (x = 0)": [("(= (+ (* 3 (div x 3)) (mod x 3)) (+ x 1))", True)],
    "the remainder is subtracted (x = 1)": [("(= (- (* 3 (div x 3)) (mod x 3)) x)", True)],
    "the remainder by another divisor (x = 2)": [("(= (+ (* 3 (div x 3)) (mod x 2)) x)", True)],
    "the quotient of another term (x = 3, y = 0)": [("(= (+ (* 3 (div y 3)) (mod x 3)) x)", True)],
    "the remainder of another term (x = 3, y = 1)": [("(= (+ (* 3 (div x 3)) (mod y 3)) x)", True)],
    "the quotient times another factor (x = 3)": [("(= (+ (* 2 (div x 3)) (mod x 3)) x)", True)],
    "the quotient by -3 times 3 (x = 3)": [("(= (+ (* 3 (div x (- 3))) (mod x (- 3))) x)", True)],
    "the division is exact (x = 1)": [("(= (* 3 (div x 3)) x)", True)],
    "the quotient is at most its argument (x = -2)": [("(<= (div x 3) x)", True)],
    "a quotient rounded toward zero (x = -1)": [("(> x 0)", True), ("(>= (* 3 (div x 3)) x)", True)],
    "a quotient by -3 rounded down (x = 1)": [("(>= (* (- 3) (div x (- 3))) x)", True)],
    "a quotient by -3 rounded toward zero (x = -1)": [("(>= x 0)", True), ("(<= (* (- 3) (div x (- 3))) x)", False)],
}

# Certificates of satisfiable problems, made from the certificate of an input above by rewriting
# node lines of kinds the checker already has (a numeral `k Q`, a product `* Q A`), so this does
# not depend on how the fix writes a quotient, a remainder or its steps. Nodes are shared: the
# numeral of the assertion is the numeral of the log's lemma, which then claims a bound that
# does not hold. (group, input, node lines, their replacement, the assertions after the change;
# Z3 finds them satisfiable in the test).
CHANGED = [
    (ONE_TERM, "a remainder above its divisor", r"k 1$", "k 0", ["(= y (mod x 2))", "(> y 0)"]),
    (ONE_TERM, "a remainder below zero", r"k 0$", "k 1", ["(= y (mod x 3))", "(< y 1)"]),
    (ONE_TERM, "a quotient given", r"k 5$", "k 7", ["(= (div x 2) 3)", "(< x 7)"]),
    (ONE_TERM, "the quotient times the divisor above x", r"\* 2 (\d+)$", r"* 1 \2", ["(> (* 1 (div x 2)) x)"]),
    (NEGATIVE_DIVISOR, "a remainder above |k| - 1", r"k 4$", "k 3", ["(= y (mod x (- 5)))", "(> y 3)"]),
    (NEGATIVE_DIVISOR, "the quotient times the divisor above x", r"\* -3 (\d+)$", r"* 3 \2",
     ["(> (* 3 (div x (- 3))) x)"]),
]


# Certificates written by hand, for what a certificate may say in a node line of a quotient or a
# remainder. `mod A K D` names the node D of the quotient, and the checker reads the remainder as
# A - K * D: only when D is `div A K`, below the remainder and above A. `div A K` has the two
# bounds of Euclidean division as its definition: only for an integer-valued A.
IDENTITY_STEPS = """n 4 * %d 2
n 5 + 4 3
n 6 = 5 0
n 7 ! 6
A 7
t 0 7
a 1 0 -7
r 2  ; 0 1
"""
BOUND_STEPS = """n 2 * 3 1
n 3 k %d
n 4 + 2 3
n 5 <= 0 4
n 6 ! 5
A 6
d 0 1 6
a 1 0 -6
r 2  ; 0 1
"""
REAL_X = "(declare-const x Real) (assert (not (<= x (to_real (+ (* 3 (div (to_int x) 3)) 2)))))"
# (name, node lines, the steps, the assertion in SMT-LIB over DECLARATIONS or a whole input, accepted)
NODE_LINES = [
    ("the remainder names its quotient", "n 0 iv x\nn 1 iv y\nn 2 div 0 3\nn 3 mod 0 3 2\n", IDENTITY_STEPS % 3,
     "(not (= (+ (* 3 (div x 3)) (mod x 3)) x))", True),
    ("the remainder names the quotient of another term", "n 0 iv x\nn 1 iv y\nn 2 div 1 3\nn 3 mod 0 3 2\n",
     IDENTITY_STEPS % 3, "(not (= (+ (* 3 (div y 3)) (mod x 3)) x))", False),
    ("the remainder names the quotient by another divisor", "n 0 iv x\nn 1 iv y\nn 2 div 0 2\nn 3 mod 0 3 2\n",
     IDENTITY_STEPS % 3, "(not (= (+ (* 3 (div x 2)) (mod x 3)) x))", False),
    ("the remainder by another divisor than its quotient", "n 0 iv x\nn 1 iv y\nn 2 div 0 3\nn 3 mod 0 2 2\n",
     IDENTITY_STEPS % 2, "(not (= (+ (* 2 (div x 3)) (mod x 2)) x))", False),
    ("the remainder names a variable", "n 0 iv x\nn 1 iv y\nn 2 iv z\nn 3 mod 0 3 2\n", IDENTITY_STEPS % 3,
     "(not (= (+ (* 3 z) (mod x 3)) x))", False),
    # node 2 is the quotient of node 3, which is not below it: it reads as the quotient of 0
    ("the remainder names a quotient of a node above it", "n 0 iv y\nn 1 iv y\nn 2 div 3 3\nn 3 iv x\n"
     "n 4 mod 3 3 2\nn 5 * 3 2\nn 6 + 5 4\nn 7 = 6 3\nn 8 ! 7\nA 8\nt 0 8\na 1 0 -8\nr 2  ; 0 1\n", "",
     "(not (= (+ (* 3 (div 0 3)) (mod x 3)) x))", False),
    ("x is at most 3 times its quotient plus 2", "n 0 iv x\nn 1 div 0 3\n", BOUND_STEPS % 2,
     "(not (<= x (+ (* 3 (div x 3)) 2)))", True),
    ("x is at most 3 times its quotient plus 1", "n 0 iv x\nn 1 div 0 3\n", BOUND_STEPS % 1,
     "(not (<= x (+ (* 3 (div x 3)) 1)))", False),
    ("a Real x is at most 3 times the quotient of its floor plus 2", "n 0 rv x\nn 1 div 0 3\n", BOUND_STEPS % 2,
     REAL_X, False),
    # text after ` ; ` is a note, as on any node line
    ("x is at most 3 times its quotient plus 2, with a note", "n 0 iv x\nn 1 div 0 3 ; the quotient of x\n",
     BOUND_STEPS % 2, "(not (<= x (+ (* 3 (div x 3)) 2)))", True),
]
# A divisor 0 is not a node: SMT-LIB leaves (div x 0) open, and Lean's x / 0 is 0.
ZERO_DIVISORS = ["n 0 iv x\nn 1 div 0 0\nA 1\n", "n 0 iv x\nn 1 div 0 3\nn 2 mod 0 0 1\nA 2\n"]
# Lines that are not a quotient or a remainder: a node id with a sign, a divisor with `+` or that
# is not an integer, an argument missing or one too many. z3check does not read them, and
# refcheck.py must not read them as something else (`-1` as the last node, `+3` as 3).
UNREADABLE_LINES = ["n 1 div 0 +3", "n 1 div +0 3", "n 1 div -1 3", "n 1 div 0 3/1", "n 1 div 0 -0", "n 1 div 0",
                    "n 1 div 0 3 1", "n 1 div 0 3\nn 2 mod 0 3", "n 1 div 0 3\nn 2 mod 0 3 +1",
                    "n 1 div 0 3\nn 2 mod 0 3 -1", "n 1 div 0 3\nn 2 mod -1 3 1", "n 1 div 0 3\nn 2 mod 0 +3 1",
                    "n 1 div 0 3\nn 2 mod 0 3 1 1"]


# What the checker's theorem says about a quotient and a remainder: their values in `value`, the
# semantics check_sound is stated over, are Lean's `/` and `%` on Int of the argument's value,
# and those are Euclidean division, as SMT-LIB defines div and mod for a divisor that is not 0.
SEMANTICS = """import Z3Checker.Proof
open Z3Checker

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n a : Nat) (k : Int)
    (h : g[n]? = some (.idiv a k)) :
    (value g ρ σ β φ n).1 = (((if a < n then value g ρ σ β φ a else (0, false)).1.floor / k : Int) : Rat) :=
  value_idiv h ρ σ β φ

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n a d : Nat) (k : Int)
    (h : g[n]? = some (.imod a k d)) :
    (value g ρ σ β φ n).1 = (((if a < n then value g ρ σ β φ a else (0, false)).1.floor % k : Int) : Rat) :=
  value_imod h ρ σ β φ

example (x k : Int) (hk : k ≠ 0) : x = k * (x / k) + x % k ∧ 0 ≤ x % k ∧ x % k < k.natAbs := by
  have h1 := Int.emod_nonneg x hk
  have h2 := Int.emod_lt x hk
  have h3 := Int.emod_def x k
  omega

example : (7 : Int) / (-2) = -3 ∧ (7 : Int) % (-2) = 1 ∧ (-7 : Int) / 2 = -4 ∧ (-7 : Int) % 2 = 1 ∧
    (-7 : Int) / (-2) = 4 ∧ (-7 : Int) % (-2) = 1 := by decide

#print axioms check_sound
#print axioms check_unsat
"""


def source_of(assertions):
    return DECLARATIONS + "\n".join("(assert %s)" % assertion for assertion in assertions) + "\n(check-sat)\n"


def satisfiable(source):
    """Z3's answer on an input: True, False or None (unknown)."""
    import z3
    solver = z3.Solver()
    solver.from_string(source.replace("(check-sat)", ""))
    answer = solver.check()
    return None if answer == z3.unknown else answer == z3.sat


def claim_assertions(claim):
    """The complements of the literals of a claim, as assertions."""
    return ["(not %s)" % atom if positive else atom for atom, positive in claim]


def claim_log(claim):
    """The clause log of the input claim_assertions(claim): each literal's complement assumed,
    the clause inferred with the hint `arith` over the complements, then the empty clause."""
    count = len(claim)
    lines = ["(declare-fun x () Int)", "(declare-fun y () Int)"]
    lines += ["(define-const $%d Bool %s)" % (i + 1, atom) for i, (atom, _) in enumerate(claim)]
    lines += ["(define-const $%d Bool (not $%d))" % (count + i + 1, i + 1) for i in range(count)]
    complements = ["$%d" % (count + i + 1 if positive else i + 1) for i, (_, positive) in enumerate(claim)]
    literals = ["$%d" % (i + 1 if positive else count + i + 1) for i, (_, positive) in enumerate(claim)]
    lines += ["(assume %s)" % complement for complement in complements]
    lines.append("(declare-fun arith (%s) Proof)" % " ".join(["Bool"] * count))
    lines.append("(define-const $%d Proof (arith %s))" % (2 * count + 1, " ".join(complements)))
    lines.append("(infer %s $%d)" % (" ".join(literals), 2 * count + 1))
    lines += ["(declare-fun rup () Proof)", "(infer rup)"]
    return "\n".join(lines) + "\n"


def rewritten(certificate, pattern, replacement):
    """The certificate with every node line `n ID pattern` rewritten (at least one)."""
    text, count = re.subn(r"(?m)^(n \d+) " + pattern, r"\1 " + replacement, certificate)
    assert count, "no node line matches %r:\n%s" % (pattern, certificate)
    return text


class CheckerDivModTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, assertions):
        """The certificate of an input whose clause log mentions a quotient or a remainder and
        which the verified route accepts."""
        source = source_of(assertions)
        log = clause_log(source)
        self.assertRegex(log, r"\((?:div|mod) ", "the clause log has no div or mod term:\n" + log[:4000])
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s%s"
                        % (result["detail"], "\nclause log:\n" + log if len(log) < 4000 else ""))
        certificate = result["certificate"]
        self.assertTrue(reference(certificate), "refcheck.py does not accept the certificate z3check accepts")
        self.assertLessEqual(variables(certificate), CONSTANTS,
                             "a quotient or a remainder must be a term of the graph over its argument, not a variable")
        self.assertLessEqual(set(re.findall(r"(?m)^n \d+ f[ir] [^;]*; (.*)$", certificate)), FUNCTIONS,
                             "a quotient or a remainder must not be an application of an uninterpreted function")
        return certificate

    def test_inputs_over_div_and_mod_certify(self):
        for group, inputs in (("one term", ONE_TERM), ("negative divisor", NEGATIVE_DIVISOR), ("longer", LONGER)):
            for name, assertions in inputs.items():
                with self.subTest(group=group, input=name):
                    self.certified(assertions)

    def test_rewritten_arguments_and_derived_bounds_certify(self):
        for name, assertions in REWRITTEN_OR_DERIVED.items():
            with self.subTest(input=name):
                self.certified(assertions)

    def test_false_claims_about_div_and_mod_are_refused(self):
        for name, claim in GENUINE.items():
            with self.subTest(genuine=name):
                source = source_of(claim_assertions(claim))
                self.assertIs(satisfiable(source), False, "the test's input is not unsatisfiable")
                result = verified(source, claim_log(claim))
                self.assertTrue(result["accepted"], "a defining lemma of div and mod is not accepted: %s\n%s"
                                % (result["detail"], claim_log(claim)))
        for name, claim in FORGED.items():
            with self.subTest(forged=name):
                source = source_of(claim_assertions(claim))
                self.assertIs(satisfiable(source), True, "the test's input is not satisfiable")
                result = verified(source, claim_log(claim))
                self.assertFalse(result["accepted"], "a claim that does not hold was accepted (%s): %s\n%s"
                                 % (name, result["detail"], result["certificate"]))
        for group, name, pattern, replacement, assertions in CHANGED:
            with self.subTest(changed=name, to=assertions):
                self.assertIs(satisfiable(source_of(assertions)), True, "the changed problem is not satisfiable")
                original = self.certified(group[name])
                certificate = rewritten(original, pattern, replacement)
                self.assertNotEqual(certificate, original)
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s): %s\n%s"
                                 % (assertions, summary, certificate))
                self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s)\n%s"
                                 % (assertions, certificate))

    def test_node_lines_of_div_and_mod_are_checked(self):
        """What a certificate says in the node line of a quotient or a remainder is not taken on
        trust: the quotient a remainder names has to be the quotient of the same term by the
        same divisor, the bounds of a quotient are those of an integer term, and 0 is not a
        divisor. Certificates written by hand, each next to one of the same shape that holds."""
        for name, nodes, steps, assertion, holds in NODE_LINES:
            with self.subTest(certificate=name):
                source = assertion if "declare-const" in assertion else source_of([assertion])
                self.assertIs(satisfiable(source), not holds, "the test's assertion is not as the test says")
                certificate = "z3cert 1\n" + nodes + steps
                accepted, summary = z3check(certificate)
                self.assertEqual(accepted, holds, "z3check: %s\n%s" % (summary, certificate))
                self.assertEqual(reference(certificate), holds, "refcheck.py on:\n" + certificate)
        for nodes in ZERO_DIVISORS:
            with self.subTest(zero_divisor=nodes):
                accepted, summary = z3check("z3cert 1\n" + nodes)
                self.assertFalse(accepted)
                self.assertIn("a divisor that is not 0", summary)
                with self.assertRaisesRegex(ValueError, "a divisor that is not 0"):
                    reference("z3cert 1\n" + nodes)
        for lines in UNREADABLE_LINES:
            with self.subTest(unreadable=lines):
                certificate = "z3cert 1\nn 0 iv x\n" + lines + "\n"
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted)
                self.assertIn("parse error", summary)
                with self.assertRaisesRegex(ValueError, "a divisor that is not 0"):
                    reference(certificate)

    def test_a_quotient_of_the_input_is_read_as_itself(self):
        """A quotient of the log that is a node of the input stays that node, and one that is not
        is read as the input's quotient by the same divisor before one by another divisor."""
        for name, assertions in SAME_FORM_OTHER_DIVISOR.items():
            with self.subTest(input=name):
                self.certified(assertions)

    def test_defining_lemmas_take_one_step_each(self):
        """The shape of what the normalizer writes for the three lemmas Z3 logs per term: the
        identity is one tautology step and asks for no definition, a bound of the remainder is
        one `d` step of the quotient. Nothing else is emitted for them: no unit clauses of the
        quotient's bounds, which are for the bounds Z3 derives."""
        def steps(certificate, kind):
            return re.findall(r"(?m)^%s \d+ .*$" % kind, certificate)

        for name, claim in GENUINE.items():
            with self.subTest(genuine=name):
                result = verified(source_of(claim_assertions(claim)), claim_log(claim))
                self.assertTrue(result["accepted"], result["detail"])
                certificate = result["certificate"]
                identity = "times its quotient" in name
                self.assertEqual(len(steps(certificate, "d")), 0 if identity else 1, certificate)
                self.assertEqual(len(steps(certificate, "t")), 1 if identity else 0, certificate)
                self.assertEqual(len(steps(certificate, "[fs]")), 0, certificate)
        # a whole input: the identity, the two bounds, and the route's own steps
        certificate = self.certified(ONE_TERM["a remainder above its divisor"])
        self.assertEqual(len(steps(certificate, "d")), 2, certificate)
        self.assertLessEqual(len(steps(certificate, "r")), 1, certificate)

    def test_a_divisor_that_is_zero_or_not_a_numeral_is_unsupported(self):
        for name, assertions in OTHER_DIVISORS.items():
            with self.subTest(input=name):
                source = source_of(assertions)
                self.assertIs(satisfiable(source), False, "the test's input is not unsatisfiable")
                result = verified(source, clause_log(source))
                self.assertFalse(result["accepted"], "accepted with a divisor that is 0 or not a numeral")
                self.assertIsNone(result["certificate"], "the normalizer has to stop at the divisor")
                self.assertRegex(result["detail"], r"unsupported divisor of (div|mod)")

    def test_value_of_div_and_mod_is_euclidean_division(self):
        """The soundness proof builds with the two node kinds, their values are Euclidean
        quotient and remainder, and the theorems keep their three axioms."""
        import lean_test_support
        lean_proof_checker.build_z3check("Z3Checker.Proof")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "DivMod.lean"
            path.write_text(SEMANTICS, encoding="utf-8")
            result = lean_test_support.run_check_lean(path, timeout=300)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output[-3000:])
        for theorem in ("check_sound", "check_unsat"):
            self.assertIn("'Z3Checker.%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % theorem,
                          " ".join(output.split()))


if __name__ == "__main__":
    unittest.main()
