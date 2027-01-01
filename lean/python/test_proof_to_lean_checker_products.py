"""The verified checker z3check on inputs with a product of two terms (nonlinear arithmetic).

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. Until iteration 183 the normalizer read a product only when
all its factors but one were numerals and stopped at any other with "nonlinear product", so
nothing of such an input was checked. In the Lean Proof Checker that was FAIL for `log nla / Int, binary`
(log-nla/prime-product), the one class of the verified route that failed. Now a product of Int
terms is a node of the graph (`prod`), and the checker has a step for an equality multiplied by
a term (`m`).

What Z3 logs over a product (* x y):

- arithmetic lemmas in which the product is a term like any other (hints farkas, bound, cut,
  implied-eq, euf): `(* x y) >= 4` and `(* x y) <= 3` refute each other whatever a product is.
  Z3 writes the factors in an order of its own, takes a numeral factor out ((* 2 x y) = 4 is
  logged as (* x y) = 2) and flattens a product of products;
- a factor with a value, the hint `nla` with a polynomial refutation and no premise:

      (not (= x 2))  or  (= (+ (* x y) (* (- 2) y)) 0)

  the equality x - 2 = 0 multiplied by y. Z3 logs it when its search fixes x (7 = x * y with x
  and y between 1 and 7: one lemma for each value of x that it tries);
- the same fact as a congruence of `*`, the hint `euf` with a `cc` or `comm` term:

      (not (= x 2))  or  (= (* x y) (* 2 y))          (not (= x z))  or  (= (* x y) (* y z))

  when the input asserts x = 2, or x = z;
- lemmas this module does not ask for: products of two bounds (hint `nla` with premises),
  `nla-unsupported` (no refutation in the hint), `nlsat-assumed` (a clause Z3 assumes), and
  `cut` lemmas whose premises do not imply them without a product of bounds.

So the route needs products read, as terms of their own with the product of the factors'
values for a value, and a step of the checker for an equality multiplied by a term. Reading a
product as a term of which nothing is known would be sound and would certify only the first
kind of lemma.

What the tests assert:
- products are read: whole inputs whose refutation is linear in the products certify (the
  normalizer leaves no obligation, z3check derives the empty clause, refcheck.py reads the
  certificate the same way), with the factors in two orders, three factors, a numeral among
  the factors, a square, and an application, an ite or a quotient as a factor. A product is not
  read as something else: satisfiable inputs are not accepted with the clause log of the
  unsatisfiable input that a wrong reading would make of them (a product as one of its
  factors, as their sum, without one factor, without its numeral, without its sign). A product
  of integers is an integer (5 * x * y is not between 1 and 4) and a product of reals is not:
  a log that rounds the bounds of a Real product is not accepted;
- products of Real terms stay outside: the checker's theorem is about rational values of the
  Real terms (lean/Z3Checker/README.md, "What the theorem does not cover"), which loses nothing
  for linear constraints and is not enough for a product of two reals: u * u = 2 has a real
  solution and no rational one. Until the theorem is about the reals, an input with such a
  product is not to be accepted, unsatisfiable or not;
- a product with a factor that has a value, or that equals another term: whole inputs whose
  log has the lemma above certify. Each is satisfiable when a product is a term of which
  nothing is known, so the lemma is what the refutation rests on. Certificates of these inputs
  with one node line changed into a satisfiable problem (another value, a bound or a
  disequality for the equality, an equality that says nothing or is about another factor) are
  refused by z3check and by refcheck.py;
- the step is that lemma and nothing more. Z3's lemma of 7 = x * y, written by hand with the
  hint of Z3's own log, is accepted; clauses that are no such lemma are not, each with a
  satisfiable input, under that hint and as a congruence: another value, another factor,
  another product, a bound or a disequality for the equality, no premise, a premise about
  another variable, the conclusion negated or a bound, the constant not multiplied, a square
  for the product, a factor left out, a sign;
- every input with one assertion left out is satisfiable and is not accepted with the whole
  input's clause log.

Before the fix every test failed at its first input ("nonlinear product"). The refusals passed
before the fix for the wrong reason (nothing over a product was read); they are here for what
the fix adds.

Out of this module's reach, and not asserted: the other lemmas of Z3's nonlinear solver listed
above (so 7 = x * y itself does not certify: its log has `cut` lemmas that need a product of
two bounds); division by a term, powers; a product of sums that Z3 multiplies out.
"""

import re
import sys
import unittest

import z3

import lean_proof_checker
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import negated
from test_proof_to_lean_checker_congruence import node_lines, with_node
from test_proof_to_lean_checker_cut import asserted_nodes, changed, reference, z3check
from test_proof_to_lean_checker_sorts import satisfiable, source_of, variable_node

DECLARATIONS = """
(declare-const p Bool)
(declare-const x Int) (declare-const y Int) (declare-const z Int) (declare-const w Int)
(declare-const u Real) (declare-const v Real) (declare-const t Real)
(declare-fun f (Int) Int)
"""

# Refutations that are linear in the products: no lemma of the nonlinear solver in the log.
READ = {
    "one product twice": ["(= (* x y) 4)", "(= (* x y) 5)"],
    "bounds on a product": ["(>= (* x y) 4)", "(<= (* x y) 3)"],
    "a product in a sum": ["(>= (+ (* x y) z) 4)", "(<= (* x y) 3)", "(<= z 0)"],
    "the factors in another order": ["(not (= (* x y) (* y x)))"],
    "three factors": ["(= (* x y z) 4)", "(= (* z y x) 5)"],
    "a product of a product": ["(= (* x (* y z)) 4)", "(= (* (* x y) z) 5)"],
    "a numeral among the factors": ["(= (* 2 x y) 4)", "(= (* x y) 5)"],
    "a square": ["(< (* x x) 3)", "(> (* x x) 5)"],
    "a product of integers is an integer": ["(> (* 5 x y) 1)", "(< (* 5 x y) 4)"],
    "an application as a factor": ["(> (* x (f y)) 3)", "(< (* (f y) x) 2)"],
    "two products": ["(= (* x y) (+ (* x z) 1))", "(= (* x y) (* x z))"],
    "an ite as a factor": ["(> (* x (ite p y z)) 3)", "(< (* x (ite p y z)) 2)"],
    "a quotient as a factor": ["(> (* x (div y 2)) 3)", "(< (* (div y 2) x) 2)"],
}

# Unsatisfiable inputs with a product of two Real terms. z3check's theorem (check_unsat) says
# that no assignment of rationals to the Real terms satisfies the assertions; for these inputs
# that is less than what SMT-LIB's unsat says ("a Real square": each assertion alone has real
# solutions and no rational one). They are not to be accepted while that is the theorem.
REALS = {
    "a Real product": ["(> (* u v) 2.5)", "(< (* u v) 1.0)"],
    "a fraction among the factors": ["(= (* 0.5 u v) 1.0)", "(> (* u v) 2.0)"],
    "a Real square": ["(= (* u u) 2.0)", "(= (* u u) 3.0)"],
    "a Real factor with a value": ["(= u 2.0)", "(not (= (* u v) (* 2.0 v)))"],
    "a Real product in a sum": ["(= u 0.5)", "(> (+ (* u v) t) 1.0)", "(< (+ (* 0.5 v) t) 1.0)"],
}

# A product read as something else. (assertions, the assertions that reading would make of
# them, a model of the first): the first are satisfiable, the second unsatisfiable, and the
# clause log of the second is what the first is checked against.
MISREAD = [
    (["(> (* x y) 5)", "(< x 3)"], ["(> x 5)", "(< x 3)"], "a product as its first factor: x = 2, y = 3"),
    (["(> (* x y) 5)", "(< y 3)"], ["(> y 5)", "(< y 3)"], "a product as its last factor: x = 3, y = 2"),
    (["(= (* x y) 6)", "(= (+ x y) 5)"], ["(= (+ x y) 6)", "(= (+ x y) 5)"],
     "a product as the sum of its factors: x = 2, y = 3"),
    (["(= (* x y) 4)", "(= (* x z) 5)"], ["(= (* x y) 4)", "(= (* x y) 5)"],
     "two products with one factor in common as one: x = 1, y = 4, z = 5"),
    (["(= (* x y z) 10)", "(= (* x y) 5)"], ["(= (* x y) 10)", "(= (* x y) 5)"],
     "the third factor left out: x = 1, y = 5, z = 2"),
    (["(= (* 2 x y) 4)", "(= (* x y) 2)"], ["(= (* x y) 4)", "(= (* x y) 2)"],
     "the numeral among the factors left out: x = 1, y = 2"),
    (["(= (* (- x) y) 4)", "(= (* x y) (- 4))"], ["(= (* x y) 4)", "(= (* x y) (- 4))"],
     "the sign of a factor left out: x = 1, y = -4"),
    (["(= (* x x) 9)", "(< x 3)"], ["(= x 9)", "(< x 3)"], "a square as its factor: x = -3"),
    (["(= (* x (f y)) 6)", "(= (* x y) 5)"], ["(= (* x y) 6)", "(= (* x y) 5)"],
     "an application as its argument: x = 1, y = 5, f(5) = 6"),
]

# A product of reals is no integer: u * v may lie between 1/5 and 4/5 (u = 1/2, v = 1), where
# no product of two integers does ("a product of integers is an integer" above, whose log this
# is with the bounds of that row divided by 5). The log claims the contradiction that the
# rounded bounds of an Int-valued term would be. (Refused with REALS for now; the row is for a
# checker that reads Real products.)
BETWEEN = ["(> (* u v) 0.2)", "(< (* u v) 0.8)"]
BETWEEN_FORGED_LOG = """
(declare-fun u () Real)
(declare-fun v () Real)
(define-const $1 Real (* u v))
(define-const $2 Bool (<= $1 0.2))
(assume (not $2))
(define-const $3 Bool (>= $1 0.8))
(assume (not $3))
(declare-fun farkas (Int Bool Int Bool) Proof)
(define-const $4 Proof (farkas 1 (not $2) 1 (not $3)))
(infer $4)
"""

# A factor with a value, or equal to another term: each log has the lemma that multiplies the
# equality by the other factor (hint euf with a cc or comm term over `*`).
FIXED = {
    "a factor with a value": ["(= x 2)", "(not (= (* x y) (* 2 y)))"],
    "the factors in another order": ["(= x 2)", "(not (= (* y x) (* 2 y)))"],
    "a negative value": ["(= x (- 2))", "(not (= (* x y) (* (- 2) y)))"],
    "a product in a sum": ["(= y 3)", "(> (+ (* x y) z) 10)", "(<= (+ (* 3 x) z) 10)"],
    "a square": ["(= x 3)", "(not (= (* x x) (* 3 x)))"],
    "an application as the other factor": ["(= x 2)", "(not (= (* x (f y)) (* 2 (f y))))"],
    "a factor equal to a variable": ["(= x z)", "(not (= (* x y) (* z y)))"],
    "a factor equal to an application": ["(= x (f z))", "(not (= (* x y) (* (f z) y)))"],
    "a bound over two products": ["(= x w)", "(> (* x y) (* w y))"],
}


def equation(certificate, one, other):
    """The asserted node (= one other) or (= other one) over two constants."""
    wanted = sorted([str(variable_node(certificate, one)), str(variable_node(certificate, other))])
    reached = asserted_nodes(certificate)
    found = [node for node, (kind, args, _) in node_lines(certificate).items()
             if kind == "=" and sorted(args) == wanted and node in reached]
    assert len(found) == 1, "%d asserted equalities of %s and %s:\n%s" % (len(found), one, other, certificate)
    return found[0]


def about(certificate, one, other, new):
    """The certificate with the asserted equality of `one` and `other` an equality of `new` and
    `other`."""
    old, wanted = str(variable_node(certificate, one)), str(variable_node(certificate, new))
    return with_node(certificate, equation(certificate, one, other),
                     lambda kind, args: (kind, [wanted if arg == old else arg for arg in args]))


def related(certificate, one, other, kind):
    """The certificate with the asserted equality of `one` and `other` the relation `kind` of
    the two, `one` first."""
    sides = [str(variable_node(certificate, one)), str(variable_node(certificate, other))]
    return with_node(certificate, equation(certificate, one, other), lambda _, args: (kind, sides))


def another_value(certificate, old, new):
    """The certificate with the numeral node `old` the numeral `new`. The numeral of the asserted
    equality is that node; the other side's (* old T) is to stay what it is, a node `* old T`
    with the numeral in its own line (the node kind `* Q A` of z3cert.py)."""
    assert re.search(r"(?m)^n \d+ \* %d \d+$" % old, certificate), \
        "no node `* %d A` in the certificate:\n%s" % (old, certificate)
    return changed(certificate, (r"k %d$" % old, "k %d" % new))


# Certificates of satisfiable problems, made from the certificate of an input of FIXED by
# rewriting one node line: (input, what is changed, the change, a model of the changed problem).
# Only the line of a numeral or of an asserted relation of two variables changes, so this does
# not depend on how the fix writes a product or its step.
CHANGED = [
    ("a factor with a value", "the numeral 2 of (= x 2) is 3", lambda c: another_value(c, 2, 3),
     "x = 3, y = 1: the products are 3 and 2"),
    ("a square", "the numeral 3 of (= x 3) is 2", lambda c: another_value(c, 3, 2),
     "x = 2: the square is 4 and 3 * x is 6"),
    ("the factors in another order", "the numeral 2 of (= x 2) is 3", lambda c: another_value(c, 2, 3),
     "x = 3, y = 1: the products are 3 and 2"),
    ("a factor equal to a variable", "(= x z) is (= x x)", lambda c: about(c, "z", "x", "x"),
     "x = 1, z = 2, y = 1"),
    ("a factor equal to a variable", "(= x z) is (<= x z)", lambda c: related(c, "x", "z", "<="),
     "x = 1, z = 2, y = 1"),
    ("a factor equal to a variable", "(= x z) is (distinct x z)", lambda c: related(c, "x", "z", "distinct"),
     "x = 1, z = 2, y = 1"),
    ("a factor equal to a variable", "(= x z) is (= y z)", lambda c: about(c, "x", "z", "y"),
     "the equality is about the other factor: y = z = 1, x = 2"),
    ("a bound over two products", "(= x w) is (<= x w)", lambda c: related(c, "x", "w", "<="),
     "x = 1, w = 2, y = -1: the products are -1 and -2"),
    ("a bound over two products", "(= x w) is (= y w)", lambda c: about(c, "x", "w", "y"),
     "the equality is about the other factor: y = w = 1, x = 2"),
]

# 7 is no product of two integers between 1 and 7: Z3's log has the lemma GENUINE for each
# value of x that it tries, with a hint `nla` that has no premise.
PRIME = ["(= (* x y) 7)", "(> x 1)", "(> y 1)", "(< x 7)", "(< y 7)"]
# (premises, the clause): the equality x - 2 = 0 multiplied by y, as Z3 writes it.
GENUINE = ([], ["(not (= x 2))", "(= (+ (* x y) (* (- 2) y)) 0)"])
# (premises, the clause, a model of the premises and the negated clause): no such lemma.
FORGED = [
    ([], ["(not (= x 2))", "(= (+ (* x y) (* (- 3) y)) 0)"], "another value: x = 2, y = 1"),
    ([], ["(not (= x 2))", "(= (+ (* x y) (* (- 2) z)) 0)"], "another factor: x = 2, y = 1, z = 0"),
    ([], ["(not (= x 2))", "(= (+ (* z y) (* (- 2) y)) 0)"], "another product: x = 2, z = 1, y = 1"),
    ([], ["(not (<= x 2))", "(= (+ (* x y) (* (- 2) y)) 0)"], "a bound for the equality: x = 1, y = 1"),
    ([], ["(= x 2)", "(= (+ (* x y) (* (- 2) y)) 0)"], "a disequality for the equality: x = 1, y = 1"),
    ([], ["(= (+ (* x y) (* (- 2) y)) 0)"], "no premise: x = 1, y = 1"),
    (["(= z 2)"], ["(= (+ (* x y) (* (- 2) y)) 0)"], "a premise of the input about another variable: x = 1, y = 1"),
    ([], ["(not (= z 2))", "(= (+ (* x y) (* (- 2) y)) 0)"], "a premise about another variable: z = 2, x = 1, y = 1"),
    ([], ["(not (= x 2))", "(not (= (+ (* x y) (* (- 2) y)) 0))"], "the conclusion negated: x = 2, y = 0"),
    ([], ["(not (= x 2))", "(>= (+ (* x y) (* (- 2) y)) 1)"], "a bound for the conclusion: x = 2"),
    ([], ["(not (= x 2))", "(= (+ (* x y) (- 2)) 0)"], "the constant not multiplied: x = 2, y = 0"),
    ([], ["(not (= x 2))", "(= (+ (* x y) (* 2 y)) 0)"], "the sign of the value: x = 2, y = 1"),
    ([], ["(not (= x 2))", "(= (+ (* x x) (* (- 2) y)) 0)"], "a square for the product: x = 2, y = 0"),
    ([], ["(not (= x 2))", "(= (+ (* x y z) (* (- 2) y)) 0)"], "a factor left out of one side: x = 2, y = 1, z = 2"),
    ([], ["(not (= x 2))", "(= (+ (* x y) (* (- 2) y) 1) 0)"], "a constant more: x = 2"),
    ([], ["(not (= x 2))", "(= (* x y) (* 3 y))"], "another value, as a congruence: x = 2, y = 1"),
    ([], ["(not (= x 2))", "(= (* x y) (* 2 z))"], "another factor, as a congruence: x = 2, y = 1, z = 0"),
    ([], ["(not (<= x 2))", "(= (* x y) (* 2 y))"], "a bound, as a congruence: x = 1, y = 1"),
    ([], ["(not (= x z))", "(= (* x y) (* z w))"], "two factors that differ: x = z = 1, y = 1, w = 2"),
    ([], ["(not (= u 1.5))", "(= (+ (* u v) (* (- 2.5) v)) 0.0)"], "another value over the reals: u = 3/2, v = 1"),
]
LOG_DECLARATIONS = """
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(declare-fun w () Int)
(declare-fun u () Real)
(declare-fun v () Real)
"""


def nla_hint(log):
    """The lines that declare and define, as `$1`, the hint of the first lemma of a clause log
    with the hint `nla` and no premise: Z3's own text, a polynomial refutation in a quoted
    symbol."""
    match = re.search(r"\(define-const \$\d+ Proof \(nla (\|\(polynomial-refutation [^|]*\|)\)\)", log)
    assert match, "the clause log has no nla lemma without premises:\n" + log
    refutation = match.group(1)
    return ["(declare-fun nla (Proof) Proof)", "(declare-fun %s () Proof)" % refutation,
            "(define-const $1 Proof (nla %s))" % refutation]


def congruence_hint(clause):
    """The lines of a hint `euf` for a clause whose last literal is an equality, as Z3 writes a
    congruence: the negated equality, the premises, and a cc term of the equality."""
    lines = ["(declare-fun euf (%s Proof) Proof)" % " ".join("Bool" for _ in clause), "(declare-fun cc (Bool) Proof)",
             "(define-const $2 Proof (cc %s))" % clause[-1]]
    stated = ["(not %s)" % clause[-1]] + [negated(literal) for literal in clause[:-1]]
    return lines + ["(define-const $1 Proof (euf %s $2))" % " ".join(stated)]


def lemma_log(premises, clause, hint):
    """A clause log written by hand, as Z3 writes a theory lemma: the input asserts the premises
    and the negation of each literal of the clause; the log assumes them, infers the clause with
    the hint `$1` that the lines `hint` define, and ends with the empty clause by unit
    propagation."""
    lines = [LOG_DECLARATIONS.strip()]
    lines += ["(assume %s)" % premise for premise in premises]
    lines += ["(assume %s)" % negated(literal) for literal in clause]
    lines += hint
    lines.append("(infer %s $1)" % " ".join(clause))
    lines += ["(declare-fun rup () Proof)", "(infer rup)"]
    return "\n".join(lines) + "\n"


def lemma_source(premises, clause):
    return source_of(premises + [negated(literal) for literal in clause], DECLARATIONS)


def without_products(source):
    """Whether the input has a model when each of its products of two or more terms that are
    no numerals is a constant of its own, a term of which nothing is known."""
    context = z3.Context()
    assertions = z3.parse_smt2_string(source, ctx=context)
    names, done = {}, {}

    def numeral(term):
        return z3.is_int_value(term) or z3.is_rational_value(term) or (
            z3.is_app_of(term, z3.Z3_OP_UMINUS) and numeral(term.arg(0)))

    def opaque(term):
        key = term.get_id()
        if key not in done:
            arguments = [opaque(child) for child in term.children()]
            factors = [child for child in term.children() if not numeral(child)]
            if z3.is_mul(term) and len(factors) >= 2:
                text = term.sexpr()
                if text not in names:
                    names[text] = z3.Const("product!%d" % len(names), term.sort())
                done[key] = names[text]
            else:
                done[key] = term.decl()(*arguments) if arguments else term
        return done[key]

    solver = z3.Solver(ctx=context)
    solver.add(*[opaque(assertion) for assertion in assertions])
    assert names, "the input has no product:\n" + source
    return solver.check() == z3.sat


# Certificates written by hand, for the two checkers alone. A refutation that needs no product
# (p and not p) with one product node more: (what the factor is, the nodes after `bv p`, `! 0`).
# A product with a factor that is not integer-valued is no node of the checker's graph, and no
# step of a certificate that has one is accepted.
NO_INTEGER = [
    ("a Real variable", ["rv u", "prod 2 2"]),
    ("a Real variable and an Int one", ["rv u", "iv x", "prod 2 3"]),
    ("a Real-valued application", ["iv x", "fr 0 2 ; g", "prod 2 3"]),
    ("a fraction", ["iv x", "k 1/2", "prod 2 3"]),
    ("the half of a variable", ["iv x", "* 1/2 2", "prod 2 3"]),
    ("a formula", ["iv x", "prod 0 2"]),
    ("a product that has such a factor", ["iv x", "rv u", "prod 2 3", "prod 2 4"]),
]
INTEGER = ["iv x", "iv y", "prod 2 3", "fi 0 2 ; g", "prod 3 5", "prod 2 4"]


def beside_a_refutation(nodes):
    lines = ["n %d %s" % (number, node) for number, node in enumerate(["bv p", "! 0"] + nodes)]
    return "\n".join(["z3cert 1"] + lines + ["A 0", "A 1", "a 0 0 1", "a 1 1 -1", "r 2  ; 0 1"]) + "\n"


# x = 2 and x * y != 2 * y with the product step written by hand: `m ID LITS ; T W`, T the node
# of y and W the node of x * y.
STEP = """z3cert 1
n 0 iv x
n 1 iv y
n 2 k 2
n 3 = 0 2
n 4 prod 0 1
n 5 * 2 1
n 6 = 4 5
n 7 ! 6
n 8 iv z
n 9 prod 1 8
A 3
A 7
a 0 0 4
a 1 1 -7
m 2 -4 7 ; 1 4
r 3  ; 0 1 2
"""
# (what is wrong, the line, its replacement): no product step, and a satisfiable problem where
# a node line changes (the step's own line changes nothing of the problem).
NO_STEP = [
    ("the term is the other factor", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 0 4"),
    ("the term is a third variable", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 8 4"),
    ("the node named is another product", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 1 9"),
    ("the node named is no product", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 1 1"),
    ("no product node is named", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 1"),
    ("a product node too many", "m 2 -4 7 ; 1 4", "m 2 -4 7 ; 1 4 4"),
    ("the premise is not in the clause", "m 2 -4 7 ; 1 4", "m 2 7 ; 1 4"),
    ("the product is a square: x = 2, y = 0", "n 4 prod 0 1", "n 4 prod 0 0"),
    ("the product is of y and z: x = 2, y = 1, z = 0", "n 4 prod 0 1", "n 4 prod 1 8"),
    ("the value is 3: x = 3, y = 1", "n 2 k 2", "n 2 k 3"),
    ("the premise is a bound: x = 1, y = 1", "n 3 = 0 2", "n 3 <= 0 2"),
    ("the factor is a Real variable", "n 0 iv x", "n 0 rv x"),
]

REFUSED = "refused: a product with a factor that is not integer-valued"

# An Int product with a factor that a Real term of the input has the form of: (ite p 1 2) and
# (ite p 1.0 2.0) are one node of the graph, which keeps for it the sort of whichever is read
# first. Whether a product is one of Int terms is not a matter of the order of the assertions:
# each row is tried as written, the Real term first, and with its first assertion last.
SHARED = {
    "an ite of numerals as a factor": ["(= u (ite p 1.0 2.0))", "(> (* (ite p 1 2) x) 3)", "(< (* x (ite p 1 2)) 2)"],
    "two such factors": ["(= u (+ (ite p 1.0 2.0) (ite p 3.0 4.0)))", "(> (* (ite p 1 2) (ite p 3 4) x) 3)",
                         "(< (* x (ite p 3 4) (ite p 1 2)) 2)"],
    "the other factor has a value": ["(= u (ite p 1.0 2.0))", "(= x 2)",
                                     "(not (= (* x (ite p 1 2)) (* 2 (ite p 1 2))))"],
}
# And the other way round, an unsatisfiable input with a product of two Real terms, one of
# them of the form of an Int term read before: refused as every product of Real terms is, with
# the message that says so (the Lean Proof Checker files the input as outside the fragment by it).
SHARED_REALS = {
    "a Real product with a factor an Int term has the form of":
        ["(> (* (ite p 1 2) x) 3)", "(< (* x (ite p 1 2)) 2)", "(> (* (ite p 1.0 2.0) u) 1.0)"],
}
# A log is not trusted with the sort of a product either: one line more in Z3's own log of an
# input without a product, a product of two Real variables declared as an Int term.
NO_PRODUCT = ["(> u 1.0)", "(< u 0.0)"]
DECLARED_INT = "(declare-fun v () Real)\n(define-const $900 Int (* u v))\n"


def shortened_log(clause, hint):
    """A clause log written by hand as `lemma_log` writes it, with the lemma logged without its
    first literal: the input asserts the negation of that literal, so the literal is false, and
    the hint still lists what it negates."""
    lines = [LOG_DECLARATIONS.strip()]
    lines += ["(assume %s)" % negated(literal) for literal in clause]
    lines += hint
    lines.append("(infer %s $1)" % " ".join(clause[1:]))
    lines += ["(declare-fun rup () Proof)", "(infer rup)"]
    return "\n".join(lines) + "\n"


class CheckerProductTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, log):
        """The certificate of an input that the verified route accepts."""
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        self.assertTrue(reference(result["certificate"]), "refcheck.py does not accept the certificate z3check "
                        "accepts:\n" + result["certificate"])
        return result["certificate"]

    def not_accepted(self, source, log, model):
        self.assertTrue(satisfiable(source), "the row is to be a satisfiable input (%s):\n%s" % (model, source))
        result = verified(source, log)
        self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s\nclause log:\n%s"
                         % (model, result["detail"], result["certificate"], log))

    def certified_inputs(self, inputs, lemma):
        """{name: certificate} of the inputs that certify; a subtest fails for each one that does
        not, and for each satisfiable input made by leaving one assertion out that is accepted
        with the whole input's clause log. With `lemma` each input is to need a product lemma:
        it has a model when its products are terms of which nothing is known."""
        certificates, weakened = {}, 0
        for name, assertions in inputs.items():
            source = source_of(assertions, DECLARATIONS)
            log = clause_log(source)
            with self.subTest(name):
                self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                self.assertNotRegex(log, r"Proof\s+\((nla|nla-unsupported|nlsat-assumed) ",
                                    "the clause log has a lemma of the nonlinear solver that this test does "
                                    "not ask for:\n" + log)
                if lemma:
                    self.assertTrue(without_products(source), "the input is unsatisfiable whatever a product is")
                    self.assertRegex(log, r"Proof \((cc|comm) ", "the clause log has no congruence:\n" + log)
                certificates[name] = self.certified(source, log)
            for index, left_out in enumerate(assertions):
                weaker = source_of(assertions[:index] + assertions[index + 1:], DECLARATIONS)
                if not satisfiable(weaker):
                    continue
                weakened += 1
                with self.subTest(name, without=left_out):
                    self.not_accepted(weaker, log, "one assertion left out")
        self.assertGreaterEqual(weakened, 2 * len(inputs) - 2, "too few satisfiable variants were tried")
        return certificates

    def test_products_are_terms_of_their_own(self):
        certificates = self.certified_inputs(READ, lemma=False)
        for assertions, misread, model in MISREAD:
            with self.subTest(misread=model):
                wrong = source_of(misread, DECLARATIONS)
                self.assertFalse(satisfiable(wrong), "the misread row is to be unsatisfiable")
                self.not_accepted(source_of(assertions, DECLARATIONS), clause_log(wrong), model)
        with self.subTest("a product of reals is no integer"):
            self.not_accepted(source_of(BETWEEN, DECLARATIONS), BETWEEN_FORGED_LOG, "u = 1/2, v = 1")
        for name, assertions in REALS.items():
            with self.subTest(reals=name):
                source = source_of(assertions, DECLARATIONS)
                self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                result = verified(source, clause_log(source))
                self.assertFalse(result["accepted"], "an input with a product of two Real terms is accepted; "
                                 "z3check's theorem is about rational values of the Real terms: %s\n%s"
                                 % (result["detail"], result["certificate"]))
        self.assertEqual(sorted(certificates), sorted(READ))

    def test_a_product_with_an_equal_factor(self):
        certificates = self.certified_inputs(FIXED, lemma=True)
        for name, what, change, model in CHANGED:
            with self.subTest(changed=name, what=what):
                self.assertIn(name, certificates, "the input is not certified")
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s; %s): %s\n%s"
                                 % (what, model, summary, certificate))
                self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s; %s)\n%s"
                                 % (what, model, certificate))
        self.assertEqual(sorted(certificates), sorted(FIXED))

    def test_product_lemmas_are_checked(self):
        prime = clause_log(source_of(PRIME, DECLARATIONS))
        hint = nla_hint(prime)
        premises, clause = GENUINE
        with self.subTest("Z3's lemma"):
            self.assertFalse(satisfiable(lemma_source(premises, clause)))
            self.certified(lemma_source(premises, clause), lemma_log(premises, clause, hint))
        for premises, clause, model in FORGED:
            hints = [("nla", hint)]
            if clause[-1].startswith("(= "):
                hints.append(("euf", congruence_hint(clause)))
            for kind, lines in hints:
                with self.subTest(forged=model, hint=kind):
                    self.not_accepted(lemma_source(premises, clause), lemma_log(premises, clause, lines), model)

    def test_the_checkers_on_certificates_written_by_hand(self):
        """z3check and refcheck.py alone, with no normalizer before them: the product step as
        the certificate format states it, and the refusal of a certificate with a product
        that has a factor which is not integer-valued."""
        def both(certificate):
            accepted, summary = z3check(certificate)
            self.assertEqual(accepted, reference(certificate), "z3check and refcheck.py differ (%s):\n%s"
                             % (summary, certificate))
            return accepted

        self.assertTrue(both(beside_a_refutation(INTEGER)), "products of integer-valued terms are refused")
        for what, nodes in NO_INTEGER:
            with self.subTest(factor=what):
                self.assertFalse(both(beside_a_refutation(nodes)),
                                 "a certificate with a product of a factor that is no integer is accepted")
        with self.subTest("a product of one factor"):
            accepted, summary = z3check(beside_a_refutation(["iv x", "prod 2"]))
            self.assertFalse(accepted)
            self.assertIn("prod: two or more factors", summary)
            with self.assertRaisesRegex(ValueError, "prod: two or more factors"):
                reference(beside_a_refutation(["iv x", "prod 2"]))
        self.assertTrue(both(STEP), "the product step written by hand is refused")
        for what, line, replacement in NO_STEP:
            with self.subTest(step=what):
                self.assertEqual(STEP.count(line + "\n"), 1)
                self.assertFalse(both(STEP.replace(line + "\n", replacement + "\n")),
                                 "accepted with a step that is no product step, or a satisfiable problem")

    def test_the_refusal_of_a_product_is_said(self):
        """A certificate with a product that is not integer-valued is refused whole. Both
        checkers say why, and count alike: no step is looked at, all of them failed."""
        import refcheck
        for what, nodes in NO_INTEGER:
            with self.subTest(factor=what):
                certificate = beside_a_refutation(nodes)
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted)
                self.assertEqual(summary, "empty clause NOT derived; steps checked 0, failed 3, obligations 0; "
                                 + REFUSED)
                empty, steps = refcheck.check(certificate)
                self.assertFalse(empty)
                self.assertEqual(steps, {("a", False): 2, ("r", False): 1})
                self.assertEqual("refused: %s" % steps.refused, REFUSED)
        with self.subTest("products of integer-valued terms"):
            accepted, summary = z3check(beside_a_refutation(INTEGER))
            self.assertTrue(accepted, summary)
            self.assertNotIn("refused", summary)
            empty, steps = refcheck.check(beside_a_refutation(INTEGER))
            self.assertEqual((empty, steps, steps.refused), (True, {("a", True): 2, ("r", True): 1}, None))
        with self.subTest("a step that fails for another reason"):
            what, line, replacement = NO_STEP[0]
            certificate = STEP.replace(line + "\n", replacement + "\n")
            accepted, summary = z3check(certificate)
            self.assertFalse(accepted)
            self.assertRegex(summary, r"^empty clause NOT derived; steps checked \d+, failed [12], obligations 0$")
            self.assertIsNone(refcheck.check(certificate)[1].refused)

    def test_an_int_product_beside_a_real_term_of_the_same_form(self):
        """Whether a product is one of Int terms is read from the product: z3's sort of the
        term in the input, the sort the log declares for it. The graph's sorts of the factors
        do not say it: an Int and a Real term of one form are one node."""
        for name, assertions in SHARED.items():
            for order, ordered in (("the Real term first", assertions),
                                   ("the Real term last", assertions[1:] + assertions[:1])):
                source = source_of(ordered, DECLARATIONS)
                log = clause_log(source)
                with self.subTest(name, order=order):
                    self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                    self.assertIn(" prod ", self.certified(source, log))
                for index, left_out in enumerate(ordered):
                    weaker = source_of(ordered[:index] + ordered[index + 1:], DECLARATIONS)
                    if satisfiable(weaker):
                        with self.subTest(name, order=order, without=left_out):
                            self.not_accepted(weaker, log, "one assertion left out")
        for name, assertions in SHARED_REALS.items():
            for order, ordered in (("the Int terms first", assertions),
                                   ("the Int terms last", assertions[-1:] + assertions[:-1])):
                with self.subTest(reals=name, order=order):
                    source = source_of(ordered, DECLARATIONS)
                    self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                    result = verified(source, clause_log(source))
                    self.assertFalse(result["accepted"], "an input with a product of two Real terms is accepted")
                    self.assertIn("unsupported product of Real terms", result["detail"])
        with self.subTest("a log that declares a product of Real terms as an Int term"):
            source = source_of(NO_PRODUCT, DECLARATIONS)
            log = clause_log(source)
            declaration = "(declare-fun u () Real)\n"
            self.assertEqual(log.count(declaration), 1, log)
            self.certified(source, log)
            result = verified(source, log.replace(declaration, declaration + DECLARED_INT))
            self.assertFalse(result["accepted"], "accepted with a product of Real terms among the nodes:\n%s"
                             % result["certificate"])
            # the normalizer takes the log's word and writes the node; the checker does not
            self.assertRegex(result["certificate"], r"(?m)^n \d+ prod \d+ \d+$")
            self.assertTrue(result["detail"].endswith(REFUSED), result["detail"])
            self.assertFalse(reference(result["certificate"]))

    def test_a_product_lemma_logged_without_its_premise(self):
        """The congruence of `*` logged without the premise that the input asserts: the clause
        is the conclusion alone, and the hint lists the premise. The normalizer finds the
        product step for the literals of the hint and derives the logged clause from it by unit
        propagation (its second attempt for a lemma with the hint `euf`); a forged conclusion
        is not accepted that way either."""
        clause = ["(not (= x 2))", "(= (* x y) (* 2 y))"]
        with self.subTest("the lemma"):
            source = lemma_source([], clause)
            self.assertFalse(satisfiable(source))
            certificate = self.certified(source, shortened_log(clause, congruence_hint(clause)))
            steps = [line.split(" ; ")[0].split() for line in certificate.splitlines() if line[:2] in ("m ", "r ")]
            self.assertEqual([(step[0], len(step) - 2) for step in steps], [("m", 2), ("r", 1), ("r", 0)],
                             "not a product step for the hint's literals, then the logged clause:\n" + certificate)
        tried = 0
        for premises, forged, model in FORGED:
            if premises or len(forged) != 2 or not forged[-1].startswith("(= "):
                continue
            tried += 1
            with self.subTest(forged=model):
                self.not_accepted(lemma_source([], forged), shortened_log(forged, congruence_hint(forged)), model)
        self.assertGreaterEqual(tried, 8)


if __name__ == "__main__":
    unittest.main()
