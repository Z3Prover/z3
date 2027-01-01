"""The verified checker z3check on inputs that write arrays with `store`.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. Since array variables and `select` are read
(test_proof_to_lean_checker_arrays), the normalizer stops at the first `store` with "unsupported
operator: Store", so nothing is checked. In the Lean Proof Checker that is UNSUPPORTED for
`log array / Int, unit` (log-array/select-of-stored-array), a class the scripts route accepts.

What Z3 logs for a read of a stored array is a lemma with the hint `array`, an instance of one of
the two read-over-write axioms, and then what it logs over an uninterpreted function: congruences
of `select` (hint euf with `cc` terms), unit propagation, arithmetic over the elements.

    (select (store a i v) i) = v                                   the index written
    i = j  or  (select (store a i v) j) = (select a j)             another index

Z3 writes the first as a unit clause `(= v (select (store a i v) i))` with the hint
`(array (= (select (store a i v) i) v))`. It writes the second with the hint `(array (not (= i j))
(not (= (select (store a i v) j) (select a j))))`, and leaves `(= i j)` out of the clause when the
literal is false already: two numerals, or `(not (= i j))` asserted (the clause is then the one
equality, or the empty clause when that is denied too).

Reading `store` as one more function of which nothing is known would be sound and would certify
nothing here: the two axioms are what the refutations rest on. So the route needs `store` read
and a step of the checker for the two axioms.

What the tests assert:
- on whole inputs over arrays from Int to Int and over a declared sort, the normalizer justifies
  every step without an obligation, z3check derives the empty clause from its certificate, and
  refcheck.py reads that certificate the same way. Each clause log has a lemma with the hint
  `array` (but for the inputs of the third test, which need none);
- two sample files of z3test (QF_AUFLIA storecomm and swap, 1.1 and 1.9 kB) certify on their
  trimmed clause logs, which have 40 and 19 array axioms; each with one change that makes it
  satisfiable is not accepted with the same log;
- a satisfiable input is not accepted: every input with one assertion left out, checked against
  the clause log of the whole input; certificates of the inputs with one node line changed (an
  index equality that says nothing, a store that is no longer what a variable equals, a numeral
  index changed into the one written, a value that is no integer under an Int-valued read);
- the step is the two axioms and nothing more. Clause logs written by hand as Z3 writes them:
  those of axiom instances are accepted; those of clauses that are no instance are not, each
  with a satisfiable input: another index, another value, the array below instead of the store,
  the outer of two stores overlooked, no index literal, an index literal about other terms, or
  negated, or a bound, another array below, indices of an array of two indices crossed, one
  numeral twice, one index written two ways, and the negation of an axiom;
- `store` is read as what it is. A store is not its array, nor the store of another index, value
  or array: satisfiable inputs are not accepted with the clause log of the unsatisfiable input
  that such a reading would make of them. Functions named `store` and `select` that an input
  declares over a sort of its own are those functions: an input over them certifies when
  congruence is all it needs, beside the stores of an array sort too, and hand-written `array`
  lemmas over them are not accepted;
- (added with the fix) the axioms are those of a pair of functions that the certificate asserts
  to be a select and a store (a node `arr SEL STO` with an `A` line, which the `w` step names):
  a certificate without that assertion, with the two numbers exchanged or the store's number
  twice, with a step that names an input assertion or none, or with the store Real-valued is
  refused by z3check and by refcheck.py. The first is a satisfiable problem: of functions of
  which nothing is asserted, nothing follows;
- (added with the fix) what the checker's theorem says of arrays, checked by Lean against
  Z3Checker.Proof: check_unsat is stated as before, over every interpretation of the function
  symbols; an `arr` node holds exactly where its two symbols satisfy the two read-over-write
  axioms, written out; in a graph with such a node asserted, a read of a store at its index is
  the value written and a read at another index is the read of the array below; three `arr`
  nodes over two stores and two selects hold together under some interpretation (the assertion
  the route adds is satisfiable, `readOverWrite_model`, so the theorem is not empty for it). The
  proofs use no axiom beyond Lean's three.
- (added after the review) z3check itself refuses the forged lemmas. The normalizer asks the
  step's own test (refcheck.store_ok) before it writes a `w` step, so the forged hand-written
  lemmas above reach z3check without one. With that test answering yes to every clause, each
  forged lemma over a store of an array sort is a certificate with a `w` step for it: z3check
  and refcheck.py refuse every one;
- (added after the review) a Bool index. A read at the index written, or at one with the same
  truth value, certifies. A read at an index with the other truth value does not yet: the step
  tells two indices apart by their linear forms only, so the second axiom at a Bool index is a
  step the normalizer cannot justify (`array lemma not justified`), a refusal and no acceptance.

Before the fix every test fails at its first input ("unsupported operator: Store"). The
refusals pass before the fix for the wrong reason (nothing over a store is read); they are here
for what the fix adds.

Out of this module's reach, and not asserted: arrays with Real indices or elements, with two
indices, arrays of arrays (the prototype of the step certified them, state/iter-180); constant
arrays, `map` and lambdas (extensionality, Z3's `(_ array-ext 0)`, is read since iteration 185:
test_proof_to_lean_checker_extensionality); arrays with Bool elements. An index or a value Z3
rewrites is read as the input's since iteration 188: test_proof_to_lean_checker_respelled_arguments.
"""

import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import negated
from test_proof_to_lean_checker_congruence import node_lines, with_node
from test_proof_to_lean_checker_cut import asserted_nodes, changed, reference, z3check
from test_proof_to_lean_checker_sorts import relation, satisfiable, source_of, variable_node, variable_nodes

DECLARATIONS = """
(declare-sort U 0)
(declare-const A (Array Int Int)) (declare-const B (Array Int Int)) (declare-const C (Array Int Int))
(declare-const D (Array Int Int)) (declare-const M (Array Int Int Int))
(declare-const E (Array U U)) (declare-const F (Array U U))
(declare-const x Int) (declare-const y Int) (declare-const k Int) (declare-const v Int) (declare-const w Int)
(declare-const a U) (declare-const b U) (declare-const c U)
(declare-fun h ((Array Int Int)) Int)
"""

# Reads at the index written: each log has the first axiom (hint array, one equality).
WRITTEN = {
    "a numeral": ["(= B (store A x 1))", "(not (= (select B x) 1))"],
    "a variable": ["(= B (store A x v))", "(not (= (select B x) v))"],
    "an equal index": ["(= B (store A x v))", "(= x y)", "(not (= (select B y) v))"],
    "an equal value": ["(= B (store A x v))", "(= v w)", "(not (= (select B x) w))"],
    "a bound on the value": ["(= B (store A x 5))", "(< (select B x) 5)"],
    "an element as the index": ["(= B (store A (select A x) 7))", "(not (= (select B (select A x)) 7))"],
    "a sum as the index": ["(= B (store A (+ x y) v))", "(= k (+ x y))", "(not (= (select B k) v))"],
    "two values at one index": ["(= (store A x 1) (store A x 2))"],
    "a store over a store": ["(= B (store A x 1))", "(= C (store B x 2))", "(not (= (select C x) 2))"],
    "an array over a declared sort": ["(= F (store E a b))", "(not (= (select F a) b))"],
}

# Reads at another index: each log has the second axiom (hint array with two literals; the
# index literal is in the clause only for "either index" and "a sum over two cells").
BELOW = {
    "indices that differ": ["(not (= x y))", "(not (= (select (store A x 1) y) (select A y)))"],
    "a store with a name": ["(= B (store A x v))", "(not (= x y))", "(not (= (select B y) (select A y)))"],
    "an index above": ["(= B (store A x v))", "(< x y)", "(not (= (select B y) (select A y)))"],
    "two numerals": ["(= B (store A 1 v))", "(not (= (select B 2) (select A 2)))"],
    "two stores": ["(= B (store (store A x 1) y 2))", "(not (= x y))", "(not (= (select B x) 1))"],
    "three stores": ["(= B (store (store (store A 1 v) 2 w) 3 x))", "(not (= (select B 1) v))"],
    "a swap": ["(= B (store A x (select A y)))", "(= C (store B y (select A x)))", "(not (= x y))",
               "(not (= (select C x) (select A y)))"],
    "either index": ["(= B (store A x v))", "(not (= (select B y) v))", "(not (= (select B y) (select A y)))"],
    "equal arrays below": ["(= A B)", "(not (= (select (store A x 1) y) (select (store B x 1) y)))"],
    "a sum over two cells": ["(= B (store A x 1))", "(= C (store B y 2))", "(> (+ (select C x) (select C y)) 4)"],
    "an array over a declared sort": ["(= F (store E a c))", "(not (= a b))", "(not (= (select F b) (select E b)))"],
}

# Stores as terms: no read of a store, so no axiom; equalities and congruences over them.
TERMS = {
    "two stores of one array": ["(= B (store A x 1))", "(= C (store A x 1))", "(not (= B C))"],
    "a function of two stores": ["(= B (store A x 1))", "(= C (store A x 1))", "(not (= (h B) (h C)))"],
    "equal arguments": ["(= A B)", "(= x y)", "(not (= (h (store A x 1)) (h (store B y 1))))"],
}


def one_side_twice(certificate, left, right):
    """The certificate with the asserted (= left right) rewritten to (= left left)."""
    return with_node(certificate, relation(certificate, "=", left, right),
                     lambda kind, args: (kind, [args[0], args[0]]))


def equation_with(certificate, name):
    """The asserted node (= name T) or (= T name), T a term that is not a constant."""
    variables, reached = variable_nodes(certificate), asserted_nodes(certificate)
    wanted = str(variable_node(certificate, name))
    found = [node for node, (kind, args, _) in node_lines(certificate).items()
             if kind == "=" and node in reached and wanted in args
             and any(arg != wanted and int(arg) not in variables for arg in args)]
    assert len(found) == 1, "%d asserted equations of %s with a term:\n%s" % (len(found), name, certificate)
    return found[0]


def says_nothing(certificate, name):
    """The certificate with the asserted (= name T) rewritten to (= name name)."""
    wanted = str(variable_node(certificate, name))
    return with_node(certificate, equation_with(certificate, name), lambda kind, args: (kind, [wanted, wanted]))


def real_variable(certificate, name):
    """The certificate with the Int variable `name` a Real variable."""
    return with_node(certificate, variable_node(certificate, name), lambda kind, args: ("rv", args[:1]))


# Certificates of satisfiable problems, made from the certificate of an input above by rewriting
# one node line: (input, what is changed, the change, a model of the changed problem). Only the
# line of a variable, a numeral or an asserted relation changes, so this does not depend on how
# the fix writes a store or its steps.
CHANGED_WRITTEN = [
    ("an equal index", "(= x y) is (= x x)", lambda t: one_side_twice(t, "x", "y"),
     "x = 0, y = 1, v = 1, A is 0 everywhere"),
    ("an equal value", "(= v w) is (= v v)", lambda t: one_side_twice(t, "v", "w"), "v = 0, w = 1"),
    ("a variable", "(= B (store A x v)) is (= B B)", lambda t: says_nothing(t, "B"), "B is 0 everywhere, v = 1"),
    ("a store over a store", "(= C (store B x 2)) is (= C C)", lambda t: says_nothing(t, "C"), "C is 0 everywhere"),
    ("a variable", "v is a Real variable", lambda t: real_variable(t, "v"),
     "v = 1/2: the read is Int-valued in the certificate and so is not v"),
]
CHANGED_BELOW = [
    ("a store with a name", "(= B (store A x v)) is (= B B)", lambda t: says_nothing(t, "B"),
     "A and B differ at y"),
    ("an index above", "(< x y) is (<= x y)",
     lambda t: with_node(t, relation(t, "<", "x", "y"), lambda kind, args: ("<=", args)),
     "x = y, A is 0 there, v = 1"),
    ("two numerals", "the numeral 2 is 1", lambda t: changed(t, (r"k 2$", "k 1")),
     "the index read is the index written: A is 0 at 1, v = 1"),
    ("equal arrays below", "(= A B) is (= A A)", lambda t: one_side_twice(t, "A", "B"),
     "x = 0, y = 1, A is 0 at 1 and B is 1 there"),
    ("an array over a declared sort", "(= F (store E a c)) is (= F F)", lambda t: says_nothing(t, "F"),
     "E and F differ at b"),
]

# Clause logs written by hand, as Z3 writes an `array` lemma: the input asserts PREMISES and the
# negation of each literal of CLAUSE; the log assumes them, infers CLAUSE with the hint
# (array HINTED), and ends with the empty clause by unit propagation.
LOG_DECLARATIONS = """
(declare-fun A () (Array Int Int))
(declare-fun B () (Array Int Int))
(declare-fun M () (Array Int Int Int))
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun k () Int)
(declare-fun v () Int)
(declare-fun w () Int)
"""


def axiom_log(premises, clause, hinted, declarations=LOG_DECLARATIONS):
    lines = [declarations.strip()]
    lines += ["(assume %s)" % premise for premise in premises]
    lines += ["(assume %s)" % negated(literal) for literal in clause]
    lines.append("(declare-fun array (%s) Proof)" % " ".join("Bool" for _ in hinted))
    lines.append("(define-const $1 Proof (array %s))" % " ".join(hinted))
    lines.append("(infer %s $1)" % " ".join(clause))
    lines += ["(declare-fun rup () Proof)", "(infer rup)"]
    return "\n".join(lines) + "\n"


def hints(premises, clause):
    """The hints to try on a clause that is no axiom: the negated literals with the premises (as
    Z3 writes the second axiom), the literals themselves, and for one equality the equality with
    its sides exchanged (as Z3 writes the first axiom)."""
    out = [premises + [negated(literal) for literal in clause], list(clause)]
    if len(clause) == 1 and clause[0].startswith("(= "):
        left, right = arguments(clause[0])[1:]
        out.append(["(= %s %s)" % (right, left)])
    return out


def arguments(term):
    """The head and the arguments of the term text `(head argument..)`."""
    parts, depth, start = [], 0, 1
    for position, character in enumerate(term):
        if character == "(":
            depth += 1
        elif character == ")":
            depth -= 1
        if (character == " " and depth == 1) or (character == ")" and depth == 0):
            parts.append(term[start:position])
            start = position + 1
    return parts


READ, BELOW_READ = "(select (store A x v) y)", "(select A y)"
# (premises, the clause, its hint): instances of the axioms, in the shapes of Z3's logs.
GENUINE_WRITTEN = [
    ([], ["(= v (select (store A x v) x))"], ["(= (select (store A x v) x) v)"]),
    ([], ["(= 7 (select (store B y 7) y))"], ["(= (select (store B y 7) y) 7)"]),
    ([], ["(= w (select (store (store A x v) y w) y))"], ["(= (select (store (store A x v) y w) y) w)"]),
]
GENUINE_BELOW = [
    ([], ["(= x y)", "(= %s %s)" % (READ, BELOW_READ)], ["(not (= x y))", "(not (= %s %s))" % (READ, BELOW_READ)]),
    (["(not (= x y))"], ["(= %s %s)" % (READ, BELOW_READ)], ["(not (= x y))", "(not (= %s %s))" % (READ, BELOW_READ)]),
    ([], ["(= (select (store A 1 v) 2) (select A 2))"], ["(not (= (select (store A 1 v) 2) (select A 2)))"]),
    ([], ["(= x y)", "(= (select (store (store A k 1) x v) y) (select (store A k 1) y))"],
     ["(not (= x y))", "(not (= (select (store (store A k 1) x v) y) (select (store A k 1) y)))"]),
]
# (premises, the clause, a model of the premises and the negated clause): no instance of an axiom.
FORGED_WRITTEN = [
    ([], ["(= 1 (select (store A x 1) y))"], "another index: x = 0, y = 1, A is 0 everywhere"),
    ([], ["(= 2 (select (store A x 1) x))"], "another numeral: the read is 1"),
    ([], ["(= w (select (store A x v) x))"], "another value: v = 0, w = 1"),
    ([], ["(= v (select (store A x v) (+ x 1)))"], "the next index: A is 0 there, v = 1"),
    (["(= B (store A x v))"], ["(= v (select A x))"], "the array below the store: A is 0 at x, v = 1"),
    (["(= B (store A x v))"], ["(= v (select B y))"], "a store with a name, another index: A is 0 at y, v = 1"),
    ([], ["(= v (select (store (store A x v) y w) x))"], "the outer store wrote w there: y = x, v = 0, w = 1"),
    ([], ["(= 1 (select (store M x y 1) y x))"], "the two indices exchanged: x = 0, y = 1, M is 0 at (1, 0)"),
    ([], ["(not (= v (select (store A x v) x)))"], "the negation of the axiom: every array is a model"),
]
FORGED_BELOW = [
    ([], ["(= %s %s)" % (READ, BELOW_READ)], "no index literal: y = x, A is 0 there, v = 1"),
    ([], ["(= x k)", "(= %s %s)" % (READ, BELOW_READ)], "a literal about another index: y = x, k = x + 1"),
    (["(not (= x k))"], ["(= %s %s)" % (READ, BELOW_READ)], "a premise about another index: y = x, k = x + 1"),
    ([], ["(not (= x y))", "(= %s %s)" % (READ, BELOW_READ)], "the index literal negated: y = x"),
    ([], ["(< x y)", "(= %s %s)" % (READ, BELOW_READ)], "a bound for the index literal: y = x"),
    ([], ["(= x y)", "(= %s (select B y))" % READ], "another array below: B is 5 everywhere, A is 0, x = 0, y = 1"),
    ([], ["(= x y)", "(= %s (select A x))" % READ], "the array below read at the index written: A is the identity"),
    ([], ["(= x y)", "(= %s v)" % READ], "the value written under the second axiom: x = 0, y = 1, v = 1, A is 0"),
    ([], ["(= x y)", "(not (= %s %s))" % (READ, BELOW_READ)], "the equality negated: every array is a model"),
    ([], ["(= x v)", "(= (select (store M x y 1) k v) (select M k v))"],
     "the first index written against the second index read: k = x = 0, v = y = 1, M is 0 everywhere"),
    ([], ["(= (select (store A 1 v) 1) (select A 1))"], "one numeral twice: A is 0 at 1, v = 1"),
    ([], ["(= (select (store A (+ x 1) v) (+ 1 x)) (select A (+ 1 x)))"],
     "one index written two ways: A is 0 there, v = 1"),
]

# A store read as something else. (assertions, the assertions that reading would make of them, a
# model of the first): the first are satisfiable, the second unsatisfiable, and the clause log
# of the second is what the first is checked against.
MISREAD = [
    (["(= B (store A x 1))", "(not (= (select B y) (select A y)))"],
     ["(= B A)", "(not (= (select B y) (select A y)))"], "a store as its array: y = x, A is 0 there"),
    (["(= B (store A x 1))", "(= C (store A x 2))", "(not (= (h B) (h C)))"],
     ["(= B (store A x 1))", "(= C (store A x 1))", "(not (= (h B) (h C)))"],
     "the value left out: h is 0 on B and 1 on C"),
    (["(= B (store A x 1))", "(= C (store A y 1))", "(not (= (h B) (h C)))"],
     ["(= B (store A x 1))", "(= C (store A x 1))", "(not (= (h B) (h C)))"],
     "the index left out: x = 0, y = 1, h is 0 on B and 1 on C"),
    (["(= B (store A x 1))", "(= C (store D x 1))", "(not (= (h B) (h C)))"],
     ["(= B (store A x 1))", "(= C (store A x 1))", "(not (= (h B) (h C)))"],
     "the array left out: A and D differ away from x, h is 0 on B and 1 on C"),
    (["(= B (store (store A x 1) y 2))", "(not (= (select B x) 1))"],
     ["(= B (store A x 1))", "(not (= (select B x) 1))"], "the outer store left out: y = x"),
    (["(= B (store A x 1))", "(not (= (select A x) 1))"],
     ["(= B (store A x 1))", "(not (= (select B x) 1))"], "the array for its store: A is 0 at x"),
]

# Functions named store and select that an input declares over a sort of its own: nothing is
# known of them. (what, assertions): unsatisfiable by congruence, they certify.
OWN = "(declare-sort T 0) (declare-fun store (T Int Int) T) (declare-fun select (T Int) Int)\n" \
    "(declare-const t T) (declare-const x Int) (declare-const y Int) (declare-const v Int)\n" \
    "(declare-const A (Array Int Int)) (declare-const B (Array Int Int))\n"
OWN_FUNCTIONS = [
    ("a congruence of the declared functions",
     ["(= x y)", "(not (= (select (store t x 1) x) (select (store t y 1) x)))"]),
    ("beside a store of an array sort",
     ["(= B (store A x v))", "(= x y)",
      "(not (= (+ (select B x) (select (store t x 1) x)) (+ v (select (store t y 1) x))))"]),
]
OWN_LOG = """
(declare-sort T 0)
(declare-fun store (T Int Int) T)
(declare-fun select (T Int) Int)
(declare-fun t () T)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun A () (Array Int Int))
"""
# (premises, the clause, a model): what would be an axiom instance over an array.
OWN_FORGED = [
    ([], ["(= 1 (select (store t x 1) x))"], "the declared select is 0 everywhere"),
    ([], ["(= x y)", "(= (select (store t x 1) y) (select t y))"],
     "the declared select is 0 on t and 1 on every other element"),
    (["(= (select (store A x 1) x) 1)"], ["(= 1 (select (store t x 1) x))"],
     "beside a read of an array store: the declared select is 0 everywhere"),
]
# A declared function `select` over the array sort and a Bool (Z3 accepts it), applied to a store.
OWN_SELECT = "(declare-fun select ((Array Int Int) Bool) Int)\n" \
    "(declare-const A (Array Int Int)) (declare-const x Int) (declare-const p Bool)\n"
OWN_SELECT_LOG = """
(declare-fun select ((Array Int Int) Bool) Int)
(declare-fun A () (Array Int Int))
(declare-fun x () Int)
(declare-fun p () Bool)
"""
OWN_SELECT_FORGED = [
    ([], ["(= 1 (select (store A x 1) p))"], "the declared function is 0 everywhere"),
]

# Sample files of z3test (regressions/smtlib-sample/QF_AUFLIA, copied to data/): (file, the least
# number of array axioms in its trimmed clause log, a change of the text that makes the input
# satisfiable or None, a model of the changed input). The first writes ten cells of one array in
# two orders and reads both at an index of which nothing is known: 40 axioms, 20 of them with an
# index literal, the others over two numerals or at the index written. The second swaps two
# cells twice, through arrays with names: 19 axioms beside 43 congruences.
DATA = Path(__file__).resolve().parent / "data"
BENCHMARKS = [
    ("QF_AUFLIA_storecomm_t3_pp_nf_ni_00010_009.cvc.smt2", 30, ("(store a1 9 e9)", "(store a1 9 e1)"),
     "the second array holds e1 at 9, the first e9: e1 = 0, e9 = 1, read at 9"),
    ("QF_AUFLIA_swap_t1_pp_sf_ai_00003_002.cvc.smt2", 10, ("(assert (= e_218 (select a_217 i2)))", ""),
     "the last value written is any: e_218 = 1, the arrays are 0 elsewhere"),
]


def without_the_pair(certificate):
    """The certificate without the `A` line of its `arr` node."""
    (node,) = [node for node, (kind, _, _) in node_lines(certificate).items() if kind == "arr"]
    assert certificate.count("\nA %d\n" % node) == 1
    return certificate.replace("\nA %d\n" % node, "\n")


def named_assertion(certificate, index):
    """The certificate with every `w` step naming the assertion `index`."""
    text, count = re.subn(r"(?m)^w (\d+) \d+ ", r"w \1 %d " % index, certificate)
    assert count, "no array step in the certificate:\n" + certificate
    return text


# Certificates of "a variable" (WRITTEN) and "a store with a name" (BELOW) changed in what the
# fix added to the format: (what, the change, why the checker has to refuse).
FORGED_PAIRS = [
    ("the pair is not asserted", without_the_pair,
     "a satisfiable problem: nothing is said of the two functions"),
    ("the select and the store exchanged", lambda t: changed(t, (r"arr (\d+) (\d+)$", r"arr \3 \2")),
     "the asserted pair is not the one the clause is over"),
    ("the store twice", lambda t: changed(t, (r"arr (\d+) (\d+)$", r"arr \3 \3")),
     "the asserted pair is not the one the clause is over"),
    ("the step names an input assertion", lambda t: named_assertion(t, 0),
     "the assertion named is no `arr` node"),
    ("the step names no assertion", lambda t: named_assertion(t, 99),
     "the assertion named is not there"),
    ("the store is Real-valued", lambda t: changed(t, (r"fi (\d+ \d+ \d+ \d+ ; store)$", r"fr \2")),
     "the axioms are about the store rounded down, as an Int-valued application is"),
]


class EveryClauseAnAxiom:
    """refcheck as the normalizer sees it, with the array step's test answering yes to every
    clause: the normalizer then writes a `w` step for whatever an `array` lemma says."""

    def __getattr__(self, name):
        import refcheck
        return getattr(refcheck, name)

    @staticmethod
    def store_ok(*_):
        return True


# Arrays with a Bool index. (what, assertions): the first rows certify (the first axiom; two Bool
# indices are equal as a congruence step compares Bool arguments). The second rows are
# unsatisfiable by the second axiom at two indices with different truth values, which the step
# does not accept yet (lean/Z3Checker/README.md): they record that limit.
BOOL_INDEX = "(declare-const P (Array Bool Int)) (declare-const Q (Array Bool Int))\n" \
    "(declare-const p Bool) (declare-const q Bool) (declare-const v Int)\n"
BOOL_INDEX_WRITTEN = {
    "the index written": ["(= Q (store P p v))", "(not (= (select Q p) v))"],
    "an index with the same truth value": ["(= Q (store P p v))", "p", "q", "(not (= (select Q q) v))"],
}
BOOL_INDEX_BELOW = {
    "indices that differ": ["(= Q (store P p v))", "(not (= p q))", "(not (= (select Q q) (select P q)))"],
    "either index": ["(= Q (store P p v))", "(not (= (select Q q) v))", "(not (= (select Q q) (select P q)))"],
}

# What the soundness theorem says about arrays (see the module docstring).
SEMANTICS = """import Z3Checker.Proof
open Z3Checker

example (c : Cert) (h : (check c).empty = true) (hO : (check c).obligations = #[]) :
    ¬ ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Nat → List (Rat × Bool) → Rat),
      ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true :=
  check_unsat c h hO

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool)
    (φ : Nat → List (Rat × Bool) → Rat) (n sel sto : Nat) (h : g[n]? = some (.arr sel sto)) :
    holds g ρ σ β φ n = true ↔
      ∀ (a : Rat × Bool) (is : List (Rat × Bool)) (v : Rat × Bool),
        φ sel ((((φ sto (a :: (is ++ [v]))).floor : Rat), false) :: is) = v.1 ∧
        ∀ js, js ≠ is →
          φ sel ((((φ sto (a :: (is ++ [v]))).floor : Rat), false) :: js) = φ sel (a :: js) :=
  holds_arr h ρ σ β φ

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool)
    (φ : Nat → List (Rat × Bool) → Rat) (r sel sto x s a i j v : Nat)
    (hr : g[r]? = some (.arr sel sto)) (hh : holds g ρ σ β φ r = true)
    (hs : g[s]? = some (.app sto true #[a, i, v])) (hx : g[x]? = some (.app sel false #[s, i]))
    (hy : g[x + 1]? = some (.app sel false #[s, j])) (hz : g[x + 2]? = some (.app sel false #[a, j]))
    (ha : a < s) (hi : i < s) (hv : v < s) (hj : j < s) (hsx : s < x) :
    (value g ρ σ β φ x).1 = (value g ρ σ β φ v).1 ∧
      ((value g ρ σ β φ i).1 ≠ (value g ρ σ β φ j).1 →
        value g ρ σ β φ (x + 1) = value g ρ σ β φ (x + 2)) := by
  have hrw := (holds_arr hr ρ σ β φ).mp hh
  have h1 := (hrw (value g ρ σ β φ a) [value g ρ σ β φ i] (value g ρ σ β φ v)).1
  have h2 := (hrw (value g ρ σ β φ a) [value g ρ σ β φ i] (value g ρ σ β φ v)).2 [value g ρ σ β φ j]
  have e1 : i < x := by omega
  have e2 : s < x + 1 := by omega
  have e3 : j < x + 1 := by omega
  have e4 : a < x + 2 := by omega
  have e5 : j < x + 2 := by omega
  have vs := value_app hs ρ σ β φ
  have vx := value_app hx ρ σ β φ
  have vy := value_app hy ρ σ β φ
  have vz := value_app hz ρ σ β φ
  simp only [List.map_cons, List.map_nil, ha, hi, hv, hsx, e1, e2, e3, e4, e5, ↓reduceIte,
    Bool.false_eq_true] at vs vx vy vz
  simp only [List.cons_append, List.nil_append] at h1 h2
  rw [vs] at vx vy
  refine ⟨by rw [vx]; exact h1, fun hne => ?_⟩
  rw [vy, vz, h2 (fun h => hne (by simp at h; rw [h]))]

example : ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Nat → List (Rat × Bool) → Rat),
    holds #[.arr 0 1, .arr 2 1, .arr 2 3] ρ σ β φ 0 = true ∧
    holds #[.arr 0 1, .arr 2 1, .arr 2 3] ρ σ β φ 1 = true ∧
    holds #[.arr 0 1, .arr 2 1, .arr 2 3] ρ σ β φ 2 = true := by
  obtain ⟨φ, h⟩ := readOverWrite_model (fun f => f % 2 == 1)
  exact ⟨fun _ => 0, fun _ => 0, fun _ => false, φ,
    (holds_arr (by rfl) _ _ _ _).mpr (h 0 1 rfl rfl), (holds_arr (by rfl) _ _ _ _).mpr (h 2 1 rfl rfl),
    (holds_arr (by rfl) _ _ _ _).mpr (h 2 3 rfl rfl)⟩

#print axioms check_sound
#print axioms check_unsat
#print axioms readOverWrite_model
"""


class CheckerStoreTests(unittest.TestCase):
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

    def certified_inputs(self, inputs, axiom, declarations=DECLARATIONS):
        """{name: certificate} of the inputs that certify; a subtest fails for each one that does
        not, and for each satisfiable input made by leaving one assertion out that is accepted
        with the whole input's clause log."""
        certificates, weakened = {}, 0
        for name, assertions in inputs.items():
            source = source_of(assertions, declarations)
            log = clause_log(source)
            with self.subTest(name):
                self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                if axiom:
                    self.assertRegex(log, r"\(define-const \S+ Proof \(array ", "the clause log has no array "
                                     "axiom:\n" + log)
                else:
                    self.assertNotRegex(log, r"Proof \(array ", "the clause log has an array axiom:\n" + log)
                certificates[name] = self.certified(source, log)
            for index, left_out in enumerate(assertions):
                weaker = source_of(assertions[:index] + assertions[index + 1:], declarations)
                if not satisfiable(weaker):
                    continue
                weakened += 1
                with self.subTest(name, without=left_out):
                    self.not_accepted(weaker, log, "one assertion left out")
        self.assertGreaterEqual(weakened, 2 * len(inputs) - 1, "too few satisfiable variants were tried")
        return certificates

    def not_accepted(self, source, log, model):
        self.assertTrue(satisfiable(source), "the row is to be a satisfiable input (%s):\n%s" % (model, source))
        result = verified(source, log)
        self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s\nclause log:\n%s"
                         % (model, result["detail"], result["certificate"], log))

    def changed_certificates(self, certificates, rows):
        for name, what, change, model in rows:
            with self.subTest(changed=name, what=what):
                self.assertIn(name, certificates, "the input is not certified")
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s; %s): %s\n%s"
                                 % (what, model, summary, certificate))
                self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s; %s)\n%s"
                                 % (what, model, certificate))

    def hand_written(self, genuine, forged, declarations=DECLARATIONS, log_declarations=LOG_DECLARATIONS):
        for premises, clause, hinted in genuine:
            with self.subTest(genuine=clause, premises=premises):
                source = source_of(premises + [negated(literal) for literal in clause], declarations)
                self.assertFalse(satisfiable(source), "the row is to be an instance of an axiom")
                self.certified(source, axiom_log(premises, clause, hinted, log_declarations))
        for premises, clause, model in forged:
            source = source_of(premises + [negated(literal) for literal in clause], declarations)
            for number, hinted in enumerate(hints(premises, clause)):
                with self.subTest(forged=clause, premises=premises, hint=number):
                    self.not_accepted(source, axiom_log(premises, clause, hinted, log_declarations), model)

    def test_a_read_at_the_index_written(self):
        certificates = self.certified_inputs(WRITTEN, axiom=True)
        self.assertEqual(sorted(certificates), sorted(WRITTEN), "reads of a store at its index are not certified")
        self.changed_certificates(certificates, CHANGED_WRITTEN)
        self.hand_written(GENUINE_WRITTEN, FORGED_WRITTEN)

    def test_a_read_at_another_index(self):
        certificates = self.certified_inputs(BELOW, axiom=True)
        self.assertEqual(sorted(certificates), sorted(BELOW), "reads of a store at another index are not certified")
        self.changed_certificates(certificates, CHANGED_BELOW)
        self.hand_written(GENUINE_BELOW, FORGED_BELOW)

    def test_a_read_simplified_before_logging(self):
        declarations = DECLARATIONS + "(declare-fun f (Int) Int)\n"
        lower = "(>= k (+ 1 (f (f (+ 2 (select (store A x (+ v w)) x))))))"
        upper = "(<= k (f (f (+ 2 v w))))"
        source = source_of([lower, upper], declarations)
        log = clause_log(source)
        self.assertNotIn("Proof (array ", log)
        certificate = self.certified(source, log)
        self.assertRegex(certificate, r"(?m)^w ")
        self.assertRegex(certificate, r"(?m)^c ")

        unknown_index = source_of([lower.replace("(+ v w)) x)", "(+ v w)) y)"), upper], declarations)
        self.assertTrue(satisfiable(unknown_index))
        result = verified(unknown_index, log)
        self.assertFalse(result["accepted"], result["detail"])
        self.assertIsNotNone(result["certificate"], result["detail"])
        self.assertNotRegex(result["certificate"], r"(?m)^w ")

    def test_a_read_simplified_without_shared_leaves(self):
        declarations = "(declare-const A (Array Int Int))\n(declare-const x Int)\n(declare-fun f (Int) Int)\n"
        source = source_of(["(>= (f (select (store A x 3) x)) 1)", "(<= (f 3) 0)"], declarations)
        log = clause_log(source)
        self.assertNotIn("Proof (array ", log)
        certificate = self.certified(source, log)
        self.assertRegex(certificate, r"(?m)^w ")
        self.assertRegex(certificate, r"(?m)^c ")

    def test_benchmarks_over_stores_certify(self):
        for name, axioms, changed_text, model in BENCHMARKS:
            source = (DATA / name).read_text(encoding="utf-8")
            log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(),
                                                       clause_log(source), 60, 4096))
            with self.subTest(name):
                found = len(re.findall(r"\(define-const \S+ Proof \(array ", log))
                self.assertGreaterEqual(found, axioms, "the trimmed clause log has %d array axioms" % found)
                result = verified(source, log)
                self.assertTrue(result["accepted"], "the verified route does not check the benchmark: %s"
                                % result["detail"])
                self.assertTrue(reference(result["certificate"]), "refcheck.py does not accept the certificate "
                                "z3check accepts")
            if changed_text:
                with self.subTest(name, changed=changed_text):
                    self.assertEqual(source.count(changed_text[0]), 1)
                    self.not_accepted(source.replace(*changed_text), log, model)

    def test_a_store_is_a_term_of_its_own(self):
        certificates = self.certified_inputs(TERMS, axiom=False)
        self.assertEqual(sorted(certificates), sorted(TERMS), "inputs over stores as terms are not certified")
        for assertions, misread, model in MISREAD:
            with self.subTest(assertions=assertions, model=model):
                other = source_of(misread, DECLARATIONS)
                self.assertFalse(satisfiable(other), "the row is to be unsatisfiable when misread")
                self.not_accepted(source_of(assertions, DECLARATIONS), clause_log(other), model)
        # functions named store and select of the input's own
        for what, assertions in OWN_FUNCTIONS:
            with self.subTest(what):
                source = source_of(assertions, OWN)
                self.assertFalse(satisfiable(source))
                log = clause_log(source)
                self.assertRegex(log, r"\(declare-fun store \(", "the clause log does not declare the function")
                self.certified(source, log)
        self.hand_written([], OWN_FORGED, OWN, OWN_LOG)
        self.hand_written([], OWN_SELECT_FORGED, OWN_SELECT, OWN_SELECT_LOG)

    def test_the_axioms_are_those_of_an_asserted_pair(self):
        for name, inputs in (("a variable", WRITTEN), ("a store with a name", BELOW)):
            source = source_of(inputs[name], DECLARATIONS)
            certificate = self.certified(source, clause_log(source))
            self.assertRegex(certificate, r"(?m)^w \d+ \d+ ", "the certificate has no array step")
            for what, change, why in FORGED_PAIRS:
                with self.subTest(name, what=what):
                    forged = change(certificate)
                    self.assertNotEqual(forged, certificate)
                    accepted, summary = z3check(forged)
                    self.assertFalse(accepted, "z3check accepts the certificate (%s; %s): %s\n%s"
                                     % (what, why, summary, forged))
                    self.assertFalse(reference(forged), "refcheck.py accepts the certificate (%s; %s)\n%s"
                                     % (what, why, forged))

    def test_forged_lemmas_are_refused_by_z3check_itself(self):
        import z3cert
        written = 0
        for rows, declarations, log_declarations in (
                (FORGED_WRITTEN + FORGED_BELOW, DECLARATIONS, LOG_DECLARATIONS),
                (OWN_FORGED, OWN, OWN_LOG), (OWN_SELECT_FORGED, OWN_SELECT, OWN_SELECT_LOG)):
            for premises, clause, model in rows:
                source = source_of(premises + [negated(literal) for literal in clause], declarations)
                self.assertTrue(satisfiable(source), "the row is to be a satisfiable input (%s)" % model)
                for number, hinted in enumerate(hints(premises, clause)):
                    log = axiom_log(premises, clause, hinted, log_declarations)
                    with mock.patch.object(z3cert, "refcheck", EveryClauseAnAxiom()):
                        try:
                            certificate = z3cert.certificate(source, log)[0]
                        except ValueError:
                            continue  # the log is not read: nothing for the checker to refuse
                    if not re.search(r"(?m)^w \d+ \d+ ", certificate):
                        continue  # no store of an array sort, so no pair to name
                    written += 1
                    with self.subTest(forged=clause, premises=premises, hint=number):
                        accepted, summary = z3check(certificate)
                        self.assertFalse(accepted, "z3check accepts a forged array step (%s): %s\n%s"
                                         % (model, summary, certificate))
                        self.assertRegex(summary, r" failed [1-9]", "no step of the certificate failed:\n"
                                         + certificate)
                        self.assertFalse(reference(certificate), "refcheck.py accepts a forged array step (%s)\n%s"
                                         % (model, certificate))
        self.assertGreaterEqual(written, 50, "too few forged lemmas became an array step")

    def test_a_bool_index_is_told_apart_by_no_step_yet(self):
        certificates = self.certified_inputs(BOOL_INDEX_WRITTEN, axiom=True, declarations=BOOL_INDEX)
        self.assertEqual(sorted(certificates), sorted(BOOL_INDEX_WRITTEN), "reads at a Bool index written are "
                         "not certified")
        for name, assertions in BOOL_INDEX_BELOW.items():
            with self.subTest(name):
                source = source_of(assertions, BOOL_INDEX)
                self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                log = clause_log(source)
                self.assertRegex(log, r"\(define-const \S+ Proof \(array ", "the clause log has no array axiom")
                result = verified(source, log)
                # the limit recorded: when the step compares Bool indices, these rows certify and
                # belong with BOOL_INDEX_WRITTEN
                self.assertFalse(result["accepted"], "a read at another Bool index certifies: move the row")
                self.assertIn("array lemma not justified", result["detail"])
                self.assertNotIn("unsupported", result["detail"])

    def test_soundness_theorem_states_read_over_write(self):
        import lean_test_support
        lean_proof_checker.build_z3check("Z3Checker.Proof")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Semantics.lean"
            path.write_text(SEMANTICS, encoding="utf-8")
            result = lean_test_support.run_check_lean(path, timeout=300)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output[-3000:])
        for theorem in ("check_sound", "check_unsat", "readOverWrite_model"):
            self.assertIn("'Z3Checker.%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % theorem,
                          " ".join(output.split()))


if __name__ == "__main__":
    unittest.main()
