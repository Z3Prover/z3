"""The verified checker z3check on inputs that read array variables with `select`.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. z3cert.py knows Bool, Int, Real and uninterpreted sorts; at the
first constant of an array sort it stops with "unsupported sort: Array(Int, Int)", so nothing is
checked. In the Lean Proof Checker that is UNSUPPORTED for `log euf cc / equalities`
(log-euf-cc/select-index: i = j gives (select A i) = (select A j)), a class the scripts route
accepts.

No array axiom is needed for such inputs. When an input has array variables and `select` and
builds no array (no store, no constant array, no lambda), what Z3 logs is what it logs over an
uninterpreted sort: lemmas with the hint euf, with `cc` terms for the congruences of `select`
(equal arrays and equal indices give equal elements), Tseitin clauses of an ite over arrays, unit
propagation, and the arithmetic lemmas over the elements. The route already checks all of these
when an array is read as an element of a sort of its own and `select` as a function over that
sort of which nothing is known: every model of the arrays is a model of that reading, so a
refutation of the reading refutes the input.

What the tests assert:
- on whole inputs, the normalizer justifies every step without an obligation, z3check derives
  the empty clause from its certificate, and refcheck.py reads that certificate the same way;
- the certificate's graph is the input's: the variable nodes its assertions reach are the
  constants of the input, the arrays among them, one node for each, and they reach as many
  application nodes as the input has `select` terms and applications of declared functions. A
  normalizer that named (select A i) a variable, or took two arrays for one, would certify
  another problem;
- a satisfiable input is not accepted: every input with one assertion left out, checked against
  the clause log of the whole input; clause logs written by hand whose one lemma does not hold
  (equal indices under two arrays, extensionality from one index, injectivity), next to those of
  lemmas that hold, which are accepted; certificates of the inputs with one node line changed;
- what an array axiom would have to justify is not accepted: satisfiable inputs over `store`
  and a constant array with hand-written logs that state a read-over-write lemma that does not
  hold. (The lemmas that do hold, `log array`, are asserted since `store` is read, in
  test_proof_to_lean_checker_store.)
- array sorts are told apart, from each other and from what an input may declare. One name may
  be a constant of two array sorts, of an array sort and Int, of an array sort and a declared
  sort; (Array Int |my sort|) and (Array Int my sort), an array with two indices, differ only in
  how their parts are grouped; a declared sort may be named `(Array Int Int)` or
  `Array(Int, Int)`, as the array sort is written, and have a function `select` of its own. For
  each, an input that uses the name at one sort certifies, and a satisfiable input that says
  something at one sort and denies it at the other is not accepted with a log that reads the
  two as one. The same for a declared sort named as parts of an array sort are written: the
  array over `|(Array Int Int) Int|` against the array of two indices (added with the fix).
- a function `select` that an input declares over an array sort (Z3 accepts one whose other
  argument sorts are not the array's index sorts) is that function, in the input and in the
  log, and not the select of the array sort (added after the review of the fix);
- an input with a constant array is refused where the input is read, whatever the log says:
  with the clause log of the input that a reading without the operator would make of it (added
  after the review). The inputs with `store` beside it were refused the same way until `store`
  was read (iteration 180); they are satisfiable and stay not accepted with such a log, now
  because a store is a term of its own.

Before the fix every test fails at its first input ("unsupported sort: Array(...)"). The
refusals pass before the fix for the wrong reason (nothing over an array is read); they are
here for what the fix adds.

Out of this module's reach, and not asserted: `store` (test_proof_to_lean_checker_store),
constant arrays and extensionality; arrays with Bool elements ((select P i) as a formula is a Bool-valued
function, "unsupported sort of the function"). (An index Z3 rewrites, (select A (+ i 1)) against
(select A (+ 1 i)), is read as the input's since iteration 188:
test_proof_to_lean_checker_respelled_arguments.)
"""

import sys
import unittest

import z3

import lean_proof_checker
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import asserted_applications, negated
from test_proof_to_lean_checker_congruence import node_lines, other_function, with_node
from test_proof_to_lean_checker_cut import reference, z3check
from test_proof_to_lean_checker_sorts import (constants, contradiction_log, relation, satisfiable, source_of,
                                              variable_node, variable_nodes)

DECLARATIONS = """
(declare-sort U 0)
(declare-const A (Array Int Int)) (declare-const B (Array Int Int)) (declare-const C (Array Int Int))
(declare-const R (Array Int Real)) (declare-const S (Array Real Int))
(declare-const E (Array Int U)) (declare-const F (Array U Int)) (declare-const G (Array U U))
(declare-const M (Array Int Int Int)) (declare-const N (Array Int (Array Int Int)))
(declare-const i Int) (declare-const j Int) (declare-const k Int) (declare-const x Int)
(declare-const r Real) (declare-const a U) (declare-const b U) (declare-const p Bool)
(declare-fun f (Int) Int) (declare-fun h ((Array Int Int)) Int) (declare-fun mk (Int) (Array Int Int))
"""

# Arrays from Int to Int: each log has a congruence of `select` (hint euf with a `cc` term).
SELECTS = {
    "equal indices": ["(= i j)", "(not (= (select A i) (select A j)))"],
    "equal arrays": ["(= A B)", "(not (= (select A x) (select B x)))"],
    "equal arrays and equal indices": ["(= A B)", "(= i j)", "(not (= (select A i) (select B j)))"],
    "a chain of arrays": ["(= A B)", "(= B C)", "(not (= (select A i) (select C i)))"],
    "a chain of indices": ["(= i j)", "(= j k)", "(not (= (select A i) (select A k)))"],
    "elements under a bound": ["(= i j)", "(< (select A i) (select A j))"],
    "elements in a sum": ["(= i j)", "(> (+ (select A i) 1) (+ (select A j) 1))"],
    "elements that differ": ["(= i j)", "(= (select A i) 1)", "(= (select A j) 2)"],
    "an element as the index": ["(= i j)", "(not (= (select A (select A i)) (select A (select A j))))"],
    "an application as the index": ["(= i j)", "(not (= (select A (f i)) (select A (f j))))"],
    "an element as an argument": ["(= i j)", "(not (= (f (select A i)) (f (select A j))))"],
    "a case split": ["(or (= i j) (= i k))", "(= (select A j) 0)", "(= (select A k) 0)", "(> (select A i) 0)"],
}

# Arrays as terms, no `select`: equalities of arrays, a function of an array. (Z3 answers a
# disequality of arrays it has to decide with an extensionality lemma, hint array: not here.)
ARRAY_TERMS = {
    "a chain of array equalities": ["(= A B)", "(= B C)", "(not (= A C))"],
    "distinct arrays": ["(distinct A B C)", "(= A C)"],
    "a function of an array": ["(= A B)", "(not (= (h A) (h B)))"],
}
# Other array sorts: Real elements and indices, elements and indices of a declared sort, two
# indices, arrays of arrays, array-valued terms. Each log has a congruence.
OTHER_SORTS = {
    "Real elements": ["(= i j)", "(< (select R i) (select R j))"],
    "a Real index": ["(= r 1.0)", "(not (= (select S r) (select S 1.0)))"],
    "elements of a sort": ["(= i j)", "(not (= (select E i) (select E j)))"],
    "an index of a sort": ["(= a b)", "(not (= (select F a) (select F b)))"],
    "a sort to itself": ["(= a b)", "(not (= (select G a) (select G b)))"],
    "two indices": ["(= i j)", "(not (= (select M i x) (select M j x)))"],
    "an array of arrays": ["(= i j)", "(not (= (select (select N i) x) (select (select N j) x)))"],
    "a row of an array of arrays": ["(= (select N i) A)", "(not (= (select (select N i) x) (select A x)))"],
    "an ite of arrays under select": ["(= A B)", "(not (= (select (ite p A B) x) (select A x)))"],
    "an array-valued function": ["(= i j)", "(not (= (select (mk i) x) (select (mk j) x)))"],
}


def applications(source):
    """The number of distinct `select` terms and applications of declared functions in an input,
    as Z3 parses it."""
    seen, count, pending = set(), 0, list(z3.parse_smt2_string(source, ctx=z3.Context()))
    while pending:
        term = pending.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if term.num_args() and term.decl().kind() in (z3.Z3_OP_UNINTERPRETED, z3.Z3_OP_SELECT):
            count += 1
        pending.extend(term.children())
    return count


def application_of(certificate, *names):
    """The asserted application node whose arguments are the constants `names`: (select A i) for
    the names A and i."""
    wanted = [str(variable_node(certificate, name)) for name in names]
    found = [node for node in asserted_applications(certificate) if node_lines(certificate)[node][1][1:] == wanted]
    assert len(found) == 1, "%d asserted applications to %s:\n%s" % (len(found), names, certificate)
    return found[0]


def one_side_twice(certificate, left, right):
    """The certificate with the asserted (= left right) rewritten to (= left left)."""
    return with_node(certificate, relation(certificate, "=", left, right),
                     lambda kind, args: (kind, [args[0], args[0]]))


# Certificates of satisfiable problems, made from the certificate of an input above by rewriting
# one node line: (input, what is changed, the change, a model of the changed problem). Only a
# node line changes, so this does not depend on how the fix writes its steps.
CHANGED_SELECTS = [
    ("equal indices", "(= i j) is (= i i)", lambda t: one_side_twice(t, "i", "j"),
     "i = 0, j = 1, A is 0 at 0 and 1 at 1"),
    ("equal indices", "(select A j) is an application of another function",
     lambda t: other_function(t, application_of(t, "A", "j")), "i = j, the two functions differ there"),
    ("equal arrays", "(= A B) is (= A A)", lambda t: one_side_twice(t, "A", "B"),
     "A is 0 everywhere, B is 1 everywhere"),
    ("equal arrays", "(select B x) is an application of another function",
     lambda t: other_function(t, application_of(t, "B", "x")), "A and B are one array, the two functions differ"),
    ("elements under a bound", "(= i j) is (<= i j)",
     lambda t: with_node(t, relation(t, "=", "i", "j"), lambda kind, args: ("<=", args)),
     "i = 0, j = 1, A is 0 at 0 and 1 at 1"),
    ("a chain of arrays", "(= B C) is (distinct B C)",
     lambda t: with_node(t, relation(t, "=", "B", "C"), lambda kind, args: ("distinct", args)),
     "A and B are 0 everywhere, C is 1 everywhere"),
]
CHANGED_SORTS = [
    ("a chain of array equalities", "(= B C) is (= B B)", lambda t: one_side_twice(t, "B", "C"),
     "A and B are one array, C another"),
    ("a function of an array", "(= A B) is (= A A)", lambda t: one_side_twice(t, "A", "B"),
     "A and B are two arrays, h is 0 on one and 1 on the other"),
    ("an index of a sort", "(= a b) is (= a a)", lambda t: one_side_twice(t, "a", "b"),
     "a and b are two elements, F is 0 at one and 1 at the other"),
    ("two indices", "(select M j x) is an application of another function",
     lambda t: other_function(t, application_of(t, "M", "j", "x")), "i = j, the two functions differ there"),
    ("Real elements", "(select R j) is an application of another function",
     lambda t: other_function(t, application_of(t, "R", "j")), "i = j, the other function is larger there"),
    ("an array of arrays", "(= i j) is (= i i)", lambda t: one_side_twice(t, "i", "j"),
     "i = 0, j = 1, the rows 0 and 1 of N differ at x"),
]

# Clause logs written by hand: the input asserts the literals PREMISES and the negation of
# CONCLUSION; the log has one euf lemma, `not PREMISES or CONCLUSION`, with a (cc CONCLUSION)
# term when the lemma is a congruence, then unit propagation.
LOG_DECLARATIONS = """
(declare-sort U 0)
(declare-fun A () (Array Int Int))
(declare-fun B () (Array Int Int))
(declare-fun C () (Array Int Int))
(declare-fun R () (Array Int Real))
(declare-fun G () (Array U U))
(declare-fun M () (Array Int Int Int))
(declare-fun N () (Array Int (Array Int Int)))
(declare-fun i () Int)
(declare-fun j () Int)
(declare-fun k () Int)
(declare-fun x () Int)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun h ((Array Int Int)) Int)
"""


def lemma_log(premises, conclusion, congruence, hint="euf"):
    lines = [LOG_DECLARATIONS.strip(), "(define-const $1 Bool %s)" % conclusion]
    lines += ["(assume %s)" % premise for premise in premises] + ["(assume (not $1))"]
    lines.append("(declare-fun %s (Bool Proof) Proof)" % hint)
    justification = []
    if congruence:
        lines += ["(declare-fun cc (Bool) Proof)", "(define-const $2 Proof (cc $1))"]
        justification = ["$2"]
    lines.append("(define-const $3 Proof (%s %s))" % (hint, " ".join(["(not $1)"] + premises + justification)))
    lines.append("(infer %s)" % " ".join([negated(premise) for premise in premises] + ["$1", "$3"]))
    lines += ["(declare-fun rup () Proof)", "(infer $1 rup)", "(infer rup)"]
    return "\n".join(lines) + "\n"


# (premises, conclusion, whether the lemma is a congruence): lemmas that hold.
GENUINE = [
    (["(= i j)"], "(= (select A i) (select A j))", True),
    (["(= A B)"], "(= (select A x) (select B x))", True),
    (["(= A B)", "(= i j)"], "(= (select A i) (select B j))", True),
    (["(= i j)"], "(= (select M i x) (select M j x))", True),
    (["(= i j)", "(= x k)"], "(= (select M i x) (select M j k))", True),
    (["(= i j)"], "(= (select R i) (select R j))", True),
    (["(= a b)"], "(= (select G a) (select G b))", True),
    (["(= i j)"], "(= (select N i) (select N j))", True),
    (["(= A B)"], "(= (h A) (h B))", True),
    (["(= A B)", "(= B C)"], "(= A C)", False),
    (["(= (select N i) A)", "(= B A)"], "(= B (select N i))", False),
]
# (premises, conclusion, whether the log calls it a congruence, a model of the premises and the
# negation of the conclusion): lemmas that do not hold.
FORGED = [
    (["(= i j)"], "(= (select A i) (select B j))", True, "i = j, A is 0 there and B is 1"),
    (["(= A B)"], "(= (select A i) (select B j))", True, "A and B are one array, 0 at i and 1 at j"),
    ([], "(= (select A i) (select B i))", True, "no premise: A is 0 everywhere, B is 1"),
    ([], "(= (select A i) (select A j))", True, "no premise: A is 0 at i and 1 at j"),
    (["(not (= i j))"], "(= (select A i) (select A j))", True, "a disequality: A is 0 at i and 1 at j"),
    (["(<= i j)"], "(= (select A i) (select A j))", True, "a bound: i = 0, j = 1, A is 0 at 0 and 1 at 1"),
    (["(= i j)"], "(= (select A i) (select A (+ j 1)))", True, "A is the identity"),
    (["(= i j)"], "(= (select M i x) (select M j k))", True, "the second indices differ, and M with them"),
    (["(= i j)"], "(= (select N i) A)", True, "the rows of N are 0 everywhere, A is 1 everywhere"),
    (["(= A B)"], "(= (h A) (h C))", True, "C is another array, h is 0 on A and 1 on C"),
    (["(= (select A i) (select A j))"], "(= i j)", False, "injectivity: A is 0 everywhere, i = 0, j = 1"),
    (["(= (select A i) (select B i))"], "(= A B)", False,
     "extensionality from one index: A and B agree at i and differ elsewhere"),
    (["(= A B)"], "(= A C)", False, "A and B are one array, C another"),
    (["(= (h A) (h B))"], "(= A B)", False, "A and B are two arrays, h is 0 on both"),
    (["(= (select N i) A)"], "(= (select N j) A)", False, "the row i of N is A, the row j is not"),
]

# What only an array axiom would justify. (assertions, the lemma of the log, its hint, a model of
# the input): satisfiable inputs, each with a hand-written log whose one lemma is a
# read-over-write or constant-array claim that does not hold.
WITHOUT_AXIOMS = [
    (["(= B (store A x 1))"], "(= (select B i) 1)", "array", "x = 0, i = 1, A is 0 everywhere"),
    (["(= B (store A x 1))"], "(= (select B i) (select A i))", "array", "i = x and A is 0 there"),
    ([], "(= (select (store A x 1) i) (select A i))", "array", "i = x and A is 0 there"),
    ([], "(= (store A x 1) A)", "euf", "A is 0 at x"),
    (["(= A ((as const (Array Int Int)) 0))"], "(= (select B x) 0)", "array", "B is 1 everywhere"),
    (["(= (select A x) 1)"], "(= A (store B x 1))", "array", "A and B differ away from x"),
]

# One name at several sorts. Each row: (what, declarations, an unsatisfiable input that uses the
# name at one sort, a satisfiable input that uses it at both, the log declarations of d and e at
# each sort, a model of the satisfiable input). The logs assume (= e d) and its negation.
INT_ARRAY, REAL_ARRAY = "(Array Int Int)", "(Array Int Real)"
SPACED, GROUPED = "(Array Int |my sort|)", "(Array Int my sort)"


def congruent(sort):
    """Unsatisfiable: e = d at the array sort `sort`, and their elements at i differ."""
    return ["(= (as e %s) (as d %s))" % (sort, sort),
            "(not (= (select (as e %s) i) (select (as d %s) i)))" % (sort, sort)]


def apart(first, second):
    """Satisfiable: e = d at the sort `first` and not at the sort `second`."""
    return ["(= (as e %s) (as d %s))" % (first, first), "(not (= (as e %s) (as d %s)))" % (second, second)]


def two_constants(first, second, more=""):
    return more + "(declare-const i Int)\n" + "".join(
        "(declare-const %s %s) " % (name, sort) for sort in (first, second) for name in ("e", "d")) + "\n"


def constant_logs(first, second, more=()):
    return [contradiction_log(list(more) + ["(declare-fun d () %s)" % sort, "(declare-fun e () %s)" % sort], "(= e d)")
            for sort in (first, second)]


SEVERAL_SORTS = [
    ("a constant name at two array sorts", two_constants(INT_ARRAY, REAL_ARRAY),
     congruent(INT_ARRAY), apart(INT_ARRAY, REAL_ARRAY), constant_logs(INT_ARRAY, REAL_ARRAY),
     "the two from Int to Int are one array, the two from Int to Real differ"),
    ("a constant name at an array sort and at Int", two_constants(INT_ARRAY, "Int"),
     congruent(INT_ARRAY), apart(INT_ARRAY, "Int"), constant_logs(INT_ARRAY, "Int"),
     "the two arrays are one, the Int e is 0 and the Int d is 1"),
    ("a constant name at an array sort and at a declared sort", two_constants(INT_ARRAY, "U", "(declare-sort U 0) "),
     congruent(INT_ARRAY), apart("U", INT_ARRAY), constant_logs("U", INT_ARRAY, ["(declare-sort U 0)"]),
     "the two of sort U are one element, the two arrays differ"),
    ("a constant name at an array of arrays and at an array", two_constants("(Array Int (Array Int Int))", INT_ARRAY),
     congruent("(Array Int (Array Int Int))"), apart("(Array Int (Array Int Int))", INT_ARRAY),
     constant_logs("(Array Int (Array Int Int))", INT_ARRAY),
     "the two arrays of arrays are one, the two arrays differ"),
    ("array sorts that differ in how their parts are grouped",
     two_constants(SPACED, GROUPED, "(declare-sort |my sort| 0) (declare-sort my 0) (declare-sort sort 0) "),
     congruent(SPACED), apart(SPACED, GROUPED),
     constant_logs(SPACED, GROUPED, ["(declare-sort |my sort| 0)", "(declare-sort my 0)", "(declare-sort sort 0)"]),
     "the two with one index are one array, the two with two indices differ"),
]
# A declared sort named as the array sort is written, in SMT-LIB and as Z3 prints it: (the name).
# For each: e = d at the declared sort and not at the array sort, and the declared sort's own
# function `select` against the arrays' (a model: the two differ at i).
WRITTEN_ALIKE = ["(Array Int Int)", "Array(Int, Int)"]


def written_alike(name):
    """[(what, declarations, an unsatisfiable input at the array sort, a satisfiable input at
    both sorts, clause logs)] for a declared sort |name| beside (Array Int Int)."""
    mine = "|%s|" % name
    declarations = two_constants(mine, INT_ARRAY, "(declare-sort %s 0) " % mine)
    with_select = declarations + "(declare-fun select (%s Int) Int)\n" % mine
    own = ["(declare-sort %s 0)" % mine, "(declare-fun select (%s Int) Int)" % mine,
           "(declare-fun e () %s)" % mine, "(declare-fun i () Int)"]
    builtin = ["(declare-fun e () %s)" % INT_ARRAY, "(declare-fun i () Int)"]
    return [
        ("constants", declarations, congruent(INT_ARRAY), apart(mine, INT_ARRAY),
         constant_logs(mine, INT_ARRAY, ["(declare-sort %s 0)" % mine])),
        ("the function select", with_select,
         ["(= i 0)", "(not (= (select (as e %s) i) (select (as e %s) 0)))" % (INT_ARRAY, INT_ARRAY)],
         ["(= (select (as e %s) i) 0)" % mine, "(not (= (select (as e %s) i) 0))" % INT_ARRAY],
         [contradiction_log(own, "(= (select e i) 0)"), contradiction_log(builtin, "(= (select e i) 0)")]),
    ]


# A declared sort named as parts of an array sort are written: (the name, the array sort over
# the declared sort, the array sort that the name spells out). The two array sorts are written
# alike but for the bars. A name for an array sort made by joining the names of its parts can
# take them for one sort: the prototype the tests above were written against (a part that
# begins with a parenthesis was not put between bars) accepted the two satisfiable inputs of
# the first row, with either log (iteration 179; z3cert.py has a tuple of the parts instead).
NAMED_AS_PARTS = [
    ("(Array Int Int) Int", "(Array Int |(Array Int Int) Int|)", "(Array Int (Array Int Int) Int)"),
    ("Int Int", "(Array Int |Int Int|)", "(Array Int Int Int)"),
    ("(Array Int Int)", "(Array Int |(Array Int Int)|)", "(Array Int (Array Int Int))"),
    # Z3 prints both array sorts as `Array(Int, Int, Int)`: an array sort is not to be known
    # again by that text either (z3cert.py keeps the sorts it has read by Z3's id of the sort)
    ("Int, Int", "(Array Int |Int, Int|)", "(Array Int Int Int)"),
]

# (what, declarations, assertions): unsatisfiable inputs that certify.
ALSO_READ = [
    ("a function select of a declared sort beside the arrays' select",
     "(declare-sort Arr 0) (declare-fun select (Arr Int) Int) (declare-const T Arr) (declare-const A (Array Int Int))\n"
     "(declare-const i Int) (declare-const j Int)\n",
     ["(= i j)", "(not (= (+ (select T i) (select A i)) (+ (select T j) (select A j))))"]),
    ("an array sort with a name of its own",
     "(define-sort Row () (Array Int Int)) (declare-const A Row) (declare-const B (Array Int Int))\n"
     "(declare-const i Int)\n", ["(= A B)", "(not (= (select A i) (select B i)))"]),
    ("arrays of two sorts under one index",
     "(declare-const A (Array Int Int)) (declare-const R (Array Int Real)) (declare-const M (Array Int Int Int))\n"
     "(declare-const i Int) (declare-const j Int)\n",
     ["(= i j)", "(or (not (= (select A i) (select A j))) (not (= (select R i) (select R j)))"
      " (not (= (select M i i) (select M j j))))"]),
    ("an array over a sort with a space in its name",
     "(declare-sort |my sort| 0) (declare-const E (Array Int |my sort|)) (declare-const i Int) (declare-const j Int)\n",
     ["(= i j)", "(not (= (select E i) (select E j)))"]),
]

# A function `select` that the input declares over an array sort. Z3 refuses a declaration with
# the argument sorts of the array's own select and accepts any other: (what, declarations,
# assertions), unsatisfiable inputs that certify. In the log the declared function is told from
# the select of the array sort by the sorts of the other arguments (the log declares the first
# and not the second). All but the last row kept an obligation before that (review of the fix).
OVER_ARRAYS = "(declare-const A (Array Int Int)) (declare-const B (Array Int Int))\n" \
    "(declare-const p Bool) (declare-const q Bool) (declare-const i Int) (declare-const j Int)\n"
DECLARED_SELECT = [
    ("a Bool where the index is", OVER_ARRAYS + "(declare-fun select ((Array Int Int) Bool) Int)\n",
     ["(= p q)", "(not (= (select A p) (select A q)))"]),
    ("equal arrays", OVER_ARRAYS + "(declare-fun select ((Array Int Int) Bool) Int)\n",
     ["(= A B)", "(not (= (select A p) (select B p)))"]),
    ("beside the select of the array sort", OVER_ARRAYS + "(declare-fun select ((Array Int Int) Bool) Int)\n",
     ["(= p q)", "(= i j)", "(not (= (+ (select A p) (select A i)) (+ (select A q) (select A j))))"]),
    ("a Real value", OVER_ARRAYS + "(declare-fun select ((Array Int Int) Bool) Real)\n",
     ["(= p q)", "(< (select A p) (select A q))"]),
    ("an Int where the index is an array", OVER_ARRAYS + "(declare-const N (Array (Array Int Int) Int))\n"
     "(declare-fun select ((Array (Array Int Int) Int) Int) Int)\n",
     ["(= A B)", "(= i j)", "(not (= (+ (select N A) (select N i)) (+ (select N B) (select N j))))"]),
    ("one argument more", OVER_ARRAYS + "(declare-fun select ((Array Int Int) Int Int) Int)\n",
     ["(= i j)", "(not (= (+ (select A i i) (select A i)) (+ (select A j j) (select A j))))"]),
]
# Satisfiable: something said of the declared function and denied of the array's select, with
# logs that assume an atom and its negation, the atom read as either. (declarations, assertions,
# the declarations and the atom of each log, a model.)
DECLARED_APART = [
    (OVER_ARRAYS + "(declare-fun select ((Array Int Int) Bool) Int)\n",
     ["(= (select A p) 0)", "(not (= (select A i) 0))"],
     [(["(declare-fun A () (Array Int Int))", "(declare-fun select ((Array Int Int) Bool) Int)",
        "(declare-fun p () Bool)"], "(= (select A p) 0)"),
      (["(declare-fun A () (Array Int Int))", "(declare-fun i () Int)"], "(= (select A i) 0)"),
      (["(declare-fun A () (Array Int Int))", "(declare-fun select ((Array Int Int) Bool) Int)",
        "(declare-fun i () Int)"], "(= (select A i) 0)"),
      (["(declare-fun A () (Array Int Int))", "(declare-fun select ((Array Int Int) Int) Int)",
        "(declare-fun i () Int)"], "(= (select A i) 0)")],
     "the function is 0 at A and p, the array A is 1 everywhere"),
    (OVER_ARRAYS + "(declare-fun select ((Array Int Int) Int Int) Int)\n",
     ["(= (select A i i) 0)", "(not (= (select A i) 0))"],
     [(["(declare-fun A () (Array Int Int))", "(declare-fun select ((Array Int Int) Int Int) Int)",
        "(declare-fun i () Int)"], "(= (select A i i) 0)"),
      (["(declare-fun A () (Array Int Int))", "(declare-fun i () Int)"], "(= (select A i) 0)")],
     "the function is 0 everywhere, the array A is 1 everywhere"),
]

# Inputs over `store` and a constant array, each satisfiable, beside what a reading that drops
# the operator makes of it, which is unsatisfiable: (assertions, the same with (store X I V)
# read as X, or with every constant array read as the one array K, a model). The clause log of
# the second names no `store` and no constant array, so nothing in the log is what refuses the
# first: the input is, where it is read.
UNREAD = [
    (["(= B (store A x 1))", "(not (= (select B i) (select A i)))"],
     ["(= B A)", "(not (= (select B i) (select A i)))"], "i = x, and A is 0 there"),
    (["(= (store A x 1) (store B x 1))", "(not (= (select A i) (select B i)))"],
     ["(= A B)", "(not (= (select A i) (select B i)))"], "i = x, and A and B differ there alone"),
    (["(= (h (store A x 1)) (h B))", "(= B C)", "(not (= (h A) (h C)))"],
     ["(= (h A) (h B))", "(= B C)", "(not (= (h A) (h C)))"], "h is 0 on A and 1 on every other array"),
    (["(= A ((as const (Array Int Int)) 0))", "(= B ((as const (Array Int Int)) 1))",
      "(not (= (select A i) (select B i)))"],
     ["(= A K)", "(= B K)", "(not (= (select A i) (select B i)))"], "A is 0 everywhere, B is 1 everywhere"),
]


class CheckerArrayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, log):
        """The certificate of an input that the verified route accepts, with the input's graph."""
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        certificate = result["certificate"]
        self.assertTrue(reference(certificate), "refcheck.py does not accept the certificate z3check accepts")
        names, nodes = constants(source), variable_nodes(certificate)
        self.assertEqual(len(nodes), len(names), "the assertions of the certificate reach %d variable nodes, the "
                         "input has the constants %s:\n%s" % (len(nodes), names, certificate))
        for name in set(names):
            self.assertEqual(sum(name in args for args in nodes.values()), names.count(name),
                             "variable nodes named %s:\n%s" % (name, certificate))
        self.assertEqual(len(asserted_applications(certificate)), applications(source),
                         "the assertions of the certificate do not have the input's applications:\n" + certificate)
        return certificate

    def certified_inputs(self, inputs, congruence):
        """{name: certificate} of the inputs that certify; a subtest fails for each one that does
        not, and for each satisfiable input made by leaving one assertion out that is accepted
        with the whole input's clause log."""
        certificates, weakened = {}, 0
        for name, assertions in inputs.items():
            source = source_of(assertions, DECLARATIONS)
            log = clause_log(source)
            with self.subTest(name):
                self.assertNotRegex(log, r"Proof \(array ", "the clause log has an array axiom:\n" + log)
                if congruence:
                    self.assertRegex(log, r"\(define-const \S+ Proof \(cc ",
                                     "the clause log has no congruence:\n" + log)
                certificates[name] = self.certified(source, log)
            for index, left_out in enumerate(assertions):
                weaker = source_of(assertions[:index] + assertions[index + 1:], DECLARATIONS)
                if not satisfiable(weaker):
                    continue
                weakened += 1
                with self.subTest(name, without=left_out):
                    result = verified(weaker, log)
                    self.assertFalse(result["accepted"], "a satisfiable input is accepted: %s\n%s"
                                     % (result["detail"], result["certificate"]))
        self.assertGreaterEqual(weakened, 2 * len(inputs), "too few satisfiable variants were tried")
        return certificates

    def refuses(self, certificate, what):
        accepted, summary = z3check(certificate)
        self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s): %s\n%s" % (what, summary, certificate))
        self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s)\n%s"
                         % (what, certificate))

    def changed_certificates(self, certificates, rows):
        for name, what, change, model in rows:
            with self.subTest(changed=name, what=what):
                self.assertIn(name, certificates, "the input is not certified")
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                self.refuses(certificate, "%s; %s" % (what, model))

    def not_accepted(self, source, log, model):
        self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
        result = verified(source, log)
        self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s"
                         % (model, result["detail"], result["certificate"]))

    def test_selects_of_array_variables(self):
        certificates = self.certified_inputs(SELECTS, congruence=True)
        self.assertEqual(sorted(certificates), sorted(SELECTS), "inputs with select over array variables are not "
                         "certified")
        self.changed_certificates(certificates, CHANGED_SELECTS)
        for premises, conclusion, congruence in GENUINE:
            with self.subTest(genuine=(premises, conclusion)):
                source = source_of(premises + ["(not %s)" % conclusion], DECLARATIONS)
                self.assertFalse(satisfiable(source))
                self.certified(source, lemma_log(premises, conclusion, congruence))
        for premises, conclusion, congruence, model in FORGED:
            with self.subTest(forged=(premises, conclusion), model=model):
                self.not_accepted(source_of(premises + ["(not %s)" % conclusion], DECLARATIONS),
                                  lemma_log(premises, conclusion, congruence), model)

    def test_array_terms_and_other_array_sorts(self):
        certificates = self.certified_inputs(ARRAY_TERMS, congruence=False)
        certificates.update(self.certified_inputs(OTHER_SORTS, congruence=True))
        self.assertEqual(sorted(certificates), sorted(list(ARRAY_TERMS) + list(OTHER_SORTS)),
                         "inputs over arrays are not certified")
        self.changed_certificates(certificates, CHANGED_SORTS)
        # no array axiom is read, and a lemma that needs one is not taken on its hint's word
        for assertions, lemma, hint, model in WITHOUT_AXIOMS:
            for congruence in (False, True):
                with self.subTest(without_axioms=(assertions, lemma), congruence=congruence, model=model):
                    self.not_accepted(source_of(assertions + ["(not %s)" % lemma], DECLARATIONS),
                                      lemma_log(assertions, lemma, congruence, hint), model)

    def test_array_sorts_are_told_apart(self):
        rows = list(SEVERAL_SORTS)
        for name in WRITTEN_ALIKE:
            rows += [("a declared sort named %s: %s" % (name, what), declarations, one, both, logs,
                      "the two sorts are two sorts")
                     for what, declarations, one, both, logs in written_alike(name)]
        for what, declarations, at_one_sort, at_both, logs, model in rows:
            with self.subTest(what, used="at one sort"):
                source = source_of(at_one_sort, declarations)
                self.assertFalse(satisfiable(source))
                self.certified(source, clause_log(source))
            source = source_of(at_both, declarations)
            for number, log in enumerate(logs):
                with self.subTest(what, used="at both sorts", log=number):
                    self.not_accepted(source, log, model)
        for what, declarations, assertions in ALSO_READ:
            with self.subTest(what):
                source = source_of(assertions, declarations)
                self.assertFalse(satisfiable(source))
                self.certified(source, clause_log(source))

    def test_a_declared_sort_named_as_the_parts_of_an_array_sort(self):
        for name, over, spelled in NAMED_AS_PARTS:
            sort = "(declare-sort |%s| 0)" % name
            declarations = two_constants(over, spelled, sort + " ")
            with self.subTest(name, used="at one sort"):
                source = source_of(congruent(over), declarations)
                self.assertFalse(satisfiable(source))
                self.certified(source, clause_log(source))
            for first, second in ((over, spelled), (spelled, over)):
                source = source_of(apart(first, second), declarations)
                for number, log in enumerate(constant_logs(first, second, [sort])):
                    with self.subTest(name, said_at=first, log=number):
                        self.not_accepted(source, log, "e = d at one sort, not at the other")

    def test_a_declared_function_select_over_an_array_sort(self):
        for what, declarations, assertions in DECLARED_SELECT:
            source = source_of(assertions, declarations)
            log = clause_log(source)
            with self.subTest(what):
                self.assertFalse(satisfiable(source))
                self.assertRegex(log, r"\(declare-fun select \(", "the clause log does not declare the function")
                self.certified(source, log)
            for index, left_out in enumerate(assertions):
                weaker = source_of(assertions[:index] + assertions[index + 1:], declarations)
                if not satisfiable(weaker):
                    continue
                with self.subTest(what, without=left_out):
                    self.not_accepted(weaker, log, "one assertion left out")
        for declarations, assertions, logs, model in DECLARED_APART:
            source = source_of(assertions, declarations)
            for lines, atom in logs:
                with self.subTest(assertions=assertions, log=lines, atom=atom):
                    self.not_accepted(source, contradiction_log(lines, atom), model)
        # The select of an array sort has a function number of its own, whatever is declared:
        # were a function `select` with its very signature to reach the graph (Z3 refuses the
        # declaration today), the two would still be two functions.
        import z3cert
        graph = z3cert.Graph()
        sort = graph.array(["Int"], "Int")
        array, index = graph.element("A", sort), graph.node(z3cert.VAR_KIND["Int"], ["i"], "Int")
        builtin = graph.select([array, index])
        declared = graph.application("select", (sort, "Int"), "Int", [array, index])
        self.assertNotEqual(builtin, declared, "the select of an array sort and a declared function are one node")
        self.assertNotEqual(graph.nodes[builtin][1][0], graph.nodes[declared][1][0],
                            "the select of an array sort and a declared function have one function number")
        self.assertEqual(graph.select([array, index]), builtin)

    def test_other_array_operators_are_refused_in_the_input(self):
        for assertions, without, model in UNREAD:
            with self.subTest(assertions=assertions):
                other = source_of(without, DECLARATIONS + "(declare-const K (Array Int Int))\n")
                self.assertFalse(satisfiable(other), "the row is to be unsatisfiable without the operator")
                log = clause_log(other)
                self.assertNotRegex(log, r"\(store |as const", "the clause log names the operator:\n" + log)
                self.certified(other, log)
                source = source_of(assertions, DECLARATIONS)
                self.not_accepted(source, log, model)
                if "as const" in " ".join(assertions):
                    self.assertIn("unsupported operator", verified(source, log)["detail"],
                                  "the input is not refused where it is read")
                else:
                    # a store is read (test_proof_to_lean_checker_store): a term of its own, so
                    # the log of the input without it justifies nothing
                    self.assertNotIn("unsupported", verified(source, log)["detail"])


if __name__ == "__main__":
    unittest.main()
