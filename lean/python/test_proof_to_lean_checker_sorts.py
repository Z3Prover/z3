"""The verified checker z3check on inputs over uninterpreted sorts.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. Its graph has Bool, Int and Real variables and applications
of functions over them. An input that declares a sort (`(declare-sort U 0)`) is refused before
anything is checked: z3cert.py stops at the first constant of the sort with "unsupported sort:
U", at a function over it with "unsupported sort of the function f: U", and at the log's own
declaration with "unsupported sort in the log: U". In the Lean Proof Checker that is UNSUPPORTED for
`log euf comm / equalities` and `log euf cc / equalities`, two classes the scripts route accepts
(test_proof_to_lean_proof_checker: log-euf-comm/swapped-equalities, log-euf-cc/sort-ite-branches,
log-euf-cc/sort-congruence).

What Z3 logs for such inputs is what it logs over Int: lemmas with the hint euf, with `cc` terms
for congruences (of a function, or of an equality: a = b gives ((ite p a b) = b) =
((ite p a b) = a)) and `comm` terms for an equality read with its sides swapped, Tseitin clauses
of an ite over the sort, and unit propagation. The only atoms over a sort are equalities, so
every one of these lemmas is an equality lemma or a congruence.

What the tests assert:
- on whole inputs, the normalizer justifies every step without an obligation, z3check derives
  the empty clause from its certificate, and refcheck.py reads that certificate the same way;
- the certificate's graph is the input's: the variable nodes its assertions reach are the
  constants of the input, one node for each (as many nodes as constants, and each name on as
  many of them as the input has constants of that name), and they reach as many application
  nodes as the input has applications. A normalizer that named (f a) a variable, or took two
  constants for one, would certify another problem;
- a satisfiable input is not accepted: every input above with one assertion left out, checked
  against the clause log of the whole input; clause logs written by hand whose one lemma does
  not hold (with those of lemmas that hold, which are accepted); certificates of the inputs
  with one node line changed;
- sorts are told apart. SMT-LIB lets one name be declared at several sorts (`e` of sort U and
  `e` of sort V or Int, picked by `(as e U)`; `k` from Int to U and `k` from Int to V). An input
  that uses such a name at one sort certifies; a satisfiable input that says something of the
  name at one sort and denies it at the other is not accepted with a log that reads the two as
  one. Two prototypes of the fix failed exactly here: one that made a variable node of a
  constant's name alone accepted the first two rows of SEVERAL_SORTS, one that erased the sorts
  of a function's signature the third (iteration 177, scratch/sloppy_all.py).
  The fix as first written failed beside them: it took a declared sort named `Array(Int, Int)`
  for the array sort, which Z3 prints so (PRINTED_ALIKE, in
  test_what_is_read_and_what_is_refused).

Before the fix every test fails at its first input ("unsupported sort"). The refusals pass
before the fix for the wrong reason (nothing over a sort is read); they are here for what the
fix adds.

Out of this module's reach, and not asserted: Bool-valued functions over a sort (`P (U) Bool`);
the array axioms (`log array`; array variables
under `select` are read since iteration 179, test_proof_to_lean_checker_arrays.py); inputs Z3
decides before the log
((distinct a b c) against (or (= a b) (= b c) (= a c)): an obligation for the input clause);
Bool arguments that are equal by a congruence of their own ((fe (= a c)) against (fe (= b c))
under a = b).
(Applications whose Int arguments Z3 rewrites, (k (+ x 1)) against (k (+ 1 x)), are read as the
input's since iteration 188: test_proof_to_lean_checker_respelled_arguments.)
"""

import sys
import unittest
from unittest import mock

import z3

import lean_proof_checker
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import applications, asserted_applications, negated
from test_proof_to_lean_checker_congruence import node_lines, other_function, with_node
from test_proof_to_lean_checker_cut import asserted_nodes, reference, z3check

DECLARATIONS = """
(declare-sort U 0) (declare-sort V 0)
(declare-const a U) (declare-const b U) (declare-const c U) (declare-const d U)
(declare-const v V) (declare-const w V)
(declare-const p Bool) (declare-const q Bool)
(declare-const x Int) (declare-const y Int)
(declare-fun f (U) U) (declare-fun f2 (U) U) (declare-fun g (U U) U)
(declare-fun h (U) Int) (declare-fun hr (U) Real) (declare-fun k (Int) U)
(declare-fun m (U V) V) (declare-fun fb (Bool U) U) (declare-fun fe (Bool) U)
"""

# No function is applied: equality lemmas (hint euf, some with a `comm` term or a `cc` term over
# an equality), the Tseitin clauses of an ite over the sort, unit propagation.
EQUALITIES = {
    "transitivity": ["(= a b)", "(= b c)", "(not (= a c))"],
    "a chain of three": ["(= a b)", "(= b c)", "(= c d)", "(not (= a d))"],
    "symmetry": ["(= a b)", "(not (= b a))"],
    "swapped sides under an equivalence": ["(= a b)", "(not (= (= c a) (= b c)))"],
    "a case split": ["(or (= a b) (= a c))", "(not (= a b))", "(not (= c a))"],
    "distinct": ["(distinct a b c)", "(= a c)"],
    "the branches of an ite": ["(= a b)", "(not (= (ite p a b) b))"],
    "an ite that is neither branch": ["(= (ite p a b) c)", "(not (= a c))", "(not (= b c))"],
    "equivalent equalities": ["(= (= a b) (= c d))", "(= a b)", "(not (= c d))"],
    "the condition of an Int ite": ["(= x (ite (= a b) 1 2))", "(= a b)", "(not (= x 1))"],
    "two sorts": ["(= a b)", "(= v w)", "(or (not (= b a)) (not (= w v)))"],
}

# Functions from, to and over sorts: congruence lemmas (hint euf with `cc` terms).
FUNCTIONS = {
    "congruence": ["(= a b)", "(not (= (f a) (f b)))"],
    "two arguments": ["(= a b)", "(= c d)", "(not (= (g a c) (g b d)))"],
    "nested": ["(= a b)", "(not (= (f (f a)) (f (f b))))"],
    "arguments of two sorts": ["(= a b)", "(= v w)", "(not (= (m a v) (m b w)))"],
    "an Int-valued function": ["(= a b)", "(< (h a) (h b))"],
    "Int values in a sum": ["(= a b)", "(> (+ (h a) 1) (+ (h b) 1))"],
    "Int values that differ": ["(= a b)", "(= (h a) 1)", "(= (h b) 2)"],
    "a Real-valued function": ["(= a b)", "(< (hr a) (hr b))"],
    "a function of an Int": ["(= x y)", "(not (= (k x) (k y)))"],
    "a Bool and a sort argument": ["(= p q)", "(= a b)", "(not (= (fb p a) (fb q b)))"],
    "an equality of the sort as a Bool argument": ["(not (= (fe (= a b)) (fe (= b a))))"],
    "an ite argument": ["(= a b)", "(not (= (f (ite p a b)) (f a)))"],
    "distinct applications": ["(distinct (f a) (f b))", "(= a b)"],
    "two functions": ["(= (f a) b)", "(= (g a b) c)", "(not (= (g a (f a)) c))"],
    "a cycle of three and a cycle of five": ["(= (f (f (f a))) a)", "(= (f (f (f (f (f a))))) a)",
                                             "(not (= (f a) a))"],
    "a cycle of two and a cycle of three": ["(= (f (f a)) a)", "(= (f (f (f a))) a)", "(not (= (f a) a))"],
    "a case split": ["(or (= a b) (= a c))", "(= (f b) d)", "(= (f c) d)", "(not (= (f a) d))"],
    "a case split under distinct": ["(distinct a b c)", "(or (= d a) (= d b))", "(= (f a) c)", "(= (f b) c)",
                                    "(not (= (f d) c))"],
    "a chain through applications": ["(= a b)", "(= b c)", "(= c d)", "(= (f a) (f (f d)))",
                                     "(not (= (f (f a)) (f b)))"],
    "three cases and a bound": ["(or (= a b) (= a c) (= a d))", "(= (h b) 0)", "(= (h c) 0)", "(= (h d) 0)",
                                "(> (h a) 0)"],
}


def source_of(assertions, declarations=DECLARATIONS):
    return declarations + "\n".join("(assert %s)" % assertion for assertion in assertions) + "\n(check-sat)\n"


def satisfiable(source):
    solver = z3.Solver(ctx=z3.Context())
    solver.from_string(source)
    return solver.check() == z3.sat


def constants(source):
    """The names of the constants in the assertions of an input, as Z3 parses it, sorted: one
    entry for each name and sort."""
    seen, found, pending = set(), set(), list(z3.parse_smt2_string(source, ctx=z3.Context()))
    while pending:
        term = pending.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if not term.num_args() and term.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            found.add((term.decl().name(), str(term.sort())))
        pending.extend(term.children())
    return sorted(name for name, _ in found)


def variable_nodes(certificate):
    """{node: its argument texts} of the variable nodes that the assertions of a certificate
    reach: a node without child nodes that is not a numeral or a truth constant."""
    import refcheck
    reached = asserted_nodes(certificate)
    return {node: args for node, (kind, args, _) in node_lines(certificate).items()
            if node in reached and kind not in ("k", "T", "F") and not refcheck.children(kind, args)}


def variable_node(certificate, name):
    found = [node for node, args in variable_nodes(certificate).items() if name in args]
    assert len(found) == 1, "%d asserted variable nodes named %s:\n%s" % (len(found), name, certificate)
    return found[0]


def relation(certificate, kind, left, right):
    """The asserted node `kind left right` over the constants left and right."""
    wanted, reached = [str(variable_node(certificate, left)), str(variable_node(certificate, right))], \
        asserted_nodes(certificate)
    found = [node for node, (k, args, _) in node_lines(certificate).items()
             if k == kind and args == wanted and node in reached]
    assert len(found) == 1, "%d asserted nodes (%s %s %s):\n%s" % (len(found), kind, left, right, certificate)
    return found[0]


def application_of(certificate, name):
    """The asserted application node whose one argument is the constant `name`."""
    wanted = [str(variable_node(certificate, name))]
    found = [node for node in asserted_applications(certificate) if node_lines(certificate)[node][1][1:] == wanted]
    assert len(found) == 1, "%d asserted applications to %s:\n%s" % (len(found), name, certificate)
    return found[0]


# Certificates of satisfiable problems, made from the certificate of an input above by rewriting
# one node line: (input, what is changed, the change, a model of the changed problem). Only a
# node line changes, so this does not depend on how the fix writes its steps.
CHANGED_EQUALITIES = [
    ("transitivity", "(= b c) is (distinct b c)",
     lambda t: with_node(t, relation(t, "=", "b", "c"), lambda kind, args: ("distinct", args)),
     "a and b are one element, c another"),
    ("transitivity", "(= a b) is (= a a)",
     lambda t: with_node(t, relation(t, "=", "a", "b"), lambda kind, args: (kind, [args[0], args[0]])),
     "b and c are one element, a another"),
    ("a chain of three", "(= b c) is (= b b)",
     lambda t: with_node(t, relation(t, "=", "b", "c"), lambda kind, args: (kind, [args[0], args[0]])),
     "a and b are one element, c and d another"),
    ("symmetry", "(= a b) is (= a a)",
     lambda t: with_node(t, relation(t, "=", "a", "b"), lambda kind, args: (kind, [args[0], args[0]])),
     "a and b are two elements"),
]
CHANGED_FUNCTIONS = [
    ("congruence", "(= a b) is (= a a)",
     lambda t: with_node(t, relation(t, "=", "a", "b"), lambda kind, args: (kind, [args[0], args[0]])),
     "a and b are two elements, f the identity"),
    ("congruence", "(f b) is an application of another function",
     lambda t: other_function(t, application_of(t, "b")),
     "a and b are one element, the two functions differ on it"),
    ("an Int-valued function", "(h b) is an application of another function",
     lambda t: other_function(t, application_of(t, "b")),
     "a and b are one element, the value of h there is 0, of the other function 1"),
    ("a function of an Int", "(= x y) is (<= x y)",
     lambda t: with_node(t, relation(t, "=", "x", "y"), lambda kind, args: ("<=", args)),
     "x = 0, y = 1, k maps them to two elements"),
]

# Clause logs written by hand: the input asserts the literals PREMISES and the negation of
# CONCLUSION; the log has one euf lemma, `not PREMISES or CONCLUSION`, with a (cc CONCLUSION)
# term when the lemma is a congruence, then unit propagation. The equality lemmas belong to
# test_equalities_over_a_sort, the congruences to test_functions_over_sorts.
LOG_DECLARATIONS = """
(declare-sort U 0)
(declare-sort V 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun d () U)
(declare-fun v () V)
(declare-fun w () V)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun f (U) U)
(declare-fun f2 (U) U)
(declare-fun g (U U) U)
(declare-fun h (U) Int)
(declare-fun k (Int) U)
(declare-fun m (U V) V)
"""


def lemma_log(premises, conclusion, congruence):
    lines = [LOG_DECLARATIONS.strip(), "(define-const $1 Bool %s)" % conclusion]
    lines += ["(assume %s)" % premise for premise in premises] + ["(assume (not $1))"]
    lines.append("(declare-fun euf (Bool Proof) Proof)")
    justification = []
    if congruence:
        lines += ["(declare-fun cc (Bool) Proof)", "(define-const $2 Proof (cc $1))"]
        justification = ["$2"]
    lines.append("(define-const $3 Proof (euf %s))" % " ".join(["(not $1)"] + premises + justification))
    lines.append("(infer %s)" % " ".join([negated(premise) for premise in premises] + ["$1", "$3"]))
    lines += ["(declare-fun rup () Proof)", "(infer $1 rup)", "(infer rup)"]
    return "\n".join(lines) + "\n"


# (premises, conclusion, whether the lemma is a congruence): lemmas that hold.
GENUINE = [
    (["(= a b)", "(= b c)"], "(= a c)", False),
    (["(= a b)", "(= c b)", "(= d c)"], "(= d a)", False),
    (["(= a b)"], "(= (f a) (f b))", True),
    (["(= a b)", "(= c d)"], "(= (g a c) (g b d))", True),
    (["(= a b)", "(= v w)"], "(= (m a v) (m b w))", True),
    (["(= a b)"], "(= (h a) (h b))", True),
    (["(= x y)"], "(= (k x) (k y))", True),
]
# (premises, conclusion, whether the log calls it a congruence, a model of the premises and the
# negation of the conclusion): lemmas that do not hold.
FORGED = [
    (["(= a b)", "(= c d)"], "(= a d)", False, "a and b are one element, c and d another"),
    (["(= a b)"], "(= a c)", False, "a and b are one element, c another"),
    (["(not (= a b))", "(= b c)"], "(= a c)", False, "b and c are one element, a another"),
    (["(= (h a) (h b))"], "(= a b)", False, "a and b are two elements, h is 0 on both"),
    (["(= (f a) (f b))"], "(= a b)", False, "a and b are two elements, f maps both to a"),
    (["(= a b)"], "(= (f a) (f c))", True, "a and b are one element, c another, f the identity"),
    (["(= a b)"], "(= (f a) (f2 b))", True, "a and b are one element, c another, f the identity, f2 maps to c"),
    (["(= a b)"], "(= (g a c) (g b d))", True, "c and d are two elements, g returns its second argument"),
    (["(= a b)"], "(= (m a v) (m b w))", True, "v and w are two elements, m returns its second argument"),
    (["(not (= a b))"], "(= (f a) (f b))", True, "a and b are two elements, f the identity"),
    ([], "(= (h a) (h b))", True, "no premise: a and b are two elements, h a = 0, h b = 1"),
    (["(<= x y)"], "(= (k x) (k y))", True, "a bound, not an equality: x = 0, y = 1, k maps them to two elements"),
    (["(= x y)"], "(= (k x) (k (+ y 1)))", True, "k maps every integer to an element of its own"),
]

# One name at several sorts. Each row: (what, declarations, an unsatisfiable input that uses the
# name at one sort, a satisfiable input that uses it at both, clause logs that refute the
# satisfiable input if the two are read as one, a model of the satisfiable input).
TWO_CONSTANTS = "(declare-sort U 0) (declare-sort V 0) (declare-fun h (U) Int)\n" \
    "(declare-const e U) (declare-const e V) (declare-const d U) (declare-const d V)\n"
SORT_AND_INT = "(declare-sort U 0) (declare-fun h (U) Int)\n" \
    "(declare-const e U) (declare-const e Int) (declare-const d U) (declare-const d Int)\n"
TWO_VALUES = "(declare-sort U 0) (declare-sort V 0) (declare-const x Int) (declare-const y Int)\n" \
    "(declare-fun k (Int) U) (declare-fun k (Int) V)\n"


def contradiction_log(declarations, atom):
    """A clause log that assumes `atom` and its negation."""
    return "\n".join(declarations + ["(define-const $1 Bool %s)" % atom, "(assume $1)", "(assume (not $1))",
                                     "(declare-fun rup () Proof)", "(infer rup)"]) + "\n"


SEVERAL_SORTS = [
    ("a constant name at two sorts", TWO_CONSTANTS,
     ["(= (as e U) (as d U))", "(not (= (h (as e U)) (h (as d U))))"],
     ["(= (as e U) (as d U))", "(not (= (as e V) (as d V)))"],
     [contradiction_log(["(declare-sort %s 0)" % sort, "(declare-fun d () %s)" % sort, "(declare-fun e () %s)" % sort],
                        "(= e d)") for sort in ("U", "V")],
     "the two of sort U are one element, the two of sort V two"),
    ("a constant name at a sort and at Int", SORT_AND_INT,
     ["(= (as e U) (as d U))", "(not (= (h (as e U)) (h (as d U))))"],
     ["(= (as e U) (as d U))", "(not (= (as e Int) (as d Int)))"],
     [contradiction_log(["(declare-sort U 0)", "(declare-fun d () %s)" % sort, "(declare-fun e () %s)" % sort],
                        "(= e d)") for sort in ("U", "Int")],
     "the two of sort U are one element, the Int e is 0 and the Int d is 1"),
    ("a function name with values of two sorts", TWO_VALUES,
     ["(= x y)", "(not (= ((as k U) x) ((as k U) y)))"],
     ["(= ((as k U) x) ((as k U) y))", "(not (= ((as k V) x) ((as k V) y)))"],
     [contradiction_log(["(declare-sort %s 0)" % sort, "(declare-fun k (Int) %s)" % sort, "(declare-fun y () Int)",
                         "(declare-fun x () Int)"], "(= (k x) (k y))") for sort in ("U", "V")],
     "x = 0, y = 1, the k to U maps both to one element, the k to V to two"),
]


# What the normalizer reads beyond the rows above, and what it refuses (added with the fix).
# (what, declarations, assertions): unsatisfiable inputs that certify.
ALSO_READ = [
    ("a sort with a space in its name",
     "(declare-sort |my sort| 0) (declare-const a |my sort|) (declare-const b |my sort|)\n"
     "(declare-fun f (|my sort|) |my sort|)\n", ["(= a b)", "(not (= (f a) (f b)))"]),
    ("a function name with parameters of two sorts, both used",
     "(declare-sort U 0) (declare-sort V 0) (declare-const a U) (declare-const b U) (declare-const v V)\n"
     "(declare-const w V) (declare-fun h (U) Int) (declare-fun h (V) Int)\n",
     ["(= a b)", "(= v w)", "(not (= (+ (h a) (h v)) (+ (h b) (h w))))"]),
    ("a sort beside Int and Real terms",
     "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const x Int) (declare-const r Real)\n"
     "(declare-fun h (U) Int) (declare-fun hr (U) Real)\n",
     ["(= a b)", "(< x (h a))", "(< (hr a) r)", "(or (<= (h b) x) (<= r (hr b)))"]),
    # The log declares e twice and may qualify its Real occurrence with (as e Real).
    ("a constant name at Int and at Real, both in the log",
     "(declare-const e Int) (declare-const e Real) (declare-const d Int) (declare-const d Real)\n"
     "(declare-const r Real)\n",
     ["(< (as e Int) (as d Int))", "(< (as d Int) (as e Int))", "(< (as e Real) r)"]),
    # A row of NOT_READ until arrays were read (iteration 179); its other array row, a select
    # of an array of elements, is "elements of a sort" in test_proof_to_lean_checker_arrays.py.
    ("a function of an array of elements", "(declare-sort U 0) (declare-const A (Array Int U)) (declare-const a U)\n"
     "(declare-fun f ((Array Int U)) U)\n", ["(= (f A) a)", "(not (= a (f A)))"]),
]
# (what, declarations, assertions, the word of the refusal): inputs that are not read. The first
# is unsatisfiable and its clause log declares d and e twice: the log writes a constant by its
# name alone, so which one a step means is not known.
NOT_READ = [
    ("a constant name at two sorts, both in the log", TWO_CONSTANTS + "(declare-fun h (V) Int)\n",
     ["(= (as e U) (as d U))", "(= (as e V) (as d V))",
      "(not (= (+ (h (as e U)) (h (as e V))) (+ (h (as d U)) (h (as d V)))))"], "unsupported: the log declares"),
    ("a datatype", "(declare-datatypes ((D 0)) (((one) (two))))\n(declare-const a D) (declare-const b D)\n"
     "(declare-const c D)\n", ["(distinct a b c)"], "unsupported sort"),
    ("a bit-vector argument",
     "(declare-sort U 0) (declare-fun f ((_ BitVec 2)) U) (declare-const a U) (declare-const b (_ BitVec 2))\n",
     ["(= (f b) a)", "(not (= a (f b)))"], "unsupported sort of an argument of f: (_ BitVec 2)"),
    ("instances of a parametric sort", "(declare-sort P 1) (declare-const e (P Int)) (declare-const e (P Real))\n"
     "(declare-const d (P Int)) (declare-const d (P Real))\n",
     ["(= (as e (P Int)) (as d (P Int)))", "(not (= (as e (P Real)) (as d (P Real))))"],
     "only uninterpreted sorts of arity 0 are supported"),
]
# Z3 prints every instance of a parametric sort by the sort's name alone. The route refuses such
# an input before the normalizer (the row above); the normalizer's own reading of the
# assertions refuses a name that stands for two sorts. Satisfiable inputs, each a contradiction
# if (P Int) and (P Real) are one sort.
PARAMETRIC = [
    "(declare-sort P 1) (declare-const e (P Int)) (declare-const e (P Real)) (declare-const d (P Int))\n"
    "(declare-const d (P Real))\n(assert (= (as e (P Int)) (as d (P Int))))\n"
    "(assert (not (= (as e (P Real)) (as d (P Real)))))\n",
    "(declare-sort P 1) (declare-fun h ((P Int)) Int) (declare-fun h ((P Real)) Int) (declare-const a (P Int))\n"
    "(declare-const c (P Real))\n(assert (= (h a) 0))\n(assert (not (= (h c) 0)))\n",
    "(declare-sort P 1) (declare-const x Int) (declare-fun k (Int) (P Int)) (declare-fun k (Int) (P Real))\n"
    "(declare-const y Int)\n(assert (= ((as k (P Int)) x) ((as k (P Int)) y)))\n"
    "(assert (not (= ((as k (P Real)) x) ((as k (P Real)) y))))\n",
]
# A sort is read by its kind, not by how Z3 prints it: a declared sort may have the name Z3
# prints for an array, a bit-vector, a sequence or a floating-point sort. (what, the name, the
# sort that prints so, further declarations). For each, two satisfiable inputs, a contradiction
# if the two sorts are one: e = d at the declared sort and not at the other, and the same of
# the values of k. The first version of the fix accepted all ten (iteration 177, review).
PRINTED_ALIKE = [
    ("an array", "Array(Int, Int)", "(Array Int Int)", ""),
    ("a bit-vector", "BitVec(2)", "(_ BitVec 2)", ""),
    ("an array of elements", "Array(Int, W)", "(Array Int W)", "(declare-sort W 0) "),
    ("a sequence", "Seq(Int)", "(Seq Int)", ""),
    ("a floating-point sort", "FPSort(8, 24)", "(_ FloatingPoint 8 24)", ""),
]


def printed_alike(name, sort, extra):
    """[(what, declarations, assertions, clause log)] for a declared sort |name| beside `sort`."""
    mine = "|%s|" % name
    return [
        ("constants", "(declare-sort %s 0) %s(declare-const e %s) (declare-const d %s)\n"
         "(declare-const e %s) (declare-const d %s)\n" % (mine, extra, mine, mine, sort, sort),
         ["(= (as e %s) (as d %s))" % (mine, mine), "(not (= (as e %s) (as d %s)))" % (sort, sort)],
         contradiction_log(["(declare-sort %s 0)" % mine, "(declare-fun d () %s)" % mine,
                            "(declare-fun e () %s)" % mine], "(= e d)")),
        ("function values", "(declare-sort %s 0) %s(declare-const x Int) (declare-const y Int)\n"
         "(declare-fun k (Int) %s) (declare-fun k (Int) %s)\n" % (mine, extra, mine, sort),
         ["(= ((as k %s) x) ((as k %s) y))" % (mine, mine), "(not (= ((as k %s) x) ((as k %s) y)))" % (sort, sort)],
         contradiction_log(["(declare-sort %s 0)" % mine, "(declare-fun k (Int) %s)" % mine,
                            "(declare-fun y () Int)", "(declare-fun x () Int)"], "(= (k x) (k y))")),
    ]


# A constant `e` of the sort U and an Int constant named `e U`: two variables, though the node
# line of the first reads `iv e U`.
SPACED = "(declare-sort U 0) (declare-const e U) (declare-const d U) (declare-const |e U| Int)\n" \
    "(declare-const |d U| Int)\n"
# (what, declarations, an equality of two constants): names with a line break and then the text
# of an assertion line.
BROKEN_NAMES = [
    ("a sort", "(declare-sort |U\nA 0| 0) (declare-const a |U\nA 0|) (declare-const b |U\nA 0|)\n", "(= a b)"),
    ("a constant of a sort", "(declare-sort U 0) (declare-const a U) (declare-const |b\nA 0| U)\n", "(= a |b\nA 0|)"),
    ("an Int constant", "(declare-const a Int) (declare-const |b\nA 0| Int)\n", "(= a |b\nA 0|)"),
    ("a function", "(declare-const a Int) (declare-fun |f\nA 0| (Int) Int)\n", "(= a (|f\nA 0| a))"),
]


class QualifiedConstantLogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def test_qualified_constants_use_the_declared_sort(self):
        from z3cert import Graph, Log

        graph = Graph()
        log = Log(graph, """
            (declare-fun |x y| () Int)
            (declare-fun |x y| () Real)
            (declare-fun |as| (Real Int) Int)
            (declare-fun |as| (Int Real) Int)
            (define-const $1 Int (|as| (as |x y| Int) (as |x y| Real)))
        """)
        self.assertEqual(list(log.steps()), [])
        _, (_, *args) = graph.nodes[log.term("$1")]
        self.assertEqual([graph.nodes[a] for a in args], [("iv", ("x y",)), ("rv", ("x y",))])
        self.assertEqual(log.term("x y"), args[1])

    def test_qualification_cannot_invent_a_declaration(self):
        from z3cert import Graph, Log

        log = Log(Graph(), "(declare-fun x () Int) (assume (= (as x Real) 0.0))")
        with self.assertRaisesRegex(ValueError, "undeclared qualified constant"):
            list(log.steps())

    def test_erased_cast_keeps_the_real_overload(self):
        from z3cert import Graph, Log

        graph = Graph()
        log = Log(graph, """
            (declare-fun x () Int)
            (declare-fun f (Int) Int)
            (declare-fun f (Real) Int)
            (declare-fun p () Bool)
            (define-const $1 Real (ite p (to_real x) 0.0))
        """)
        self.assertEqual(list(log.steps()), [])
        self.assertEqual(log.term(["to_real", "x"]), log.term("x"))
        for real in (["to_real", "x"], ["ite", "p", ["to_real", "x"], "0.0"], "$1"):
            with self.subTest(real=real):
                node = log.term(["f", real])
                self.assertEqual(graph.nodes[node][1][0], graph.function("f", ["Real"], "Int"))
                with self.assertRaisesRegex(ValueError, "unsupported product of Real terms"):
                    log.term(["*", real, "x"])
        with self.assertRaisesRegex(ValueError, "expected one Int argument"):
            log.term(["to_real", "$1"])

    def test_cast_and_overload_read_nested_sum_once(self):
        from z3cert import Graph, Log

        graph = Graph()
        log = Log(graph, """
            (declare-fun x () Int)
            (declare-fun to_real (Bool) Int)
            (declare-fun f (Int) Int)
            (declare-fun f (Real) Int)
        """)
        self.assertEqual(list(log.steps()), [])
        length = 96
        operand = "x"
        for _ in range(length):
            operand = ["+", operand, "1"]

        with mock.patch.object(graph, "node", wraps=graph.node) as make_node:
            node = log.term(["f", ["to_real", operand]])
        self.assertEqual(graph.nodes[node][1][0], graph.function("f", ["Real"], "Int"))
        additions = sum(call.args[0] == "+" for call in make_node.call_args_list)
        self.assertLessEqual(additions, length)

    def test_declared_to_real_is_not_a_cast(self):
        from z3cert import Graph, Log

        graph = Graph()
        log = Log(graph, """
            (declare-sort U 0)
            (declare-fun u () U)
            (declare-fun x () Int)
            (declare-fun to_real (U) Int)
            (declare-fun to_real (Int Int) Int)
            (declare-fun f (Int) Int)
            (declare-fun f (Real) Int)
        """)
        self.assertEqual(list(log.steps()), [])
        for application, params in ((["to_real", "u"], [log.sorts["u"]]),
                                    (["to_real", "x", "x"], ["Int", "Int"])):
            with self.subTest(application=application):
                kind, (function, *args) = graph.nodes[log.term(application)]
                self.assertEqual((kind, function, args),
                                 ("fi", graph.function("to_real", params, "Int"),
                                  [log.term(arg) for arg in application[1:]]))
                outer = log.term(["f", application])
                self.assertEqual(graph.nodes[outer][1][0], graph.function("f", ["Int"], "Int"))
        outer = log.term(["f", ["to_real", "x"]])
        self.assertEqual(graph.nodes[outer][1][0], graph.function("f", ["Real"], "Int"))

    def test_declared_arithmetic_names_keep_the_result_sort(self):
        from z3cert import Graph, Log

        for name, result in (("+", "Real"), ("-", "Real"), ("*", "Real"), ("/", "Int")):
            with self.subTest(name=name):
                graph = Graph()
                log = Log(graph, """
                    (declare-fun p () Bool)
                    (declare-fun |%s| (Bool) %s)
                    (declare-fun f (Int) Int)
                    (declare-fun f (Real) Int)
                    (define-const $1 Int (f (|%s| p)))
                """ % (name, result, name))
                self.assertEqual(list(log.steps()), [])
                kind, (function, arg) = graph.nodes[log.term("$1")]
                self.assertEqual((kind, function), ("fi", graph.function("f", [result], "Int")))
                self.assertEqual(arg, graph.application(name, ["Bool"], result, [log.term("p")]))


class CheckerSortTests(unittest.TestCase):
    def test_log_distinguishes_sorted_constants_from_a_function_named_as(self):
        import z3cert
        graph = z3cert.Graph()
        log = z3cert.Log(graph, """
            (declare-fun x () Real)
            (declare-fun x () Int)
            (declare-fun Real () Int)
            (declare-fun |as| (Int Int) Int)
            (define-const sorted Real (as x Real))
            (define-const applied Int (|as| x Real))
        """)
        list(log.steps())
        self.assertEqual(log.names["sorted"], graph.constant("x", "Real"))
        self.assertNotEqual(log.names["sorted"], log.names["x"])
        kind, args = graph.nodes[log.names["applied"]]
        self.assertEqual((kind, args[1:]), ("fi", (log.names["x"], log.names["Real"])))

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
            source = source_of(assertions)
            log = clause_log(source)
            with self.subTest(name):
                if congruence:
                    self.assertRegex(log, r"\(define-const \S+ Proof \(cc ",
                                     "the clause log has no congruence:\n" + log)
                certificates[name] = self.certified(source, log)
            for index, left_out in enumerate(assertions):
                weaker = source_of(assertions[:index] + assertions[index + 1:])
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

    def hand_written_logs(self, congruence):
        for premises, conclusion, is_congruence in GENUINE:
            if is_congruence != congruence:
                continue
            with self.subTest(genuine=(premises, conclusion)):
                source = source_of(premises + ["(not %s)" % conclusion])
                self.assertFalse(satisfiable(source))
                self.certified(source, lemma_log(premises, conclusion, congruence))
        for premises, conclusion, is_congruence, model in FORGED:
            if is_congruence != congruence:
                continue
            with self.subTest(forged=(premises, conclusion), model=model):
                source = source_of(premises + ["(not %s)" % conclusion])
                self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
                result = verified(source, lemma_log(premises, conclusion, congruence))
                self.assertFalse(result["accepted"], "a lemma that does not hold was accepted (%s): %s\n%s"
                                 % (model, result["detail"], result["certificate"]))

    def test_equalities_over_a_sort(self):
        certificates = self.certified_inputs(EQUALITIES, congruence=False)
        self.assertEqual(sorted(certificates), sorted(EQUALITIES), "inputs over a sort are not certified")
        self.changed_certificates(certificates, CHANGED_EQUALITIES)
        self.hand_written_logs(congruence=False)

    def test_functions_over_sorts(self):
        certificates = self.certified_inputs(FUNCTIONS, congruence=True)
        self.assertEqual(sorted(certificates), sorted(FUNCTIONS), "inputs with functions over sorts are not certified")
        self.changed_certificates(certificates, CHANGED_FUNCTIONS)
        self.hand_written_logs(congruence=True)

    def test_one_name_at_several_sorts(self):
        for what, declarations, at_one_sort, at_both, logs, model in SEVERAL_SORTS:
            with self.subTest(what, used="at one sort"):
                source = source_of(at_one_sort, declarations)
                self.assertFalse(satisfiable(source))
                self.certified(source, clause_log(source))
            source = source_of(at_both, declarations)
            for number, log in enumerate(logs):
                with self.subTest(what, used="at both sorts", log=number):
                    self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
                    result = verified(source, log)
                    self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s"
                                     % (model, result["detail"], result["certificate"]))

    def test_what_is_read_and_what_is_refused(self):
        import z3cert
        for what, declarations, assertions in ALSO_READ:
            with self.subTest(what):
                source = source_of(assertions, declarations)
                self.assertFalse(satisfiable(source))
                self.certified(source, clause_log(source))
        for what, declarations, assertions, reason in NOT_READ:
            with self.subTest(what):
                source = source_of(assertions, declarations)
                try:
                    log = clause_log(source)
                except Exception as error:  # noqa: BLE001 -- no clause log: any log will do
                    self.assertIn(reason, str(error))
                    log = contradiction_log([], "true")
                result = verified(source, log)
                self.assertFalse(result["accepted"], result["detail"])
                self.assertIn(reason, result["detail"])
        for source in PARAMETRIC:
            with self.subTest(parametric=source):
                self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
                graph, memo = z3cert.Graph(), {}
                with self.assertRaisesRegex(ValueError, "unsupported sort: P is the name of two sorts"):
                    for assertion in z3.parse_smt2_string(source, ctx=z3.Context()):
                        z3cert.from_z3(graph, assertion, memo)
        for what, name, sort, extra in PRINTED_ALIKE:
            for which, declarations, assertions, log in printed_alike(name, sort, extra):
                with self.subTest("a sort named as Z3 prints " + what, of=which):
                    source = source_of(assertions, declarations)
                    self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
                    result = verified(source, log)
                    self.assertFalse(result["accepted"], "a satisfiable input is accepted: %s\n%s"
                                     % (result["detail"], result["certificate"]))
                    if sort == "(_ BitVec 2)":
                        # Two-bit constants can now be read, independently of the lookalike sort.
                        # Functions returning them are still outside the fragment.
                        if which == "function values":
                            self.assertIn("unsupported sort of the function k: " + sort, result["detail"])
                    else:
                        self.assertIn("unsupported sort: " + name, result["detail"])
        source = source_of(["(= e d)", "(not (= |e U| |d U|))"], SPACED)
        self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
        logs = [contradiction_log(["(declare-sort U 0)", "(declare-fun d () U)", "(declare-fun e () U)"], "(= e d)"),
                contradiction_log(["(declare-fun |d U| () Int)", "(declare-fun |e U| () Int)"], "(= |e U| |d U|)")]
        for number, log in enumerate(logs):
            with self.subTest("a name with a space", log=number):
                result = verified(source, log)
                self.assertFalse(result["accepted"], "a satisfiable input is accepted: %s\n%s"
                                 % (result["detail"], result["certificate"]))
        # a quoted name may hold a line break: it is not to end a node line and start a line of
        # its own, such as an assertion the input does not have
        log = contradiction_log(["(declare-fun p () Bool)"], "p")
        for what, declarations, equality in BROKEN_NAMES:
            with self.subTest(what):
                source = source_of([equality, "p"], declarations + "(declare-const p Bool)\n")
                self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
                result = verified(source, log)
                self.assertFalse(result["accepted"], result["detail"])
                lines = result["certificate"].splitlines()
                self.assertEqual(sum(line.startswith("A ") for line in lines), 2, result["certificate"])
                self.assertEqual(sum(line.startswith("n ") for line in lines), 4, result["certificate"])
        # the same of a hint's name, which the log gives and an unjustified step repeats
        source = source_of(["p", "(or q (not q))"], "(declare-const p Bool) (declare-const q Bool)\n")
        log = "\n".join(["(declare-fun p () Bool)", "(declare-fun q () Bool)", "(assume p)",
                         "(declare-fun |zz\nA 1| (Bool) Proof)", "(define-const $9 Proof (|zz\nA 1| p))",
                         "(infer (not p) $9)", "(declare-fun rup () Proof)", "(infer rup)"]) + "\n"
        with self.subTest("a hint name with a line break"):
            self.assertTrue(satisfiable(source), "the row is to be a satisfiable input")
            result = verified(source, log)
            self.assertFalse(result["accepted"], result["detail"])
            lines = result["certificate"].splitlines()
            self.assertEqual(sum(line.startswith("A ") for line in lines), 2, result["certificate"])
            self.assertEqual(sum(line.startswith("x ") for line in lines), 1, result["certificate"])
        # a log that declares what the normalizer does not read is refused, not guessed at
        for declaration in ("(declare-sort P 1)", "(declare-sort Proof 0)", "(declare-sort Int 0)"):
            with self.subTest(declaration):
                result = verified(source_of(["(= a b)", "(not (= a b))"]),
                                  contradiction_log([declaration, "(declare-fun a () U)"], "(= a a)"))
                self.assertFalse(result["accepted"], result["detail"])
                self.assertIn("unsupported sort", result["detail"])


if __name__ == "__main__":
    unittest.main()
