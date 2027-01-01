"""The verified checker z3check on inputs whose refutation needs the extensionality of arrays.

The verified route is lean/checker/z3cert.py (the normalizer, not trusted), then the executable
z3check built from lean/Z3Checker. Arrays are read with `select` and `store`, and the two
read-over-write axioms are a step of the checker (test_proof_to_lean_checker_store). What is not
read is the third thing Z3 uses of arrays: two arrays that are not equal differ at some index.

Z3 decides a disequality of two arrays `a` and `b` by naming such an index, the term
`((_ array-ext 0) a b)` (for an array of several indices one term for each, `(_ array-ext 1)` and
so on), and logs the lemma

    a = b  or  (select a k) != (select b k)        k = ((_ array-ext 0) a b)

with the hint `(array (not (= a b)) (= (select a k) (select b k)))`; `(= a b)` is left out of the
clause when it is false already, so the clause is usually the one disequality. Then it goes on
with read-over-write lemmas at the index `k`, congruences and unit propagation. The normalizer
stops at the definition of `k`: "unsupported log operator: _ array-ext 0". Every refutation that
proves two arrays equal has that lemma: a write of the value an array holds, two writes in either
order, a swap of two cells done twice. Of the 225 files of z3test's smtlib-sample all 25 QF_AX
files and 3 QF_AUFLIA files are refused for it and nothing else is looked at (the scripts route
certifies the 25); with the lemma read by a scratch prototype (state/iter-185), 22 of the 25 and 2
of the 3 certify with today's z3check.

What the tests assert:
- on whole inputs over arrays from Int to Int, over a declared sort, over the reals and with two
  indices, the normalizer justifies every step without an obligation, z3check derives the empty
  clause from its certificate, and refcheck.py reads that certificate the same way. Each clause
  log names an index with `array-ext`;
- three sample files of z3test (QF_AX storeinv, swap and storecomm, 0.7 to 2.5 kB, copied to
  data/) and one QF_AUFLIA file certify on their trimmed clause logs; each with one change that
  makes it satisfiable is not accepted with the same log;
- a satisfiable input is not accepted: every input with one assertion left out, checked against
  the clause log of the whole input; certificates of the inputs with one node line changed (a
  store that is no longer what an array equals, a read that is no longer the value written, two
  indices that may be one);
- the lemma is extensionality and nothing more. Clause logs written by hand as Z3 writes them:
  those of instances are accepted (the index may be stated in the input too, as in the unit
  tests the Lean Proof Checker cuts out of a log); those of clauses that are no instance are not, each
  with a satisfiable input: an index that is a variable of the input, a numeral, the index
  where two other arrays differ, the next index, a read of a third array, an equality of other
  arrays, the reads equal, the arrays' equality negated or missing, the indices of an array of
  two indices exchanged or one of them twice, the array below a store at the index of the store,
  and a function of the input named `(_ array-ext 0)` in place of the index;
- the index is read as what it is, the index of its two arrays at its place: satisfiable inputs
  that state an index themselves are not accepted with the clause log of the unsatisfiable
  input that another reading would make of them (the index of another pair of arrays; the
  second index of a pair for the first);
- what the lemma rests on is asserted. The checker's theorem is about every interpretation of
  the function symbols, and under one of them an `array-ext` term is any index: a certificate of
  an instance with only the input's assertions left (its first `A` lines) is a satisfiable
  problem, and z3check and refcheck.py refuse it;
- an instance is over two array terms of the input. A clause log is not trusted, and a term that
  only the log has need not be well sorted: `(store A 0.5 5)` over an array from Int is read as
  a store (the graph has one node for 1 and 1.0, so sorts are not compared), and the checker's
  read-over-write axioms hold at every index, 1/2 included. An index where that store and `A`
  differ is an integer, so the instance of extensionality for the two says that they are equal,
  the same for `(store A 0.5 6)`, and `A` would hold 5 and 6 at 1/2: with the two instances
  asserted, a log refutes any input. The lemmas over such terms are not justified (added with
  the fix, iteration 185: a normalizer that asserted an instance for any two array nodes
  accepted these logs). The logs name the index of the store and `A` in either order, so that
  each of the two arrays has to be a term of the input, and the same logs are not accepted for
  an input that has `(store A 0.5 5)` itself: Z3 parses it as `(store A (to_int 0.5) 5)`, a
  store at an integer, which is not the store at 1/2 of the log;
- an index that the input states is read as an index where its two arrays differ if they do,
  which is Z3's documentation of the term and what the core that writes the clause log does.
  `(= (select A 0) 1)`, `(= (select B 0) 2)` and equal reads at the index of `A` and `B` have no
  model then, and the input certifies on Z3's own clause log. (Z3's default solver answers
  `sat` on it, Z3 5.5.0: it leaves the term free until it decides whether the arrays differ.
  That answer is not asserted here.) So `satisfiable`, the default solver, is no oracle for a
  row that states an index: `satisfiable_as_read` adds the instance of each stated pair, and
  every row that is to be satisfiable is satisfiable with them;
- only an instance that a step names is asserted: a lemma that asks for an instance and is not
  justified by it leaves no assertion, and takes none away that an earlier step names.

Before the fix every test fails at its first input ("unsupported log operator: _ array-ext 0",
or "unsupported operator: Ext" where the input states the index). The refusals pass before the
fix for the wrong reason (nothing with such a term is read); they are here for what the fix adds.

Out of this module's reach, and not asserted: how the certificate states extensionality (a node
of its own with a step of the checker, as `arr SEL STO` and `w` for read-over-write, or the
instances as assertions; see state/iter-185/TESTS.md on what either has to keep consistent);
constant arrays, `map`, lambdas and arrays with Bool elements, which stay refused; an equality
of arrays that Z3's simplifier decides before anything is logged (`(not (= (store A x (select A
x)) A))`: the log is `(assume false)`); the three QF_AX sample files and one QF_AUFLIA file that
stop at something else once the lemma is read (an input clause Z3 rewrote, `euf` lemmas that are
not justified).
"""

import itertools
import re
import sys
import unittest
from pathlib import Path

import z3

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_bool_arguments import negated
from test_proof_to_lean_checker_congruence import node_lines, with_node
from test_proof_to_lean_checker_cut import asserted_nodes, reference, z3check
from test_proof_to_lean_checker_sorts import relation, satisfiable, source_of
from test_proof_to_lean_checker_store import axiom_log, says_nothing

DECLARATIONS = """
(declare-sort U 0)
(declare-const A (Array Int Int)) (declare-const B (Array Int Int)) (declare-const C (Array Int Int))
(declare-const M (Array Int Int Int)) (declare-const N (Array Int Int Int))
(declare-const E (Array U U)) (declare-const F (Array U U))
(declare-const R (Array Real Real)) (declare-const S (Array Real Real))
(declare-const x Int) (declare-const y Int) (declare-const k Int) (declare-const v Int) (declare-const w Int)
(declare-const a U) (declare-const b U) (declare-const c U) (declare-const d U)
(declare-const r Real) (declare-const s Real) (declare-const t Real) (declare-const u Real)
(declare-const p Bool)
(declare-fun h ((Array Int Int)) Int)
"""

# Whole inputs: two arrays are equal, and the input says they are not (or that a function tells
# them apart). Each clause log names an index where they would differ with `array-ext`.
INPUTS = {
    "a write of the value that is there": ["(= (store A x v) B)", "(= (select A x) v)", "(not (= A B))"],
    "the same over a declared sort": ["(= (store E a b) F)", "(= (select E a) b)", "(not (= E F))"],
    "two writes in either order": ["(not (= x y))",
                                   "(not (= (store (store A x v) y w) (store (store A y w) x v)))"],
    "two writes at two numerals": ["(not (= (store (store A 1 v) 2 w) (store (store A 2 w) 1 v)))"],
    "two writes over a declared sort": ["(not (= a b))",
                                        "(not (= (store (store E a c) b d) (store (store E b d) a c)))"],
    "three writes in two orders": ["(distinct a b c)", "(not (= (store (store (store E a d) b c) c d) "
                                   "(store (store (store E c d) b c) a d)))"],
    "two cells swapped in either order": [
        "(not (= (store (store A x (select A y)) y (select A x)) (store (store A y (select A x)) x (select A y))))"],
    "the same write to two arrays": ["(= (store A x v) (store B x v))", "(= (select A x) (select B x))",
                                     "(not (= A B))"],
    "a function of two equal arrays": ["(= (store A x v) B)", "(= (select A x) v)", "(not (= (h A) (h B)))"],
    "real indices and elements": ["(not (= r s))", "(not (= (store (store R r t) s u) (store (store R s u) r t)))"],
    "two indices": ["(not (= x k))", "(not (= (store (store M x y v) k y w) (store (store M k y w) x y v)))"],
}


def is_true(certificate, node):
    """The certificate with the line of `node` rewritten to the constant true."""
    return with_node(certificate, node, lambda kind, args: ("T", []))


def negation_of(certificate, node):
    """The asserted node (not NODE)."""
    reached = asserted_nodes(certificate)
    found = [n for n, (kind, args, _) in node_lines(certificate).items()
             if kind == "!" and args == [str(node)] and n in reached]
    assert len(found) == 1, "%d asserted negations of node %d:\n%s" % (len(found), node, certificate)
    return found[0]


# Certificates of satisfiable problems, made from the certificate of an input above by rewriting
# one node line: (input, what is changed, the change, a model of the changed problem). Only the
# line of an asserted relation changes, so this does not depend on how the fix writes an index
# or its steps.
CHANGED = [
    ("a write of the value that is there", "(= (store A x v) B) is (= B B)", lambda t: says_nothing(t, "B"),
     "A holds v at x, B is any other array"),
    ("a write of the value that is there", "(= (select A x) v) is (= v v)", lambda t: says_nothing(t, "v"),
     "A is 0 at x, v = 1: B differs from A at x"),
    ("the same over a declared sort", "(= (store E a b) F) is (= F F)", lambda t: says_nothing(t, "F"),
     "E holds b at a, F is any other array"),
    ("two writes in either order", "(not (= x y)) is true",
     lambda t: is_true(t, negation_of(t, relation(t, "=", "x", "y"))),
     "y = x, v = 0, w = 1: the last write at x is w on one side and v on the other"),
    ("two indices", "(not (= x k)) is true", lambda t: is_true(t, negation_of(t, relation(t, "=", "x", "k"))),
     "k = x, v = 0, w = 1: the last write at (x, y) is w on one side and v on the other"),
]

# Clause logs written by hand, as Z3 writes an `array` lemma (test_proof_to_lean_checker_store.
# axiom_log): the input asserts PREMISES and the negation of each literal of CLAUSE; the log
# assumes them, infers CLAUSE with the hint (array HINTED), and ends with the empty clause by
# unit propagation. An index is written out where it is used, in the input too.
LOG_DECLARATIONS = """
(declare-sort U 0)
(declare-fun A () (Array Int Int))
(declare-fun B () (Array Int Int))
(declare-fun C () (Array Int Int))
(declare-fun M () (Array Int Int Int))
(declare-fun N () (Array Int Int Int))
(declare-fun E () (Array U U))
(declare-fun F () (Array U U))
(declare-fun R () (Array Real Real))
(declare-fun S () (Array Real Real))
(declare-fun x () Int)
(declare-fun v () Int)
"""


def index(left, right, place=0):
    """The index number `place` at which the arrays left and right differ if they do, as Z3 names it."""
    return "((_ array-ext %d) %s %s)" % (place, left, right)


def same(left, right, *indices):
    """The reads of the arrays left and right at the indices are equal."""
    return "(= (select %s %s) (select %s %s))" % (left, " ".join(indices), right, " ".join(indices))


def instance(left, right, places=1):
    """(the equality of two arrays, the equality of their reads at their index)."""
    return "(= %s %s)" % (left, right), same(left, right, *[index(left, right, i) for i in range(places)])


def genuine(left, right, places=1, premise=False):
    """A row (premises, the clause, its hint) for an instance over the arrays left and right: the
    whole lemma, or as Z3 mostly logs it, the disequality of the reads alone when the arrays'
    disequality is a clause already."""
    equal, reads = instance(left, right, places)
    hinted = ["(not %s)" % equal, reads]
    return (["(not %s)" % equal], ["(not %s)" % reads], hinted) if premise else ([], [equal, "(not %s)" % reads], hinted)


AB, AC = index("A", "B"), index("A", "C")
MN0, MN1 = index("M", "N", 0), index("M", "N", 1)
WRITTEN = "(store A x v)"
GENUINE = [
    genuine("A", "B"), genuine("A", "B", premise=True),
    genuine("E", "F"), genuine("E", "F", premise=True),
    genuine("R", "S", premise=True),
    genuine("M", "N", places=2), genuine("M", "N", places=2, premise=True),
    genuine(WRITTEN, "B"), genuine(WRITTEN, "B", premise=True),
]
# (premises, the clause, a model of the premises and the negated clause): no instance.
FORGED = [
    ([], ["(= A B)", "(not %s)" % same("A", "B", "x")], "an index of the input: A and B differ away from x"),
    ([], ["(= A B)", "(not %s)" % same("A", "B", "0")], "a numeral index: A and B differ away from 0"),
    ([], ["(= A B)", "(not %s)" % same("A", "B", AC)], "the index of A and C: C is A, the index is any, A and B "
     "differ away from it"),
    ([], ["(= A B)", "(not %s)" % same("A", "B", "(+ %s 1)" % AB)], "the next index: A and B differ at one index"),
    ([], ["(= A B)", "(not (= (select A %s) (select C %s)))" % (AB, AB)], "a read of a third array: C is A"),
    ([], ["(= A C)", "(not %s)" % same("A", "B", AB)], "an equality of other arrays: B is A, C is not"),
    ([], ["(= A B)", same("A", "B", AB)], "the reads equal: A and B differ"),
    ([], ["(not (= A B))", "(not %s)" % same("A", "B", AB)], "the arrays' equality negated: B is A"),
    ([], ["(not %s)" % same("A", "B", AB)], "no literal about the arrays: B is A"),
    (["(not (= A C))"], ["(not %s)" % same("A", "B", AB)], "a premise about other arrays: B is A, C is not"),
    ([], ["(= M N)", "(not %s)" % same("M", "N", MN1, MN0)], "the two indices exchanged: M and N differ at (0, 1)"),
    ([], ["(= M N)", "(not %s)" % same("M", "N", MN0, MN0)], "the first index twice: M and N differ at (0, 1)"),
    ([], ["(= M N)", "(not %s)" % same("M", "N", MN1, MN1)], "the second index twice: M and N differ at (0, 1)"),
    ([], ["(= %s B)" % WRITTEN, "(not %s)" % same("A", "B", index(WRITTEN, "B"))],
     "the array below the store, at the index of the store and B: B is the store, A is 0 at x, v = 1"),
]

# An input that states the index of two arrays and does not say that they differ: they differ at
# 0, and the reads at the index are equal. No model as the index is read (and Z3's default
# solver answers sat: the term is free to it until it decides whether A and B differ).
STATED = ["(= (select A 0) 1)", "(= (select B 0) 2)", same("A", "B", AB)]

# Lemmas that ask for an instance and are not justified by it, around one that is: the first
# names the index of A and C (its reads are those of A and B), the last the index of A and B
# (with a read of C). The input has the three arrays, so that an instance may be made for any two.
UNUSED_INPUT = ["(not (= A B))", same("A", "B", AB), "(= (select C 0) 0)"]
UNUSED_FIRST = """(define-const $1 Proof (array (not (= A B)) %s))
(infer (= A B) (not %s) $1)""" % (same("A", "B", AC), same("A", "B", AC))
UNUSED_LAST = """(define-const $3 Proof (array (not (= A B)) (= (select A %s) (select C %s))))
(infer (= A B) (not (= (select A %s) (select C %s))) $3)""" % (AB, AB, AB, AB)


def unused_log(first, last):
    """The clause log of (not (= A B)) and equal reads at the index of A and B, with the lemma of
    extensionality for A and B; before it and after it a lemma that is none, if asked for."""
    lines = [LOG_DECLARATIONS.strip(), "(assume (not (= A B)))", "(assume %s)" % same("A", "B", AB),
             "(declare-fun array (Bool Bool) Proof)", "(declare-fun rup () Proof)"]
    lines += [UNUSED_FIRST] if first else []
    lines += ["(define-const $2 Proof (array (not (= A B)) %s))" % same("A", "B", AB),
              "(infer (not %s) $2)" % same("A", "B", AB)]
    lines += [UNUSED_LAST] if last else []
    return "\n".join(lines + ["(infer rup)"]) + "\n"


# A function of the input's own with the name of Z3's index, as the log prints it: nothing is
# known of it. (Z3 lets no input declare `array-ext` itself.)
OWN = [
    ("|(_ array-ext 0)|", "(|(_ array-ext 0)| A B)"),
]
OWN_DECLARATIONS = "(declare-const A (Array Int Int)) (declare-const B (Array Int Int))\n" \
    "(declare-fun %s ((Array Int Int) (Array Int Int)) Int)\n"
OWN_LOG = """
(declare-fun A () (Array Int Int))
(declare-fun B () (Array Int Int))
(declare-fun %s ((Array Int Int) (Array Int Int)) Int)
"""

# An index read as another one. (assertions, the assertions that reading would make of them, a
# model of the first): the first are satisfiable, the second unsatisfiable, and the clause log
# of the second is what the first is checked against.
MISREAD = [
    (["(not (= A B))", "(not (= A C))", same("A", "B", AC)], ["(not (= A B))", "(not (= A C))", same("A", "B", AB)],
     "the index of A and C for that of A and B: A and B differ away from where A and C do"),
    (["(not (= M N))", same("M", "N", MN1, MN0)], ["(not (= M N))", same("M", "N", MN0, MN1)],
     "the two indices of M and N exchanged: M and N differ at (0, 1)"),
    (["(not (= M N))", same("M", "N", MN0, MN0)], ["(not (= M N))", same("M", "N", MN0, MN1)],
     "the first index of M and N for the second: M and N differ at (0, 1)"),
]

# Sample files of z3test (regressions/smtlib-sample, copied to data/): (file, a change of the text
# that makes the input satisfiable, a model of the changed input). The first writes to each of
# two arrays what the other holds at one index; the second swaps cells through arrays with
# names; the third writes ten cells in two orders; the fourth, QF_AUFLIA, twenty cells at
# numerals. Their trimmed logs have 7, 17, 41 and 81 lemmas with the hint `array`, one of them
# extensionality and the others read-over-write, most of those at the index it names.
DATA = Path(__file__).resolve().parent / "data"
BENCHMARKS = [
    ("QF_AX_storeinv_t2_np_nf_ai_00001_001.cvc.smt2",
     ("(store a2 i1 (select a1 i1))", "(store a2 i1 (select a2 i1))"),
     "the second store writes what a2 holds: a1 and a2 differ at i1"),
    ("QF_AX_swap_t3_np_sf_ai_00003_004.cvc.smt2", ("(assert (= e_133 (select a_130 i2)))", ""),
     "e_133 is any element: i0 = i2, and the last write there is e_133 on one side, e_131 on the other"),
    ("QF_AX_storecomm_t1_np_nf_ai_00010_006.cvc.smt2", ("(store a1 i9 e9)", "(store a1 i9 e1)"),
     "the second array holds e1 at i9, the first e9"),
    ("QF_AUFLIA_storecomm_t1_np_sf_ni_00020_006.cvc.smt2", None, None),
]


# A clause log that refutes any input over an array A from Int to Int, were the instance of
# extensionality asserted for arrays that only the log has: S = (store A I 5) and T = (store A I 6)
# with an index I that is no integer. For each of the two: the lemma, read-over-write at the index
# K where it differs from A (K is an integer and I is not, so the reads are equal and the store
# is A), the value at I, and the congruence of the reads at I. K is the index of the store and A
# or that of A and the store (PAIR): the instance is refused for either.
ANY_INPUT = "(declare-const A (Array Int Int))\n(assert (= (select A 0) 0))\n(check-sat)\n"
NOT_AN_INDEX = ["0.5", "(/ 1 2)"]
PAIRS = ["NAME A", "A NAME"]
# The same with the two stores written in the input. Z3 makes (store A (to_int INDEX) 5) of
# (store A INDEX 5), a store at 0, which is another array than the one the log writes.
COERCED = """(declare-const A (Array Int Int))
(assert (= (select A 0) 0))
(assert (= (select (store A INDEX 5) 7) (select A 7)))
(assert (= (select (store A INDEX 6) 7) (select A 7)))
(check-sat)
"""
WRITE_LOG = """
(define-const NAME (Array Int Int) (store A INDEX VALUE))
(define-const $kNAME Int ((_ array-ext 0) PAIR))
(define-const $eNAME Proof (array (not (= NAME A)) (= (select NAME $kNAME) (select A $kNAME))))
(infer (= NAME A) (not (= (select NAME $kNAME) (select A $kNAME))) $eNAME)
(define-const $wNAME Proof (array (not (= INDEX $kNAME)) (not (= (select NAME $kNAME) (select A $kNAME)))))
(infer (= INDEX $kNAME) (= (select NAME $kNAME) (select A $kNAME)) $wNAME)
(define-const $fNAME Proof (farkas 1 (= INDEX $kNAME)))
(infer (not (= INDEX $kNAME)) $fNAME)
(infer (= NAME A) rup)
(define-const $vNAME Proof (array (= VALUE (select NAME INDEX))))
(infer (= (select NAME INDEX) VALUE) $vNAME)
(define-const $cNAME Proof (cc (= (select NAME INDEX) (select A INDEX))))
(define-const $uNAME Proof (euf (= NAME A) (not (= (select NAME INDEX) (select A INDEX))) $cNAME))
(infer (not (= NAME A)) (= (select NAME INDEX) (select A INDEX)) $uNAME)
"""


def forged_log(index, pair=PAIRS[0]):
    """The clause log above for the index term `index`, with the index where a store and A differ
    that of `pair`."""
    lines = ["(declare-fun A () (Array Int Int))", "(assume (= (select A 0) 0))",
             "(declare-fun array (Bool Bool) Proof)", "(declare-fun farkas (Real Bool) Proof)",
             "(declare-fun euf (Bool Bool Proof) Proof)", "(declare-fun cc (Bool) Proof)",
             "(declare-fun rup () Proof)"]
    lines += [WRITE_LOG.strip().replace("PAIR", pair).replace("NAME", name).replace("VALUE", value)
              for name, value in (("$s", "5"), ("$t", "6"))]
    held = ["(= (select $s INDEX) 5)", "(= (select $s INDEX) (select A INDEX))", "(= (select $t INDEX) 6)",
            "(= (select $t INDEX) (select A INDEX))"]
    lines.append("(define-const $z Proof (farkas %s))" % " ".join("1 " + literal for literal in held))
    lines.append("(infer %s $z)" % " ".join("(not %s)" % literal for literal in held))
    lines.append("(infer rup)")
    return "\n".join(lines).replace("INDEX", index) + "\n"


def satisfiable_as_read(source):
    """Whether the input has a model in which every index it states, ((_ array-ext I) a b), is the
    component number I of an index tuple where a and b differ if they do: the input with the
    instance of extensionality for each pair of arrays whose index it states (a place that is
    not stated is a constant of its own). An input that states no index is not changed."""
    context = z3.Context()
    assertions = z3.parse_smt2_string(source, ctx=context)
    stated, seen, pending = {}, set(), list(assertions)
    while pending:
        term = pending.pop()
        if term.get_id() in seen or not z3.is_app(term):
            continue
        seen.add(term.get_id())
        if term.decl().kind() == z3.Z3_OP_ARRAY_EXT:
            pair = (term.arg(0).get_id(), term.arg(1).get_id())
            stated.setdefault(pair, (term.arg(0), term.arg(1), {}))[2][term.decl().params()[0]] = term
        pending.extend(term.children())
    solver = z3.Solver(ctx=context)
    solver.add(assertions)
    for left, right, terms in stated.values():
        places = z3.Z3_get_array_arity(context.ref(), left.sort().ast)
        indices = [terms.get(place, z3.FreshConst(left.sort().domain_n(place), "index")) for place in range(places)]
        solver.add(z3.Or(left == right, z3.Select(left, *indices) != z3.Select(right, *indices)))
    answer = solver.check()
    assert answer != z3.unknown, source
    return answer == z3.sat


def hints(premises, clause):
    """The hints to try on a clause that is no instance: the negated literals with the premises
    (as Z3 writes the lemma), the negated literals alone, and the literals themselves."""
    return [premises + [negated(literal) for literal in clause], [negated(literal) for literal in clause],
            list(clause)]


def input_assertions_only(certificate, count):
    """The certificate with only its first `count` assertions (`A` lines), those of the input."""
    lines, seen = [], 0
    for line in certificate.splitlines():
        if line.startswith("A "):
            seen += 1
            if seen > count:
                continue
        lines.append(line)
    assert seen > count, "the certificate asserts nothing beyond the %d assertions of the input:\n%s" \
        % (count, certificate)
    return "\n".join(lines) + "\n"


def reference_accepts(certificate):
    """Whether refcheck.py accepts the certificate; a certificate it cannot read (a step that
    names an assertion that is not there) is not accepted."""
    try:
        return reference(certificate)
    except (IndexError, KeyError, ValueError):
        return False


class CheckerExtensionalityTests(unittest.TestCase):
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
        self.assertTrue(satisfiable_as_read(source), "the row is to be satisfiable with each index it states "
                        "where the two arrays differ (%s):\n%s" % (model, source))
        result = verified(source, log)
        self.assertFalse(result["accepted"], "a satisfiable input is accepted (%s): %s\n%s\nclause log:\n%s"
                         % (model, result["detail"], result["certificate"], log))

    def test_inputs_that_need_extensionality_certify(self):
        certificates, weakened = {}, 0
        for name, assertions in INPUTS.items():
            source = source_of(assertions, DECLARATIONS)
            log = clause_log(source)
            with self.subTest(name):
                self.assertFalse(satisfiable(source), "the row is to be an unsatisfiable input")
                self.assertIn("array-ext", log, "the clause log names no index where two arrays differ:\n" + log)
                certificates[name] = self.certified(source, log)
            for position, left_out in enumerate(assertions):
                weaker = source_of(assertions[:position] + assertions[position + 1:], DECLARATIONS)
                if not satisfiable(weaker):
                    continue
                weakened += 1
                with self.subTest(name, without=left_out):
                    self.not_accepted(weaker, log, "one assertion left out")
        self.assertEqual(sorted(certificates), sorted(INPUTS), "inputs that need extensionality are not certified")
        self.assertGreaterEqual(weakened, 2 * len(INPUTS) - 3, "too few satisfiable variants were tried")
        for name, what, change, model in CHANGED:
            with self.subTest(changed=name, what=what):
                certificate = change(certificates[name])
                self.assertNotEqual(certificate, certificates[name])
                accepted, summary = z3check(certificate)
                self.assertFalse(accepted, "z3check accepts a satisfiable problem (%s; %s): %s\n%s"
                                 % (what, model, summary, certificate))
                self.assertFalse(reference(certificate), "refcheck.py accepts a satisfiable problem (%s; %s)\n%s"
                                 % (what, model, certificate))

    def test_the_lemma_is_extensionality_and_nothing_more(self):
        for premises, clause, hinted in GENUINE:
            with self.subTest(genuine=clause, premises=premises):
                assertions = premises + [negated(literal) for literal in clause]
                source = source_of(assertions, DECLARATIONS)
                self.assertFalse(satisfiable(source), "the row is to be an instance of extensionality")
                certificate = self.certified(source, axiom_log(premises, clause, hinted, LOG_DECLARATIONS))
                # under an interpretation of the function symbols that the certificate says
                # nothing about, the index is any index: the input's assertions alone have a model
                alone = input_assertions_only(certificate, len(assertions))
                accepted, summary = z3check(alone)
                self.assertFalse(accepted, "z3check accepts a certificate that asserts nothing of the index: %s\n%s"
                                 % (summary, alone))
                self.assertFalse(reference_accepts(alone), "refcheck.py accepts a certificate that asserts nothing "
                                 "of the index:\n" + alone)
        for premises, clause, model in FORGED:
            source = source_of(premises + [negated(literal) for literal in clause], DECLARATIONS)
            for number, hinted in enumerate(hints(premises, clause)):
                with self.subTest(forged=clause, premises=premises, hint=number):
                    self.not_accepted(source, axiom_log(premises, clause, hinted, LOG_DECLARATIONS), model)
        for name, term in OWN:
            equal, reads = "(= A B)", same("A", "B", term)
            source = source_of(["(not %s)" % equal, reads], OWN_DECLARATIONS % name)
            for premise in (False, True):
                premises, clause = (["(not %s)" % equal], ["(not %s)" % reads]) if premise \
                    else ([], [equal, "(not %s)" % reads])
                with self.subTest(declared=name, premises=premises):
                    self.not_accepted(source, axiom_log(premises, clause, ["(not %s)" % equal, reads], OWN_LOG % name),
                                      "the declared function is 0 everywhere, A and B differ away from 0")

    def test_an_index_is_that_of_its_two_arrays_at_its_place(self):
        for premises, clause, hinted in (genuine("A", "B", premise=True), genuine("M", "N", places=2, premise=True)):
            with self.subTest(genuine=clause):  # the readings below are of inputs that certify as they are
                self.certified(source_of(premises + [negated(literal) for literal in clause], DECLARATIONS),
                               axiom_log(premises, clause, hinted, LOG_DECLARATIONS))
        for assertions, misread, model in MISREAD:
            with self.subTest(assertions=assertions, model=model):
                other = source_of(misread, DECLARATIONS)
                self.assertFalse(satisfiable(other), "the row is to be unsatisfiable when misread")
                log = clause_log(other)
                self.assertIn("array-ext", log)
                self.certified(other, log)
                self.not_accepted(source_of(assertions, DECLARATIONS), log, model)

    def test_an_instance_is_over_arrays_of_the_input(self):
        for index, pair in itertools.product(NOT_AN_INDEX, PAIRS):
            with self.subTest(index=index, pair=pair):
                log = forged_log(index, pair)
                self.assertIn("((_ array-ext 0) %s)" % pair.replace("NAME", "$s"), log)
                self.not_accepted(ANY_INPUT, log, "A is 0 everywhere")
                # every other step of the log is justified: what stops it is the two lemmas
                result = verified(ANY_INPUT, log)
                self.assertIn("'array lemma not justified': 2", result["detail"])
                lines = result["certificate"].splitlines()
                self.assertEqual(len([line for line in lines if line.startswith("x ")]), 2, result["certificate"])
                added = [int(line.split()[1]) for line in lines if line.startswith("A ")][1:]
                self.assertEqual({node_lines(result["certificate"])[node][0] for node in added}, {"arr"},
                                 "an instance over a term of the log is asserted:\n" + result["certificate"])
                self.not_accepted(COERCED.replace("INDEX", index), log, "A is 0 everywhere: the stores are at 0")

    def test_an_index_stated_by_the_input_is_where_its_arrays_differ(self):
        source = source_of(STATED, DECLARATIONS)
        self.assertFalse(satisfiable_as_read(source), "the row is to have no model with the index where A and B "
                         "differ")
        log = clause_log(source)  # Z3's own: the core that writes it reads the index that way
        self.assertIn("array-ext", log)
        self.certified(source, log)
        for position, left_out in enumerate(STATED):
            with self.subTest(without=left_out):
                self.not_accepted(source_of(STATED[:position] + STATED[position + 1:], DECLARATIONS), log,
                                  "A and B are equal, or differ at 0 only and the index is 0")

    def test_only_an_instance_that_a_step_names_is_asserted(self):
        source = source_of(UNUSED_INPUT, DECLARATIONS)

        def asserted_and_named(certificate):
            """(the kinds of the nodes asserted after the input's, the assertions that the `a` steps name)."""
            lines = certificate.splitlines()
            asserted = [int(line.split()[1]) for line in lines if line.startswith("A ")]
            return ([node_lines(certificate)[node][0] for node in asserted[len(UNUSED_INPUT):]],
                    sorted(int(line.split()[2]) for line in lines if line.startswith("a ")))

        alone = asserted_and_named(self.certified(source, unused_log(False, False)))
        self.assertEqual(alone, (["|"], [0, 1, 3]), "one instance, named by the step of the lemma")
        for first, last in ((True, False), (False, True), (True, True)):
            with self.subTest(first=first, last=last):
                result = verified(source, unused_log(first, last))
                self.assertFalse(result["accepted"], result["detail"])
                self.assertIn("'array lemma not justified': %d" % (first + last), result["detail"])
                # what is asserted and what the steps name is as without the lemmas that failed
                self.assertEqual(asserted_and_named(result["certificate"]), alone, result["certificate"])

    def test_benchmarks_over_equal_arrays_certify(self):
        for name, changed_text, model in BENCHMARKS:
            source = (DATA / name).read_text(encoding="utf-8")
            log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(),
                                                       clause_log(source), 60, 4096))
            with self.subTest(name):
                self.assertIn("array-ext", log, "the trimmed clause log names no index where two arrays differ")
                self.assertGreaterEqual(len(re.findall(r"\(define-const \S+ Proof \(array ", log)), 4,
                                        "the trimmed clause log has fewer than 4 array lemmas")
                result = verified(source, log)
                self.assertTrue(result["accepted"], "the verified route does not check the benchmark: %s"
                                % result["detail"])
                self.assertTrue(reference(result["certificate"]), "refcheck.py does not accept the certificate "
                                "z3check accepts")
            if changed_text:
                with self.subTest(name, changed=changed_text):
                    self.assertEqual(source.count(changed_text[0]), 1)
                    self.not_accepted(source.replace(*changed_text), log, model)


if __name__ == "__main__":
    unittest.main()
