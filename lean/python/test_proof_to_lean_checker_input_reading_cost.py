"""The normalizer of the verified route reading a large input.

(What follows, the comments on the bounds and the failure messages of the tests describe the
reading as it was when the tests were written, on 2026-12-22 at 34777782d: that is what they
failed on. `from_z3` has since been rewritten the way of the "prototype" below, a walk over the
raw handles through z3.z3core with no wrapper for a node, and makes 71 to 92 calls a node on
the inputs here, against the bound of 250. The class InputReadingTests was added with that
change. The measurements after it are in doc/lean-proof-plan.md.)

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. Before anything of the log is looked at, the
normalizer reads the input: Z3 parses it, and `from_z3` walks every assertion and makes a node
of the certificate's graph for every subterm. The walk goes through z3's Python wrappers. For
one node it asks for `children()` twice (an `ExprRef` per child each time, made and released),
for the `get_id()` of every child twice, for `e.sort()`, and then runs down a chain of
`z3.is_int_value(e)`, `z3.is_rational_value(e)`, `z3.is_const(e)` and `e.decl().kind()` (a
`FuncDeclRef` each time; nine of them before a Boolean connective is recognized). That is about
80 calls of the z3 C API and about 800 Python-level calls for a node, whatever the node is: 45
microseconds a node on this machine, where Z3's own parser takes half a microsecond.

On an input that is large beside its refutation this is the time of the whole route. Measured
2026-12-22 (Apple M-series, build of 34777782d, each stage in a process of its own;
`state/iter-181/scratch/run_stage.py`, `timers.py`, `count.py`):

- QF_IDL parity/10.700.graph (6,501,481 bytes, one assertion, 315,168 nodes; certifies): solve
  7.1 s, trim 0.7 s (the trimmed log is 10,142 bytes: 57 clauses), z3check 0.65 s, the normalizer
  16.7 s with a peak of 894 MB; 14.4 s of it is `from_z3`, 0.14 s Z3's parser, 0.7 s the steps.
- parity/13.400.graph (2,029,676 bytes, 100,221 nodes; certifies): solve and trim 1.5 s, z3check
  0.2 s, the normalizer 5.25 s, 4.55 s of it `from_z3` (82.8 million calls, 79.2 million in
  `from_z3`: 791 a node).
- mathsat/post_office/PO4-10-PO4 (1,281,969 bytes, 87,687 nodes): 4.2 of the normalizer's
  14.2 s. The same 45 microseconds a node on every file measured; it is the largest stage of the
  route on the files whose input is large and whose refutation is short.

"Prototype" below is the tree's normalizer with `from_z3` replaced at run time by a walk over
the raw handles (`state/iter-181/scratch/proto.py`, 100 lines, not for merging as it is): the
id, the ast kind and the declaration kind of a node through z3core, its arguments once, kept on
the stack with it; the sort only where the node kind does not give it; the name and signature
of a declaration once. It writes the same certificates, byte for byte, on the files above
(`pairs.py`, one process a run): 10.700.graph in 4.3 s instead of 16.4 s (`from_z3` 1.9 s),
13.400.graph in 1.3 s instead of 5.2 s (0.59 s; 55 calls a node), PO4-10-PO4 in 10.6 s instead
of 14.1 s; and its counts are the "prototype" numbers in the comments on the bounds.

The tests count the Python-level calls the normalizer makes for a whole certificate
(`sys.setprofile`, the `normalized` helper of test_proof_to_lean_checker_farkas_cost.py): the
count does not depend on the machine, and on these inputs it is what the time is spent on.
The inputs are large beside their refutations, so nearly every call is the reading (95 % on
the benchmark). A count stops at its bound, so a failing run takes a second or two.

- the benchmark, reduced: parity/24.100.graph, the smallest file of the family (150,663 bytes,
  8,081 nodes), copied to data/QF_IDL_parity_24.100.graph.smt2;
- `frame_source(shape, cells)`: `cells` cells that the refutation does not use beside four
  clauses over two Bool variables that it does, in three shapes: "graph", the benchmark's (one
  assertion, a wide conjunction of clauses over Bool variables and difference atoms);
  "terms", linear terms (sums, products by numerals, rational numerals, ite terms, quotients
  and remainders by numerals); "applications", functions over an uninterpreted sort, elements
  of the sort, ite and distinct over them, reads and writes of arrays.

The bound is a number of calls for each node of the certificate's graph, and the tests check
that the graph is still the whole input (the nodes of each kind that the input has): what is
pinned is the cost of reading a node, not how many are read.
"""

import unittest
from pathlib import Path

import lean_arena
import lean_test_support
from test_proof_to_lean_checker_farkas_cost import normalized, trimmed_log, z3check

BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_IDL_parity_24.100.graph.smt2"

# The Python-level calls allowed for each node of the graph, the whole normalizer counted
# (reading the input, the steps, writing the certificate). Measured 2026-12-22: 813 on "graph",
# 811 on "terms", 823 on "applications" (200 cells each; the same at 50), 823 on the benchmark,
# 826 on parity/13.400.graph, of which the reading itself is 785 to 791. With the wrappers kept
# and only the repeated questions taken once (children, the declaration kind) the reading is 408
# a node. Prototype: 84 / 103 / 100 on the three shapes, 110 on the benchmark, 90 on
# 13.400.graph (the reading itself 55 to 71).
CALLS_PER_NODE = 250

# The nodes of the benchmark's graph (8,081) and the calls allowed on it: 250 for each of 8,000.
# Measured 2026-12-22: 6,653,522 calls, 6,340,444 of them in `from_z3`; prototype 886,055.
BENCHMARK_NODES = 8000
BENCHMARK_CALLS = CALLS_PER_NODE * BENCHMARK_NODES

# The cells of a frame in the fast tests and in the slow one (100,012 nodes, the size of
# parity/13.400.graph).
CELLS = 200
LARGE_CELLS = 5000

# The four clauses of the refutation, over two Bool variables that no cell mentions.
CORE = ("(or p q)", "(or p (not q))", "(or (not p) q)", "(or (not p) (not q))")


def graph_cell(i, j):
    """Cell i of the shape "graph" (j: the next cell): its declarations and its clauses."""
    declarations = ["(declare-const s%d Bool)" % i, "(declare-const t%d Bool)" % i,
                    "(declare-const x%d Int)" % i, "(declare-const y%d Int)" % i]
    clauses = ["(or (not t%d) (>= x%d y%d))" % (i, i, i),
               "(or (not s%d) t%d (> (- y%d x%d) 3))" % (i, i, i, j),
               "(=> s%d (xor t%d (= x%d y%d)))" % (j, i, i, j),
               "(= t%d (and s%d (<= (- x%d y%d) (- 2)) (not (< y%d x%d))))" % (j, i, j, i, i, j)]
    return declarations, clauses


def terms_cell(i, j):
    """Cell i of the shape "terms": three reals, two integers and a Bool variable."""
    declarations = ["(declare-const u%d Real)" % i, "(declare-const v%d Real)" % i, "(declare-const w%d Real)" % i,
                    "(declare-const m%d Int)" % i, "(declare-const n%d Int)" % i, "(declare-const c%d Bool)" % i]
    clauses = ["(or c%d (<= (+ (* 3.0 u%d) (* (/ 1.0 2.0) v%d) (- w%d)) (/ %d.0 3.0)))" % (i, i, j, i, 7 + i),
               "(or (not c%d) (= (- u%d v%d) (* 2.0 (+ w%d 1.5))))" % (i, j, i, i),
               "(or c%d (< (ite c%d u%d (+ v%d %d.25)) (* (- 4.0) w%d)))" % (j, i, i, i, i, j),
               "(or (not c%d) (>= (div m%d 3) (+ (mod n%d 5) (* 2 m%d) %d)))" % (j, i, i, j, i),
               "(or c%d (distinct (ite c%d m%d n%d) (- n%d) (+ m%d n%d)))" % (i, j, i, j, i, j, i)]
    return declarations, clauses


def applications_cell(i, j):
    """Cell i of the shape "applications": two elements of the sort U, an integer, an array and a
    Bool variable, under the functions f, g, h and r."""
    declarations = ["(declare-const a%d U)" % i, "(declare-const b%d U)" % i, "(declare-const k%d Int)" % i,
                    "(declare-const A%d (Array Int Int))" % i, "(declare-const c%d Bool)" % i]
    clauses = ["(or c%d (= (f a%d) b%d) (not (= (g a%d b%d) (f (f b%d)))))" % (i, i, j, i, j, i),
               "(or (not c%d) (distinct a%d b%d (f a%d)))" % (i, i, j, j),
               "(or c%d (= (h a%d) (ite (= a%d b%d) 0 (h (g b%d a%d)))))" % (j, i, i, j, i, j),
               "(or (not c%d) (< (r k%d (ite c%d a%d b%d)) (r (h b%d) a%d)))" % (j, i, i, i, j, i, j),
               "(or c%d (= (select (store A%d k%d (h a%d)) k%d) (select A%d (+ k%d 1))))" % (i, i, i, i, j, j, i)]
    return declarations, clauses


# shape -> (the logic, the declarations before the cells, the cell, whether the clauses are one
# assertion, the least number of nodes a cell adds to the graph, the nodes of some kinds that
# `cells` cells have in all). Measured 2026-12-22 at 200 cells: 4,012 / 7,553 / 7,011 nodes
# (the numerals of "terms" are shared between cells, so its nodes are not a multiple).
SHAPES = {
    "graph": (
        "QF_IDL", [], graph_cell, True, 20,
        lambda cells: {"bv": 2 * cells + 2, "iv": 2 * cells, "&": cells + 1, "xor": cells, "=>": cells,
                       "<=>": cells, "-": 2 * cells, ">=": cells, ">": cells, "<=": cells, "<": cells}),
    "terms": (
        None, [], terms_cell, False, 37,
        lambda cells: {"bv": cells + 2, "rv": 3 * cells, "iv": 2 * cells, "*": 5 * cells, "+": 5 * cells,
                       "div": 2 * cells, "mod": cells, "ite": 2 * cells, "distinct": cells, "~": 2 * cells + 1}),
    "applications": (
        None, ["(declare-sort U 0)", "(declare-fun f (U) U)", "(declare-fun g (U U) U)", "(declare-fun h (U) Int)",
               "(declare-fun r (Int U) Real)"], applications_cell, False, 35,
        lambda cells: {"bv": cells + 2, "iv": 4 * cells, "fi": 11 * cells, "fr": 2 * cells, "ite": 2 * cells,
                       "distinct": cells, "arr": 1}),
}


def frame_source(shape, cells):
    """`cells` cells of a shape, chained in a ring (a cell mentions the next one), and the four
    clauses of CORE: unsatisfiable by those alone, so the refutation uses no cell."""
    logic, declarations, cell, one_assertion, _, _ = SHAPES[shape]
    lines = (["(set-logic %s)" % logic] if logic else []) + list(declarations)
    lines += ["(declare-const p Bool)", "(declare-const q Bool)"]
    clauses = []
    for i in range(cells):
        declared, stated = cell(i, (i + 1) % cells)
        lines += declared
        clauses += stated
    clauses += CORE
    if one_assertion:
        lines.append("(assert (and\n  %s))" % "\n  ".join(clauses))
    else:
        lines += ["(assert %s)" % clause for clause in clauses]
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def node_kinds(certificate):
    """kind -> the number of nodes of that kind in a certificate's graph."""
    kinds = {}
    for line in certificate.splitlines():
        if line.startswith("n "):
            kind = line.split()[2]
            kinds[kind] = kinds.get(kind, 0) + 1
    return kinds


# What the reading makes of an input, whatever it costs: an input over every operator that is
# read, and the nodes of its graph in the order they are made (`number kind arguments : sort`),
# as the reading through z3's Python wrappers made them (the normalizer of 34777782d).
READ = """\
(declare-sort U 0)
(declare-fun f (U) U) (declare-fun f (Int) Int) (declare-fun g (U Int) Real)
(declare-const a U) (declare-const b U) (declare-const x Int) (declare-const y Int) (declare-const r Real)
(declare-const p Bool) (declare-const x Real) (declare-const A (Array Int U)) (declare-const M (Array Int Int Real))
(assert (=> p (xor (= (f a) b) (distinct a b (f b)))))
(assert (= p (and (<= (+ (as x Int) (* 2 y) (- 3)) (div (as x Int) 4)) (< (mod y 3) (f (as x Int)))
                  (or (>= r (/ r 2.0)) (> (g a y) 0.125) true (not false)))))
(assert (= (select (store A y a) (as x Int)) (ite p a (select A (- (as x Int) y 1)))))
(assert (not (= (select M y y) (* (/ 1.0 3.0) (- (as x Real))))))
(assert (= r (ite (= p (< r 0.0)) 12345678901234567890.5 (+ r (as x Real) 2.0))))
"""
READ_NODES = [
    "0 iv b U : U", "1 fi 0 0 : U", "2 iv a U : U", "3 distinct 2 0 1 : Bool", "4 fi 0 2 : U", "5 = 4 0 : Bool",
    "6 xor 5 3 : Bool", "7 bv p : Bool", "8 => 7 6 : Bool", "9 F  : Bool", "10 ! 9 : Bool", "11 T  : Bool",
    "12 k 1/8 : Real", "13 iv y : Int", "14 fr 1 2 13 : Real", "15 > 14 12 : Bool", "16 k 2 : Real", "17 rv r : Real",
    "18 k 1/2 : Real", "19 * 1/2 17 : Real", "20 >= 17 19 : Bool", "21 | 20 15 11 10 : Bool", "22 iv x : Int",
    "23 fi 2 22 : Int", "24 k 3 : Int", "25 div 13 3 : Int", "26 mod 13 3 25 : Int", "27 < 26 23 : Bool",
    "28 k 4 : Int", "29 div 22 4 : Int", "30 ~ 24 : Int", "31 * 2 13 : Int", "32 + 22 31 30 : Int",
    "33 <= 32 29 : Bool", "34 & 33 27 21 : Bool", "35 <=> 7 34 : Bool", "36 k 1 : Int", "37 - 22 13 : Int",
    "38 - 37 36 : Int", "39 iv A (Array Int U) : (Array Int U)", "40 fi 3 39 38 : U", "41 ite 7 2 40 : U",
    "42 fi 4 39 13 2 : (Array Int U)", "43 arr 3 4 : Bool", "44 fi 3 42 22 : U", "45 = 44 41 : Bool",
    "46 rv x : Real", "47 ~ 46 : Real", "48 k 1/3 : Real", "49 * 1/3 47 : Real",
    "50 iv M (Array Int Int Real) : (Array Int Int Real)", "51 fr 5 50 13 13 : Real", "52 = 51 49 : Bool",
    "53 ! 52 : Bool", "54 + 17 46 16 : Real", "55 k 24691357802469135781/2 : Real", "56 k 0 : Real",
    "57 < 17 56 : Bool", "58 <=> 7 57 : Bool", "59 ite 58 55 54 : Real", "60 = 17 59 : Bool",
]
READ_ASSERTIONS = [8, 35, 45, 53, 60]
# (number, name, the sorts of the parameters, the sort, whether it is an array sort's own)
READ_FUNCTIONS = [
    (0, "f", ("U",), "U", False), (1, "g", ("U", "Int"), "Real", False), (2, "f", ("Int",), "Int", False),
    (3, "select", (("Array", "Int", "U"), "Int"), "U", True),
    (4, "store", (("Array", "Int", "U"), "Int", "U"), ("Array", "Int", "U"), True),
    (5, "select", (("Array", "Int", "Int", "Real"), "Int", "Int"), "Real", True),
]

# Terms that are not read, and the refusal of each (a part of its message).
NOT_READ = [
    ("a quantifier", "(declare-const p Bool)", "(or p (forall ((i Int)) (> i 0)))",
     "unsupported term: a quantifier"),
    ("a quantifier over a formula without its variable", "(declare-const p Bool)", "(forall ((i Int)) p)",
     "unsupported term: a quantifier"),
    ("an existential quantifier", "(declare-const p Bool)", "(not (exists ((i Int)) (and p (> i 0))))",
     "unsupported term: a quantifier"),
    # refused where it is met: nothing of its body is looked at, whatever is not read there
    ("a quantifier over a sort that is not read", "(declare-const p Bool)", "(forall ((v (_ BitVec 4))) (= v #x1))",
     "unsupported term: a quantifier"),
    ("a lambda", "(declare-const A (Array Int Int))", "(= A (lambda ((i Int)) 1))", "unsupported term: a lambda"),
    # Z3 calls pi a numeral (Z3_NUMERAL_AST: a term that is its own value); it has no numeral's value
    ("a constant of the reals that is no numeral", "(declare-const r Real)", "(> r pi)", "unsupported operator: pi"),
    ("a function of the reals", "(declare-const r Real)", "(> r (sin r))", "unsupported operator: sin"),
    ("a floor conversion", "(declare-const x Real)", "(= (to_int x) 1)", "unsupported operator: ToInt"),
    ("a bit-vector", "(declare-const v (_ BitVec 4))", "(= v #x1)", "unsupported sort: BitVec(4)"),
    ("a bit-vector numeral", "(declare-const p Bool)", "(or p (= #x1 #x2))", "unsupported sort: BitVec(4)"),
    ("an operator over a sort that is not read", "(declare-const v (_ BitVec 4))", "(bvult (bvadd v v) v)",
     "unsupported sort: BitVec(4)"),
    ("a function to a sort that is not read", "(declare-fun f (Int) String)", "(= (f 1) (f 2))",
     "unsupported sort: String"),
    # a product of Int terms is read (test_proof_to_lean_checker_products.py); the checker's theorem
    # is about rational values of the Real terms, and r * r = 2 has a real solution and no rational one
    ("a product of two Real variables", "(declare-const r Real) (declare-const s Real)", "(= (* r s) 1.0)",
     "unsupported product of Real terms"),
    ("a Real square", "(declare-const r Real)", "(= (* r r) 2.0)", "unsupported product of Real terms"),
    ("a Real product with a cast", "(declare-const x Int) (declare-const r Real)",
     "(= (* (to_real x) r) 2.0)", "unsupported product of Real terms"),
    ("a division by a variable", "(declare-const r Real) (declare-const s Real)", "(= (/ r s) 1.0)",
     "division by a term that is not a nonzero numeral"),
    ("a quotient by 0", "(declare-const x Int)", "(= (div x 0) 1)", "unsupported divisor of div"),
    ("a remainder by a variable", "(declare-const x Int) (declare-const y Int)", "(= (mod x y) 1)",
     "unsupported divisor of mod"),
    ("a constant array", "(declare-const A (Array Int Int))", "(= A ((as const (Array Int Int)) 0))",
     "unsupported operator: K"),
    ("an array of formulas", "(declare-const A (Array Int Bool))", "(select A 1)",
     "unsupported sort of the function select: Bool"),
    ("a write of a formula", "(declare-const A (Array Int Bool))", "(= A (store A 1 true))",
     "unsupported sort of the elements of a store: Bool"),
    ("a Bool-valued function", "(declare-fun q (Int) Bool)", "(q 1)", "unsupported sort of the function q: Bool"),
    ("a datatype", "(declare-datatypes ((D 0)) (((one) (two))))", "(= one two)", "unsupported sort: D"),
]


def reading(source):
    """The graph that the normalizer's reading makes of the assertions of an input, and their
    nodes."""
    import sys
    if str(lean_arena.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_arena.CHECKER_DIR))
    import z3
    import z3cert
    graph, memo = z3cert.Graph(), {}
    return graph, [z3cert.from_z3(graph, assertion, memo) for assertion in z3.parse_smt2_string(source, ctx=z3.Context())]


def node_lines(graph):
    """The nodes of a graph, a line each: `number kind arguments : sort`."""
    import z3cert

    def text(sort):
        return z3cert.sort_text(sort) if isinstance(sort, tuple) else str(sort)

    return ["%d %s %s : %s" % (number, kind, " ".join(map(text, args)), text(sort))
            for number, ((kind, args), sort) in enumerate(zip(graph.nodes, graph.sorts))]


class InputReadingTests(unittest.TestCase):
    """What is read, with no count of what it costs."""

    def test_the_graph_of_an_input_is_the_one_read_through_the_wrappers(self):
        """Every operator that is read, twice over where a name has two signatures or two
        sorts: the nodes, their order and their sorts, the function numbers and the nodes of
        the assertions are those of the reading before it walked raw handles."""
        graph, assertions = reading(READ)
        self.assertEqual(node_lines(graph), READ_NODES)
        self.assertEqual(assertions, READ_ASSERTIONS)
        self.assertEqual(sorted((number, name, tuple(params), sort, builtin) for (name, params, sort, builtin), number
                                in graph.function_index.items()), READ_FUNCTIONS)
        self.assertEqual(sorted(graph.usorts), ["U"])
        self.assertEqual(sorted(graph.arrays), [("Array", "Int", "Int", "Real"), ("Array", "Int", "U")])
        self.assertEqual(list(graph.axioms), [("Array", "Int", "U")])
        self.assertTrue(graph.quotients)

    def test_numerals_are_read_by_their_value(self):
        """Numerals made through the API (the parser writes a negative one as a negation): an
        integer, a negative one, one beyond 64 bits, a fraction, a negative fraction, and a
        real that is a whole number, each a node `k` of its value and sort."""
        import sys
        from fractions import Fraction
        if str(lean_arena.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_arena.CHECKER_DIR))
        import z3
        import z3cert
        context = z3.Context()
        rows = [(z3.IntVal(7, context), Fraction(7), "Int"), (z3.IntVal(-5, context), Fraction(-5), "Int"),
                (z3.IntVal(-(10 ** 40) - 1, context), Fraction(-(10 ** 40) - 1), "Int"),
                (z3.RealVal("1/3", context), Fraction(1, 3), "Real"), (z3.RealVal("-7/2", context), Fraction(-7, 2), "Real"),
                (z3.RealVal("0.125", context), Fraction(1, 8), "Real"), (z3.RealVal(4, context), Fraction(4), "Real"),
                (z3.RealVal("-%d/%d" % (10 ** 30 + 1, 10 ** 25), context), Fraction(-(10 ** 30) - 1, 10 ** 25), "Real")]
        for numeral, value, sort in rows:
            with self.subTest(numeral=str(numeral), sort=sort):
                graph = z3cert.Graph()
                node = z3cert.from_z3(graph, numeral, {})
                self.assertEqual(graph.nodes[node], ("k", (value,)))
                self.assertIs(type(graph.nodes[node][1][0]), Fraction)
                self.assertEqual(graph.sorts[node], sort)

    def test_what_is_not_read_is_refused(self):
        """A term that z3 calls a numeral and that has no value, an operator or a sort outside
        the fragment: each refused with the message it had when the wrappers were asked. A
        quantifier or a lambda (a term with no declaration to ask for) is refused as
        `unsupported term` and named, where the wrappers raised their own `Z3 application
        expected`; so is a bound variable, which only the API gives without its quantifier."""
        for what, declarations, assertion, reason in NOT_READ:
            with self.subTest(what):
                with self.assertRaises(ValueError) as refusal:
                    reading("%s\n(assert %s)\n" % (declarations, assertion))
                self.assertIn(reason, str(refusal.exception))
        import z3
        import z3cert
        context = z3.Context()
        for what, term in (("a bound variable", z3.Var(0, z3.IntSort(context))),
                           ("a bound variable under an operator", z3.Var(1, z3.IntSort(context)) + 1 > 0)):
            with self.subTest(what):
                with self.assertRaises(ValueError) as refusal:
                    z3cert.from_z3(z3cert.Graph(), term, {})
                self.assertEqual(str(refusal.exception), "unsupported term: a bound variable")

    def test_a_term_shared_by_assertions_is_one_node(self):
        """The nodes read are kept by z3's id across the assertions: a subterm of two
        assertions is read once, and a second reading of an assertion adds nothing."""
        source = ("(declare-const x Int) (declare-fun f (Int) Int)\n(assert (> (f (+ x 1)) 0))\n"
                  "(assert (< (f (+ x 1)) 5))\n(assert (> (f (+ x 1)) 0))\n")
        graph, assertions = reading(source)
        self.assertEqual(len(graph.nodes), 8, node_lines(graph))  # x, 1, +, f, 0, >, 5, <
        self.assertEqual(assertions[0], assertions[2])
        self.assertEqual(len(graph.functions), 1)


class InputReadingCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()

    def certified(self, result, what):
        """The run justified every step with no obligation, and z3check accepts its certificate."""
        self.assertTrue(result["done"] and not result["stats"].get("x") and not result["stats"].get("o"),
                        "the normalizer does not justify %s: %s" % (what, result["stats"]))
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, "z3check on %s: %s" % (what, summary))

    def read_within_its_calls(self, shape, cells):
        """A frame of `cells` cells: the normalizer makes at most CALLS_PER_NODE calls for each
        node of the graph, the graph has the nodes of the input, and z3check accepts."""
        least, expected = SHAPES[shape][4], SHAPES[shape][5](cells)
        source = frame_source(shape, cells)
        log = trimmed_log(source)
        self.assertLess(len(log), 2000, "Z3's refutation uses the cells: pin another input")
        limit = CALLS_PER_NODE * least * cells
        result = normalized(source, log, limit)
        if result["over"]:
            self.fail(
                "the normalizer made more than %d calls on %d cells of the shape %r (stopped there): over %d "
                "for each of the %d nodes that the cells have at least. Its reading of the input (`from_z3`) "
                "asks z3's Python wrappers for the children of a node twice, an ExprRef each, and for its "
                "declaration up to nine times: about 800 calls a node (2026-12-22), where a walk over the raw "
                "handles takes about 60."
                % (limit, cells, shape, CALLS_PER_NODE, least * cells))
        kinds = node_kinds(result["certificate"])
        self.assertGreaterEqual(sum(kinds.values()), least * cells, "the graph is not the whole input: %s" % kinds)
        self.assertEqual({kind: kinds.get(kind, 0) for kind in expected}, expected,
                         "the graph does not have the input's nodes of these kinds")
        self.certified(result, "%d cells of the shape %r" % (cells, shape))

    def test_a_parity_benchmark_is_read_within_its_calls(self):
        """QF_IDL parity/24.100.graph, one assertion of 8,081 nodes with a trimmed log of 69
        clauses: the normalizer stays under 250 calls for each of 8,000 nodes (today 823: 6.65
        million calls, 95 % of them reading the input), states the whole input, and z3check
        accepts its certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), BENCHMARK_CALLS)
        if result["over"]:
            self.fail(
                "the normalizer made more than %d calls on %s (stopped there; 6,653,522 on 2026-12-22, of them "
                "6,340,444 in `from_z3`, which reads the input's 8,081 nodes through z3's Python wrappers: 785 "
                "calls a node)" % (BENCHMARK_CALLS, BENCHMARK.name))
        kinds = node_kinds(result["certificate"])
        self.assertGreaterEqual(sum(kinds.values()), BENCHMARK_NODES, "the graph is not the whole input: %s" % kinds)
        self.certified(result, BENCHMARK.name)

    def test_a_wide_conjunction_of_clauses_is_read_within_its_calls_per_node(self):
        """The benchmark's shape, generated: one assertion, a conjunction of 804 clauses over
        Bool variables and difference atoms, 4,012 nodes (today 813 calls a node)."""
        self.read_within_its_calls("graph", CELLS)

    def test_linear_terms_are_read_within_their_calls_per_node(self):
        """1,004 assertions over sums, products by numerals, rational numerals, ite terms,
        quotients and remainders: 7,553 nodes (today 811 calls a node)."""
        self.read_within_its_calls("terms", CELLS)

    def test_applications_are_read_within_their_calls_per_node(self):
        """1,004 assertions over functions and elements of an uninterpreted sort, ite and
        distinct over them, and reads and writes of arrays: 7,011 nodes (today 823 calls a
        node)."""
        self.read_within_its_calls("applications", CELLS)

    @lean_test_support.slow("normalizes an input of 100,012 nodes with every call counted: 5 s under the bound")
    def test_a_conjunction_of_100_000_nodes_is_read_within_its_calls_per_node(self):
        """The shape "graph" at the size of parity/13.400.graph (100,012 nodes in 20,004
        clauses): the same bound for each node as at 4,012, so the reading stays linear in the
        input (today 813 calls a node, stopped at 25 million)."""
        self.read_within_its_calls("graph", LARGE_CELLS)


if __name__ == "__main__":
    unittest.main()
