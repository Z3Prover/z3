"""The normalizer of the verified route looking for the assertion that an input clause comes from.

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. For every clause that the log assumes, the
normalizer writes a step `a ID ASSERTION LITERALS` that names an assertion of the input which
implies the clause by its keys; the checker checks that one implication. The log does not say
which assertion a clause comes from, so the normalizer looks for it (`find_assertion`): it
takes every assertion that shares a variable or an application with the clause, in the order
of the input, and asks `Keys.implies` of each until one answers yes. A candidate that does not
imply the clause costs a walk over all of its keys, and the walk starts again for the next
clause. So a clause costs the size of every assertion over its variables that stands before
its own, and an input costs the product of its clauses and those sizes.

Measured 2026-12-23 (Apple M-series, build of 000a618a3, each stage in a process of its own;
`state/iter-184/scratch/run_stage.py`, `timers.py`, `who.py`, `bench.py`, `fam.py`):

- QF_UF 2018-Goel-hwbench/QF_UF_sokoban.3.prop1_ab_br_max (1,391,629 bytes, 7,643 assertions;
  certifies): solve 0.5 s, trim 1.1 s, z3check 0.07 s, the normalizer 3.35 s; 2.65 s of it is
  `find_assertion` for the 1,463 assumed clauses. The input asserts `distinct` over 209
  elements of a sort twice (the values of a 32-bit register): a conjunction of 21,736
  disequalities by its key, and a candidate for most clauses, which are about those elements.
  Before a clause's own assertion is reached, 40 candidates are asked on average (59,422 in
  all) and 27.2 million keys are walked, nearly all of them in the two `distinct` assertions.
- The same file reduced to the assertions its refutation uses (BENCHMARK below; 203,970 bytes,
  1,391 assertions, 1,458 assumed clauses; certifies): the normalizer 3.06 s, 2.61 s of it in
  `find_assertion` (31,514 candidates asked, 22 a clause; 27.1 million keys walked), 53.5
  million Python-level calls.

"Prototype" below is the tree's normalizer with `find_assertion` replaced at run time
(`state/iter-184/scratch/proto.py`, 40 lines, not for merging as it is): one index over all
the assertions, key -> the assertions that have the key as a conjunct or as a member of a
conjunct that is a disjunction; the assertions found there under the clause's keys are asked
first, and the walk over every candidate is kept for a clause that none of them implies. It
writes a certificate of the same size and steps that z3check accepts: the reduced benchmark in
0.45 s instead of 3.06 s (`find_assertion` 0.01 s, 2.03 million calls); its counts are the
"prototype" numbers in the comments on the bounds.

The tests count the Python-level calls the normalizer makes for a whole certificate
(`sys.setprofile`, the `normalized` helper of test_proof_to_lean_checker_farkas_cost.py): the
count does not depend on the machine. A count stops at its bound, so a failing run is short.

- the benchmark, reduced: data/QF_UF_hwbench_sokoban.3.prop1_reduced.smt2;
- `cells_source(cells, values, conjoined)`, the benchmark's shape generated: `values`
  elements c_j of a sort, pairwise distinct by one `distinct` assertion that is stated first,
  and `cells` cells that the refutation needs one by one; the clauses of cell i are about the
  elements c_(i mod values) and the next one. With many values the `distinct` is the wide
  assertion that every clause passes; with two values every clause shares an element with
  every other, so the candidates of a clause are all the clauses before it.

What a search must still find is in AssertionSearchTests (logs written by hand; they pass
before the change): a clause that an assertion implies only through a disjunction of
conjunctions, under nested conjunctions, as a weaker clause, behind other assertions over the
same variables, and a pair of a `distinct`.

Since iteration 184 (2026-12-23) `find_assertion` asks no assertion. It has one table over
the keys under all the assertions, key -> the conjunctions and disjunctions it is a member
of, and marks the keys that imply the clause upward from the clause's own: a conjunction once
one member is marked, a disjunction once all are, until the key of an assertion is marked.
That is `Keys.implies` asked of every assertion at once (the random test below), and it
costs the keys marked and the keys they are members of. Measured after the change, the same
commands: the full benchmark's normalizer 0.73 s instead of 3.35 s (`find_assertion` 0.02 s;
3,488,511 calls), the reduced one 0.51 s instead of 3.14 s (2,014,471 calls), the same
steps, two `a` steps naming another assertion that implies their clause; z3check accepts
both.

The marking is loops inside one function, which a count of calls does not see, so
AssertionSearchLineTests count the lines that the modules of lean/checker execute (the
`normalized` helper of test_proof_to_lean_checker_case_search_cost.py) on inputs written by
hand where a key is shared by every assertion: a literal of every input clause, and a wide
conjunction under every assertion. Two more pin what keeps the marking from the square where
the search stays exact without it (with either removed every other test of this module
passes): the order in which the clause's keys are followed (the shared literal named after
every other one, so that the order of the keys alone would follow it first), and the
position kept for a disjunction that waits for a member (wide clauses that a unit
simplified, which no assertion implies).
"""

import random
import types
import unittest
from pathlib import Path
from unittest import mock

import lean_proof_checker
import lean_test_support
from test_proof_to_lean_checker_case_search_cost import normalized as normalized_by_lines
from test_proof_to_lean_checker_farkas_cost import checker_modules, normalized, trimmed_log, z3check

BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_UF_hwbench_sokoban.3.prop1_reduced.smt2"

# The calls allowed on the reduced benchmark (7,330 nodes, 1,458 assumed clauses, 4,239 steps).
# Measured 2026-12-23: 53,456,639, of which the search for the assertions of the assumed
# clauses is all but 2 million; prototype 2,031,267.
# After the change (iteration 184): 2,014,471.
BENCHMARK_CALLS = 8_000_000

# The elements of the benchmark's wide `distinct` (209: 21,736 pairs), and of a narrow one.
WIDE, NARROW = 209, 16

# The calls allowed for each pair that a `distinct` has more than a narrower one, the cells
# being the same: what it costs to read the pair and make its key, once. Measured 2026-12-23
# at 300 cells, 209 values against 16 (21,616 pairs more): 1,218 calls a pair (792,650 ->
# 26,968,772 calls: every pair is walked again for nearly every clause); prototype 21.4
# (390,424 -> 853,191). At 2,000 cells: 7,551 a pair (14,591,719 -> 177,825,957, 9.3 s
# uncounted); prototype 21.3 (2,561,608 -> 3,022,929, 0.6 s). After the change (iteration
# 184): 21.3 a pair at both sizes (376,792 -> 838,213; 2,471,471 -> 2,931,446, 0.5 s).
CALLS_PER_PAIR = 100
CELLS = 300
LARGE_CELLS = 2000

# Cells over two values, every clause sharing an element with every other: 4 times the cells
# may cost 6 times the calls. Measured 2026-12-23: 788,899 -> 8,398,041 calls (10.6 times; the
# candidates asked grow with the square); prototype 338,083 -> 1,344,975 (3.98 times). After
# the change (iteration 184): 330,058 -> 1,312,950 (3.98 times; 0.06 and 0.24 s uncounted
# where the base took 0.15 and 1.32 s).
SHARED_SIZES = (250, 1000)
SHARED_GROWTH = 6

# Inputs written by hand in which every assertion holds one key (AssertionSearchLineTests), n
# and 4 n assertions, and the growth allowed for the lines the normalizer executes. Measured
# 2026-12-23, lines before -> after the change: a literal of every clause, 250 / 1,000
# assertions: 1,065,912 / 15,136,287 (14.2 times) -> 138,171 / 550,671 (3.99 times); one
# conjunction of n members under each of n assertions, 300 / 1,200 (both wider than the
# bound to which a nested conjunction is spliced): 3,325,355 / 50,022,555 (15.0 times) ->
# 272,226 / 1,090,126 (4.00 times).
# The two inputs that pin a device of the marking (measured 2026-12-23, after the change and
# with the device removed): the literal of every clause named last, 250 / 1,000 clauses:
# 143,267 / 570,017 lines (3.98 times); the clause's keys followed in the order of the keys
# 420,638 / 5,054,513 (12.0 times; the review: 0.60 s instead of 0.01 s in the search at
# 4,000); before the change 1,078,303 / 15,184,678 (14.1 times). 8 disjunctions of n + 1
# members that each lack one, n = 250 / 1,000: 734,416 / 2,916,916 lines (3.97 times); a
# disjunction read from its first member each time it is reached 8,702,416 / 130,788,916
# (15.0 times; the review: 22.8 s instead of 0.05 s in the search at 4,000). Before the
# change the last one was linear (860,715 / 3,415,965): the marking must not make it worse.
HUB_SIZES = (250, 1000)
ROOTED_SIZES = (300, 1200)
LACKING = 8
LINE_GROWTH = 6


def cells_source(cells, values, conjoined):
    """`values` elements c_j of a sort U, pairwise distinct (one `distinct`, the first
    assertion), and `cells` cells. Cell i has a register x_i : U and Booleans s_i, t_i:
        (or (not s_i) (= x_i c_a))   (or (not s_i) (= x_i c_b))   a = i mod values, b = a + 1
        (or s_i (not t_i) t_(i+1))
    one assertion each, or with `conjoined` one conjunction for the cell. With (or s_0 t_0) and
    (or s_0 (not t_cells)) the input is unsatisfiable: every s_i is false by an equality lemma
    over a pair of the distinct, so t_0, ..., t_cells are true. Every cell is used, and no
    assertion is a unit, so Z3 restates none of them."""
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    lines += ["(declare-const c%d U)" % j for j in range(values)]
    for i in range(cells):
        lines += ["(declare-const x%d U)" % i, "(declare-const s%d Bool)" % i, "(declare-const t%d Bool)" % i]
    lines.append("(declare-const t%d Bool)" % cells)
    lines.append("(assert (distinct %s))" % " ".join("c%d" % j for j in range(values)))
    for i in range(cells):
        a, b = i % values, (i + 1) % values
        clauses = ["(or (not s%d) (= x%d c%d))" % (i, i, a), "(or (not s%d) (= x%d c%d))" % (i, i, b),
                   "(or s%d (not t%d) t%d)" % (i, i, i + 1)]
        if conjoined:
            lines.append("(assert (and %s))" % " ".join(clauses))
        else:
            lines += ["(assert %s)" % clause for clause in clauses]
    lines += ["(assert (or s0 t0))", "(assert (or s0 (not t%d)))" % cells, "(check-sat)"]
    return "\n".join(lines) + "\n"


def pairs(values):
    """The disequalities of a `distinct` over `values` elements."""
    return values * (values - 1) // 2


def assumed(log):
    """The clauses that a clause log assumes."""
    return sum(1 for line in log.splitlines() if line.startswith("(assume "))


def step_lines(certificate, kind):
    """The steps of one kind in a certificate, as lists of words."""
    return [line.split() for line in certificate.splitlines() if line.startswith(kind + " ")]


# What the search finds, whatever it costs: (what, the input, the clause log, the assertion
# that the `a` step of each assumed clause names, in the order of the log).
BOOLS = "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (declare-const d Bool)\n"
LOG_BOOLS = "(declare-fun a () Bool)\n(declare-fun b () Bool)\n(declare-fun c () Bool)\n(declare-fun d () Bool)\n"
RUP = "(declare-fun rup () Proof)\n(infer rup)\n"
FOUND = [
    ("a disjunction of conjunctions that each have the literal",
     BOOLS + "(assert (or (and a b) (and a c)))\n(assert (not a))\n",
     LOG_BOOLS + "(assume a)\n(assume (not a))\n" + RUP, [0, 1]),
    ("a disjunction of conjunctions, a literal of the clause in each",
     BOOLS + "(assert (or (and a b) (and c d) (and b d)))\n(assert (not b))\n(assert (not d))\n",
     LOG_BOOLS + "(assume b d)\n(assume (not b))\n(assume (not d))\n" + RUP, [0, 1, 2]),
    ("a conjunct under nested conjunctions",
     BOOLS + "(assert (and a (and b (and (or c d) a))))\n(assert (and (not c) (not d)))\n",
     LOG_BOOLS + "(assume c d)\n(assume (not c))\n(assume (not d))\n" + RUP, [0, 1, 1]),
    ("a disjunction under a disjunction",
     BOOLS + "(assert (or a (or b c)))\n(assert (and (not a) (not b) (not c)))\n",
     LOG_BOOLS + "(assume a b c)\n(assume (not a))\n(assume (not b))\n(assume (not c))\n" + RUP, [0, 1, 1, 1]),
    ("a weaker clause than the assertion",
     BOOLS + "(assert (or a b))\n(assert (and (not a) (not b) (not c)))\n",
     LOG_BOOLS + "(assume a b c)\n(assume (not a))\n(assume (not b))\n(assume (not c))\n" + RUP, [0, 1, 1, 1]),
    # the first three assertions share every variable of the clause and do not imply it
    ("behind assertions over the same variables",
     BOOLS + "(assert (or a b c d))\n(assert (and (or a b c) (or a (not b)) (or (not a) d)))\n"
     "(assert (or (and a c) (and c d)))\n(assert (or a b))\n(assert (not a))\n(assert (not b))\n",
     LOG_BOOLS + "(assume a b)\n(assume (not a))\n(assume (not b))\n" + RUP, [3, 4, 5]),
    ("a pair of a distinct, and clauses over its elements behind it",
     "(declare-sort U 0) (declare-const c0 U) (declare-const c1 U) (declare-const c2 U) (declare-const c3 U)\n"
     "(declare-const x U) (declare-const s Bool)\n"
     "(assert (distinct c0 c1 c2 c3))\n(assert (or (not s) (= x c1)))\n(assert (or (not s) (= x c3)))\n(assert s)\n",
     "(declare-sort U 0)\n(declare-fun c1 () U)\n(declare-fun c3 () U)\n(define-const $1 Bool (= c1 c3))\n"
     "(assume (not $1))\n(declare-fun s () Bool)\n(declare-fun x () U)\n(define-const $2 Bool (= x c1))\n"
     "(assume (not s) $2)\n(define-const $3 Bool (= x c3))\n(assume (not s) $3)\n(assume s)\n"
     "(declare-fun euf (Bool Bool Bool Proof) Proof)\n(declare-fun cc (Bool) Proof)\n"
     "(define-const $4 Bool (= $1 $3))\n(define-const $5 Proof (cc $4))\n(define-const $6 Bool (not $1))\n"
     "(define-const $7 Proof (euf $6 $3 $2 $5))\n(infer $1 (not $3) (not $2) $7)\n" + RUP, [0, 1, 2, 3]),
]


def random_graph(rng):
    """(the nodes of a certificate, formula nodes, assertions), made by hand: Boolean atoms,
    comparisons and `distinct` over integer variables, the constants, and connectives over
    them; the assertions are formulas picked at random."""
    nodes = []

    def add(kind, *arguments):
        nodes.append((kind, tuple(arguments)))
        return len(nodes) - 1

    atoms = [add("bv", "p%d" % i) for i in range(rng.randint(2, 8))]
    ints = [add("iv", "x%d" % i) for i in range(rng.randint(0, 4))]
    for _ in range(rng.randint(1, 4) if ints else 0):
        if len(ints) >= 3 and rng.random() < 0.3:
            atoms.append(add("distinct", *rng.sample(ints, rng.randint(3, len(ints)))))
        else:
            atoms.append(add(rng.choice(["<=", "<", "="]), rng.choice(ints), rng.choice(ints)))
    atoms += [add(kind) for kind in ("T", "F") if rng.random() < 0.2]
    formulas = list(atoms)
    for _ in range(rng.randint(3, 30)):
        kind = rng.choice(["!", "&", "&", "|", "|", "|", "=>", "<=>", "xor", "ite"])
        count = 1 if kind == "!" else 3 if kind == "ite" else rng.randint(2, 5) if kind in "&|" else 2
        formulas.append(add(kind, *[rng.choice(formulas if rng.random() < 0.6 else atoms) for _ in range(count)]))
    return nodes, formulas, [rng.choice(formulas) for _ in range(rng.randint(1, 8))]


def random_clause(rng, nodes, formulas, assertions):
    """Signed literals: any, or a clause read off an assertion (a conjunct of it, the
    disjuncts of that), sometimes with a literal more or a literal less."""
    signed = lambda node: (node + 1) * rng.choice([1, 1, -1])
    if rng.random() < 0.3:
        return [signed(rng.choice(formulas)) for _ in range(rng.randint(0, 4))]
    literals, stack = [], [(rng.choice(assertions), True)]
    while stack:
        node, positive = stack.pop()
        kind, arguments = nodes[node]
        if kind == "!" and rng.random() < 0.8:
            stack.append((arguments[0], not positive))
        elif kind == ("&" if positive else "|") and rng.random() < 0.8:
            stack.append((rng.choice(arguments), positive))
        elif kind == ("|" if positive else "&") and rng.random() < 0.8:
            stack.extend((argument, positive) for argument in arguments)
        else:
            literals.append((node + 1) if positive else -(node + 1))
    if rng.random() < 0.3:
        literals.append(signed(rng.choice(formulas)))
    if literals and rng.random() < 0.2:
        literals.pop(rng.randrange(len(literals)))
    return literals


def bool_names(names):
    """The declarations of Boolean constants in an input and in a clause log."""
    return ("".join("(declare-const %s Bool)\n" % name for name in names),
            "".join("(declare-fun %s () Bool)\n" % name for name in names))


def hub_input(n):
    """n assertions (or a_i h), each an assumed clause: the literal h is in every clause, and
    its key a member of every assertion's. With (not h) and (not a_0) it is unsatisfiable."""
    names = ["a%d" % i for i in range(n)]
    source, log = bool_names(names + ["h"])
    source += "".join("(assert (or %s h))\n" % a for a in names) + "(assert (not h))\n(assert (not a0))\n"
    log += "".join("(assume %s h)\n" % a for a in names) + "(assume (not h))\n(assume (not a0))\n" + RUP
    return source, log


def late_hub_input(n):
    """hub_input behind one assertion (or a_0 ... a_(n-1) z) that names every a_i before h is
    named: the key of h is then the largest, where in hub_input it comes before the key of
    every a_i but the first. Each a_i is a member of two keys, h of n."""
    names = ["a%d" % i for i in range(n)]
    source, log = bool_names(names + ["h", "z"])
    source += "(assert (or %s z))\n" % " ".join(names)
    source += "".join("(assert (or %s h))\n" % a for a in names) + "(assert (not h))\n(assert (not a0))\n"
    log += "".join("(assume %s h)\n" % a for a in names) + "(assume (not h))\n(assume (not a0))\n" + RUP
    return source, log


def lacking_input(n):
    """LACKING assertions (or x_0 ... x_(n-1) y_i) with the units (not y_i) and (not x_j). The
    log assumes each wide clause without its y_i, as Z3 logs a clause that a unit simplified:
    no assertion implies (or x_0 ... x_(n-1)), every x_j is a member of the LACKING
    disjunctions, and each of them has every member marked but its last."""
    xs, ys = ["x%d" % i for i in range(n)], ["y%d" % i for i in range(LACKING)]
    source, log = bool_names(xs + ys)
    source += "".join("(assert (or %s %s))\n" % (" ".join(xs), y) for y in ys)
    source += "".join("(assert (not %s))\n" % name for name in ys + xs)
    log += "".join("(assume (not %s))\n" % y for y in ys) + ("(assume %s)\n" % " ".join(xs)) * LACKING
    log += "".join("(assume (not %s))\n" % x for x in xs) + RUP
    return source, log


def rooted_input(n):
    """n assertions (and C a_i) over one conjunction C of n members (wider than the bound to
    which a nested conjunction is spliced into its parent, so C is one key under every
    assertion); every a_i and every member of C is an assumed clause."""
    members, names = ["c%d" % i for i in range(n)], ["a%d" % i for i in range(n)]
    source, log = bool_names(members + names)
    source += "".join("(assert (and (and %s) %s))\n" % (" ".join(members), a) for a in names)
    source += "(assert (or (not a0) (not c0)))\n"
    log += "".join("(assume %s)\n" % name for name in names + members) + "(assume (not a0) (not c0))\n" + RUP
    return source, log


def certificate_of(source, log):
    """(the certificate, the step counts, whether the empty clause is derived) of the
    normalizer on an input and a clause log, uncounted."""
    import sys
    if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
    import z3cert
    return z3cert.certificate(source, log)


class AssertionSearchTests(unittest.TestCase):
    """What is found, with no count of what it costs."""

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_an_assumed_clause_is_found_in_the_assertion_that_implies_it(self):
        """Each assumed clause of a hand-written log is one `a` step that names the one
        assertion implying it, however the implication goes through the assertion's
        conjunctions and disjunctions and whatever stands before it; z3check accepts."""
        for what, source, log, expected in FOUND:
            with self.subTest(what):
                certificate, stats, done = certificate_of(source, log)
                self.assertTrue(done and not stats.get("x") and not stats.get("o"), stats)
                self.assertEqual([int(words[2]) for words in step_lines(certificate, "a")], expected)
                derived, failed, obligations, summary = z3check(certificate)
                self.assertTrue(derived and failed == 0 and obligations == 0, summary)

    def test_the_search_names_an_assertion_exactly_when_one_implies_the_clause(self):
        """On random formulas `find_assertion` names an assertion exactly when `Keys.implies`,
        asked of every assertion, says that one implies the clause, and the one it names is
        one of those; also with nested conjunctions and disjunctions kept as keys of their
        own (the bound to which they are spliced into their parent set to 2)."""
        z3cert, refcheck = checker_modules()
        for splice in (refcheck.SPLICE_MAX, 2):
            rng = random.Random(184 + splice)
            found = 0
            with mock.patch.object(refcheck, "SPLICE_MAX", splice):
                for _ in range(300):
                    nodes, formulas, assertions = random_graph(rng)
                    norm = z3cert.Normalizer(types.SimpleNamespace(nodes=nodes), assertions, types.SimpleNamespace())
                    for _ in range(12):
                        literals = random_clause(rng, nodes, formulas, assertions)
                        target = norm.k.target([norm.k.lit_key(l) for l in literals])
                        implying = [i for i, a in enumerate(assertions) if norm.k.implies(norm.k.key(a, True), target)]
                        named = norm.find_assertion(literals)
                        self.assertEqual(named is None, not implying, (nodes, assertions, literals, named, implying))
                        self.assertTrue(named is None or named in implying, (nodes, assertions, literals, named, implying))
                        found += named is not None
            # both answers occur: the comparison is not of two searches that find nothing
            self.assertTrue(1500 < found < 3300, found)

    def test_a_clause_that_no_assertion_implies_is_not_assumed_from_one(self):
        """`(or a b)` where the input has `(or a b c)` and no unit: no `a` step states it, and
        the certificate is not accepted on it (an obligation, as before)."""
        source = BOOLS + "(assert (or a b c))\n(assert (or (not a) d))\n(assert (or (not b) d))\n(assert (not d))\n"
        log = LOG_BOOLS + "(assume a b)\n(assume (not a) d)\n(assume (not b) d)\n(assume (not d))\n" + RUP
        certificate, stats, done = certificate_of(source, log)
        self.assertEqual(stats.get("o"), 1, stats)
        self.assertEqual([int(words[2]) for words in step_lines(certificate, "a")], [1, 2, 3])
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((failed, obligations), (0, 1), summary)


class AssertionSearchCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def certified(self, result, log, what):
        """The run justified every step with no obligation, every assumed clause is one `a` step
        (none is derived another way), and z3check accepts the certificate."""
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify %s: %s" % (what, stats))
        self.assertEqual(stats.get("a"), assumed(log),
                         "the assumed clauses of %s are not one `a` step each: %s" % (what, stats))
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, "z3check on %s: %s" % (what, summary))

    def cells_beside_a_wide_distinct(self, cells):
        """`cells` cells, each a conjunction, beside a `distinct` over NARROW values and over
        WIDE: the pairs that the wide one has more cost at most CALLS_PER_PAIR calls each."""
        counts = []
        for values in (NARROW, WIDE):
            source = cells_source(cells, values, True)
            log = trimmed_log(source)
            self.assertGreaterEqual(assumed(log), 3 * cells, "Z3's refutation does not use every cell: pin another input")
            limit = counts[0] + CALLS_PER_PAIR * (pairs(WIDE) - pairs(NARROW)) if counts else None
            result = normalized(source, log, limit)
            if result["over"]:
                self.fail(
                    "the normalizer made %d calls on %d cells beside a distinct over %d values and more than %d "
                    "beside one over %d (stopped there): over %d calls for each of the %d pairs more. For an "
                    "assumed clause it asks every assertion over the clause's variables, in the order of the "
                    "input, whether it implies the clause, and an assertion that does not is walked whole: "
                    "the %d pairs of the distinct are walked again for nearly each of the %d clauses."
                    % (counts[0], cells, NARROW, limit, WIDE, CALLS_PER_PAIR, pairs(WIDE) - pairs(NARROW),
                       pairs(WIDE), assumed(log)))
            self.certified(result, log, "%d cells beside a distinct over %d values" % (cells, values))
            counts.append(result["calls"])

    def test_a_reduced_hardware_benchmark_finds_its_assertions_within_its_calls(self):
        """QF_UF hwbench sokoban.3.prop1, reduced to the 1,391 assertions its refutation uses
        (two of them `distinct` over 209 elements): the normalizer stays under 8 million calls
        (today 53.5 million, 2.6 of its 3.1 s looking for the assertions of 1,458 clauses),
        every assumed clause is an `a` step, and z3check accepts the certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        log = trimmed_log(source)
        result = normalized(source, log, BENCHMARK_CALLS)
        if result["over"]:
            self.fail(
                "the normalizer made more than %d calls on %s (stopped there; 53,456,639 on 2026-12-23). For "
                "each of the %d assumed clauses `find_assertion` asks the assertions over the clause's "
                "variables one after the other, 22 on average, and walks the 21,736 disequalities of a "
                "`distinct` over 209 elements whenever that assertion stands before the clause's own."
                % (BENCHMARK_CALLS, BENCHMARK.name, assumed(log)))
        self.certified(result, log, BENCHMARK.name)

    def test_a_wide_distinct_is_read_once_not_for_every_clause(self):
        """300 cells (conjunctions of three clauses) about the elements of a `distinct`: with
        209 elements instead of 16 the normalizer may make 100 calls more for each of the
        21,616 pairs more (today 1,218: 26,968,772 calls against 792,650)."""
        self.cells_beside_a_wide_distinct(CELLS)

    def test_calls_grow_with_the_clauses_over_shared_elements_not_their_square(self):
        """Clauses that each share an element with every other (two values; a clause an
        assertion): 4 times the cells may cost 6 times the calls (today 10.6 times: the
        candidates asked for a clause are all the clauses before it)."""
        small, large = SHARED_SIZES
        counts = []
        for cells in (small, large):
            source = cells_source(cells, 2, False)
            log = trimmed_log(source)
            self.assertGreaterEqual(assumed(log), 3 * cells, "Z3's refutation does not use every cell: pin another input")
            result = normalized(source, log, SHARED_GROWTH * counts[0] if counts else None)
            if result["over"]:
                self.fail(
                    "the normalizer made %d calls on %d cells over two shared elements and more than %d on %d "
                    "(stopped there): over %d times the calls for %d times the cells. For an assumed clause it "
                    "asks every assertion that shares a variable with the clause, in the order of the input, "
                    "until one implies it: half of the %d clauses before the clause's own, on average."
                    % (counts[0], small, SHARED_GROWTH * counts[0], large, SHARED_GROWTH, large // small,
                       assumed(log)))
            self.certified(result, log, "%d cells over two shared elements" % cells)
            counts.append(result["calls"])

    @lean_test_support.slow("normalizes inputs of 6,000 clauses with every call counted: 25 s up to the bound")
    def test_2000_cells_beside_a_wide_distinct_cost_what_they_cost_beside_a_narrow_one(self):
        """The same bound for each pair at 2,000 cells (6,211 assumed clauses, four times the
        benchmark's): today 7,551 calls a pair, 177.8 million calls and 9.3 s uncounted where
        the cells beside a `distinct` over 16 values take 14.6 million."""
        self.cells_beside_a_wide_distinct(LARGE_CELLS)


class AssertionSearchLineTests(unittest.TestCase):
    """The lines the normalizer executes where one key is under every assertion."""

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def lines_grow_with_the_assertions(self, make, sizes, what):
        counts = []
        for n in sizes:
            source, log = make(n)
            result = normalized_by_lines(source, log, LINE_GROWTH * counts[0] if counts else None)
            self.assertFalse(
                result["over"],
                "the normalizer executed %s lines on %d assertions with %s and more than %s on %d (stopped "
                "there): over %d times the lines for %d times the assertions"
                % (counts and counts[0], sizes[0], what, counts and LINE_GROWTH * counts[0], n, LINE_GROWTH,
                   sizes[1] // sizes[0]))
            stats = result["stats"]
            self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"), stats)
            self.assertEqual(stats.get("a"), assumed(log), stats)
            derived, failed, obligations, summary = z3check(result["certificate"])
            self.assertTrue(derived and failed == 0 and obligations == 0, summary)
            counts.append(result["lines"])
        return counts

    def test_lines_grow_with_the_clauses_that_share_a_literal_not_their_square(self):
        """n clauses (or a_i h): the key of h is a member of every assertion's key. The key of
        a_i, which one assertion has, is followed first, so a clause is found without a look
        at the other assertions (before the change each assertion before the clause's own
        was walked). Here the key of a_i also comes after the key of h, so this input does
        not tell the order by the number of parents from the order of the keys: the next
        test does."""
        self.lines_grow_with_the_assertions(hub_input, HUB_SIZES, "one literal in every clause")

    def test_lines_grow_with_the_clauses_that_share_a_literal_named_last_not_their_square(self):
        """The same clauses behind an assertion that names every a_i first, so the key of h is
        the largest of a clause: the keys of a clause are followed by the number of keys
        they are members of, the fewest first, not in the order of the keys (which follows
        h first here and reads the n assertions over it for each clause: 12 times the lines
        for 4 times the clauses)."""
        self.lines_grow_with_the_assertions(late_hub_input, HUB_SIZES, "one literal in every clause, named last")

    def test_lines_grow_with_the_width_of_disjunctions_that_lack_a_member_not_its_square(self):
        """8 clauses of n literals that a unit simplified: no assertion implies one, and each
        of its n keys reaches the 8 disjunctions that have the clause's literals and one
        more. A disjunction that waits for a member is read on from the member it stopped
        at, not from its first each time (15 times the lines for 4 times the width, where
        the search before the change was linear). Each clause is then an `a` step with the
        unit's literal added, resolved with the unit."""
        self.lines_grow_with_the_assertions(lacking_input, HUB_SIZES, "%d disjunctions over them all that lack one member" % LACKING)

    def test_lines_grow_with_the_assertions_over_one_conjunction_not_their_product(self):
        """n assertions (and C a_i) over one conjunction C of n members: the table of the
        search enters C and its members once, not once for each assertion over it (the
        product of iteration 169's index), and a member of C is found in the first of them."""
        self.lines_grow_with_the_assertions(rooted_input, ROOTED_SIZES, "one conjunction of as many members under each")


if __name__ == "__main__":
    unittest.main()
