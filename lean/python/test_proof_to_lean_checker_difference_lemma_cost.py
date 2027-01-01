"""The normalizer of the verified route on lemmas of difference logic.

Since iteration 187 `farkas` answers a query of difference bounds by a cycle of negative weight
(`negative_cycle` in z3cert.py), and the tests of this module pass. The rest of this text, the
comments on the bounds, the descriptions of the tests and their failure messages were written
against the normalizer before that change (60f2c79a5): "still", "today" and "prototype" in
them describe that state, the gap these tests pinned, and not the present one.

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. The normalizer finds the multipliers of a linear
step with `farkas` in z3cert.py. Since iteration 178 a query of equalities and at most one
bound is answered by exact elimination; a query with two bounds or more is still written as an
LP in SMT-LIB text for a z3 solver of its own: the text is parsed, the solver checks it and the
model is read back one unknown at a time, about 0.5 ms a query whatever its size.

A lemma of difference logic is such a query, and it is no linear program. Every premise is a
difference bound, x - y + c <= 0 (or < 0, or = 0; x + c <= 0 with one variable): an edge of a
graph over the variables. The premises have no solution exactly when the graph has a cycle of
negative weight (zero, with a strict bound on it), and the multipliers are 1 on the bounds of
that cycle (1 or -1 on its equalities, by the direction they are passed in) and 0 elsewhere.
The lemma Z3 logs is one such cycle, so reading it off costs about the size of the lemma.

Where it shows (measured 2026-12-27, Apple M-series, build of 60f2c79a5, each stage in a process
of its own: `state/iter-187/scratch/run_stage.py`, `lpshape.py`, `bench.py`). "Prototype" is the
tree's normalizer with `farkas` answering a query of difference bounds by the cycle
(`state/iter-187/scratch/proto.py`, patched in at run time); its certificates have the same
size and steps, and z3check accepts them.

- QF_IDL DTP/DTP_k2_n35_c245_s9 (13,953 bytes; data/QF_IDL_DTP_k2_n35_c245_s9.smt2; certifies,
  9,329 steps): solve 1.4 s, trim 0.8 s (3.2 MB of log to 2.15 MB), z3check 0.12 s, the
  normalizer 3.7 s: the slowest stage. Its 5,064 `f` steps are 5,064 solver queries, every one
  over difference bounds alone (2 to 14 premises, multipliers all 1), 2.75 s of the 3.7.
  Prototype: 0.90 s and no query.
- QF_IDL planning/plan-21.cvc (109,744 bytes; data/QF_IDL_plan-21.cvc.smt2; certifies, 12,064
  steps): the normalizer 2.7 s with 1,421 queries, 1,419 of them over difference bounds (1,362
  with equalities x = y among the bounds, up to 29 premises), 1.3 s. Prototype: 1.55 s and 2
  queries (lemmas with another coefficient).
- Fewer on the other QF_IDL files with a saved log: PO4-10-PO4 20, parity/10.700.graph 2,
  qlock and vlsat none (their splits have one bound). QF_LIA cut_lemma_03_012 asks 732 and
  QF_UFLIA hard17 707, nearly all over other coefficients: real LPs, not this gap.

The tests count the checks the normalizer asks of z3 solvers (`Z3_solver_check`,
`Z3_solver_check_assumptions` and `Z3_optimize_check`, wrapped where the z3 Python API looks
them up; the counter of iteration 178): the count does not depend on the machine, and on these
inputs it is what the time is spent on. A count stops at its bound, so a failing run does not
go on.

- `difference_cells_source(cells, real)`: `cells` cells in a chain of guards, cell i being
  `(or (not s_i) bad_i s_{i+1})`. Each `bad_i` is a conjunction of difference bounds with no
  solution, of four shapes in turn: three bounds around a cycle; four bounds x <= y < z <= w
  <= x; an equality x - y = k and two bounds; two bounds over one variable each and a bound
  between the two. Over the integers every bound is `<=` to the checker; over the reals each
  cell has one strict bound, and its cycle sums to zero. The refutation needs every cell's
  lemma.
- the two benchmarks, each under a bound on the queries.
- `farkas` by itself on queries of difference bounds (key tuples of refcheck.py), with and
  without a solution: no solver is asked.

`DifferenceQueryGuards` is not a pin: its tests pass before the change. They hold `farkas`
to its answers on random queries of difference bounds, and to a cost that grows with the size
of a query (lines executed, not seconds): a cycle search in Python that goes over all the
bounds once for every bound would be slower than the solver it replaces on the long queries
(a case search's theory conflict is over every arithmetic literal of the assignment).
"""

import random
import unittest
from pathlib import Path

import lean_proof_checker
import lean_test_support
from test_proof_to_lean_checker_equality_lemma_cost import lines_of, normalized, solver_checks
from test_proof_to_lean_checker_farkas_cost import checker_modules, trimmed_log, z3check

DATA = Path(__file__).resolve().parent / "data"
BENCHMARK = DATA / "QF_IDL_DTP_k2_n35_c245_s9.smt2"
PLANNING = DATA / "QF_IDL_plan-21.cvc.smt2"

# The cells of the generated input, and the solver queries allowed for them: one for every four
# lemmas. Measured 2026-12-27 over the integers: 40 / 120 / 480 queries at 40 / 120 / 480 cells
# (one per lemma; the normalizer 0.03 / 0.10 s at 40 / 120); over the reals 80 / 240 (two per
# lemma: the LP is asked first without the strict bounds, then with them; 0.05 / 0.13 s). The
# prototype asks none (0.01 / 0.04 s), with the same certificates.
CELLS = 120
CELL_QUERIES = CELLS // 4

# The solver queries allowed on DTP_k2_n35_c245_s9. Measured 2026-12-27: 5,064, one for each
# `f` step (the normalizer 3.7 s); the prototype asks none (0.90 s).
BENCHMARK_QUERIES = 250

# The solver queries allowed on plan-21. Measured 2026-12-27: 1,421 (the normalizer 2.7 s); the
# prototype asks 2 (1.55 s): the two lemmas with a bound over a coefficient other than 1.
PLANNING_QUERIES = 100


def difference_cell(i, real=False):
    """The conjunction `bad_i`: difference bounds with no solution, of a shape that depends on
    i. Over the reals one bound of each cell is strict and the cycle's constants sum to zero."""
    a, b, c, d = ("%s%d" % (name, i) for name in "abcd")
    k = i % 5 + 1
    shapes = [
        "(and (%s (- {a} {b}) {k}) (<= (- {b} {c}) 2) (<= (- {c} {a}) (- {n})))" % ("<" if real else "<="),
        "(and (<= {a} {b}) (< {b} {c}) (<= {c} {d}) (<= {d} {a}))",
        "(and (= (- {a} {b}) {k}) (<= (- {b} {c}) 2) (%s (- {c} {a}) (- {n})))" % ("<" if real else "<="),
        "(and (<= {a} {k}) (%s (- {b} {a}) 2) (>= {b} {n}))" % ("<" if real else "<="),
    ]
    return shapes[i % 4].format(a=a, b=b, c=c, d=d, k=k, n=k + 2 if real else k + 3)


def difference_cells_source(cells, real=False):
    """`cells` assertions over Int (or Real) constants: (or bad_0 s_1), (or (not s_i) bad_i
    s_{i+1}), and (or (not s_last) bad_last). No assertion is a unit, so Z3 restates none."""
    lines = ["(set-logic %s)" % ("QF_RDL" if real else "QF_IDL")]
    for i in range(cells):
        lines += ["(declare-const %s%d %s)" % (name, i, "Real" if real else "Int") for name in "abcd"]
    lines += ["(declare-const s%d Bool)" % i for i in range(1, cells)]
    for i in range(cells):
        parts = (["(not s%d)" % i] if i else []) + [difference_cell(i, real)] + (["s%d" % (i + 1)] if i + 1 < cells else [])
        lines.append("(assert (or %s))" % " ".join(parts))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def bound(head, tail, constant, kind="le"):
    """The premise head - tail + constant <= 0 (`lt`: < 0, `eq`: = 0) as a key tuple of
    refcheck.py; head or tail None: a bound over one variable."""
    pairs = tuple(sorted(pair for pair in ((head, 1), (tail, -1)) if pair[0] is not None))
    return ("eq", (pairs, constant), True) if kind == "eq" else (kind, (pairs, constant))


class DifferenceLemmaCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def cells(self, real):
        source = difference_cells_source(CELLS, real)
        log = trimmed_log(source)
        self.assertGreaterEqual(log.count("(farkas "), CELLS,
                                "Z3's refutation has fewer farkas lemmas than cells: pin another input")
        result = normalized(source, log)
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify the cells: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)
        self.assertLessEqual(
            result["queries"], CELL_QUERIES,
            "the normalizer asked z3 solvers %d checks for %d lemmas over difference bounds (allowed: %d; steps "
            "%s). Each lemma is written as an LP for a solver of its own, though its premises are the bounds of "
            "one cycle of negative weight: the multipliers are read off the cycle."
            % (result["queries"], CELLS, CELL_QUERIES, stats))

    def test_difference_lemmas_over_integers_are_justified_without_a_solver_query_each(self):
        """120 cells over Int, each refuted by one lemma over three or four difference bounds
        (an equality among them in every fourth cell, bounds over one variable in another
        fourth): the normalizer certifies the input with at most one solver query for every
        four lemmas (today one per lemma: 120)."""
        self.cells(False)

    def test_difference_lemmas_with_strict_bounds_are_justified_without_a_solver_query_each(self):
        """The same cells over Real, one bound of each strict and the cycle's constants summing
        to zero: at most one solver query for every four lemmas (today two per lemma, 240: the
        LP without the strict bounds first, then with them)."""
        self.cells(True)

    def test_a_disjunctive_temporal_benchmark_normalizes_within_its_solver_queries(self):
        """QF_IDL DTP/DTP_k2_n35_c245_s9: the normalizer asks at most 250 solver checks (5,064
        and 3.7 s today, one for each `f` step, all over difference bounds), justifies every
        step, and z3check accepts the certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), BENCHMARK_QUERIES)
        if result["over"]:
            self.fail(
                "the normalizer asked z3 solvers more than %d checks on %s (stopped there; 5,064 on 2026-12-27, "
                "one for each `f` step: every lemma is a cycle of 2 to 14 difference bounds with multipliers 1, "
                "and each goes to a solver of its own as an LP)" % (BENCHMARK_QUERIES, BENCHMARK.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify the file: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)

    @lean_test_support.slow("Z3's clause log of a planning benchmark and its trimming: 30 s")
    def test_a_planning_benchmark_normalizes_within_its_solver_queries(self):
        """QF_IDL planning/plan-21.cvc, whose lemmas have equalities x = y among their difference
        bounds: the normalizer asks at most 100 solver checks (1,421 and 2.7 s today, 1,419 of
        them over difference bounds and equalities alone), justifies every step, and z3check
        accepts the certificate."""
        source = PLANNING.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), PLANNING_QUERIES)
        if result["over"]:
            self.fail(
                "the normalizer asked z3 solvers more than %d checks on %s (stopped there; 1,421 on 2026-12-27: "
                "1,362 lemmas are a cycle of difference bounds and equalities x = y, 57 of bounds alone, and "
                "each goes to a solver of its own as an LP)" % (PLANNING_QUERIES, PLANNING.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify the file: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)


class DifferenceQueryTests(unittest.TestCase):
    """`farkas` by itself on queries of difference bounds (key tuples of refcheck.py)."""

    def test_difference_bounds_are_answered_without_a_solver(self):
        """Queries of two bounds or more in which every premise is a difference bound, an
        equality of that form or a true constant: `farkas` asks no z3 solver, answers exactly
        when the bounds have a cycle of negative weight (zero with a strict bound on it), and
        its multipliers are integers the reference checker accepts. Today each query is an LP
        for a solver (two when a bound is strict)."""
        z3cert, refcheck = checker_modules()
        x, y, z, w = 2, 4, 6, 8  # integer variables have even numbers
        p, q, r, s = 1, 3, 5, 7  # real ones odd numbers
        queries = [
            # x - y <= 2, y - z <= 3, z - x <= -6: the cycle sums to -1
            ("three bounds", [bound(x, y, -2), bound(y, z, -3), bound(z, x, 6)], True),
            ("three bounds, cycle of weight zero", [bound(x, y, -2), bound(y, z, -3), bound(z, x, 5)], False),
            ("a strict bound on a cycle of weight zero",
             [bound(p, q, -2), bound(q, r, -3, "lt"), bound(r, p, 5)], True),
            ("a strict bound off the cycle of weight zero",
             [bound(p, q, -2), bound(q, r, -3), bound(r, p, 5), bound(s, p, 0, "lt")], False),
            ("two strict bounds", [bound(p, q, 0, "lt"), bound(q, p, 0, "lt")], True),
            # x = y + 1, y - z <= 2, z - x <= -4
            ("an equality passed forwards", [bound(x, y, -1, "eq"), bound(y, z, -2), bound(z, x, 4)], True),
            ("an equality passed backwards", [bound(y, x, 1, "eq"), bound(y, z, -2), bound(z, x, 4)], True),
            ("an equality, with a solution", [bound(y, x, 1, "eq"), bound(y, z, -2), bound(z, x, 3)], False),
            # the shape of plan-21: x = y, z = w, x - z <= -1, w - y <= 0
            ("two equalities and two bounds",
             [bound(x, z, 1), bound(w, y, 0), bound(x, y, 0, "eq"), bound(z, w, 0, "eq")], True),
            ("two equalities and two bounds, with a solution",
             [bound(x, z, 0), bound(w, y, 0), bound(x, y, 0, "eq"), bound(z, w, 0, "eq")], False),
            # x <= 5, y - x <= 2, y >= 8
            ("bounds over one variable", [bound(x, None, -5), bound(y, x, -2), bound(None, y, 8)], True),
            ("bounds over one variable, with a solution",
             [bound(x, None, -5), bound(y, x, -2), bound(None, y, 7)], False),
            ("two bounds over one variable", [bound(p, None, -1, "lt"), bound(None, p, 1)], True),
            # x - y <= 3 and x - y <= 1 beside y - x <= -2: only the tighter one closes a cycle
            ("parallel bounds", [bound(x, y, -3), bound(x, y, -1), bound(y, x, 2)], True),
            ("parallel bounds, with a solution", [bound(x, y, -3), bound(x, y, -2), bound(y, x, 2)], False),
            # two cycles through x: x <= y <= x (weight zero) and x - z <= 1, z - x <= -2
            ("two cycles through one variable",
             [bound(x, y, 0), bound(y, x, 0), bound(x, z, -1), bound(z, x, 2)], True),
            ("two cycles of weight zero through one variable",
             [bound(x, y, 0), bound(y, x, 0), bound(x, z, -1), bound(z, x, 1)], False),
            # a cycle beside w <= x, which no cycle passes, and a true constant
            ("a cycle beside a bound on no cycle",
             [bound(w, x, 0), ("const", True), bound(x, y, -2), bound(y, z, -3), bound(z, x, 6)], True),
            # the same cycle, and z <= w + 9 <= x + 9: a second cycle through x and z, of weight 14
            ("a cycle beside one of positive weight",
             [bound(w, x, 0), bound(x, y, -2), bound(z, w, -9), bound(y, z, -3), bound(z, x, 6)], True),
            ("a chain alone", [bound(w, x, 1), bound(x, y, 1), bound(y, z, 1)], False),
        ]
        for name, premises, refuted in queries:
            with solver_checks() as checks:
                answer = z3cert.farkas(premises)
            self.assertEqual(
                checks[0], 0,
                "%s: `farkas` asked z3 solvers %d checks for %s. Every premise is a difference bound: the "
                "bounds have no solution exactly when their graph has a cycle of negative weight, which needs "
                "no solver." % (name, checks[0], premises))
            self.assertEqual(answer is not None, refuted, "%s: %s gives %s" % (name, premises, answer))
            if refuted:
                self.assertEqual(len(answer), len(premises), name)
                self.assertTrue(all(type(c) is int for c in answer), "%s: %s" % (name, answer))
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s by %s" % (name, premises, answer))


def random_difference_query(rng, variables):
    """Premises over the real variables 1, 3, ..: difference bounds, strict or not, equalities
    of that form, bounds over one variable and true constants."""
    premises = []
    for _ in range(rng.randint(2, 9)):
        roll = rng.random()
        if roll < 0.05:
            premises.append(("const", True))
            continue
        head, tail = rng.sample(variables, 2)
        if roll < 0.2:
            head, tail = rng.choice(((head, None), (None, tail)))
        kind = "eq" if roll > 0.85 else rng.choice(("le", "le", "lt"))
        premises.append(bound(head, tail, rng.choice((-3, -2, -1, 0, 0, 0, 1, 1, 2, 4)), kind))
    return premises


def long_query(n, shape, seed=187):
    """Premises of `farkas` over about n integer variables, in a seeded random order:

    - `cycle`: x_0 <= x_1 <= ... <= x_{n-1} <= x_0 - 1, one cycle of n bounds;
    - `links`: the same cycle with every second bound an equality x_i = x_{i+1};
    - `chain`: x_i - x_{i+1} + 1 <= 0 for i < n, bounds that no cycle passes (a solution);
    - `beside`: the chain, and a cycle of three bounds over variables of its own, the first
      of them also below x_0."""
    # Shapes with more than one cycle and a chain (added with the cycle search of iteration 187):
    # - `chords`: the cycle, and n / 20 bounds x_i - x_j <= 5 between random variables of it:
    #   every other cycle they close has a positive weight;
    # - `slack`: x_{i+1} <= x_i - 1 for i < n - 1, closed by x_0 <= x_{n-1} + 2n, and one more
    #   bound x_{n/2} <= x_0 + n across: two cycles of positive weight (a solution), with
    #   distances from x_0 that go down by one a bound;
    # - `jobs`: n / 3 start times with 0 <= s_i <= 8, in n / 30 rows of ten or so, each one at
    #   least 1 after the one before it in its row: every row is a cycle through zero, of
    #   weight -1 or less from nine steps on;
    # - `comb`: x_{i+1} <= x_i - 1 for i < n / 2, and beside each x_i a variable of its own
    #   below it, y_i <= x_i - 1: bounds that branch, on no cycle (a solution).
    x = lambda i: 2 * (i + 1)
    if shape == "cycle":
        premises = [bound(x(i), x(i + 1), 0) for i in range(n - 1)] + [bound(x(n - 1), x(0), 1)]
    elif shape == "links":
        premises = [bound(x(i), x(i + 1), 0, "eq" if i % 2 else "le") for i in range(n - 1)] + [bound(x(n - 1), x(0), 1)]
    elif shape == "chords":
        rng = random.Random(seed + n)
        premises = [bound(x(i), x(i + 1), 0) for i in range(n - 1)] + [bound(x(n - 1), x(0), 1)]
        premises += [bound(x(i), x(j), -5) for i, j in (rng.sample(range(n), 2) for _ in range(n // 20))]
    elif shape == "slack":
        premises = [bound(x(i + 1), x(i), 1) for i in range(n - 1)] + [bound(x(0), x(n - 1), -2 * n), bound(x(n // 2), x(0), -n)]
    elif shape == "comb":
        premises = [b for i in range(n // 2) for b in (bound(x(2 * i + 2), x(2 * i), 1), bound(x(2 * i + 1), x(2 * i), 1))]
    elif shape == "jobs":
        jobs, rows = n // 3, n // 30
        premises = [b for i in range(jobs) for b in (bound(None, x(i), 0), bound(x(i), None, -8))]
        premises += [bound(x(i - rows), x(i), 1) for i in range(rows, jobs)]
    else:
        premises = [bound(x(i), x(i + 1), 1) for i in range(n)]
        if shape == "beside":
            u, v, w = x(n + 1), x(n + 2), x(n + 3)
            premises += [bound(u, v, -2), bound(v, w, -3), bound(w, u, 6), bound(u, x(0), 0)]
    random.Random(seed).shuffle(premises)
    return premises


def spans_query(hubs, chain, tight, seed=187):
    """Premises of `farkas` in a seeded random order: x_{i+1} <= x_i - 1 for i < hubs - 1, each
    through chain - 1 variables of its own (`chain` bounds in a row), and from every x_i but
    the first a bound back to it, x_0 <= x_i + i: hubs - 1 cycles of weight zero that all
    cross at x_0 (a solution), which a search over distances needs about `hubs` rounds for.
    `tight`: the last bound back is x_0 <= x_i + i - 1, and the longest cycle is negative."""
    x = lambda i: 2 * (i + 1)
    y = lambda i, j: 2 * (hubs + 1 + i * chain + j)
    premises = []
    for i in range(hubs - 1):
        nodes = [x(i)] + [y(i, j) for j in range(chain - 1)] + [x(i + 1)]
        premises += [bound(b, a, 1 if k == 0 else 0) for k, (a, b) in enumerate(zip(nodes, nodes[1:]))]
    premises += [bound(x(0), x(i), -i + (1 if tight and i == hubs - 1 else 0)) for i in range(1, hubs)]
    random.Random(seed).shuffle(premises)
    return premises


class DifferenceQueryGuards(unittest.TestCase):
    """What a cheaper answer to a query of difference bounds must keep: the answers of the LP,
    and a cost that grows with the query. Not pins of the gap: these hold before the change."""

    def test_random_difference_bounds_are_refuted_exactly_when_they_have_no_solution(self):
        """Seeded random queries of 2 to 9 difference bounds over five real variables (strict
        ones, equalities, bounds over one variable, parallel and repeated bounds, constants):
        `farkas` answers exactly when Z3 finds no solution, with integer multipliers that the
        reference checker accepts."""
        import z3
        z3cert, refcheck = checker_modules()
        rng = random.Random(187)
        variables = [1, 3, 5, 7, 9]
        context = z3.Context()
        xs = {v: z3.Real("x%d" % v, context) for v in variables}
        refuted = with_equality = with_strict = 0
        for _ in range(600):
            premises = random_difference_query(rng, variables)
            solver = z3.Solver(ctx=context)
            for p in premises:
                if p[0] == "const":
                    continue
                term = z3.Sum([c * xs[v] for v, c in p[1][0]]) + p[1][1]
                solver.add(term <= 0 if p[0] == "le" else term < 0 if p[0] == "lt" else term == 0)
            expected = solver.check()
            answer = z3cert.farkas(premises)
            self.assertEqual(answer is None, expected == z3.sat, "%s: Z3 %s, farkas %s" % (premises, expected, answer))
            if answer is not None:
                refuted += 1
                self.assertEqual(len(answer), len(premises))
                self.assertTrue(all(type(c) is int for c in answer), answer)
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s" % (premises, answer))
                with_equality += any(c for p, c in zip(premises, answer) if p[0] == "eq")
                with_strict += any(c for p, c in zip(premises, answer) if p[0] == "lt")
        self.assertGreater(refuted, 150, "the family has too few queries without a solution")
        self.assertLess(refuted, 450, "the family has too few queries with a solution")
        self.assertGreater(with_equality, 40, "the family has too few refutations through an equality")
        self.assertGreater(with_strict, 40, "the family has too few refutations through a strict bound")

    def test_a_long_difference_query_costs_about_its_length(self):
        """One cycle of n bounds, the same with every second bound an equality, a chain of n
        bounds that no cycle passes, and that chain beside a cycle of three, each in a random
        order: 8 times the bounds take at most 16 times the lines of lean/checker (7.7 to 7.9
        times measured 2026-12-27 on the base, whose LP text is linear in the query, and 8.0
        with the prototype; a first prototype, which passed an equality as two edges and ran
        Bellman-Ford over them, took 60 times on the second shape and was slower than the LP
        from 500 bounds on), the answers are those of the LP, and the multipliers of the cycle
        beside the chain are on its three bounds."""
        z3cert, refcheck = checker_modules()
        small, large = 100, 800
        for shape, refuted in (("cycle", True), ("links", True), ("chain", False), ("beside", True)):
            lines = {}
            for n in (small, large):
                premises = long_query(n, shape)
                answer, lines[n] = lines_of(z3cert.farkas, premises)
                self.assertEqual(answer is not None, refuted, "%s of %d" % (shape, n))
                if refuted:
                    self.assertTrue(refcheck.farkas_ok(premises, answer), "%s of %d" % (shape, n))
                    self.assertEqual(sum(1 for c in answer if c), 3 if shape == "beside" else n, "%s of %d" % (shape, n))
            self.assertLessEqual(lines[large], 16 * lines[small],
                                 "%s: %d lines for %d bounds, %d for %d: not linear in the query"
                                 % (shape, lines[small], small, lines[large], large))

    def test_a_cycle_among_bounds_that_cross_it_costs_about_the_query(self):
        """Queries whose bounds are more than one cycle and a chain, each in a random order: the
        cycle of n bounds with n / 20 bounds across it, a cycle of positive weight with a bound
        across it and distances that go down by one a bound (a solution), rows of start times
        between 0 and 8 (cycles through zero, the short ones of them negative), and a chain
        with a bound branching off at every variable (no cycle). 8 times the bounds take at
        most 16 times the lines of lean/checker (7.6 to 8.0 times measured 2026-12-27, on the
        base's LP text and with the cycle search of iteration 187 alike), the answers are
        those of the LP, and the first shape's multipliers are on the n bounds of its one
        negative cycle. What the bound holds the search to, measured with one device of
        `negative_cycle` taken out at a time: variables with one bound in and one out not
        passed through, 56 times on the second shape; the cycle looked for only after as many
        rounds as there are variables, 28 times on the third; every round over all the bounds,
        24 times on the first; the variables on no cycle not left out, 46 times on the fourth."""
        z3cert, refcheck = checker_modules()
        small, large = 100, 800
        for shape, refuted in (("chords", True), ("slack", False), ("jobs", True), ("comb", False)):
            lines = {}
            for n in (small, large):
                premises = long_query(n, shape)
                answer, lines[n] = lines_of(z3cert.farkas, premises)
                self.assertEqual(answer is not None, refuted, "%s of %d" % (shape, n))
                if refuted:
                    self.assertTrue(refcheck.farkas_ok(premises, answer), "%s of %d" % (shape, n))
                    if shape == "chords":
                        self.assertEqual([c for c, p in zip(answer, premises) if p[1][1] != -5], [1] * n, n)
                        self.assertFalse(any(c for c, p in zip(answer, premises) if p[1][1] == -5), n)
            self.assertLessEqual(lines[large], 16 * lines[small],
                                 "%s: %d lines for %d bounds, %d for %d: not linear in the query"
                                 % (shape, lines[small], small, lines[large], large))

    def test_chains_between_crossing_cycles_cost_their_length_once(self):
        """200 variables in a chain with a bound from each back to the first (199 cycles that
        cross at one variable: the search over distances takes about 200 rounds, the shape on
        which it is quadratic), with a solution and with the longest cycle negative; then the
        same with 20 bounds in a row in the place of every bound of the chain. The 3,781 bounds
        added are passed through once: they add at most 3 times the lines of lean/checker that
        one cycle of 3,781 bounds takes (1.2 and 1.3 times measured 2026-12-27; 6.2 and 6.3
        times when every look for a cycle among the parent links walks all the variables of
        the query instead of the 200 the links end at, as the search of iteration 187 first
        did; 0.9 and 1.0 on the base's LP text). The answers are checked, and the negative
        cycle is all 3,980 bounds of the chain and the last bound back."""
        z3cert, refcheck = checker_modules()
        hubs, chain = 200, 20
        for tight in (False, True):
            alone, spread = spans_query(hubs, 1, tight), spans_query(hubs, chain, tight)
            added = len(spread) - len(alone)
            lines = {}
            for name, premises in (("alone", alone), ("spread", spread), ("cycle", long_query(added, "cycle"))):
                answer, lines[name] = lines_of(z3cert.farkas, premises)
                if name == "cycle":
                    continue
                self.assertEqual(answer is not None, tight, "%s, tight %s" % (name, tight))
                if tight:
                    self.assertTrue(refcheck.farkas_ok(premises, answer), name)
                    self.assertEqual(sum(answer), sum(1 for c in answer if c), name)
                    self.assertEqual(sum(answer), len(premises) - (hubs - 2), name)
            self.assertLessEqual(
                lines["spread"] - lines["alone"], 3 * lines["cycle"],
                "tight %s: %d lines for the %d bounds between %d variables, %d with %d bounds in the place of each "
                "bound of the chain, and %d for one cycle of the %d bounds added: the bounds passed through are "
                "paid more than once" % (tight, lines["alone"], len(alone), hubs, lines["spread"], chain,
                                         lines["cycle"], added))


if __name__ == "__main__":
    unittest.main()
