"""The normalizer of the verified route on lemmas over equalities.

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. The normalizer finds the multipliers of a linear
step by an exact LP that Z3 solves (`farkas` in z3cert.py): for every query it writes the LP as
SMT-LIB text, makes a z3 solver, has the text parsed, checks it and reads the model back, one
unknown at a time. An `euf` lemma is such a step, or several: transitivity is a Farkas sum of
the equalities x - y = 0, and the lemma's one disequality t != 0 is split into t < 0 and t > 0
(an `s` step), each side a query. So does the equality of two arguments of a congruence that
no premise states (`congruence`), and so does every disequality of a full assignment in a case
search with theory conflicts (`theory_conflict` in `cdcl`: two queries per disequality until
one is refuted).

None of these queries is a linear program. Their premises are equalities and one bound (the
side of the split; over the integers t < 0 is t + 1 <= 0). With no second inequality there is
nothing to optimize: the bound's form is a combination of the equalities or it is not, which
exact elimination over the equalities decides, in the size of the lemma. What a query costs
today is the solver around it: about 0.5 ms, whatever its size (3 to 40 premises on these
files), and on the QF_UF files that is most of the normalizer's time.

Where it shows (measured 2026-12-21, Apple M-series, build of 90546b020, each stage in a process
of its own; `state/iter-178/scratch/stage.py`, `count.py`, `who.py`, `timers.py`). "Prototype"
is the tree's normalizer with `farkas` answering a query of equalities and at most one bound by
elimination over Fractions (`state/iter-178/scratch/proto.py`, 60 lines); its steps are the
same in number and kind, and z3check's verdicts are the same.

- QF_UF QG-classification/qg5/gensys_brn805 (45,839 bytes; certifies, 47,120 steps): solve
  3.1 s, trim 14.2 s (35.8 MB of log to 8.0 MB), z3check 0.30 s, the normalizer 15.3 s with
  21,604 solver queries, two for each of its 10,802 `s` steps. Prototype: 4.5 s, no query.
- qg5/gensys_brn420 (rejected for 11 lemmas of another kind): the normalizer 20.7 s, of it
  16.6 s in 32,214 queries (4.0 s making the solvers from text, 3.1 s reading the models);
  prototype 4.8 s. qg5/gensys_icl565 (certifies): 7.2 s and 7,914 queries; prototype 3.3 s.
- qg7/iso_brn043 (41,547 bytes; certifies, 7,136 steps; here as
  data/QF_UF_QG_iso_brn043.smt2): clause log and trimming 0.5 s, z3check 0.06 s, the normalizer
  3.05 s with 5,188 queries (1,984 for the lemmas after their congruence steps, 1,848 for
  equalities of arguments, 1,356 for lemmas without a congruence); prototype 0.52 s, no query.
- qg5/gensys_icl1228 (data/QF_UF_QG_gensys_icl1228.smt2; 5 input clauses end as obligations
  either way): the normalizer 5.8 s with 12,424 queries, 9,004 of them in `theory_conflict`'s
  pass over the disequalities of an assignment, where 250 find multipliers; prototype 2.0 s
  and 5 queries.
- QF_IDL, where a split has equalities too: 20210312-Bouvier/vlsat3_c27 4.7 s and 5,430
  queries, prototype 2.3 s and none; qlock-4-10-9 6.2 s and 1,829, prototype 5.2 s and none.

The tests count the checks the normalizer asks of z3 solvers (`Z3_solver_check`,
`Z3_solver_check_assumptions` and `Z3_optimize_check`, wrapped where the z3 Python API looks
them up): the count does not depend on the machine, and on these inputs it is what the time is
spent on. A count stops at its bound, so a failing run does not go on.

- `equality_cells_source(cells)`: `cells` cells in a chain of guards, cell i being
  `(or (not s_i) bad_i s_{i+1})`. Each `bad_i` is a conjunction that one euf lemma refutes, of
  the three shapes the quasigroup files have, in turn: a = b, b = c, a != c (transitivity
  alone); a = b, b = c, f(a) != f(c) (a congruence whose argument equality no premise states);
  op(a, b) = c, op(a, b) = d, c != d (two values of one application). The refutation needs
  every cell's lemma.
- the reduced benchmark, qg7/iso_brn043, under a bound on the queries.
- gensys_icl1228, for the case search with theory conflicts, under a bound on the queries.

`EqualityQueryTests` is not a pin: it passes before the change and holds `farkas` to its
answers on the queries the change is about.

`EqualityEliminationTests` came with the change (`Equalities` in z3cert.py: exact elimination
where the premises are equalities, true constants and at most one bound): which queries it
takes and which still go to a solver (two bounds, or a disequality among the premises), that
a chain of equalities costs about its length in any order (lines executed, not seconds), and
which multipliers it gives.
"""

import contextlib
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

import lean_proof_checker
import lean_test_support
from test_proof_to_lean_checker_farkas_cost import checker_modules, trimmed_log, z3check

DATA = Path(__file__).resolve().parent / "data"
BENCHMARK = DATA / "QF_UF_QG_iso_brn043.smt2"
CASE_SEARCH = DATA / "QF_UF_QG_gensys_icl1228.smt2"

# The cells of the generated input, and the solver queries allowed for them: one for every four
# euf lemmas. Measured 2026-12-21: 60 / 240 / 960 queries at 30 / 120 / 480 cells (two per
# lemma: the two sides of its `s` step), in 0.05 / 0.18 / 0.73 s; the prototype asks none and
# takes 0.02 / 0.08 / 0.32 s, with the same certificates. One query per lemma (the second side
# taken as the first one negated) would be 120 and is not the change meant here: the solver
# around a query is the cost, and a lemma over equalities needs none.
CELLS = 120
CELL_QUERIES = CELLS // 4

# The solver queries allowed on the reduced benchmark. Measured 2026-12-21: 5,188 (2,594 `s`
# steps; the normalizer 3.05 s); the prototype asks none (0.52 s).
BENCHMARK_QUERIES = 250

# The solver queries allowed on the sample file with case searches over equalities, and the
# input clauses it leaves as obligations today (a cheaper search must not leave more).
# Measured 2026-12-21: 12,424 queries, 9,004 of them for the disequalities of the assignments
# of 285 theory conflicts (the normalizer 5.8 s); the prototype asks 5 (2.0 s), the queries of
# `refute` over 121 premises that are not all equalities.
CASE_SEARCH_QUERIES = 1000
CASE_SEARCH_OBLIGATIONS = 5

SOLVER_CHECKS = ("Z3_solver_check", "Z3_solver_check_assumptions", "Z3_optimize_check")


def equality_cell(i):
    """The conjunction `bad_i`: unsatisfiable by one euf lemma, of a shape that depends on i."""
    if i % 3 == 0:
        return "(and (= a%d b%d) (= b%d c%d) (not (= a%d c%d)))" % (i, i, i, i, i, i)
    if i % 3 == 1:
        return "(and (= a%d b%d) (= b%d c%d) (not (= (f a%d) (f c%d))))" % (i, i, i, i, i, i)
    return "(and (= (op a%d b%d) c%d) (= (op a%d b%d) d%d) (not (= c%d d%d)))" % (i, i, i, i, i, i, i, i)


def equality_cells_source(cells):
    """`cells` assertions over a sort U: (or bad_0 s_1), (or (not s_i) bad_i s_{i+1}), and
    (or (not s_last) bad_last). No assertion is a unit, so Z3 restates none of them."""
    lines = ["(set-logic QF_UF)", "(declare-sort U 0)", "(declare-fun f (U) U)", "(declare-fun op (U U) U)"]
    for i in range(cells):
        lines += ["(declare-const %s%d U)" % (name, i) for name in "abcd"]
    lines += ["(declare-const s%d Bool)" % i for i in range(1, cells)]
    for i in range(cells):
        parts = (["(not s%d)" % i] if i else []) + [equality_cell(i)] + (["s%d" % (i + 1)] if i + 1 < cells else [])
        lines.append("(assert (or %s))" % " ".join(parts))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


class TooManyQueries(BaseException):
    """Raised inside the normalizer when its solver queries pass the limit of `normalized`. Not
    an Exception, so that no handler of the normalizer takes it for an error of its own."""


def normalized(source, log, limit=None):
    """The normalizer on an input and its clause log, with the checks counted that it asks of
    z3 solvers: dict(certificate, stats, done, queries, over). With a limit the run is stopped
    at the first query past it: `over` is true, and there is no certificate. The count does not
    depend on the machine."""
    import z3
    z3cert, _ = checker_modules()
    queries = [0]

    def counting(real):
        def check(*arguments, **named):
            queries[0] += 1
            if limit is not None and queries[0] > limit:
                raise TooManyQueries()
            return real(*arguments, **named)
        return check

    text = stats = done = None
    with contextlib.ExitStack() as patches:
        # the API looks a function of z3core up in its own module; the others are for a caller
        # that names it through the package or through z3core
        for module in (z3, z3.z3, z3.z3core):
            for name in SOLVER_CHECKS:
                patches.enter_context(mock.patch.object(module, name, counting(getattr(module, name))))
        try:
            text, stats, done = z3cert.certificate(source, log)
        except TooManyQueries:
            pass
    over = limit is not None and queries[0] > limit
    return dict(certificate=None if over else text, stats=stats, done=done, queries=queries[0], over=over)


class EqualityLemmaCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_euf_lemmas_over_equalities_are_justified_without_a_solver_query_each(self):
        """120 cells, each refuted by one euf lemma over two equalities and a disequality: the
        normalizer certifies the input with at most one solver query for every four lemmas
        (today two per lemma: 240)."""
        source = equality_cells_source(CELLS)
        log = trimmed_log(source)
        self.assertGreaterEqual(log.count("(euf "), CELLS, "Z3's refutation has fewer euf lemmas than cells: pin another input")
        result = normalized(source, log)
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify the cells: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)
        self.assertLessEqual(
            result["queries"], CELL_QUERIES,
            "the normalizer asked z3 solvers %d checks for %d euf lemmas over equalities (allowed: %d; steps %s). "
            "Each side of a lemma's split on its disequality is written as an LP for a solver of its own, though "
            "its premises are equalities and one bound: nothing a solver is needed for."
            % (result["queries"], CELLS, CELL_QUERIES, stats))

    def test_a_quasigroup_benchmark_normalizes_within_its_solver_queries(self):
        """QF_UF QG-classification/qg7/iso_brn043: the normalizer asks at most 250 solver checks
        (5,188 and 3.05 s today, two for each of its 2,594 `s` steps), justifies every step, and
        z3check accepts the certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), BENCHMARK_QUERIES)
        if result["over"]:
            self.fail(
                "the normalizer asked z3 solvers more than %d checks on %s (stopped there; 5,188 on 2026-12-21, "
                "two for each `s` step: every euf lemma and every argument equality of a congruence is split "
                "on its disequality, and each side goes to a solver of its own as an LP over equalities and "
                "one bound)" % (BENCHMARK_QUERIES, BENCHMARK.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x") and not stats.get("o"),
                        "the normalizer does not justify the file: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)

    @lean_test_support.slow("normalizes a sample file of 3,413 case searches: 3 s under the bound")
    def test_a_case_search_over_equalities_normalizes_within_its_solver_queries(self):
        """QF_UF QG-classification/qg5/gensys_icl1228, where five input clauses go to the case
        search with theory conflicts: the normalizer asks at most 1,000 solver checks (12,424
        and 5.8 s today; 9,004 of them try the disequalities of a full assignment one by one,
        two queries each), leaves no more input clauses as obligations than the five it leaves
        today and no step unjustified, and z3check checks every step of its certificate."""
        source = CASE_SEARCH.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), CASE_SEARCH_QUERIES)
        if result["over"]:
            self.fail(
                "the normalizer asked z3 solvers more than %d checks on %s (stopped there; 12,424 on 2026-12-21: "
                "a theory conflict of a case search asks two for every disequality of the assignment until one is "
                "refuted, 9,004 in 285 conflicts, each an LP over the assignment's equalities and one bound)"
                % (CASE_SEARCH_QUERIES, CASE_SEARCH.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x"), "the normalizer does not justify the file: %s" % stats)
        self.assertLessEqual(stats.get("o", 0), CASE_SEARCH_OBLIGATIONS,
                             "more input clauses are left as obligations than before: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == stats.get("o", 0), summary)


class EqualityQueryTests(unittest.TestCase):
    """`farkas` by itself on the queries the lemmas above make: equalities and at most one bound
    (key tuples of refcheck.py). Not a pin of the cost: these hold before the change too."""

    def test_equalities_and_one_bound_are_refuted_exactly_when_they_have_no_solution(self):
        """Seeded random systems of equalities over six real variables (differences of two
        variables, sums with other coefficients, constants, repeated and dependent ones) with at
        most one bound, strict or not: `farkas` answers exactly when Z3 finds no solution, with
        integer multipliers that the reference checker accepts."""
        import random
        import z3
        z3cert, refcheck = checker_modules()
        rng = random.Random(178)
        context = z3.Context()
        xs = [z3.Real("x%d" % i, context) for i in range(6)]

        def form():
            if rng.random() < 0.6:  # x - y + k
                first, second = sorted(rng.sample(range(6), 2))
                sign = rng.choice((1, -1))
                return (((2 * first + 1, sign), (2 * second + 1, -sign)), rng.choice((0, 0, 0, 1, -2)))
            chosen = sorted(rng.sample(range(6), rng.randint(1, 3)))
            return (tuple((2 * v + 1, rng.choice((-3, -2, -1, 1, 2, 5, 10 ** 20))) for v in chosen),
                    rng.choice((0, 0, 1, -1, 7)))

        refuted = by_bound = 0
        for _ in range(400):
            premises = [("eq", form(), True) for _ in range(rng.randint(0, 7))]
            if premises and rng.random() < 0.3:
                premises.append(rng.choice(premises))
            if rng.random() < 0.75:
                bound = form()
                if premises and rng.random() < 0.6:
                    # a sum of the equalities and a constant: no solution exactly when the
                    # constant is on the wrong side (if the equalities have a solution)
                    total = ((), 0)
                    for p in rng.sample(premises, rng.randint(1, min(3, len(premises)))):
                        total = refcheck.lin_add(total, p[1], rng.choice((-2, -1, 1, 3)))
                    total = refcheck.lin_add_const(total, rng.choice((-1, 0, 0, 1, 2)))
                    bound = total if total[0] else bound
                premises.insert(rng.randint(0, len(premises)), (rng.choice(("le", "lt")), bound))
            if not premises:
                continue
            solver = z3.Solver(ctx=context)
            for p in premises:
                term = z3.Sum([c * xs[v // 2] for v, c in p[1][0]]) + p[1][1]
                solver.add(term <= 0 if p[0] == "le" else term < 0 if p[0] == "lt" else term == 0)
            expected = solver.check()
            answer = z3cert.farkas(premises)
            self.assertEqual(answer is None, expected == z3.sat, "%s: Z3 %s, farkas %s" % (premises, expected, answer))
            if answer is not None:
                refuted += 1
                by_bound += any(c for p, c in zip(premises, answer) if p[0] != "eq")
                self.assertEqual(len(answer), len(premises))
                self.assertTrue(all(type(c) is int for c in answer), answer)
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s" % (premises, answer))
        self.assertGreater(refuted, 60, "the family has too few systems without a solution")
        self.assertGreater(by_bound, 20, "the family has too few systems that the bound refutes")
        self.assertLess(refuted, 340, "the family has too few systems with a solution")

    def test_the_split_of_a_transitivity_lemma_has_multipliers_for_both_sides(self):
        """x = y, y = z and x != z over integer elements, as `theory` asks it: the side x - z < 0
        is x - z + 1 <= 0 (elements are integers to the checker), and so is the other. Each has
        multipliers, and neither has any once y = z is left out."""
        z3cert, refcheck = checker_modules()
        x, y, z = 2, 4, 6  # integer variables have even numbers
        xy, yz = ("eq", (((x, 1), (y, -1)), 0), True), ("eq", (((y, 1), (z, -1)), 0), True)
        for bound in (refcheck.norm_lt((((x, 1), (z, -1)), 0)), refcheck.norm_lt((((x, -1), (z, 1)), 0))):
            self.assertEqual(bound[0], "le")
            answer = z3cert.farkas([xy, yz, bound])
            self.assertIsNotNone(answer, bound)
            self.assertTrue(refcheck.farkas_ok([xy, yz, bound], answer), answer)
            self.assertNotEqual(answer[2], 0)
            self.assertIsNone(z3cert.farkas([xy, bound]))
        # the equalities alone, when they contradict one another: no bound is needed
        answer = z3cert.farkas([xy, ("eq", (((x, 1), (y, -1)), 1), True), yz])
        self.assertIsNotNone(answer)
        self.assertTrue(refcheck.farkas_ok([xy, ("eq", (((x, 1), (y, -1)), 1), True), yz], answer), answer)


@contextlib.contextmanager
def solver_checks():
    """Counts, in the list it yields, the checks asked of z3 solvers inside the block."""
    import z3
    queries = [0]

    def counting(real):
        def check(*arguments, **named):
            queries[0] += 1
            return real(*arguments, **named)
        return check

    with contextlib.ExitStack() as patches:
        for module in (z3, z3.z3, z3.z3core):
            for name in SOLVER_CHECKS:
                patches.enter_context(mock.patch.object(module, name, counting(getattr(module, name))))
        yield queries


def lines_of(function, *arguments):
    """(the value of function(*arguments), the lines the modules of lean/checker executed for
    it): the line of a loop once per round, so a number that does not depend on the machine."""
    z3cert, refcheck = checker_modules()
    directories = tuple({os.path.dirname(os.path.abspath(module.__file__)) + os.sep for module in (z3cert, refcheck)})
    inside, lines = {}, [0]

    def line(frame, event, argument):
        if event == "line":
            lines[0] += 1
        return line

    def enter(frame, event, argument):
        name = frame.f_code.co_filename
        if name not in inside:
            inside[name] = os.path.abspath(name).startswith(directories)
        return line if inside[name] else None

    previous = sys.gettrace()
    sys.settrace(enter)
    try:
        value = function(*arguments)
    finally:
        sys.settrace(previous)
    return value, lines[0]


def equality_chain(n, order):
    """Premises of `farkas`: the equalities x_i = x_{i+1} of a chain of n over integer elements
    and, last, the bound x_0 - x_n + 1 <= 0 (one side of x_0 != x_n). Orders: `up` (i rising),
    `down`, `shuffled`, and `fan`: the chain upwards, then n equalities y_k = x_0 over variables
    below every x, with the bound y_0 - x_n + 1 <= 0, so that each y_k meets the whole chain."""
    import random
    x = lambda i: 2 * (n + 1 + i)  # integer variables have even numbers
    link = lambda a, b: ("eq", (tuple(sorted(((a, 1), (b, -1)))), 0), True)
    equalities = [link(x(i), x(i + 1)) for i in range(n)]
    first = x(0)
    if order == "down":
        equalities.reverse()
    elif order == "shuffled":
        random.Random(178).shuffle(equalities)
    elif order == "fan":
        equalities += [link(2 * (k + 1), x(0)) for k in range(n)]
        first = 2
    return equalities + [("le", (((first, 1), (x(n), -1)), 1))]


class EqualityEliminationTests(unittest.TestCase):
    """The elimination that answers `farkas` on equalities and at most one bound: where it
    applies, what it costs on long chains, and which multipliers it gives. Not pins of the
    gap: written with the change."""

    def test_equalities_and_at_most_one_bound_are_answered_without_a_solver(self):
        """Equalities with no bound or one are answered without a z3 solver, true constants among
        them or not; two bounds over coefficients other than 1 and -1 are a linear program and
        still go to one (until iteration 187 the two queries were over difference bounds, x - z
        <= 0 and z - x <= 0, x - z + 1 <= 0 and z - y <= 0: those are cycles of a graph, pinned
        as answered without a solver in test_proof_to_lean_checker_difference_lemma_cost.py),
        and so does a query with a disequality among its premises, whatever its bounds
        (`refute` passes the facts of the input as they are): the elimination passes over a
        premise that is no equality, so such a query must not reach it."""
        z3cert, refcheck = checker_modules()
        x, y, z = 2, 4, 6
        xy, yz = ("eq", (((x, 1), (y, -1)), 0), True), ("eq", (((y, 1), (z, -1)), 0), True)
        below, above = ("le", (((x, 1), (z, -1)), 1)), ("le", (((x, -1), (z, 1)), 1))
        strict = ("lt", (((1, 1), (3, -1)), 0))  # over the reals: u - v < 0
        uv = ("eq", (((1, 1), (3, -1)), 0), True)
        for premises, refuted in (([xy, yz, below], True), ([xy, ("const", True), above, yz], True),
                                  ([xy, below], False), ([xy, yz], False), ([uv, strict], True),
                                  ([uv, ("le", strict[1])], False),
                                  ([xy, ("eq", (((x, 1), (y, -1)), 2), True)], True)):
            with solver_checks() as queries:
                answer = z3cert.farkas(premises)
            self.assertEqual(queries[0], 0, premises)
            self.assertEqual(answer is not None, refuted, premises)
            if refuted:
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s" % (premises, answer))
        # x = y with x - 2z <= 0 and 2z - x <= 0; with 2x - z + 1 <= 0 and z - 2y <= 0
        for premises, refuted in (([xy, ("le", (((x, 1), (z, -2)), 0)), ("le", (((x, -1), (z, 2)), 0))], False),
                                  ([xy, ("le", (((x, 2), (z, -1)), 1)), ("le", (((y, -2), (z, 1)), 0))], True)):
            with solver_checks() as queries:
                answer = z3cert.farkas(premises)
            self.assertGreaterEqual(queries[0], 1, premises)
            self.assertEqual(answer is not None, refuted, premises)
            if refuted:
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s" % (premises, answer))
        # a disequality u != w over variables of its own (its multiplier can only be 0), in a query
        # with one bound and in queries with none: the LP's answer, from a solver, as before
        apart = ("eq", (((8, 1), (10, -1)), 0), False)
        for premises, refuted in (([xy, yz, apart, below], True), ([xy, apart, below], False),
                                  ([xy, ("eq", (((x, 1), (y, -1)), 2), True), apart], True),
                                  ([xy, yz, apart], False)):
            with solver_checks() as queries:
                answer = z3cert.farkas(premises)
            self.assertGreaterEqual(queries[0], 1, premises)
            self.assertEqual(answer is not None, refuted, premises)
            if refuted:
                at = premises.index(apart)
                self.assertEqual(answer[at], 0, answer)
                rest = [p for p in premises if p is not apart]
                self.assertTrue(refcheck.farkas_ok(rest, answer[:at] + answer[at + 1:]), "%s: %s" % (premises, answer))

    def test_a_chain_of_equalities_costs_about_its_length_in_any_order(self):
        """x_0 = x_1 = ... = x_n and one side of x_0 != x_n, the equalities in four orders: 8
        times the chain takes at most 12 times the lines (8.0 measured 2026-12-21 in each order;
        a first version, which kept the multipliers by row and did not keep a row reduced once
        it was used, took 62 times in the order `down` and 64 in `fan`), with no solver query,
        and the multipliers are 1 or -1 on every equality of the path."""
        z3cert, refcheck = checker_modules()
        small, large = 500, 4000
        for order in ("up", "down", "shuffled", "fan"):
            lines = {}
            for n in (small, large):
                premises = equality_chain(n, order)
                with solver_checks() as queries:
                    answer, lines[n] = lines_of(z3cert.farkas, premises)
                self.assertEqual(queries[0], 0, order)
                self.assertIsNotNone(answer, order)
                self.assertTrue(refcheck.farkas_ok(premises, answer), order)
                self.assertEqual(sum(1 for c in answer if c), n + 2 if order == "fan" else n + 1, order)
                self.assertTrue(all(c in (-1, 0, 1) for c in answer), order)
            self.assertLessEqual(lines[large], 12 * lines[small],
                                 "order %s: %d lines for %d equalities, %d for %d: not linear in the chain"
                                 % (order, lines[small], small, lines[large], large))

    def test_the_multipliers_are_over_the_first_equalities_that_suffice(self):
        """An equality that the ones before it imply gets no multiplier, on either side of a
        split, so a trimmed lemma keeps one path between the two terms and not two; and
        coefficients that do not divide one another give integer multipliers."""
        z3cert, refcheck = checker_modules()
        x, y, z = 2, 4, 6
        xy, yz, xz = (("eq", (((a, 1), (b, -1)), 0), True) for a, b in ((x, y), (y, z), (x, z)))
        for bound in (("le", (((x, 1), (z, -1)), 1)), ("le", (((x, -1), (z, 1)), 1))):
            answer = z3cert.farkas([xy, yz, xz, bound])
            self.assertTrue(refcheck.farkas_ok([xy, yz, xz, bound], answer), answer)
            self.assertEqual([c != 0 for c in answer], [True, True, False, True])
            answer = z3cert.farkas([xz, xy, yz, bound])
            self.assertEqual([c != 0 for c in answer], [True, False, False, True])
        # 2x = 3y, 5y = 7z, so 10x = 21z: the bound 10x - 21z + 1 <= 0 is refuted
        premises = [("eq", (((x, 2), (y, -3)), 0), True), ("eq", (((y, 5), (z, -7)), 0), True),
                    ("le", (((x, 10), (z, -21)), 1))]
        answer = z3cert.farkas(premises)
        self.assertTrue(all(type(c) is int for c in answer), answer)
        self.assertTrue(refcheck.farkas_ok(premises, answer), answer)
        self.assertEqual(answer, [-5, -3, 1])
        self.assertIsNone(z3cert.farkas(premises[:2] + [("le", (((x, 10), (z, -20)), 1))]))


if __name__ == "__main__":
    unittest.main()
