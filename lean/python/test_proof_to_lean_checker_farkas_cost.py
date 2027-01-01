"""The normalizer of the verified route on Farkas queries over many premises.

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. The normalizer finds the multipliers of a linear
arithmetic lemma by an exact LP that Z3 solves (`farkas`): one unknown per premise, one equation
per variable. Until iteration 172 it handed the LP to Z3 through the Python API: it wrote every
equation over every premise, `y_i * 0` included, and built the coefficient map of a premise
again for each variable, so a query over p premises and v variables cost p * v terms, whatever
the number of coefficients that are not zero. The LP itself is nothing: Z3 solves it in
milliseconds.

Where it showed (measured 2026-12-18 before the change, Apple M-series, each stage in a process
of its own):

- QF_LRA spider_benchmarks/mode_cntrl.base (9,039 bytes, one assertion over 126 arithmetic
  atoms; data/QF_LRA_spider_mode_cntrl.base.smt2): clause log and trimming 0.5 s, z3check
  0.08 s, the normalizer 61.7 s, of it 60.8 s in 358 `farkas` calls and 0.9 s of that in Z3's
  `check`. The calls wrote 2,222,398 terms; 66,275 of the coefficients are not zero. Nearly all
  of it is one input clause that Z3 simplified with arithmetic: the normalizer searches for it
  by case analysis with Farkas lemmas as theory conflicts (`by_cases(..., theory=50)`), each
  conflict a query over every arithmetic literal of the current assignment (126 premises, 56
  variables) and two more per disequality, and after 50 conflicts leaves the clause as an
  obligation (330 calls, 60.1 s).
- current_frame.base: 209.7 of 212.9 s in 779 calls (14.9 million terms, 193,130 coefficients);
  tta_startup simple_startup_11nodes: 128.6 of 136.8 s in 218 calls; clocksynchro_9clocks
  main_invar.induct: 30.1 of 31.0 s in 2,784 calls.

With the equations written from the coefficients that are not zero (a scratch prototype) the
same four files normalized in 6.0, 10.9, 15.2 and 9.1 s with the same outcome.

Since iteration 172 the normalizer writes an LP once as SMT-LIB text, each equation from the
premises that mention its variable, and hands it to Z3 in one call (`lp_columns`, `lp_sum`,
`lp_solver` in z3cert.py; `implicit_equalities` too): the four files normalize in 1.2, 6.6, 8.7
and 4.7 s, and the benchmark in about 4.6 million calls. The numbers above, those in the
comments on the bounds below and the causes the failure messages name are the state before it.

The tests count the Python-level calls the normalizer makes (`sys.setprofile`): the count does
not depend on the machine, and it is what the time is spent on. It depends a little on the
rational solutions Z3 returns for the LPs, which decide the lemmas of a case search; the bounds
leave a factor of two and more on both sides. A count stops at its bound, so a failing run does
not go on for minutes.

- `negative_cycle_source(n)`: one cycle of n difference bounds over the reals, refuted by one
  Farkas lemma of n premises over n variables with 2n coefficients.
- `mode_step_source(frame)`: the benchmark's shape, reduced. One assertion: a mode `m` in 0..3,
  its successor `m1` given by nested `ite`s (Z3 merges them into one, so the log's input clause
  is not a subformula of the assertion and the normalizer goes to the case search), a
  disjunction that contradicts it, and `frame` more atoms that the refutation does not need,
  y0 <= y1 <= ... The case search assigns them all, and every theory conflict is a query over
  all of them.
- the benchmark itself, under a bound on the calls.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import lean_proof_checker
import lean_test_support
import proof_certificate
import proof_clause_log

BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_LRA_spider_mode_cntrl.base.smt2"

# The cycle lengths the calls are counted at (8 times the bounds) and the growth allowed.
# Measured 2026-12-18, calls at 50 / 100 / 200 / 400 bounds: 726,186 / 2,580,707 / 9,679,807 /
# 37,438,007 (3.9 times for twice the bounds; 0.14 / 0.48 / 1.75 / 6.68 s counted), so about
# 149 million at 800: 58 times the calls of 100. With the equations written from the nonzero
# coefficients: 172,712 / 343,533 / 685,233 / 1,368,633 and 2,735,433 at 800 (8.0 times).
CYCLE_SIZES = (100, 800)
CYCLE_GROWTH = 20

# The numbers of frame atoms the calls are counted at (16 times the atoms) and the growth
# allowed. Measured 2026-12-18, calls at 25 / 50 / 100 / 200 frame atoms: 4,032,737 / 11,178,292
# / 33,986,085 to 43,239,435 / 106,393,912 (0.74 / 2.01 / 6.1 to 7.6 / 18.8 s counted): about
# 2,500 calls times the square of the atoms, so about 400 million at 400, 100 times the calls of
# 25. With the equations written from the nonzero coefficients: 609,289 to 816,254 / 1,019,955 /
# 1,760,325 / 3,819,555 and 6,731,044 to 7,204,752 at 400 (8.2 to 11.8 times).
FRAME_SIZES = (25, 400)
FRAME_GROWTH = 32

# The calls allowed on the benchmark. Measured 2026-12-18: 984,022,195 (173 s counted, 61.7 s
# not counted); with the equations written from the nonzero coefficients 77,932,131 (15.0 s
# counted, 6.0 s not counted).
BENCHMARK_CALLS = 250_000_000
# The input clauses the normalizer leaves as obligations on the benchmark today (the one clause
# its case search gives up on): a cheaper search must not leave more.
BENCHMARK_OBLIGATIONS = 1


def negative_cycle_source(n):
    """x0 <= x1 <= ... <= x(n-1) <= x0 - 1 over the reals, one assertion per bound."""
    lines = ["(set-logic QF_LRA)"]
    lines += ["(declare-const x%d Real)" % i for i in range(n)]
    lines += ["(assert (<= (- x%d x%d) 0))" % (i, i + 1) for i in range(n - 1)]
    lines.append("(assert (<= (- x%d x0) (- 1)))" % (n - 1))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def mode_step_source(frame, modes=4):
    """One assertion, a conjunction of four: the mode m is one of 0..modes-1; the next mode m1 is
    m + 1 when the guard of m holds (b_m and x_m < 3) and m otherwise, written as nested ites;
    for some mode i, m = i and m1 = i + 2 and not b_i (which contradicts the step); and the
    frame, y0 <= y1 <= ... <= y_frame, a nested conjunction of `frame` atoms over variables of
    its own."""
    lines = ["(set-logic QF_LRA)", "(declare-const m Real)", "(declare-const m1 Real)"]
    lines += ["(declare-const x%d Real)" % i for i in range(modes)]
    lines += ["(declare-const b%d Bool)" % i for i in range(modes)]
    lines += ["(declare-const y%d Real)" % i for i in range(frame + 1)]
    step = "m"
    for i in reversed(range(modes)):
        step = "(ite (and (= m %d) b%d (< x%d 3)) (+ m 1) %s)" % (i, i, i, step)
    parts = [
        "(or %s)" % " ".join("(= m %d)" % i for i in range(modes)),
        "(= m1 %s)" % step,
        "(or %s)" % " ".join("(and (= m %d) (= m1 %d) (not b%d))" % (i, i + 2, i) for i in range(modes)),
        "(and %s)" % " ".join("(<= y%d y%d)" % (i, i + 1) for i in range(frame)),
    ]
    lines.append("(assert (and\n  %s))" % "\n  ".join(parts))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def trimmed_log(source):
    """Z3's sat.smt clause log of an input, trimmed to the clauses its refutation uses. The time
    limit only stops a hung Z3: plan-21 takes 29 s on a laptop and 90 to 103 s on two Linux servers."""
    z3 = proof_certificate.default_z3_executable()
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    log = proof_clause_log.run_clause_log(z3, commands, 300, 4096)
    return str(proof_clause_log.trim_clause_log(z3, log, 300, 4096))


class TooManyCalls(BaseException):
    """Raised inside the normalizer when its calls pass the limit of `normalized`. Not an
    Exception, so that no handler of the normalizer takes it for an error of its own."""


def normalized(source, log, limit=None):
    """The normalizer on an input and its clause log, its Python-level calls counted:
    dict(certificate, stats, done, calls, over). With a limit the run is stopped at the first
    call past it: `over` is true, and there is no certificate. The count does not depend on the
    machine."""
    if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
    import z3cert
    calls = [0]

    def count(frame, event, argument):
        if event == "call":
            calls[0] += 1
            # Not inside a finalizer, where the exception would be lost, nor inside an argument
            # conversion of ctypes, which would report it as an error of its own.
            if limit is not None and calls[0] > limit and frame.f_code.co_name not in ("__del__", "from_param"):
                raise TooManyCalls()

    text = stats = done = None
    previous = sys.getprofile()
    sys.setprofile(count)
    try:
        text, stats, done = z3cert.certificate(source, log)
    except BaseException:
        if limit is None or calls[0] <= limit:
            raise  # an error of the run, not the stop
    finally:
        sys.setprofile(previous)
    over = limit is not None and calls[0] > limit
    return dict(certificate=None if over else text, stats=stats, done=done, calls=calls[0], over=over)


def z3check(certificate):
    """z3check on a certificate text: (the empty clause is derived, steps that failed,
    obligations left, its summary line)."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.cert"
        path.write_text(certificate, encoding="utf-8")
        result = subprocess.run([str(lean_proof_checker.Z3CHECK), str(path)], capture_output=True, text=True, timeout=120)
    lines = result.stdout.strip().splitlines()
    summary = lines[0] if lines else result.stderr.strip()[:300]
    derived = result.returncode == 0 and summary.startswith("empty clause derived")
    counts = {}
    for part in summary.replace(";", ",").split(","):
        words = part.split()
        if len(words) >= 2 and words[-1].isdigit():
            counts[words[-2]] = int(words[-1])
    return derived, counts.get("failed"), counts.get("obligations"), summary


class FarkasCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def certified(self, result, what):
        """The run justified every step with no obligation, and z3check accepts its certificate."""
        self.assertTrue(result["done"] and not result["stats"].get("x") and not result["stats"].get("o"),
                        "the normalizer does not justify %s: %s" % (what, result["stats"]))
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, "z3check on %s: %s" % (what, summary))

    def test_calls_grow_with_the_bounds_of_a_negative_cycle_not_their_square(self):
        """One Farkas lemma over n bounds, each over two of n variables: 8 times the bounds may
        cost the normalizer 20 times the calls (linear: 8; a term per premise and variable: 64)."""
        small, large = CYCLE_SIZES
        counts = []
        for n in (small, large):
            source = negative_cycle_source(n)
            result = normalized(source, trimmed_log(source), CYCLE_GROWTH * counts[0] if counts else None)
            if result["over"]:
                self.fail(
                    "the normalizer made %d calls on a negative cycle of %d bounds and more than %d on a cycle of "
                    "%d (stopped there): over %d times the calls for %d times the bounds. Its Farkas query "
                    "writes a term for every pair of a premise and a variable (%d pairs, %d coefficients)."
                    % (counts[0], small, CYCLE_GROWTH * counts[0], large, CYCLE_GROWTH, large // small,
                       large * large, 2 * large))
            self.certified(result, "the cycle of %d bounds" % n)
            lemmas = [line.split(" ; ")[0].split()[2:] for line in result["certificate"].splitlines()
                      if line.startswith("f ")]
            self.assertIn(n, [len(lemma) for lemma in lemmas],
                          "no Farkas step over all %d bounds: the family does not measure one wide query" % n)
            counts.append(result["calls"])

    def test_calls_grow_with_the_atoms_a_case_search_assigns_not_their_square(self):
        """An input clause the normalizer derives by case analysis with Farkas lemmas as theory
        conflicts, in an assertion with `frame` more atoms: 16 times the atoms may cost 32 times
        the calls (linear: under 16; a term per premise and variable: about 100)."""
        small, large = FRAME_SIZES
        counts = []
        for frame in (small, large):
            source = mode_step_source(frame)
            log = trimmed_log(source)
            self.assertNotRegex(log, r"\(declare-fun y\d+ ", "Z3's refutation uses the frame: pin another input")
            result = normalized(source, log, FRAME_GROWTH * counts[0] if counts else None)
            if result["over"]:
                self.fail(
                    "the normalizer made %d calls on a mode step among %d frame atoms and more than %d among %d "
                    "(stopped there): over %d times the calls for %d times the atoms. Every theory conflict of "
                    "its case search is a Farkas query over all the assigned atoms, a term for every pair of "
                    "an atom and a variable."
                    % (counts[0], small, FRAME_GROWTH * counts[0], large, FRAME_GROWTH, large // small))
            self.certified(result, "the mode step among %d frame atoms" % frame)
            counts.append(result["calls"])

    @lean_test_support.slow("normalizes a benchmark with every call counted: 15 s under the bound, 45 s up to it")
    def test_a_benchmark_of_one_wide_assertion_normalizes_within_its_calls(self):
        """QF_LRA spider_benchmarks/mode_cntrl.base: the normalizer stays under 250 million calls
        (today 984 million, 61.7 s uncounted), leaves no more input clauses as obligations than
        today, and z3check checks every step of its certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), BENCHMARK_CALLS)
        if result["over"]:
            self.fail(
                "the normalizer made more than %d calls on %s (stopped there; 984,022,195 on 2026-12-18, when "
                "358 Farkas queries wrote 2,222,398 terms for 66,275 coefficients)" % (BENCHMARK_CALLS, BENCHMARK.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x"), "the normalizer does not justify the file: %s" % stats)
        self.assertLessEqual(stats.get("o", 0), BENCHMARK_OBLIGATIONS,
                             "more input clauses are left as obligations than before: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == stats.get("o", 0), summary)


def checker_modules():
    """(z3cert, refcheck) of lean/checker."""
    if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
    import refcheck
    import z3cert
    return z3cert, refcheck


def calls_of(function, *arguments):
    """(the value of function(*arguments), the Python-level calls it made)."""
    calls = [0]

    def count(frame, event, argument):
        if event == "call":
            calls[0] += 1

    previous = sys.getprofile()
    sys.setprofile(count)
    try:
        value = function(*arguments)
    finally:
        sys.setprofile(previous)
    return value, calls[0]


class LinearProgramTests(unittest.TestCase):
    """The two LPs of the normalizer on premises written here (key tuples of refcheck.py). Since
    iteration 172 an LP goes to Z3 as one SMT-LIB text, written from the coefficients that are
    not zero."""

    def test_random_premises_are_refuted_exactly_when_they_have_no_rational_solution(self):
        """Seeded random systems of bounds, strict bounds, equalities and constants over real
        variables, with negative and very large coefficients: `farkas` answers exactly when Z3
        finds no solution, with integer multipliers that the reference checker accepts."""
        import random
        import z3
        z3cert, refcheck = checker_modules()
        rng = random.Random(172)
        numbers = [-3, -2, -1, 1, 2, 3, 7, -10 ** 20, 10 ** 20 + 1]
        context = z3.Context()
        xs = [z3.Real("x%d" % i, context) for i in range(5)]
        refuted = 0
        for _ in range(300):
            premises = []
            for _ in range(rng.randint(1, 8)):
                kind = rng.choice(["le", "le", "lt", "eq", "const"])
                if kind == "const":
                    premises.append(("const", rng.random() < 0.9))
                    continue
                chosen = sorted(rng.sample(range(5), rng.randint(1, 3)))
                form = (tuple((2 * v + 1, rng.choice(numbers)) for v in chosen), rng.choice(numbers + [0]))
                premises.append((kind, form, True) if kind == "eq" else (kind, form))
            solver = z3.Solver(ctx=context)
            for p in premises:
                if p[0] == "const":
                    solver.add(z3.BoolVal(p[1], context))
                    continue
                term = z3.Sum([c * xs[v // 2] for v, c in p[1][0]]) + p[1][1]
                solver.add(term <= 0 if p[0] == "le" else term < 0 if p[0] == "lt" else term == 0)
            expected = solver.check()
            answer = z3cert.farkas(premises)
            self.assertEqual(answer is None, expected == z3.sat, "%s: Z3 %s, farkas %s" % (premises, expected, answer))
            if answer is not None:
                refuted += 1
                self.assertTrue(all(type(c) is int for c in answer), answer)
                self.assertTrue(refcheck.farkas_ok(premises, answer), "%s: %s" % (premises, answer))
        self.assertGreater(refuted, 50, "the family has too few systems without a solution")
        self.assertLess(refuted, 250, "the family has too few systems with a solution")

    def test_a_coefficient_that_is_not_an_integer_is_written_exactly(self):
        """refcheck's linear forms have integer coefficients (its keys clear the denominators),
        but the LP text must not round one that is not: with 3/2 written as 1 the first system
        below gets the multipliers 1, 1, which do not cancel x."""
        from fractions import Fraction
        z3cert, _ = checker_modules()
        half = Fraction(1, 2)
        systems = [
            # 3/2 x <= 0 and 1 - x <= 0
            [("le", (((1, Fraction(3, 2)),), 0)), ("le", (((1, -1),), 1))],
            # x - 1/2 <= 0 and 1/3 - 2/3 x < 0: the sum is 0 < 0, the constants are not integers
            [("le", (((1, 1),), -half)), ("lt", (((1, Fraction(-2, 3)),), Fraction(1, 3)))],
            # -5/2 x + y = 0, y - 5 <= 0 and 2.25 - x <= 0 (a float)
            [("eq", (((1, Fraction(-5, 2)), (3, 1)), 0), True), ("le", (((3, 1),), -5)), ("le", (((1, -1),), 2.25))],
        ]
        for premises in systems:
            answer = z3cert.farkas(premises)
            self.assertIsNotNone(answer, premises)
            self.assertTrue(all(type(c) is int for c in answer), answer)
            self.assertTrue(all(c >= 0 for c, p in zip(answer, premises) if p[0] != "eq"), answer)
            left, constant = {}, Fraction(0)
            for c, p in zip(answer, premises):
                constant += c * Fraction(p[1][1])
                for v, a in p[1][0]:
                    left[v] = left.get(v, 0) + c * Fraction(a)
            self.assertFalse(any(left.values()), "%s by %s leaves %s" % (premises, answer, left))
            strict = any(c for c, p in zip(answer, premises) if p[0] == "lt")
            self.assertTrue(constant > 0 or (constant == 0 and strict),
                            "%s by %s sums to %s" % (premises, answer, constant))
        self.assertIsNone(z3cert.farkas([("le", (((1, Fraction(3, 2)),), 0)), ("le", (((1, -1),), -1))]))
        self.assertEqual(z3cert.implicit_equalities(
            [("le", (((1, half), (3, half)), -3)), ("le", (((1, -1), (3, -1)), 6)), ("le", (((1, 1),), -4))]), {0, 1})

    def test_calls_of_the_implicit_equalities_grow_with_the_bounds_not_their_square(self):
        """`implicit_equalities` on a cycle x0 <= x1 <= ... <= x0, where every bound holds with
        equality: 8 times the bounds may cost 20 times the calls. Measured 2026-12-18 at 50 /
        100 / 200 / 400 bounds: 13,410 / 26,689 / 53,289 / 106,489 calls (7.9 times); with a
        term per bound and variable built through the Python API 613,433 / 2,356,262 /
        9,231,962 / 36,543,362 (59.6 times)."""
        z3cert, _ = checker_modules()
        counts = []
        for n in (50, 400):
            cycle = [("le", (tuple(sorted([(2 * i + 1, 1), (2 * ((i + 1) % n) + 1, -1)])), 0)) for i in range(n)]
            found, calls = calls_of(z3cert.implicit_equalities, cycle)
            self.assertEqual(found, set(range(n)))
            counts.append(calls)
        self.assertLessEqual(counts[1], 20 * counts[0], "calls at 50 and 400 bounds: %s" % counts)


if __name__ == "__main__":
    unittest.main()
