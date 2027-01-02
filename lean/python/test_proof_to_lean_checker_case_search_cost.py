"""The normalizer of the verified route on a case search over many atoms.

The verified route is Z3's sat.smt clause log, the normalizer lean/checker/z3cert.py (not
trusted) and the compiled checker z3check. An input clause that Z3 simplified, and a tseitin
lemma that is not a gate clause, the normalizer derives by a case search (`by_cases`, then
`cdcl` in z3cert.py): CDCL over the gate clauses of the subformulas of an assertion, every
learned clause a RUP step. The search picks its next decision as the unassigned variable of the
largest activity, the smaller variable on a tie.

Since iteration 175 `cdcl` takes that variable from a heap of the unassigned variables (the last
paragraph of this text). `CaseSearchCostTests` pins what a decision costs; its tests were written
against the search before that change and failed on it. The text from here to that last
paragraph is about that earlier search, and "before" in it and in the comments below is the
normalizer of 6a4f5080a. It found the variable by going over every variable of the search:

    free = [v for v in variables if v not in value]
    v = max(free, key=lambda x: activity[x])

So a decision cost the number of variables, and a search that took d decisions among v
variables cost d * v, whatever it learned. The searches that reach a full assignment decide the
most: one that fails (the clause does not follow propositionally; `run` tries an assertion at
radius 1, 2, 4 and whole) and one with Farkas lemmas as theory conflicts (`theory=50`), where
every theory conflict needs every variable assigned.

Where it showed (measured 2026-12-19, Apple M-series, build of 3b2e1972e, each stage in a process
of its own; "prototype" is a scratch copy of z3cert.py that takes the decision from a heap
ordered by activity, ties by the smaller variable: its certificates are the same byte for byte):

- QF_LRA tta_startup/simple_startup_15nodes.synchro.base (180,181 bytes; here as
  data/QF_LRA_tta_startup_simple_startup_15nodes.smt2): clause log and trimming 0.45 s, z3check
  0.13 s, the normalizer 34.5 s, of it 33.0 s in 6 case searches. They take 97,494 decisions
  among 12,730 or 12,817 variables each; one search with theory conflicts took 81,664 of them
  in 26.4 s and ends as the file's one obligation. Prototype: 4.7 s (3.6 s in the searches).
- simple_startup_11nodes: 8.6 s, 7.8 s in 5 searches (37,633 decisions among 7,622
  variables); prototype 2.4 s. uart_benchmarks/uart-18.base (rejected either way): 160.5 s,
  134.7 s in 246 searches (969,468 decisions among about 4,470 variables); prototype 56.2 s.
  spider_benchmarks/current_frame.base: 6.6 s; prototype 4.5 s.

What the tests count does not depend on the machine:

- The lines the modules of lean/checker execute (`sys.settrace`; a loop written on one line
  counts once per round). On the benchmark: 1,711 million before, 136 million with the
  prototype. A count of Python-level calls, as in test_proof_to_lean_checker_farkas_cost, does
  not show this cost (380 million on the benchmark, 44 million with the prototype): with
  `key=activity.__getitem__` in place of the lambda the calls are the prototype's (9.5 million
  among 3,200 choices of the family below, 71.7 million before) and the benchmark still takes
  29.2 s, because the time is the pass over the variables, not the key function. The lines do
  show it (1,375 million).
- For the search alone, the dictionary and set lookups it makes with its variables: the test
  hands `cdcl` clauses over literals that count how often they are hashed. That also sees a
  pass over the variables that runs inside a built-in and executes no line: with
  `max(itertools.filterfalse(value.__contains__, variables), key=activity.__getitem__)` the
  benchmark has the prototype's lines (133 million) and takes 25.7 s.

A count stops at its bound, so a failing run does not go on for minutes.

- `choices_source(frame)`: the mode step of test_proof_to_lean_checker_farkas_cost (an input
  clause Z3 restated, so the normalizer goes to the case search, and a refutation by a dozen
  conflicts) in one assertion with a frame of `frame` choices `(or c_i d_i)` between Booleans
  the refutation does not need. Nothing propagates a choice, so a search that reaches a full
  assignment decides one atom of each: 4 searches fail after `frame` decisions each, and the
  search with theory conflicts takes one to two times that. The frame is a tree of
  conjunctions of at most 16 operands and its atoms are Booleans, so that neither a wide gate
  clause nor the LP of a theory conflict grows with it: the decisions are what does.
- `choice_clauses(frame)`: the same shape as clauses for `cdcl` itself.
- the benchmark, under a bound on the lines.

Since iteration 175 `cdcl` takes the decision from a heap of the unassigned variables, ordered by
activity and then by variable; a backjump writes an entry for a variable it unassigns unless the
variable's entry in the heap is still the current one, and rebuilds the heap from its current
entries once the stale ones have taken it past four times the variables. The decisions and the
certificates are those of before (the benchmark's and seven more sample files' byte for byte).
Measured 2026-12-19: the benchmark 34.0 -> 4.6 s and 123,709,153 lines; 1,105,295 / 4,115,004 /
17,501,521 lines at 200 / 800 / 3,200 choices (15.8 times); 4,659 / 9,159 / 18,159 / 36,159
lookups at 100 / 200 / 400 / 800 choices (7.8 times). `CaseSearchResultTests` checks the search
itself: what it derives against Z3 and every step it emits, on random clause sets and on a
pigeonhole problem, whose search is long whatever the sample, and there also that the heap
stays within a multiple of the variables.

The wide-clause pin counts literal hash lookups while a chain of binary clauses falsifies a
disjunction one literal at a time. At widths 64 and 512 the old occurrence scans made 4,546
and 150,818 lookups (33.18x). Two watches and a rolling replacement scan reduce that to 2,463
and 19,487 (7.91x); the 16x bound allows twice linear growth. Both refutations are checked
with z3check.
"""

import heapq
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

import lean_proof_checker
import lean_test_support
from test_proof_to_lean_checker_farkas_cost import checker_modules, trimmed_log, z3check

BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_LRA_tta_startup_simple_startup_15nodes.smt2"

# The numbers of choices the lines are counted at (16 times the choices) and the growth allowed.
# Measured 2026-12-19 before, lines at 200 / 800 / 3,200 choices: 2,314,627 / 17,921,532 / 270,879,574
# (117 times the lines of 200 at 3,200; 0.1 / 0.4 / 4.9 s when nothing is counted, and 17.8 s
# at 6,400). The searches take 1,428 / 4,199 / 19,421 decisions among 662 / 2,503 / 9,862
# variables. With the decision taken from a heap (the prototype, the same certificates):
# 1,093,669 / 4,081,738 / 17,344,021 lines, 15.9 times at 3,200 (0.1 / 0.2 / 0.7 s when nothing
# is counted, 1.5 s at 6,400). With `key=activity.__getitem__` alone: 2,023,301 / 14,542,830 /
# 208,662,288 lines (103 times).
CHOICE_SIZES = (200, 3200)
CHOICE_GROWTH = 32

# The numbers of choices `cdcl` is run at by itself (8 times the choices) and the growth allowed
# in the lookups it makes with its variables. Measured 2026-12-19 before, at 100 / 200 / 400 / 800
# choices: 33,648 / 127,148 / 494,148 / 1,948,148 lookups (57.9 times the lookups of 100 at 800:
# three per choice and decision); with the decision taken from a heap 3,349 / 6,549 / 12,949 /
# 25,749 (7.7 times). With `key=activity.__getitem__` alone, or with the whole pass inside
# `max` (over `itertools.filterfalse(value.__contains__, variables)`): the lookups of before.
SEARCH_SIZES = (100, 800)
SEARCH_GROWTH = 16

# The lines allowed on the benchmark. Measured 2026-12-19 before: 1,710,647,284 (178 s counted,
# 34.5 s not counted); with the decision taken from a heap 135,804,759 (17.3 s counted, 4.7 s not
# counted); with `key=activity.__getitem__` alone 1,374,944,483.
BENCHMARK_LINES = 400_000_000
# The input clauses the normalizer leaves as obligations on the benchmark, before and since (the
# one clause its search with theory conflicts gives up on): a cheaper search must not leave more.
BENCHMARK_OBLIGATIONS = 1


def conjunction(parts, width=16):
    """The conjunction of the parts as a tree of `and`s of at most `width` operands."""
    while len(parts) > width:
        groups = [parts[i:i + width] for i in range(0, len(parts), width)]
        parts = ["(and %s)" % " ".join(group) if len(group) > 1 else group[0] for group in groups]
    return "(and %s)" % " ".join(parts) if len(parts) > 1 else parts[0]


def choices_source(frame, modes=4):
    """One assertion, a conjunction of four: the mode m is one of 0..modes-1; the next mode m1 is
    m + 1 when the guard of m holds (b_m and x_m < 3) and m otherwise, written as nested ites;
    for some mode i, m = i and m1 = i + 2 and not b_i (which contradicts the step); and the
    frame, `frame` choices (or c_i d_i) between Booleans of their own, a tree of conjunctions."""
    lines = ["(set-logic QF_LRA)", "(declare-const m Real)", "(declare-const m1 Real)"]
    lines += ["(declare-const x%d Real)" % i for i in range(modes)]
    lines += ["(declare-const b%d Bool)" % i for i in range(modes)]
    lines += ["(declare-const c%d Bool)" % i for i in range(frame)]
    lines += ["(declare-const d%d Bool)" % i for i in range(frame)]
    step = "m"
    for i in reversed(range(modes)):
        step = "(ite (and (= m %d) b%d (< x%d 3)) (+ m 1) %s)" % (i, i, i, step)
    parts = [
        "(or %s)" % " ".join("(= m %d)" % i for i in range(modes)),
        "(= m1 %s)" % step,
        "(or %s)" % " ".join("(and (= m %d) (= m1 %d) (not b%d))" % (i, i + 2, i) for i in range(modes)),
        conjunction(["(or c%d d%d)" % (i, i) for i in range(frame)]),
    ]
    lines.append("(assert (and\n  %s))" % "\n  ".join(parts))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


class TooManyLines(BaseException):
    """Raised inside the normalizer when its lines pass the limit of `normalized`. Not an
    Exception, so that no handler of the normalizer takes it for an error of its own."""


def normalized(source, log, limit=None):
    """The normalizer on an input and its clause log, the lines counted that the modules of
    lean/checker execute (the line of a loop once per round): dict(certificate, stats, done,
    lines, over). With a limit the run is stopped at the first line past it: `over` is true, and
    there is no certificate. The count does not depend on the machine."""
    z3cert, refcheck = checker_modules()
    directories = tuple({os.path.dirname(os.path.abspath(module.__file__)) + os.sep for module in (z3cert, refcheck)})
    counted = {}
    lines = [0]

    def line(frame, event, argument):
        if event == "line":
            lines[0] += 1
            if limit is not None and lines[0] > limit:
                raise TooManyLines()
        return line

    def enter(frame, event, argument):
        name = frame.f_code.co_filename
        inside = counted.get(name)
        if inside is None:
            inside = counted[name] = os.path.abspath(name).startswith(directories)
        return line if inside else None

    text = stats = done = None
    previous = sys.gettrace()
    sys.settrace(enter)
    try:
        text, stats, done = z3cert.certificate(source, log)
    except TooManyLines:
        pass
    finally:
        sys.settrace(previous)
    over = limit is not None and lines[0] > limit
    return dict(certificate=None if over else text, stats=stats, done=done, lines=lines[0], over=over)


class Literal(int):
    """A literal of a clause handed to `cdcl` that counts how often it, its complement or its
    variable is hashed: once for every lookup in a dictionary or a set, wherever the lookup is
    made (a comprehension, or a built-in that goes over the variables)."""

    lookups = 0

    def __hash__(self):
        Literal.lookups += 1
        return int.__hash__(self)

    def __neg__(self):
        return Literal(int.__neg__(self))

    def __abs__(self):
        return Literal(int.__abs__(self))


class Steps:
    """What `cdcl` uses of the normalizer when it has no theory conflicts to ask for: the
    clauses by id, `emit` (a new step, its id) and `index`."""

    def __init__(self, clauses):
        self.clauses = {number: clause for number, clause in enumerate(clauses, 1)}
        self.out = []

    def emit(self, kind, lits, extra="", prefix=""):
        number = len(self.clauses) + 1
        self.clauses[number] = lits
        self.out.append((kind, number, [int(l) for l in lits], extra))
        return number

    def index(self, number):
        pass


def choice_clauses(frame, implied):
    """Clauses for a search for the target [t]: `frame` choices (c_i or d_i), over the variables
    of the smallest numbers, so that a search which decides in the order of the variables
    decides one atom of each first. With `implied`, also the four clauses over a, b and t that
    are false for every a and b unless t holds: the target follows, and the search finds that
    after the choices. Returns (clauses, target)."""
    a, b, t = 2 * frame + 1, 2 * frame + 2, 2 * frame + 3
    clauses = [[Literal(2 * i + 1), Literal(2 * i + 2)] for i in range(frame)]
    if implied:
        clauses += [[Literal(x), Literal(y), Literal(t)] for x in (a, -a) for y in (b, -b)]
    return clauses, [Literal(t)]


def wide_clause_search(z3cert, width):
    graph = z3cert.Graph()
    atoms = [Literal(graph.constant(f"p{i}", "Bool") + 1) for i in range(width)]
    p, q = atoms[0], Literal(graph.constant("q", "Bool") + 1)
    # Deciding ~p propagates ~p1, ~p2, ... one at a time into the wide
    # disjunction. The other polarity of p makes q and ~q unit.
    clauses = [[a, -b] for a, b in zip(atoms, atoms[1:])]
    clauses += [atoms, [-p, q], [-p, -q]]
    return clause_search_certificate(z3cert, graph, clauses)


def clause_search_certificate(z3cert, graph, clauses, theory_limit=0):
    def node(lit):
        atom = int(abs(lit)) - 1
        return atom if lit > 0 else graph.node("!", [atom], "Bool")

    assertions = [node(c[0]) if len(c) == 1 else graph.node("|", [node(l) for l in c], "Bool")
                  for c in clauses]
    norm = z3cert.Normalizer(graph, assertions, z3cert.Log(graph, ""))
    norm.occurrences = {}
    local = []
    for i, clause in enumerate(clauses):
        cid = norm.emit("a", clause, prefix=f"{i} ")
        norm.index(cid)
        local.append(cid)
    Literal.lookups = 0
    result = z3cert.cdcl(norm, [], local, conflict_limit=2000, theory_limit=theory_limit)
    lookups = Literal.lookups
    certificate = "\n".join(z3cert.certificate_header(graph, assertions) + norm.out) + "\n"
    return result, lookups, certificate


def sparse_reason_search(z3cert, size):
    graph = z3cert.Graph()

    def atom(name):
        return Literal(graph.constant(name, "Bool") + 1)

    root, implied = atom("root"), atom("implied")
    choices = [(atom(f"x{i}"), atom(f"y{i}")) for i in range(size)]
    padding = [atom(f"pad{i}") for i in range(size)]
    clauses = [[root], [-root, implied], *([p] for p in padding)]
    # Each ~x decision gives a conflict whose hint needs the ordered root
    # reasons, but none of the unrelated unit facts. Once x is learned,
    # x -> y makes y a root fact instead of a repeated decision.
    for x, y in choices:
        clauses.extend(([x, y, -implied], [x, -y, -implied], [-x, y]))
    clauses.append([-x for x, _ in choices])
    return clause_search_certificate(z3cert, graph, clauses)


def theory_search_with_boolean_units(z3cert, refcheck, conflicts, padding):
    graph = z3cert.Graph()
    choices = [graph.constant(f"p{i}", "Bool") + 1 for i in range(conflicts)]
    units = [graph.constant(f"u{i}", "Bool") for i in range(padding)]
    zero, one = [graph.node("k", [str(i)], "Real") for i in (0, 1)]
    clauses = [[u + 1] for u in units]
    # A false choice forces x >= 1 and x < 0. Once every choice is true,
    # the last clause is false. The Boolean units never participate in a
    # theory conflict, even though they are assigned in every candidate model.
    for i, p in enumerate(choices):
        x = graph.constant(f"x{i}", "Real")
        lower = graph.node(">=", [x, one], "Bool") + 1
        upper = graph.node(">=", [x, zero], "Bool") + 1
        clauses.extend(([p, lower], [p, -upper]))
    clauses.append([-p for p in choices])
    units = set(units)
    original = refcheck.Keys.key
    lookups = 0

    def count(keys, node, positive):
        nonlocal lookups
        if node in units:
            lookups += 1
        return original(keys, node, positive)

    with mock.patch.object(refcheck.Keys, "key", count):
        result, _, certificate = clause_search_certificate(z3cert, graph, clauses, theory_limit=2 * conflicts)
    return result, lookups, certificate


class CaseSearchCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def certified(self, result, what):
        """The run justified every step with no obligation, and z3check accepts its certificate."""
        self.assertTrue(result["done"] and not result["stats"].get("x") and not result["stats"].get("o"),
                        "the normalizer does not justify %s: %s" % (what, result["stats"]))
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == 0, "z3check on %s: %s" % (what, summary))

    def test_sparse_level_zero_hints_do_not_scan_the_whole_trail(self):
        z3cert, _ = checker_modules()
        counts = []
        for size in (64, 512):
            result, lookups, certificate = sparse_reason_search(z3cert, size)
            self.assertIsNotNone(result, "CDCL did not finish the refutation")
            derived, failed, obligations, summary = z3check(certificate)
            self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
            counts.append(lookups)

        # Eight times as many independent conflicts and unit facts; allow
        # twice linear growth instead of a trail scan for every RUP hint.
        self.assertLessEqual(counts[1], 16 * counts[0],
                             f"CDCL made {counts[0]:,} literal lookups at size 64 and "
                             f"{counts[1]:,} at size 512 (bound: 16x growth)")

    def test_theory_search_does_not_reclassify_boolean_units_per_conflict(self):
        z3cert, refcheck = checker_modules()
        conflicts, padding = 24, 512
        result, lookups, certificate = theory_search_with_boolean_units(z3cert, refcheck, conflicts, padding)
        self.assertIsNotNone(result, "CDCL did not finish the theory refutation")
        self.assertIn("\nf ", certificate, "the refutation must use a checked arithmetic lemma")
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
        # The base does 24 lookups per unrelated unit, one per theory conflict.
        # Allow four passes for setup and classification.
        self.assertLessEqual(lookups, 4 * padding,
                             f"theory search made {lookups:,} key lookups for {padding} unrelated Boolean units")

    def test_lines_grow_with_the_choices_a_case_search_decides_not_their_square(self):
        """An input clause the normalizer derives by case analysis, in an assertion with `frame`
        more choices the search has to decide: 16 times the choices may cost 32 times the lines
        (linear: 16; a pass over the variables for every decision: 117, and 256 in the limit)."""
        small, large = CHOICE_SIZES
        counts = []
        for frame in (small, large):
            source = choices_source(frame)
            log = trimmed_log(source)
            self.assertNotRegex(log, r"\(declare-fun [cd]\d+ ", "Z3's refutation uses the frame: pin another input")
            result = normalized(source, log, CHOICE_GROWTH * counts[0] if counts else None)
            if result["over"]:
                self.fail(
                    "the normalizer executed %d lines on a mode step among %d choices and more than %d among %d "
                    "(stopped there): over %d times the lines for %d times the choices. A case search that "
                    "looks for the next decision among all its variables does that (the search before "
                    "iteration 175): reaching a full assignment costs the product of its decisions and its "
                    "variables."
                    % (counts[0], small, CHOICE_GROWTH * counts[0], large, CHOICE_GROWTH, large // small))
            self.certified(result, "the mode step among %d choices" % frame)
            counts.append(result["lines"])

    def test_a_search_looks_up_its_variables_in_proportion_to_its_decisions(self):
        """`cdcl` by itself on `frame` choices and a target that follows from four more clauses:
        the search decides every choice before it gets to them. 8 times the choices may cost 16
        times the lookups by variable (linear: 8; every variable looked up for every decision:
        58). A target that does not follow is not derived."""
        z3cert, _ = checker_modules()
        clauses, target = choice_clauses(5, implied=False)
        steps = Steps(clauses)
        self.assertIsNone(z3cert.cdcl(steps, target, list(steps.clauses), 2000), "derived a clause that does not follow")
        self.assertEqual(steps.out, [])
        counts = []
        for frame in SEARCH_SIZES:
            clauses, target = choice_clauses(frame, implied=True)
            steps = Steps(clauses)
            Literal.lookups = 0
            derived = z3cert.cdcl(steps, target, list(steps.clauses), 2000)
            counts.append(Literal.lookups)
            self.assertIsNotNone(derived, "the search does not derive the target among %d choices" % frame)
            self.assertEqual(steps.out[-1][:3], ("r", derived, [int(l) for l in target]))
        self.assertLessEqual(
            counts[1], SEARCH_GROWTH * counts[0],
            "the search made %d lookups by variable among %d choices and %d among %d: over %d times the lookups "
            "for %d times the choices, as when it went over every variable for every decision."
            % (counts[0], SEARCH_SIZES[0], counts[1], SEARCH_SIZES[1], SEARCH_GROWTH,
               SEARCH_SIZES[1] // SEARCH_SIZES[0]))

    def test_wide_clause_propagation_does_not_rescan_false_prefixes(self):
        z3cert, _ = checker_modules()
        counts = []
        for width in (64, 512):
            result, lookups, certificate = wide_clause_search(z3cert, width)
            self.assertIsNotNone(result, f"no refutation at width {width}")
            derived, failed, obligations, summary = z3check(certificate)
            self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
            counts.append(lookups)

        # The base does 4,546 and 150,818 lookups. Allow twice linear growth.
        self.assertLessEqual(counts[1], 16 * counts[0],
                             f"CDCL made {counts[0]:,} literal lookups at width 64 and "
                             f"{counts[1]:,} at width 512; a growing false prefix is rescanned")

    @lean_test_support.slow("normalizes a benchmark with every line counted: 18 s under the bound, 45 s up to it")
    def test_a_benchmark_of_long_case_searches_normalizes_within_its_lines(self):
        """QF_LRA tta_startup/simple_startup_15nodes: the normalizer stays under 400 million lines
        (1,711 million and 34.5 s uncounted before iteration 175, 124 million and 4.6 s since),
        leaves no more input clauses as obligations than the one it left then, and z3check checks
        every step of its certificate."""
        source = BENCHMARK.read_text(encoding="utf-8")
        result = normalized(source, trimmed_log(source), BENCHMARK_LINES)
        if result["over"]:
            self.fail(
                "the normalizer executed more than %d lines on %s (stopped there; 1,710,647,284 on 2026-12-19, "
                "when its 6 case searches took 97,494 decisions, each a pass over the 12,730 variables of its "
                "search)" % (BENCHMARK_LINES, BENCHMARK.name))
        stats = result["stats"]
        self.assertTrue(result["done"] and not stats.get("x"), "the normalizer does not justify the file: %s" % stats)
        self.assertLessEqual(stats.get("o", 0), BENCHMARK_OBLIGATIONS,
                             "more input clauses are left as obligations than before: %s" % stats)
        derived, failed, obligations, summary = z3check(result["certificate"])
        self.assertTrue(derived and failed == 0 and obligations == stats.get("o", 0), summary)


def follows_by_propagation(clauses, lits, hint):
    """The check of an `r` step (as lean/checker/refcheck.py makes it): under the complement of
    `lits`, each clause of the hint in turn is unit, and the last one is false."""
    value = {}
    for l in lits:
        value[-l], value[l] = True, False
    for number in hint:
        clause = clauses[number]
        if any(value.get(l) is True for l in clause):
            return False
        unassigned = [l for l in clause if value.get(l) is None]
        if not unassigned:
            return True
        if len(unassigned) != 1:
            return False
        value[unassigned[0]], value[-unassigned[0]] = True, False
    return False


def pigeonhole_clauses(holes):
    """`holes` + 1 pigeons, each in one of `holes` holes and no two in the same hole, over the
    variables 1 .. holes * (holes + 1): unsatisfiable, with no short refutation by resolution, so a
    search over them takes many conflicts whatever it decides first."""
    def at(pigeon, hole):
        return pigeon * holes + hole + 1
    clauses = [[at(pigeon, hole) for hole in range(holes)] for pigeon in range(holes + 1)]
    clauses += [[-at(first, hole), -at(second, hole)] for hole in range(holes)
                for first in range(holes + 1) for second in range(first + 1, holes + 1)]
    return clauses


class HeapLengths:
    """A stand-in for the `heapq` of z3cert.py: the functions of `heapq`, with the pushes counted,
    the largest heap a push left recorded, and the pops counted that did not find the smallest
    entry first (a list that is not a heap, as after a rebuild that does not order it)."""

    def __init__(self):
        self.pushes = self.largest = self.unordered = 0

    def heappush(self, heap, entry):
        heapq.heappush(heap, entry)
        self.pushes += 1
        self.largest = max(self.largest, len(heap))

    def heappop(self, heap):
        self.unordered += heap[0] != min(heap)
        return heapq.heappop(heap)

    def __getattr__(self, name):
        return getattr(heapq, name)


class CaseSearchResultTests(unittest.TestCase):
    """`cdcl` by itself on clauses written here. Since iteration 175 it takes its next decision
    from a heap of the unassigned variables, kept up to date where a backjump unassigns them."""

    def checked_steps(self, steps, target, derived, what, theory=()):
        """Check theory steps against the supplied lemmas. Every other step is an `r` step
        that carries the target, names earlier clauses only and follows by unit propagation
        along its hint; if the target was derived, the last step is the target."""
        for kind, number, lits, extra in steps.out:
            if kind == "th":
                self.assertIn(frozenset(lits), theory, (what, number))
                continue
            self.assertEqual(kind, "r")
            self.assertTrue(set(target) <= set(lits), (what, number))
            hint = [int(x) for x in extra.split(";")[1].split()]
            self.assertTrue(all(h < number for h in hint), (what, number))
            self.assertTrue(follows_by_propagation(steps.clauses, lits, hint), (what, number, lits, hint))
        if derived is not None:
            self.assertEqual(steps.out[-1][:3], ("r", derived, target))

    def test_inserted_clauses_propagate_after_backjump(self):
        z3cert, _ = checker_modules()

        class TheorySteps(Steps):
            def __init__(self, clauses, lemmas):
                super().__init__(clauses)
                self.lemmas = list(map(frozenset, lemmas))
                self.k = self
                self.kn = {l: ("le", l) for c in clauses for v in c for l in (v, -v)}

            def lit_key(self, lit):
                return lit

            def theory(self, lemma):
                return self.emit("th", lemma)

            def arithmetic_conflict(self, plain, diseqs):
                # Model a theory oracle with a fixed set of valid lemmas, reported
                # in assignment order, as in a real Farkas conflict.
                false = {-l for l, _ in plain}
                for lemma in self.lemmas:
                    if lemma <= false:
                        return [l for l, _ in plain if -l in lemma]
                return None

        cases = [
            ("learned", [[3, 1, -4], [4, -1, 3], [-3, 5, -4], [-3, -2], [-5, -1, -4]],
             [[3, 4, 1, 2], [3, 5, 2], [2, 4], [-5, 1], [1, -2], [-2, 5, 3]]),
            ("theory", [[2, 5, -4], [2, -4, -5], [-1, -3, -2], [5, 3, 2], [4, -3], [-2, -4, -3]],
             [[3, 1, 4], [1, 3, 5, -4], [-1, 2], [-1, 3, 5], [-5, 3, -2]]),
        ]
        for kind, clauses, lemmas in cases:
            with self.subTest(watches=kind):
                steps = TheorySteps(clauses, lemmas)
                # Watching the first two literals on insertion misses a unit and
                # needs a seventh non-root conflict in the corresponding case.
                with mock.patch.object(z3cert, "arithmetic_conflict", steps.arithmetic_conflict):
                    derived = z3cert.cdcl(steps, [], list(steps.clauses), conflict_limit=6, theory_limit=10)
                self.assertIsNotNone(derived, "missed refutation within the conflict budget")
                self.checked_steps(steps, [], derived, kind, steps.lemmas)

    def test_random_clauses_give_the_target_exactly_when_it_follows_by_steps_that_check(self):
        """Seeded random clause sets of three literals around the satisfiability threshold, with
        a target of up to two literals: the search derives the target exactly when Z3 finds the
        clauses and the target's complement unsatisfiable, every step it emits follows by unit
        propagation along its hint, and its last step is the target. A search that does not
        derive the target emits only clauses that carry it."""
        import random
        import z3
        z3cert, _ = checker_modules()
        context = z3.Context()
        rng = random.Random(175)
        derived_count = searched = longest = 0
        for sample in range(240):
            count = rng.choice((8, 16, 30, 50))
            variables = sorted(rng.sample(range(1, 4 * count), count))
            clauses = [[v if rng.random() < 0.5 else -v for v in rng.sample(variables, 3)]
                       for _ in range(int(count * rng.choice((3.0, 4.0, 4.4, 5.0, 6.0))))]
            target = [v if rng.random() < 0.5 else -v
                      for v in rng.sample(variables + [4 * count], rng.choice((0, 1, 2)))]
            steps = Steps(clauses)
            given = len(steps.clauses)
            derived = z3cert.cdcl(steps, list(target), list(steps.clauses), 100000)
            atom = lambda l: z3.Bool("p%d" % abs(l), context) if l > 0 else z3.Not(z3.Bool("p%d" % abs(l), context))
            solver = z3.Solver(ctx=context)
            solver.add([z3.Or([atom(l) for l in clause]) for clause in clauses] + [atom(-l) for l in target])
            self.assertEqual(derived is not None, solver.check() == z3.unsat, (sample, clauses, target))
            self.checked_steps(steps, target, derived, sample)
            derived_count += derived is not None
            searched += len(steps.out) > 5
            longest = max(longest, len(steps.out))
            self.assertEqual(len(steps.clauses), given + len(steps.out))
        # The samples are of both kinds, and many take a search of several conflicts. The bounds
        # do not hang on this seed (120, 120, 99 and 103): with the same generator under the
        # seeds 0 to 299 the four numbers were at least 105, 90, 82 and 51. A search that is long
        # for certain is the pigeonhole test's.
        self.assertGreater(derived_count, 60)
        self.assertGreater(240 - derived_count, 60)
        self.assertGreater(searched, 40)
        self.assertGreater(longest, 25)

    def test_a_long_search_checks_and_its_heap_stays_within_a_multiple_of_the_variables(self):
        """Seven pigeons in six holes (42 variables, 133 clauses) and the empty target: a search
        of hundreds of conflicts whatever the sample (712 on 2026-12-19). It derives the empty
        clause by steps that check, and the heap it takes its decisions from never holds more
        than 10 times the variables, although more than 50 times the variables are pushed: 7,400
        pushes and a largest heap of 249 entries. Stale entries used to stay until they were
        popped, and the heap grew with the conflicts: 5,735 entries here, and 82,874 for 200
        variables after 5,000 conflicts."""
        z3cert, _ = checker_modules()
        holes = 6
        variables = holes * (holes + 1)
        steps = Steps(pigeonhole_clauses(holes))
        lengths = HeapLengths()
        with mock.patch.object(z3cert, "heapq", lengths):
            derived = z3cert.cdcl(steps, [], list(steps.clauses), 100000)
        self.assertIsNotNone(derived, "the search does not refute %d pigeons in %d holes" % (holes + 1, holes))
        self.checked_steps(steps, [], derived, "pigeonhole")
        self.assertGreater(len(steps.out), 100, "the search is not a long one any more: take more holes")
        self.assertGreater(
            lengths.pushes, 50 * variables,
            "%d entries pushed for %d variables: the search does not take its decisions through `heapq` as it "
            "did, or it pushes too few entries here for the bound below to say anything; measure its queue "
            "another way" % (lengths.pushes, variables))
        self.assertLessEqual(
            lengths.largest, 10 * variables,
            "the heap of decisions held %d entries for %d variables (%d pushed): entries that are not current "
            "any more stay in it, so it grows with the conflicts of a search, not with its variables"
            % (lengths.largest, variables, lengths.pushes))
        self.assertEqual(lengths.unordered, 0, "a decision was popped from a list that is not ordered as a heap")


if __name__ == "__main__":
    unittest.main()
