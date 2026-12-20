"""The verified checker z3check on the input clauses of one wide conjunction.

A benchmark that asserts one conjunction of many clauses (QF_IDL parity: one `and` of 115,040
operands in 10.700.graph, 36,440 in 13.400.graph; PO4-10-PO4: one chain of 41,822 binary
conjunctions) gives the verified route a certificate whose input-clause steps
`a ID ASSERTION LIT...` all name that one assertion. The
checker justifies such a step by `implies` (lean/Z3Checker/Keys.lean; `Keys.implies` in
lean/checker/refcheck.py, the reference it mirrors): it walks the members of the conjunction
in order, nested conjunctions included, until one implies the clause, and records every member
it passes in a table made for that step. A step costs the position of its conjunct, so the
steps of a certificate cost the product of their number and the width of the conjunction. On
2026-12-17 z3check spent 29.2 of its 29.5 s on parity 10.700.graph in its 6,175 `a` steps
(4.7 ms a step; its 18,429 tautology steps took under 0.3 s together), 6.5 of 6.6 s on
13.400.graph, 2.6 of 3.4 s on PO4-10-PO4.

The family here is the reduced form: an implication chain over Boolean variables, asserted as
one conjunction of n + 4 binary clauses, each needed by the refutation (`chain_source` is the
SMT-LIB input; Z3's clause log of it assumes every conjunct). The certificates are written
directly, in the forms the normalizer lean/checker/z3cert.py gives such inputs:

- own literals: the step lists the clause's literals, `a ID 0 -13 10` (what the normalizer
  writes for the chain, and for 2,822 of the 2,843 `a` steps of PO4-10-PO4);
- node literal: the step is the literal of the conjunct's node, `a ID 0 99762`, with the
  tautology that opens it (how the normalizer assumes the conjuncts near a clause Z3
  simplified: 4,699 of the 4,856 `a` steps of parity 13.400.graph);
- nested conjunctions: the assertion is a chain of binary conjunctions, as PO4-10-PO4 writes
  it. The checker's keys splice a nested conjunction into its parent up to 256 members, so
  such an assertion is a conjunction within a conjunction every 256 clauses.

What the tests assert is growth, not time: a certificate with 8 times the steps may cost
z3check at most 32 times the processor time (quadratic: 64 times), and the reference checker
at most 8 times the Python calls for 4 times the steps (quadratic: 16 times). A conjunct must
still be found in the assertion the step names: a clause that is no conjunct, or a conjunct of
another assertion, is rejected (`test_clauses_outside_the_conjunction_are_rejected`).

Keys are shared, and what finds a conjunct must not unfold them: `shared_certificate` (a
conjunction that holds the one below twice, level upon level) and `rooted_certificate` (many
assertions over one conjunction) are small certificates on which an index of the conjuncts
with an entry per way to a conjunct, or per assertion that holds it, takes gigabytes. There
the tests bound z3check's peak memory and the reference checker's allocations.
"""

import os
import signal
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path

import lean_arena


def chain_clauses(n):
    """The n + 4 binary clauses of the chain, as pairs of literal names: x0 holds (two clauses
    over y), x_i implies x_(i+1) for i < n, and x_n is refuted (two clauses over y)."""
    clauses = [("x0", "y"), ("x0", "-y")]
    clauses += [("-x%d" % i, "x%d" % (i + 1)) for i in range(n)]
    clauses += [("-x%d" % n, "y"), ("-x%d" % n, "-y")]
    return clauses


def chain_source(n, nested=False):
    """The SMT-LIB input of the family: one assertion, the conjunction of the chain's clauses
    (nested: as a chain of binary conjunctions)."""
    def term(literal):
        return "(not %s)" % literal[1:] if literal.startswith("-") else literal
    lines = ["(set-logic QF_UF)", "(declare-const y Bool)"]
    lines += ["(declare-const x%d Bool)" % i for i in range(n + 1)]
    conjuncts = ["(or %s %s)" % (term(a), term(b)) for a, b in chain_clauses(n)]
    if nested:
        formula = conjuncts[0]
        for conjunct in conjuncts[1:]:
            formula = "(and %s\n  %s)" % (formula, conjunct)
        lines.append("(assert %s)" % formula)
    else:
        lines.append("(assert (and\n  %s))" % "\n  ".join(conjuncts))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def chain_certificate(n, units=False, nested=False, assertion_of=None, conjuncts=None):
    """A `z3cert 1` certificate of the chain of n implications, as lean/checker/z3cert.py lays one
    out: the graph, the assertion, an input-clause step per conjunct, then unit propagation (x0,
    then the empty clause along the chain).

    units: each input-clause step is the literal of the conjunct's node, `a ID 0 NODE+1`, followed
    by the tautology `t ID -(NODE+1) LIT LIT`; otherwise it is the conjunct's two literals.
    nested: the conjunction is a chain of binary ones, (and (and (and c0 c1) c2) c3) ..., not one
    node over all the clauses.
    conjuncts: the positions (in `chain_clauses`) of the clauses the asserted conjunction holds;
    the steps still claim every clause. assertion_of: the assertion a clause is a conjunct of,
    by position, for a certificate with several asserted conjunctions; the steps name assertion
    0 for every clause."""
    node = {"y": 0}
    lines = ["z3cert 1", "n 0 bv y", "n 1 ! 0"]
    for i in range(n + 1):
        node["x%d" % i] = 2 + 2 * i
        lines += ["n %d bv x%d" % (2 + 2 * i, i), "n %d ! %d" % (3 + 2 * i, 2 + 2 * i)]

    def operand(literal):  # the node of a literal: a variable, or the negation after it
        return node[literal[1:]] + 1 if literal.startswith("-") else node[literal]

    def signed(literal):   # the literal as the steps write it: node + 1, negative when negated
        return -(node[literal[1:]] + 1) if literal.startswith("-") else node[literal] + 1

    clauses = chain_clauses(n)
    count = 4 + 2 * n
    disjunctions = []
    for a, b in clauses:
        lines.append("n %d | %d %d" % (count, operand(a), operand(b)))
        disjunctions.append(count)
        count += 1
    groups = {}
    for position, disjunction in enumerate(disjunctions):
        if conjuncts is None or position in conjuncts:
            groups.setdefault(0 if assertion_of is None else assertion_of(position), []).append(disjunction)
    roots = []
    for group in sorted(groups):
        members = groups[group]
        if nested:
            root = members[0]
            for member in members[1:]:
                lines.append("n %d & %d %d" % (count, root, member))
                root = count
                count += 1
        else:
            lines.append("n %d & %s" % (count, " ".join(map(str, members))))
            root = count
            count += 1
        roots.append(root)
    lines += ["A %d" % root for root in roots]

    steps = []           # the ids of the steps that give each clause, in chain order

    def emit(kind, body):
        lines.append("%s %d %s" % (kind, emit.next, body))
        emit.next += 1
        return emit.next - 1
    emit.next = 0

    for (a, b), disjunction in zip(clauses, disjunctions):
        if units:
            unit = emit("a", "0 %d" % (disjunction + 1))
            steps.append([unit, emit("t", "%d %d %d" % (-(disjunction + 1), signed(a), signed(b)))])
        else:
            steps.append([emit("a", "0 %d %d" % (signed(a), signed(b)))])
    first = emit("r", "%d ; %s" % (signed("x0"), " ".join(str(s) for pair in steps[:2] for s in pair)))
    emit("r", " ; %s" % " ".join(map(str, [first] + [s for pair in steps[2:] for s in pair])))
    return "\n".join(lines) + "\n"


def guarded_certificate(n, in_conjunction=True, in_steps=True):
    """The chain of n implications with one more literal, a Bool variable g, in every clause, and a
    second assertion (not g): the conjuncts of the one conjunction all share a member, as the
    clauses of a guarded formula do. The layout is `chain_certificate`'s, own literals: a step
    per conjunct, `a ID 0 G LIT LIT`, after the step of (not g), then unit propagation.

    in_conjunction: the conjuncts hold g (otherwise the steps' clauses are the conjuncts weakened
    by g). in_steps: the steps' clauses hold g (otherwise they claim the conjuncts without it)."""
    node = {"y": 0}
    lines = ["z3cert 1", "n 0 bv y", "n 1 ! 0"]
    for i in range(n + 1):
        node["x%d" % i] = 2 + 2 * i
        lines += ["n %d bv x%d" % (2 + 2 * i, i), "n %d ! %d" % (3 + 2 * i, 2 + 2 * i)]
    guard = 4 + 2 * n
    lines += ["n %d bv g" % guard, "n %d ! %d" % (guard + 1, guard)]

    def operand(literal):
        return node[literal[1:]] + 1 if literal.startswith("-") else node[literal]

    def signed(literal):
        return -(node[literal[1:]] + 1) if literal.startswith("-") else node[literal] + 1

    clauses = chain_clauses(n)
    count = guard + 2
    for a, b in clauses:
        lines.append("n %d | %s%d %d" % (count, "%d " % guard if in_conjunction else "", operand(a), operand(b)))
        count += 1
    lines += ["n %d & %s" % (count, " ".join(map(str, range(guard + 2, count)))), "A %d" % count, "A %d" % (guard + 1)]
    lines.append("a 0 1 %d" % -(guard + 1))
    steps = []
    for a, b in clauses:
        steps.append(len(steps) + 1)
        lines.append("a %d 0 %s%d %d" % (steps[-1], "%d " % (guard + 1) if in_steps else "", signed(a), signed(b)))
    first = len(steps) + 1
    lines.append("r %d %d ; 0 %s" % (first, signed("x0"), " ".join(map(str, steps[:2]))))
    lines.append("r %d  ; 0 %s" % (first + 1, " ".join(map(str, [first] + steps[2:]))))
    return "\n".join(lines) + "\n"


def shared_certificate(levels, twice=True):
    """Conjunctions that share a conjunction: C_0 is the conjunction of 257 variables, and C_i
    holds C_(i-1) twice, directly (twice: `and C C w...`) or under two conjunctions
    (`and (and C p...) (and C q...) r...`, what an SMT-LIB input with a `let` gives through the
    route), each of 257 members, so that none is spliced into its parent. C_levels is asserted,
    and (not v0). The keys are a graph of `levels` + 1 (or 3 * `levels` + 1) conjunctions; the
    ways from the assertion down to C_0 are 2 ^ levels."""
    width = SHARED_WIDTH
    lines, count = ["z3cert 1"], [0]

    def node(body):
        lines.append("n %d %s" % (count[0], body))
        count[0] += 1
        return count[0] - 1

    def variables(prefix, number):
        return " ".join(str(node("bv %s_%d" % (prefix, i))) for i in range(number))

    first = node("bv v_0")
    not_first = node("! %d" % first)
    conjunction = node("& %d %s" % (first, variables("u", width - 1)))
    for level in range(1, levels + 1):
        if twice:
            conjunction = node("& %d %d %s" % (conjunction, conjunction, variables("w%d" % level, width - 2)))
        else:
            left = node("& %d %s" % (conjunction, variables("p%d" % level, width - 1)))
            right = node("& %d %s" % (conjunction, variables("q%d" % level, width - 1)))
            conjunction = node("& %d %d %s" % (left, right, variables("r%d" % level, width - 2)))
    lines += ["A %d" % conjunction, "A %d" % not_first]
    lines += ["a 0 0 %d" % (first + 1), "a 1 1 %d" % -(first + 1), "r 2  ; 0 1"]
    return "\n".join(lines) + "\n"


def rooted_certificate(n, every=False):
    """n assertions (and C a_i) over one conjunction C of n variables, and (not v0): the
    asserted conjunctions are n, and each holds all of C (n above 256: a smaller C is spliced
    into each assertion). One input clause, v0 from the first assertion; every: v0 from each
    assertion in turn."""
    lines, count = ["z3cert 1"], [0]

    def node(body):
        lines.append("n %d %s" % (count[0], body))
        count[0] += 1
        return count[0] - 1

    first = node("bv v_0")
    not_first = node("! %d" % first)
    shared = node("& %d %s" % (first, " ".join(str(node("bv v_%d" % i)) for i in range(1, n))))
    roots = [node("& %d %d" % (shared, node("bv a_%d" % i))) for i in range(n)]
    lines += ["A %d" % root for root in roots] + ["A %d" % not_first]
    steps = n if every else 1
    lines += ["a %d %d %d" % (i, i, first + 1) for i in range(steps)]
    lines += ["a %d %d %d" % (steps, n, -(first + 1)), "r %d  ; 0 %d" % (steps + 1, steps)]
    return "\n".join(lines) + "\n"


def under_a_shared_parent(certificate):
    """The certificate with its one asserted conjunction C replaced by `and C C w...` (257
    members, so C stays a key of its own): every conjunct is reached by two ways."""
    lines = certificate.splitlines()
    position = [i for i, line in enumerate(lines) if line.startswith("A ")]
    assert len(position) == 1, position
    position = position[0]
    root = int(lines[position].split()[1])
    count = sum(line.startswith("n ") for line in lines)
    added = ["n %d bv w_%d" % (count + i, i) for i in range(SHARED_WIDTH - 2)]
    parent = count + SHARED_WIDTH - 2
    added.append("n %d & %d %d %s" % (parent, root, root, " ".join(str(count + i) for i in range(SHARED_WIDTH - 2))))
    return "\n".join(lines[:position] + added + ["A %d" % parent] + lines[position + 1:]) + "\n"


def z3check_usage(test, certificate, limit=120):
    """Run z3check on a certificate: (accepted, summary line, processor seconds, peak resident
    bytes), the last two from the resource usage of that one process."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.cert"
        path.write_text(certificate, encoding="utf-8")
        process = subprocess.Popen([str(lean_arena.Z3CHECK), str(path)], stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, start_new_session=True)

        def kill():
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        timer = threading.Timer(limit, kill)
        timer.start()
        try:
            output = process.stdout.read()
            _, status, usage = os.wait4(process.pid, 0)
        finally:
            timer.cancel()
        process.stdout.close()
        process.returncode = os.waitstatus_to_exitcode(status)
    if process.returncode == -signal.SIGKILL:
        test.fail("z3check did not finish within %d s on a certificate of %d lines" % (limit, certificate.count("\n")))
    lines = output.strip().splitlines()
    summary = lines[0] if lines else ""
    accepted = process.returncode == 0 and summary.startswith("empty clause derived") \
        and " failed 0," in summary and summary.endswith("obligations 0")
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)  # bytes on macOS, kilobytes on Linux
    return accepted, summary, usage.ru_utime + usage.ru_stime, peak


def z3check(test, certificate, limit=300):
    """Run z3check on a certificate: (accepted, summary line, processor seconds). Accepted
    means that it derived the empty clause with no failed step and no obligation."""
    import resource
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.cert"
        path.write_text(certificate, encoding="utf-8")
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        process = subprocess.Popen([str(lean_arena.Z3CHECK), str(path)], stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=True, start_new_session=True)
        try:
            stdout, stderr = process.communicate(timeout=limit)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            test.fail("z3check did not finish within %d s on a certificate of %d lines"
                      % (limit, certificate.count("\n")))
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
    lines = stdout.strip().splitlines()
    summary = lines[0] if lines else stderr.strip()[:300]
    accepted = process.returncode == 0 and summary.startswith("empty clause derived") \
        and " failed 0," in summary and summary.endswith("obligations 0")
    return accepted, summary, (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)


def reference_memory(certificate):
    """Run the reference checker on a certificate: (accepted, the peak of the memory Python
    allocated for it in bytes, by tracemalloc)."""
    import tracemalloc
    if str(lean_arena.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_arena.CHECKER_DIR))
    import refcheck
    tracemalloc.start()
    try:
        empty, stats = refcheck.check(certificate)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    return empty and all(ok for _, ok in stats), peak


def reference(certificate):
    """Run the reference checker lean/checker/refcheck.py on a certificate: (accepted, step
    counts, number of Python-level calls it made). The count does not depend on the machine."""
    if str(lean_arena.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_arena.CHECKER_DIR))
    import refcheck
    calls = [0]

    def count(frame, event, argument):
        if event == "call":
            calls[0] += 1

    previous = sys.getprofile()
    sys.setprofile(count)
    try:
        empty, stats = refcheck.check(certificate)
    finally:
        sys.setprofile(previous)
    accepted = empty and all(ok for _, ok in stats)
    return accepted, stats, calls[0]


# The forms of the family: how the conjunction is built and how a step names its conjunct.
FORMS = {
    "own literals": dict(),
    "node literal": dict(units=True),
    "nested conjunctions": dict(nested=True),
}

# The chain lengths z3check is timed at, in pairs with 8 times the steps. Measured 2026-12-17
# (Apple M-series, processor seconds of z3check; own literals / node literal / nested):
#   2,000: 0.17 / 0.17 / 0.19 s     16,000: 10.4 / 10.6 / 10.6 s     (60, 62 and 57 times)
# The second pair, 16,000 -> 128,000, is not reached today (the first fails); quadratic growth
# would put its larger run near 11 minutes. A scratch checker that looks the conjunct up in an
# index of the assertion's conjuncts takes 0.01 / 0.07 / 0.56 s at 2,000 / 16,000 / 128,000
# with the clause's own literals (6 and 8.4 times: reading the file), 0.013 / 0.085 / 0.74 s
# with the node literal, and 0.015 / 0.12 / 1.65 s on nested conjunctions (7.8 and 14.4 times:
# it follows a path of one position per nesting level, 500 levels at 128,000). The second
# pair is there for a walk made cheaper but not removed: at 128,000 conjuncts even one
# comparison per member passed is 8 * 10^9 of them.
CHECKER_SIZES = ((2000, 16000), (16000, 128000))
# 8 times the steps may take 32 times the processor time (linear: 8; quadratic: 64).
CHECKER_GROWTH = 32
# Times below this are start-up and timer resolution: they count as this much.
CHECKER_FLOOR = 0.05

# The chain lengths the reference checker's calls are counted at (4 times the steps), and the
# growth allowed. Measured 2026-12-17, calls at 500 -> 2,000: own literals 656,967 ->
# 10,127,217 (15.4 times), node literal 665,535 -> 10,161,285 (15.3 times), nested 726,018 ->
# 10,437,954 (14.4 times); linear is 4 (a scratch index: 22,187 -> 88,187 calls).
REFERENCE_SIZES = (500, 2000)
REFERENCE_GROWTH = 8

# Shared conjunctions (`shared_certificate`, `rooted_certificate`). The members of each: above
# the 256 up to which the keys splice a nested conjunction into its parent.
SHARED_WIDTH = 257
# The levels of sharing the checkers are measured at, by form: twice the levels is twice the
# certificate (about 5.8 kB a level with the conjunction twice in its parent, 17 kB under two
# conjunctions) and 2 ^ levels times the ways down to the innermost conjunction.
SHARED_LEVELS = {True: (7, 14), False: (6, 12)}
# The assertions over one shared conjunction, and its width: 4 times both is 4 times the
# certificate and 16 times the pairs of an assertion and a conjunct.
ROOTED_SIZES = (500, 2000)
# A certificate 2 (4) times as large may take z3check 4 times the peak resident memory; a peak
# under the floor counts as the floor (an empty certificate takes 5 MB). The reference
# checker's allocations (tracemalloc) may grow 4 times for twice the certificate.
PEAK_GROWTH = 4
PEAK_FLOOR = 64 * 2**20
# The same for the reference checker with a step of every assertion: 4 times the assertions and
# the width is 4 times the certificate (allowed: 8 times the allocations) and 16 times the pairs.
REFERENCE_ROOTED_SIZES = (300, 1200)
REFERENCE_ROOTED_GROWTH = 8


class WideConjunctionCheckerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()

    def seconds(self, n, form):
        accepted, summary, seconds = z3check(self, chain_certificate(n, **FORMS[form]))
        self.assertTrue(accepted, "z3check does not accept the chain of %d implications (%s): %s" % (n, form, summary))
        return seconds

    def grows_with_the_steps(self, form):
        for small, large in CHECKER_SIZES:
            base = self.seconds(small, form)
            allowed = CHECKER_GROWTH * max(base, CHECKER_FLOOR)
            took = self.seconds(large, form)
            self.assertLessEqual(
                took, allowed,
                "z3check took %.2f s of processor time on the %d input clauses of one asserted conjunction (%s) "
                "and %.2f s on %d: %.0f times the time for %d times the steps (allowed: %d times). Each step "
                "walks the conjunction up to its conjunct."
                % (took, large + 4, form, base, small + 4, took / max(base, 1e-9), large // small, CHECKER_GROWTH))

    def test_checker_time_grows_with_the_input_clauses_not_their_square(self):
        """Input-clause steps that list the conjunct's literals; one conjunction over all clauses."""
        self.grows_with_the_steps("own literals")

    def test_checker_time_grows_with_the_conjunct_units_not_their_square(self):
        """Input-clause steps that are the literal of the conjunct's node."""
        self.grows_with_the_steps("node literal")

    def test_checker_time_grows_with_the_clauses_of_nested_conjunctions_not_their_square(self):
        """The conjunction as a chain of binary ones, as PO4-10-PO4 asserts it."""
        self.grows_with_the_steps("nested conjunctions")

    def test_reference_checker_calls_grow_with_the_input_clauses_not_their_square(self):
        small, large = REFERENCE_SIZES
        for form, arguments in FORMS.items():
            with self.subTest(form=form):
                counts = []
                for n in (small, large):
                    accepted, stats, calls = reference(chain_certificate(n, **arguments))
                    self.assertTrue(accepted, "refcheck does not accept the chain of %d implications: %s" % (n, stats))
                    counts.append(calls)
                self.assertLessEqual(
                    counts[1], REFERENCE_GROWTH * counts[0],
                    "refcheck.check made %d calls on the %d input clauses of one asserted conjunction and %d on "
                    "%d: %.1f times the calls for %d times the steps (allowed: %d times)"
                    % (counts[1], large + 4, counts[0], small + 4, counts[1] / counts[0], large // small,
                       REFERENCE_GROWTH))

    def test_clauses_outside_the_conjunction_are_rejected(self):
        """What must stay true however a conjunct is found: the clause of an input-clause step is
        implied by the assertion the step names."""
        n = 600  # nested conjunctions of this many clauses are keys within keys (above 256 members)
        middle = n // 2
        cases = {
            # the conjunction lacks one clause of the chain; its step claims it
            "a clause that is no conjunct": dict(conjuncts=set(range(n + 4)) - {middle}),
            # two asserted conjunctions; every step names the first
            "a conjunct of another assertion": dict(assertion_of=lambda position: 0 if position < middle else 1),
        }
        for form, arguments in FORMS.items():
            with self.subTest(form=form, case="the whole chain"):
                accepted, summary, _ = z3check(self, chain_certificate(n, **arguments))
                self.assertTrue(accepted, summary)
                self.assertTrue(reference(chain_certificate(n, **arguments))[0])
            for name, change in cases.items():
                with self.subTest(form=form, case=name):
                    certificate = chain_certificate(n, **arguments, **change)
                    accepted, summary, _ = z3check(self, certificate)
                    self.assertFalse(accepted, "z3check accepted %s: %s" % (name, summary))
                    self.assertNotIn(" failed 0,", summary)
                    accepted, stats, _ = reference(certificate)
                    self.assertFalse(accepted, "refcheck accepted %s: %s" % (name, stats))

    def test_checker_time_grows_with_the_clauses_that_share_a_literal_not_their_square(self):
        """The conjuncts all hold one literal (a guard). An index of the conjuncts by one member
        each, the first, would give every step all of them to try; z3check enters a disjunction
        under each member and tries the key with the fewest conjuncts first. Measured 2026-12-17,
        processor seconds at 2,000 / 16,000 / 128,000 clauses: 0.012 / 0.077 / 0.69 s; without an
        index 0.22 s and 13.0 s at 2,000 and 16,000 (60 times), with an index by the first member
        0.26 s and 15.6 s."""
        for small, large in CHECKER_SIZES:
            times = []
            for n in (small, large):
                accepted, summary, seconds = z3check(self, guarded_certificate(n))
                self.assertTrue(accepted, "z3check does not accept the guarded chain of %d implications: %s" % (n, summary))
                times.append(seconds)
            self.assertLessEqual(
                times[1], CHECKER_GROWTH * max(times[0], CHECKER_FLOOR),
                "z3check took %.2f s of processor time on %d input clauses that share a literal and %.2f s on "
                "%d (allowed: %d times)" % (times[1], large + 4, times[0], small + 4, CHECKER_GROWTH))

    def test_reference_checker_calls_grow_with_the_clauses_that_share_a_literal_not_their_square(self):
        """Measured 2026-12-17: 28,761 calls at 500 clauses and 114,261 at 2,000 (4.0 times); without
        an index 915,037 and 14,159,287 (15.5 times)."""
        small, large = REFERENCE_SIZES
        counts = []
        for n in (small, large):
            accepted, stats, calls = reference(guarded_certificate(n))
            self.assertTrue(accepted, "refcheck does not accept the guarded chain of %d implications: %s" % (n, stats))
            counts.append(calls)
        self.assertLessEqual(
            counts[1], REFERENCE_GROWTH * counts[0],
            "refcheck.check made %d calls on %d input clauses that share a literal and %d on %d (allowed: %d times)"
            % (counts[1], large + 4, counts[0], small + 4, REFERENCE_GROWTH))

    def test_a_conjunct_found_by_one_literal_must_imply_the_clause(self):
        """A conjunct is looked up by any one of the clause's literals; it justifies the step only
        if the clause holds all of its literals. A clause weakened by a literal is still accepted;
        a clause that lacks a literal of its conjunct is not, though the lookup finds the conjunct."""
        n = 300
        for name, arguments, expected in (
                ("the conjuncts", dict(), True),
                ("the conjuncts weakened by a literal", dict(in_conjunction=False), True),
                ("the conjuncts without one of their literals", dict(in_steps=False), False)):
            with self.subTest(clauses=name):
                certificate = guarded_certificate(n, **arguments)
                accepted, summary, _ = z3check(self, certificate)
                self.assertEqual(accepted, expected, summary)
                self.assertEqual(reference(certificate)[0], expected)
                if not expected:
                    # every step of the conjunction fails, and nothing else: the step of (not g)
                    # and the two propagations over the clauses of the failed steps are checked
                    self.assertIn("steps checked 1, failed %d," % (n + 6), summary)

    def peak(self, certificate, what):
        accepted, summary, seconds, peak = z3check_usage(self, certificate)
        self.assertTrue(accepted, "z3check does not accept %s: %s" % (what, summary))
        return seconds, peak

    def test_checker_memory_grows_with_the_shared_conjunctions_not_the_ways_to_them(self):
        """Keys are shared: a conjunction that is a member of two conjunctions, or twice of one,
        is one key, and what the checker builds from the keys must not unfold them into a tree.
        `implies` is memoized per key for that reason; an index that enters a conjunct once per
        way down to it has 2 ^ levels copies of the innermost conjunction. Measured 2026-12-17,
        peak resident memory and processor seconds of z3check: the conjunction twice in its
        parent, 14 levels (an 81,674-byte certificate) 7.3 MB, 0.01 s; with such an index
        1,087 MB, 2.2 s (16 levels: over 4,100 MB, 9 s); no index: 6.5 MB. Under two conjunctions,
        12 levels (204,528 bytes): 11.9 MB; with such an index 550 MB; no index: 9.7 MB."""
        for twice, (small, large) in SHARED_LEVELS.items():
            with self.subTest(twice=twice):
                _, base = self.peak(shared_certificate(small, twice), "%d levels of a shared conjunction" % small)
                seconds, peak = self.peak(shared_certificate(large, twice), "%d levels of a shared conjunction" % large)
                self.assertLessEqual(
                    peak, PEAK_GROWTH * max(base, PEAK_FLOOR),
                    "z3check took %.0f MB on %d levels of conjunctions that share the one below and %.0f MB on %d "
                    "(allowed: %d times, a peak under %d MB counted as that): it follows every way to a shared "
                    "conjunction" % (peak / 2**20, large, base / 2**20, small, PEAK_GROWTH, PEAK_FLOOR // 2**20))
                self.assertLessEqual(seconds, CHECKER_GROWTH * CHECKER_FLOOR,
                                     "z3check took %.2f s of processor time on %d levels" % (seconds, large))

    def test_checker_memory_grows_with_the_assertions_over_one_conjunction_not_their_product(self):
        """n assertions (and C a_i) over one conjunction C of n members: an index of every
        assertion's conjuncts holds C once per assertion, n * n entries for a certificate of
        about 60 n bytes. The index is bounded by the size of the key table; the assertions past
        the bound are left to the walk. Measured 2026-12-17, peak resident memory of z3check at
        n = 500 / 2,000: 10.9 / 29.9 MB (125,627 bytes at 2,000); with an index of every assertion
        67 / 974 MB; no index: 5.2 / 7.4 MB."""
        small, large = ROOTED_SIZES
        _, base = self.peak(rooted_certificate(small), "%d assertions over one conjunction" % small)
        _, peak = self.peak(rooted_certificate(large), "%d assertions over one conjunction" % large)
        self.assertLessEqual(
            peak, PEAK_GROWTH * max(base, PEAK_FLOOR),
            "z3check took %.0f MB on %d assertions over one conjunction of as many members and %.0f MB on %d "
            "(allowed: %d times, a peak under %d MB counted as that)"
            % (peak / 2**20, large, base / 2**20, small, PEAK_GROWTH, PEAK_FLOOR // 2**20))

    def test_reference_checker_memory_grows_with_the_shared_conjunctions_not_the_ways_to_them(self):
        """The same for refcheck.py, whose index the normalizer builds through `find_assertion`.
        Measured 2026-12-17, peak of Python's allocations (tracemalloc) at 6 / 12 levels with the
        conjunction twice in its parent: 1.3 / 2.5 MB (1.9 times); entering a conjunct once per
        way: 1.6 / 19.2 MB (12 times). Under two conjunctions: 3.8 / 7.8 MB; once per way: 4.1 /
        41.1 MB."""
        for twice in (True, False):
            with self.subTest(twice=twice):
                peaks = []
                for levels in (6, 12):
                    accepted, peak = reference_memory(shared_certificate(levels, twice))
                    self.assertTrue(accepted, "refcheck does not accept %d levels of a shared conjunction" % levels)
                    peaks.append(peak)
                self.assertLessEqual(
                    peaks[1], PEAK_GROWTH * peaks[0],
                    "refcheck.check allocated %.1f MB on 12 levels of conjunctions that share the one below and "
                    "%.1f MB on 6 (allowed: %d times)" % (peaks[1] / 2**20, peaks[0] / 2**20, PEAK_GROWTH))

    def test_reference_checker_memory_grows_with_the_assertions_over_one_conjunction_not_their_product(self):
        """refcheck.py enters a conjunction in its index when a step first names it (the
        normalizer: when `find_assertion` first tries it), so here every assertion has a step.
        Measured 2026-12-17, peak of Python's allocations at 300 / 1,200 assertions: 2.5 / 9.5 MB
        (3.8 times); with an index of every assertion 11.0 / 166.0 MB (15 times)."""
        small, large = REFERENCE_ROOTED_SIZES
        peaks = []
        for n in (small, large):
            accepted, peak = reference_memory(rooted_certificate(n, every=True))
            self.assertTrue(accepted, "refcheck does not accept %d assertions over one conjunction" % n)
            peaks.append(peak)
        self.assertLessEqual(
            peaks[1], REFERENCE_ROOTED_GROWTH * peaks[0],
            "refcheck.check allocated %.1f MB on %d assertions over one conjunction of as many members and "
            "%.1f MB on %d (allowed: %d times)"
            % (peaks[1] / 2**20, large, peaks[0] / 2**20, small, REFERENCE_ROOTED_GROWTH))

    def test_checker_time_grows_with_the_clauses_reached_by_two_ways_not_their_square(self):
        """The chain's conjunction twice in the asserted one: a conjunct entered once, by one of
        its two ways, is still found by its key. Measured 2026-12-17, processor seconds at 2,000 /
        16,000 / 128,000 clauses: 0.012 / 0.081 / 0.79 s; without an index 0.20 s and 12.4 s at
        2,000 and 16,000."""
        for small, large in CHECKER_SIZES:
            times = []
            for n in (small, large):
                accepted, summary, seconds = z3check(self, under_a_shared_parent(chain_certificate(n)))
                self.assertTrue(accepted, "z3check does not accept the chain of %d implications under a shared "
                                          "parent: %s" % (n, summary))
                times.append(seconds)
            self.assertLessEqual(
                times[1], CHECKER_GROWTH * max(times[0], CHECKER_FLOOR),
                "z3check took %.2f s of processor time on %d input clauses reached by two ways and %.2f s on %d "
                "(allowed: %d times)" % (times[1], large + 4, times[0], small + 4, CHECKER_GROWTH))

    def test_a_shared_conjunct_belongs_to_the_assertions_that_hold_it(self):
        """A conjunct is entered once for an assertion, and assertions may be left out of the
        index: what is accepted does not depend on either. A step that names an assertion over
        the shared conjunction is accepted, whichever assertion it is and whichever way leads
        down; one that names an assertion without the conjunct is rejected."""
        n = 300
        certificate = rooted_certificate(n)
        cases = [("the first assertion over it", certificate, True),
                 ("the last assertion over it", certificate.replace("\na 0 0 1\n", "\na 0 %d 1\n" % (n - 1)), True),
                 ("an assertion without it", certificate.replace("\na 0 0 1\n", "\na 0 %d 1\n" % n), False)]
        for twice in (True, False):
            shared = shared_certificate(4, twice)
            cases.append(("the innermost of 4 levels (twice=%s)" % twice, shared, True))
            cases.append(("another assertion (twice=%s)" % twice, shared.replace("\na 0 0 1\n", "\na 0 1 1\n"), False))
        for name, text, expected in cases:
            with self.subTest(step=name):
                self.assertIn("\na 0 ", text)
                self.assertEqual(text.count("\na 0 "), 1)
                accepted, summary, _ = z3check(self, text)
                self.assertEqual(accepted, expected, summary)
                self.assertEqual(reference(text)[0], expected)

    def test_the_route_writes_the_steps_of_the_family(self):
        """The certificate the normalizer writes for `chain_source` has the steps of
        `chain_certificate`: one assertion, and one input clause of it per conjunct, over the
        conjunct's two literals; z3check accepts it."""
        import proof_certificate
        import proof_clause_log
        if str(lean_arena.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_arena.CHECKER_DIR))
        import z3cert
        n = 40
        for nested in (False, True):
            with self.subTest(nested=nested):
                source = chain_source(n, nested)
                commands, _, _ = proof_certificate.query_snapshot(source, None)
                log = proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), commands, 60, 4096)
                text, stats, done = z3cert.certificate(source, log)
                self.assertTrue(done and not stats.get("x") and not stats.get("o"), stats)
                accepted, summary, _ = z3check(self, text)
                self.assertTrue(accepted, summary)
                for certificate in (text, chain_certificate(n, nested=nested)):
                    lines = certificate.splitlines()
                    self.assertEqual(len([line for line in lines if line.startswith("A ")]), 1, certificate)
                    self.assertEqual(len([line for line in lines if line.startswith("n ") and " & " in line]),
                                     n + 3 if nested else 1, certificate)
                    steps = [line.split() for line in lines if line.startswith("a ")]
                    self.assertEqual(len(steps), n + 4, certificate)
                    self.assertTrue(all(step[2] == "0" and len(step) == 5 for step in steps), certificate)


if __name__ == "__main__":
    unittest.main()
