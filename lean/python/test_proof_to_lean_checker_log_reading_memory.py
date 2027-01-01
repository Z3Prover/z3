"""Memory bound for starting replay of long, dependency-annotated logs."""

import tracemalloc
import unittest

import lean_proof_checker
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check
from test_proof_to_lean_checker_rup_cost import chain_with_dependencies


def chain_after_first_assumption(length):
    source, log = chain_with_dependencies(length)
    lines = log.splitlines(keepends=True)
    declarations, commands = lines[:length + 1], lines[length + 1:]
    # Keep the header through the first proof step fixed; the remaining
    # declarations still precede every use of their symbols.
    return source, "".join(declarations[:1] + commands[:3] + declarations[1:] + commands[3:])


def first_step_peak(z3cert, text):
    graph = z3cert.Graph()
    tracing = tracemalloc.is_tracing()
    if not tracing:
        tracemalloc.start()
    try:
        tracemalloc.reset_peak()
        before, _ = tracemalloc.get_traced_memory()
        log = z3cert.Log(graph, text)
        steps = log.steps()
        first = next(steps)
        _, peak = tracemalloc.get_traced_memory()
        return first, peak - before
    finally:
        if not tracing:
            tracemalloc.stop()


class LogReadingMemoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_long_log_does_not_materialize_its_tail_before_replay(self):
        z3cert, _ = checker_modules()
        peaks = []
        for length in (128, 4096):
            source, log = chain_after_first_assumption(length)
            (head, literals, hint, deps), peak = first_step_peak(z3cert, log)
            self.assertEqual((head, len(literals), hint, deps), ("assume", 1, None, [1]))
            peaks.append(peak)

            certificate, stats, done = z3cert.certificate(source, log)
            self.assertTrue(done, stats)
            derived, failed, obligations, summary = z3check(certificate)
            self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)

        # Base growth is 4.46 MiB. Allow 512 KiB for compact indexing or
        # buffering, not a resident tree of every command before replay.
        short, long = peaks
        self.assertLessEqual(long - short, 512 * 1024,
                             f"128 vs 4096 links: {short:,} vs {long:,} peak traced bytes "
                             "before the first replay step")

    def test_multiline_commands_and_quoted_symbols(self):
        z3cert, _ = checker_modules()
        source = "(declare-const |p;\n()| Bool) (assert |p;\n()|) (assert (not |p;\n()|))"
        log = """; Ignore unmatched delimiters here: ) |
(declare-fun |p;
()| () Bool) (assume
  |p;
()|)
(assume (not |p;
()|))
(infer rup) ; trailing comment"""
        certificate, stats, done = z3cert.certificate(source, log)
        self.assertTrue(done, stats)
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)

    def test_rejects_incomplete_syntax_after_empty_clause(self):
        z3cert, _ = checker_modules()
        for tail, error in ((")", "unexpected"), ("(infer", "unterminated expression"),
                            ("(assume |p", "unterminated quoted symbol")):
            with self.subTest(tail=tail), self.assertRaisesRegex(ValueError, error):
                z3cert.certificate("(assert false)", "(assume)\n" + tail)
