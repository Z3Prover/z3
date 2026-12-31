"""Scale regression for extracting the native dependency core before z3cert."""

import tracemalloc
import unittest
from unittest import mock

import lean_arena
import proof_clause_log
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check
from test_proof_to_lean_checker_rup_cost import chain_with_dependencies


def annotated_chain(width):
    """An annotated RUP chain padded with independent, unused weakenings."""
    declarations = "".join(f"(declare-fun p{i:03d} () Bool)\n" for i in range(132))
    source = declarations + """\
(assert p000)
(assert (or (not p000) p001))
(assert (or (not p001) p002))
(assert (not p002))
(assert p003)
(check-sat)
"""
    # Truth of p003 suffices for every padding clause, but the final conflict
    # depends only on the chain. Symbols and clause IDs are fixed across widths.
    payload = " ".join(f"(not p{i:03d})" for i in range(4, 4 + width))
    padding = "".join(
        f"(define-const d{i} Proof (deps {i} 4))\n(infer p003 {payload} rup d{i})\n"
        for i in range(8, 520)
    )
    log = declarations + """\
(declare-fun rup () Proof)
(define-const |link 1| Bool p001)
(define-const d0 Proof (deps 0))
(assume p000 d0)
(define-const d1 Proof (deps 1))
(assume (not p000) |link 1| d1)
(define-const d2 Proof (deps 2))
(assume (not p001) p002 d2)
(define-const d3 Proof (deps 3))
(assume (not p002) d3)
(define-const d4 Proof (deps 4))
(assume p003 d4)
""" + padding + """\
(define-const d6 Proof (deps 6 5 2))
(infer p002 rup d6)
(define-const d5 Proof (deps 5 0 1))
(infer |link 1| rup d5)
(define-const d7 Proof (deps 7 6 3))
(infer rup d7)
"""
    return source, log


def extract_measuring_peak(log):
    # The input text is already allocated. Measure additional live Python
    # allocations during extraction, not the allocator's process RSS.
    already_tracing = tracemalloc.is_tracing()
    if not already_tracing:
        tracemalloc.start()
    try:
        tracemalloc.reset_peak()
        current, _ = tracemalloc.get_traced_memory()
        core = proof_clause_log._dependency_core(log)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        if not already_tracing:
            tracemalloc.stop()
    return core, peak - current


class DependencyExtractionCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_arena.build_z3check()

    def test_retained_native_dependencies_do_not_rebuild_token_trees_twice(self):
        source, annotated = chain_with_dependencies(256)
        parse = proof_clause_log._sexpressions
        parsed_chars = 0

        def count(text):
            nonlocal parsed_chars
            commands = parse(text)
            for command in commands:
                if command[:1] == ["define-const"] and command[2:3] == ["Proof"]:
                    body = command[3]
                    if isinstance(body, list) and body[:1] == ["deps"]:
                        parsed_chars += len(proof_clause_log._text(command))
            return commands

        with mock.patch.object(proof_clause_log, "_sexpressions", count):
            core = proof_clause_log._dependency_core(annotated)

        z3cert, _ = checker_modules()

        def dependency_bodies(text):
            return [tuple(command[3]) for command in z3cert.sexpressions(text)
                    if command[:1] == ["define-const"] and command[2:3] == ["Proof"]]

        self.assertCountEqual(dependency_bodies(core), dependency_bodies(annotated))
        certificate, stats, done = z3cert.certificate(source, core)
        self.assertTrue(done, stats)
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)

        # All annotations are in the core. One generic parse per annotation
        # would read 10,031 characters; the base reads 20,062 after indexing.
        original_chars = sum(len(line) for line in annotated.splitlines()
                             if line.startswith("(define-const "))
        self.assertLessEqual(parsed_chars, original_chars * 5 // 4,
                             f"generic parser rebuilt {parsed_chars:,} characters of "
                             f"dependency annotations for {original_chars:,} input characters")

    def test_discarded_clause_width_does_not_inflate_extraction_memory(self):
        z3cert, _ = checker_modules()
        cores, peaks = [], []
        for width in (4, 128):
            source, annotated = annotated_chain(width)
            core, peak = extract_measuring_peak(annotated)
            cores.append(core)
            peaks.append(peak)
            self.assertLess(core.index("(infer |link 1| rup d5)"), core.index("(infer p002 rup d6)"))
            self.assertNotIn("(infer p003 ", core)
            certificate, stats, done = z3cert.certificate(source, core)
            self.assertTrue(done, stats)
            derived, failed, obligations, summary = z3check(certificate)
            self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
        self.assertEqual(cores[0], cores[1])

        # The graph, declarations and emitted core are unchanged. Baseline:
        # 0.82 -> 12.06 MiB. Allow 2 MiB for wider transient commands or
        # compact text storage, but not a resident token tree of the payload.
        narrow, wide = peaks
        self.assertLessEqual(wide - narrow, 2 * 1024 * 1024,
                             f"4 vs 128 discarded literals: {narrow:,} vs {wide:,} peak traced bytes")
