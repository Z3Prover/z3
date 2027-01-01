"""Scale regression for extracting the native dependency core before z3cert."""

from pathlib import Path
import tempfile
import tracemalloc
import unittest
from unittest import mock

import lean_proof_checker
import proof_certificate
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
        lean_proof_checker.build_z3check()

    def test_retained_term_and_hint_aliases_have_one_parse_budget(self):
        source = """\
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
"""
        source += "".join(f"(declare-const x{i} U)\n" for i in range(64))
        disequalities = " ".join(f"(not (= (f a x{i}) (f b x{i})))" for i in range(64))
        source += f"(assert (or {disequalities}))\n(check-sat)\n"
        commands, _, _ = proof_certificate.query_snapshot(source, None)
        executable = proof_certificate.default_z3_executable()
        raw = proof_clause_log.run_clause_log(executable, commands, 20, 4096)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "raw.smt2"
            path.write_text(raw, encoding="utf-8")
            run = proof_clause_log._run_limited(
                executable, ["-smt2", "solver.proof.trim=true", str(path)], 20, 4096,
                "native proof trimming",
            )
        self.assertEqual(run.returncode, 0, (run.stderr + run.stdout)[-2000:])
        self.assertNotIn("(error", run.stdout)

        def alias_kind(command):
            if command[:1] == ["define-const"]:
                if command[2] != "Proof":
                    return "term"
                if isinstance(command[3], list) and command[3][:1] != ["deps"]:
                    return "hint"
            return None

        parse = proof_clause_log._sexpressions
        parsed_chars = 0

        def count(text):
            nonlocal parsed_chars
            commands = parse(text)
            parsed_chars += sum(len(proof_clause_log._text(command))
                                for command in commands if alias_kind(command))
            return commands

        with mock.patch.object(proof_clause_log, "_sexpressions", count):
            core = proof_clause_log._dependency_core(run.stdout)

        z3cert, _ = checker_modules()
        certificate, stats, done = z3cert.certificate(source, core)
        self.assertTrue(done, stats)
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)

        retained = {alias_kind(command) for command in parse(core)}
        self.assertTrue({"term", "hint"} <= retained, retained)
        original_chars = sum(len(proof_clause_log._text(command))
                             for command in parse(run.stdout) if alias_kind(command))
        # Budget one generic parse per definition, with slack for a fallback
        # on some definitions. The base parses in indexing, traversal and emission.
        self.assertLessEqual(parsed_chars, original_chars * 5 // 4,
                             f"generic parser rebuilt {parsed_chars:,} alias characters "
                             f"for {original_chars:,} input characters")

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
