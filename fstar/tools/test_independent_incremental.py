"""Tests for incremental proof and NNF accounting."""

import argparse
import contextlib
import io
import json
from pathlib import Path
import sys
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

from run_independent_incremental import query_count, run, summarize_log, timeout_phase
from run_checker_regressions import file_sha256


class IncrementalAccountingTests(unittest.TestCase):
    def test_query_count_ignores_comments_strings_and_quoted_symbols_and_stops_at_exit(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "case.smt2"
            path.write_text('; (check-sat)\n(echo "(check-sat) and ""quoted""")\n'
                            '(declare-const |(check-sat);| Bool)(check-sat)'
                            '(check-sat-assuming ())(check-sat-using smt)(exit)(check-sat)')
            self.assertEqual(query_count(path), 3)
            for text in ('(assert "unterminated)', '(check-sat', ')'):
                path.write_text(text)
                with self.assertRaises(ValueError):
                    query_count(path)

    def test_fair_scan_attempts_every_selected_input_and_rejects_successful_prefixes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "inputs"
            corpus.mkdir()
            paths = [corpus / f"{i}.smt2" for i in range(2)]
            for path in paths:
                path.write_text('(check-sat)(check-sat)')
            args = argparse.Namespace(corpus=corpus, corpus_commit="test", inputs=paths,
                checker=Path(sys.executable), checker_arg=[], output=root / "results", max_cases=0,
                solver_timeout_ms=5, case_timeout_seconds=120, total_timeout_seconds=0.6,
                memory_limit_mb=0, fair_share_timeout=True)
            budgets = []

            def checker(command, **kwargs):
                budgets.append(kwargs["timeout"])
                kwargs["stdout"].write(b'unsat\n; proof-check ACCEPT\n')
                return SimpleNamespace(returncode=0)

            with mock.patch("run_independent_incremental.subprocess.run", side_effect=checker), \
                    mock.patch("run_independent_incremental.time.monotonic", return_value=0), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run(args), 1)
            self.assertAlmostEqual(budgets[0], 0.2)
            self.assertAlmostEqual(budgets[1], 0.3)
            rows = [json.loads(line) for line in (args.output / "results.jsonl").read_text().splitlines()]
            self.assertEqual([row["outcome"] for row in rows], ["PROTOCOL_ERROR", "PROTOCOL_ERROR"])
            self.assertEqual([row["expected_queries"] for row in rows], [2, 2])

    def summarize(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stdout"
            path.write_text(text, encoding="utf-8")
            return summarize_log(path)

    def test_completed_and_interrupted_queries_are_separate(self):
        result = self.summarize(
            "sat\nunsat\n; proof-check PARTIAL 1\n"
            "; proof-nnf nnf-pos-roots=3 nnf-pos-pending=1 nnf-neg-roots=2 nnf-neg-pending=0\n"
            "unsat\n")
        self.assertEqual(result["solver_sat"], 1)
        self.assertEqual(result["solver_unsat"], 2)
        self.assertEqual(result["proof_partial"], 1)
        self.assertEqual(result["pending_obligations"], 1)
        self.assertEqual(result["unsat_without_verdict"], 1)
        self.assertEqual(result["nnf_pos_roots"], 3)
        self.assertEqual(result["nnf_pos_pending"], 1)
        self.assertEqual(result["nnf_reported_proofs"], 1)

    def test_unmatched_and_impossible_nnf_counts_are_rejected(self):
        with self.assertRaises(ValueError):
            self.summarize("; proof-nnf nnf-pos-roots=0 nnf-pos-pending=0 nnf-neg-roots=0 nnf-neg-pending=0\n")
        with self.assertRaises(ValueError):
            self.summarize("unsat\n; proof-check PARTIAL 1\n"
                           "; proof-nnf nnf-pos-roots=0 nnf-pos-pending=1 nnf-neg-roots=0 nnf-neg-pending=0\n")

    def test_query_ordinals_and_partial_counts_are_retained_without_masking_regressions(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "stdout"
            path.write_text("sat\nunsat\n; proof-check PARTIAL 7\nunsat\n; proof-check ACCEPT\n")
            queries = []
            counts = summarize_log(path, queries)
            self.assertEqual(counts["pending_obligations"], 7)
            self.assertEqual(queries, [
                {"query": 1, "solver": "sat"},
                {"query": 2, "solver": "unsat", "verdict": "PARTIAL", "pending": 7},
                {"query": 3, "solver": "unsat", "verdict": "ACCEPT", "pending": 0}])
        for text in ("; proof-check ACCEPT\n", "sat\n; proof-check ACCEPT\n",
                     "unsat\n; proof-check ACCEPT\n; proof-check PARTIAL 1\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.summarize(text)

    def test_phase_totals_include_every_query_and_replay_semantics(self):
        result = self.summarize(
            "unsat\n; proof-check ACCEPT\n"
            "; proof-stats solve_ms=1.5 marshal_ms=2.5 check_ms=3.5 "
            "expressions=7 declarations=3 proof_nodes=9 semantics=sorted-datatype assertions=2 pending=0\n"
            "unsat\n; proof-check PARTIAL 1\n"
            "; proof-stats solve_ms=4.5 marshal_ms=5.5 check_ms=6.5 "
            "expressions=8 declarations=3 proof_nodes=10 semantics=sorted-definition\n")
        self.assertEqual(result["phase_reported_proofs"], 2)
        self.assertEqual(result["phase_solve_ms"], 6)
        self.assertEqual(result["phase_marshal_ms"], 8)
        self.assertEqual(result["phase_check_ms"], 10)

    def test_replay_arguments_and_binary_identity_are_recorded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "inputs"
            corpus.mkdir()
            (corpus / "case.smt2").write_text("(assert false)(check-sat)")
            checker = root / "checker.py"
            checker.write_text(
                "import sys\n"
                "assert sys.argv[1:] == ['--definition-replay', '--interactive', "
                "'--diagnostics', '--phase-timing', '--timeout-ms', '5']\n"
                "assert '(assert false)' in sys.stdin.read()\n"
                "print('unsat\\n; proof-check ACCEPT')\n")
            args = argparse.Namespace(
                corpus=corpus, corpus_commit="test", max_cases=0,
                checker=Path(sys.executable), checker_arg=[str(checker), "--definition-replay"],
                output=root / "results", solver_timeout_ms=5,
                case_timeout_seconds=10, total_timeout_seconds=30, memory_limit_mb=0)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run(args), 0)
            selection = json.loads((args.output / "selection.json").read_text())
            self.assertEqual(selection["checker_arguments"], args.checker_arg)
            self.assertTrue(selection['phase_timing'])
            self.assertEqual(selection["checker_sha256"], file_sha256(Path(sys.executable)))
            summary = json.loads((args.output / "summary.json").read_text())
            self.assertEqual(summary["sessions_completed"], 1)
            self.assertEqual(summary["proof_accept"], 1)

    def test_timeout_attribution_uses_the_last_flushed_phase_not_an_earlier_completed_proof(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'stderr'
            for phase in ('solve', 'marshal', 'check', 'diagnostics'):
                path.write_text('proof-phase\tquery=1\tphase=complete\tstarted=101.000000\n'
                                f'proof-phase\tquery=2\tphase={phase}\tstarted=105.000000\n')
                self.assertEqual(timeout_phase(path, 100, 110),
                                 {'phase': phase, 'query': 2, 'phase_seconds': 5})
            for last in ('', 'proof-phase\tquery=1\tphase=complete\tstarted=105.000000\n',
                         'proof-phase\tquery=2\tphase=check\tstarted=99.000000\n',
                         'proof-phase\tquery=2\tphase=check\tstarted=111.000000\n',
                         'proof-phase\tmalformed\n'):
                path.write_text(last)
                self.assertEqual(timeout_phase(path, 100, 110), {'phase': 'unattributed'})

    def test_deadline_retains_budget_phase_and_completed_prefix_without_claiming_session_completion(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / 'inputs'
            corpus.mkdir()
            (corpus / 'case.smt2').write_text('(check-sat)(check-sat)')
            args = argparse.Namespace(corpus=corpus, corpus_commit='test', checker=Path(sys.executable),
                checker_arg=[], output=root / 'results', max_cases=0, solver_timeout_ms=5,
                case_timeout_seconds=10, total_timeout_seconds=30, memory_limit_mb=0)

            def timeout(command, **kwargs):
                kwargs['stdout'].write(b'unsat\n; proof-check ACCEPT\n')
                kwargs['stderr'].write(b'proof-phase\tquery=2\tphase=check\tstarted=105.000000\n')
                raise subprocess.TimeoutExpired(command, kwargs['timeout'])

            with mock.patch('run_independent_incremental.subprocess.run', side_effect=timeout), \
                    mock.patch('run_independent_incremental.time.time', side_effect=[100, 110]), \
                    mock.patch('run_independent_incremental.time.monotonic', return_value=0), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run(args), 0)
            row = json.loads((args.output / 'results.jsonl').read_text())
            self.assertEqual(row['outcome'], 'TIMEOUT')
            self.assertEqual(row['timeout'], {'phase': 'check', 'query': 2,
                                              'phase_seconds': 5, 'budget_seconds': 10})
            self.assertEqual(row['queries'], [{'query': 1, 'solver': 'unsat', 'verdict': 'ACCEPT', 'pending': 0}])


if __name__ == "__main__":
    unittest.main()
