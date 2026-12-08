"""Arena tactic and SMT-LIB benchmark harness regressions."""

import importlib.util
import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import z3


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("arena_bench", ROOT / "scripts" / "arena_bench.py")
BENCH = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BENCH)


class ArenaRewriterTests(unittest.TestCase):
    def test_command_scanner(self):
        text = '; (push 1)\n(assert (= "(pop 1)" "a""(reset)"))(check-sat)(check-sat)'
        self.assertEqual(list(BENCH.commands(text)), ["assert", "check-sat", "check-sat"])
        self.assertEqual(list(BENCH.commands('(declare-const |(push 1)| Int)(push 1)')),
                         ["declare-const", "push"])
        self.assertEqual(list(BENCH.commands('(push; comment\n1)(check-sat)')), ["push", "check-sat"])

    def test_incremental_benchmarks_are_skipped(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "incremental.smt2"
            for body in ("(check-sat)(check-sat)", "(push; comment\n1)(check-sat)",
                         "(reset-assertions)(check-sat)", "(check-sat)(assert true)"):
                path.write_text("(set-logic QF_BV)\n" + body, encoding="utf-8")
                args = SimpleNamespace(worker=path, build=ROOT / "build", logic=None, lookahead=False)
                result = BENCH.compare_file(args)
                self.assertEqual(result["status"], "skipped")
                self.assertEqual(result["reason"], "incremental input")

    def test_models_and_parameters(self):
        x, y = z3.Ints("arena_test_x arena_test_y")
        goal = z3.Goal()
        goal.add((x + 1) * (y + 1) == 7)
        result = z3.With(z3.Tactic("arena-simplify"), som=True)(goal)
        self.assertEqual(len(result), 1)
        solver = z3.Solver()
        solver.add(z3.Xor(goal.as_expr(), result[0].as_expr()))
        self.assertEqual(solver.check(), z3.unsat)

    def test_bv_lookahead(self):
        x, y = z3.BitVecs("lookahead_x lookahead_y", 4)
        q = z3.BitVec("lookahead_result", 8)
        zero = z3.BitVecVal(0, 4)
        source = z3.Concat(zero, x) & z3.Concat(y, zero)
        goal = z3.Goal()
        goal.add(q == source)
        ordinary = z3.Tactic("arena-simplify")(goal)[0]
        enabled = z3.With(z3.Tactic("arena-simplify"), arena_lookahead=True)(goal)[0]
        bounded = z3.With(z3.Tactic("arena-simplify"), arena_lookahead=True,
                          arena_lookahead_max_nodes=1)(goal)[0]
        self.assertTrue(enabled.as_expr().eq(q == 0))
        self.assertTrue(bounded.as_expr().eq(ordinary.as_expr()))
        solver = z3.Solver()
        solver.add(z3.Xor(goal.as_expr(), enabled.as_expr()))
        self.assertEqual(solver.check(), z3.unsat)
        args = SimpleNamespace(worker=ROOT / "examples" / "SMT-LIB2" / "arena" / "QF_BV" / "structural.smt2",
                               build=ROOT / "build", logic=None, lookahead=True,
                               timeout=5, verify_timeout=5, emit_gaps=None)
        record = BENCH.compare_file(args)
        self.assertEqual(record["status"], "ok")
        self.assertTrue(record["lookahead"])
        self.assertEqual(set(record["equivalence"].values()), {"unsat"})
        solver = z3.Then(z3.With(z3.Tactic("arena-simplify"), arena_lookahead=True), z3.Tactic("smt")).solver()
        solver.add(source != 0)
        self.assertEqual(solver.check(), z3.unsat)
        self.assertGreater(solver.statistics().get_key_value("arena-lookahead.accepted"), 0)

    def test_unverified_benchmarks_fail(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "input.smt2"
            path.write_text("(set-logic QF_BV)(assert true)", encoding="utf-8")
            for status, expected in (("unsat", 0), ("unknown", 1)):
                with self.subTest(equivalence=status):
                    record = dict(status="ok", logic="QF_BV", legacy_gap=0, arena_opportunity=0,
                                  equivalence={name: status for name in
                                               ("arena", "legacy", "arena_after_legacy", "legacy_after_arena")})
                    worker = SimpleNamespace(returncode=0, stdout=json.dumps(record), stderr="")
                    with patch.object(BENCH.sys, "argv", ["arena_bench.py", str(path)]), \
                         patch.object(BENCH, "library_digest", return_value="test"), \
                         patch.object(BENCH.subprocess, "run", return_value=worker), \
                         redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                        self.assertEqual(BENCH.main(), expected)

    def test_proofs_and_unsat_cores(self):
        for proofs in (False, True):
            with self.subTest(proofs=proofs):
                ctx = z3.Context(proof=proofs)
                x = z3.Int("arena_core_x", ctx)
                solver = z3.Then(z3.Tactic("arena-simplify", ctx=ctx), z3.Tactic("smt", ctx=ctx)).solver()
                if proofs:
                    solver.add(x + 0 > 0, x <= 0)
                else:
                    positive, negative = z3.Bools("arena_positive arena_negative", ctx)
                    solver.set(unsat_core=True)
                    solver.assert_and_track(x + 0 > 0, positive)
                    solver.assert_and_track(x <= 0, negative)
                self.assertEqual(solver.check(), z3.unsat)
                if proofs:
                    self.assertIsNotNone(solver.proof())
                else:
                    self.assertEqual({str(label) for label in solver.unsat_core()}, {str(positive), str(negative)})

    def test_structural_corpus(self):
        for path in sorted((ROOT / "examples" / "SMT-LIB2" / "arena").rglob("*.smt2")):
            with self.subTest(path=path):
                goal = z3.Goal()
                goal.add(*z3.parse_smt2_file(str(path)))
                result = z3.TryFor(z3.Tactic("arena-simplify"), 5000)(goal)
                solver = z3.Solver()
                solver.set(timeout=5000)
                solver.add(z3.Xor(goal.as_expr(), result[0].as_expr()))
                self.assertEqual(solver.check(), z3.unsat)


if __name__ == "__main__":
    unittest.main()
