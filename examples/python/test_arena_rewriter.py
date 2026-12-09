"""Arena tactic and SMT-LIB benchmark harness regressions."""

import importlib.util
import io
import json
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
import tarfile
from unittest.mock import patch

import z3


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("arena_bench", ROOT / "scripts" / "arena_bench.py")
BENCH = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BENCH)
CORPUS_SPEC = importlib.util.spec_from_file_location("arena_arith_corpus", ROOT / "scripts" / "arena_arith_corpus.py")
CORPUS = importlib.util.module_from_spec(CORPUS_SPEC)
CORPUS_SPEC.loader.exec_module(CORPUS)
MINE_SPEC = importlib.util.spec_from_file_location("arena_arith_mine", ROOT / "scripts" / "arena_arith_mine.py")
MINE = importlib.util.module_from_spec(MINE_SPEC)
with patch.dict("sys.modules", {"arena_bench": BENCH}):
    MINE_SPEC.loader.exec_module(MINE)


class ArenaRewriterTests(unittest.TestCase):
    def test_basic_ite_merging(self):
        c, d = z3.Bools("basic_ite_c basic_ite_d")
        sort = z3.DeclareSort("BasicIteValue")
        x, y = z3.Consts("basic_ite_x basic_ite_y", sort)
        predicate = z3.Function("basic_ite_predicate", sort, z3.BoolSort())
        inner = z3.If(d, x, y)
        cases = ((z3.If(c, inner, y), z3.If(z3.And(c, d), x, y)),
                 (z3.If(c, x, inner), z3.If(z3.Or(c, d), x, y)),
                 (z3.If(z3.Or(c, d, z3.Not(z3.Or(c, d))), x, y), x))
        for sharing in (False, True):
            tactic = z3.With(z3.Tactic("arena-simplify"), arena_hash_consing=sharing)
            for source, expected in cases:
                with self.subTest(sharing=sharing, source=source):
                    goal = z3.Goal()
                    goal.add(predicate(source))
                    result = tactic(goal)[0].as_expr()
                    self.assertTrue(result.eq(predicate(expected)))
                    solver = z3.Solver()
                    solver.add(z3.Xor(goal.as_expr(), result))
                    self.assertEqual(solver.check(), z3.unsat)

    def test_arithmetic_corpus_selection(self):
        member = tarfile.TarInfo("non-incremental/QF_LIA/family/problem.smt2")
        self.assertEqual(CORPUS.member_key(member, "QF_LIA"), ("family", "problem.smt2"))
        for name in ("../problem.smt2", "/problem.smt2", "C:/problem.smt2", "..\\problem.smt2"):
            self.assertIsNone(CORPUS.member_key(tarfile.TarInfo(name), "QF_LIA"))
        entries = [dict(member=f"{family}/{i}.smt2", family=family)
                   for family, count in (("a", 10), ("b", 10), ("c", 2)) for i in range(count)]
        selected = CORPUS.select(entries, 9, "test")
        self.assertEqual(selected, CORPUS.select(entries[::-1], 9, "test"))
        self.assertEqual(Counter(e["family"] for e in selected), {"a": 4, "b": 3, "c": 2})
        self.assertEqual(len(CORPUS.select(entries, 1000, "test")), len(entries))

    def test_arithmetic_comparison_join(self):
        before = dict(file="a", logic="QF_LIA", sha256="input", status="ok", arena=dict(nodes=10),
                      equivalence={name: "unsat" for name in
                                   ("arena", "legacy", "arena_after_legacy", "legacy_after_arena")})
        after = dict(before, arena=dict(nodes=7))
        joined = MINE.compare({"a": before}, {"a": after})["QF_LIA"]
        self.assertEqual((joined["improved"], joined["nodes_saved"], joined["paired_verified"]), (1, 3, 1))
        grown = dict(after, arena=dict(nodes=12))
        joined = MINE.compare({"a": before}, {"a": grown})["QF_LIA"]
        self.assertEqual((joined["regressed"], joined["nodes_saved"]), (1, -2))
        self.assertEqual(joined["regressions"], [dict(file="a", before=10, after=12, added=2)])
        with self.assertRaises(RuntimeError):
            MINE.compare({"a": before}, {})
        with self.assertRaises(RuntimeError):
            MINE.compare({"a": before}, {"a": dict(after, sha256="different")})

    def test_arithmetic_manifest_hashes(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "problem.smt2"
            path.write_text("(set-logic QF_LIA)(assert true)(check-sat)", encoding="utf-8")
            manifest = Path(directory) / "sample.json"
            manifest.write_text(json.dumps({"files": [dict(file=str(path), sha256="wrong")]}), encoding="utf-8")
            with patch.object(BENCH.sys, "argv", ["arena_bench.py", "--manifest", str(manifest)]):
                with self.assertRaisesRegex(RuntimeError, "sample hash mismatch"):
                    BENCH.main()

    def test_arithmetic_rule_and_canonical_checks(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "factor.smt2"
            path.write_text("(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)"
                            "(assert (= (- (* x y) x) 0))(check-sat)", encoding="utf-8")
            args = SimpleNamespace(worker=path, build=ROOT / "build", logic=None, lookahead=False,
                                   canonical_checks=True, timeout=5, verify_timeout=5, emit_gaps=None)
            record = BENCH.compare_file(args)
            self.assertEqual(record["status"], "ok")
            self.assertEqual(set(record["equivalence"].values()), {"unsat"})
            self.assertGreater(record["arena"]["operators"].get("or", 0), 0)
            self.assertEqual(record["verification_mode"], "canonical+solver")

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

    def test_hash_consing_parameter(self):
        for proofs in (False, True):
            ctx = z3.Context(proof=proofs)
            x = z3.BitVec("hash_consing_x", 4, ctx)
            y = z3.BitVec("hash_consing_y", 4, ctx)
            q = z3.BitVec("hash_consing_q", 8, ctx)
            zero = z3.BitVecVal(0, 4, ctx)
            goal = z3.Goal(ctx=ctx)
            goal.add(q == (z3.Concat(zero, x) & z3.Concat(y, zero)))
            for sharing in (False, True):
                with self.subTest(proofs=proofs, hash_consing=sharing):
                    tactic = z3.With(z3.Tactic("arena-simplify", ctx=ctx),
                                     arena_hash_consing=sharing, arena_lookahead=True)
                    self.assertTrue(tactic(goal)[0].as_expr().eq(q == 0))
                    solver = z3.Then(tactic, z3.Tactic("smt", ctx=ctx)).solver()
                    solver.add(goal.as_expr(), q != 0)
                    self.assertEqual(solver.check(), z3.unsat)
                    if proofs:
                        self.assertIsNotNone(solver.proof())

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
