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
import copy
import hashlib
import os
import subprocess
import sys
import textwrap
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
ADMISSION_SPEC = importlib.util.spec_from_file_location("arena_admission", ROOT / "scripts" / "arena_admission.py")
ADMISSION = importlib.util.module_from_spec(ADMISSION_SPEC)
ADMISSION_SPEC.loader.exec_module(ADMISSION)


class ArenaRewriterTests(unittest.TestCase):
    def test_theory_backend_selection_and_proofs(self):
        for proofs in (False, True):
            with self.subTest(proofs=proofs):
                ctx = z3.Context(proof=proofs)
                x = z3.BitVec("facade_x", 8, ctx)
                source = z3.ULT(x + 0, 4)
                self.assertTrue(z3.simplify(x + 0, arena_backend=True).eq(x))
                native = z3.With(z3.Tactic("simplify", ctx), arena_backend=True, cache_all=True)
                solver = z3.Then(native, z3.Tactic("smt", ctx)).solver()
                solver.add(source)
                self.assertEqual(solver.check(), z3.sat)
                self.assertTrue(z3.is_true(solver.model().eval(source)))
                stats = dict(iter(solver.statistics()))
                self.assertGreater(stats["rewriter.arena-calls"], 0)
                self.assertGreater(stats["arena.allocations"], 0)
                self.assertEqual(stats.get("rewriter.legacy-fallbacks", 0), 0)
                baseline = z3.Then(z3.Tactic("simplify", ctx), z3.Tactic("smt", ctx)).solver()
                baseline.add(source)
                self.assertEqual(baseline.check(), z3.sat)
                stats = dict(iter(baseline.statistics()))
                self.assertEqual(stats.get("rewriter.arena-calls", 0), 0)
                self.assertEqual(stats.get("rewriter.legacy-fallbacks", 0), 0)
                solver.add(z3.Not(source))
                self.assertEqual(solver.check(), z3.unsat)
                if proofs:
                    self.assertIsNotNone(solver.proof())
                else:
                    tracked = z3.Then(native, z3.Tactic("smt", ctx)).solver()
                    tracked.set(unsat_core=True)
                    labels = z3.Bools("facade_source_label facade_contradiction_label", ctx)
                    tracked.assert_and_track(source, labels[0])
                    tracked.assert_and_track(z3.Not(source), labels[1])
                    self.assertEqual(tracked.check(), z3.unsat)
                    self.assertEqual({label.decl().name() for label in tracked.unsat_core()},
                                     {label.decl().name() for label in labels})
                    self.assertGreater(dict(iter(tracked.statistics()))["rewriter.arena-calls"], 0)

    def test_theory_backend_whole_call_fallback(self):
        ctx = z3.Context()
        x = z3.BitVec("facade_fallback_x", 8, ctx)
        i = z3.Int("facade_fallback_i", ctx)
        source = z3.Or(z3.ULT(x + 0, 4), i + 0 > 1)
        for options in ({}, {"local_ctx": True}, {"max_steps": 100000}):
            with self.subTest(options=options):
                native = z3.With(z3.Tactic("simplify", ctx), arena_backend=True, **options)
                legacy = z3.With(z3.Tactic("simplify", ctx), **options)
                goal = z3.Goal(ctx=ctx)
                goal.add(source)
                self.assertTrue(native(goal)[0].as_expr().eq(legacy(goal)[0].as_expr()))
                solver = z3.Then(native, z3.Tactic("smt", ctx)).solver()
                solver.add(source)
                self.assertEqual(solver.check(), z3.sat)
                stats = dict(iter(solver.statistics()))
                self.assertEqual(stats.get("rewriter.arena-calls", 0), 0)
                self.assertGreater(stats["rewriter.legacy-fallbacks"], 0)

    def test_theory_backend_incremental_scopes(self):
        ctx = z3.Context()
        x = z3.BitVec("facade_scope_x", 8, ctx)
        source = x + 0 == 3
        solver = z3.Simplifier("simplify", ctx).using_params(arena_backend=True).add(z3.Solver(ctx=ctx))
        solver.add(source)
        self.assertEqual(solver.check(), z3.sat)
        self.assertEqual(solver.model().eval(x).as_long(), 3)
        solver.push()
        solver.add(x != 3)
        self.assertEqual(solver.check(), z3.unsat)
        solver.pop()
        self.assertEqual(solver.check(), z3.sat)
        self.assertEqual(solver.check(x == 4), z3.unsat)
        self.assertEqual(solver.check(x == 3), z3.sat)
        self.assertGreater(dict(iter(solver.statistics()))["rewriter.arena-calls"], 0)

    def test_theory_backend_global_option_fallback(self):
        code = textwrap.dedent("""
            import builtins
            import sys
            builtins.Z3_LIB_DIRS = [sys.argv[1]]
            import z3
            z3.set_param("rewriter.local_ctx", True)
            x = z3.BitVec("global_fallback_x", 8)
            tactic = z3.With(z3.Tactic("simplify"), arena_backend=True)
            solver = z3.Then(tactic, z3.Tactic("smt")).solver()
            solver.add(x + 0 == 1)
            assert solver.check() == z3.sat
            stats = dict(iter(solver.statistics()))
            assert stats.get("rewriter.arena-calls", 0) == 0, stats
            assert stats["rewriter.legacy-fallbacks"] > 0, stats
        """)
        result = subprocess.run([sys.executable, "-c", code, str(ROOT / "build")],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_linear_pipeline_semantics_and_models(self):
        for proofs in (False, True):
            for shared in (False, True):
                with self.subTest(proofs=proofs, shared=shared):
                    ctx = z3.Context(proof=proofs)
                    x, y, z, w, v = z3.BitVecs("linear_x linear_y linear_z linear_w linear_v", 8, ctx)
                    source = x + y == y + z
                    pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_linear=True,
                                       arena_solve_eqs_keep_others=True, arena_check=True,
                                       arena_hash_consing=shared)
                    goal = z3.Goal(proofs=proofs, ctx=ctx)
                    goal.add(source)
                    result = pipeline(goal)[0]
                    self.assertEqual(len(result), 1)
                    self.assertTrue(result[0].eq(x == z) or result[0].eq(z == x))
                    solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    solver.add(source)
                    self.assertEqual(solver.check(), z3.sat)
                    self.assertTrue(z3.is_true(solver.model().eval(source, model_completion=True)))
                    stats = dict(iter(solver.statistics()))
                    self.assertEqual(stats["arena-pipeline.linear-accepted"], 1)
                    self.assertEqual(stats["arena-pipeline.linear-equalities"], 1)
                    self.assertLess(stats["arena-pipeline.linear-gates-after"],
                                    stats["arena-pipeline.linear-gates-before"])
                    contradiction = x != z
                    unsat = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    unsat.add(source, contradiction)
                    self.assertEqual(unsat.check(), z3.unsat)
                    if proofs:
                        self.assertIsNotNone(unsat.proof())
                    else:
                        tracked = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                        tracked.set(unsat_core=True)
                        labels = z3.Bools("linear_sum_label linear_neq_label", ctx)
                        tracked.assert_and_track(source, labels[0])
                        tracked.assert_and_track(contradiction, labels[1])
                        self.assertEqual(tracked.check(), z3.unsat)
                        self.assertEqual({label.decl().name() for label in tracked.unsat_core()},
                                         {label.decl().name() for label in labels})

                    # Exercise reconstruction before linear planning and final extraction.
                    convert = z3.With(z3.Tactic("arena-pipeline", ctx), arena_linear=True,
                                      arena_check=True, arena_hash_consing=shared)
                    original = [v == x + y, w == v, z3.ULT(w - (z + y), x)]
                    sat = z3.Then(convert, z3.Tactic("smt", ctx)).solver()
                    sat.add(*original)
                    self.assertEqual(sat.check(), z3.sat)
                    self.assertTrue(all(z3.is_true(sat.model().eval(f, model_completion=True)) for f in original))

    def test_linear_pipeline_guard_and_limits(self):
        ctx = z3.Context()
        x, y, z, w = z3.BitVecs("linear_guard_x linear_guard_y linear_guard_z linear_guard_w", 8, ctx)
        source = x + y == y + z
        goal = z3.Goal(ctx=ctx)
        goal.add(source)
        baseline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_solve_eqs_keep_others=True)(goal)[0]
        for key in ("arena_linear_max_query_nodes", "arena_linear_max_form_entries",
                    "arena_linear_size_guard_max_bits"):
            pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_linear=True,
                               arena_solve_eqs_keep_others=True, arena_check=True, **{key: 1})
            result = pipeline(goal)[0]
            self.assertTrue(result.as_expr().eq(baseline.as_expr()))
            solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
            solver.add(source)
            self.assertEqual(solver.check(), z3.sat)
            stats = dict(iter(solver.statistics()))
            self.assertEqual(stats["arena-pipeline.linear-over-cap"], 1)
            self.assertEqual(stats.get("arena-pipeline.linear-accepted", 0), 0)
        pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_linear=True,
                           arena_solve_eqs_keep_others=True, arena_check=True)
        result = pipeline(goal)[0]
        before = BENCH.bitblast_metrics(z3, baseline, 5)
        after = BENCH.bitblast_metrics(z3, result, 5)
        self.assertEqual(before["status"], "ok")
        self.assertEqual(after["status"], "ok")
        self.assertLess(after["clauses"], before["clauses"])
        print("arena linear circuit/CNF:", json.dumps({
            phase: {key: data[key] for key in ("nodes", "edges", "clauses", "literals")}
            for phase, data in (("before", before), ("after", after))
        }, sort_keys=True))

        # A low-bit context can make a word-level improvement cost no fewer gates.
        one_bit = z3.Extract(0, 0, (x + y) - (z + w)) == 1
        solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
        solver.add(one_bit)
        self.assertEqual(solver.check(), z3.sat)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats.get("arena-pipeline.linear-accepted", 0), 0)
        shared_negative = [z3.ULT(x - z, w), z3.ULT(y - z, w), z3.ULT(w - z, x)]
        solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
        solver.add(*shared_negative)
        self.assertEqual(solver.check(), z3.sat)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats["arena-pipeline.linear-rejected"], 1)
        self.assertGreater(stats["arena-pipeline.linear-gates-after"],
                           stats["arena-pipeline.linear-gates-before"])

    def test_linear_pipeline_incremental(self):
        for proofs in (False, True):
            ctx = z3.Context(proof=proofs)
            x, y, z, w = z3.BitVecs("linear_scope_x linear_scope_y linear_scope_z linear_scope_w", 8, ctx)
            simplifier = z3.Simplifier("arena-pipeline", ctx).using_params(
                arena_linear=True, arena_check=True, arena_solve_eqs_keep_others=True)
            solver = simplifier.add(z3.Solver(ctx=ctx))
            retained = z3.ULT(x + y, w)
            source = x + y == y + z
            solver.add(retained)
            self.assertEqual(solver.check(), z3.sat)
            solver.push()
            solver.add(source)
            self.assertEqual(solver.check(), z3.sat)
            self.assertTrue(all(z3.is_true(solver.model().eval(f, model_completion=True))
                                for f in (retained, source)))
            solver.push()
            solver.add(x != z)
            self.assertEqual(solver.check(), z3.unsat)
            solver.pop()
            self.assertEqual(solver.check(), z3.sat)
            solver.pop()
            self.assertEqual(solver.check(), z3.sat)
            solver.add(z3.Not(source))
            self.assertEqual(solver.check(), z3.sat)

    def test_query_owned_lookahead(self):
        for proofs in (False, True):
            for shared in (False, True):
                with self.subTest(proofs=proofs, shared=shared):
                    ctx = z3.Context(proof=proofs)
                    x, y, z = z3.BitVecs("query_x query_y query_z", 8, ctx)
                    bound = z3.BitVec("query_bound", 4, ctx)
                    low = z3.Extract(3, 0, x + y)
                    narrow = z3.Extract(3, 0, x) + z3.Extract(3, 0, y)
                    source, expected = z3.ULT(low, bound), z3.Not(z3.ULE(bound, narrow))
                    baseline = z3.Not(z3.ULE(bound, low))
                    pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_query_lookahead=True,
                                       arena_lookahead=True, arena_check=True, arena_hash_consing=shared)
                    goal = z3.Goal(proofs=proofs, ctx=ctx)
                    goal.add(source)
                    result = pipeline(goal)
                    self.assertTrue(result[0][0].eq(expected))
                    fresh = pipeline(result[0])
                    self.assertTrue(fresh[0][0].eq(expected))
                    solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    solver.add(source)
                    self.assertEqual(solver.check(), z3.sat)
                    self.assertTrue(z3.is_true(solver.model().eval(source, model_completion=True)))
                    stats = dict(iter(solver.statistics()))
                    self.assertEqual(stats["arena-pipeline.lookahead-accepted"], 1)
                    self.assertEqual(stats["arena-pipeline.lookahead-completed"], 1)
                    self.assertLess(stats["arena-pipeline.lookahead-gates-after"],
                                    stats["arena-pipeline.lookahead-gates-before"])

                    retained = z3.UGT(x + y, z)
                    goal.add(retained)
                    result = pipeline(goal)
                    self.assertEqual(len(result[0]), 2)
                    self.assertTrue(result[0][0].eq(baseline) and result[0][1].eq(z3.Not(z3.ULE(x + y, z))))
                    solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    solver.add(source, retained)
                    self.assertEqual(solver.check(), z3.sat)
                    stats = dict(iter(solver.statistics()))
                    self.assertEqual(stats.get("arena-pipeline.lookahead-accepted", 0), 0)
                    self.assertGreater(stats["arena-pipeline.lookahead-rejected"], 0)

                    w = z3.BitVec("query_definition", 4, ctx)
                    original = [w == low, z3.ULT(w, bound), z3.Not(expected)]
                    unsat = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    unsat.add(*original)
                    self.assertEqual(unsat.check(), z3.unsat)
                    if proofs:
                        self.assertIsNotNone(unsat.proof())
                    else:
                        unsat = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                        unsat.set(unsat_core=True)
                        labels = z3.Bools("query_definition_label query_positive_label query_negative_label", ctx)
                        for formula, label in zip(original, labels):
                            unsat.assert_and_track(formula, label)
                        self.assertEqual(unsat.check(), z3.unsat)
                        self.assertEqual({label.decl().name() for label in unsat.unsat_core()},
                                         {label.decl().name() for label in labels})

    def test_query_lookahead_limits_and_circuit_metrics(self):
        ctx = z3.Context()
        x, y = z3.BitVecs("query_metrics_x query_metrics_y", 8, ctx)
        bound = z3.BitVec("query_metrics_bound", 4, ctx)
        source = z3.ULT(z3.Extract(3, 0, x + y), bound)
        expected = z3.Not(z3.ULE(bound, z3.Extract(3, 0, x) + z3.Extract(3, 0, y)))
        for key, value in (("arena_query_lookahead_max_trials", 0),
                           ("arena_query_lookahead_max_query_nodes", 1),
                           ("arena_lookahead_max_nodes", 1)):
            solver = z3.Then(z3.With(z3.Tactic("arena-pipeline", ctx), arena_query_lookahead=True,
                                     arena_check=True, **{key: value}), z3.Tactic("smt", ctx)).solver()
            solver.add(source)
            self.assertEqual(solver.check(), z3.sat)
            stats = dict(iter(solver.statistics()))
            self.assertEqual(stats["arena-pipeline.lookahead-trial-limit"], 1)
            self.assertEqual(stats.get("arena-pipeline.lookahead-accepted", 0), 0)
        pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_query_lookahead=True,
                           arena_query_lookahead_max_trials=1, arena_check=True)
        goal = z3.Goal(ctx=ctx)
        goal.add(source)
        result = pipeline(goal)
        self.assertTrue(result[0][0].eq(expected))
        solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
        solver.add(source)
        self.assertEqual(solver.check(), z3.sat)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats["arena-pipeline.lookahead-trial-limit"], 1)
        self.assertEqual(stats["arena-pipeline.lookahead-accepted"], 1)
        baseline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_check=True)(goal)[0]
        before = BENCH.bitblast_metrics(z3, baseline, 5)
        after = BENCH.bitblast_metrics(z3, result[0], 5)
        self.assertEqual(before["status"], "ok")
        self.assertEqual(after["status"], "ok")
        self.assertGreater(before["clauses"], 0)
        self.assertGreater(after["clauses"], 0)
        metrics = {phase: {key: data[key] for key in ("nodes", "edges", "clauses", "literals")}
                   for phase, data in (("before", before), ("after", after))}
        print("query lookahead circuit/CNF:", json.dumps(metrics, sort_keys=True))

    def test_query_lookahead_frozen_prefix(self):
        ctx = z3.Context()
        x, y, z = z3.BitVecs("query_prefix_x query_prefix_y query_prefix_z", 8, ctx)
        bound = z3.BitVec("query_prefix_bound", 4, ctx)
        retained = z3.UGT(x + y, z)
        source = z3.ULT(z3.Extract(3, 0, x + y), bound)
        narrow = z3.Extract(3, 0, x) + z3.Extract(3, 0, y)
        simplify = z3.Simplifier("arena-pipeline", ctx).using_params(arena_query_lookahead=True,
                                                                   arena_lookahead=True, arena_check=True)
        solver = simplify.add(z3.Solver(ctx=ctx))
        solver.add(retained)
        self.assertEqual(solver.check(), z3.sat)
        solver.add(source)
        self.assertEqual(solver.check(), z3.sat)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats.get("arena-pipeline.lookahead-accepted", 0), 0)
        self.assertGreater(stats["arena-pipeline.lookahead-rejected"], 0)
        self.assertTrue(all(z3.is_true(solver.model().eval(f, model_completion=True)) for f in (retained, source)))
        solver.push()
        solver.add(z3.Not(z3.ULT(narrow, bound)))
        self.assertEqual(solver.check(), z3.unsat)
        solver.pop()
        self.assertEqual(solver.check(), z3.sat)

    def test_goal_owned_pipeline(self):
        for proofs in (False, True):
            for shared in (False, True):
                with self.subTest(proofs=proofs, shared=shared):
                    ctx = z3.Context(proof=proofs)
                    a, b, c, d, w, v = z3.BitVecs("pipeline_a pipeline_b pipeline_c pipeline_d pipeline_w pipeline_v", 8, ctx)
                    predicate = z3.Function("pipeline_p", z3.BitVecSort(8, ctx), z3.BoolSort(ctx))
                    declarations = {variable.decl().name(): variable for variable in (a, b, c, d, w, v)}
                    declarations["pipeline_p"] = predicate
                    original = z3.parse_smt2_string("""
                        (assert (= pipeline_w pipeline_v))
                        (assert (= pipeline_v (bvadd pipeline_a pipeline_b)))
                        (assert (pipeline_p (bvadd pipeline_w pipeline_c)))
                        (assert (pipeline_p (bvadd pipeline_a pipeline_b pipeline_d)))
                    """, decls=declarations, ctx=ctx)
                    pipeline = z3.With(z3.Tactic("arena-pipeline", ctx), arena_check=True,
                                       arena_hash_consing=shared)
                    goal = z3.Goal(proofs=proofs, ctx=ctx)
                    goal.add(original)
                    result = pipeline(goal)
                    self.assertEqual(len(result), 1)
                    self.assertEqual(len(result[0]), 2)
                    for expected in (predicate((a + b) + c), predicate((a + b) + d)):
                        self.assertTrue(any(formula.eq(expected) for formula in result[0]))
                    solver = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    solver.add(original)
                    self.assertEqual(solver.check(), z3.sat)
                    model = solver.model()
                    self.assertTrue(all(z3.is_true(model.eval(formula, model_completion=True)) for formula in original))
                    stats = dict(iter(solver.statistics()))
                    self.assertEqual(stats["arena-pipeline.imports"], len(original))
                    self.assertEqual(stats["arena-pipeline.sharing-completed"], 1)
                    self.assertGreater(stats["arena-pipeline.sharing-steps"], 0)
                    self.assertGreater(stats["arena-pipeline.materializations"], 0)
                    self.assertGreater(stats["arena-pipeline.peak-query-nodes"], 0)

                    contradiction = z3.Not(predicate(a + b + c))
                    unsat = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                    unsat.add(*original, contradiction)
                    self.assertEqual(unsat.check(), z3.unsat)
                    if proofs:
                        self.assertIsNotNone(unsat.proof())
                    else:
                        tracked = z3.Then(pipeline, z3.Tactic("smt", ctx)).solver()
                        tracked.set(unsat_core=True)
                        labels = z3.Bools("pipeline_l0 pipeline_l1 pipeline_l2 pipeline_l3 pipeline_l4", ctx)
                        for formula, label in zip(list(original) + [contradiction], labels):
                            tracked.assert_and_track(formula, label)
                        self.assertEqual(tracked.check(), z3.unsat)
                        core = {label.decl().name() for label in tracked.unsat_core()}
                        self.assertLessEqual({"pipeline_l0", "pipeline_l1", "pipeline_l2", "pipeline_l4"}, core)
                        self.assertLessEqual(core, {label.decl().name() for label in labels})

    def test_pipeline_admission_and_trial_limit(self):
        ctx = z3.Context()
        x = z3.Int("pipeline_x", ctx)
        bound = z3.Int("pipeline_bound", ctx)
        quantified = z3.ForAll([bound], bound + 1 > bound)
        goal = z3.Goal(ctx=ctx)
        goal.add(x + 0 == 3, quantified)
        result = z3.With(z3.Tactic("arena-pipeline", ctx), arena_check=True)(goal)
        self.assertEqual(len(result), 1)
        self.assertEqual(len(result[0]), len(goal))
        self.assertTrue(all(result[0][i].eq(goal[i]) for i in range(len(goal))))
        solver = z3.Then(z3.Tactic("arena-pipeline", ctx), z3.Tactic("smt", ctx)).solver()
        solver.add(*goal)
        self.assertEqual(solver.check(), z3.sat)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats["arena-pipeline.skipped"], 1)
        self.assertEqual(stats.get("arena-pipeline.imports", 0), 0)

        solver = z3.Then(z3.With(z3.Tactic("arena-pipeline", ctx), arena_max_trials=0,
                                 arena_check=True), z3.Tactic("smt", ctx)).solver()
        solver.add(x == 3, x > 0)
        self.assertEqual(solver.check(), z3.sat)
        self.assertEqual(solver.model().eval(x).as_long(), 3)
        stats = dict(iter(solver.statistics()))
        self.assertEqual(stats["arena-pipeline.sharing-trial-limit"], 1)
        self.assertEqual(stats.get("arena-pipeline.sharing-completed", 0), 0)
        self.assertEqual(stats.get("arena-pipeline.sharing-trials", 0), 0)

    def test_pipeline_incremental_simplifier(self):
        ctx = z3.Context()
        x, y = z3.Ints("pipeline_incremental_x pipeline_incremental_y", ctx)
        simplify = z3.Simplifier("arena-pipeline", ctx).using_params(arena_check=True)
        solver = simplify.add(z3.Solver(ctx=ctx))
        solver.add(x == y + 1, y == 3)
        self.assertEqual(solver.check(), z3.sat)
        self.assertEqual(solver.model().eval(x).as_long(), 4)
        solver.push()
        solver.add(x != 4)
        self.assertEqual(solver.check(), z3.unsat)
        solver.pop()
        self.assertEqual(solver.check(), z3.sat)
        self.assertEqual(solver.model().eval(x).as_long(), 4)
        solver.add(y > 3)
        self.assertEqual(solver.check(), z3.unsat)

    def test_strict_native_admission(self):
        executable = ROOT / "build" / ("test-z3.exe" if os.name == "nt" else "test-z3")
        if not executable.is_file():
            self.skipTest("strict native admission requires the test-z3 build target")
        atom = dict(sort="Bool", op="symbol", name="admission_p", args=[])
        source = dict(sort="Bool", op="not", args=[dict(sort="Bool", op="not", args=[atom])])
        with TemporaryDirectory() as directory:
            env = dict(os.environ, Z3_ARENA_ADMISSION_DIR=directory)
            result = subprocess.run([str(executable), "rewrite_arena"], env=env, capture_output=True,
                                    text=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            files = sorted(Path(directory).glob("*.json"))
            self.assertEqual(len(files), 8)
            for path in files:
                transcript = json.loads(path.read_text())
                if path.name.startswith("bv-"):
                    x = dict(sort=3, op="symbol", name="admission_x", args=[])
                    zero, three = [dict(sort=3, op="value", value=v, args=[]) for v in (0, 3)]
                    addition = dict(sort=3, op="bvadd", args=[x, zero])
                    equation = dict(sort="Bool", op="=", args=[addition, three])
                    output = equation if "identity" in path.name else dict(sort="Bool", op="=", args=[x, three])
                    bindings = dict(inputs=[equation], outputs=[output])
                else:
                    bindings = dict(inputs=[atom if path.name.startswith("identity") else source], outputs=[atom])
                truth = dict(sort="Bool", op="true", args=[])
                bindings["inputs"].append(truth)
                bindings["outputs"].append(truth)
                births = [e["id"] for e in transcript["events"] if e["kind"] == "define"]
                self.assertTrue(any(right > left + 1 for left, right in zip(births, births[1:])))
                self.assertEqual(ADMISSION.check(transcript, bindings)["unchecked"], 0)
                bad = copy.deepcopy(transcript)
                bad["outputs"][0] = 1000000
                with self.assertRaises(ADMISSION.Rejected):
                    ADMISSION.check(bad, bindings)
                wrong = copy.deepcopy(bindings)
                wrong["inputs"][0]["op"] = "false"
                with self.assertRaises(ADMISSION.Rejected):
                    ADMISSION.check(transcript, wrong)

    def test_strict_admission_corruptions(self):
        def atom(name, sort="Bool"):
            return dict(sort=sort, op="symbol", name=name, args=[])

        p = atom("p")
        transcript = dict(format="z3-arena-admission-v1", outputs=[1], events=[
            dict(kind="define", id=1, **p), dict(kind="root", slot=0, node=1)])
        bindings = dict(inputs=[p], outputs=[p])
        self.assertEqual(ADMISSION.check(transcript, bindings)["status"], "ACCEPT")
        corruptions = [
            [dict(kind="define", id=1, **p)],  # handle reuse
            [dict(kind="root", slot=1, node=999)],  # stale handle
            [dict(kind="define", id=2, sort="Bool", op="not", args=[1]),
             dict(kind="replace", **{"from": 1, "to": 2})],  # false equality
            [dict(kind="define", id=2, sort=3, op="value", value=0, args=[]),
             dict(kind="replace", **{"from": 1, "to": 2})],  # wrong sort
            [dict(kind="define", id=2, sort=2, op="value", value=4, args=[])],  # width
            [dict(kind="define", id=2, sort="Bool", op="unlogged", args=[1])],
            [dict(kind="remove", slot=0)],  # missing reconstruction
            [dict(kind="define", id=2, **p),
             dict(kind="replace", **{"from": 2, "to": 1})],  # dormant source
        ]
        for extra in corruptions:
            with self.subTest(extra=extra):
                bad = copy.deepcopy(transcript)
                bad["events"].extend(extra)
                with self.assertRaises(ADMISSION.Rejected):
                    ADMISSION.check(bad, bindings)
        bad = dict(format="z3-arena-admission-v1", outputs=[1], events=[
            dict(kind="define", id=1, **p),
            dict(kind="define", id=2, sort="Bool", op="not", args=[1]),
            dict(kind="define", id=3, sort="Bool", op="not", args=[2]),
            dict(kind="root", slot=0, node=3),
            dict(kind="replace", **{"from": 3, "to": 1}),
            dict(kind="define", id=4, sort="Bool", op="not", args=[2])])
        negated = dict(sort="Bool", op="not", args=[p])
        original = dict(sort="Bool", op="not", args=[negated])
        with self.assertRaisesRegex(ADMISSION.Rejected, "dead-node resurrection"):
            ADMISSION.check(bad, dict(inputs=[original], outputs=[p]))

    def test_strict_admission_reconstruction(self):
        atom = lambda name: dict(sort="Bool", op="symbol", name=name, args=[])
        x, y, z = [atom(name) for name in ("x", "y", "z")]
        eq = lambda a, b: dict(sort="Bool", op="=", args=[a, b])
        transcript = dict(format="z3-arena-admission-v1", outputs=[], reconstruction=["y", "x"], events=[
            dict(kind="define", id=1, **x), dict(kind="define", id=2, **y),
            dict(kind="define", id=3, **z),
            dict(kind="define", id=4, sort="Bool", op="=", args=[1, 2]),
            dict(kind="define", id=5, sort="Bool", op="=", args=[2, 3]),
            dict(kind="root", slot=0, node=4), dict(kind="root", slot=1, node=5),
            dict(kind="remove", slot=0, variable=1, term=2),
            dict(kind="remove", slot=1, variable=2, term=3)])
        bindings = dict(inputs=[eq(x, y), eq(y, z)], outputs=[])
        self.assertEqual(ADMISSION.check(transcript, bindings)["drops"], 2)
        for order in ([], ["x", "y"]):
            bad = dict(transcript, reconstruction=order)
            with self.assertRaises(ADMISSION.Rejected):
                ADMISSION.check(bad, bindings)

    def test_quality_edge_regression(self):
        before = dict(nodes=1025, edges=1024, bv_gate_estimate=4096)
        after = dict(nodes=1024, edges=66048, bv_gate_estimate=522240)
        self.assertIn("edges", BENCH.quality_regressions(before, after))
        p = z3.Bool("metric_p")
        root = z3.Not(p)
        self.assertEqual(BENCH.dag_metrics([root, root])["edges"], 1)

    def test_pinned_rule_reference_comparison(self):
        x = z3.BitVec("reference_x", 4)
        original, arena = z3.Goal(), z3.Goal()
        original.add(x + 0 == 1)
        arena.add(x == 1)
        text = "(declare-const reference_x (_ BitVec 4))(assert (= reference_x #x1))"
        entry = dict(status="ok", engine="reference-fixture", commit="0" * 40, rules=["bv.add_zero"],
                     policy="dag-aware", output_smt2=text, output_sha256=hashlib.sha256(text.encode()).hexdigest())
        self.assertEqual(BENCH.compare_reference(z3, original, arena, entry, True, 5)["status"], "same")
        entry["policy"] = "legacy-flat"
        result = BENCH.compare_reference(z3, original, arena, entry, True, 5)
        self.assertEqual((result["status"], result["equivalence"]), ("intentional_policy_difference", "unsat"))
        self.assertEqual(BENCH.compare_reference(z3, original, arena, None, True, 5)["status"], "unsupported")
        entry["output_sha256"] = "corrupt"
        with self.assertRaisesRegex(RuntimeError, "reference output hash mismatch"):
            BENCH.compare_reference(z3, original, arena, entry, True, 5)

    def test_nested_regex_union(self):
        for proofs in (False, True):
            ctx = z3.Context(proof=proofs)
            regex = z3.ReSort(z3.StringSort(ctx))
            r, q, v = z3.Consts("regex_r regex_q regex_v", regex)
            text = z3.String("regex_text", ctx)
            cases = (
                z3.Star(z3.Union(z3.Union(z3.Star(r), q), z3.Plus(v))),
                z3.Star(z3.Union(z3.Union(r, q), v)),
                z3.Star(z3.Union(z3.Union(z3.Star(r), r), z3.Plus(v))),
            )
            for sharing in (False, True):
                tactic = z3.With(z3.Tactic("arena-simplify", ctx=ctx), arena_hash_consing=sharing)
                for source in cases:
                    with self.subTest(proofs=proofs, sharing=sharing, source=source):
                        goal = z3.Goal(ctx=ctx)
                        goal.add(z3.InRe(text, source))
                        result = tactic(goal)[0].as_expr()
                        # Symbolic regex variables are outside the SMT string solver's
                        # supported fragment. Instantiate languages independently.
                        languages = (z3.Re("a", ctx), z3.Union(z3.Re("", ctx), z3.Re("b", ctx)),
                                     z3.Range("a", "c", ctx))
                        instantiated = z3.substitute(z3.Xor(goal.as_expr(), result),
                                                     *zip((r, q, v), languages))
                        solver = z3.Solver(ctx=ctx)
                        solver.set(timeout=5000)
                        solver.add(instantiated)
                        self.assertEqual(solver.check(), z3.unsat)

    def test_shared_sum_dag_growth(self):
        for proofs in (False, True):
            ctx = z3.Context(proof=proofs)
            for sharing in (False, True):
                for dag_aware in (False, True):
                    for size in (16, 64):
                        xs = " ".join(f"x{i}" for i in range(size))
                        declarations = "".join(f"(declare-const {name}{i} (_ BitVec 8))"
                                               for name in ("x", "y") for i in range(size))
                        text = (declarations + "(declare-fun P ((_ BitVec 8)) Bool)"
                                f"(define-fun s () (_ BitVec 8) (bvadd {xs}))" +
                                "".join(f"(assert (P (bvadd s y{i})))" for i in range(size)))
                        goal = z3.Goal(ctx=ctx)
                        goal.add(*z3.parse_smt2_string(text, ctx=ctx))
                        result = z3.With(z3.Tactic("arena-simplify", ctx=ctx),
                                         arena_hash_consing=sharing, arena_dag_aware=dag_aware)(goal)[0]
                        edges = BENCH.dag_metrics(result)["edges"]
                        if dag_aware:
                            self.assertLessEqual(edges, 5 * size)
                        else:
                            self.assertGreaterEqual(edges, size * size)
                        solver = z3.Solver(ctx=ctx)
                        solver.set(timeout=5000)
                        solver.add(z3.Xor(goal.as_expr(), result.as_expr()))
                        self.assertEqual(solver.check(), z3.unsat)

    def test_shared_ac_prefix_and_product(self):
        size = 32
        for operation in ("bvadd", "bvmul"):
            declarations = "".join(f"(declare-const {name}{i} (_ BitVec 8))"
                                   for name in ("x", "y") for i in range(size))
            declarations += "(declare-fun P ((_ BitVec 8)) Bool)"
            fan = (declarations + f"(define-fun s () (_ BitVec 8) ({operation} " +
                   " ".join(f"x{i}" for i in range(size)) + "))" +
                   "".join(f"(assert (P ({operation} s y{i})))" for i in range(size)))
            prefix = declarations + "(define-fun s0 () (_ BitVec 8) x0)"
            prefix += "".join(f"(define-fun s{i} () (_ BitVec 8) ({operation} s{i-1} x{i}))"
                              for i in range(1, size))
            prefix += "".join(f"(assert (P ({operation} s{i} y{i})))" for i in range(size))
            for shape in (fan, prefix):
                for proofs in (False, True):
                    ctx = z3.Context(proof=proofs)
                    goal = z3.Goal(ctx=ctx)
                    goal.add(*z3.parse_smt2_string(shape, ctx=ctx))
                    for sharing in (False, True):
                        result = z3.With(z3.Tactic("arena-simplify", ctx=ctx),
                                         arena_hash_consing=sharing)(goal)[0]
                        self.assertLessEqual(BENCH.dag_metrics(result)["edges"], 8 * size)
                        # Re-import must not unlock an expanding associative pass.
                        again = z3.With(z3.Tactic("arena-simplify", ctx=ctx),
                                        arena_hash_consing=sharing)(result)[0]
                        self.assertEqual(BENCH.dag_metrics(result), BENCH.dag_metrics(again))
                        solver = z3.Solver(ctx=ctx)
                        solver.set(timeout=5000)
                        solver.add(z3.Xor(goal.as_expr(), result.as_expr()))
                        self.assertEqual(solver.check(), z3.unsat)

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
                               timeout=5, verify_timeout=5, emit_gaps=None, bitblast_metrics=True,
                               solver_seeds=[0, 1])
        record = BENCH.compare_file(args)
        self.assertEqual(record["status"], "ok")
        self.assertTrue(record["lookahead"])
        self.assertEqual(set(record["equivalence"].values()), {"unsat"})
        self.assertEqual(record["bitblast"]["arena"]["status"], "ok")
        self.assertIn("clauses", record["bitblast"]["arena"])
        self.assertGreater(record["peak_process_memory_bytes"], 0)
        self.assertGreater(record["arena_counters"]["arena.allocations"], 0)
        self.assertEqual(set(record["seed_checks"]["arena"]), {"0", "1"})
        self.assertEqual(len(record["options_sha256"]), 64)
        solver = z3.Then(z3.With(z3.Tactic("arena-simplify"), arena_lookahead=True), z3.Tactic("smt")).solver()
        solver.add(source != 0)
        self.assertEqual(solver.check(), z3.unsat)
        self.assertGreater(solver.statistics().get_key_value("arena-lookahead.accepted"), 0)

    def test_hash_consing_and_check_parameters(self):
        for proofs in (False, True):
            ctx = z3.Context(proof=proofs)
            x = z3.BitVec("hash_consing_x", 4, ctx)
            y = z3.BitVec("hash_consing_y", 4, ctx)
            q = z3.BitVec("hash_consing_q", 8, ctx)
            zero = z3.BitVecVal(0, 4, ctx)
            goal = z3.Goal(ctx=ctx)
            goal.add(q == (z3.Concat(zero, x) & z3.Concat(y, zero)))
            for sharing in (False, True):
                for checking in (False, True):
                    with self.subTest(proofs=proofs, hash_consing=sharing, checking=checking):
                        tactic = z3.With(z3.Tactic("arena-simplify", ctx=ctx),
                                         arena_hash_consing=sharing, arena_check=checking, arena_lookahead=True)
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
            for status, growth, expected in (("unsat", False, 0), ("unknown", False, 1), ("unsat", True, 1)):
                with self.subTest(equivalence=status, growth=growth):
                    record = dict(status="ok", logic="QF_BV", legacy_gap=0, arena_opportunity=0,
                                  quality_regressions={"edges": {"before": 4, "after": 8}} if growth else {},
                                  equivalence={name: status for name in
                                               ("arena", "legacy", "arena_after_legacy", "legacy_after_arena")})
                    worker = SimpleNamespace(returncode=0, stdout=json.dumps(record), stderr="")
                    with patch.object(BENCH.sys, "argv", ["arena_bench.py", str(path), "--gate-quality"]), \
                         patch.object(BENCH, "library_digest", return_value="test"), \
                         patch.object(BENCH.subprocess, "run", return_value=worker), \
                         redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                        self.assertEqual(BENCH.main(), expected)

    def test_proofs_and_unsat_cores(self):
        for proofs in (False, True):
            with self.subTest(proofs=proofs):
                ctx = z3.Context(proof=proofs)
                x = z3.Int("arena_core_x", ctx)
                simplify = z3.With(z3.Tactic("arena-simplify", ctx=ctx), arena_check=True)
                solver = z3.Then(simplify, z3.Tactic("smt", ctx=ctx)).solver()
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
