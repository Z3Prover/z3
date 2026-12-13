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
