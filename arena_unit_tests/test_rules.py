"""One actual native-proof/Pulse replay regression per ArenaCertified matrix row.

Run extract and pulse first, then execute this suite in Linux/WSL. PARTIAL
outcomes test structural replay and the measured pending baseline, not semantic
certification. Known native bugs are expected failures, not passing rewrites.
"""

import json
import copy
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
import tempfile
from types import SimpleNamespace
from threading import Barrier, Event
import unittest
from unittest.mock import patch

import run


FIXTURES, UNAVAILABLE = run.load_fixtures()
ROWS = run.matrix_rows(run.REPORT.read_text(encoding="utf-8"))


class CommandTiming(unittest.TestCase):
    def test_receipt_and_output_survive_success_and_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            for code in (0, 3):
                with self.subTest(returncode=code):
                    log = Path(directory) / f"command-{code}.log"
                    args = [sys.executable, "-c",
                            f"print('timing evidence'); raise SystemExit({code})"]
                    if code:
                        with self.assertRaisesRegex(RuntimeError, r"Command failed \(3\)"):
                            run.command(args, log=log)
                    else:
                        self.assertIn("timing evidence", run.command(args, log=log))
                    self.assertIn("timing evidence", log.read_text(encoding="utf-8"))
                    receipt = json.loads(log.with_name(log.name + ".timing.json").read_text())
                    self.assertEqual(receipt["returncode"], code)
                    self.assertGreaterEqual(receipt["seconds"], 0)
                    self.assertEqual(receipt["program"], Path(sys.executable).name)
                    self.assertTrue(receipt["started_at"])


class ParallelVerification(unittest.TestCase):
    dependencies = ("A.fst.checked: A.fst fstar/Base.fsti.checked\n"
                    "B.fst.checked: B.fst\nC.fst.checked: C.fst A.fst.checked\n")

    def checks(self):
        return [(Path(name + ".fst"), name + ".log", []) for name in ("C", "B", "A")]

    def test_independent_checks_overlap_and_release_dependents(self):
        together, parent, child = Barrier(2), Event(), Event()

        def verify(arguments, **kwargs):
            if "--dep" in arguments:
                return self.dependencies
            name = arguments[-1].stem
            if name in ("A", "B"):
                together.wait(timeout=10)
            if name == "A":
                parent.set()
            elif name == "B":
                self.assertTrue(child.wait(timeout=10))
            else:
                self.assertTrue(parent.is_set())
                child.set()

        with tempfile.TemporaryDirectory() as output, patch.object(run, "command", side_effect=verify):
            run.verify_fixtures(["fstar"], self.checks(), Path(output), 2)

    def test_failed_check_blocks_dependents(self):
        started = []

        def verify(arguments, **kwargs):
            if "--dep" in arguments:
                return self.dependencies
            started.append(arguments[-1].stem)
            if arguments[-1].stem == "A":
                raise RuntimeError("proof failed")

        with tempfile.TemporaryDirectory() as output, patch.object(run, "command", side_effect=verify):
            with self.assertRaisesRegex(RuntimeError, "proof failed"):
                run.verify_fixtures(["fstar"], self.checks(), Path(output), 2)
        self.assertNotIn("C", started)

    def test_missing_dependency_rules_fail_closed(self):
        with tempfile.TemporaryDirectory() as output, patch.object(run, "command", return_value=""):
            with self.assertRaisesRegex(RuntimeError, "Missing fixture dependency rules"):
                run.verify_fixtures(["fstar"], self.checks(), Path(output), 2)

    def test_unselected_local_fixture_dependency_fails_before_verification(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            (output / "Missing.fst").write_text("module Missing\n")
            dependencies = self.dependencies.replace(
                "A.fst.checked: A.fst", "A.fst.checked: A.fst Missing.fst.checked")
            with patch.object(run, "HERE", output), \
                 patch.object(run, "command", return_value=dependencies) as command:
                with self.assertRaisesRegex(RuntimeError, "Unselected fixture dependencies: Missing.fst"):
                    run.verify_fixtures(["fstar"], self.checks(), output, 2)
            self.assertEqual(command.call_count, 1)

    def test_dependency_scan_uses_only_source_search_options(self):
        common = ["fstar", "--cache_checked_modules", "--cache_dir", "cache", "--include", "sources"]

        def verify(arguments, **kwargs):
            if "--dep" in arguments:
                self.assertEqual(arguments[:5], ["fstar", "--include", "sources", "--dep", "full"])
                self.assertNotIn("--cache_checked_modules", arguments)
                self.assertNotIn("--cache_dir", arguments)
                return self.dependencies
            self.assertEqual(arguments[:len(common)], common)

        with tempfile.TemporaryDirectory() as output, patch.object(run, "command", side_effect=verify):
            run.verify_fixtures(common, self.checks(), Path(output), 2)


class VerificationMirror(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.source = Path(directory.name) / "source"
        self.mirror = Path(directory.name) / "mirror"
        (self.source / "theory").mkdir(parents=True)
        self.path = self.source / "theory" / "Proof.fst"
        self.path.write_bytes(b"module Proof\n")
        self.hashes = {"theory/Proof.fst": run.sha256(self.path)}

    def test_preserves_bytes_and_replaces_tampered_copy(self):
        run.mirror_verification_sources(self.source, self.mirror, self.hashes)
        mirrored = self.mirror / "theory" / "Proof.fst"
        self.assertEqual(mirrored.read_bytes(), self.path.read_bytes())
        timestamp = mirrored.stat().st_mtime_ns
        run.mirror_verification_sources(self.source, self.mirror, self.hashes)
        self.assertEqual(mirrored.stat().st_mtime_ns, timestamp)
        mirrored.write_bytes(b"tampered")
        run.mirror_verification_sources(self.source, self.mirror, self.hashes)
        self.assertEqual(run.sha256(mirrored), self.hashes["theory/Proof.fst"])

    def test_rejects_source_changed_after_hashing(self):
        self.path.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "source changed"):
            run.mirror_verification_sources(self.source, self.mirror, self.hashes)

    def test_removes_stale_sources_without_removing_other_artifacts(self):
        self.mirror.mkdir()
        (self.mirror / "Stale.fsti").write_bytes(b"stale")
        retained = self.mirror / "verification.log"
        retained.write_bytes(b"retained")
        run.mirror_verification_sources(self.source, self.mirror, self.hashes)
        self.assertFalse((self.mirror / "Stale.fsti").exists())
        self.assertEqual(retained.read_bytes(), b"retained")

    def test_rejects_paths_outside_the_selected_tree(self):
        with self.assertRaisesRegex(ValueError, "escapes its directory"):
            run.mirror_verification_sources(self.source, self.mirror, {"../outside.fst": "unused"})

    def test_dependency_discovery_snapshot_refreshes_registered_sources(self):
        helper = SimpleNamespace(source_directories=lambda source: [source / "theory"])
        (self.source / "theory" / "notes.txt").write_bytes(b"not a proof source")
        with patch.dict(sys.modules, {"checker_scope": helper}):
            run.stage_checker_sources(self.source, self.mirror)
            self.assertEqual((self.mirror / "theory" / "Proof.fst").read_bytes(), self.path.read_bytes())
            self.assertFalse((self.mirror / "theory" / "notes.txt").exists())
            self.path.write_bytes(b"module Proof\nlet changed = true\n")
            run.stage_checker_sources(self.source, self.mirror)
            self.assertEqual((self.mirror / "theory" / "Proof.fst").read_bytes(), self.path.read_bytes())
            self.path.unlink()
            run.stage_checker_sources(self.source, self.mirror)
            self.assertFalse((self.mirror / "theory" / "Proof.fst").exists())


class ProductionCache(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.source = self.directory / "source"
        (self.source / "fstar").mkdir(parents=True)
        self.proof = self.source / "fstar" / "Proof.fst"
        self.proof.write_bytes(b"module Proof\n")
        self.smt = self.directory / "smt"
        self.smt.write_bytes(b"test backend")
        self.fstar_version = "test F* version"
        self.verifications = []
        self.fail_verification = False
        helper = SimpleNamespace(
            source_directories=lambda source: [source],
            dependency_command=lambda *args: [],
            verification_closure=lambda *args: {"Proof.fst"})
        self.addCleanup(setattr, sys, "path", sys.path[:])
        for context in (patch.object(run, "ROOT", self.source),
                        patch.object(sys, "platform", "linux"),
                        patch.dict(sys.modules, {"checker_scope": helper}),
                        patch.object(run, "command", side_effect=self.command)):
            context.start()
            self.addCleanup(context.stop)
        self.original = self.arguments("original")
        self.provenance, _ = run.prepare(self.original)
        self.original_stamp = (self.original.cache / "arena-dependencies.json").read_bytes()

    def arguments(self, name):
        return SimpleNamespace(
            output=self.directory / name,
            cache=self.directory / name / "dependencies", jobs=2,
            fstar=self.directory / "fstar.exe", smt=self.smt)

    def command(self, arguments, **kwargs):
        if "--version" in arguments:
            return "Z3 version 5.5.0" if arguments[0] == self.smt else self.fstar_version
        self.verifications.append(arguments)
        if self.fail_verification:
            raise RuntimeError("test verification failed")
        cache = Path(arguments[arguments.index("--cache-dir") + 1])
        (cache / "Proof.fst.checked").write_bytes(b"unit-test checked fixture")

    def relocated(self, name):
        args = self.arguments(name)
        shutil.copytree(self.original.cache, args.cache)
        return args

    def test_relocation_retains_checked_bytes_and_original_proof_time(self):
        args = self.relocated("relocated")
        checked = run.sha256(args.cache / "Proof.fst.checked")
        provenance, _ = run.prepare(args)
        stamp = json.loads((args.cache / "arena-dependencies.json").read_text())
        self.assertEqual(len(self.verifications), 1)
        self.assertEqual(provenance, self.provenance)
        self.assertEqual(run.sha256(args.cache / "Proof.fst.checked"), checked)
        self.assertEqual(stamp["identity"]["verification_directory"],
                         str(args.cache / "arena-production-sources"))
        self.assertEqual(stamp["retained_verification_directory"],
                         str(self.original.cache / "arena-production-sources"))
        self.assertEqual((self.original.cache / "arena-dependencies.json").read_bytes(),
                         self.original_stamp)

    def test_changed_sources_tools_or_checked_files_require_verification(self):
        for mutation in ("source", "smt", "fstar", "checked", "missing"):
            with self.subTest(mutation=mutation):
                args = self.relocated("changed-" + mutation)
                self.proof.write_bytes(b"module Proof\n")
                self.smt.write_bytes(b"test backend")
                self.fstar_version = "test F* version"
                if mutation == "source":
                    self.proof.write_bytes(b"module Proof\nlet changed = true\n")
                elif mutation == "smt":
                    self.smt.write_bytes(b"changed backend")
                elif mutation == "fstar":
                    self.fstar_version = "changed F* version"
                elif mutation == "checked":
                    (args.cache / "Proof.fst.checked").write_bytes(b"changed checked file")
                else:
                    (args.cache / "Proof.fst.checked").unlink()
                before = len(self.verifications)
                run.prepare(args)
                self.assertEqual(len(self.verifications), before + 1)
                stamp = json.loads((args.cache / "arena-dependencies.json").read_text())
                self.assertNotIn("retained_verification_directory", stamp)

    def test_failed_reverification_does_not_replace_original_stamp(self):
        args = self.relocated("failure")
        (args.cache / "Proof.fst.checked").write_bytes(b"changed checked file")
        self.fail_verification = True
        with self.assertRaisesRegex(RuntimeError, "test verification failed"):
            run.prepare(args)
        self.assertEqual((args.cache / "arena-dependencies.json").read_bytes(),
                         self.original_stamp)


class ControlRegistration(unittest.TestCase):
    def test_overlapping_groups_are_rejected_without_losing_controls(self):
        controls = {}
        with patch.object(run, "CONTROLS", controls):
            run.add_controls({1: ("field_accept", 0)})
            run.add_controls({2: ("sequence_accept", 0)})
            with self.assertRaisesRegex(ValueError, "Duplicate replay control IDs"):
                run.add_controls({1: ("bv_reject", 1), 3: ("new_control", 0)})
        self.assertEqual(controls, {1: ("field_accept", 0), 2: ("sequence_accept", 0)})


class GroupedContextReplay(unittest.TestCase):
    def test_typed_value_keeps_only_its_complete_fixture_closure(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            case = dict(row=1124, id="r1124", status="PASS", artifacts_sha256={}, options="")
            (output / "extracted.json").write_text(json.dumps(dict(cases=[case])))
            fragment = output / "fixture.fst.inc"
            fragment.write_text("")
            args = SimpleNamespace(output=output, cache=output / "cache",
                                   fstar=Path("fstar"), smt=Path("z3"), jobs=2,
                                   acceptance_family="typed-value")
            with patch.object(run.sys, "platform", "linux"), \
                 patch.dict(sys.modules, checker_scope=SimpleNamespace(include_arguments=lambda _: [])), \
                 patch.object(run, "validate_sources"), \
                 patch.object(run, "validate_artifact", return_value=fragment), \
                 patch.object(run, "prepare", return_value=({}, "5.5.0")), \
                 patch.object(run, "verify_fixtures", side_effect=RuntimeError("captured")) as verify:
                with self.assertRaisesRegex(RuntimeError, "^captured$"):
                    run.pulse(args)
            names = [path.name for path, _, _ in verify.call_args.args[1]]
            self.assertEqual(set(names), {"ArenaReplay.fst", "ArenaContextReplay.fst",
                                         "ArenaModelValueTests.fst", "ArenaValueTests.fst",
                                         "ArenaCases.fst"})
            self.assertLess(names.index("ArenaModelValueTests.fst"), names.index("ArenaValueTests.fst"))

    def test_scoped_global_controls_keep_the_full_fixture_closure(self):
        for family, row in (("bv-nand-nor", 340), ("sequence-replacement-length", 593)):
            with self.subTest(family=family), tempfile.TemporaryDirectory() as directory:
                output = Path(directory)
                case = dict(row=row, id=str(row), status="PASS", artifacts_sha256={}, options="")
                (output / "extracted.json").write_text(json.dumps(dict(cases=[case])))
                fragment = output / "fixture.fst.inc"
                fragment.write_text("")
                args = SimpleNamespace(output=output, cache=output / "cache",
                                       fstar=Path("fstar"), smt=Path("z3"), jobs=2,
                                       acceptance_family=family)
                with patch.object(run.sys, "platform", "linux"), \
                     patch.dict(sys.modules, checker_scope=SimpleNamespace(include_arguments=lambda _: [])), \
                     patch.object(run, "validate_sources"), \
                     patch.object(run, "validate_artifact", return_value=fragment), \
                     patch.object(run, "prepare", return_value=({}, "5.5.0")), \
                     patch.object(run, "verify_fixtures", side_effect=RuntimeError("generated")) as verify:
                    with self.assertRaisesRegex(RuntimeError, "^generated$"):
                        run.pulse(args)
                selected = {path.name for path, _, _ in verify.call_args.args[1]}
                self.assertTrue({"ArenaControls.fst", "ArenaBvBitwiseTests.fst",
                                 "ArenaSeqDecimalTests.fst", "ArenaSequenceEqualityTests.fst",
                                 "ArenaSequenceReplacementTests.fst",
                                 "ArenaSequenceSearchExtendedTests.fst"} <= selected)

    def test_scoped_global_controls_keep_complete_fixture_dependencies(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            case = dict(row=593, id="r0593", status="PASS", artifacts_sha256={}, options="")
            (output / "extracted.json").write_text(json.dumps(dict(cases=[case])))
            fragment = output / "fixture.fst.inc"
            fragment.write_text("")
            args = SimpleNamespace(output=output, cache=output / "cache",
                                   fstar=Path("fstar"), smt=Path("z3"), jobs=2,
                                   acceptance_family="sequence-replacement-length")
            with patch.object(run.sys, "platform", "linux"), \
                 patch.dict(sys.modules, checker_scope=SimpleNamespace(include_arguments=lambda _: [])), \
                 patch.object(run, "validate_sources"), \
                 patch.object(run, "validate_artifact", return_value=fragment), \
                 patch.object(run, "prepare", return_value=({}, "5.5.0")), \
                 patch.object(run, "verify_fixtures", side_effect=RuntimeError("captured")) as verify:
                with self.assertRaisesRegex(RuntimeError, "^captured$"):
                    run.pulse(args)
            names = [path.name for path, _, _ in verify.call_args.args[1]]
            self.assertIn("ArenaControls.fst", names)
            self.assertIn("ArenaSequenceReplacementTests.fst", names)
            self.assertIn("ArenaArrayBooleanTests.fst", names)
            self.assertIn("ArenaBvLinearTests.fst", names)
            text = (output / "generated" / "ArenaCases.fst").read_text()
            self.assertIn("fixture_r0593", text)
            self.assertNotIn("fixture_r0594", text)

    def test_contextual_checker_is_retained_across_fixture_groups(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            cases = [dict(row=i, id=str(i), status="PASS", artifacts_sha256={},
                          options="fixture_model_values:true" if i == 65 else
                          "hi_div0:false" if i == 66 else "hi_div0:true")
                     for i in range(1, 67)]
            (output / "extracted.json").write_text(json.dumps(dict(cases=cases)))
            fragment = output / "fixture.fst.inc"
            fragment.write_text("")
            args = SimpleNamespace(output=output, cache=output / "cache",
                                   fstar=Path("fstar"), smt=Path("z3"), jobs=2)
            with patch.object(run.sys, "platform", "linux"), \
                 patch.dict(sys.modules, checker_scope=SimpleNamespace(include_arguments=lambda _: [])), \
                 patch.object(run, "validate_sources"), \
                 patch.object(run, "validate_artifact", return_value=fragment), \
                 patch.object(run, "prepare", return_value=({}, "5.5.0")), \
                 patch.object(run, "verify_fixtures", side_effect=RuntimeError("generated")):
                with self.assertRaisesRegex(RuntimeError, "^generated$"):
                    run.pulse(args)
            text = (output / "generated" / "ArenaCases.fst").read_text()
            self.assertIn("fn run_group_1", text)
            self.assertIn("let p, a, b = fixture_65 ();\n      ArenaContextReplay.check p a b", text)
            self.assertIn("let p, a, b = fixture_1 ();\n      ArenaReplay.check p a b", text)
            self.assertEqual(text.count("ArenaContextReplay.check p a b"), 1)
            self.assertIn("let p, a, b = fixture_66 ();\n      ArenaLegacyBvReplay.check p a b", text)
            self.assertEqual(text.count("ArenaLegacyBvReplay.check p a b"), 1)

    def test_incompatible_semantic_profiles_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            case = dict(row=517, id="r0517", status="PASS", artifacts_sha256={},
                        options="fixture_model_values:true hi_div0:false")
            (output / "extracted.json").write_text(json.dumps(dict(cases=[case])))
            fragment = output / "fixture.fst.inc"
            fragment.write_text("")
            args = SimpleNamespace(output=output, cache=output / "cache",
                                   fstar=Path("fstar"), smt=Path("z3"), jobs=2)
            with patch.object(run.sys, "platform", "linux"), \
                 patch.dict(sys.modules, checker_scope=SimpleNamespace()), \
                 patch.object(run, "validate_sources"), \
                 patch.object(run, "validate_artifact", return_value=fragment), \
                 patch.object(run, "prepare", return_value=({}, "5.5.0")):
                with self.assertRaisesRegex(ValueError, "cannot be combined"):
                    run.pulse(args)


class ScopedAcceptance(unittest.TestCase):
    family = "finite-set"
    row_numbers = {1044, 1045, 1046, 1047, 1049, 1050, 1051,
                   1052, 1053, 1054, 1055, 1057, 1058, 1059}

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        root = Path(self.directory.name)
        self.output = root / "output"
        self.output.mkdir()
        (self.output / "native").mkdir()
        self.here = root / "receipts"
        self.here.mkdir()
        self.report = root / "report.md"
        self.report.write_text(run.REPORT.read_text(encoding="utf-8"), encoding="utf-8")
        self.baseline = json.loads((run.HERE / "results.json").read_text(encoding="utf-8"))
        self.numbers = set(self.row_numbers)
        for item in self.baseline["cases"]:
            if item["row"] in self.numbers:
                item.update(pulse="PARTIAL", pending=1)
        (self.here / "results.json").write_text(json.dumps(self.baseline), encoding="utf-8")
        (self.output / "replay.so").write_bytes(b"isolated replay fixture")
        cases = []
        for original in self.baseline["cases"]:
            if original["row"] not in self.numbers:
                continue
            item = copy.deepcopy(original)
            item.update(status="PASS", pulse="ACCEPT", pending=0, pulse_ms=0.01)
            item["artifacts_sha256"] = {}
            for suffix in (".proof", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"):
                path = self.output / "native" / (item["id"] + suffix)
                path.write_bytes(b"isolated native artifact")
                item["artifacts_sha256"][suffix] = run.sha256(path)
            cases.append(item)
        self.data = dict(cases=cases, sources_sha256=run.source_hashes(),
                         dependencies_sha256={}, replay_scope=self.family,
                         replay_sha256=run.sha256(self.output / "replay.so"),
                         pulse_timestamp="scoped-time", revision="scoped-source")
        self.args = SimpleNamespace(output=self.output, round="test-scoped",
                                    round_note="test", rows=self.numbers, acceptance_family=self.family)
        self.publish = self.enterContext(patch.object(run, "refresh_dashboard"))
        self.enterContext(patch.object(run, "REPORT", self.report))
        self.enterContext(patch.object(run, "HERE", self.here))
        self.enterContext(patch.object(run, "validate_sources"))
        self.enterContext(patch.object(run, "certification_history",
                                      return_value=dict(rounds=[dict(round="test-scoped")])))

    def update(self):
        (self.output / "results.json").write_text(json.dumps(self.data), encoding="utf-8")
        run.update_scoped(self.args)

    def test_scoped_replay_preserves_other_rows_and_original_evidence(self):
        original_report = run.matrix_rows(self.report.read_text(encoding="utf-8"))
        self.update()
        result = json.loads((self.here / "results.json").read_text(encoding="utf-8"))
        for old, new in zip(self.baseline["cases"], result["cases"]):
            if old["row"] in self.numbers:
                self.assertEqual((new["pulse"], new["pending"]), ("ACCEPT", 0))
                self.assertEqual(new["pulse_timestamp"], "scoped-time")
            else:
                self.assertEqual(old, new)
        self.assertEqual(result["pulse_timestamp"], self.baseline["pulse_timestamp"])
        self.assertEqual(result["scoped_replays"][-1]["previous_cases"],
                         [c for c in self.baseline["cases"] if c["row"] in self.numbers])
        self.assertEqual(run.matrix_rows(self.report.read_text(encoding="utf-8"))[0]["rule"],
                         original_report[0]["rule"])
        for old, new in zip(original_report, run.matrix_rows(self.report.read_text(encoding="utf-8"))):
            self.assertEqual(old["certified"], new["certified"])
            if old["row"] not in self.numbers:
                self.assertEqual({k: v for k, v in old.items() if k != "line"},
                                 {k: v for k, v in new.items() if k != "line"})
            self.assertEqual(new["unit_test"], "\u2713" if old["row"] in self.numbers else old["unit_test"])
        self.publish.assert_called_once()

    def test_partial_count_reductions_are_not_acceptance_improvements(self):
        self.args.minimum_gains = 7
        for item in self.data["cases"]:
            item.update(pulse="PARTIAL", pending=1)
        with self.assertRaisesRegex(ValueError, "genuine PARTIAL-to-ACCEPT"):
            self.update()
        self.assertEqual(json.loads((self.here / "results.json").read_text(encoding="utf-8")), self.baseline)
        self.publish.assert_not_called()

    def test_changed_native_proof_blocks_publication(self):
        item = self.data["cases"][0]
        (self.output / "native" / (item["id"] + ".proof")).write_bytes(b"tampered")
        with self.assertRaisesRegex(ValueError, "Changed proof artifact"):
            self.update()
        self.publish.assert_not_called()

    def test_scoped_family_cannot_be_relabelled(self):
        other = "finite-field" if self.family == "finite-set" else "finite-set"
        self.args.acceptance_family = other
        self.data["replay_scope"] = other
        with self.assertRaisesRegex(ValueError, "outside acceptance family"):
            self.update()
        self.publish.assert_not_called()

    def select_seven(self):
        self.numbers = set(sorted(self.numbers)[:7])
        self.args.rows = self.numbers
        self.data["cases"] = [c for c in self.data["cases"] if c["row"] in self.numbers]

    def test_explicit_larger_threshold_is_enforced(self):
        self.select_seven()
        self.args.minimum_gains = 10
        with self.assertRaisesRegex(ValueError, "at least 10 genuine"):
            self.update()
        self.publish.assert_not_called()

    def test_single_gain_is_sufficient_by_default(self):
        vars(self.args).pop("minimum_gains", None)
        self.numbers = {min(self.numbers)}
        self.args.rows = self.numbers
        self.data["cases"] = [c for c in self.data["cases"] if c["row"] in self.numbers]
        self.update()
        result = json.loads((self.here / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(result["scoped_replays"][-1]["minimum_gains"], 1)

    def test_unsupported_conversion_preserves_original_evidence(self):
        for item in self.baseline["cases"]:
            if item["row"] in self.numbers:
                item.update(status="UNSUPPORTED", reason="previously unavailable arity")
                item.pop("pulse", None)
        (self.here / "results.json").write_text(json.dumps(self.baseline), encoding="utf-8")
        for item in self.data["cases"]:
            item.pop("reason", None)
        self.update()
        result = json.loads((self.here / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(result["scoped_replays"][-1]["previous_cases"],
                         [c for c in self.baseline["cases"] if c["row"] in self.numbers])
        for item in result["cases"]:
            if item["row"] in self.numbers:
                self.assertEqual(item["pulse"], "ACCEPT")
                self.assertNotIn("reason", item)

    def test_explicit_smaller_batch_records_its_threshold(self):
        self.select_seven()
        self.args.minimum_gains = len(self.numbers)
        self.update()
        result = json.loads((self.here / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(result["scoped_replays"][-1]["minimum_gains"], len(self.numbers))
        self.assertEqual(len(result["scoped_replays"][-1]["previous_cases"]), len(self.numbers))

    def test_nonpositive_threshold_is_rejected(self):
        self.args.minimum_gains = 0
        with self.assertRaisesRegex(ValueError, "must be positive"):
            self.update()
        self.publish.assert_not_called()


class ArithmeticIndexedScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-indexed"
    row_numbers = set(range(271, 280))

    def setUp(self):
        super().setUp()
        self.args.minimum_gains = len(self.numbers)


class ArithmeticTranscendentalScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-transcendental"
    row_numbers = {*range(241, 247), 249, 250, *range(256, 268)}

    def setUp(self):
        super().setUp()
        self.args.minimum_gains = len(self.numbers)


class ArithmeticComplexScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-complex"
    row_numbers = set(range(280, 286))

    def setUp(self):
        super().setUp()
        self.args.minimum_gains = len(self.numbers)


class ArithmeticNaryDivisionScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-nary-division"
    row_numbers = {196}

    def setUp(self):
        super().setUp()
        for item in self.data["cases"]:
            item.pop("reason", None)


class ArithmeticRealPowerScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-real-power"
    row_numbers = {112, 113, 135, *range(225, 230), 234, 235}


class ArithmeticPowerScopedAcceptance(ScopedAcceptance):
    family = "arithmetic-power"
    row_numbers = {*range(112, 116), *range(146, 149), *range(216, 225)}


class FiniteFieldScopedAcceptance(ScopedAcceptance):
    family = "finite-field"
    row_numbers = set(range(1078, 1091))

class TypedValueScopedAcceptance(ScopedAcceptance):
    family = "typed-value"
    row_numbers = {54, 58, 59, 62, 63, 64, 1101, 1124, 1125, 1126}


class PbScopedAcceptance(ScopedAcceptance):
    family = "pseudo-boolean"
    row_numbers = set(range(1092, 1101)) | set(range(1102, 1113))


class PseudoBooleanScopedAcceptance(ScopedAcceptance):
    family = "pseudo-Boolean"
    row_numbers = {*range(1092, 1101), 1102}

class DatatypeScopedAcceptance(ScopedAcceptance):
    family = "datatype"
    row_numbers = set(range(1113, 1124))


class FiniteSetExtendedScopedAcceptance(ScopedAcceptance):
    row_numbers = {1048, 1056, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1068}

class BoundedBinderScopedAcceptance(ScopedAcceptance):
    family = "binder"
    row_numbers = {1133, 1134, *range(1138, 1146)}

class FloatingPointScopedAcceptance(ScopedAcceptance):
    family = "floating-point"
    row_numbers = {1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1021, 1027}

class AlgebraicFpPrimitiveScopedAcceptance(ScopedAcceptance):
    family = "algebraic-fp-primitives"
    row_numbers = {119, 162, 197, 198, 199, 239, 1018, 1023, 1026, 1028}

class FloatingIntegerScopedAcceptance(ScopedAcceptance):
    family = "floating-point-integer"
    row_numbers = {1029, 1030}
    variant_factory = staticmethod(run.fp_integer_variants)

    def setUp(self):
        super().setUp()
        self.data["native_variants"] = []
        for variant in self.variant_factory(FIXTURES):
            item = dict(variant, status="PASS", pulse="ACCEPT", pending=0,
                        artifacts_sha256={})
            for suffix in (".proof", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"):
                path = self.output / "native" / (item["id"] + suffix)
                path.write_bytes(b"isolated native mode artifact")
                item["artifacts_sha256"][suffix] = run.sha256(path)
            self.data["native_variants"].append(item)

    def test_scoped_replay_retains_native_variants_without_adding_matrix_rows(self):
        self.update()
        result = json.loads((self.here / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(len(result["cases"]), len(self.baseline["cases"]))
        self.assertEqual(result["scoped_replays"][-1]["replay"]["native_variants"],
                         self.data["native_variants"])

    def test_pending_native_variant_is_not_a_gain(self):
        self.data["native_variants"][0]["pending"] = 1
        self.data["native_variants"][0]["pulse"] = "PARTIAL"
        with self.assertRaisesRegex(ValueError, "distinct native mode variants"):
            self.update()

    def test_duplicate_native_variant_index_is_rejected(self):
        self.data["native_variants"][1]["replay_index"] = self.data["native_variants"][0]["replay_index"]
        with self.assertRaisesRegex(ValueError, "distinct native mode variants"):
            self.update()

    def test_modified_native_variant_artifact_is_rejected(self):
        item = self.data["native_variants"][0]
        (self.output / "native" / (item["id"] + ".fst.inc")).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "Changed proof artifact"):
            self.update()

class ArrayCarrierScopedAcceptance(FloatingIntegerScopedAcceptance):
    family = "array-function"
    row_numbers = {580}
    variant_factory = staticmethod(run.array_constant_variants)

    def test_native_value_and_transport_recipe_is_authenticated(self):
        for field, value in (("value_position", 2), ("engine", "arena"),
                             ("options", ""), ("prelude", ""), ("source", "true"),
                             ("expected", "true"), ("exact", False)):
            with self.subTest(field=field):
                original = self.data["native_variants"][0][field]
                self.data["native_variants"][0][field] = value
                with self.assertRaisesRegex(ValueError, "distinct native mode variants"):
                    self.update()
                self.data["native_variants"][0][field] = original


class TangentGuardedScopedAcceptance(FloatingIntegerScopedAcceptance):
    family = "arithmetic-transcendental"
    row_numbers = {253}
    variant_factory = staticmethod(lambda cases: run.tangent_guarded_variants(cases) +
                                  run.negative_tangent_guarded_variants(cases) +
                                  run.half_tangent_guarded_variants(cases) +
                                  run.quarter_tangent_guarded_variants(cases) +
                                  run.eighth_tangent_guarded_variants(cases) +
                                  run.sixteenth_tangent_guarded_variants(cases) +
                                  run.thirtysecond_tangent_guarded_variants(cases) +
                                  run.sixtyfourth_tangent_guarded_variants(cases) +
                                  run.hundredtwentyeighth_tangent_guarded_variants(cases) +
                                  run.twohundredfiftysixth_tangent_guarded_variants(cases) +
                                  run.fivehundredtwelfth_tangent_guarded_variants(cases) +
                                  run.thousandtwentyfourth_tangent_guarded_variants(cases) +
                                  run.twothousandfortyeighth_tangent_guarded_variants(cases) +
                                  run.fourthousandninetysixth_tangent_guarded_variants(cases) +
                                  run.eightthousandonehundredninetysecond_tangent_guarded_variants(cases) +
                                  run.sixteenthousandthreehundredeightyfourth_tangent_guarded_variants(cases) +
                                  run.thirtytwothousandsevenhundredsixtyeighth_tangent_guarded_variants(cases) +
                                  run.sixtyfivethousandfivehundredthirtysixth_tangent_guarded_variants(cases) +
                                  run.onehundredthirtyonethousandseventysecond_tangent_guarded_variants(cases) +
                                  run.twohundredsixtytwothousandonehundredfortyfourth_tangent_guarded_variants(cases) +
                                  run.fivehundredtwentyfourthousandtwohundredeightyeighth_tangent_guarded_variants(cases) +
                                  run.onemillionfortyeightthousandfivehundredseventysixth_tangent_guarded_variants(cases) +
                                  run.twomillionninetyseventhousandonehundredfiftysecond_tangent_guarded_variants(cases) +
                                  run.fifth_tangent_guarded_variants(cases) +
                                  run.twothirds_tangent_guarded_variants(cases) +
                                  run.threequarters_tangent_guarded_variants(cases) +
                                  run.fourfifths_tangent_guarded_variants(cases) +
                                  run.fivesixths_tangent_guarded_variants(cases) +
                                  run.sixsevenths_tangent_guarded_variants(cases) +
                                  run.seveneighths_tangent_guarded_variants(cases) +
                                  run.eightninths_tangent_guarded_variants(cases) +
                                  run.ninetenths_tangent_guarded_variants(cases) +
                                  run.tenelevenths_tangent_guarded_variants(cases) +
                                  run.eleventwelfths_tangent_guarded_variants(cases) +
                                  run.twelvethirteenths_tangent_guarded_variants(cases) +
                                  run.thirteenfourteenths_tangent_guarded_variants(cases) +
                                  run.fourteenfifteenths_tangent_guarded_variants(cases))

    def test_native_offset_and_transport_recipe_is_authenticated(self):
        for index in (0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200, 210, 220, 230, 240, 250, 260, 270, 280, 290, 300, 310, 320, 330, 340, 350, 360):
            for field, value in (("pi_offset", 0), ("engine", "arena"),
                                 ("options", "expand_tan:true"), ("prelude", ""),
                                 ("source", "r"), ("expected", "0.0"), ("exact", True)):
                with self.subTest(index=index, field=field):
                    original = self.data["native_variants"][index][field]
                    self.data["native_variants"][index][field] = value
                    with self.assertRaisesRegex(ValueError, "distinct native mode variants"):
                        self.update()
                    self.data["native_variants"][index][field] = original


class FloatingZeroFmaScopedAcceptance(FloatingIntegerScopedAcceptance):
    family = "algebraic-fp-primitives"
    row_numbers = {1025}
    variant_factory = staticmethod(run.fp_zero_fma_variants)

    def test_changed_native_zero_sign_is_rejected(self):
        self.data["native_variants"][0]["zero_sign"] = False
        with self.assertRaisesRegex(ValueError, "distinct native mode variants"):
            self.update()


class FloatingExactOneFmaScopedAcceptance(FloatingZeroFmaScopedAcceptance):
    row_numbers = {1024}
    variant_factory = staticmethod(lambda cases: run.fp_zero_fma_variants(cases, 1024))


class FloatingCombinedZeroFmaScopedAcceptance(FloatingZeroFmaScopedAcceptance):
    row_numbers = {1024, 1025}
    variant_factory = staticmethod(lambda cases: [
        variant for row in (1024, 1025) for variant in run.fp_zero_fma_variants(cases, row)])

    def test_single_gain_is_sufficient_by_default(self):
        self.data["native_variants"] = [
            item for item in self.data["native_variants"] if item["row"] == min(self.numbers)]
        super().test_single_gain_is_sufficient_by_default()


class CharacterScopedAcceptance(ScopedAcceptance):
    family = "character"
    row_numbers = {986, 990, 991, 992, 993, 995, 996, 997, 998, 999}

class RegexAlgebraScopedAcceptance(ScopedAcceptance):
    family = "regex-algebra"
    row_numbers = {832, 834, 835, 838, 839, 840, 841, 849, 857, 888, 900, 915}

class RegexStructuralScopedAcceptance(ScopedAcceptance):
    family = "regex-structural"
    row_numbers = {829, 833, 848, 850, 865, 866, 867, 872, 873, 878}

class RegexGroundScopedAcceptance(ScopedAcceptance):
    family = "regex-ground"
    row_numbers = {917, 918, 939, 940, 941, 954, 955, 956, 958, 959}

class RegexLanguageScopedAcceptance(ScopedAcceptance):
    family = "regex-language"
    row_numbers = {931, 932, 933, 976, 977, 978, 980, 982, 983, 984}

class RegexIntervalWordScopedAcceptance(ScopedAcceptance):
    family = "regex-interval-word"
    row_numbers = {830, 859, 862, 863, 876, 935, 943, 946, 947, 948}

class RegexLoopAlgebraScopedAcceptance(ScopedAcceptance):
    family = "regex-loop-algebra"
    row_numbers = {836, 837, 842, 843, 844, 845, 846, 847, 860, 861, 892, 975}

class SequenceEqualityScopedAcceptance(ScopedAcceptance):
    family = "sequence-equality"
    row_numbers = {670, 672, 673, 679, 681, 682, 688, 690, 692, *range(810, 816), 821, 822, 823}

class SequenceSuffixAccessScopedAcceptance(ScopedAcceptance):
    family = "sequence-suffix-access"
    row_numbers = {652}

class SequenceReplacementScopedAcceptance(ScopedAcceptance):
    family = "sequence-replacement"
    row_numbers = {676, 677, 678, 697, 698, 724, 729, 731, 732, 733, 734, 735, 736}

class SequenceSearchExtendedScopedAcceptance(ScopedAcceptance):
    family = "sequence-search-extended"
    row_numbers = {707, 708, 710, 712, 713, 715, 716, 717, 722, 723}

class SequenceNumericScopedAcceptance(ScopedAcceptance):
    family = "sequence-numeric"
    row_numbers = {780, 781, 783, 785, 786, 787, 789, 805, 816, 817}

class SequenceReplaceAllScopedAcceptance(ScopedAcceptance):
    family = "sequence-replace-all"
    row_numbers = {*range(737, 745), 950, 952}

class SequenceHigherAlgebraScopedAcceptance(ScopedAcceptance):
    family = "sequence-higher-algebra"
    row_numbers = {605, 680, 687, 699, 746, 750, 751, 754, 755, 756,
                   757, 760, 761, 762, 763, 764, 765, 767, 768, 966, 985,
                   700, 766, 782, 799, 819, 820, 824, 942, 949, 987}

class RegexReplacePreimageScopedAcceptance(ScopedAcceptance):
    family = "regex-replace-preimage"
    row_numbers = {809, 953, 967, 968, 969, 970, 971, 972, 973, 974}


class BvScopedAcceptance(ScopedAcceptance):
    family = "bit-vector"
    row_numbers = {310, 311, 379, 380, 443, 444, 518, 519, 521, 522}


class ArrayScopedAcceptance(ScopedAcceptance):
    family = "array"
    row_numbers = {549, 550, 551, 552, 553, 554, 558,
                   559, 560, 561, 562, 574, 575}


class ArrayBooleanScopedAcceptance(ScopedAcceptance):
    family = "array"
    row_numbers = {566, 567, 568, 569, 570, 571, 572, 573, 576, 577}


class ArrayFunctionScopedAcceptance(ScopedAcceptance):
    family = "array-function"
    row_numbers = {555, 556, 563, 564, 565, 578, 579, 581, 1135, 1136}


class BinderScopedAcceptance(ScopedAcceptance):
    family = "binder"
    row_numbers = {1133, 1134, *range(1137, 1146)}


class CertificationHistoryStorage(unittest.TestCase):
    def test_compact_append_preserves_historical_evidence(self):
        frame = dict(round="first", checked_rows=[1, 2], revision="original",
                     evidence=dict(artifacts_sha256={".proof": "proof-digest"},
                                   timing=dict(seconds=1.25, exit_code=0),
                                   source="line one\nline two \u03c0"))
        history = dict(matrix_sha256="matrix-digest", rounds=[frame],
                       scoped_replays=[dict(rows=[1], replay_sha256="replay-digest")])
        original = copy.deepcopy(history)
        with tempfile.TemporaryDirectory() as directory, patch.object(run, "HERE", Path(directory)):
            path = Path(directory) / "certification_rounds.json"
            path.write_text(json.dumps(history, indent=2) + "\n", encoding="utf-8")
            pretty_size = path.stat().st_size
            run.write_certification_history(history)
            self.assertLess(path.stat().st_size, pretty_size)
            self.assertEqual(json.loads(path.read_text(encoding="utf-8")), original)
            history["rounds"].append(dict(round="second", checked_rows=[1, 2, 3]))
            run.write_certification_history(history)
            stored = json.loads(path.read_text(encoding="utf-8"))
            self.assertEqual(stored, history)
            self.assertEqual(stored["rounds"][:-1], original["rounds"])
            self.assertEqual(stored["scoped_replays"], original["scoped_replays"])


class CertificationProgress(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((run.HERE / "results.json").read_text(encoding="utf-8"))
        self.history = json.loads((run.HERE / "certification_rounds.json").read_text(encoding="utf-8"))
        # Merged histories can end at another branch's earlier replay snapshot.
        self.history = run.certification_history(
            self.data, "Test: current replay baseline", history=self.history)

    def test_round_deltas_and_idempotence(self):
        added = next(item for item in self.data["cases"]
                     if 287 <= item["row"] <= 548 and item.get("pulse") == "ACCEPT")
        added["pulse"] = "PARTIAL"
        self.history = run.certification_history(
            self.data, "Test: baseline with an available BV obligation", history=self.history)
        previous = copy.deepcopy(self.history)
        checked = set(previous["rounds"][-1]["bv_checked_rows"])
        removed = next(item for item in self.data["cases"] if item["row"] in checked)
        removed["pulse"], added["pulse"] = "PARTIAL", "ACCEPT"
        result = run.certification_history(self.data, "Test: replacement", "test", previous)
        self.assertEqual(previous, self.history)
        current = set(result["rounds"][-1]["bv_checked_rows"])
        self.assertEqual(current - checked, {added["row"]})
        self.assertEqual(checked - current, {removed["row"]})
        self.assertIn(f"| Test: replacement | {len(checked)} | 1 | 1 |", run.progress_report(result))
        self.assertEqual(run.certification_history(self.data, "Test: replacement", history=result), result)
        with self.assertRaisesRegex(ValueError, "requires a new --round"):
            run.certification_history(self.data, history=self.history)

    def test_changed_rule_identities_rejected(self):
        self.data["cases"][0]["rule"] += " changed"
        with self.assertRaisesRegex(ValueError, "different matrix rule identities"):
            run.certification_history(self.data, "Test: changed", history=self.history)

    def test_progress_table_column_counts(self):
        for block in run.progress_report(self.history).split("\n\n"):
            rows = [line for line in block.splitlines() if line.startswith("|")]
            if not rows:
                continue
            columns = len(rows[0].strip("|").split("|"))
            for row in rows[1:]:
                with self.subTest(row=row):
                    self.assertEqual(len(row.strip("|").split("|")), columns)

    def test_arithmetic_deltas_and_unknown_history(self):
        baseline = copy.deepcopy(self.history)
        checked = {n for n in baseline["rounds"][-1]["checked_rows"] if 65 <= n <= 286}
        removed = next(item for item in self.data["cases"] if item["row"] in checked)
        added = next(item for item in self.data["cases"]
                     if 65 <= item["row"] <= 286 and item["status"] == "PASS"
                     and item.get("pulse") == "PARTIAL")
        removed["pulse"], added["pulse"] = "PARTIAL", "ACCEPT"
        result = run.certification_history(self.data, "Test: arithmetic replacement", history=baseline)
        current = result["rounds"][-1]
        self.assertEqual(set(current["arithmetic_checked_rows"]) - checked, {added["row"]})
        self.assertEqual(checked - set(current["arithmetic_checked_rows"]), {removed["row"]})
        self.assertIn(f"| Test: arithmetic replacement | {len(checked)} | 1 | 1 |",
                      run.progress_report(result))
        self.assertEqual(run.certification_history(self.data, "Test: arithmetic replacement", history=result), result)
        self.assertEqual(baseline, self.history)
        for entry in baseline["rounds"]:
            entry.pop("arithmetic_partial", None)
            entry.pop("arithmetic_unavailable", None)
        arithmetic = run.progress_report(baseline).split("#### Arithmetic certification by round", 1)[1]
        self.assertIn("| \u2014 | \u2014 |", arithmetic)

    def test_historical_round_cannot_be_overwritten(self):
        result = run.certification_history(self.data, "Test: later", history=self.history)
        with self.assertRaisesRegex(ValueError, "cannot be reused"):
            run.certification_history(self.data, self.history["rounds"][0]["round"], history=result)

    def test_producer_deltas_without_replay_changes(self):
        rows = copy.deepcopy(ROWS)
        baseline = run.certification_history(self.data, "Test: producer baseline", history=self.history,
                                             producer_rows=rows)
        previous = copy.deepcopy(baseline)
        certified = set(baseline["rounds"][-1]["producer_certified_rows"])
        removed = next(row for row in rows if 287 <= row["row"] <= 548 and row["row"] in certified)
        added = next(row for row in rows if 287 <= row["row"] <= 548 and row["row"] not in certified)
        removed["certified"], added["certified"] = "\u2014", "\u2713"
        with self.assertRaisesRegex(ValueError, "requires a new --round"):
            run.certification_history(self.data, history=baseline, producer_rows=rows)
        result = run.certification_history(self.data, "Test: producer replacement", history=baseline,
                                          producer_rows=rows)
        self.assertEqual(baseline, previous)
        current = result["rounds"][-1]
        self.assertEqual(set(current["producer_certified_rows"]) - certified, {added["row"]})
        self.assertEqual(certified - set(current["producer_certified_rows"]), {removed["row"]})
        self.assertEqual(current["checked_rows"], baseline["rounds"][-1]["checked_rows"])
        bv_count = sum(287 <= n <= 548 for n in certified)
        self.assertIn(f"| {bv_count} (+1/-1) | {len(certified)} (+1/-1) |", run.progress_report(result))
        self.assertEqual(run.certification_history(self.data, "Test: producer replacement", history=result,
                                                  producer_rows=rows), result)

    def test_unknown_producer_history_is_not_zero(self):
        history = copy.deepcopy(self.history)
        for entry in history["rounds"]:
            entry.pop("producer_certified_rows", None)
            entry.pop("producer_provenance_sha256", None)
        self.assertIn("| \u2014 | \u2014 |", run.progress_report(history))
        result = run.certification_history(self.data, "Test: first producer snapshot", history=history,
                                          producer_rows=[])
        self.assertIn("| 0 (\u2014/\u2014) | 0 (\u2014/\u2014) |", run.progress_report(result))

    def test_producer_snapshot_does_not_redate_replay(self):
        previous = copy.deepcopy(self.history)
        with patch.object(run.subprocess, "check_output", return_value="new-revision\n"):
            result = run.certification_history(self.data, "Test: producer only", "No new replay",
                                               history=self.history, producer_only=True)
        current = result["rounds"][-1]
        self.assertEqual(self.history, previous)
        self.assertEqual(current["replay_timestamp"], self.data["pulse_timestamp"])
        self.assertNotEqual(current["timestamp"], self.data["pulse_timestamp"])
        self.assertEqual(current["revision"], "new-revision")
        self.assertEqual(current["checked_rows"], previous["rounds"][-1]["checked_rows"])
        with self.assertRaisesRegex(ValueError, "requires a new round"):
            run.certification_history(self.data, current["round"], history=result, producer_only=True)
        with self.assertRaisesRegex(ValueError, "requires a new round"):
            run.certification_history(self.data, history=result, producer_only=True)

    def test_partial_producers_are_separate_and_require_a_round(self):
        rows = copy.deepcopy(ROWS)
        row = next(row for row in rows if 287 <= row["row"] <= 548 and row["certified"] == "\u2014")
        baseline = run.certification_history(self.data, "Test: partial baseline", history=self.history,
                                             producer_rows=rows)
        row["certified"] = "partial"
        with self.assertRaisesRegex(ValueError, "requires a new --round"):
            run.certification_history(self.data, history=baseline, producer_rows=rows)
        result = run.certification_history(self.data, "Test: partial gain", history=baseline, producer_rows=rows)
        previous, current = baseline["rounds"][-1], result["rounds"][-1]
        self.assertEqual(set(current["producer_partial_rows"]) - set(previous["producer_partial_rows"]), {row["row"]})
        self.assertEqual(current["producer_certified_rows"], previous["producer_certified_rows"])
        self.assertEqual(current["checked_rows"], previous["checked_rows"])
        count = len(current["producer_partial_rows"])
        self.assertIn(f"| {count} (+1/-0) |", run.progress_report(result))
        row["certified"] = "\u2713"
        promoted = run.certification_history(self.data, "Test: partial promotion", history=result, producer_rows=rows)
        self.assertNotIn(row["row"], promoted["rounds"][-1]["producer_partial_rows"])
        self.assertIn(row["row"], promoted["rounds"][-1]["producer_certified_rows"])

    def test_measurement_tables_are_not_rule_rows(self):
        text = ("| Native rule | \u2713 | \u2713 | \u2014 | \u2014 |\n"
                "<!-- arena-unit-tests:start -->\n"
                "| Earlier round | \u2014 | \u2014 |\n")
        self.assertEqual([row["rule"] for row in run.matrix_rows(text)], ["Native rule"])

    def test_explicit_matrix_boundaries_ignore_early_measurements(self):
        text = ("<!-- arena-unit-tests:start -->\n| Earlier round | \u2014 | \u2014 |\n"
                "<!-- arena-unit-tests:end -->\n<!-- arena-rule-matrix:start -->\n"
                "## Matrix\n### Bool\n| Native rule | \u2713 | \u2713 | \u2014 | \u2014 |\n"
                "<!-- arena-rule-matrix:end -->\n### Integration\n"
                "| Audit entry | \u2014 | \u2014 |\n")
        rows = run.matrix_rows(text)
        self.assertEqual([(r["rule"], r["section"], r["line"]) for r in rows], [("Native rule", "Bool", 6)])
        with self.assertRaisesRegex(ValueError, "Invalid rule matrix"):
            run.matrix_rows(text.replace("<!-- arena-rule-matrix:end -->", ""))

    def test_update_preserves_early_measurements_and_refreshes_after_snapshots(self):
        data = dict(self.data, cases=[self.data["cases"][0]])
        block = "<!-- arena-unit-tests:start -->\n### Measured\nNew measurement.\n<!-- arena-unit-tests:end -->"
        report_text = (block.replace("New measurement.", "Old measurement.") +
                       "\n<!-- arena-rule-matrix:start -->\n### Bool\n"
                       "| Rule | Legacy | Arena | Certified | Certified unit test | Pulse replay |\n"
                       "|---|---|---|---|---|---|\n"
                       f'| {data["cases"][0]["rule"]} | \u2713 | \u2713 | \u2014 | \u2713 | old |\n'
                       "<!-- arena-rule-matrix:end -->\n### Integration\nKeep this evidence.\n")
        history = dict(rounds=[dict(timestamp=data["pulse_timestamp"])])
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            report = output / "report.md"
            snapshots = output / "snapshots"
            snapshots.mkdir()
            report.write_text(report_text, encoding="utf-8")
            (output / "results.json").write_text(json.dumps(data), encoding="utf-8")

            def refreshed():
                self.assertEqual(json.loads((snapshots / "certification_rounds.json").read_text()), history)
                self.assertEqual(json.loads((snapshots / "results.json").read_text())["pulse_timestamp"],
                                 data["pulse_timestamp"])
                self.assertIn("New measurement.", report.read_text(encoding="utf-8"))

            with patch.object(run, "REPORT", report), patch.object(run, "HERE", snapshots), \
                 patch.object(run, "validate_sources"), patch.object(run, "certification_history", return_value=history), \
                 patch.object(run, "measurement_report", return_value=block), \
                 patch.object(run, "refresh_dashboard", side_effect=refreshed) as refresh:
                args = SimpleNamespace(output=output, round=None, round_note=None)
                run.update(args)
                first = report.read_text(encoding="utf-8")
                run.update(args)
                self.assertEqual(first, report.read_text(encoding="utf-8"))
                self.assertLess(first.index("New measurement."), first.index("<!-- arena-rule-matrix:start -->"))
                self.assertIn("Keep this evidence.", first)
                self.assertEqual(refresh.call_count, 2)
                history["rounds"][-1]["timestamp"] = "older"
                with self.assertRaisesRegex(ValueError, "fresh replay requires a new --round"):
                    run.update(args)
                self.assertEqual(refresh.call_count, 2)


class ControlRegistry(unittest.TestCase):
    def test_runtime_control_ranges_do_not_overlap(self):
        source = (run.HERE / "ArenaControls.fst").read_text(encoding="utf-8")
        ranges = sorted((int(lo), int(hi) + (operator == "<="))
                        for lo, operator, hi in re.findall(
                            r"I\.v index >= (\d+) && I\.v index (<=?) (\d+)", source))
        self.assertTrue(ranges)
        for previous, current in zip(ranges, ranges[1:]):
            with self.subTest(previous=previous, current=current):
                self.assertLessEqual(previous[1], current[0])


class RewriteRules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.output = Path(os.environ.get("ARENA_TEST_OUTPUT", run.ROOT / "build" / "arena_unit_tests")).resolve()
        path = cls.output / "results.json"
        if not path.is_file():
            raise RuntimeError("Run arena_unit_tests/run.py extract and pulse before the unit suite")
        cls.data = json.loads(path.read_text(encoding="utf-8"))
        run.validate_sources(cls.data)
        cls.results = {item["row"]: item for item in cls.data["cases"]}
        baseline = run.HERE / "results.json"
        baseline_data = json.loads(baseline.read_text(encoding="utf-8")) if baseline.is_file() else cls.data
        cls.baseline = {item["row"]: item for item in baseline_data["cases"]}
        if set(cls.results) != {row["row"] for row in ROWS}:
            raise RuntimeError("The unit suite requires a complete matrix extraction/replay")
        source = cls.output / "generated" / "ArenaCases.fst"
        if run.sha256(source) != cls.data["replay_source_sha256"]:
            raise RuntimeError("Generated proof corpus changed; rerun pulse")
        # A function pointer must not become a bound Python method.
        cls.replay = staticmethod(run.load_replay(cls.output, cls.data))

    def test_signed_operations_against_native_smtlib(self):
        executable = run.ROOT / self.data["test_z3"]
        executable = executable.with_name("z3" + executable.suffix)
        values = (0, 1, 2, 3, 7, 8, 15, 16, 63, 64, 127, 128, 129, 247, 254, 255)
        cases = [(op, a, b) for op in range(3) for a in values for b in values]
        operators = ("bvsdiv", "bvsrem", "bvsmod")
        script = "\n".join(
            f"(simplify ({operators[op]} (_ bv{a} 8) (_ bv{b} 8)))"
            for op, a, b in cases)
        native = subprocess.run([str(executable), "-in"], input=script, text=True,
                                capture_output=True, check=True, timeout=60)
        results = native.stdout.splitlines()
        self.assertEqual(len(results), len(cases), native.stdout)
        for (op, a, b), value in zip(cases, results):
            self.assertTrue(value.startswith("#x"), value)
            expected = int(value[2:], 16)
            index = 100000 + a + 256 * b + 65536 * op + 196608 * expected
            with self.subTest(op=operators[op], a=a, b=b):
                self.assertEqual(self.replay(index), 0)
                wrong = 100000 + a + 256 * b + 65536 * op + 196608 * (expected ^ 1)
                self.assertEqual(self.replay(wrong), 1)

    def test_complete_rule_coverage(self):
        self.assertEqual(len(ROWS), 1145)
        self.assertFalse(FIXTURES.keys() & UNAVAILABLE.keys())
        self.assertEqual(FIXTURES.keys() | UNAVAILABLE.keys(), set(self.results))
        for row in ROWS:
            self.assertEqual(row["rule"], self.results[row["row"]]["rule"])

    def test_native_binary_provenance(self):
        binary = run.ROOT / self.data["test_z3"]
        self.assertEqual(run.sha256(binary), self.data["test_z3_sha256"])

    def test_known_failure_diagnostics(self):
        for number, fixture in FIXTURES.items():
            if "expected_failure" not in fixture:
                continue
            item = self.results[number]
            with self.subTest(row=number):
                self.assertEqual(item["status"], fixture["expected_status"])
                if "expected_error" in fixture:
                    self.assertIn(fixture["expected_error"], item["detail"])
                if "expected_actual" in fixture:
                    path = run.validate_artifact(self.output, item, ".actual.smt2")
                    self.assertEqual(path.read_text().strip(), fixture["expected_actual"])

    def test_stale_source_results_rejected(self):
        with self.assertRaisesRegex(ValueError, "sources changed"):
            run.validate_sources(dict(self.data, sources_sha256={}))

    def test_changed_proof_artifact_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            native = output / "native"
            native.mkdir()
            path = native / "r0001.proof"
            path.write_text("original proof")
            item = dict(id="r0001", artifacts_sha256={".proof": run.sha256(path)})
            path.write_text("changed proof")
            with self.assertRaisesRegex(ValueError, "Changed proof artifact"):
                run.validate_artifact(output, item, ".proof")


def rule_test(row):
    number = row["row"]

    def test(self):
        item = self.results[number]
        self.assertEqual(item["rule"], row["rule"])
        if item["status"] in run.REPLAYABLE:
            for suffix in item["artifacts_sha256"]:
                run.validate_artifact(self.output, item, suffix)
            self.assertGreater(item["proof_bytes"], 0)
            outcome = self.replay(number)
            expected = item["pending"] if item["pending"] is not None else 4294967295
            self.assertEqual(outcome, expected)
            self.assertLess(outcome, 4294967294, "Pulse rejected an extracted equality proof")
            self.assertEqual(item["pulse"], "ACCEPT" if outcome == 0 else "PARTIAL")
            baseline = self.baseline[number]
            self.assertEqual(baseline["rule"], row["rule"])
            if baseline.get("pending") is not None:
                self.assertLessEqual(outcome, baseline["pending"], "Semantic coverage regressed")
        self.assertEqual(item["status"], "PASS", item.get("expected_failure", item.get("detail")))

    test.__doc__ = row["rule"]
    if number in UNAVAILABLE:
        test = unittest.skip(UNAVAILABLE[number])(test)
    elif FIXTURES[number].get("expected_failure"):
        test = unittest.expectedFailure(test)
    return test


def control_test(index, expected):
    def test(self):
        self.assertEqual(self.replay(index), expected)
    return test


for _row in ROWS:
    setattr(RewriteRules, f"test_r{_row['row']:04}", rule_test(_row))
for _index, (_name, _expected) in run.CONTROLS.items():
    _method = "test_control_" + _name
    if hasattr(RewriteRules, _method):
        _method += f"_{_index}"
    setattr(RewriteRules, _method, control_test(_index, _expected))


if __name__ == "__main__":
    unittest.main()
