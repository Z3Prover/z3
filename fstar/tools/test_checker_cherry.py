"""Build-manifest and Cherry foreign-interface generator regressions."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import build_cherry_checker
from build_cherry_checker import failure_stubs
import package_checker


MANIFEST = json.loads((Path(__file__).resolve().parents[1] / "tools/checker_modules.json")
                      .read_text(encoding="utf-8"))
OUTSIDE_CLOSURE = ["glue/proof/Z3.Proof.Semantics.fsti", "glue/proof/Z3.Proof.Semantics.fst"]


class CherryBuildTests(unittest.TestCase):
    def test_failure_stubs_preserve_each_monomorphic_return_type(self):
        generated = (
            "extern Z3_Ast_Syntax_expr Z3_Native_Api_fail__expr(cherry_string);\n"
            "extern cherry_int Z3_Native_Api_fail__int(cherry_string);\n"
            "extern cherry_int Z3_Native_Api_fail__int(cherry_string);\n"
            "extern cherry_int Z3_Native_Api_ast_id(Z3_ast);\n"
        )
        stubs = failure_stubs(generated)
        self.assertIn('extern "C" Z3_Ast_Syntax_expr Z3_Native_Api_fail__expr', stubs)
        self.assertIn('extern "C" cherry_int Z3_Native_Api_fail__int', stubs)
        self.assertEqual(stubs.count("checker::fail(message);"), 2)
        self.assertNotIn("Z3_Native_Api_ast_id", stubs)

    def test_missing_failure_interface_is_an_explicit_error(self):
        with self.assertRaisesRegex(RuntimeError, "native failure interface"):
            failure_stubs("")

    def test_shared_module_manifest_is_complete_and_dependency_ordered(self):
        root = Path(__file__).resolve().parents[1]
        manifest = json.loads((root / "tools/checker_modules.json").read_text(encoding="utf-8"))
        modules = manifest["modules"] + manifest["cherry_modules"] + manifest["tests"]
        self.assertEqual(len(modules), len(set(modules)))
        for module in modules:
            with self.subTest(module=module):
                self.assertTrue((root / module).is_file())
        self.assertLess(modules.index("glue/document/Z3.Document.Syntax.fst"), modules.index("glue/native/Z3.Native.Proof.fst"))
        self.assertLess(modules.index("glue/proof/Z3.Proof.Checker.fst"), modules.index("glue/native/Z3.Native.Proof.fst"))
        self.assertEqual(manifest["modules"][-3:], ["glue/native/Z3.Native.Api.fsti",
                                                 "glue/native/Z3.Native.Proof.fsti",
                                                 "glue/native/Z3.Native.Proof.fst"])


class CherryScopeWiringTests(unittest.TestCase):
    """Drive build() with recorded commands and a fixture dependency closure, not real tools."""

    def build(self, run_tests):
        temporary = Path(tempfile.mkdtemp(prefix="cherry-scope-"))
        self.addCleanup(shutil.rmtree, temporary)
        for path in ("install/bin/z3", "install/lib/libz3.a", "fstar/ulib/c/cherry.c"):
            (temporary / path).parent.mkdir(parents=True, exist_ok=True)
            (temporary / path).touch()
        output = temporary / "build"
        commands = []

        def run(command, **kwargs):
            command = [str(arg) for arg in command]
            commands.append(command)
            stdout = {"-version": "Z3 version 5.4.0 - 64 bit", "-dumpfullversion": "15.2.0",
                      "--locate_lib": str(temporary / "fstar")}.get(command[-1], "tool 15.2.0")
            if "--codegen" in command:
                (output / "generated/Z3_Native_Cherry.c").write_text(
                    "extern cherry_int Z3_Native_Api_fail__int(cherry_string);\n", encoding="utf-8")
            elif "-o" in command:
                Path(command[command.index("-o") + 1]).write_bytes(b"binary")
            return subprocess.CompletedProcess(command, 0, stdout, "")

        closure = ({m for m in MANIFEST["modules"] + MANIFEST["cherry_modules"] if m not in OUTSIDE_CLOSURE}
                   | {"glue/native/Z3.Native.Cherry.fst"})
        args = argparse.Namespace(
            fstar=temporary / "fstar/bin/fstar.exe", z3_install=temporary / "install",
            build_dir=output, cache_dir=None, cc="gcc-15", cxx="g++-15",
            run_tests=run_tests, sanitize=False, report=temporary / "scope-cherry.json",
            verification_jobs=1)
        def verify(sources, fstar, cache, smt, version, jobs):
            self.assertEqual(jobs, args.verification_jobs)
            for batch in build_cherry_checker.checker_scope.verification_batches(sources):
                options = ['--ext', 'fly_deps=0'] if len(batch) > 1 else []
                run([fstar, '--warn_error', '@1..999', '--cache_checked_modules',
                     *options, *[build_cherry_checker.ROOT / name for name in batch]])

        with patch.object(build_cherry_checker, "run", side_effect=run), \
             patch.object(build_cherry_checker.verify_checker, "verify", side_effect=verify), \
             patch.object(build_cherry_checker.checker_scope, "dependency_closure",
                          return_value=closure) as dependencies, \
             patch.object(build_cherry_checker.checker_scope.subprocess, "check_output",
                          return_value="source\n"), \
             patch.object(build_cherry_checker.platform, "system", return_value="Linux"), \
             patch.object(build_cherry_checker.platform, "machine", return_value="x86_64"):
            build_cherry_checker.build(args)
        self.dependency_command = [str(arg) for arg in dependencies.call_args.args[0]]
        self.assertIn("--dep", self.dependency_command)
        self.assertEqual(Path(self.dependency_command[-1]).as_posix(), "glue/native/Z3.Native.Cherry.fst")
        verified = [Path(arg).relative_to(build_cherry_checker.ROOT).as_posix() for c in commands if "--cache_checked_modules" in c
                    for arg in c if arg.endswith((".fst", ".fsti"))]
        extraction = next(c for c in commands if "--codegen" in c)
        metadata = json.loads((output / "build.json").read_text(encoding="utf-8"))
        report = json.loads(args.report.read_text(encoding="utf-8"))
        self.assertEqual((report["source_sha"], report["backend"]), ("source", "cherry"))
        return commands, verified, extraction, metadata, report

    def test_checker_scope_verifies_the_closure_and_builds_no_tests(self):
        commands, verified, extraction, metadata, report = self.build(False)
        self.assertEqual(verified, [m for m in MANIFEST["modules"] if m not in OUTSIDE_CLOSURE]
                         + MANIFEST["cherry_modules"] + ["glue/native/Z3.Native.Cherry.fst"])
        self.assertEqual(Path(extraction[-1]).relative_to(build_cherry_checker.ROOT).as_posix(), "glue/native/Z3.Native.Cherry.fst")
        self.assertNotIn("Z3.Native.CherryTests.run", extraction)
        self.assertFalse(any(c[-1].endswith("checker-tests") for c in commands))
        self.assertFalse(any("test_native_checker.py" in " ".join(c) for c in commands))
        self.assertEqual((metadata["mode"], metadata["verified_modules"]), ("checker", len(verified)))
        self.assertEqual((report["mode"], report["selected_modules"]), ("checker", verified))

    def test_dependency_discovery_takes_no_verification_flags(self):
        for run_tests in (False, True):
            with self.subTest(run_tests=run_tests):
                commands, verified, _, _, _ = self.build(run_tests)
                for flag in ("--warn_error", "--cache_dir", "--cache_checked_modules",
                             "--smt", "--z3version", "--timing"):
                    self.assertNotIn(flag, self.dependency_command)
                verification = [c for c in commands if "--cache_checked_modules" in c]
                self.assertEqual(len(verification), len(list(
                    build_cherry_checker.checker_scope.verification_batches(verified))))
                for command in verification:
                    self.assertEqual(command[command.index("--warn_error") + 1], "@1..999")
                    sources = [arg for arg in command if arg.endswith((".fst", ".fsti"))]
                    if len(sources) > 1:
                        self.assertEqual(command[command.index("--ext") + 1], "fly_deps=0")
                    for module in MANIFEST["cherry_modules"]:
                        if any(Path(arg).relative_to(build_cherry_checker.ROOT).as_posix() == module for arg in sources):
                            self.assertEqual(len(sources), 1)
                    for source in sources:
                        if source.endswith(".fsti") or Path(source).with_suffix(".fsti").is_file():
                            self.assertEqual(len(sources), 1)

    def test_build_metadata_keeps_the_compiler_version(self):
        for run_tests in (False, True):
            with self.subTest(run_tests=run_tests):
                metadata = self.build(run_tests)[3]
                self.assertEqual(metadata["cc"], "tool 15.2.0")

    def test_run_tests_verifies_every_module_and_test_then_runs_both_suites(self):
        commands, verified, extraction, metadata, report = self.build(True)
        self.assertEqual(verified, MANIFEST["modules"] + MANIFEST["cherry_modules"]
                         + ["glue/native/Z3.Native.Cherry.fsti", "glue/native/Z3.Native.Cherry.fst"]
                         + MANIFEST["tests"] + ["glue/native/Z3.Native.CherryTests.fst"])
        self.assertEqual(Path(extraction[-1]).relative_to(build_cherry_checker.ROOT).as_posix(), "glue/native/Z3.Native.CherryTests.fst")
        self.assertIn("Z3.Native.CherryTests.run", extraction)
        self.assertTrue(any(c[-1].endswith("checker-tests") for c in commands))
        self.assertTrue(any("test_native_checker.py" in " ".join(c) for c in commands))
        self.assertEqual((metadata["mode"], report["registered_not_selected"]), ("full", []))


class CheckerPackageTests(unittest.TestCase):
    def prepare(self, root):
        checker = root / "checker"
        checker.write_bytes(b"\x7fELFtest-executable")
        fstar = root / "fstar/bin/fstar.exe"
        fstar.parent.mkdir(parents=True)
        (root / "LICENSE.txt").write_text("Z3 license", encoding="ascii")
        (fstar.parent.parent / "LICENSE").write_text("F* license", encoding="ascii")
        return argparse.Namespace(checker=checker, fstar=fstar, backend="cherry",
                                  output_dir=root / "artifacts", extra_license=[])

    def test_archive_preserves_permissions_metadata_licenses_and_clean_environment(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            args = self.prepare(root)
            with patch.object(package_checker, "ROOT", root), \
                 patch.object(package_checker.platform, "machine", return_value="x86_64"), \
                 patch.object(package_checker.platform, "platform", return_value="Linux-test"), \
                 patch.object(package_checker.subprocess, "check_output",
                              side_effect=["commit\n", "F* nightly\n", "libc.so.6 => /lib/libc.so.6\n"]), \
                 patch.object(package_checker.subprocess, "run",
                              return_value=subprocess.CompletedProcess([], 0, "ACCEPT\n", "")) as smoke:
                package_checker.package(args)
            archive = args.output_dir / "pulse-checker-cherry-linux-x86_64.tar.gz"
            digest = hashlib.sha256(archive.read_bytes()).hexdigest()
            self.assertEqual(archive.with_suffix(".gz.sha256").read_text(encoding="ascii"),
                             f"{digest}  {archive.name}\n")
            with tarfile.open(archive) as tar:
                prefix = "pulse-checker-cherry-linux-x86_64/"
                self.assertEqual(tar.getmember(prefix + "checker").mode, 0o755)
                self.assertEqual(tar.extractfile(prefix + "LICENSE-0-LICENSE.txt").read(), b"Z3 license")
                metadata = json.load(tar.extractfile(prefix + "build.json"))
                self.assertEqual(metadata["commit"], "commit")
                self.assertEqual(metadata["sha256"], hashlib.sha256(args.checker.read_bytes()).hexdigest())
            self.assertEqual(smoke.call_args.kwargs["env"], {"PATH": "/usr/bin:/bin", "LC_ALL": "C.UTF-8"})

    def test_missing_shared_library_rejects_packaging(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            args = self.prepare(root)
            with patch.object(package_checker, "ROOT", root), \
                 patch.object(package_checker.platform, "platform", return_value="Linux-test"), \
                 patch.object(package_checker.subprocess, "check_output",
                              side_effect=["commit\n", "F* nightly\n", "libz3.so => not found\n"]):
                with self.assertRaisesRegex(RuntimeError, "unresolved shared libraries"):
                    package_checker.package(args)
            self.assertEqual(list(args.output_dir.glob("*.tar.gz")), [])

    def test_failed_clean_environment_smoke_rejects_packaging(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            args = self.prepare(root)
            with patch.object(package_checker, "ROOT", root), \
                 patch.object(package_checker.platform, "platform", return_value="Linux-test"), \
                 patch.object(package_checker.subprocess, "check_output",
                              side_effect=["commit\n", "F* nightly\n", "libc.so.6 => /lib/libc.so.6\n"]), \
                 patch.object(package_checker.subprocess, "run",
                              return_value=subprocess.CompletedProcess([], 2, "", "ERROR")):
                with self.assertRaisesRegex(RuntimeError, "clean-environment smoke"):
                    package_checker.package(args)
            self.assertEqual(list(args.output_dir.glob("*.tar.gz")), [])


if __name__ == "__main__":
    unittest.main()
