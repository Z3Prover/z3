"""Build-scope selection/wiring fixtures and real F* carrier-isolation checks."""

import json
import io
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import tarfile
import textwrap
import unittest
import uuid
from unittest import mock

import checker_scope


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = json.loads((ROOT / "tools/checker_modules.json").read_text(encoding="utf-8"))
KERNEL = ["Z3CoreModel.fst", "Z3TypedQuantifier.fst", "Z3GhostStandardModel.fst",
          "Z3CoreKernel.fst", "Z3QuantifierKernel.fst", "Z3BinderKernel.fst"]


def closure(*extra, without=KERNEL):
    return {m for m in MANIFEST["modules"] + MANIFEST["cherry_modules"] if m not in without} | set(extra)


PWSH = os.environ.get("PWSH") or shutil.which("pwsh")
FSTAR = os.environ.get("FSTAR_EXE") or shutil.which("fstar.exe")
FAKE_FSTAR = """#!/bin/sh
printf '%s\\n' "$*" >> "$FAKE_FSTAR_LOG"
case " $* " in
  *" --version "*) echo "F* fake" ;;
  *" --dep "*) cat "$FAKE_DEP_OUTPUT" ;;
  *" --cache_checked_modules "*)
    previous=; cache=; module=
    for arg in "$@"; do
      [ "$previous" = --cache_dir ] && cache=$arg
      previous=$arg; module=$arg
    done
    touch "$cache/$(basename "$module").checked" ;;
esac
"""


def dep_output(directory, files, interfaces):
    lines = ["Z3List.fst.checked: \\", "\tZ3List.fst", "", "ALL_FST_FILES= \\"]
    lines += [f"\t{name} \\" for name in files[:-1]] + [f"\t{files[-1]}", "", "ALL_FSTI_FILES= \\"]
    lines += [f"\t{name} \\" for name in interfaces[:-1]] + [f"\t{interfaces[-1]}", ""]
    lines += ["ALL_CHECKED_FILES= \\", f"\t{directory / 'Z3Unlisted.fst.checked'}", ""]
    return "\n".join(lines)


class DependencyOutputTests(unittest.TestCase):
    def test_reads_only_this_directorys_sources_from_the_file_lists(self):
        output = dep_output(
            ROOT,
            ["/opt/fstar/lib/fstar/ulib/FStar.List.Tot.Base.fst", "Z3List.fst",
             str(ROOT / "Z3NativeProof.fst"), str(ROOT / "audits/Z3Elsewhere.fst")],
            ["/opt/fstar/lib/fstar/ulib/FStar.All.fsti", "Z3Native.fsti"],
        )
        self.assertEqual(checker_scope.dependency_files(output, ROOT),
                         {"Z3List.fst", "Z3NativeProof.fst", "Z3Native.fsti"})

    def test_crlf_output_is_accepted(self):
        output = dep_output(ROOT, ["Z3List.fst", "Z3AstTheory.fst"], ["Z3Native.fsti"])
        self.assertEqual(checker_scope.dependency_files(output.replace("\n", "\r\n"), ROOT),
                         {"Z3List.fst", "Z3AstTheory.fst", "Z3Native.fsti"})

    def test_output_without_file_lists_is_an_error(self):
        with self.assertRaisesRegex(RuntimeError, "ALL_FST_FILES"):
            checker_scope.dependency_files("Z3List.fst.checked: \\\n\tZ3List.fst\n", ROOT)


@unittest.skipUnless(FSTAR, "needs F* (set FSTAR_EXE)")
class CarrierDependencyTests(unittest.TestCase):
    def test_modular_power_does_not_import_legacy_values(self):
        for module in ("Z3IndependentModPow.fsti", "Z3IndependentModPow.fst",
                       "Z3IndependentModOrder.fsti", "Z3IndependentModOrder.fst",
                       "Z3IndependentModOrderTests.fst",
                       "Z3IndependentModDivisor.fsti", "Z3IndependentModDivisor.fst",
                       "Z3IndependentModDivisorTests.fst",
                       "Z3IndependentPrimeDivisor.fsti", "Z3IndependentPrimeDivisor.fst",
                       "Z3IndependentPrimeDivisorTests.fst",
                       "Z3IndependentPrimeFactors.fsti", "Z3IndependentPrimeFactors.fst",
                       "Z3IndependentPrimeFactorsTests.fst",
                       "Z3IndependentCoprimePower.fsti", "Z3IndependentCoprimePower.fst",
                       "Z3IndependentFactorPrime.fsti", "Z3IndependentFactorPrime.fst",
                       "Z3IndependentPrimeEvidence.fsti", "Z3IndependentPrimeEvidence.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertFalse(dependencies & {"Z3ValueTheory.fst", "Z3UnifiedProof.fst"})

    def test_independent_checker_has_no_legacy_value_dependency(self):
        for module in ("Z3IndependentChecker.fsti", "Z3IndependentChecker.fst",
                       "Z3IndependentCheckerTests.fst", "Z3ClauseProof.fst",
                       "Z3SortedDistinct.fsti", "Z3SortedDistinct.fst",
                       "Z3SortedDistinctTests.fst",
                       "Z3SortedDistinctRoot.fsti", "Z3SortedDistinctRoot.fst",
                       "Z3SortedDistinctRootTests.fst",
                       "Z3IndependentDistinctReplay.fsti", "Z3IndependentDistinctReplay.fst",
                       "Z3IndependentDistinctReplayTests.fst",
                       "Z3IndependentSkolemReplay.fsti", "Z3IndependentSkolemReplay.fst",
                       "Z3IndependentDependentReplay.fsti", "Z3IndependentDependentReplay.fst",
                       "Z3IndependentBinderReplay.fsti", "Z3IndependentBinderReplay.fst",
                       "Z3IndependentBinderElaboration.fsti", "Z3IndependentBinderElaboration.fst",
                       "Z3IndependentDefinitionPair.fsti", "Z3IndependentDefinitionPair.fst",
                       "Z3IndependentDefinitionModel.fsti", "Z3IndependentDefinitionModel.fst",
                       "Z3IndependentDefinitionModelTests.fst",
                       "Z3IndependentDefinitionInstance.fsti", "Z3IndependentDefinitionInstance.fst",
                       "Z3IndependentDefinitionInstanceTests.fst",
                       "Z3IndependentDefinitionEquivalence.fsti", "Z3IndependentDefinitionEquivalence.fst",
                       "Z3IndependentDefinitionEquivalenceTests.fst",
                       "Z3IndependentDefinitionContext.fsti", "Z3IndependentDefinitionContext.fst",
                       "Z3IndependentDefinitionContextTests.fst",
                       "Z3IndependentDefinitionContextEquivalence.fsti",
                       "Z3IndependentDefinitionContextEquivalence.fst",
                       "Z3IndependentDefinitionContextEquivalenceTests.fst",
                       "Z3IndependentDefinitionNnf.fsti", "Z3IndependentDefinitionNnf.fst",
                       "Z3IndependentDefinitionNnfTests.fst",
                       "Z3IndependentDefinitionRoot.fsti", "Z3IndependentDefinitionRoot.fst",
                       "Z3IndependentDefinitionSkolem.fsti", "Z3IndependentDefinitionSkolem.fst",
                       "Z3IndependentDefinitionSkolemTests.fst",
                       "Z3IndependentDefinitionDocument.fsti", "Z3IndependentDefinitionDocument.fst",
                       "Z3IndependentDefinitionNnfDocument.fsti", "Z3IndependentDefinitionNnfDocument.fst",
                       "Z3IndependentDefinitionNnfDocumentTests.fst",
                       "Z3IndependentFiniteFieldReplay.fsti", "Z3IndependentFiniteFieldReplay.fst",
                       "Z3IndependentFiniteFieldRoot.fsti", "Z3IndependentFiniteFieldRoot.fst", "Z3IndependentFiniteFieldRootTests.fst",
                       "Z3IndependentFiniteFieldDocument.fsti", "Z3IndependentFiniteFieldDocument.fst",
                       "Z3IndependentSkolemModel.fsti", "Z3IndependentSkolemModel.fst",
                       "Z3IndependentDefinitionSkolemReplay.fsti",
                       "Z3IndependentDefinitionSkolemReplay.fst",
                       "Z3IndependentDefinitionSkolemDocument.fsti",
                       "Z3IndependentDefinitionSkolemDocument.fst",
                       "Z3IndependentSkolemRoot.fsti", "Z3IndependentSkolemRoot.fst",
                       "Z3NativeProof.fst", "Z3IndependentNative.fsti",
                       "Z3IndependentNative.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertNotIn("Z3ValueTheory.fst", dependencies)

    def test_sorted_vacuity_does_not_depend_on_nnf_replay(self):
        dependencies = checker_scope.dependency_closure(
            checker_scope.dependency_command(FSTAR, ["Z3QuantifierVacuitySorted.fst"]))
        self.assertNotIn("Z3NnfReplay.fst", dependencies)

    def test_carrier_independent_foundations_do_not_import_legacy_values(self):
        for module in ("Z3OperatorTags.fst", "Z3CanonicalOps.fst", "Z3ClausalSemantics.fst",
                       "Z3ObservationalSemantics.fst", "Z3ClauseSyntax.fst",
                       "Z3ExprScope.fst", "Z3GroundScope.fst", "Z3DocumentScope.fst", "Z3SortedInstantiation.fst", "Z3DefinitionSyntax.fst", "Z3DefinitionExpansionScope.fst", "Z3DefinitionExpansionScopeTests.fst", "Z3DefinitionRecognition.fst", "Z3DefinitionRecognitionScope.fst", "Z3DefinitionRecognitionScopeTests.fst", "Z3DefinitionScope.fst", "Z3DefinitionScopeTests.fst",
                       "Z3ExprBinding.fst", "Z3Substitution.fst", "Z3CommutativitySyntax.fst", "Z3SortedCommutativity.fst", "Z3SortedCommutativityTests.fst", "Z3QuantifierNnfSyntax.fst", "Z3QuantifierPullSyntax.fst", "Z3QuantifierVacuitySyntax.fst", "Z3QuantifierVacuitySemantics.fst", "Z3QuantifierVacuityScope.fst", "Z3QuantifierVacuitySorted.fst",
                       "Z3QuantifierInstantiationSyntax.fst", "Z3QuantifierInstantiationSyntaxTests.fst",
                       "Z3SubstitutionTests.fst", "Z3DatatypeSyntax.fst", "Z3DatatypeValue.fst",
                       "Z3DatatypeSignature.fst", "Z3SortedInteger.fst", "Z3SortedSemantics.fst",
                       "Z3SortedQuantifier.fst", "Z3SortedQuantifierInstantiation.fst",
                       "Z3SortedQuantifierInstantiationTests.fst", "Z3BooleanSyntax.fst",
                       "Z3BooleanSyntaxTests.fst", "Z3DistinctAst.fst", "Z3DistinctAstTests.fst", "Z3SortedDatatype.fst",
                       "Z3DatatypeValueTests.fst", "Z3DatatypeNativeModelTests.fst",
                       "Z3SkolemSyntax.fst", "Z3SkolemSyntaxTests.fst",
                       "Z3SortedSkolem.fst", "Z3SortedDependentSkolem.fst",
                       "Z3SortedSkolemTests.fst", "Z3PolynomialSemantics.fst",
                       "Z3ArithmeticSyntax.fst", "Z3SortedArithmetic.fst",
                       "Z3IntegerDivisionSyntax.fst", "Z3IntegerRewriteSyntax.fst", "Z3ConditionalRewriteSyntax.fst", "Z3ArithmeticFactorSyntax.fst", "Z3LpReplaySyntax.fst", "Z3SortedIntDivision.fst", "Z3SortedReal.fst",
                       "Z3SortedRealLinear.fst", "Z3SortedRealOrder.fst",
                       "Z3SortedRealProduct.fst", "Z3SortedRealTests.fst", "Z3SortedRealReplayTests.fst",
                       "Z3SortedRealProductTests.fst", "Z3TypedRoot.fst",
                       "Z3BooleanRewriteSyntax.fst", "Z3SortedBooleanRewrite.fst",
                       "Z3SortedBooleanRewriteTests.fst",
                       "Z3ArraySyntax.fst", "Z3ArrayEqualitySyntax.fst", "Z3SortedArray.fst",
                       "Z3SortedArrayTests.fst", "Z3SortedArrayEquality.fst",
                       "Z3BvSyntax.fst", "Z3BvFreshSyntax.fst", "Z3BvFreshScope.fst", "Z3BvFreshScopeTests.fst", "Z3SortedBv.fst", "Z3SortedBvTests.fst",
                       "Z3SortedFiniteField.fst", "Z3FiniteFieldCertificate.fst", "Z3LpGomorySyntax.fst", "Z3TheoryNormalizeSyntax.fst", "Z3UnifiedProofSyntax.fst", "Z3HypothesisSemantics.fst", "Z3HypothesisSemanticsTests.fst", "Z3RelationalReachability.fst", "Z3RelationalReachabilityTests.fst", "Z3CongruenceSyntax.fst", "Z3RelationalRuleSyntax.fst", "Z3ModusPonensSyntax.fst", "Z3ModusPonensSyntaxTests.fst", "Z3SortedRelational.fst", "Z3SortedRelationalTests.fst", "Z3SortedLeafFacts.fst", "Z3SortedLeafFactsTests.fst", "Z3SortedHypothesisSemantics.fst", "Z3SortedLemmaFacts.fst", "Z3SortedLemmaFactsTests.fst", "Z3SortedModusPonens.fst", "Z3SortedModusPonensTests.fst", "Z3UnifiedNode.fst", "Z3UnifiedNodeTests.fst", "Z3DocumentSyntax.fst", "Z3DocumentPreparation.fst", "Z3DocumentFactSemantics.fst", "Z3DocumentReplay.fst", "Z3DocumentReplaySemantics.fst", "Z3DocumentReplaySemanticsTests.fst", "Z3BinderScopeSyntax.fst", "Z3BinderScopeIndependent.fst", "Z3NnfReplay.fst", "Z3SortedProof.fst", "Z3SortedProofTests.fst", "Z3SortedRootDocument.fst",
                       "Z3SortedBinding.fst", "Z3SortedBindingTests.fst",
                       "Z3LambdaSyntax.fst", "Z3LambdaSyntaxTests.fst",
                       "Z3SortedLambda.fst", "Z3SortedLambdaTests.fst", "Z3SortedLambdaEquality.fst",
                       "Z3SortedLambdaEqualityTests.fst",
                       "Z3SortedLambdaRootTests.fst",
                       "Z3SortedQuantifierInstantiationRootTests.fst",
                       "Z3ObservationalSyntax.fst", "Z3ObservationalProof.fst",
                       "Z3ObservationalSemanticsTests.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertIn("Z3AstTheory.fst", dependencies)
                if module in {"Z3OperatorTags.fst", "Z3CanonicalOps.fst",
                              "Z3ClausalSemantics.fst", "Z3ClauseSyntax.fst",
                              "Z3SortedInteger.fst", "Z3SortedSemantics.fst",
                              "Z3SortedQuantifier.fst", "Z3BooleanSyntax.fst",
                              "Z3BooleanSyntaxTests.fst", "Z3DistinctAst.fst",
                              "Z3SortedDatatype.fst"}:
                    self.assertIn("Z3OperatorTags.fst", dependencies)
                forbidden = {"Z3ValueTheory.fst", "Z3ArrayTheory.fst",
                             "Z3SeqTheory.fst", "Z3BvTheory.fst",
                             "Z3ResolutionProofTheory.fst", "Z3DatatypeLemma.fst",
                             "Z3Definitions.fst", "Z3BooleanRewrite.fst",
                             "Z3BinderSubstitution.fst", "Z3QuantifierPull.fst"}
                if module in {"Z3TypedRoot.fst", "Z3SortedRootDocument.fst", "Z3SortedRealReplayTests.fst", "Z3SortedArray.fst", "Z3SortedArrayTests.fst",
                              "Z3SortedArrayEquality.fst", "Z3SortedFiniteField.fst",
                              "Z3SortedLambdaRootTests.fst", "Z3SortedQuantifierInstantiationRootTests.fst"}:
                    forbidden.remove("Z3ArrayTheory.fst")
                if module in {"Z3TypedRoot.fst", "Z3SortedRootDocument.fst", "Z3SortedRealReplayTests.fst", "Z3BvSyntax.fst", "Z3SortedBv.fst",
                              "Z3SortedBvTests.fst", "Z3SortedLambdaRootTests.fst",
                              "Z3SortedQuantifierInstantiationRootTests.fst"}:
                    forbidden.remove("Z3BvTheory.fst")
                self.assertFalse(dependencies & forbidden, dependencies)

    def test_sorted_checker_does_not_import_legacy_document_checker(self):
        dependencies = checker_scope.dependency_closure(
            checker_scope.dependency_command(FSTAR, ["Z3SortedProof.fst"]))
        self.assertIn("Z3DocumentPreparation.fst", dependencies)
        self.assertFalse(dependencies & {"Z3ProofDocument.fst", "Z3UnifiedProof.fst",
                                         "Z3TheoryNormalize.fst", "Z3ValueTheory.fst"},
                         dependencies)


class SelectionTests(unittest.TestCase):
    roots = ["Z3SortedProof.fst", "Z3Native.fsti", "Z3NativeProof.fst"]

    def test_checker_scope_verifies_the_production_closure_in_manifest_order(self):
        modules, tests = checker_scope.select(MANIFEST, "ocaml", False, closure(), self.roots)
        self.assertEqual(modules, [m for m in MANIFEST["modules"] if m not in KERNEL])
        self.assertEqual(tests, [])
        self.assertIn("Z3SortedRealExtension.fst", modules)
        self.assertNotIn("Z3IdTable-c.cherry.fst", modules)

    def test_full_scope_verifies_every_registered_module_and_test(self):
        modules, tests = checker_scope.select(MANIFEST, "ocaml", True, closure(), self.roots)
        self.assertEqual(modules, MANIFEST["modules"])
        self.assertEqual(tests, MANIFEST["tests"])

    def test_cherry_scopes_add_the_cherry_overrides_root_and_tests(self):
        cherry = closure("Z3Cherry.fst", without=KERNEL + ["Z3BvFreshModel.fst"])
        modules, tests = checker_scope.select(MANIFEST, "cherry", False, cherry, ["Z3Cherry.fst"])
        self.assertEqual(modules, [m for m in MANIFEST["modules"] if m in cherry]
                         + MANIFEST["cherry_modules"] + ["Z3Cherry.fst"])
        self.assertEqual(tests, [])
        modules, tests = checker_scope.select(MANIFEST, "cherry", True, cherry, ["Z3Cherry.fst"])
        self.assertEqual(modules, MANIFEST["modules"] + MANIFEST["cherry_modules"] + ["Z3Cherry.fst"])
        self.assertEqual(tests, MANIFEST["tests"] + ["Z3CherryTests.fst"])

    def test_a_test_module_in_the_checker_closure_fails_both_scopes(self):
        for full in (False, True):
            with self.subTest(full=full), self.assertRaisesRegex(RuntimeError, "Z3RealPower.fst"):
                checker_scope.select(MANIFEST, "ocaml", full, closure("Z3RealPower.fst"), self.roots)

    def test_an_unregistered_dependency_fails(self):
        with self.assertRaisesRegex(RuntimeError, "Z3Unregistered.fst"):
            checker_scope.select(MANIFEST, "ocaml", False, closure("Z3Unregistered.fst"), self.roots)

    def test_a_root_outside_the_closure_fails(self):
        with self.assertRaisesRegex(RuntimeError, "Z3SortedProof.fst"):
            checker_scope.select(MANIFEST, "ocaml", False,
                                 closure(without=KERNEL + ["Z3SortedProof.fst"]), self.roots)

    def test_checker_extraction_entries_are_the_closure_implementations(self):
        entries = checker_scope.extraction_entries(MANIFEST, closure(), False)
        self.assertEqual(entries, [m for m in MANIFEST["modules"]
                                   if m not in KERNEL and not m.endswith(".fsti")])
        self.assertNotIn("Z3Native.fsti", entries)

    def test_full_extraction_entries_are_every_registered_implementation(self):
        entries = checker_scope.extraction_entries(MANIFEST, closure(), True)
        self.assertEqual(entries, [m for m in MANIFEST["modules"] if not m.endswith(".fsti")])
        self.assertTrue(set(KERNEL) <= set(entries))


class IndependentWorkflowSelectionTests(unittest.TestCase):
    def select(self, extra=()):
        workflow = (ROOT.parent / ".github/workflows/pulse-checker-build.yml").read_text()
        script = workflow.split(
            'manifest = json.loads(Path("fstar/tools/checker_modules.json").read_text())\n', 1)[1]
        script = textwrap.dedent(script.split("          checker_scope.write_report(", 1)[0])
        dependencies = ["Z3IndependentModel.fsti", "Z3IndependentModel.fst",
                        "Z3IndependentNative.fsti", "Z3IndependentNative.fst"]
        namespace = {
            "checker_scope": checker_scope,
            "manifest": {"modules": ["Z3List.fst"], "cherry_modules": [],
                         "tests": dependencies + ["Z3IndependentTests.fst"]},
            "closure": {"Z3List.fst", *dependencies, *extra},
            "roots": ["Z3IndependentNative.fst"],
        }
        exec(script, namespace)
        return namespace, ["Z3List.fst", *dependencies]

    def test_registered_independent_dependencies_are_verified_without_unrelated_tests(self):
        selection, expected = self.select()
        self.assertEqual(selection["modules"], expected)
        self.assertEqual(selection["tests"], [])
        self.assertEqual(selection["manifest"]["tests"], ["Z3IndependentTests.fst"])

    def test_unregistered_independent_dependencies_are_still_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Z3IndependentUnregistered.fst"):
            self.select(["Z3IndependentUnregistered.fst"])

    def test_verification_uses_fstars_dependency_rules_without_relaxing_checks(self):
        selection, modules = self.select()
        workflow = (ROOT.parent / ".github/workflows/pulse-checker-build.yml").read_text()
        script = workflow.split("roots, modules, tests)\n", 1)[1]
        script = textwrap.dedent(script.split(
            '          subprocess.run([\n'
            '              sys.executable, "fstar/tools/build_independent_checker.py"', 1)[0])
        runner = mock.Mock()
        dependencies = "cache/Z3IndependentNative.fst.checked: cache/Z3IndependentModel.fsti.checked\n"
        with tempfile.TemporaryDirectory() as directory:
            exec(script, {**selection, "subprocess": runner, "fstar": "fstar",
                          "cache": "cache", "z3": "z3", "version": "5.4.1",
                          "Path": Path, "shlex": shlex, "dependencies": dependencies,
                          "os": mock.Mock(environ={"REPORT_DIR": directory})})
            makefile = Path(directory) / "verify-independent.mk"
            runner.run.assert_called_once_with(
                ["make", "--no-builtin-rules", "-f", str(makefile), "verify-independent"],
                cwd="fstar", check=True)
            script = makefile.read_text()
            self.assertTrue(script.startswith(dependencies))
            targets = script.split("\nverify-independent: ", 1)[1].splitlines()[0].split()
            self.assertEqual(targets, [str(Path("cache") / (module + ".checked")) for module in modules])
            self.assertIn("--warn_error @1..999", script)
            self.assertIn(' "$<"', script)
            self.assertNotIn("--expose_interfaces", script)


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs a POSIX shell")
class FullWorkflowTests(unittest.TestCase):
    def run_backend(self, backend, fail_command=""):
        workflow = (ROOT.parent / ".github/workflows/pulse-checker-full.yml").read_text()
        step = workflow.split(
            "      - name: Build Z3, verify every registered module and test,", 1)[1]
        script = textwrap.dedent(step.split("        run: |\n", 1)[1]
                                 .split("\n      - name:", 1)[0])
        stubs = """
opam() { :; }
record() {
  printf '%s\\n' "$*" >> "$COMMAND_LOG"
  [[ "$1" != "$FAIL_COMMAND" ]] || return 7
}
pwsh() { record pwsh "$@"; }
cmake() { record "cmake:$1" "$@"; }
python3() { record python3 "$@"; }
"""
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "commands"
            environment = dict(
                os.environ, RUNNER_TEMP=directory, REPORT_DIR=directory,
                CHECKER_BACKEND=backend, OPAM_SWITCH="test",
                FSTAR_VERSION="stable", CHERRY_FSTAR_VERSION="cherry",
                COMMAND_LOG=str(log), FAIL_COMMAND=fail_command)
            result = subprocess.run(
                ["bash", "-c", stubs + script], env=environment,
                capture_output=True, text=True, timeout=30)
            metadata = json.loads((Path(directory) / "build.json").read_text())
            return result, log.read_text().splitlines(), metadata

    def test_each_backend_runs_its_complete_suite_and_records_its_toolchain(self):
        for backend in ("ocaml", "cherry"):
            with self.subTest(backend=backend):
                result, commands, metadata = self.run_backend(backend)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual((metadata["mode"], metadata["backend"], metadata["exit_code"]),
                                 ("full", backend, 0))
                if backend == "ocaml":
                    self.assertEqual(len(commands), 1)
                    self.assertIn("-RunTests", commands[0])
                    self.assertNotIn("-BuildCherry", commands[0])
                    self.assertEqual(metadata["fstar_version"], "stable")
                else:
                    self.assertEqual([line.split()[0] for line in commands],
                                     ["cmake:-S", "cmake:--build", "cmake:--install", "python3"])
                    self.assertIn("--run-tests", commands[-1])
                    self.assertIn("scope-cherry.json", commands[-1])
                    self.assertEqual(metadata["fstar_version"], "cherry")

    def test_failures_are_reported_and_do_not_run_later_build_stages(self):
        for backend, failure in (
                ("ocaml", "pwsh"), ("cherry", "python3"),
                ("cherry", "cmake:-S"), ("cherry", "cmake:--build"),
                ("cherry", "cmake:--install")):
            with self.subTest(backend=backend, failure=failure):
                result, commands, metadata = self.run_backend(backend, failure)
                self.assertEqual(result.returncode, 7)
                self.assertEqual(metadata["exit_code"], 7)
                self.assertEqual(commands[-1].split()[0], failure)


@unittest.skipUnless(shutil.which("cmake") and shutil.which("ninja"), "needs CMake and Ninja")
class OCamlBuildScopeTests(unittest.TestCase):
    def test_disabling_tests_keeps_bindings_and_install_without_test_commands(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source"
            source.mkdir()
            (source / "FindOCaml.cmake").write_text(
                'set(OCAMLFIND "${CMAKE_COMMAND}")\nset(OCAML_VERSION "5.3.0")\n')
            (source / "CMakeLists.txt").write_text(textwrap.dedent(f'''\
                cmake_minimum_required(VERSION 3.26)
                project(OCamlBuildScope LANGUAGES NONE)
                list(PREPEND CMAKE_MODULE_PATH "${{CMAKE_CURRENT_SOURCE_DIR}}")
                add_custom_target(libz3)
                add_subdirectory("{(ROOT.parent / 'src/api/ml').as_posix()}" bindings)
                '''))
            for enabled in ("ON", "OFF"):
                with self.subTest(tests=enabled):
                    build = Path(directory) / enabled
                    result = subprocess.run(
                        ["cmake", "-G", "Ninja", "-S", source, "-B", build,
                         f"-DZ3_BUILD_TEST_EXECUTABLES={enabled}"],
                        capture_output=True, text=True, timeout=30)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    graph = (build / "build.ninja").read_text()
                    for executable in ("ml_example.byte", "ml_example.log", "parallel_finalizers"):
                        self.assertEqual(executable in graph, enabled == "ON", executable)
                    self.assertIn("z3ml.cmxa", graph)
                    self.assertIn("libz3ml.a", (build / "bindings/cmake_install.cmake").read_text())


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs a POSIX host with bash")
class WslBootstrapTests(unittest.TestCase):
    def fixture(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        workspace = Path("/var/tmp") / ("pulse-swarm-42-1-fstar-2-" + uuid.uuid4().hex[:8])
        workspace.mkdir(mode=0o700)
        self.addCleanup(shutil.rmtree, workspace)
        bin_dir = root / "bin"
        bin_dir.mkdir()
        for name, member, payload in (
            ("fstar", "fstar/fstar/bin/fstar.exe", '#!/bin/sh\necho "F* 2026.10.25"\n'),
            ("pwsh", "pwsh", '#!/bin/sh\ntest "${DOTNET_SYSTEM_GLOBALIZATION_INVARIANT:-}" = 1 || exit 78\n'
             'printf "pwsh:%s\\n" "$@" >> "$BOOT_LOG"\n'
             '[ "$1" = --version ] || printf "generator:%s\\n" "$CMAKE_GENERATOR" >> "$BOOT_LOG"\n'),
        ):
            with tarfile.open(root / f"{name}.tar.gz", "w:gz") as archive:
                data = payload.encode()
                info = tarfile.TarInfo(member)
                info.size, info.mode = len(data), 0o755
                archive.addfile(info, io.BytesIO(data))
        commands = {
            "curl": '''#!/bin/sh
test -z "${GH_TOKEN+x}${GITHUB_TOKEN+x}${COPILOT_GITHUB_TOKEN+x}"
echo curl >> "$BOOT_LOG"
case "$*" in *FStarLang*) archive=fstar;; *) archive=pwsh;; esac
while [ "$1" != --output ]; do shift; done
cp "$FIXTURE/$archive.tar.gz" "$2"
''',
            "sha256sum": '#!/bin/sh\ncat >> "$BOOT_LOG"\nexit "${CHECKSUM_STATUS:-0}"\n',
            "opam": '#!/bin/sh\necho opam >> "$BOOT_LOG"\nshift 3\nexec "$@"\n',
        }
        for name, content in commands.items():
            executable = root / "home/bin/opam" if name == "opam" else bin_dir / name
            executable.parent.mkdir(parents=True, exist_ok=True)
            executable.write_text(content)
            executable.chmod(0o755)
        env = dict(os.environ, PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
                   HOME=str(root / "home"),
                   FIXTURE=str(root), BOOT_LOG=str(root / "bootstrap.log"),
                   GH_TOKEN="not-forwarded", GITHUB_TOKEN="not-forwarded",
                   COPILOT_GITHUB_TOKEN="not-forwarded")
        env.pop("DOTNET_SYSTEM_GLOBALIZATION_INVARIANT", None)
        command = ["bash", str(ROOT.parent / ".github/scripts/pulse-swarm-prepare-wsl.sh"),
                   str(workspace), str(root / "source checkout"), "-BuildJobs", "6"]
        return root, workspace, command, env

    def test_bootstrap_verifies_before_execution_and_reuses_job_local_tools(self):
        root, workspace, command, env = self.fixture()
        for _ in range(2):
            result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        log = (root / "bootstrap.log").read_text().splitlines()
        self.assertEqual(log.count("curl"), 2)
        self.assertEqual(log.count("opam"), 2)
        self.assertEqual(log.count(f"pwsh:{root / 'source checkout/fstar/tools/build_ocaml_checker.ps1'}"), 2)
        self.assertTrue((workspace / "tools/fstar/bin/fstar.exe").is_file())
        self.assertTrue((workspace / "tools/pwsh/pwsh").is_file())

    def test_bad_checksum_blocks_extraction_and_build(self):
        root, workspace, command, env = self.fixture()
        result = subprocess.run(command, env=dict(env, CHECKSUM_STATUS="1"),
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        log = (root / "bootstrap.log").read_text()
        self.assertNotIn("pwsh:", log)
        self.assertNotIn("opam", log)
        self.assertFalse((workspace / "tools/fstar/bin/fstar.exe").exists())

    def test_volatile_workspace_is_rejected_before_bootstrap(self):
        root, workspace, command, env = self.fixture()
        volatile = Path("/tmp") / workspace.name
        volatile.mkdir(mode=0o700)
        self.addCleanup(shutil.rmtree, volatile)
        command[2] = str(volatile)
        result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((root / "bootstrap.log").exists())

    def test_existing_make_is_used_when_ninja_is_unavailable(self):
        root, _, command, env = self.fixture()
        bin_dir = root / "bin"
        for tool in ("bash", "uname", "mkdir", "tar", "gzip", "chmod", "cp", "cat", "make"):
            executable = shutil.which(tool)
            if not executable:
                self.skipTest(f"needs {tool}")
            (bin_dir / tool).symlink_to(executable)
        result = subprocess.run(command, env=dict(env, PATH=str(bin_dir)),
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("generator:Unix Makefiles", (root / "bootstrap.log").read_text())


@unittest.skipUnless(os.name == "posix" and PWSH and shutil.which("git"),
                     "needs PowerShell and git on a POSIX host")
class PowerShellWiringTests(unittest.TestCase):
    """Run build_ocaml_checker.ps1 against fake cmake, z3, F* and bash executables."""

    def build(self, *flags, isolated_extraction=False):
        temporary = Path(tempfile.mkdtemp(prefix="checker-scope-"))
        self.addCleanup(shutil.rmtree, temporary)
        if isolated_extraction:
            flags += ("-ExtractDir", str(temporary / "extract"))
        fstar = temporary / "fstar"
        shutil.copytree(ROOT / "ocaml_runtime", fstar / "ocaml_runtime")
        (fstar / "tools").mkdir()
        for name in ("build_ocaml_checker.ps1", "checker_scope.py", "checker_modules.json"):
            shutil.copy(ROOT / "tools" / name, fstar / "tools" / name)
        for module in MANIFEST["modules"] + MANIFEST["cherry_modules"] + MANIFEST["tests"]:
            (fstar / module).touch()
        subprocess.run(["git", "init", "-q"], cwd=temporary, check=True)
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.com",
                        "commit", "-q", "--allow-empty", "-m", "fixture"], cwd=temporary, check=True)
        bin_dir = temporary / "bin"
        executables = {
            bin_dir / "cmake": '#!/bin/sh\nprintf "%s\\n" "$*" >> "$FAKE_CMAKE_LOG"\n',
            bin_dir / "bash": '#!/bin/sh\ncp "$1" "$FAKE_NATIVE_SCRIPT"\n',
            bin_dir / "fstar.exe": FAKE_FSTAR,
            temporary / "install/bin/z3": "#!/bin/sh\necho 'Z3 version 5.4.0 - 64 bit'\n",
        }
        for path, text in executables.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            path.chmod(0o755)
        names = sorted(closure())
        (temporary / "dep.txt").write_text(dep_output(
            fstar, [n for n in names if n.endswith(".fst")], [n for n in names if n.endswith(".fsti")]))
        environment = dict(os.environ, PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
                           FAKE_FSTAR_LOG=str(temporary / "fstar.log"),
                           FAKE_CMAKE_LOG=str(temporary / "cmake.log"),
                           FAKE_DEP_OUTPUT=str(temporary / "dep.txt"),
                           FAKE_NATIVE_SCRIPT=str(temporary / "native.sh"))
        result = subprocess.run(
            [PWSH, "-NoProfile", "-File", fstar / "tools/build_ocaml_checker.ps1",
             "-FstarExe", bin_dir / "fstar.exe", "-Z3WindowsBuildDir", temporary / "z3-build",
             "-Z3InstallDir", temporary / "install", "-CacheDir", temporary / "cache",
             "-WslBuildDir", temporary / "native", "-ReportDir", temporary / "report",
             "-BuildCherry", "-CherryFstarExe", bin_dir / "fstar.exe", *flags],
            env=environment, capture_output=True, text=True, timeout=300)
        self.assertIn("-DZ3_BUILD_TEST_EXECUTABLES=OFF",
                      (temporary / "cmake.log").read_text().splitlines()[0])
        self.assertIn("-DZ3_ENABLE_EXAMPLE_TARGETS=OFF",
                      (temporary / "cmake.log").read_text().splitlines()[0])
        commands = (temporary / "cmake.log").read_text().splitlines()
        self.assertEqual(len(commands), 3, commands)
        self.assertTrue(commands[1].startswith("--build "), commands)
        self.assertTrue(commands[2].startswith("--install "), commands)
        self.assertIn("-DZ3_BUILD_OCAML_BINDINGS=ON", commands[0])
        verified, entries = [], None
        self.assertTrue((temporary / "fstar.log").is_file(), result.stdout + result.stderr)
        for line in (temporary / "fstar.log").read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if "--cache_checked_modules" in parts:
                verified.append(parts[-1])
                self.assertEqual(parts[parts.index("--smt") + 1], str(temporary / "install/bin/z3"))
                self.assertEqual(parts[parts.index("--z3version") + 1], "5.4.0")
            if "--codegen" in parts:
                entries = [parts[i + 1] for i, part in enumerate(parts) if part == "--custard_entry_module"]
        native = (temporary / "native.sh").read_text(encoding="utf-8")
        self.assertNotIn("cmake --build", native)
        self.assertIn(f'z3_install="{temporary / "install"}"', native)
        report = json.loads((temporary / "report/scope-ocaml.json").read_text(encoding="utf-8"))
        return result, verified, entries, native, report

    def test_without_run_tests_only_the_closure_is_verified_and_no_tests_are_built(self):
        result, verified, entries, native, report = self.build()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(verified, [m for m in MANIFEST["modules"] if m not in KERNEL])
        self.assertEqual(entries, [m[:-4] for m in MANIFEST["modules"]
                                   if m not in KERNEL and m.endswith(".fst")])
        self.assertNotIn("--run-tests", native)
        self.assertNotIn("native-tests", native)
        self.assertIn("/report/scope-cherry.json", native)
        self.assertEqual((report["mode"], report["native_tests"]), ("checker", False))
        self.assertEqual(report["selected_modules"], verified)
        self.assertEqual(sorted(report["registered_not_selected"]),
                         sorted(KERNEL + MANIFEST["tests"]))

    def test_run_tests_verifies_every_module_and_test_then_runs_native_tests(self):
        result, verified, entries, native, report = self.build("-RunTests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Native checker CLI tests failed", result.stdout + result.stderr)
        self.assertEqual(verified, MANIFEST["modules"] + MANIFEST["tests"])
        self.assertEqual(entries, [m[:-4] for m in MANIFEST["modules"] if m.endswith(".fst")])
        self.assertIn("--run-tests", native)
        self.assertIn("native-tests", native)
        self.assertEqual((report["mode"], report["registered_not_selected"]), ("full", []))

    def test_isolated_extraction_is_used_for_copying_and_native_script_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            extraction = Path(directory) / "isolated extraction"
            result, _, _, native, _ = self.build("-ExtractDir", str(extraction))
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn(f'cp "{extraction}/$module"', native)
            self.assertNotIn("/build_extract/native/", native)
            self.assertTrue(extraction.is_dir())
            self.assertFalse((extraction / "build_native_tmp.sh").exists())

    def test_native_configure_retries_once_but_never_builds_after_repeated_failure(self):
        source = (ROOT / "tools/build_ocaml_checker.ps1").read_text()
        template = source.split('  $linkSetup = @"\n', 1)[1].split('\n"@', 1)[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            driver = root / "template.ps1"
            driver.write_text('$shellZ3BuildDir="/build"; $wslFstarDir="/source/fstar"; $BuildJobs=2\n'
                              '$script=@"\n' + template + '\n"@\n'
                              '[IO.File]::WriteAllText($args[0], $script)\n')
            generated = root / "native.sh"
            subprocess.run([PWSH, "-NoProfile", "-File", driver, generated], check=True,
                           capture_output=True, text=True, timeout=30)
            for failures in (1, 2):
                log = root / f"commands-{failures}"
                stubs = ('set -eu\ncount=0\ncmake() {\n'
                         '  printf "%s\\n" "$1" >> "$COMMAND_LOG"\n'
                         '  if [ "$1" = -S ]; then count=$((count+1)); '
                         'if [ "$count" -le "$FAILURES" ]; then return 7; fi; fi\n}\n')
                result = subprocess.run(["bash", "-c", stubs + generated.read_text()],
                                        env=dict(os.environ, COMMAND_LOG=str(log), FAILURES=str(failures)),
                                        capture_output=True, text=True, timeout=30)
                commands = log.read_text().splitlines()
                self.assertEqual(commands.count("-S"), 2)
                self.assertEqual(result.returncode, 0 if failures == 1 else 7)
                self.assertEqual("--build" in commands, failures == 1)
                self.assertEqual("--install" in commands, failures == 1)

    def test_native_preparation_accepts_erased_proofs_but_requires_runtime_code(self):
        result, verified, entries, native, report = self.build(isolated_extraction=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Z3Definitions.fst", verified)
        preparation, separator, _ = native.partition("eval $(opam env ")
        self.assertTrue(separator, "Cannot isolate native preparation from toolchain/build commands")
        output = Path(shlex.split(next(line for line in preparation.splitlines()
                                     if line.startswith("mkdir -p ")))[2])
        self.assertFalse((output.parent / "fstar/build_extract").exists())
        extracted = output.parent / "extract"
        extracted.mkdir(parents=True, exist_ok=True)
        modules = shlex.split(preparation.split("for module in ", 1)[1].split("; do", 1)[0])
        for module in modules:
            if module != "Z3Definitions.ml":
                (extracted / module).write_text("(* extracted fixture *)\nlet value = true\n")
        (extracted / "Z3BinderScopeSyntax.ml").write_text(
            "(* extracted fixture *)\nlet name_length = "
            "(fun s -> BatList.init (BatUTF8.length s) (fun i -> BatUChar.code (BatUTF8.get s i)))\n")
        result = subprocess.run(["bash", "-c", preparation], capture_output=True,
                                text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("FStar_String.list_of_string",
                      (output / "Z3BinderScopeSyntax.ml").read_text())
        (extracted / "Z3DefinitionRecognition.ml").unlink()
        result = subprocess.run(["bash", "-c", preparation], capture_output=True,
                                text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Z3DefinitionRecognition.ml", result.stderr)


@unittest.skipUnless(os.name == "posix" and PWSH and shutil.which("git"),
                     "needs PowerShell and git on a POSIX host")
class SwarmReplayWiringTests(unittest.TestCase):
    def replay(self, phase="baseline", incomplete_gap=False):
        temporary = Path(tempfile.mkdtemp(prefix="swarm-replay-"))
        self.addCleanup(shutil.rmtree, temporary)
        source = temporary / "source"
        source.mkdir()
        subprocess.run(["git", "init", "-q"], cwd=source, check=True)
        cases = []
        for name in ("clean", "next", "gap"):
            path = source / f"{name}.smt2"
            path.write_text("(check-sat)\n")
            blob = subprocess.check_output(["git", "hash-object", path], cwd=source, text=True).strip()
            cases.append({"git_path": path.name, "git_blob": blob, "source_path": str(path)})
        selected = temporary / "selected-cases.json"
        selected.write_text(json.dumps(cases[:1]))
        assignment = temporary / "assignment.json"
        assignment.write_text(json.dumps({"source_sha": "a" * 40, "inputs": cases}))
        prepared = {"ready": True, "source_sha": "a" * 40, "checker_wsl": "/checker"}
        task = {"source_sha": "a" * 40, "source_directory": str(source),
                "output_directory": str(temporary / "output"),
                "build_directory": str(temporary / "build"),
                "selected_cases": str(selected), "benchmark_selection": str(assignment),
                "benchmark_corpus": str(temporary / "inputs"),
                "prepared_checker": prepared, "prepared_validation": prepared}
        (temporary / "task.json").write_text(json.dumps(task))
        (temporary / "output").mkdir()
        (temporary / "output/handoff.json").write_text('{"has_patch": true}')
        baseline = (ROOT.parent / ".github/scripts/pulse-swarm-baseline.ps1").read_text()
        baseline = baseline.replace("function WslPath([string]$Value) {",
                                    "function WslPath([string]$Value) { return $Value")
        (temporary / "baseline.ps1").write_text(baseline)
        wrapper = temporary / "run.ps1"
        wrapper.write_text(textwrap.dedent(r"""
            $ErrorActionPreference = 'Stop'
            function global:wsl.exe {
                $arguments = @($args)
                $corpus = $arguments[[Array]::IndexOf($arguments, '--corpus') + 1]
                $output = $arguments[[Array]::IndexOf($arguments, '--output') + 1]
                $files = @(Get-ChildItem -LiteralPath $corpus -Recurse -Filter '*.smt2')
                $partial = 'gap.smt2' -in $files.Name
                $incomplete = $partial -and $env:INCOMPLETE_GAP -eq '1'
                $corpus | Add-Content -LiteralPath $env:REPLAY_CALLS
                New-Item -ItemType Directory -Force -Path (Join-Path $output 'logs') | Out-Null
                $summary = @{sessions_completed = $(if ($incomplete) {0} else {$files.Count});
                    proof_verdicts = $files.Count; proof_unknown = 0;
                    proof_partial = $(if ($partial) {1} else {0});
                    proof_accept = $files.Count - $(if ($partial) {1} else {0})}
                $summary | ConvertTo-Json | Set-Content (Join-Path $output 'summary.json')
                @{selected = $files.Count} | ConvertTo-Json | Set-Content (Join-Path $output 'selection.json')
                @{outcome = $(if ($incomplete) {'TIMEOUT'} else {'COMPLETED'}); counts = $summary} |
                    ConvertTo-Json -Compress | Set-Content (Join-Path $output 'results.jsonl')
                $global:LASTEXITCODE = 0
            }
            & (Join-Path $env:SWARM_ROOT 'baseline.ps1') -Phase $env:REPLAY_PHASE
        """))
        result = subprocess.run([PWSH, "-NoProfile", "-File", wrapper], capture_output=True,
                                text=True, timeout=30, env=dict(
                                    os.environ, SWARM_ROOT=str(temporary), GITHUB_WORKSPACE=str(temporary),
                                    GITHUB_OUTPUT=str(temporary / "github-output"), REPLAY_PHASE=phase,
                                    REPLAY_CALLS=str(temporary / "calls"),
                                    INCOMPLETE_GAP="1" if incomplete_gap else "0"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return temporary, json.loads((temporary / "task.json").read_text())

    def test_clean_seed_discovers_and_pins_a_complete_partial_before_inference(self):
        directory, task = self.replay()
        selected = json.loads(Path(task["selected_cases"]).read_text())
        self.assertEqual([case["git_path"] for case in selected], ["clean.smt2", "gap.smt2"])
        self.assertEqual(sorted(path.name for path in Path(task["benchmark_corpus"]).glob("*.smt2")),
                         ["clean.smt2", "gap.smt2"])
        baseline = directory / "output/baseline"
        self.assertEqual(json.loads((baseline / "summary.json").read_text())["proof_partial"], 1)
        self.assertEqual(json.loads((baseline / "replay/summary.json").read_text())["proof_partial"], 1)
        self.assertTrue((baseline / "initial-replay/summary.json").exists())
        self.assertIn("needs-repair=true", (directory / "github-output").read_text())

    def test_incomplete_partial_replay_cannot_replace_the_measured_seed(self):
        directory, task = self.replay(incomplete_gap=True)
        self.assertEqual(json.loads(Path(task["selected_cases"]).read_text())[0]["git_path"], "clean.smt2")
        self.assertEqual(json.loads((directory / "output/baseline/summary.json").read_text())["proof_partial"], 0)
        self.assertIn("needs-repair=false", (directory / "github-output").read_text())

    def test_validation_replays_only_the_fixed_selection_without_discovery(self):
        directory, task = self.replay(phase="validation")
        self.assertEqual(len((directory / "calls").read_text().splitlines()), 1)
        self.assertEqual(json.loads(Path(task["selected_cases"]).read_text())[0]["git_path"], "clean.smt2")
        self.assertTrue(json.loads((directory / "output/validation/build-passed.json").read_text())["tests"])


if __name__ == "__main__":
    unittest.main()
