"""Build-scope selection/wiring fixtures and real F* carrier-isolation checks."""

import json
import io
from contextlib import redirect_stdout
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import tarfile
import textwrap
import unittest
import uuid
from unittest import mock

import checker_scope
import run_swarm_scope


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = json.loads((ROOT / "tools/checker_modules.json").read_text(encoding="utf-8"))
OUTSIDE_CLOSURE = ["glue/proof/Z3.Proof.Observation.Soundness.fsti",
                   "glue/proof/Z3.Proof.Observation.Soundness.fst"]


def closure(*extra, without=OUTSIDE_CLOSURE):
    return {m for m in MANIFEST["modules"] + MANIFEST["cherry_modules"] if m not in without} | set(extra)


PWSH = os.environ.get("PWSH") or shutil.which("pwsh")
FSTAR = os.environ.get("FSTAR_EXE") or shutil.which("fstar.exe")
FAKE_FSTAR = """#!/bin/sh
printf '%s\\n' "$*" >> "$FAKE_FSTAR_LOG"
case " $* " in
  *" --version "*) echo "F* fake" ;;
  *" --dep "*) cat "$FAKE_DEP_OUTPUT" ;;
  *" --cache_checked_modules "*)
    previous=; cache=
    for arg in "$@"; do
      [ "$previous" = --cache_dir ] && cache=$arg
      previous=$arg
    done
    for arg in "$@"; do
      case "$arg" in *.fst|*.fsti) touch "$cache/$(basename "$arg").checked" ;; esac
    done ;;
esac
"""


def dep_output(directory, files, interfaces):
    lines = []
    for source in files + interfaces:
        interface = source + 'i'
        dependency = f' {interface}.checked' if interface in interfaces else ''
        lines += [f'{source}.checked: {source}{dependency}', '']
    lines += ["ALL_FST_FILES= \\"]
    lines += [f"\t{name} \\" for name in files[:-1]] + [f"\t{files[-1]}", "", "ALL_FSTI_FILES= \\"]
    lines += [f"\t{name} \\" for name in interfaces[:-1]] + [f"\t{interfaces[-1]}", ""]
    lines += ["ALL_CHECKED_FILES= \\", f"\t{directory / 'Z3Unlisted.fst.checked'}", ""]
    return "\n".join(lines)


class DependencyOutputTests(unittest.TestCase):
    def test_source_search_paths_exclude_archived_audits(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            for name in ('ast/Z3.Ast.Syntax.fst', 'theories/bv/Z3.Bv.Syntax.fst', 'audits/Old.fst'):
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            self.assertCountEqual(checker_scope.source_directories(directory),
                                  [directory, directory / 'ast', directory / 'theories/bv'])

    def test_verification_closure_includes_hidden_implementations_and_their_dependencies(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in ('Api.fst', 'Helper.fst'):
                (Path(directory) / name).touch()
            closure = {'Root.fst', 'Api.fsti', 'Foreign.fsti'}
            with mock.patch.object(checker_scope, 'dependency_closure', side_effect=[
                    closure, closure | {'Api.fst', 'Helper.fsti'},
                    closure | {'Api.fst', 'Helper.fsti', 'Helper.fst'}]) as discover:
                result = checker_scope.verification_closure(['fstar', '--dep', 'full', 'Root.fst'], directory)
            self.assertEqual(result, closure | {'Api.fst', 'Helper.fsti', 'Helper.fst'})
            self.assertEqual(discover.call_args.args[0][-2:], ['Api.fst', 'Helper.fst'])

    def test_verification_closure_rejects_nonprogressing_dependency_analysis(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'theory').mkdir()
            (directory / 'theory' / 'Api.fst').touch()
            with mock.patch.object(checker_scope, 'dependency_closure', return_value={'theory/Api.fsti'}):
                with self.assertRaisesRegex(RuntimeError, 'omitted requested implementations: theory/Api.fst'):
                    checker_scope.verification_closure(['fstar', '--dep', 'full', 'theory/Api.fsti'], directory)

    def test_reads_only_this_directorys_sources_from_the_file_lists(self):
        output = dep_output(
            ROOT,
            ["/opt/fstar/lib/fstar/ulib/FStar.List.Tot.Base.fst", "util/Z3.Util.List.fst",
             str(ROOT / "glue/native/Z3.Native.Proof.fst"), str(ROOT / "audits/Z3Elsewhere.fst")],
            ["/opt/fstar/lib/fstar/ulib/FStar.All.fsti", "glue/native/Z3.Native.Api.fsti"],
        )
        self.assertEqual(checker_scope.dependency_files(output, ROOT),
                         {"util/Z3.Util.List.fst", "glue/native/Z3.Native.Proof.fst", "glue/native/Z3.Native.Api.fsti"})

    def test_crlf_output_is_accepted(self):
        output = dep_output(ROOT, ["util/Z3.Util.List.fst", "ast/Z3.Ast.Syntax.fst"], ["glue/native/Z3.Native.Api.fsti"])
        self.assertEqual(checker_scope.dependency_files(output.replace("\n", "\r\n"), ROOT),
                         {"util/Z3.Util.List.fst", "ast/Z3.Ast.Syntax.fst", "glue/native/Z3.Native.Api.fsti"})

    def test_output_without_file_lists_is_an_error(self):
        with self.assertRaisesRegex(RuntimeError, "ALL_FST_FILES"):
            checker_scope.dependency_files("util/Z3.Util.List.fst.checked: \\\n\tZ3List.fst\n", ROOT)


@unittest.skipUnless(FSTAR, "needs F* (set FSTAR_EXE)")
class CarrierDependencyTests(unittest.TestCase):
    def test_focused_arena_checkers_do_not_restore_retired_value_models(self):
        roots = ["theories/arith/Z3.Arith.RewriteDispatch.fst",
                 "theories/bv/Z3.Bv.RewriteDispatch.fst"]
        dependencies = checker_scope.verification_closure(checker_scope.dependency_command(FSTAR, roots))
        checker_scope.select(MANIFEST, "ocaml", False, dependencies, roots)
        self.assertTrue({"theories/arith/Z3.Arith.Soundness.fst", "theories/bv/Z3.Bv.Soundness.fst"} <= dependencies)
        self.assertFalse(dependencies & {"Z3ValueTheory.fst", "Z3ResolutionProofTheory.fst",
                                         "Z3UnifiedProof.fst", "Z3ArithmeticRewrite.fst",
                                         "Z3BvLemma.fst", "Z3BvAddNormalize.fst"})

    def test_modular_power_does_not_import_legacy_values(self):
        for module in ("theories/arith/integer/Z3.Arith.Integer.ModPow.fsti", "theories/arith/integer/Z3.Arith.Integer.ModPow.fst",
                       "theories/arith/integer/Z3.Arith.Integer.ModOrder.fsti", "theories/arith/integer/Z3.Arith.Integer.ModOrder.fst",
                       "theories/arith/integer/Z3.Arith.Integer.ModOrderTests.fst",
                       "theories/arith/integer/Z3.Arith.Integer.ModDivisor.fsti", "theories/arith/integer/Z3.Arith.Integer.ModDivisor.fst",
                       "theories/arith/integer/Z3.Arith.Integer.ModDivisorTests.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeDivisor.fsti", "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeDivisor.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeDivisorTests.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeFactors.fsti", "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeFactors.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeFactorsTests.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.CoprimePower.fsti", "theories/arith/number_theory/Z3.Arith.NumberTheory.CoprimePower.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.FactorPrime.fsti", "theories/arith/number_theory/Z3.Arith.NumberTheory.FactorPrime.fst",
                       "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeEvidence.fsti", "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeEvidence.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertFalse(dependencies & {"Z3ValueTheory.fst", "Z3UnifiedProof.fst"})

    def test_independent_checker_has_no_legacy_value_dependency(self):
        for module in ("glue/checker/Z3.Checker.Main.fsti", "glue/checker/Z3.Checker.Main.fst",
                       "glue/checker/Z3.Checker.MainTests.fst", "glue/proof/Z3.Proof.ClauseSoundness.fst",
                       "glue/proof/Z3.Proof.DistinctSoundness.fsti", "glue/proof/Z3.Proof.DistinctSoundness.fst",
                       "glue/proof/Z3.Proof.DistinctSoundnessTests.fst",
                       "glue/proof/Z3.Proof.DistinctRoot.fsti", "glue/proof/Z3.Proof.DistinctRoot.fst",
                       "glue/proof/Z3.Proof.DistinctRootTests.fst",
                       "glue/proof/Z3.Proof.DistinctReplay.fsti", "glue/proof/Z3.Proof.DistinctReplay.fst",
                       "glue/proof/Z3.Proof.DistinctReplayTests.fst",
                       "theories/quantifier/Z3.Quantifier.SkolemReplay.fsti", "theories/quantifier/Z3.Quantifier.SkolemReplay.fst",
                       "glue/proof/Z3.Proof.DependentReplay.fsti", "glue/proof/Z3.Proof.DependentReplay.fst",
                       "glue/proof/Z3.Proof.BinderReplay.fsti", "glue/proof/Z3.Proof.BinderReplay.fst",
                       "glue/proof/Z3.Proof.BinderElaboration.fsti", "glue/proof/Z3.Proof.BinderElaboration.fst",
                       "glue/definition/Z3.Definition.Pair.fsti", "glue/definition/Z3.Definition.Pair.fst",
                       "glue/definition/Z3.Definition.Model.fsti", "glue/definition/Z3.Definition.Model.fst",
                       "glue/definition/Z3.Definition.ModelTests.fst",
                       "glue/definition/Z3.Definition.Instance.fsti", "glue/definition/Z3.Definition.Instance.fst",
                       "glue/definition/Z3.Definition.InstanceTests.fst",
                       "glue/definition/Z3.Definition.Equivalence.fsti", "glue/definition/Z3.Definition.Equivalence.fst",
                       "glue/definition/Z3.Definition.EquivalenceTests.fst",
                       "glue/definition/Z3.Definition.Context.fsti", "glue/definition/Z3.Definition.Context.fst",
                       "glue/definition/Z3.Definition.ContextTests.fst",
                       "glue/definition/Z3.Definition.ContextEquivalence.fsti",
                       "glue/definition/Z3.Definition.ContextEquivalence.fst",
                       "glue/definition/Z3.Definition.ContextEquivalenceTests.fst",
                       "glue/definition/Z3.Definition.Nnf.fsti", "glue/definition/Z3.Definition.Nnf.fst",
                       "glue/definition/Z3.Definition.NnfTests.fst",
                       "glue/definition/Z3.Definition.Root.fsti", "glue/definition/Z3.Definition.Root.fst",
                       "glue/definition/Z3.Definition.Skolem.fsti", "glue/definition/Z3.Definition.Skolem.fst",
                       "glue/definition/Z3.Definition.SkolemTests.fst",
                       "glue/definition/Z3.Definition.Document.fsti", "glue/definition/Z3.Definition.Document.fst",
                       "glue/definition/Z3.Definition.NnfDocument.fsti", "glue/definition/Z3.Definition.NnfDocument.fst",
                       "glue/definition/Z3.Definition.NnfDocumentTests.fst",
                       "theories/finite_field/Z3.FiniteField.Replay.fsti", "theories/finite_field/Z3.FiniteField.Replay.fst",
                       "theories/finite_field/Z3.FiniteField.Root.fsti", "theories/finite_field/Z3.FiniteField.Root.fst", "theories/finite_field/Z3.FiniteField.RootTests.fst",
                       "theories/finite_field/Z3.FiniteField.Document.fsti", "theories/finite_field/Z3.FiniteField.Document.fst",
                       "theories/quantifier/Z3.Quantifier.SkolemModel.fsti", "theories/quantifier/Z3.Quantifier.SkolemModel.fst",
                       "glue/definition/Z3.Definition.SkolemReplay.fsti",
                       "glue/definition/Z3.Definition.SkolemReplay.fst",
                       "glue/definition/Z3.Definition.SkolemDocument.fsti",
                       "glue/definition/Z3.Definition.SkolemDocument.fst",
                       "theories/quantifier/Z3.Quantifier.SkolemRoot.fsti", "theories/quantifier/Z3.Quantifier.SkolemRoot.fst",
                       "glue/native/Z3.Native.Proof.fst", "glue/native/Z3.Native.Checker.fsti",
                       "glue/native/Z3.Native.Checker.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertNotIn("Z3ValueTheory.fst", dependencies)

    def test_sorted_vacuity_does_not_depend_on_nnf_replay(self):
        dependencies = checker_scope.dependency_closure(
            checker_scope.dependency_command(FSTAR, ["theories/quantifier/Z3.Quantifier.VacuitySoundness.fst"]))
        self.assertNotIn("theories/quantifier/Z3.Quantifier.NnfReplay.fst", dependencies)

    def test_carrier_independent_foundations_do_not_import_legacy_values(self):
        for module in ("ast/Z3.Ast.Tags.fst", "ast/Z3.Ast.Operators.fst", "glue/proof/Z3.Proof.ClausalSemantics.fst",
                       "glue/proof/Z3.Proof.Observation.Semantics.fst", "glue/proof/Z3.Proof.Clause.fst",
                       "ast/Z3.Ast.Scope.fst", "ast/Z3.Ast.GroundScope.fst", "glue/document/Z3.Document.Scope.fst", "semantics/Z3.Semantics.Instantiation.fst", "glue/definition/Z3.Definition.Syntax.fst", "glue/definition/Z3.Definition.ExpansionScope.fst", "glue/definition/Z3.Definition.ExpansionScopeTests.fst", "glue/definition/Z3.Definition.Recognition.fst", "glue/definition/Z3.Definition.RecognitionScope.fst", "glue/definition/Z3.Definition.RecognitionScopeTests.fst", "glue/definition/Z3.Definition.Scope.fst", "glue/definition/Z3.Definition.ScopeTests.fst",
                       "ast/Z3.Ast.Binding.fst", "ast/Z3.Ast.Substitution.fst", "glue/proof/Z3.Proof.Commutativity.fst", "glue/proof/Z3.Proof.CommutativitySoundness.fst", "glue/proof/Z3.Proof.CommutativitySoundnessTests.fst", "theories/quantifier/Z3.Quantifier.Nnf.fst", "theories/quantifier/Z3.Quantifier.Pull.fst", "theories/quantifier/Z3.Quantifier.Vacuity.fst", "theories/quantifier/Z3.Quantifier.VacuitySemantics.fst", "theories/quantifier/Z3.Quantifier.VacuityScope.fst", "theories/quantifier/Z3.Quantifier.VacuitySoundness.fst",
                       "theories/quantifier/Z3.Quantifier.Instantiation.fst", "theories/quantifier/Z3.Quantifier.InstantiationTests.fst",
                       "ast/Z3.Ast.SubstitutionTests.fst", "theories/datatype/Z3.Datatype.Syntax.fst", "theories/datatype/Z3.Datatype.Value.fst",
                       "theories/datatype/Z3.Datatype.Signature.fst", "theories/arith/integer/Z3.Arith.Integer.Semantics.fst", "semantics/Z3.Semantics.Core.fst",
                       "theories/quantifier/Z3.Quantifier.Semantics.fst", "theories/quantifier/Z3.Quantifier.InstantiationSoundness.fst",
                       "theories/quantifier/Z3.Quantifier.InstantiationSoundnessTests.fst", "theories/boolean/Z3.Bool.Syntax.fst",
                       "theories/boolean/Z3.Bool.SyntaxTests.fst", "glue/proof/Z3.Proof.Distinct.fst", "glue/proof/Z3.Proof.DistinctTests.fst", "theories/datatype/Z3.Datatype.Soundness.fst",
                       "theories/datatype/Z3.Datatype.ValueTests.fst", "theories/datatype/Z3.Datatype.NativeModelTests.fst",
                       "theories/quantifier/Z3.Quantifier.Skolem.fst", "theories/quantifier/Z3.Quantifier.SkolemTests.fst",
                       "theories/quantifier/Z3.Quantifier.SkolemSoundness.fst", "theories/quantifier/Z3.Quantifier.DependentSkolem.fst",
                       "theories/quantifier/Z3.Quantifier.SkolemSoundnessTests.fst", "theories/arith/Z3.Arith.Polynomial.fst",
                       "theories/arith/Z3.Arith.Syntax.fst", "theories/arith/Z3.Arith.Soundness.fst",
                       "theories/arith/integer/Z3.Arith.Integer.Division.fst", "theories/arith/integer/Z3.Arith.Integer.Rewrite.fst", "glue/proof/Z3.Proof.ConditionalRewrite.fst", "theories/arith/Z3.Arith.Factor.fst", "theories/arith/linear/Z3.Arith.Linear.ReplaySyntax.fst", "theories/arith/integer/Z3.Arith.Integer.DivisionSoundness.fst", "theories/arith/real/Z3.Arith.Real.Semantics.fst",
                       "theories/arith/real/Z3.Arith.Real.Linear.fst", "theories/arith/real/Z3.Arith.Real.Order.fst",
                       "theories/arith/real/Z3.Arith.Real.Product.fst", "theories/arith/real/Z3.Arith.Real.SemanticsTests.fst", "theories/arith/real/Z3.Arith.Real.ReplayTests.fst",
                       "theories/arith/real/Z3.Arith.Real.ProductTests.fst", "semantics/Z3.Semantics.Model.fst",
                       "theories/boolean/Z3.Bool.Rewrite.fst", "theories/boolean/Z3.Bool.Soundness.fst",
                       "theories/boolean/Z3.Bool.SoundnessTests.fst",
                       "theories/array/Z3.Array.Syntax.fst", "theories/array/Z3.Array.EqualitySyntax.fst", "theories/array/Z3.Array.Soundness.fst",
                       "theories/array/Z3.Array.SoundnessTests.fst", "theories/array/Z3.Array.EqualitySoundness.fst",
                       "theories/bv/Z3.Bv.Syntax.fst", "theories/bv/Z3.Bv.FreshSyntax.fst", "theories/bv/Z3.Bv.FreshScope.fst", "theories/bv/Z3.Bv.FreshScopeTests.fst", "theories/bv/Z3.Bv.Soundness.fst", "theories/bv/Z3.Bv.SoundnessTests.fst",
                       "theories/finite_field/Z3.FiniteField.Soundness.fst", "theories/finite_field/Z3.FiniteField.Certificate.fst", "theories/arith/linear/Z3.Arith.Linear.GomorySyntax.fst", "glue/proof/Z3.Proof.Normalize.fst", "glue/proof/Z3.Proof.Syntax.fst", "glue/proof/Z3.Proof.Hypotheses.fst", "glue/proof/Z3.Proof.HypothesesTests.fst", "util/Z3.Util.RelationalReachability.fst", "util/Z3.Util.RelationalReachabilityTests.fst", "glue/proof/Z3.Proof.CongruenceSyntax.fst", "glue/proof/Z3.Proof.RelationalRule.fst", "glue/proof/Z3.Proof.ModusPonens.fst", "glue/proof/Z3.Proof.ModusPonensTests.fst", "glue/proof/Z3.Proof.RelationalSoundness.fst", "glue/proof/Z3.Proof.RelationalSoundnessTests.fst", "glue/proof/Z3.Proof.LeafFacts.fst", "glue/proof/Z3.Proof.LeafFactsTests.fst", "glue/proof/Z3.Proof.HypothesesSoundness.fst", "glue/proof/Z3.Proof.LemmaFacts.fst", "glue/proof/Z3.Proof.LemmaFactsTests.fst", "glue/proof/Z3.Proof.ModusPonensSoundness.fst", "glue/proof/Z3.Proof.ModusPonensSoundnessTests.fst", "glue/proof/Z3.Proof.Node.fst", "glue/proof/Z3.Proof.NodeTests.fst", "glue/document/Z3.Document.Syntax.fst", "glue/document/Z3.Document.Preparation.fst", "glue/document/Z3.Document.FactSemantics.fst", "glue/document/Z3.Document.Replay.fst", "glue/document/Z3.Document.ReplaySemantics.fst", "glue/document/Z3.Document.ReplaySemanticsTests.fst", "glue/proof/Z3.Proof.BinderScope.fst", "glue/proof/Z3.Proof.BinderScopeSoundness.fst", "theories/quantifier/Z3.Quantifier.NnfReplay.fst", "glue/proof/Z3.Proof.Checker.fst", "glue/proof/Z3.Proof.CheckerTests.fst", "glue/document/Z3.Document.Soundness.fst",
                       "semantics/Z3.Semantics.Binding.fst", "semantics/Z3.Semantics.BindingTests.fst",
                       "theories/quantifier/Z3.Lambda.Syntax.fst", "theories/quantifier/Z3.Lambda.SyntaxTests.fst",
                       "semantics/Z3.Semantics.Lambda.fst", "semantics/Z3.Semantics.LambdaTests.fst", "theories/quantifier/Z3.Lambda.EqualitySoundness.fst",
                       "theories/quantifier/Z3.Lambda.EqualitySoundnessTests.fst",
                       "theories/quantifier/Z3.Lambda.RootTests.fst",
                       "theories/quantifier/Z3.Quantifier.InstantiationRootTests.fst",
                       "glue/proof/Z3.Proof.Observation.Syntax.fst", "glue/proof/Z3.Proof.Observation.Soundness.fst",
                       "glue/proof/Z3.Proof.Observation.SemanticsTests.fst",
                       "theories/arith/integer/Z3.Arith.Integer.Indexed.fst"):
            with self.subTest(module=module):
                dependencies = checker_scope.dependency_closure(
                    checker_scope.dependency_command(FSTAR, [module]))
                self.assertIn("ast/Z3.Ast.Syntax.fst", dependencies)
                if module in {"ast/Z3.Ast.Tags.fst", "ast/Z3.Ast.Operators.fst",
                              "glue/proof/Z3.Proof.ClausalSemantics.fst", "glue/proof/Z3.Proof.Clause.fst",
                              "theories/arith/integer/Z3.Arith.Integer.Semantics.fst", "semantics/Z3.Semantics.Core.fst",
                              "theories/quantifier/Z3.Quantifier.Semantics.fst", "theories/boolean/Z3.Bool.Syntax.fst",
                              "theories/boolean/Z3.Bool.SyntaxTests.fst", "glue/proof/Z3.Proof.Distinct.fst",
                              "theories/datatype/Z3.Datatype.Soundness.fst"}:
                    self.assertIn("ast/Z3.Ast.Tags.fst", dependencies)
                forbidden = {"Z3ValueTheory.fst", "theories/array/Z3.Array.Semantics.fst",
                             "theories/seq/Z3.Seq.Semantics.fst", "theories/bv/Z3.Bv.Semantics.fst",
                             "Z3ResolutionProofTheory.fst", "Z3DatatypeLemma.fst",
                             "Z3Definitions.fst", "Z3BooleanRewrite.fst",
                             "Z3BinderSubstitution.fst", "Z3QuantifierPull.fst"}
                if module in {"semantics/Z3.Semantics.Model.fst", "glue/document/Z3.Document.Soundness.fst", "theories/arith/real/Z3.Arith.Real.ReplayTests.fst", "theories/array/Z3.Array.Soundness.fst", "theories/array/Z3.Array.SoundnessTests.fst",
                              "theories/array/Z3.Array.EqualitySoundness.fst", "theories/finite_field/Z3.FiniteField.Soundness.fst",
                              "theories/quantifier/Z3.Lambda.RootTests.fst", "theories/quantifier/Z3.Quantifier.InstantiationRootTests.fst",
                              "ast/Z3.Ast.SubstitutionTests.fst", "theories/quantifier/Z3.Quantifier.NnfReplay.fst",
                              "glue/proof/Z3.Proof.Checker.fst", "glue/proof/Z3.Proof.CheckerTests.fst"}:
                    forbidden.remove("theories/array/Z3.Array.Semantics.fst")
                if module in {"semantics/Z3.Semantics.Model.fst", "glue/document/Z3.Document.Soundness.fst", "theories/arith/real/Z3.Arith.Real.ReplayTests.fst", "theories/bv/Z3.Bv.Syntax.fst", "theories/bv/Z3.Bv.Soundness.fst",
                              "theories/bv/Z3.Bv.SoundnessTests.fst", "theories/quantifier/Z3.Lambda.RootTests.fst",
                              "theories/quantifier/Z3.Quantifier.InstantiationRootTests.fst"}:
                    forbidden.remove("theories/bv/Z3.Bv.Semantics.fst")
                self.assertFalse(dependencies & forbidden, dependencies)

    def test_sorted_checker_does_not_import_legacy_document_checker(self):
        dependencies = checker_scope.dependency_closure(
            checker_scope.dependency_command(FSTAR, ["glue/proof/Z3.Proof.Checker.fst"]))
        self.assertIn("glue/document/Z3.Document.Preparation.fst", dependencies)
        self.assertFalse(dependencies & {"Z3ProofDocument.fst", "Z3UnifiedProof.fst",
                                         "Z3TheoryNormalize.fst", "Z3ValueTheory.fst"},
                         dependencies)


class SelectionTests(unittest.TestCase):
    roots = ["glue/proof/Z3.Proof.Checker.fst", "glue/native/Z3.Native.Api.fsti", "glue/native/Z3.Native.Proof.fst"]

    def test_checker_scope_verifies_the_production_closure_in_manifest_order(self):
        modules, tests = checker_scope.select(MANIFEST, "ocaml", False, closure(), self.roots)
        self.assertEqual(modules, [m for m in MANIFEST["modules"] if m not in OUTSIDE_CLOSURE])
        self.assertEqual(tests, [])
        self.assertIn("theories/arith/real/Z3.Arith.Real.ModelExtension.fst", modules)
        self.assertNotIn("util/Z3.Util.IdTable-c.cherry.fst", modules)

    def test_full_scope_verifies_every_registered_module_and_test(self):
        modules, tests = checker_scope.select(MANIFEST, "ocaml", True, closure(), self.roots)
        self.assertEqual(modules, MANIFEST["modules"])
        self.assertEqual(tests, MANIFEST["tests"])

    def test_cherry_scopes_add_the_cherry_overrides_root_and_tests(self):
        cherry = closure("glue/native/Z3.Native.Cherry.fsti", "glue/native/Z3.Native.Cherry.fst")
        modules, tests = checker_scope.select(MANIFEST, "cherry", False, cherry, ["glue/native/Z3.Native.Cherry.fst"])
        self.assertEqual(modules, [m for m in MANIFEST["modules"] if m in cherry]
                         + MANIFEST["cherry_modules"]
                         + ["glue/native/Z3.Native.Cherry.fsti", "glue/native/Z3.Native.Cherry.fst"])
        self.assertEqual(tests, [])
        modules, tests = checker_scope.select(MANIFEST, "cherry", True, cherry, ["glue/native/Z3.Native.Cherry.fst"])
        self.assertEqual(modules, MANIFEST["modules"] + MANIFEST["cherry_modules"]
                         + ["glue/native/Z3.Native.Cherry.fsti", "glue/native/Z3.Native.Cherry.fst"])
        self.assertEqual(tests, MANIFEST["tests"] + ["glue/native/Z3.Native.CherryTests.fst"])

    def test_a_test_module_in_the_checker_closure_fails_both_scopes(self):
        test = "theories/arith/real/Z3.Arith.Real.PowerTests.fst"
        for full in (False, True):
            with self.subTest(full=full), self.assertRaisesRegex(RuntimeError, re.escape(test)):
                checker_scope.select(MANIFEST, "ocaml", full, closure(test), self.roots)

    def test_an_unregistered_dependency_fails(self):
        with self.assertRaisesRegex(RuntimeError, "Z3Unregistered.fst"):
            checker_scope.select(MANIFEST, "ocaml", False, closure("Z3Unregistered.fst"), self.roots)

    def test_a_root_outside_the_closure_fails(self):
        with self.assertRaisesRegex(RuntimeError, "glue/proof/Z3.Proof.Checker.fst"):
            checker_scope.select(MANIFEST, "ocaml", False,
                                 closure(without=OUTSIDE_CLOSURE + ["glue/proof/Z3.Proof.Checker.fst"]), self.roots)

    def test_checker_extraction_entries_are_the_closure_implementations(self):
        entries = checker_scope.extraction_entries(MANIFEST, closure(), False)
        self.assertEqual(entries, [m for m in MANIFEST["modules"]
                                   if m not in OUTSIDE_CLOSURE and not m.endswith(".fsti")])
        self.assertNotIn("glue/native/Z3.Native.Api.fsti", entries)

    def test_full_extraction_entries_are_every_registered_implementation(self):
        entries = checker_scope.extraction_entries(MANIFEST, closure(), True)
        self.assertEqual(entries, [m for m in MANIFEST["modules"] if not m.endswith(".fsti")])
        self.assertTrue({m for m in OUTSIDE_CLOSURE if m.endswith('.fst')} <= set(entries))


class VerificationBatchTests(unittest.TestCase):
    def test_interfaces_and_alternate_implementations_are_isolated_from_clients(self):
        modules = ["Base.fst", "Abstract.fsti", "Abstract.fst", "Client.fst", "Leaf.fst",
                   "Abstract-c.cherry.fst", "Last.fst"]
        with tempfile.TemporaryDirectory() as directory:
            for module in modules:
                (Path(directory) / module).touch()
            self.assertEqual(list(checker_scope.verification_batches(modules, directory)),
                             [["Base.fst"], ["Abstract.fsti"], ["Abstract.fst"],
                              ["Client.fst", "Leaf.fst"], ["Abstract-c.cherry.fst"], ["Last.fst"]])

    def test_empty_scope_does_not_invoke_the_compiler(self):
        self.assertEqual(list(checker_scope.verification_batches([])), [])

    def test_changed_tests_and_their_dependencies_precede_unrelated_tests_without_skipping(self):
        modules = ["Base.fst", "Other.fst"]
        tests = ["Helper.fst", "Slow.fst", "Changed.fst", "Last.fst"]
        with tempfile.TemporaryDirectory() as directory:
            selected, batches = checker_scope.verification_plan(
                modules, tests, {"Base.fst", "Helper.fst", "Changed.fst"}, directory)
        self.assertEqual(selected, ["Helper.fst", "Changed.fst", "Slow.fst", "Last.fst"])
        self.assertEqual(batches, [modules, ["Helper.fst", "Changed.fst"], ["Slow.fst", "Last.fst"]])
        self.assertCountEqual([module for batch in batches for module in batch], modules + tests)

    def test_no_changed_tests_preserves_the_original_verification_batches(self):
        modules, tests = ["Base.fst"], ["Test.fst"]
        selected, batches = checker_scope.verification_plan(modules, tests, {"Base.fst"})
        self.assertEqual(selected, tests)
        self.assertEqual(batches, list(checker_scope.verification_batches(modules + tests)))

    def test_priority_cli_discovers_test_dependencies_without_changing_full_scope(self):
        roots = ["glue/proof/Z3.Proof.Checker.fst", "glue/native/Z3.Native.Api.fsti", "glue/native/Z3.Native.Proof.fst"]
        changed = "theories/quantifier/Z3.Quantifier.NnfSkolemTests.fst"
        helper = "theories/arith/linear/Z3.Arith.Linear.SyntaxTests.fst"
        output = io.StringIO()
        arguments = ["checker_scope.py", "--fstar", "fake-fstar", "--backend", "ocaml",
                     "--full", "--prioritize", "glue/proof/Z3.Proof.Checker.fst", "--prioritize", changed, *roots]
        with mock.patch.object(sys, "argv", arguments), redirect_stdout(output), \
             mock.patch.object(checker_scope, "dependency_closure",
                               side_effect=[closure(), {roots[0], helper, changed}]) as discover:
            checker_scope.main()
        selected = json.loads(output.getvalue())
        self.assertEqual(discover.call_args_list[1].args[0],
                         checker_scope.dependency_command(Path("fake-fstar"), [changed]))
        self.assertEqual(selected["priority_tests"], [changed])
        self.assertCountEqual(selected["modules"] + selected["tests"],
                              MANIFEST["modules"] + MANIFEST["tests"])
        priority_batches = [batch for batch in selected["batches"] if changed in batch]
        self.assertEqual(len(priority_batches), 1)
        self.assertCountEqual(priority_batches[0], [helper, changed])
        self.assertLess(selected["tests"].index(changed),
                        selected["tests"].index("theories/arith/real/Z3.Arith.Real.DocumentTests.fst"))


class IndependentWorkflowSelectionTests(unittest.TestCase):
    def select(self, extra=()):
        workflow = (ROOT.parent / ".github/workflows/pulse-checker-build.yml").read_text()
        script = workflow.split(
            'manifest = json.loads(Path("fstar/tools/checker_modules.json").read_text())\n', 1)[1]
        script = textwrap.dedent(script.split("          checker_scope.write_report(", 1)[0])
        dependencies = ["Z3IndependentModel.fsti", "Z3IndependentModel.fst",
                        "glue/native/Z3.Native.Checker.fsti", "glue/native/Z3.Native.Checker.fst"]
        namespace = {
            "checker_scope": checker_scope,
            "manifest": {"modules": ["util/Z3.Util.List.fst"], "cherry_modules": [],
                         "tests": dependencies + ["Z3IndependentTests.fst"]},
            "closure": {"util/Z3.Util.List.fst", *dependencies, *extra},
            "roots": ["glue/native/Z3.Native.Checker.fst"],
        }
        exec(script, namespace)
        return namespace, ["util/Z3.Util.List.fst", *dependencies]

    def test_registered_independent_dependencies_are_verified_without_unrelated_tests(self):
        selection, expected = self.select()
        self.assertEqual(selection["modules"], expected)
        self.assertEqual(selection["tests"], [])
        self.assertEqual(selection["manifest"]["tests"], ["Z3IndependentTests.fst"])

    def test_unregistered_independent_dependencies_are_still_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Z3IndependentUnregistered.fst"):
            self.select(["Z3IndependentUnregistered.fst"])

    def test_verification_uses_the_shared_dependency_scheduler(self):
        selection, modules = self.select()
        workflow = (ROOT.parent / ".github/workflows/pulse-checker-build.yml").read_text()
        script = workflow.split("roots, modules, tests)\n", 1)[1]
        script = textwrap.dedent(script.split(
            '          subprocess.run([\n'
            '              sys.executable, "fstar/tools/build_checker.py"', 1)[0])
        verifier = mock.Mock()
        exec(script, {**selection, "verify_checker": verifier, "fstar": "fstar",
                      "cache": "cache", "z3": "z3", "version": "5.4.1"})
        verifier.verify.assert_called_once_with(modules, "fstar", "cache", "z3", "5.4.1")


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


class SwarmScopeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="swarm-scope-")
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.source = self.directory / "source"
        self.source.mkdir()
        self.corpus = self.directory / "external-corpus"
        self.corpus.mkdir()
        self.names = ["accept.smt2", "partial.smt2", "later.smt2", "timeout.smt2", "empty.smt2", "unknown.smt2"]
        for name in self.names:
            (self.corpus / name).write_bytes(b"(set-logic QF_UF)" if name == "empty.smt2" else b"(check-sat)\n")
        self.calls = []
        self.unstable = False
        self.partial_timeout = False
        self.partial_names = {"partial.smt2"}
        self.checker_args = []
        self.chain = {"fstar_version": "fixture", "binaries": {"ocaml": "d" * 64}}

    def make_round(self, name, previous=None, sha="a" * 40, checker_context="1" * 64):
        root = self.directory / name
        (root / "output").mkdir(parents=True)
        (root / "pulse-swarm-prepare-wsl.sh").write_bytes(b"fixture bootstrap")
        for checker in ("baseline-checker", "candidate-checker"):
            (root / checker).write_bytes(checker.encode())
        prepared = {"ready": True, "source_sha": sha, "checker_wsl": str(root / "baseline-checker")}
        task = {"mode": "work", "lane": "fstar-1", "source_sha": sha,
                "corpus_sha": "c" * 40,
                "checker_context": checker_context, "workflow_run_id": "42",
                "prepared_checker": prepared,
                "prepared_validation": {**prepared, "checker_wsl": str(root / "candidate-checker")}}
        run_swarm_scope.write_json(root / "task.json", task)
        inputs = [{"git_path": name, "git_blob": run_swarm_scope.input_identity(self.corpus / name)[0],
                   "source_path": str(self.corpus / name)} for name in self.names]
        run_swarm_scope.write_json(root / "output/benchmark-selection.json", {
            "source_sha": sha, "corpus_sha": task["corpus_sha"], "inputs": inputs})
        if previous:
            run_swarm_scope.write_json(root / "accepted-previous/accepted-benchmarks.json",
                                       run_swarm_scope.read_json(previous / "accepted/accepted-benchmarks.json"))
        return root

    def fake_replay(self, args):
        self.calls.append([path.name for path in args.inputs])
        self.checker_args.append(list(args.checker_arg))
        args.output.mkdir(parents=True)
        rows = []
        for path in args.inputs:
            partial = path.name in self.partial_names and args.checker.name != "candidate-checker"
            pending = 5 if self.unstable and not args.fair_share_timeout else 3
            queries = [] if path.name == "empty.smt2" else [
                {"query": 1, "solver": "unknown"} if path.name == "unknown.smt2" else
                {"query": 1, "solver": "unsat", "verdict": "PARTIAL" if partial else "ACCEPT",
                 "pending": pending if partial else 0}]
            timeout = path.name == "timeout.smt2" or (partial and self.partial_timeout)
            rows.append({"path": path.relative_to(args.corpus).as_posix(),
                         "sha256": run_swarm_scope.file_sha256(path), "expected_queries": len(queries),
                         "outcome": "TIMEOUT" if timeout else "COMPLETED", "queries": queries})
        run_swarm_scope.write_json(args.output / "selection.json", {
            "selected": len(rows), "checker_sha256": run_swarm_scope.file_sha256(args.checker)})
        proofs = [q for row in rows for q in row["queries"] if q["solver"] == "unsat"]
        run_swarm_scope.write_json(args.output / "summary.json", {
            "sessions_completed": sum(row["outcome"] == "COMPLETED" for row in rows),
            "proof_verdicts": len(proofs), "proof_unknown": 0,
            "proof_partial": sum(q["verdict"] == "PARTIAL" for q in proofs),
            "proof_accept": sum(q["verdict"] == "ACCEPT" for q in proofs)})
        (args.output / "results.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
        return 0

    def execute(self, root, phase="baseline"):
        with mock.patch.object(run_swarm_scope, "toolchain_context", return_value=self.chain):
            run_swarm_scope.run(root, self.source, phase, corpus=self.corpus, replay_fn=self.fake_replay)

    def test_scans_every_input_past_the_first_partial_and_archives_only_complete_accepts(self):
        root = self.make_round("first")
        self.execute(root)
        self.assertEqual(self.calls, [self.names, ["partial.smt2"]])
        self.assertEqual(self.checker_args, [[], ["--readable"]])
        ledger = run_swarm_scope.read_json(root / "accepted/accepted-benchmarks.json")
        self.assertEqual([entry["git_path"] for entry in ledger["accepted"]], ["accept.smt2", "later.smt2"])
        selected = run_swarm_scope.read_json(root / "output/selected-cases.json")
        self.assertEqual([entry["git_path"] for entry in selected], ["partial.smt2"])
        target = run_swarm_scope.read_json(root / "output/repair-selection.json")
        self.assertTrue(target["needs_repair"])
        self.assertEqual(target["queries"], [{"query": 1, "solver": "unsat", "verdict": "PARTIAL", "pending": 3}])
        summary = run_swarm_scope.read_json(root / "output/scope/summary.json")
        self.assertEqual((summary["assigned"], summary["attempted"], summary["skipped_accepted"]), (6, 6, 0))
        self.assertEqual(summary["fresh"]["UNKNOWN"], 1)
        self.assertEqual((self.corpus / "partial.smt2").read_bytes(), b"(check-sat)\n")
        self.assertFalse((self.source / "partial.smt2").exists())

    def test_scope_rejects_an_assignment_from_another_corpus_revision(self):
        root = self.make_round("wrong-corpus")
        assignment = run_swarm_scope.read_json(root / "output/benchmark-selection.json")
        assignment["corpus_sha"] = "d" * 40
        run_swarm_scope.write_json(root / "output/benchmark-selection.json", assignment)
        with self.assertRaisesRegex(ValueError, "does not match the pinned corpus"):
            self.execute(root)
        self.assertEqual(self.calls, [])

    def test_next_round_rotates_to_another_reproducible_partial(self):
        self.partial_names.add('later.smt2')
        root = self.make_round('rotated')
        task = run_swarm_scope.read_json(root / 'task.json')
        task['previous_target'] = 'partial.smt2'
        run_swarm_scope.write_json(root / 'task.json', task)
        self.execute(root)
        selected = run_swarm_scope.read_json(root / 'output/selected-cases.json')
        self.assertEqual(selected[0]['git_path'], 'later.smt2')

    def test_next_round_skips_archived_accepts_across_workflow_only_source_revisions(self):
        first = self.make_round("first")
        self.execute(first)
        second = self.make_round("second", first, sha="b" * 40)
        self.calls.clear()
        self.execute(second)
        self.assertEqual(self.calls[0], self.names[1:2] + self.names[3:])
        self.assertEqual(run_swarm_scope.read_json(second / "output/scope/summary.json")["skipped_accepted"], 2)
        ledger = run_swarm_scope.read_json(second / "accepted/accepted-benchmarks.json")
        self.assertTrue(all(entry["source_sha"] == "a" * 40 for entry in ledger["accepted"]))

    def test_changed_input_checker_or_toolchain_invalidates_only_matching_historical_evidence(self):
        first = self.make_round("first")
        self.execute(first)
        (self.corpus / "accept.smt2").write_bytes(b"; changed original input\n(check-sat)\n")
        changed = self.make_round("input", first)
        self.calls.clear()
        self.execute(changed)
        self.assertIn("accept.smt2", self.calls[0])
        self.assertNotIn("later.smt2", self.calls[0])
        for kind in ("checker", "toolchain"):
            if kind == "toolchain":
                self.chain = {"fstar_version": "changed", "binaries": {"ocaml": "e" * 64}}
            changed = self.make_round(kind, first, checker_context="2" * 64 if kind == "checker" else "1" * 64)
            self.calls.clear()
            self.execute(changed)
            self.assertEqual(self.calls[0], self.names)

    def test_interrupted_partial_is_never_selected_and_unstable_reproduction_blocks_inference(self):
        interrupted = self.make_round("interrupted")
        self.partial_timeout = True
        self.execute(interrupted)
        self.assertEqual(run_swarm_scope.read_json(interrupted / "output/selected-cases.json"), [])
        self.assertFalse(run_swarm_scope.read_json(interrupted / "output/repair-selection.json")["needs_repair"])
        self.partial_timeout = False
        self.unstable = True
        unstable = self.make_round("unstable")
        with self.assertRaisesRegex(ValueError, "did not reproduce"):
            self.execute(unstable)
        self.assertFalse(run_swarm_scope.read_json(unstable / "output/repair-selection.json")["needs_repair"])
        self.assertEqual(len(run_swarm_scope.read_json(unstable / "accepted/accepted-benchmarks.json")["accepted"]), 2)

    def test_candidate_replays_exactly_one_pinned_benchmark_without_promoting_candidate_accepts(self):
        root = self.make_round("first")
        self.execute(root)
        archived = (root / "accepted/accepted-benchmarks.json").read_bytes()
        self.calls.clear()
        self.execute(root, "validation")
        self.assertEqual(self.calls, [["partial.smt2"]])
        self.assertEqual((root / "accepted/accepted-benchmarks.json").read_bytes(), archived)
        self.assertTrue(run_swarm_scope.read_json(root / "output/validation/build-passed.json")["tests"])

    def test_an_all_cached_scope_has_no_fresh_accept_claim_or_inference_target(self):
        self.names = ["accept.smt2", "later.smt2"]
        first = self.make_round("first")
        self.execute(first)
        second = self.make_round("second", first)
        self.calls.clear()
        self.execute(second)
        self.assertEqual(self.calls, [[]])
        summary = run_swarm_scope.read_json(second / "output/scope/summary.json")
        self.assertEqual((summary["attempted"], summary["skipped_accepted"], summary["fresh"]), (0, 2, {}))
        self.assertFalse(run_swarm_scope.read_json(second / "output/repair-selection.json")["needs_repair"])

    @unittest.skipUnless(os.name == "posix", "WSL toolchain paths are POSIX")
    def test_toolchain_fingerprint_tracks_actual_reported_dependencies(self):
        root = self.make_round("chain")
        zarith = root / "switch/lib/zarith"
        zarith.mkdir(parents=True)
        (root / "switch/bin").mkdir()
        for path in (zarith / "zarith.cmxa", zarith / "libzarith.a",
                     root / "switch/bin/ocamlopt", root / "fstar", root / "configured-cxx"):
            path.write_bytes(b"fixture toolchain")
        task = run_swarm_scope.read_json(root / "task.json")
        task["fstar_executable"] = str(root / "fstar")
        task["prepared_checker"]["arguments"] = {"Z3WindowsBuildDir": str(root / "z3")}
        (root / "z3").mkdir()
        cache = root / "z3/CMakeCache.txt"
        compiler = f"CMAKE_CXX_COMPILER:FILEPATH={root / 'configured-cxx'}\n"
        cache.write_text(compiler + "CMAKE_CXX_FLAGS:STRING=-O2\n")
        run_swarm_scope.write_json(root / "output/preparation/scope-ocaml.json", {
            "source_sha": task["source_sha"], "backend": "ocaml", "fstar": "fixture"})
        run_swarm_scope.write_json(root / "readiness/readiness.json", {
            "checks": [{"detail": str(zarith) + "\nwarning: fixture"}]})
        before = run_swarm_scope.toolchain_context(root, task)
        (zarith / "libzarith.a").write_bytes(b"updated dependency")
        after = run_swarm_scope.toolchain_context(root, task)
        self.assertNotEqual(before["binaries"]["libzarith"], after["binaries"]["libzarith"])
        self.assertEqual(before["binaries"]["c++"], run_swarm_scope.file_sha256(root / "configured-cxx"))
        cache.write_text(compiler + "CMAKE_CXX_FLAGS:STRING=-O3\n")
        self.assertNotEqual(after["configuration"], run_swarm_scope.toolchain_context(root, task)["configuration"])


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
        shutil.copytree(ROOT / "runtime/ocaml", fstar / "runtime/ocaml")
        (fstar / "tools").mkdir()
        for name in ("build_ocaml_checker.ps1", "checker_scope.py", "checker_modules.json", "verify_checker.py"):
            shutil.copy(ROOT / "tools" / name, fstar / "tools" / name)
        for module in MANIFEST["modules"] + MANIFEST["cherry_modules"] + MANIFEST["tests"]:
            (fstar / module).parent.mkdir(parents=True, exist_ok=True)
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
        dependencies = dep_output(
            fstar, [n for n in names if n.endswith(".fst")], [n for n in names if n.endswith(".fsti")])
        dependencies += "".join(f"\n{name}.checked: {name}\n"
                                for name in OUTSIDE_CLOSURE + MANIFEST["tests"])
        (temporary / "dep.txt").write_text(dependencies)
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
        verification_commands = []
        self.assertTrue((temporary / "fstar.log").is_file(), result.stdout + result.stderr)
        for line in (temporary / "fstar.log").read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if "--cache_checked_modules" in parts:
                verification_commands.append(parts)
                verified.extend(part for part in parts if part.endswith((".fst", ".fsti")))
                sources = [part for part in parts if part.endswith((".fst", ".fsti"))]
                if len(sources) > 1:
                    self.assertEqual(parts[parts.index("--ext") + 1], "fly_deps=0")
                for module in sources:
                    if module.endswith(".fsti") or (ROOT / module).with_suffix(".fsti").is_file():
                        self.assertEqual(len(sources), 1)
                self.assertEqual(parts[parts.index("--warn_error") + 1], "@1..999")
                self.assertEqual(parts[parts.index("--smt") + 1], str(temporary / "install/bin/z3"))
                self.assertEqual(parts[parts.index("--z3version") + 1], "5.4.0")
            if "--codegen" in parts:
                entries = [parts[i + 1] for i, part in enumerate(parts) if part == "--custard_entry_module"]
        self.assertTrue(verification_commands, result.stdout + result.stderr)
        native_script = temporary / "native.sh"
        self.assertTrue(native_script.is_file(), result.stdout + result.stderr)
        native = native_script.read_text(encoding="utf-8")
        self.assertNotIn("cmake --build", native)
        self.assertIn(f'z3_install="{temporary / "install"}"', native)
        report = json.loads((temporary / "report/scope-ocaml.json").read_text(encoding="utf-8"))
        return result, verified, entries, native, report

    def test_without_run_tests_only_the_closure_is_verified_and_no_tests_are_built(self):
        result, verified, entries, native, report = self.build()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertCountEqual(verified, [m for m in MANIFEST["modules"] if m not in OUTSIDE_CLOSURE])
        self.assertEqual(entries, [Path(m).stem for m in MANIFEST["modules"]
                                   if m not in OUTSIDE_CLOSURE and m.endswith(".fst")])
        self.assertNotIn("--run-tests", native)
        self.assertNotIn("native-tests", native)
        self.assertIn("/report/scope-cherry.json", native)
        self.assertEqual((report["mode"], report["native_tests"]), ("checker", False))
        self.assertCountEqual(report["selected_modules"], verified)
        self.assertEqual(sorted(report["registered_not_selected"]),
                         sorted(OUTSIDE_CLOSURE + MANIFEST["tests"]))

    def test_run_tests_verifies_every_module_and_test_then_runs_native_tests(self):
        result, verified, entries, native, report = self.build("-RunTests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Native checker CLI tests failed", result.stdout + result.stderr)
        self.assertCountEqual(verified, MANIFEST["modules"] + MANIFEST["tests"])
        self.assertEqual(entries, [Path(m).stem for m in MANIFEST["modules"] if m.endswith(".fst")])
        self.assertIn("--run-tests", native)
        self.assertIn("native-tests", native)
        self.assertEqual((report["mode"], report["registered_not_selected"]), ("full", []))

    def test_checker_and_native_tests_reuse_compiled_production_objects(self):
        _, _, _, native, _ = self.build("-RunTests")
        commands = native[native.index("link_order=$("):native.index("./native-tests") + len("./native-tests")]
        bridge = Path(shlex.split(next(line for line in commands.splitlines()
                                      if line.startswith("cp ")))[1])
        bridge.write_text("(* native test fixture *)\n")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            compiler = root / "ocamlfind"
            compiler.write_text(textwrap.dedent('''\
                #!/usr/bin/env python3
                import json, os, pathlib, sys
                if sys.argv[1] == "ocamldep":
                    print("Shared.ml main.ml")
                else:
                    args = sys.argv[2:]
                    with open(os.environ["COMPILE_LOG"], "a") as log:
                        log.write(json.dumps(args) + "\\n")
                    if "-o" in args:
                        target = pathlib.Path(args[args.index("-o") + 1])
                        target.write_text("#!/bin/sh\\nexit 0\\n")
                        target.chmod(0o755)
                '''))
            compiler.chmod(0o755)
            log = root / "compile.jsonl"
            result = subprocess.run(["bash", "-c", 'z3_install=/fixture\n' + commands], cwd=root,
                                    env=dict(os.environ, PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
                                             COMPILE_LOG=str(log)), capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual([arg for call in calls for arg in call if arg.endswith(".ml")],
                             ["Shared.ml", "main.ml", "test_native_bridge.ml"])
            self.assertTrue(any("Shared.cmx" in call and "main.cmx" in call for call in calls))
            self.assertTrue(any("Shared.cmx" in call and "test_native_bridge.ml" in call and
                                "main.cmx" not in call for call in calls))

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

    def test_native_preparation_requires_runtime_code(self):
        result, verified, entries, native, report = self.build(isolated_extraction=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("glue/definition/Z3.Definition.Syntax.fst", verified)
        preparation, separator, _ = native.partition("eval $(opam env ")
        self.assertTrue(separator, "Cannot isolate native preparation from toolchain/build commands")
        output = Path(shlex.split(next(line for line in preparation.splitlines()
                                     if line.startswith("mkdir -p ")))[2])
        self.assertFalse((output.parent / "fstar/build_extract").exists())
        extracted = output.parent / "extract"
        extracted.mkdir(parents=True, exist_ok=True)
        modules = shlex.split(preparation.split("for module in ", 1)[1].split("; do", 1)[0])
        for module in modules:
            (extracted / module).write_text("(* extracted fixture *)\nlet value = true\n")
        (extracted / "Z3_Proof_BinderScope.ml").write_text(
            "(* extracted fixture *)\nlet name_length = "
            "(fun s -> BatList.init (BatUTF8.length s) (fun i -> BatUChar.code (BatUTF8.get s i)))\n")
        result = subprocess.run(["bash", "-c", preparation], capture_output=True,
                                text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("FStar_String.list_of_string",
                      (output / "Z3_Proof_BinderScope.ml").read_text())
        (extracted / "Z3_Definition_Recognition.ml").unlink()
        result = subprocess.run(["bash", "-c", preparation], capture_output=True,
                                text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Z3_Definition_Recognition.ml", result.stderr)


@unittest.skipUnless(os.name == "posix" and PWSH and shutil.which("git"),
                     "needs PowerShell and git on a POSIX host")
class SwarmReplayWiringTests(unittest.TestCase):
    def replay(self, phase="baseline", needs_repair=True):
        temporary = Path(tempfile.mkdtemp(prefix="swarm-replay-"))
        self.addCleanup(shutil.rmtree, temporary)
        source = temporary / "source"
        source.mkdir()
        task = {"source_directory": str(source), "output_directory": str(temporary / "output"),
                "corpus_directory": str(temporary / "external-corpus")}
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
                ConvertTo-Json -InputObject $arguments | Set-Content -LiteralPath $env:REPLAY_CALLS
                if ($env:REPLAY_PHASE -eq 'baseline') {
                    @{needs_repair = $env:REPAIR_NEEDED -eq 'true'} | ConvertTo-Json |
                        Set-Content (Join-Path $env:SWARM_ROOT 'output/repair-selection.json')
                }
                $global:LASTEXITCODE = 0
            }
            & (Join-Path $env:SWARM_ROOT 'baseline.ps1') -Phase $env:REPLAY_PHASE
        """))
        result = subprocess.run([PWSH, "-NoProfile", "-File", wrapper], capture_output=True,
                                text=True, timeout=30, env=dict(
                                    os.environ, SWARM_ROOT=str(temporary), GITHUB_WORKSPACE=str(temporary),
                                    GITHUB_OUTPUT=str(temporary / "github-output"), REPLAY_PHASE=phase,
                                    REPLAY_CALLS=str(temporary / "calls"),
                                    REPAIR_NEEDED="true" if needs_repair else "false"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return temporary, json.loads((temporary / "task.json").read_text())

    def test_baseline_invokes_the_trusted_scope_driver_and_forwards_its_repair_flag(self):
        directory, _ = self.replay()
        arguments = json.loads((directory / "calls").read_text())
        self.assertEqual(arguments[:2], ["--exec", "python3"])
        self.assertTrue(arguments[2].endswith("run_swarm_scope.py"))
        self.assertEqual(arguments[arguments.index("--corpus") + 1], str(directory / "external-corpus"))
        self.assertEqual(arguments[-2:], ["--phase", "baseline"])
        self.assertIn("needs-repair=true", (directory / "github-output").read_text())

    def test_no_selected_partial_does_not_authorize_an_agent(self):
        directory, _ = self.replay(needs_repair=False)
        self.assertIn("needs-repair=false", (directory / "github-output").read_text())

    def test_validation_does_not_emit_a_new_inference_flag(self):
        directory, _ = self.replay(phase="validation")
        arguments = json.loads((directory / "calls").read_text())
        self.assertEqual(arguments[-2:], ["--phase", "validation"])
        self.assertFalse((directory / "github-output").exists())


if __name__ == "__main__":
    unittest.main()
