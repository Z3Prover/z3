"""Extract and link the proof checker and its native regression drivers."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import checker_scope


ROOT = Path(__file__).resolve().parents[1]
RUNTIME = [
    "prims.ml", "Custard_Prims.ml", "fStar_Pervasives.ml",
    "fStar_Pervasives_Native.ml", "fStar_List_Tot_Base.ml", "fStar_String.ml",
    "fStar_UInt.ml", "fStar_FunctionalExtensionality.ml", "Z3_Native_Api.ml",
    "Z3_Checker_Cli.ml",
]
SCOPED_VARIABLE_LOOKUP = (
    "((Prims.op_Less n (FStar_List_Tot_Base.length scope)) && "
    "((=) (FStar_List_Tot_Base.index scope n) s))")


def run(command, *, cwd, timeout, env=None):
    print("+", " ".join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=cwd, text=True, capture_output=True, timeout=timeout,
                            env=env)
    if result.returncode:
        print(result.stdout, end="")
        print(result.stderr, end="")
        result.check_returncode()
    return result


def scope_lookup_body(text):
    bindings = re.findall(r"(?ms)^let matches\b[^\n]*=\n(.*?)(?=\n(?:let |type )|\Z)", text)
    if (len(bindings) != 1 or text.count("if ((=) n Prims.int_zero)") != 1 or
            text.count(SCOPED_VARIABLE_LOOKUP) != 1):
        raise RuntimeError("Unexpected extracted scope lookup fallback")
    return bindings[0].strip()


def realize_scope_lookup(text, scope_source=None):
    if text.count(SCOPED_VARIABLE_LOOKUP) != 1:
        raise RuntimeError("Unexpected extracted scoped variable lookup")
    return text.replace(SCOPED_VARIABLE_LOOKUP, scope_lookup_body(scope_source or ""))


def prepare_extracted_source(name, text, *, contextual_source=None, scope_source=None):
    lines = text.splitlines()
    lines.insert(2, "open Prims")
    rendered = ("\n".join(lines) + "\n").replace(
        "(fun s -> BatList.init (BatUTF8.length s) (fun i -> BatUChar.code (BatUTF8.get s i)))",
        "FStar_String.list_of_string")
    if name == "Z3_Proof_BinderScope.ml":
        original = (
            "let name_length (s : string) : Prims.int =\n"
            "  (count_cells Prims.int_zero (FStar_String.list_of_string s))")
        if rendered.count(original) != 1:
            raise RuntimeError("Unexpected extracted binder name_length binding")
        # Z3.Proof.BinderScopeSoundness.lemma_name_length proves this identity.
        rendered = rendered.replace(original, (
            "let name_length (s : string) : Prims.int =\n"
            "  (FStar_String.strlen s)"))
    if name == "Z3_Bool_NormalForm.ml":
        binding = r"(?ms)^let contextual_equivalent\b.*?(?=\n(?:let |type )|\Z)"
        replacements = re.findall(binding, contextual_source or "")
        if len(replacements) != 1 or len(re.findall(binding, rendered)) != 1:
            raise RuntimeError("Missing or duplicate verified contextual_equivalent binding")
        # Inline the verified equivalent body, avoiding a native module cycle.
        replacement = replacements[0].replace("Z3_Bool_NormalForm.", "")
        rendered = re.sub(binding, lambda _: replacement, rendered)
    if name == "Z3_Ast_Scope.ml":
        rendered = realize_scope_lookup(rendered, scope_source)
    if name == "Z3_Checker_ScopeLookup.ml":
        # Preserve the original fallback even outside the verified nat domain.
        scope_lookup_body(rendered)
    if re.search(r"Bat[A-Z][A-Za-z0-9_]*\.", rendered):
        raise RuntimeError(f"Unsupported Batteries dependency in {name}")
    return rendered


def build(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    extract = output / "extract"
    extract.mkdir()
    manifest = json.loads((ROOT / "tools" / "checker_modules.json").read_text())
    closure = checker_scope.verification_closure(
        checker_scope.dependency_command(
            args.fstar, ["glue/native/Z3.Native.Checker.fst"]))
    if "Z3ValueTheory.fst" in closure or "Z3UnifiedProof.fst" in closure:
        raise RuntimeError("Independent checker imports legacy value semantics")
    registered = manifest["modules"] + manifest["tests"]
    missing = closure - set(registered + manifest["cherry_modules"])
    if missing:
        raise RuntimeError(f"Unregistered dependencies: {sorted(missing)}")
    command = [
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(extract),
    ]
    for module in ("Z3.Native.Checker", "Z3.Native.Proof", "Z3.Checker.Main",
                   "Z3.FiniteField.Witness", "Z3.FiniteField.Replay",
                   "Z3.FiniteField.Document", "Z3.Checker.FieldFallback",
                   "Z3.Array.Document", "Z3.Definition.Ground",
                   "Z3.Definition.Document", "Z3.Definition.NnfDocument",
                   "Z3.Definition.SkolemReplay", "Z3.Definition.SkolemDocument",
                   "Z3.Bool.Context", "Z3.Checker.CertificateFallback",
                   "Z3.Document.RootReplay", "Z3.Checker.ScopeLookup",
                   "Z3.Document.CachedReplay", "Z3.Proof.BinderScope",
                   "Z3.Checker.SkolemFirst"):
        command.extend(["--custard_entry_module", module])
    command.append("glue/native/Z3.Native.Checker.fst")
    run(command, cwd=ROOT, timeout=args.timeout)

    for name in RUNTIME:
        shutil.copyfile(ROOT / "runtime/ocaml" / name, output / name)
    contextual_source = (extract / "Z3_Bool_Context.ml").read_text(encoding="utf-8")
    scope_source = (extract / "Z3_Checker_ScopeLookup.ml").read_text(encoding="utf-8")
    # OCaml module names ignore the case of the first letter: F* may extract
    # FStar_UInt.ml where the runtime provides fStar_UInt.ml.
    runtime_modules = {name[:1].upper() + name[1:] for name in RUNTIME}
    for source in extract.glob("*.ml"):
        if (source.name[:1].upper() + source.name[1:] in runtime_modules
                or source.name == "Z3_Bool_Context.ml"):
            continue
        rendered = prepare_extracted_source(
            source.name, source.read_text(encoding="utf-8"),
            contextual_source=contextual_source, scope_source=scope_source)
        (output / source.name).write_text(rendered, encoding="utf-8")
    files = sorted(path.name for path in output.glob("*.ml"))
    if "Z3ValueTheory.ml" in files:
        raise RuntimeError("Legacy value theory was extracted")
    include = args.install_dir / "lib" / "ocaml" / "z3"
    order = run(["ocamlfind", "ocamldep", "-I", str(include), "-sort", *files],
                cwd=output, timeout=args.timeout).stdout.split()
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *order, "-o", "checker"], cwd=output, timeout=args.timeout)
    test = "test_independent_skolem_replay.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    objects = [str(Path(name).with_suffix(".cmx")) for name in order
               if name not in ("Z3_Checker_Cli.ml", "Z3_Native_Checker.ml")]
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_skolem_replay"],
        cwd=output, timeout=args.timeout)
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = os.pathsep.join(
        filter(None, [str(args.install_dir / "lib"), env.get("LD_LIBRARY_PATH")]))
    run([str(output / "test_independent_skolem_replay")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_dependent_replay.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_dependent_replay"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_dependent_replay")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_cached_replay.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_cached_replay"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_cached_replay")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_integer_cut.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_integer_cut"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_integer_cut")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_bounds.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_bounds"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_bounds")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_binder_replay.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_binder_replay"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_binder_replay")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_boolean_context.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_boolean_context"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_boolean_context")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_scope_lookup.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_scope_lookup"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_scope_lookup")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_finite_field_document.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_finite_field_document"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_finite_field_document")], cwd=output,
        timeout=args.timeout, env=env)
    prime_extract = output / "prime-extract"
    prime_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(prime_extract), "--custard_entry_module", "Z3.FiniteField.Prime",
        "theories/finite_field/Z3.FiniteField.Prime.fst",
    ], cwd=ROOT, timeout=args.timeout)
    prime_source = (prime_extract / "Z3_FiniteField_Prime.ml").read_text(
        encoding="utf-8").splitlines()
    prime_source.insert(2, "open Prims")
    (output / "Z3_FiniteField_Prime.ml").write_text(
        "\n".join(prime_source) + "\n", encoding="utf-8")
    test = "test_independent_finite_field_prime.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", "Z3_FiniteField_Prime.ml", test,
         "-o", "test_independent_finite_field_prime"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_finite_field_prime")], cwd=output,
        timeout=args.timeout, env=env)
    modpow_extract = output / "modpow-extract"
    modpow_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(modpow_extract), "--custard_entry_module", "Z3.Arith.Integer.ModPow",
        "theories/arith/integer/Z3.Arith.Integer.ModPow.fst",
    ], cwd=ROOT, timeout=args.timeout)
    modpow_source = (modpow_extract / "Z3_Arith_Integer_ModPow.ml").read_text(
        encoding="utf-8").splitlines()
    modpow_source.insert(2, "open Prims")
    (output / "Z3_Arith_Integer_ModPow.ml").write_text(
        "\n".join(modpow_source) + "\n", encoding="utf-8")
    test = "test_independent_mod_pow.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", "Z3_Arith_Integer_ModPow.ml", test,
         "-o", "test_independent_mod_pow"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_mod_pow")], cwd=output,
        timeout=args.timeout, env=env)
    coprime_extract = output / "coprime-extract"
    coprime_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(coprime_extract), "--custard_entry_module", "Z3.Arith.NumberTheory.CoprimePower",
        "theories/arith/number_theory/Z3.Arith.NumberTheory.CoprimePower.fst",
    ], cwd=ROOT, timeout=args.timeout)
    coprime_sources = ["FStar_Math_Euclid.ml", "Z3_Arith_Integer_ModPow.ml",
                       "Z3_Arith_NumberTheory_CoprimePower.ml"]
    for name in coprime_sources:
        source = (coprime_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (output / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    test = "test_independent_coprime_power.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", *coprime_sources, test,
         "-o", "test_independent_coprime_power"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_coprime_power")], cwd=output,
        timeout=args.timeout, env=env)
    evidence_extract = output / "prime-evidence-extract"
    evidence_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(evidence_extract), "--custard_entry_module", "Z3.Arith.NumberTheory.PrimeEvidence",
        "theories/arith/number_theory/Z3.Arith.NumberTheory.PrimeEvidence.fst",
    ], cwd=ROOT, timeout=args.timeout)
    evidence_sources = ["FStar_Math_Euclid.ml", "Z3_Arith_Integer_ModPow.ml",
                        "Z3_FiniteField_Prime.ml", "Z3_Arith_NumberTheory_FactorPrime.ml",
                        "Z3_Arith_NumberTheory_CoprimePower.ml",
                        "Z3_Arith_NumberTheory_PrimeEvidence.ml"]
    for name in evidence_sources:
        source = (evidence_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (output / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    test = "test_independent_prime_evidence.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", *evidence_sources, test,
         "-o", "test_independent_prime_evidence"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_prime_evidence")], cwd=output,
        timeout=args.timeout, env=env)
    index_extract = output / "index-extract"
    index_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(index_extract), "--custard_entry_module", "Z3.Proof.Index",
        "--custard_entry_module", "Z3.Checker.ProofIndex", "glue/checker/Z3.Checker.ProofIndex.fst",
    ], cwd=ROOT, timeout=args.timeout)
    for name in ("Z3_Proof_Index.ml", "Z3_Checker_ProofIndex.ml"):
        source = (index_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (index_extract / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    for name in ("prims.ml", "fStar_List_Tot_Base.ml"):
        shutil.copyfile(output / name, index_extract / name)
    test = "test_independent_proof_index.ml"
    shutil.copyfile(ROOT / "tools" / test, index_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.ml", "fStar_List_Tot_Base.ml", "Z3_Proof_Index.ml",
         "Z3_Checker_ProofIndex.ml", test, "-o", "test_independent_proof_index"],
        cwd=index_extract, timeout=args.timeout)
    run([str(index_extract / "test_independent_proof_index")], cwd=index_extract,
        timeout=args.timeout, env=env)
    monomial_extract = output / "monomial-extract"
    monomial_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(monomial_extract), "--custard_entry_module",
        "Z3.FiniteField.Monomial", "theories/finite_field/Z3.FiniteField.Monomial.fst",
    ], cwd=ROOT, timeout=args.timeout)
    monomial_sources = ["FStar_Math_Fermat.ml", "Z3_FiniteField_Monomial.ml"]
    for name in monomial_sources:
        source = (monomial_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (output / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    test = "test_independent_finite_field_monomial.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", *monomial_sources, test,
         "-o", "test_independent_finite_field_monomial"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_finite_field_monomial")], cwd=output,
        timeout=args.timeout, env=env)
    polynomial_extract = output / "polynomial-extract"
    polynomial_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(polynomial_extract), "--custard_entry_module",
        "Z3.FiniteField.Polynomial", "theories/finite_field/Z3.FiniteField.Polynomial.fst",
    ], cwd=ROOT, timeout=args.timeout)
    polynomial_sources = [
        "FStar_Math_Fermat.ml", "Z3_FiniteField_Monomial.ml",
        "Z3_FiniteField_Polynomial.ml",
    ]
    for name in polynomial_sources:
        source = (polynomial_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (output / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    test = "test_independent_finite_field_polynomial.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", "fStar_List_Tot_Base.cmx", *polynomial_sources, test,
         "-o", "test_independent_finite_field_polynomial"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_finite_field_polynomial")], cwd=output,
        timeout=args.timeout, env=env)
    budget_extract = output / "budget-extract"
    budget_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(budget_extract), "--custard_entry_module",
        "Z3.FiniteField.Budget", "theories/finite_field/Z3.FiniteField.Budget.fst",
    ], cwd=ROOT, timeout=args.timeout)
    budget_sources = ["FStar_Math_Fermat.ml", "Z3_FiniteField_Monomial.ml",
                      "Z3_FiniteField_Polynomial.ml",
                      "Z3_FiniteField_Budget.ml"]
    for name in budget_sources:
        directory = (budget_extract if name == "Z3_FiniteField_Budget.ml"
                     else polynomial_extract if name == "Z3_FiniteField_Polynomial.ml"
                     else monomial_extract)
        source = (directory / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (output / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    test = "test_independent_finite_field_budget.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.cmx", "fStar_List_Tot_Base.cmx", *budget_sources, test,
         "-o", "test_independent_finite_field_budget"], cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_finite_field_budget")], cwd=output,
        timeout=args.timeout, env=env)
    replay_extract = output / "compact-replay-extract"
    replay_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(replay_extract), "--custard_entry_module",
        "Z3.FiniteField.CompactReplay", "theories/finite_field/Z3.FiniteField.CompactReplay.fst",
    ], cwd=ROOT, timeout=args.timeout)
    replay_sources = ["Z3_Proof_Index.ml", "Z3_FiniteField_Monomial.ml",
                      "Z3_FiniteField_Polynomial.ml",
                      "Z3_FiniteField_CompactReplay.ml"]
    for name in replay_sources:
        source = (replay_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (replay_extract / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    for name in ("prims.ml", "fStar_List_Tot_Base.ml"):
        shutil.copyfile(ROOT / "runtime/ocaml" / name, replay_extract / name)
    test = "test_independent_finite_field_compact_replay.ml"
    shutil.copyfile(ROOT / "tools" / test, replay_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.ml", "fStar_List_Tot_Base.ml", *replay_sources, test,
         "-o", "test_compact_replay"], cwd=replay_extract, timeout=args.timeout)
    run([str(replay_extract / "test_compact_replay")], cwd=replay_extract,
        timeout=args.timeout, env=env)
    metered_extract = output / "compact-metered-extract"
    metered_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(metered_extract), "--custard_entry_module",
        "Z3.FiniteField.CompactReplay", "--custard_entry_module",
        "Z3.Checker.ProofIndex", "--custard_entry_module",
        "Z3.FiniteField.CompactMetered", "theories/finite_field/Z3.FiniteField.CompactMetered.fst",
    ], cwd=ROOT, timeout=args.timeout)
    metered_sources = ["Z3_Proof_Index.ml", "Z3_Checker_ProofIndex.ml",
                       "Z3_FiniteField_Monomial.ml",
                       "Z3_FiniteField_Polynomial.ml",
                       "Z3_FiniteField_CompactReplay.ml",
                       "Z3_FiniteField_CompactMetered.ml"]
    for name in metered_sources:
        source = (metered_extract / name).read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        (metered_extract / name).write_text("\n".join(source) + "\n", encoding="utf-8")
    for name in ("prims.ml", "fStar_List_Tot_Base.ml"):
        shutil.copyfile(ROOT / "runtime/ocaml" / name, metered_extract / name)
    test = "test_independent_finite_field_compact_metered.ml"
    shutil.copyfile(ROOT / "tools" / test, metered_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "prims.ml", "fStar_List_Tot_Base.ml", *metered_sources, test,
         "-o", "test_compact_metered"], cwd=metered_extract, timeout=args.timeout)
    run([str(metered_extract / "test_compact_metered")], cwd=metered_extract,
        timeout=args.timeout, env=env)
    pac_extract = output / "compact-pac-extract"
    pac_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(pac_extract), "--custard_entry_module",
        "Z3.FiniteField.CompactReplay", "--custard_entry_module",
        "Z3.FiniteField.CompactPac", "--custard_entry_module",
        "Z3.FiniteField.CompactPacMetered", "--custard_entry_module",
        "Z3.Proof.Index", "theories/finite_field/Z3.FiniteField.CompactPacMetered.fst",
    ], cwd=ROOT, timeout=args.timeout)
    for path in pac_extract.glob("*.ml"):
        source = path.read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        path.write_text("\n".join(source) + "\n", encoding="utf-8")
    for name in ("prims.ml", "fStar_List_Tot_Base.ml"):
        shutil.copyfile(ROOT / "runtime/ocaml" / name, pac_extract / name)
    sources = sorted(path.name for path in pac_extract.glob("*.ml"))
    order = run(["ocamlfind", "ocamldep", "-sort", *sources],
                cwd=pac_extract, timeout=args.timeout).stdout.split()
    test = "test_independent_finite_field_compact_pac.ml"
    shutil.copyfile(ROOT / "tools" / test, pac_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", *order, test, "-o", "test_compact_pac"],
        cwd=pac_extract, timeout=args.timeout)
    run([str(pac_extract / "test_compact_pac")], cwd=pac_extract,
        timeout=args.timeout, env=env)
    test = "test_independent_finite_field_compact_pac_metered.ml"
    shutil.copyfile(ROOT / "tools" / test, pac_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", *order, test, "-o", "test_compact_pac_metered"],
        cwd=pac_extract, timeout=args.timeout)
    run([str(pac_extract / "test_compact_pac_metered")], cwd=pac_extract,
        timeout=args.timeout, env=env)
    certificate_extract = output / "compact-certificate-extract"
    certificate_extract.mkdir()
    run([
        str(args.fstar), "--warn_error", "@1..999", "--cache_dir", str(args.cache_dir),
        "--include", str(args.cache_dir), *checker_scope.include_arguments(ROOT),
        "--smt", str(args.z3_exe),
        "--z3version", args.z3_version, "--codegen", "OCaml", "--custard_split",
        "--odir", str(certificate_extract), "--custard_entry_module",
        "Z3.FiniteField.CompactCertificate", "--custard_entry_module",
        "Z3.FiniteField.Witness", "--custard_entry_module",
        "Z3.Ast.Tags", "theories/finite_field/Z3.FiniteField.CompactCertificate.fst",
    ], cwd=ROOT, timeout=args.timeout)
    for path in certificate_extract.glob("*.ml"):
        source = path.read_text(encoding="utf-8").splitlines()
        source.insert(2, "open Prims")
        path.write_text("\n".join(source) + "\n", encoding="utf-8")
    for name in ("prims.ml", "fStar_List_Tot_Base.ml"):
        shutil.copyfile(ROOT / "runtime/ocaml" / name, certificate_extract / name)
    sources = sorted(path.name for path in certificate_extract.glob("*.ml"))
    order = run(["ocamlfind", "ocamldep", "-sort", *sources],
                cwd=certificate_extract, timeout=args.timeout).stdout.split()
    test = "test_independent_finite_field_compact_certificate.ml"
    shutil.copyfile(ROOT / "tools" / test, certificate_extract / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", *order, test, "-o", "test_compact_certificate"],
        cwd=certificate_extract, timeout=args.timeout)
    run([str(certificate_extract / "test_compact_certificate")], cwd=certificate_extract,
        timeout=args.timeout, env=env)
    test = "test_independent_array_document.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_array_document"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_array_document")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_ground_definition.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_ground_definition"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_ground_definition")], cwd=output,
        timeout=args.timeout, env=env)
    test = "test_independent_definition_document.ml"
    shutil.copyfile(ROOT / "tools" / test, output / test)
    run(["ocamlfind", "ocamlopt", "-warn-error", "+a", "-package", "zarith,unix",
         "-linkpkg", "-I", str(include), "-ccopt", f"-L{args.install_dir / 'lib'}",
         "z3ml.cmxa", *objects, test, "-o", "test_independent_definition_document"],
        cwd=output, timeout=args.timeout)
    run([str(output / "test_independent_definition_document")], cwd=output,
        timeout=args.timeout, env=env)
    (output / "scope.json").write_text(json.dumps({
        "root": "glue/native/Z3.Native.Checker.fst", "modules": sorted(closure),
    }, indent=2) + "\n", encoding="utf-8")
    print(f"Built {output / 'checker'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fstar", type=Path, required=True)
    parser.add_argument("--z3-exe", type=Path, required=True)
    parser.add_argument("--z3-version", required=True)
    parser.add_argument("--install-dir", type=Path, required=True)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="New build directory")
    parser.add_argument("--timeout", type=int, default=110, help="Timeout per command in seconds")
    args = parser.parse_args()
    if args.timeout <= 0 or args.timeout > 120:
        parser.error("--timeout must be between 1 and 120 seconds")
    build(args)


if __name__ == "__main__":
    main()
