"""Verify and extract the family-specific certified arena reducers."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

import checker_scope


ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "fstar" / "glue/arena/Z3.Arena.Protocol.fst"
TESTS = [ROOT / "fstar" / "glue/arena" / name for name in
         ("Z3.Arena.RewriterTests.fst", "seq/Z3.Arena.Seq.RewriterTests.fst",
          "seq/Z3.Arena.Seq.BoundsTests.fst", "seq/Z3.Arena.Seq.PredicateTests.fst",
          "seq/Z3.Arena.Seq.ClosureTests.fst")]
TESTS += [MODULE.parent / "finite_set" / "Z3.Arena.FiniteSet.RewriterTests.fst"]
DESTINATION = ROOT / "src" / "ast" / "arena" / "generated"
PRODUCERS = [MODULE.parent / theory.lower() / f"Z3.Arena.{theory}.Rewriter.fst"
             for theory in ("Bool", "Arith", "Bv", "Seq")]
PRODUCERS += [MODULE.parent / "finite_set" / "Z3.Arena.FiniteSet.Rewriter.fst"]
FINITE_SET = PRODUCERS[-1]
ARRAY = MODULE.parent / "array" / "Z3.Arena.Array.Rewriter.fst"
PRODUCERS += [ARRAY]
TESTS += [ARRAY.with_name("Z3.Arena.Array.RewriterTests.fst")]
DATATYPE = MODULE.parent / "datatype" / "Z3.Arena.Datatype.Rewriter.fst"
PRODUCERS += [DATATYPE]
TESTS += [DATATYPE.with_name("Z3.Arena.Datatype.RewriterTests.fst")]
FINITE_FIELD = MODULE.parent / "finite_field" / "Z3.Arena.FiniteField.Rewriter.fst"
PRODUCERS += [FINITE_FIELD]
TESTS += [FINITE_FIELD.with_name("Z3.Arena.FiniteField.RewriterTests.fst")]
PB = MODULE.parent / "pb" / "Z3.Arena.Pb.Rewriter.fst"
PRODUCERS += [PB]
TESTS += [PB.with_name("Z3.Arena.Pb.RewriterTests.fst")]
FLOATING_POINT = MODULE.parent / "fp" / "Z3.Arena.FloatingPoint.Rewriter.fst"
PRODUCERS += [FLOATING_POINT]
TESTS += [FLOATING_POINT.with_name("Z3.Arena.FloatingPoint.RewriterTests.fst")]
FLOATING_POINT_ARITHMETIC = FLOATING_POINT.with_name("Z3.Arena.FloatingPoint.Arithmetic.fst")
PRODUCERS += [FLOATING_POINT_ARITHMETIC]
TESTS += [FLOATING_POINT_ARITHMETIC.with_name("Z3.Arena.FloatingPoint.ArithmeticTests.fst")]
BASIC_CHOICE = MODULE.parent / "bool" / "Z3.Arena.Bool.Choice.fst"
PRODUCERS += [BASIC_CHOICE]
TESTS += [BASIC_CHOICE.with_name("Z3.Arena.Bool.ChoiceTests.fst")]
COMPLEX = MODULE.parent / "complex" / "Z3.Arena.Complex.Rewriter.fst"
COMPLEX_PROOFS = [ROOT / "fstar" / "theories" / "complex" / "Z3.Complex.fst"]
PRODUCERS += [COMPLEX]
TESTS += [COMPLEX.with_name("Z3.Arena.Complex.RewriterTests.fst")]
PROOFS = [MODULE.parent / "bv" / f"Z3.Arena.Bv.{name}.fst" for name in (
    "Semantics", "CertificateModel", "CoreCertificates", "StructuralCertificates",
    "OperatorCertificates", "Certificates")]
PROOFS += [ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Semantics.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Search.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.SelfReplacementLaws.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Character.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.PredicateLaws.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Rewrites.fst",
           ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.TraversalLaws.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Bounds.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.AccessPrefix.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Lex.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.ClippedLength.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.MapLength.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Reverse.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Loops.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.StarClosures.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Predicates.fst"]
PROOFS += [*[ROOT / "fstar" / "theories" / "regex" / f"Z3.Regex.{name}.fst"
             for name in ("Semantics", "Rewrites", "LoopLaws")],
           MODULE.parent / "seq" / "Z3.Arena.Seq.Closures.fst"]
FINITE_SET_PROOFS = [ROOT / "fstar" / "theories" / "finite_set" / name
                     for name in ("Z3.FiniteSet.Semantics.fst", "Z3.FiniteSet.EqualityDispatch.fst")]
PROOFS += FINITE_SET_PROOFS


def output_name(module, suffix):
    return module.stem.replace(".", "_") + "." + suffix


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command):
    command = [str(arg) for arg in command]
    print("+", " ".join(command), flush=True)
    return subprocess.run(command, check=True, text=True, capture_output=True).stdout


def stage_sources(directory, destination):
    destination.mkdir(parents=True, exist_ok=True)
    selected = set()
    for parent in checker_scope.source_directories(directory):
        for source in parent.iterdir():
            if source.is_file() and source.suffix in (".fst", ".fsti"):
                relative = source.relative_to(directory)
                selected.add(relative)
                target = destination / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                if not target.is_file() or digest(source) != digest(target):
                    shutil.copyfile(source, target)
    for target in destination.rglob("*"):
        if target.is_file() and target.suffix in (".fst", ".fsti") and target.relative_to(destination) not in selected:
            target.unlink()
    return destination


def build(args):
    output = args.build_dir.resolve()
    cache = output / "cache"
    generated = output / "generated"
    cache.mkdir(parents=True, exist_ok=True)
    generated.mkdir(parents=True, exist_ok=True)
    fstar = args.fstar.resolve()
    smt = args.smt.resolve()
    scope = ("Basic" if getattr(args, "basic_only", False) else
             "Complex" if getattr(args, "complex_only", False) else
             "FloatingPoint" if getattr(args, "floating_point_only", False) else
             "Pb" if getattr(args, "pb_only", False) else
             "FiniteField" if getattr(args, "finite_field_only", False) else
             "Datatype" if getattr(args, "datatype_only", False) else
             "Array" if getattr(args, "array_only", False) else "FiniteSet" if args.finite_set_only else "all")
    incremental = scope != "all"
    selected = (BASIC_CHOICE if scope == "Basic" else
                COMPLEX if scope == "Complex" else
                FLOATING_POINT if scope == "FloatingPoint" else PB if scope == "Pb" else
                FINITE_FIELD if scope == "FiniteField" else DATATYPE if scope == "Datatype"
                else ARRAY if scope == "Array" else FINITE_SET)
    producers = [selected] if incremental else PRODUCERS
    if scope == "FloatingPoint":
        producers.append(FLOATING_POINT_ARITHMETIC)
    tests = [producer.with_name(producer.stem + "Tests.fst") for producer in producers] if incremental else TESTS
    modules = (*(() if scope in ("Array", "Datatype", "FiniteField", "Pb", "FloatingPoint", "Basic", "Complex") else (MODULE,)),
               *(() if incremental else PROOFS),
               *(FINITE_SET_PROOFS if scope == "FiniteSet" else ()),
               *(COMPLEX_PROOFS if scope == "Complex" else ()), *producers, *tests)
    sources = [source for module in modules for source in (module.with_suffix(".fsti"), module)
               if source.is_file()]
    extracted = producers if incremental else (MODULE, *producers)
    names = [output_name(module, suffix) for module in extracted for suffix in ("c", "h")]
    previous = None
    if incremental:
        provenance = DESTINATION / "Z3_Arena_Protocol.json"
        previous = json.loads(provenance.read_text(encoding="utf-8"))
        if not previous["verified"]:
            raise RuntimeError("Cannot retain unverified producers")
        shared = {MODULE, MODULE.with_suffix(".fsti")}
        changed = {path.relative_to(ROOT).as_posix() for path in sources if path not in shared}
        changed.add(Path(__file__).resolve().relative_to(ROOT).as_posix())
        changed.update((DESTINATION / name).relative_to(ROOT).as_posix() for name in names)
        for name, expected in previous["files"].items():
            if name not in changed and digest(ROOT / name) != expected:
                raise RuntimeError(f"Unselected producer dependency changed: {name}")
    version = run([smt, "--version"]).strip()
    match = re.search(r"Z3 version (\d+\.\d+\.\d+)", version)
    if not match:
        raise RuntimeError(f"Cannot determine SMT backend version: {version}")
    parallel = scope in ("all", "FiniteSet", "FloatingPoint", "Basic", "Array", "Complex")
    directory = (stage_sources(ROOT / "fstar", output / "sources") if parallel else ROOT / "fstar")
    common = [fstar, "--message_format", "human", "--warn_error", "@1..999",
              "--cache_dir", cache, "--include", cache, *checker_scope.include_arguments(directory),
              "--smt", smt, "--z3version", match.group(1)]
    log = [run([fstar, "--version"]).strip(), version]
    verifier = Path(__file__).with_name("verify_checker.py").resolve()
    if parallel:
        roots = [source.relative_to(ROOT / "fstar") for source in sources]
        closure = checker_scope.verification_closure(
            checker_scope.dependency_command(fstar, roots, directory), directory)
        sources = [ROOT / "fstar" / name for name in sorted(closure)]
        start = time.monotonic()
        log.append(run([sys.executable, verifier, "--fstar", fstar, "--smt", smt,
                        "--z3version", match.group(1), "--cache-dir", cache,
                        "--jobs", str(getattr(args, "jobs", 4)), "--directory", directory,
                        *sorted(closure)]))
        timing = f"Verified complete {len(sources)}-source producer closure in {time.monotonic() - start:.2f}s"
        log.append(timing)
        print(timing, flush=True)
    else:
        for module in sources:
            start = time.monotonic()
            log.append(run([*common, "--query_stats", "--cache_checked_modules", module]))
            timing = f"Verified {module.name} in {time.monotonic() - start:.2f}s"
            log.append(timing)
            print(timing, flush=True)
    for module in extracted:
        entries = (["Z3.Arena.Protocol.classify", "Z3.Arena.Protocol.check", "Z3.Arena.Protocol.failed"]
                   if module == MODULE else
                   [f"{module.stem}.{'transport' if module == FINITE_SET else 'check' if module in (FINITE_FIELD, PB, BASIC_CHOICE) else 'classify' if module in (ARRAY, DATATYPE, FLOATING_POINT, FLOATING_POINT_ARITHMETIC, COMPLEX) else 'reduce'}"])
        if module == FINITE_SET:
            entries.append(f"{module.stem}.classify_extension")
            entries.append(f"{module.stem}.classify_equality")
        command = [*common, "--codegen", "C", "--odir", generated,
                   "-o", generated / output_name(module, "c")]
        for entry in entries:
            command += ["--custard_entry", entry]
        source = directory / module.relative_to(ROOT / "fstar") if parallel else module
        log.append(run([*command, source]))
    if parallel and any(digest(source) != digest(directory / source.relative_to(ROOT / "fstar"))
                        for source in sources):
        raise RuntimeError("Producer sources changed after staging; regenerate from a stable snapshot")
    for name in names:
        if name.endswith(".c") and "custard_init_globals" in (generated / name).read_text(encoding="utf-8"):
            raise RuntimeError(f"{name} requires mutable global initialization")
    directory = DESTINATION if incremental else generated
    header = (directory / output_name(MODULE, "h")).read_text(encoding="utf-8")
    base = dict(re.findall(r"struct (Z3_Arena_Protocol_\w+_s) (\{.*?\};)", header, re.S))
    if not base:
        raise RuntimeError("Missing shared protocol C ABI")
    for module in extracted:
        header = (generated / output_name(module, "h")).read_text(encoding="utf-8")
        layout = dict(re.findall(r"struct (Z3_Arena_Protocol_\w+_s) (\{.*?\};)", header, re.S))
        if module in (ARRAY, DATATYPE, FINITE_FIELD, PB, FLOATING_POINT, FLOATING_POINT_ARITHMETIC, BASIC_CHOICE, COMPLEX):
            if layout:
                raise RuntimeError("Private checker shadows the shared protocol ABI")
            continue
        if (not layout or any(base.get(name) != body for name, body in layout.items())
                or (module != FINITE_SET and layout != base)):
            raise RuntimeError("Generated theory modules disagree on the shared view/plan C ABI")
    files = {path.relative_to(ROOT).as_posix(): digest(path)
             for path in (*sources, Path(__file__).resolve(), Path(checker_scope.__file__).resolve(),
                          *((verifier,) if parallel else ()))}
    files.update({(DESTINATION / name).relative_to(ROOT).as_posix(): digest(generated / name)
                  for name in names})
    retained = {}
    if previous:
        retained = {name: value for name, value in previous["files"].items() if name not in files}
        files = {**retained, **files}
    metadata = {
        "fstar_version": log[0],
        "solver_version": version,
        "files": files,
        "backend": "Custard C",
        "verified": True,
        "verification_scope": scope,
    }
    if previous:
        parent = previous.get("retained_provenance") if previous.get("verification_scope") == scope else None
        if parent is None:
            parent = {
                "metadata_sha256": digest(DESTINATION / "Z3_Arena_Protocol.json"),
                "fstar_version": previous["fstar_version"],
                "solver_version": previous["solver_version"],
            }
            if previous.get("retained_provenance"):
                parent["earlier"] = previous["retained_provenance"]
        metadata["retained_provenance"] = {
            **parent,
            "files": sorted(retained),
        }
    (output / "verification.log").write_text("\n".join(log), encoding="utf-8")
    if args.check:
        for name in names:
            if (generated / name).read_bytes() != (DESTINATION / name).read_bytes():
                raise RuntimeError(f"Regenerated {name} differs from the checked-in checker")
        existing = json.loads((DESTINATION / "Z3_Arena_Protocol.json").read_text(encoding="utf-8"))
        if metadata["files"] != existing["files"]:
            raise RuntimeError("Certified reducer source/generated-file provenance differs")
    else:
        DESTINATION.mkdir(parents=True, exist_ok=True)
        for name in names:
            target = DESTINATION / name
            if not target.is_file() or target.read_bytes() != (generated / name).read_bytes():
                shutil.copyfile(generated / name, target)
        (DESTINATION / "Z3_Arena_Protocol.json").write_text(
            json.dumps(metadata, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("Verified certified reducers, extracted C, and provenance agree.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fstar", type=Path, required=True)
    parser.add_argument("--smt", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4,
                        help="Bounded proof workers for complete implementation closures")
    parser.add_argument("--finite-set-only", action="store_true",
                        help="Verify/extract only finite sets; reject changed retained dependencies")
    parser.add_argument("--array-only", action="store_true",
                        help="Verify/extract only arrays; reject changed retained dependencies")
    parser.add_argument("--datatype-only", action="store_true",
                        help="Verify/extract only datatypes; reject changed retained dependencies")
    parser.add_argument("--finite-field-only", action="store_true",
                        help="Verify/extract only finite fields; reject changed retained dependencies")
    parser.add_argument("--pb-only", action="store_true",
                        help="Verify/extract only pseudo-Booleans; reject changed retained dependencies")
    parser.add_argument("--floating-point-only", action="store_true",
                        help="Verify/extract only floating point and its complete proof closure")
    parser.add_argument("--basic-only", action="store_true",
                        help="Verify/extract only typed Basic choices and their complete proof closure")
    parser.add_argument("--complex-only", action="store_true",
                        help="Verify/extract only complex arithmetic and its complete proof closure")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if sum((args.array_only, args.finite_set_only, args.datatype_only, args.finite_field_only,
            args.pb_only, args.floating_point_only, args.basic_only, args.complex_only)) > 1:
        parser.error("Choose one incremental producer")
    try:
        build(args)
    except subprocess.CalledProcessError as error:
        print(error.stdout or "", end="")
        print(error.stderr or "", end="")
        raise SystemExit(error.returncode)
