"""Verify and extract the family-specific certified arena reducers."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import time

import checker_scope


ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "fstar" / "glue/arena/Z3.Arena.Protocol.fst"
TESTS = [ROOT / "fstar" / "glue/arena" / name for name in
         ("Z3.Arena.RewriterTests.fst", "seq/Z3.Arena.Seq.RewriterTests.fst",
          "seq/Z3.Arena.Seq.BoundsTests.fst", "seq/Z3.Arena.Seq.PredicateTests.fst",
          "seq/Z3.Arena.Seq.ClosureTests.fst")]
DESTINATION = ROOT / "src" / "ast" / "arena" / "generated"
PRODUCERS = [MODULE.parent / theory.lower() / f"Z3.Arena.{theory}.Rewriter.fst"
             for theory in ("Bool", "Arith", "Bv", "Seq")]
PROOFS = [MODULE.parent / "bv" / f"Z3.Arena.Bv.{name}.fst" for name in (
    "Semantics", "CertificateModel", "CoreCertificates", "StructuralCertificates",
    "OperatorCertificates", "Certificates")]
PROOFS += [ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Semantics.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Bounds.fst",
           MODULE.parent / "seq" / "Z3.Arena.Seq.Predicates.fst"]
PROOFS += [ROOT / "fstar" / "theories" / "seq" / "Z3.Seq.Rewrites.fst",
           *[ROOT / "fstar" / "theories" / "regex" / f"Z3.Regex.{name}.fst"
             for name in ("Semantics", "Rewrites")],
           MODULE.parent / "seq" / "Z3.Arena.Seq.Closures.fst"]


def output_name(module, suffix):
    return module.stem.replace(".", "_") + "." + suffix


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command):
    command = [str(arg) for arg in command]
    print("+", " ".join(command), flush=True)
    return subprocess.run(command, check=True, text=True, capture_output=True).stdout


def build(args):
    output = args.build_dir.resolve()
    cache = output / "cache"
    generated = output / "generated"
    cache.mkdir(parents=True, exist_ok=True)
    generated.mkdir(parents=True, exist_ok=True)
    fstar = args.fstar.resolve()
    smt = args.smt.resolve()
    version = run([smt, "--version"]).strip()
    match = re.search(r"Z3 version (\d+\.\d+\.\d+)", version)
    if not match:
        raise RuntimeError(f"Cannot determine SMT backend version: {version}")
    common = [fstar, "--message_format", "human", "--warn_error", "@1..999",
              "--cache_dir", cache, "--include", cache, *checker_scope.include_arguments(ROOT / "fstar"),
              "--smt", smt, "--z3version", match.group(1)]
    log = [run([fstar, "--version"]).strip(), version]
    modules = (MODULE, *PROOFS, *PRODUCERS, *TESTS)
    sources = [source for module in modules for source in (module.with_suffix(".fsti"), module)
               if source.is_file()]
    for module in sources:
        start = time.monotonic()
        log.append(run([*common, "--query_stats", "--cache_checked_modules", module]))
        timing = f"Verified {module.name} in {time.monotonic() - start:.2f}s"
        log.append(timing)
        print(timing, flush=True)
    for module in (MODULE, *PRODUCERS):
        entries = (["Z3.Arena.Protocol.classify", "Z3.Arena.Protocol.check", "Z3.Arena.Protocol.failed"]
                   if module == MODULE else [f"{module.stem}.reduce"])
        command = [*common, "--codegen", "C", "--odir", generated,
                   "-o", generated / output_name(module, "c")]
        for entry in entries:
            command += ["--custard_entry", entry]
        log.append(run([*command, module]))
    names = [output_name(module, suffix) for module in (MODULE, *PRODUCERS) for suffix in ("c", "h")]
    for name in names:
        if name.endswith(".c") and "custard_init_globals" in (generated / name).read_text(encoding="utf-8"):
            raise RuntimeError(f"{name} requires mutable global initialization")
    layouts = []
    for module in (MODULE, *PRODUCERS):
        header = (generated / output_name(module, "h")).read_text(encoding="utf-8")
        layouts.append(dict(re.findall(r"struct (Z3_Arena_Protocol_\w+_s) (\{.*?\};)", header, re.S)))
    if not layouts[0] or any(layout != layouts[0] for layout in layouts[1:]):
        raise RuntimeError("Generated theory modules disagree on the shared view/plan C ABI")
    files = {path.relative_to(ROOT).as_posix(): digest(path)
             for path in (*sources, Path(__file__).resolve(), Path(checker_scope.__file__).resolve())}
    files.update({(DESTINATION / name).relative_to(ROOT).as_posix(): digest(generated / name)
                  for name in names})
    metadata = {
        "fstar_version": log[0],
        "solver_version": version,
        "files": files,
        "backend": "Custard C",
        "verified": True,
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
            shutil.copyfile(generated / name, DESTINATION / name)
        (DESTINATION / "Z3_Arena_Protocol.json").write_text(
            json.dumps(metadata, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("Verified certified reducers, extracted C, and provenance agree.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fstar", type=Path, required=True)
    parser.add_argument("--smt", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    try:
        build(parser.parse_args())
    except subprocess.CalledProcessError as error:
        print(error.stdout or "", end="")
        print(error.stderr or "", end="")
        raise SystemExit(error.returncode)
