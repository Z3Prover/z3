"""Replay archived arena equality proofs with the in-repository Lean checker."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "arena_unit_tests"))
sys.path.insert(0, str(ROOT / "lean" / "python"))

import external
import proof_certificate
import proof_to_lean
import run
import z3


COLUMNS = ("Z3 Lean", "Z3 Lean ms")
RULES = {
    "rewrite": z3.Z3_OP_PR_REWRITE,
    "commutativity": z3.Z3_OP_PR_COMMUTATIVITY,
    "refl": z3.Z3_OP_PR_REFLEXIVITY,
    "symm": z3.Z3_OP_PR_SYMMETRY,
    "trans": z3.Z3_OP_PR_TRANSITIVITY,
    "trans*": z3.Z3_OP_PR_TRANSITIVITY_STAR,
    "monotonicity": z3.Z3_OP_PR_MONOTONICITY,
}
SOURCES = (
    "scripts/arena_lean.py", "scripts/ff_certificate.py", "scripts/check_lean.sh",
    "arena_unit_tests/run.py", "arena_unit_tests/external.py",
    "lean/python/proof_certificate.py", "lean/python/proof_to_lean.py",
    "lean/lean-toolchain", "lean/lakefile.toml",
)


def expand(term, environment):
    if isinstance(term, str):
        return environment.get(term, term)
    if not isinstance(term, list) or not term:
        raise ValueError("malformed native proof term")
    if term[0] in ("forall", "exists", "lambda"):
        raise external.Unsupported("quantified native proof terms")
    if term[0] == "let":
        if len(term) != 3 or not isinstance(term[1], list):
            raise ValueError("malformed native proof let")
        bindings = {}
        for binding in term[1]:
            if (not isinstance(binding, list) or len(binding) != 2
                    or not isinstance(binding[0], str) or binding[0] in bindings):
                raise ValueError("malformed or duplicate native proof binding")
            bindings[binding[0]] = expand(binding[1], environment)
        return expand(term[2], dict(environment, **bindings))
    return [expand(value, environment) for value in term]


def prepare(item, proof, before, after):
    """Wrap the original equality DAG in a refutation of its advertised negation."""
    parsed = external.parse(proof)
    if len(parsed) != 1:
        raise ValueError("expected one native equality proof")
    tree = expand(parsed[0], {})
    steps, seen = [], {}

    def collect(term):
        key = id(term)
        if key in seen:
            return seen[key]
        if not isinstance(term, list) or len(term) < 2:
            raise ValueError("malformed native proof step")
        head = term[0]
        if isinstance(head, list):
            if len(head) < 2 or head[0] != "_":
                raise external.Unsupported("unsupported native proof declaration")
            head = head[1]  # Journal symbol labels are not assumed semantic lemmas.
        if not isinstance(head, str):
            raise ValueError("malformed native proof rule")
        if head not in RULES:
            raise external.Unsupported("unsupported native proof rule: " + str(head))
        parents = [collect(parent) for parent in term[1:-1]]
        index = seen[key] = len(steps)
        steps.append((head, parents, term[-1]))
        return index

    root = collect(tree)
    source = item["prelude"] + f"\n(assert (not (= {before.strip()} {after.strip()})))\n"
    context = z3.Context()
    assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
    terms = z3.parse_smt2_string(
        item["prelude"] + "\n" + "\n".join(
            "(assert " + external.sexpr(step[2]) + ")" for step in steps)
        + f"\n(assert (= {before.strip()} {after.strip()}))",
        ctx=context,
    )
    claim = terms[-1]
    if not z3.is_eq(terms[root]) or not terms[root].eq(claim):
        raise ValueError("native proof root does not match the advertised source and actual result")
    builder = proof_certificate.DagBuilder()
    assertion = builder.expression(assertions[0])
    encoded = []
    for name, parents, _ in steps:
        conclusion = builder.expression(terms[len(encoded)])
        declaration = builder.rule(RULES[name], name, len(parents))
        encoded.append(builder.node(declaration, [encoded[parent] for parent in parents] + [conclusion]))
    asserted = builder.node(builder.rule(z3.Z3_OP_PR_ASSERTED, "asserted", 0), [assertion])
    false = builder.expression(z3.BoolVal(False, ctx=context))
    final = builder.node(builder.rule(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", 2),
                         [encoded[root], asserted, false])
    certificate = builder.certificate(source, fragment, [assertion], final)
    return source, certificate, proof_to_lean.reconstruct(source, certificate)


def verdict(result):
    if result.get("timeout"):
        return "TIMEOUT"
    if result["returncode"] == 0 and "Lean checks passed." in result["stdout"].splitlines():
        return "SUCCESS"
    return "FAILURE"


def replay(task):
    item, output, timeout = task
    directory = output / "lean" / item["id"]
    directory.mkdir(parents=True)
    start = time.perf_counter()
    receipt = dict(row=item["row"], id=item["id"], rule=item["rule"], native_status=item["status"])
    try:
        if item["status"] not in run.REPLAYABLE:
            raise external.Unsupported("no extracted native equality proof")
        native = output / "native"
        source, certificate, text = prepare(
            item, (native / (item["id"] + ".proof")).read_text(encoding="utf-8"),
            (native / (item["id"] + ".source.smt2")).read_text(encoding="utf-8"),
            (native / (item["id"] + ".actual.smt2")).read_text(encoding="utf-8"),
        )
        (directory / "input.smt2").write_text(source, encoding="utf-8")
        (directory / "certificate.json").write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
        paths = proof_to_lean.write_modules(text, directory / "proof.lean")
        receipt["prepare_ms"] = round(1000 * (time.perf_counter() - start), 3)
        command = ["bash", *proof_to_lean.check_command(paths)]
        result = external.invoke(command, timeout, directory / "checker.log")
        receipt.update(outcome=verdict(result), ms=round(result["ms"], 3),
                       returncode=result["returncode"], command=command)
        if receipt["outcome"] != "SUCCESS":
            receipt["detail"] = result["stdout"][-1200:]
    except (external.Unsupported, proof_certificate.ProofExportError) as error:
        receipt.update(outcome="N/A", detail=str(error))
    except (proof_to_lean.ReconstructionError, z3.Z3Exception, ValueError, KeyError) as error:
        receipt.update(outcome="FAILURE", detail=str(error))
    except RecursionError:
        receipt.update(outcome="UNSUPPORTED", detail="native proof expansion exceeds the frontend recursion limit")
    receipt["files_sha256"] = {path.name: run.sha256(path) for path in directory.iterdir() if path.is_file()}
    return receipt


def source_hashes():
    return {name: run.sha256(ROOT / name) for name in SOURCES}


def campaign(args):
    output = args.output.resolve()
    if output.exists():
        raise ValueError("Choose a fresh --output directory; existing Lean artifacts are not reused")
    native_output = args.native_output.resolve()
    original = (native_output / "extracted.json").read_bytes()
    data = json.loads(original)
    rows = run.matrix_rows(run.REPORT.read_text(encoding="utf-8"))
    identities = {row["row"]: row["rule"] for row in rows}
    if {item["row"]: item["rule"] for item in data["cases"]} != identities:
        raise ValueError("Native extraction does not match the report's complete rule matrix")
    output.mkdir(parents=True)
    (output / "native").mkdir()
    (output / "extracted.json").write_bytes(original)
    selected = [item for item in data["cases"] if not args.rows or item["row"] in args.rows]
    for item in selected:
        for suffix in (".proof", ".source.smt2", ".actual.smt2"):
            if suffix in item.get("artifacts_sha256", {}):
                source = run.validate_artifact(native_output, item, suffix)
                target = output / "native" / source.name
                shutil.copyfile(source, target)
                if run.sha256(target) != item["artifacts_sha256"][suffix]:
                    raise ValueError("Native artifact changed while copying")
    toolchain = (ROOT / "lean" / "lean-toolchain").read_text().strip()
    binary = Path(subprocess.check_output(
        ["elan", "which", "lean"], cwd=ROOT / "lean",
        env=dict(os.environ, ELAN_TOOLCHAIN=toolchain), text=True).strip())
    version = subprocess.check_output([str(binary), "--version"], text=True).strip()
    # The refutation imports Lean core only; build the small checker library once, not Z3SeqProofs.
    subprocess.run(["elan", "run", toolchain, "lake", "build", "Z3Proofs"],
                   cwd=ROOT / "lean", check=True)
    os.environ["Z3_LEAN_SKIP_BUILD"] = "1"
    tasks = [(item, output, args.timeout) for item in selected]
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        cases = list(workers.map(replay, tasks))
    result = dict(version=1, timestamp=datetime.now(timezone.utc).isoformat(),
                  matrix_sha256=external.identity(rows), sources_sha256=source_hashes(),
                  extracted_sha256=run.sha256(output / "extracted.json"),
                  native_revision=data["revision"], native_timestamp=data["timestamp"],
                  test_z3_sha256=data["test_z3_sha256"], parser_version=z3.get_full_version(),
                  tool=dict(path=str(binary), sha256=run.sha256(binary), version=version),
                  timeout_seconds=args.timeout, cases=cases)
    (output / "lean_results.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(dict(Counter(item["outcome"] for item in cases)), flush=True)


def validate_results(data, output):
    if data["sources_sha256"] != source_hashes():
        raise ValueError("Lean checker or adapter sources changed")
    if run.sha256(output / "extracted.json") != data["extracted_sha256"]:
        raise ValueError("Native extraction changed")
    if run.sha256(data["tool"]["path"]) != data["tool"]["sha256"]:
        raise ValueError("Lean binary changed")
    native = json.loads((output / "extracted.json").read_text(encoding="utf-8"))
    items = {item["row"]: item for item in native["cases"]}
    for row in data["cases"]:
        for suffix in (".proof", ".source.smt2", ".actual.smt2"):
            if suffix in items[row["row"]].get("artifacts_sha256", {}):
                run.validate_artifact(output, items[row["row"]], suffix)
        for name, digest in row["files_sha256"].items():
            if run.sha256(output / "lean" / row["id"] / name) != digest:
                raise ValueError("Lean proof artifact changed")


def summary(data):
    counts = Counter(item["outcome"] for item in data["cases"])
    return "\n".join([
        "<!-- arena-lean:start -->", "### In-repository Lean proof replay", "",
        f'Measured {data["timestamp"]} with `{data["tool"]["version"]}`. '
        "The **Z3 Lean** columns use `lean/python/proof_to_lean.py`, not sea-arena-lean.", "",
        f'This is fresh Lean replay of the archived native extraction from {data["native_timestamp"]}, '
        f'revision `{data["native_revision"]}`, binary SHA-256 `{data["test_z3_sha256"]}`. '
        "It does not remeasure native rewriting, historical Pulse coverage, Carcara, or sea results.", "",
        "The adapter preserves the original rewrite, reflexivity, symmetry, transitivity and congruence "
        "DAG, including shared let-bound steps, and appends only an asserted negated root and "
        "unit-resolution to obtain the refutation the existing Lean reconstructor expects. "
        "The native root must match the extracted source and actual result exactly. Each rewrite "
        "leaf is independently proved by the reconstructor; no fresh Z3 refutation replaces the DAG. "
        "SMT parsing, native export and certificate translation remain trusted frontend boundaries.", "",
        "`SUCCESS` requires exit zero and `Lean checks passed.` with kernel trust zero and "
        "warnings as errors. `FAILURE` is rejected translation or checking; `TIMEOUT` is a bounded "
        "checker process; `N/A` is a missing native proof or a fragment outside this exporter "
        "(notably general BV and sequences); `UNSUPPORTED` is a frontend expansion limit. "
        "A passing proof of the actual result does not repair a native expected-result mismatch. "
        "The timing is one cold checker-process wall-clock run in milliseconds, including Lake "
        "startup and Lean elaboration; frontend preparation is recorded separately. "
        "The relevant `Z3Proofs` library is built once, not once per row or with `Z3SeqProofs`.", "",
        "| SUCCESS | FAILURE | UNSUPPORTED | TIMEOUT | N/A |",
        "|---:|---:|---:|---:|---:|",
        "| " + " | ".join(str(counts[name]) for name in
                         ("SUCCESS", "FAILURE", "UNSUPPORTED", "TIMEOUT", "N/A")) + " |", "",
        "Receipts, commands, source/binary hashes and per-row diagnostics: "
        "`arena_unit_tests/lean_results.json`. A dash means Lean was not invoked. "
        "Carcara/sea columns and all earlier certification ticks are preserved.", "",
        "**Reproduce** from Linux/WSL, with the repository's Python certificate dependencies:", "",
        "```text",
        "python3 scripts/arena_lean.py check --native-output <archived-native-output> --output <fresh-output> --jobs 4",
        "python3 scripts/arena_lean.py report --output <fresh-output>",
        "```", "",
        "`--rows 1,2,...` supports focused replay; only a complete matching receipt can update the report.",
        "<!-- arena-lean:end -->",
    ])


def report(args):
    output = args.output.resolve()
    data = json.loads((output / "lean_results.json").read_text(encoding="utf-8"))
    text = run.REPORT.read_text(encoding="utf-8")
    rows = run.matrix_rows(text)
    cases = {item["row"]: item for item in data["cases"]}
    if data["matrix_sha256"] != external.identity(rows) or set(cases) != {row["row"] for row in rows}:
        raise ValueError("Only a complete matching Lean campaign can update the report")
    validate_results(data, output)
    lines = text.splitlines()
    for row in rows:
        fields = lines[row["line"]].strip("|").split("|")
        if len(fields) not in (10, 12):
            raise ValueError("The existing Pulse and Carcara/sea columns must be present")
        result = cases[row["row"]]
        cells = [" " + result["outcome"] + " ",
                 f' {result["ms"]:.3f} ' if "ms" in result else " \u2014 "]
        lines[row["line"]] = "|" + "|".join(fields[:10] + cells) + "|"
    for index, line in enumerate(lines):
        if line.startswith("| Rule") and "sea-arena-lean" in line:
            lines[index] = "|" + "|".join(line.strip("|").split("|")[:10]) + "| " + " | ".join(COLUMNS) + " |"
            lines[index + 1] = "|" + "|".join(lines[index + 1].strip("|").split("|")[:10]) + "|---|---:|"
    text = "\n".join(lines) + "\n"
    if "<!-- arena-lean:start -->" in text:
        text = run.replace_report_block(text, "arena-lean", summary(data))
    else:
        boundary = "<!-- arena-external:end -->"
        if boundary not in text:
            raise ValueError("Cannot locate the existing external-checker evidence")
        text = text.replace(boundary, boundary + "\n\n" + summary(data), 1)
    import arena_progress
    toc = text.index("## Table of contents\n")
    end = next(offset for offset, level, _ in arena_progress.headings(text)
               if offset > toc and level <= 2)
    text = text[:toc] + arena_progress.table_of_contents(text) + "\n" + text[end:]
    run.REPORT.write_text(text.rstrip() + "\n", encoding="utf-8", newline="\n")
    (run.HERE / "lean_results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("check", "report"))
    parser.add_argument("--native-output", type=Path, default=ROOT / "build" / "arena_unit_tests")
    parser.add_argument("--output", type=Path, default=ROOT / "build" / "arena-lean")
    parser.add_argument("--rows", type=lambda value: {int(number) for number in value.split(",")})
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout <= 0:
        parser.error("--jobs and --timeout must be positive")
    try:
        {"check": campaign, "report": report}[args.phase](args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
