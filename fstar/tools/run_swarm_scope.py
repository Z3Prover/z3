"""Scan a pinned swarm shard and retain one reproducible PARTIAL benchmark."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import time
from types import SimpleNamespace

from run_checker_regressions import file_sha256
from run_independent_incremental import run as replay


def read_json(path):
    if path.is_symlink() or not path.is_file() or path.stat().st_size > 2 * 1024 * 1024:
        raise ValueError(f"Invalid or oversized scope metadata: {path.name}")
    return json.loads(path.read_text(encoding="utf-8-sig"))


def write_json(path, document):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")


def input_identity(path):
    blob = hashlib.sha1(f"blob {path.stat().st_size}\0".encode(), usedforsecurity=False)
    sha256 = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            blob.update(chunk)
            sha256.update(chunk)
    return blob.hexdigest(), sha256.hexdigest()


def toolchain_context(root, task):
    scope = read_json(root / "output/preparation/scope-ocaml.json")
    if scope["source_sha"] != task["source_sha"] or scope["backend"] != "ocaml":
        raise ValueError("Toolchain scope does not match the pinned checker")
    readiness = read_json(root / "readiness/readiness.json")
    zarith = {Path(line) for check in readiness["checks"]
              for line in check["detail"].splitlines()
              if line.startswith("/") and Path(line).name == "zarith"}
    if len(zarith) != 1:
        raise ValueError("Readiness must identify exactly one OCaml Zarith installation")
    zarith = zarith.pop()
    cache = Path(task["prepared_checker"]["arguments"]["Z3WindowsBuildDir"]) / "CMakeCache.txt"
    configuration = {}
    compiler = None
    for line in cache.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([^#/:=]+):([^=]+)=(.*)", line)
        if not match:
            continue
        name, kind, value = match.groups()
        if name == "CMAKE_CXX_COMPILER":
            compiler = Path(value)
        if (name == "CMAKE_BUILD_TYPE" or
                re.fullmatch(r"CMAKE_(?:CXX|EXE_LINKER|STATIC_LINKER)_FLAGS(?:_.*)?", name) or
                (name.startswith("Z3_") and kind == "BOOL")):
            configuration[name] = value
    if compiler is None or not compiler.is_absolute() or not compiler.is_file():
        raise ValueError("The configured C++ compiler is unavailable")
    paths = {"fstar": Path(task["fstar_executable"]),
             "ocamlopt": zarith.parent.parent / "bin/ocamlopt",
             "zarith": zarith / "zarith.cmxa", "libzarith": zarith / "libzarith.a",
             "c++": compiler}
    return {"fstar_version": scope["fstar"], "configuration": configuration,
            "binaries": {name: file_sha256(path.resolve()) for name, path in paths.items()}}


def complete(row):
    queries = row.get("queries", [])
    if (row.get("outcome") != "COMPLETED" or
            type(row.get("expected_queries")) is not int or len(queries) != row["expected_queries"]):
        return False
    for index, query in enumerate(queries, 1):
        if query.get("query") != index or query.get("solver") not in ("sat", "unsat"):
            return False
        if query["solver"] == "unsat":
            verdict, pending = query.get("verdict"), query.get("pending")
            if verdict not in ("ACCEPT", "PARTIAL", "REJECT"):
                return False
            if verdict != "REJECT" and (type(pending) is not int or pending < 0 or
                                        (verdict == "ACCEPT") != (pending == 0)):
                return False
    return True


def classification(row):
    if not complete(row):
        if any(q.get("solver") == "unknown" or q.get("verdict") == "UNKNOWN" for q in row.get("queries", [])):
            return "UNKNOWN"
        return row["outcome"] if row["outcome"] != "COMPLETED" else "INCOMPLETE"
    proofs = [q["verdict"] for q in row["queries"] if q["solver"] == "unsat"]
    if "PARTIAL" in proofs:
        return "PARTIAL"
    if "REJECT" in proofs:
        return "REJECT"
    return "ACCEPT" if proofs else "NO_UNSAT"


def accepted_receipts(path, context, lane, inputs):
    if not path.exists():
        return {}
    document = read_json(path)
    if document.get("schema_version") != 1 or document.get("context") != context or document.get("lane") != lane:
        return {}
    accepted = {}
    for entry in document.get("accepted", []):
        current = inputs.get(entry.get("git_path"))
        queries, unsat = entry.get("queries"), entry.get("unsat")
        if (not current or entry.get("git_blob") != current["git_blob"] or
                entry.get("sha256") != current["sha256"] or
                type(queries) is not int or type(unsat) is not int or not queries >= unsat > 0 or
                entry.get("accept") != unsat or entry.get("pending") != 0 or
                entry.get("outcome") != "COMPLETED" or
                not re.fullmatch(r"[a-f0-9]{64}", entry.get("checker_sha256", "")) or
                not re.fullmatch(r"[a-f0-9]{64}", entry.get("result_sha256", "")) or
                not re.fullmatch(r"[a-f0-9]{40}", entry.get("source_sha", ""))):
            continue
        accepted[current["git_path"]] = entry
    return accepted


def measure(checker, source, paths, output, commit, *, fair=False, timeout_seconds=120, replay_fn=replay):
    args = SimpleNamespace(checker=checker, corpus=source, inputs=paths,
                           corpus_commit=commit, output=output, max_cases=0, checker_arg=['--readable'],
                           solver_timeout_ms=10000, case_timeout_seconds=120,
                           total_timeout_seconds=600 if fair else timeout_seconds,
                           memory_limit_mb=4096, fair_share_timeout=fair)
    replay_fn(args)
    with (output / "results.jsonl").open(encoding="utf-8") as stream:
        rows = [json.loads(line) for line in stream if line.strip()]
    selection = read_json(output / "selection.json")
    expected = [path.relative_to(source).as_posix() for path in paths]
    if [row["path"] for row in rows] != expected or selection["selected"] != len(paths):
        raise ValueError("Scope replay did not report every assigned input exactly once")
    for row, path in zip(rows, paths):
        if row.get("sha256") != file_sha256(path):
            raise ValueError("Replay input identity changed")
    return rows, selection


def run(root, source, phase="baseline", *, corpus=None, replay_fn=replay):
    deadline = time.monotonic() + 900
    root, source = root.resolve(), source.resolve()
    task = read_json(root / "task.json")
    if task.get("mode", "work") != "work":
        raise ValueError("Only work tasks may scan benchmark scopes")
    if task.get("waiting_for_integration"):
        return
    prepared = task["prepared_validation" if phase == "validation" else "prepared_checker"]
    if not prepared.get("ready") or prepared["source_sha"] != task["source_sha"]:
        raise ValueError("Scope replay requires the prepared pinned checker")
    checker = Path(prepared["checker_wsl"])
    output = root / "output"
    assignment = read_json(output / "benchmark-selection.json")
    if assignment["source_sha"] != task["source_sha"]:
        raise ValueError("Scope assignment does not match the pinned source")
    if assignment["corpus_sha"] != task["corpus_sha"]:
        raise ValueError("Scope assignment does not match the pinned corpus")
    benchmark_root = (corpus or source.parent / "pulse-corpus").resolve()
    inputs = {}
    for entry in assignment["inputs"]:
        name = entry["git_path"]
        path = (benchmark_root / name).resolve()
        if not path.is_relative_to(benchmark_root) or not path.is_file() or path.suffix != ".smt2" or name in inputs:
            raise ValueError("Invalid or duplicated scope input")
        blob, sha256 = input_identity(path)
        if blob != entry["git_blob"]:
            raise ValueError("Scope input differs from its original Git blob")
        inputs[name] = {**entry, "sha256": sha256}
    if not inputs:
        raise ValueError("The assigned benchmark scope is empty")
    corpus = root / "build/inputs"
    report = output / phase

    if phase == "baseline":
        context = {"protocol": 1, "checker_sources": task["checker_context"],
                   "control": {name: file_sha256(path) for name, path in {
                       "scope": Path(__file__),
                       "replay": Path(__file__).with_name("run_independent_incremental.py"),
                       "regressions": Path(__file__).with_name("run_checker_regressions.py"),
                       "bootstrap": root / "pulse-swarm-prepare-wsl.sh"}.items()},
                   "toolchain": toolchain_context(root, task),
                   "checker_arguments": ["--readable"], "solver_timeout_ms": 10000, "memory_limit_mb": 4096}
        accepted = accepted_receipts(root / "accepted-previous/accepted-benchmarks.json",
                                     context, task["lane"], inputs)
        archive = root / "accepted/accepted-benchmarks.json"
        ledger = {"schema_version": 1, "context": context, "lane": task["lane"],
                  "accepted": list(accepted.values())}
        write_json(archive, ledger)
        pending = [benchmark_root / name for name in inputs if name not in accepted]
        rows, selection = measure(checker, benchmark_root, pending, output / "scope/replay",
                                  task["corpus_sha"], fair=True, replay_fn=replay_fn)
        statuses = Counter(classification(row) for row in rows)
        summary = {"assigned": len(inputs), "skipped_accepted": len(accepted),
                   "attempted": sum(row["outcome"] != "NOT_RUN" for row in rows),
                   "fresh": dict(statuses), "scope_complete": all(complete(row) for row in rows),
                   "selected_partial": None, "selection_attempts": []}
        target = None
        for row in rows:
            kind = classification(row)
            if kind == "ACCEPT":
                entry = inputs[row["path"]]
                unsat = sum(q["solver"] == "unsat" for q in row["queries"])
                accepted[row["path"]] = {
                    "git_path": entry["git_path"], "git_blob": entry["git_blob"], "sha256": entry["sha256"],
                    "source_sha": task["source_sha"], "checker_sha256": selection["checker_sha256"],
                    "run_id": task.get("workflow_run_id", ""), "outcome": "COMPLETED",
                    "queries": len(row["queries"]), "unsat": unsat, "accept": unsat, "pending": 0,
                    "result_sha256": hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest()}
        partials = [row for row in rows if classification(row) == 'PARTIAL']
        if partials:
            previous = next((i for i, row in enumerate(partials) if row['path'] == task.get('previous_target')), -1)
            start = (previous + 1) % len(partials)
            partials = partials[start:] + partials[:start]
        ledger["accepted"] = list(accepted.values())
        write_json(archive, ledger)
        write_json(output / "scope/summary.json", summary)
        write_json(output / "selected-cases.json", [])
        write_json(output / "repair-selection.json", {"needs_repair": False})
        if not partials:
            (output / "report.md").write_text(
                "No complete PARTIAL benchmark was found. See scope/summary.json for all fresh attempts "
                "and separately recorded historical ACCEPT skips; no repair is claimed.\n", encoding="utf-8")
            return
        for index, candidate in enumerate(partials, 1):
            budget = int(min(120, deadline - time.monotonic()))
            if budget <= 0:
                break
            case = inputs[candidate["path"]]
            summary["selected_partial"] = case["git_path"]
            task["repair_target"] = {"git_path": case["git_path"], "git_blob": case["git_blob"],
                                     "sha256": case["sha256"],
                                     "queries": [q for q in candidate["queries"] if q.get("verdict") == "PARTIAL"]}
            task["scope_summary"] = summary
            write_json(output / "selected-cases.json", [case])
            write_json(root / "task.json", task)
            staged = corpus / case["git_path"]
            staged.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(benchmark_root / case["git_path"], staged)
            attempt = report / "selection-attempts" / f"{index:03d}"
            rows, reproduced_selection = measure(
                checker, corpus, [staged], attempt, task["corpus_sha"],
                timeout_seconds=budget, replay_fn=replay_fn)
            if rows[0]["sha256"] != case["sha256"]:
                raise ValueError("Pinned repair benchmark changed")
            if reproduced_selection["checker_sha256"] != selection["checker_sha256"]:
                raise ValueError("Pinned baseline checker changed during reproduction")
            reproduced = complete(rows[0]) and rows[0]["queries"] == candidate["queries"]
            summary["selection_attempts"].append({
                "git_path": case["git_path"], "classification": classification(rows[0]),
                "reproduced": reproduced})
            write_json(output / "scope/summary.json", summary)
            write_json(root / "task.json", task)
            if reproduced:
                target = candidate
                shutil.copytree(attempt, report / "replay")
                break
        if target is None:
            (output / "report.md").write_text(
                "No selected PARTIAL benchmark reproduced exactly within the scope budget. "
                "See scope/summary.json and baseline/selection-attempts for retained replay evidence; "
                "inference is blocked and no repair is claimed.\n", encoding="utf-8")
            raise ValueError("The selected PARTIAL queries did not reproduce within the scope budget")
    else:
        cases = read_json(output / "selected-cases.json")
        if len(cases) != 1 or cases[0]["git_path"] != task["repair_target"]["git_path"]:
            raise ValueError("Candidate validation requires exactly the pinned PARTIAL benchmark")
        case = inputs[cases[0]["git_path"]]
        if case["sha256"] != task["repair_target"]["sha256"]:
            raise ValueError("Pinned repair benchmark changed")

        staged = corpus / case["git_path"]
        staged.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(benchmark_root / case["git_path"], staged)
        rows, _ = measure(checker, corpus, [staged], report / "replay", task["corpus_sha"], replay_fn=replay_fn)
        if rows[0]["sha256"] != case["sha256"]:
            raise ValueError("Pinned repair benchmark changed")
        if not complete(rows[0]):
            raise ValueError("The selected PARTIAL benchmark did not complete its pinned replay")
    for name in ("summary.json", "results.jsonl", "selection.json"):
        shutil.copyfile(report / "replay" / name, report / name)
    write_json(report / "build-passed.json", {"source_sha": task["source_sha"], "phase": phase,
                                            "tests": phase == "validation"})
    if phase == "baseline":
        write_json(output / "repair-selection.json", {"needs_repair": True, **task["repair_target"]})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--phase", choices=("baseline", "validation"), default="baseline")
    args = parser.parse_args()
    run(args.root, args.source, args.phase, corpus=args.corpus)
