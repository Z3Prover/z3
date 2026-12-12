#!/usr/bin/env python3
"""Compare arena-simplify and simplify on single-query SMT-LIB benchmarks.

Each input runs in an isolated process. JSONL records include equivalence checks,
cross-simplification gaps, DAG sizes, operator inventories and elapsed time.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.parse import quote
from urllib.request import urlopen


LOGICS = ("QF_BV", "QF_SLIA", "QF_LIA", "QF_NIA")
ROOT = Path(__file__).resolve().parent.parent


def commands(text):
    depth, quoted, string, comment = 0, False, False, False
    head, reading = "", False
    i = 0
    while i < len(text):
        char = text[i]
        i += 1
        if comment:
            comment = char != "\n"
            continue
        if string:
            if char == '"':
                if i < len(text) and text[i] == '"':
                    i += 1
                else:
                    string = False
            continue
        if quoted:
            quoted = char != "|"
            continue
        if char == ";":
            comment = True
            if depth == 1 and head:
                reading = False
        elif char == '"':
            string = True
        elif char == "|":
            quoted = True
        elif char == "(":
            depth += 1
            if depth == 1:
                head, reading = "", True
        elif char == ")":
            if depth == 1:
                yield head
            depth -= 1
        elif depth == 1 and reading:
            if char.isspace():
                if head:
                    reading = False
            else:
                head += char


def load_z3(build):
    import builtins
    build = Path(build).resolve()
    package = build / "python" / "z3" / "__init__.py"
    if not package.is_file():
        raise RuntimeError(f"missing checkout Python bindings: {package}; build build_z3_python_bindings")
    sys.path.insert(0, str(build / "python"))
    builtins.Z3_LIB_DIRS = [str(build)]
    import z3
    if Path(z3.__file__).resolve() != package.resolve():
        raise RuntimeError("imported z3 bindings do not belong to the requested build")
    return z3


def fetch_public(directory):
    manifest = ROOT / "examples" / "SMT-LIB2" / "arena" / "public-corpus.json"
    for entry in json.loads(manifest.read_text(encoding="utf-8")):
        relative = entry["path"].split(entry["logic"] + "/", 1)[1]
        target = directory / entry["logic"] / relative
        if target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest() == entry["sha256"]:
            continue
        url = "https://raw.githubusercontent.com/{}/{}/{}".format(
            entry["repo"], entry["commit"], quote(entry["path"], safe="/"))
        with urlopen(url, timeout=30) as response:
            content = response.read()
        if hashlib.sha256(content).hexdigest() != entry["sha256"]:
            raise RuntimeError(f"benchmark hash mismatch: {url}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)


def library_digest(build):
    for name in ("libz3.dll", "libz3.so", "libz3.dylib"):
        path = build / name
        if path.is_file():
            digest = hashlib.sha256()
            with path.open("rb") as source:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    digest.update(block)
            return digest.hexdigest()
    raise RuntimeError(f"missing checkout native library in {build}")


def benchmark_options(args):
    reference = getattr(args, "reference_manifest", None)
    return dict(lookahead=args.lookahead, dag_aware=not getattr(args, "legacy_flattening", False),
                timeout=getattr(args, "timeout", None), verify_timeout=getattr(args, "verify_timeout", None),
                canonical_checks=getattr(args, "canonical_checks", False),
                solver_seeds=getattr(args, "solver_seeds", [0]), rlimit=getattr(args, "rlimit", 0),
                bitblast_metrics=getattr(args, "bitblast_metrics", False),
                reference_manifest_sha256=hashlib.sha256(Path(reference).read_bytes()).hexdigest() if reference else None)


def dag_metrics(roots):
    import z3
    seen, pending, operators = set(), list(roots), Counter()
    edges, gates = 0, 0
    while pending:
        term = pending.pop()
        identity = term.get_id()
        if identity in seen:
            continue
        seen.add(identity)
        if hasattr(term, "decl"):
            operators[str(term.decl().name())] += 1
            children = term.children()
            edges += len(children)
            pending.extend(children)
            if z3.is_bv(term):
                width = term.size()
                name = str(term.decl().name())
                if name in ("bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor"):
                    gates += max(0, len(children) - 1) * width * (width if name == "bvmul" else 1)
        elif hasattr(term, "body"):
            edges += 1
            pending.append(term.body())
    return {"nodes": len(seen), "edges": edges, "bv_gate_estimate": gates,
            "operators": dict(sorted(operators.items()))}


def peak_native_memory():
    if sys.platform == "win32":
        import ctypes
        from ctypes import wintypes

        class Counters(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
                (name, ctypes.c_size_t) for name in (
                    "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage",
                    "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

        counters = Counters()
        counters.cb = ctypes.sizeof(counters)
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel.GetCurrentProcess.restype = wintypes.HANDLE
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        psapi.GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
        if not psapi.GetProcessMemoryInfo(kernel.GetCurrentProcess(), ctypes.byref(counters), counters.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        return counters.PeakWorkingSetSize
    import resource
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return peak if sys.platform == "darwin" else peak * 1024


def quality_regressions(before, after):
    return {key: {"before": before[key], "after": after[key]}
            for key in ("edges", "bv_gate_estimate") if after[key] > before[key]}


def compare_reference(z3, original, arena, entry, dag_aware, timeout):
    if entry is None or entry.get("status") == "unsupported":
        return {"status": "unsupported", "reason": (entry or {}).get("reason", "no overlapping rule fixture")}
    if (entry.get("status") != "ok" or not entry.get("engine") or
            entry.get("policy") not in ("dag-aware", "legacy-flat") or
            not re.fullmatch(r"[0-9a-f]{40}", entry.get("commit", "")) or not entry.get("rules")):
        raise RuntimeError("reference fixtures require a pinned commit and overlapping rule IDs")
    text = entry["output_smt2"]
    if hashlib.sha256(text.encode()).hexdigest() != entry["output_sha256"]:
        raise RuntimeError("reference output hash mismatch")
    reference = z3.Goal(ctx=original.ctx)
    reference.add(*z3.parse_smt2_string(text, ctx=original.ctx))
    solver = z3.Solver(ctx=original.ctx)
    solver.set(timeout=timeout * 1000)
    solver.add(z3.Xor(original.as_expr(), reference.as_expr()))
    verdict = str(solver.check())
    policy_difference = entry.get("policy") != ("dag-aware" if dag_aware else "legacy-flat")
    return {"status": "semantic_mismatch" if verdict == "sat" else "unverified" if verdict == "unknown" else
            "intentional_policy_difference" if policy_difference else
            "same" if arena.as_expr().eq(reference.as_expr()) else "representation_difference",
            "equivalence": verdict, "engine": entry["engine"], "commit": entry["commit"],
            "rules": entry["rules"], "metrics": dag_metrics(reference)}


def bitblast_metrics(z3, goal, timeout):
    try:
        tactic = z3.Then(z3.Tactic("bit-blast", ctx=goal.ctx), z3.Tactic("tseitin-cnf", ctx=goal.ctx))
        result = z3.TryFor(tactic, timeout * 1000)(goal)
        if len(result) != 1:
            return {"status": "unsupported", "reason": "multiple subgoals"}
        pending, seen = list(result[0]), set()
        while pending:
            term = pending.pop()
            if term.get_id() in seen:
                continue
            seen.add(term.get_id())
            if not z3.is_app(term) or not z3.is_bool(term) or (
                    term.decl().kind() == z3.Z3_OP_UNINTERPRETED and term.num_args()):
                return {"status": "unsupported", "reason": "residual non-propositional terms"}
            pending.extend(term.children())
        metrics = dag_metrics(result[0])
        metrics.update(status="ok", clauses=len(result[0]))
        metrics["literals"] = sum(f.num_args() if z3.is_or(f) else 1 for f in result[0])
        return metrics
    except z3.Z3Exception as error:
        return {"status": "error", "reason": str(error)}


def compare_file(args):
    z3 = load_z3(args.build)
    content = Path(args.worker).read_bytes()
    text = content.decode("utf-8-sig")
    logic = re.search(r"^\s*\(set-logic\s+(\w+)\s*\)", text, re.MULTILINE)
    logic = logic.group(1) if logic else args.logic
    record = {"file": str(Path(args.worker).resolve()), "logic": logic,
              "sha256": hashlib.sha256(content).hexdigest(), "lookahead": args.lookahead,
              "dag_aware": not getattr(args, "legacy_flattening", False)}
    options = benchmark_options(args)
    reference_entries = None
    if getattr(args, "reference_manifest", None):
        manifest_bytes = Path(args.reference_manifest).read_bytes()
        reference_entries = json.loads(manifest_bytes)
    record["options"] = options
    record["options_sha256"] = hashlib.sha256(json.dumps(options, sort_keys=True).encode()).hexdigest()
    if logic not in LOGICS:
        return dict(record, status="skipped", reason="missing/unsupported logic")
    heads = list(commands(text))
    if heads.count("check-sat") > 1 or set(heads).intersection(
            ("push", "pop", "reset", "reset-assertions", "check-sat-assuming")):
        return dict(record, status="skipped", reason="incremental input")
    if "check-sat" in heads and any(command in ("assert", "define-fun", "define-fun-rec", "define-funs-rec")
                                     for command in heads[heads.index("check-sat") + 1:]):
        return dict(record, status="skipped", reason="incremental input")
    ctx = z3.Context()
    assertions = list(z3.parse_smt2_string(text, ctx=ctx))
    original = z3.Goal(ctx=ctx)
    original.add(*assertions)

    def apply(name, goal):
        start = time.perf_counter()
        tactic = z3.Tactic(name, ctx=ctx)
        if name == "arena-simplify":
            tactic = z3.With(tactic, arena_lookahead=args.lookahead, arena_dag_aware=record["dag_aware"])
        result = z3.TryFor(tactic, args.timeout * 1000)(goal)
        elapsed = (time.perf_counter() - start) * 1000
        if len(result) != 1:
            raise RuntimeError(f"{name} returned {len(result)} subgoals")
        return result[0], elapsed

    arena, arena_ms = apply("arena-simplify", original)
    legacy, legacy_ms = apply("simplify", original)
    after_arena, _ = apply("simplify", arena)
    after_legacy, _ = apply("arena-simplify", legacy)
    fresh_arena, _ = apply("arena-simplify", arena)
    record.update(status="ok", input=dag_metrics(original), arena=dag_metrics(arena),
                  legacy=dag_metrics(legacy), legacy_after_arena=dag_metrics(after_arena),
                  arena_after_legacy=dag_metrics(after_legacy), arena_ms=arena_ms,
                  legacy_ms=legacy_ms, z3=z3.get_full_version())
    record["arena_after_arena"] = dag_metrics(fresh_arena)
    record["arena_changes_arena"] = not arena.as_expr().eq(fresh_arena.as_expr())
    record["quality_regressions"] = quality_regressions(record["input"], record["arena"])
    # A separate bounded run exposes tactic counters through the solver API.
    instrumented = z3.With(z3.Tactic("arena-simplify", ctx=ctx), arena_lookahead=args.lookahead,
                           arena_dag_aware=record["dag_aware"]).solver()
    instrumented.set(timeout=args.timeout * 1000)
    instrumented.add(*assertions)
    record["counter_run_status"] = str(instrumented.check())
    record["arena_counters"] = {key: value for key, value in instrumented.statistics() if key.startswith("arena")}
    if getattr(args, "bitblast_metrics", False):
        record["bitblast"] = {name: bitblast_metrics(z3, goal, args.timeout)
                              for name, goal in (("input", original), ("arena", arena), ("legacy", legacy))}
    record["peak_memory_scope"] = "isolated worker, all tactic/check runs; not an arena-only peak"
    checks = {}
    for name, result in (("arena", arena), ("legacy", legacy),
                         ("legacy_after_arena", after_arena), ("arena_after_legacy", after_legacy),
                         ("arena_after_arena", fresh_arena)):
        solver = z3.Solver(ctx=ctx)
        solver.set(timeout=args.verify_timeout * 1000)
        obligation = z3.Xor(original.as_expr(), result.as_expr())
        if getattr(args, "canonical_checks", False):
            goal = z3.Goal(ctx=ctx)
            goal.add(obligation)
            canonical = z3.With(z3.Tactic("simplify", ctx=ctx), arith_lhs=True, sort_sums=True, som=True)
            try:
                normalized = z3.TryFor(canonical, args.verify_timeout * 1000)(goal)
                if len(normalized) != 1:
                    raise RuntimeError("canonical equivalence normalization changed subgoal count")
                obligation = normalized[0].as_expr()
            except z3.Z3Exception as error:
                checks[name] = "unknown"
                checks[name + "_reason"] = str(error)
                continue
        solver.add(obligation)
        checks[name] = "unsat"
        for seed in options["solver_seeds"]:
            solver.set(random_seed=seed, rlimit=options["rlimit"])
            status = solver.check()
            record.setdefault("seed_checks", {}).setdefault(name, {})[str(seed)] = str(status)
            if status == z3.sat:
                checks[name] = "sat"
                record.update(status="unsound", counterexample=str(solver.model()))
                break
            if status == z3.unknown:
                checks[name] = "unknown"
                checks[name + "_reason"] = solver.reason_unknown()
    record["equivalence"] = checks
    if reference_entries is not None:
        record["reference"] = compare_reference(z3, original, arena, reference_entries.get(record["sha256"]),
                                                 record["dag_aware"], args.verify_timeout)
    record["peak_process_memory_bytes"] = peak_native_memory()
    record["verification_mode"] = "canonical+solver" if getattr(args, "canonical_checks", False) else "solver"
    record["legacy_changes_arena"] = not arena.as_expr().eq(after_arena.as_expr())
    record["arena_changes_legacy"] = not legacy.as_expr().eq(after_legacy.as_expr())
    record["legacy_gap"] = record["arena"]["nodes"] - record["legacy_after_arena"]["nodes"]
    record["arena_opportunity"] = record["legacy"]["nodes"] - record["arena_after_legacy"]["nodes"]
    if args.emit_gaps and (record["legacy_changes_arena"] or record["arena_changes_legacy"]):
        directory = Path(args.emit_gaps)
        directory.mkdir(parents=True, exist_ok=True)
        key = Path(args.worker).stem + "-" + record["sha256"][:12]
        for name, result in (("input", original), ("arena", arena), ("legacy", legacy),
                             ("legacy-after-arena", after_arena), ("arena-after-legacy", after_legacy)):
            solver = z3.Solver(ctx=ctx)
            solver.add(result.as_expr())
            (directory / (key + "." + name + ".smt2")).write_text(solver.to_smt2(), encoding="utf-8")
        record["gap_prefix"] = str(directory / key)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--emit-gaps", type=Path)
    parser.add_argument("--fetch-public", type=Path, help="download the pinned small public corpus here")
    parser.add_argument("--timeout", type=int, default=15, help="seconds per tactic application")
    parser.add_argument("--verify-timeout", type=int, default=5, help="seconds per equivalence check")
    parser.add_argument("--limit", type=int, default=0, help="maximum files (0: all)")
    parser.add_argument("--manifest", type=Path, help="JSON sample manifest with file and sha256 entries")
    parser.add_argument("--jobs", type=int, default=1, help="maximum isolated workers")
    parser.add_argument("--logic", choices=LOGICS, help="logic for files without set-logic")
    parser.add_argument("--lookahead", action="store_true", help="enable bounded arena BV lookahead")
    parser.add_argument("--legacy-flattening", action="store_true", help="disable the DAG-aware AC policy")
    parser.add_argument("--bitblast-metrics", action="store_true", help="collect bounded bit-blast/CNF sizes")
    parser.add_argument("--gate-quality", action="store_true", help="fail on edge or estimated gate growth")
    parser.add_argument("--solver-seeds", type=int, nargs="+", default=[0], help="equivalence-check random seeds")
    parser.add_argument("--rlimit", type=int, default=0, help="resource limit per equivalence check (0: timeout only)")
    parser.add_argument("--reference-manifest", type=Path,
                        help="pinned same-rule external outputs, keyed by input SHA256")
    parser.add_argument("--canonical-checks", action="store_true",
                        help="normalize equivalence obligations with bounded legacy arithmetic canonicalization")
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if (args.timeout <= 0 or args.verify_timeout <= 0 or args.limit < 0 or args.jobs <= 0 or
            args.rlimit < 0 or any(seed < 0 for seed in args.solver_seeds)):
        parser.error("timeouts/jobs must be positive and --limit must be nonnegative")
    if args.worker:
        try:
            record = compare_file(args)
        except Exception as error:
            record = {"file": str(args.worker), "status": "error", "reason": str(error)}
        print(json.dumps(record, sort_keys=True))
        return 0
    if args.fetch_public:
        fetch_public(args.fetch_public)
        args.paths.append(args.fetch_public)
    if not args.paths and not args.manifest:
        parser.error("provide SMT-LIB files or directories")
    files = sorted({file.resolve() for path in args.paths
                    for file in (path.rglob("*.smt2") if path.is_dir() else [path])})
    if args.manifest:
        entries = json.loads(args.manifest.read_text(encoding="utf-8"))["files"]
        for entry in entries:
            file = Path(entry["file"]).resolve()
            if hashlib.sha256(file.read_bytes()).hexdigest() != entry["sha256"]:
                raise RuntimeError(f"sample hash mismatch: {file}")
        files = sorted(set(files) | {Path(entry["file"]).resolve() for entry in entries})
    if args.limit:
        files = files[:args.limit]
    binary = library_digest(args.build)
    options = benchmark_options(args)
    options_digest = hashlib.sha256(json.dumps(options, sort_keys=True).encode()).hexdigest()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
    output = args.output.open("w", encoding="utf-8") if args.output else None
    summary, failures = Counter(), 0

    def run(file):
        command = [sys.executable, str(Path(__file__).resolve()), "--worker", str(file),
                   "--build", str(args.build), "--timeout", str(args.timeout),
                   "--verify-timeout", str(args.verify_timeout), "--rlimit", str(args.rlimit),
                   "--solver-seeds", *map(str, args.solver_seeds)]
        if args.logic:
            command.extend(("--logic", args.logic))
        if args.lookahead:
            command.append("--lookahead")
        if args.legacy_flattening:
            command.append("--legacy-flattening")
        if args.bitblast_metrics:
            command.append("--bitblast-metrics")
        if args.reference_manifest:
            command.extend(("--reference-manifest", str(args.reference_manifest.resolve())))
        if args.canonical_checks:
            command.append("--canonical-checks")
        if args.emit_gaps:
            command.extend(("--emit-gaps", str(args.emit_gaps)))
        try:
            result = subprocess.run(command, capture_output=True, text=True,
                                    timeout=(6 + 3 * args.bitblast_metrics) * args.timeout +
                                    6 * args.verify_timeout * (len(args.solver_seeds) +
                                                             int(args.canonical_checks)) + 10)
            if result.returncode:
                record = {"file": str(file), "status": "crash", "reason": result.stderr[-4000:]}
            else:
                record = json.loads(result.stdout)
        except subprocess.TimeoutExpired:
            record = {"file": str(file), "status": "timeout"}
        except (ValueError, OSError) as error:
            record = {"file": str(file), "status": "error", "reason": str(error)}
        if "sha256" not in record or "logic" not in record:
            try:
                content = file.read_bytes()
                record.setdefault("sha256", hashlib.sha256(content).hexdigest())
                logic = re.search(rb"^\s*\(set-logic\s+(\w+)\s*\)", content, re.MULTILINE)
                record.setdefault("logic", logic.group(1).decode("ascii") if logic else args.logic)
            except OSError:
                pass
        record["library_sha256"] = binary
        record.setdefault("options", options)
        record.setdefault("options_sha256", options_digest)
        return record

    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for record in workers.map(run, files):
                summary[record["status"]] += 1
                if record["status"] not in ("ok", "skipped"):
                    failures += 1
                if record["status"] == "ok":
                    if args.gate_quality and record.get("quality_regressions"):
                        failures += 1
                    reference = record.get("reference")
                    if reference:
                        summary["reference_" + reference["status"]] += 1
                        if reference.get("equivalence", "unsat") != "unsat":
                            failures += 1
                    summary[record["logic"]] += 1
                    summary["legacy_gaps"] += record["legacy_gap"] > 0
                    summary["arena_opportunities"] += record["arena_opportunity"] > 0
                    summary["unverified"] += any(record["equivalence"][name] != "unsat" for name in
                                                 ("arena", "legacy", "legacy_after_arena", "arena_after_legacy"))
                    summary["unverified"] += record["equivalence"].get("arena_after_arena", "unsat") != "unsat"
                line = json.dumps(record, sort_keys=True)
                if output:
                    output.write(line + "\n")
                    output.flush()
                else:
                    print(line)
    finally:
        if output:
            output.close()
    print(json.dumps({"summary": dict(summary)}, sort_keys=True), file=sys.stderr)
    return 1 if failures or summary["unverified"] or not summary["ok"] else 0


if __name__ == "__main__":
    sys.exit(main())
