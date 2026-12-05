"""Normalize one private, completed pinned adapter invocation. Never execute the checker."""

import argparse
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import types


ADAPTER = "5e78183bfecf02bf4e7c6da40ed539b6998bbb1b33d28b428b8ca3406455c163"
HARNESS = "4856282b9643a034b8fedc5bc7cb56441aa747102ed2f4efb9607efd2031d937"
LIMITS = {"qfff": (600, 4096), "smtlib-sample": (3600, 4096),
          "smtlib-extended": (3600, 4096), "qfbv": (1800, 4096),
          "fstar-build": (1800, 2048), "proofs": (1800, 2048)}
GAPS = {"PARTIAL", "REJECT"}
PROOFS = GAPS | {"ACCEPT"}
BAD = {"TIMEOUT", "NOT_RUN", "CRASH", "ERROR", "PROTOCOL_ERROR"}
NUMERIC_STATS = ("solve_ms", "marshal_ms", "check_ms", "expressions", "declarations", "proof_nodes")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(path, *, directory=False):
    require(path.is_absolute() and path.resolve(strict=True) == path, f"noncanonical path: {path}")
    st = path.lstat()
    require(st.st_uid == os.getuid() and not st.st_mode & 0o022 and
            (stat.S_ISDIR(st.st_mode) if directory else stat.S_ISREG(st.st_mode) and st.st_nlink == 1),
            f"not a protected {'directory' if directory else 'regular file'}: {path}")
    return path


def digest(path):
    with canonical(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pinned(path, expected):
    source = canonical(path).read_bytes()
    require(hashlib.sha256(source).hexdigest() == expected, f"changed pinned tool: {path.name}")
    module = types.ModuleType(path.stem)
    module.__file__ = str(path)
    # -B prevents writing bytecode, not loading substituted cached bytecode.
    exec(compile(source, str(path), "exec"), module.__dict__)
    return module


def load_tools(assets):
    canonical(assets, directory=True)
    require(assets.stat().st_mode & 0o077 == 0, "discovery assets are not private")
    return (pinned(assets / "bench/scripts/run_pulse_checker_parallel.py", ADAPTER),
            pinned(assets / "tools/run_checker_regressions.py", HARNESS))


def object_fields(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON object key")
    return obj


def decode(text):
    return json.loads(text, object_pairs_hook=object_fields,
                      parse_constant=lambda value: require(False, f"nonfinite number {value}"))


def document(path):
    return decode(canonical(path).read_text(encoding="utf8"))


def results(path, expected):
    rows = {}
    with canonical(path).open(encoding="utf8") as stream:
        for line in stream:
            require(line.endswith("\n"), f"interrupted {path.name}")
            row = decode(line)
            name = row["path"]
            require(name not in rows, f"duplicate {path.name} path {name}")
            rows[name] = row
    require(rows.keys() == set(expected), f"wrong {path.name} membership")
    return rows


def same(a, b):
    # Python otherwise considers false == 0 and true == 1 in nested JSON evidence.
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(b, sort_keys=True, allow_nan=False)


def selection(frozen, report, build, source, harness):
    cohort = frozen["cohort"]
    total, memory = LIMITS[cohort]
    interactive = cohort == "fstar-build"
    root = canonical(Path(frozen["root"]), directory=True)
    relative = frozen["corpusPath"]
    require(not Path(relative).is_absolute() and ".." not in Path(relative).parts, "external corpus subtree")
    canonical(root / relative, directory=True)
    files, count = harness.discover(root, relative, 0)
    names = [p.relative_to(root).as_posix() for p in files]
    cases = [{"path": name, "sha256": digest(p)} for name, p in zip(names, files)]
    require(cases == frozen["cases"], "changed frozen inputs, order or membership")
    expected = {"corpus_path": relative, "corpus_commit": frozen["corpusCommit"], "z3_commit": source,
                "checker_version": build["checker_version"], "discovered": count, "paths": names,
                "solver_timeout_ms": 10000, "case_timeout_seconds": 60.0, "total_timeout_seconds": float(total),
                "memory_limit_mb": memory, "jobs": min(64, len(os.sched_getaffinity(0))),
                "interactive": interactive, "readable": interactive}
    manifested = cohort not in {"fstar-build", "proofs"}
    require(manifested == (frozen["manifest"] is not None) == (frozen["manifestSha256"] is not None),
            "missing or unexpected manifest")
    if manifested:
        manifest = canonical(Path(frozen["manifest"]))
        require(manifest.is_relative_to(root / relative) and digest(manifest) == frozen["manifestSha256"] ==
                digest(report / "input-manifest.json"), "changed corpus manifest")
        expected.update(harness.verify_manifest(root, relative, manifest, files))
    require(same(document(report / "selection.json"), expected), "wrong adapter selection/limits/checker/mode")
    return expected


def statistics(harness, line):
    m = harness.STATISTICS.fullmatch(line)
    if not m:
        return None
    stats = dict(zip(NUMERIC_STATS, [float(s) for s in m.groups()[:3]] + [int(s) for s in m.groups()[3:6]]))
    if m[7]:
        stats["semantics"] = m[7]
    require(all(math.isfinite(stats[k]) for k in NUMERIC_STATS[:3]), "nonfinite checker statistics")
    return stats


def interactive_outcome(checks, errors, code):
    vs = [c.get("verdict", "") for c in checks if c["result"] == "unsat"]
    expected = 1 if "REJECT" in vs else 3 if any(v.startswith("PARTIAL ") for v in vs) else 0
    if code is None:
        return "TIMEOUT"
    if code == 2:
        return "ERROR"
    if code not in (0, 1, 3):
        return "CRASH"
    if not checks or errors or code != expected:
        return "PROTOCOL_ERROR"
    if code:
        return "REJECT" if code == 1 else "PARTIAL"
    return "UNKNOWN" if any(c["result"] == "unknown" for c in checks) else "ACCEPT" if vs else "SAT"


def authenticate_row(adapter, harness, report, row, stem, files, *, interactive=False, readable=False, prior=None):
    if row["outcome"] == "NOT_RUN":
        require(row.get("reason") == "Total time budget exhausted" and
                not row.keys() & {"stdout", "stderr", "returncode", "checks", "verdict", "matches_original",
                                  "statistics", "diagnostics", "diagnostic_error", "readable_errors"},
                "contradictory NOT_RUN record")
        return []
    out, err = stem + ".stdout", stem + ".stderr"
    require((out, err) == (row["stdout"], row["stderr"]), "swapped/out-of-tree log paths")
    files.update((out, err))
    stdout, stderr = canonical(report / out), canonical(report / err)
    code = row["returncode"]
    require(code is None or type(code) is int, "invalid case return code")
    wall = row["wall_seconds"]
    require(type(wall) in (float, int) and math.isfinite(wall) and wall >= 0, "invalid wall time")
    checks = []
    if interactive:
        checks, errors = adapter.read_interactive_checks(stdout)
        outcome = interactive_outcome(checks, errors, code)
        require(same(checks, row["checks"]) and same(errors or None, row.get("protocol_errors")) and
                row["verdict"] == outcome, "interactive transcript disagrees with scored record")
    else:
        text = harness.read_log(stdout).strip()
        outcome = "TIMEOUT" if code is None else harness.classify(code, text)
        require(row["verdict"] == text[:4096], "batch stdout disagrees with row")
        if outcome in PROOFS:
            require(stdout.stat().st_size < 65536, "truncated batch proof verdict")
        if outcome == "UNKNOWN":
            require(row.get("reason") == text.removeprefix("UNKNOWN "), "incorrect UNKNOWN reason")
        m = harness.STATISTICS.search(harness.read_log(stderr))
        require(same(row.get("statistics"), statistics(harness, m[0]) if m else None), "changed batch statistics")
    require(row["outcome"] == outcome, "case outcome disagrees with exit/transcript")
    if prior is not None:
        require(row["matches_original"] is (row["verdict"] == prior["verdict"]), "incorrect replay agreement")
        data = error = None
        if outcome in GAPS:
            try:
                data = harness.read_diagnostics(stderr)
                if outcome == "PARTIAL" and data.get("pending") != int(row["verdict"].split()[1]):
                    raise ValueError("Diagnostic pending count disagrees with verdict")
            except ValueError as exc:
                error = str(exc)
        require(same(data, row.get("diagnostics")) and error == row.get("diagnostic_error"),
                "replay diagnostic record disagrees with retained stderr")
    else:
        require(not row.keys() & {"matches_original", "diagnostic_error", "diagnostics"}, "unexpected replay fields")
    summary = {}
    if readable:
        summary.update(outcome=outcome, checks=checks, verdict=row["verdict"], stderr=err)
        adapter.attach_readable(summary, report, interactive)
    require(all(same(row.get(k), summary.get(k)) for k in ("readable_count", "readable_examples", "readable_errors")),
            "readable evidence disagrees with adapter record")
    return checks


def check_callback_fields(stdout, harness):
    # The upstream reader uses dict(...), so a repeated stats key would otherwise shadow a value.
    with stdout.open(encoding="utf8") as stream:
        for raw in stream:
            if raw.lstrip().startswith("; proof-stats"):
                m = re.fullmatch(r"; proof-stats (.+) assertions=\d+ proof_edges=\d+ binder_nodes=\d+ "
                                 r"binder_edges=\d+ pending=(?:unknown|\d+)\n", raw)
                require(m and statistics(harness, m[1]), "malformed native callback statistics")


def raw_blocks(path, adapter, harness):
    """Associate each machine report/stats with its *own* bounded readable block (not file-global rows)."""
    parsed = iter(adapter.read_readable_blocks(path))
    machine, body, stats = [], None, None
    blocks, need_timing = [], False
    with path.open(encoding="utf8") as stream:
        for raw in stream:
            line = raw.rstrip("\n")
            if need_timing:
                require(re.fullmatch(r"diagnose_ms=\d+(?:\.\d+)?\n", raw), "missing callback timing trailer")
                need_timing = False
                continue
            if body is not None:
                require(line.startswith(("readable\t", "  ")) and not line.startswith("readable\tquery="),
                        "interrupted readable proof block")
                body.append(line)
                if line.startswith("readable\tend\t"):
                    header = next(parsed, None)
                    q = len(blocks) + 1
                    require(header and header["query"] == q and line == f"readable\tend\tquery={q}",
                            "duplicate, missing or unordered readable callback")
                    blocks.append((header, body, machine, stats))
                    machine, body, stats = [], None, None
                    need_timing = True
            elif line.startswith("readable\tquery="):
                require(raw.endswith("\n") and machine, "unmatched readable proof")
                body = [line]
            elif line.startswith(("diagnostic\t", "obligation\t")):
                machine.append(line)
            elif line.startswith("solve_ms="):
                require(not machine and stats is None, "unmatched proof statistics")
                stats = statistics(harness, line)
                require(stats is not None, "invalid proof statistics")
            else:
                require(not line.startswith(("diagnose_ms=", "readable\t", "  node ", "  conclusion:")), "stray readable record")
    require(not need_timing and not machine and body is None and stats is None and next(parsed, None) is None,
            "incomplete callback evidence")
    return blocks


CLIPPED = re.compile(r"<\.\.\.|\.\.\.<|<\d+ more>|huge integer:|more premises omitted|no source-node mapping")
JUDGMENT = r"(?:holds|equal|observational)\([^\t]+\)"


def readable_rep(lines, node):
    """Only a complete native source-node mapping may furnish an assignment."""
    if any(CLIPPED.search(s) for s in lines):
        return None
    if not lines:
        return None
    ids = re.fullmatch(rf"  node {node}: premises: (none|#\d+(?: #\d+)*)", lines[0])
    if not ids:
        return None
    ids = [] if ids[1] == "none" else ids[1].split()
    if (len(lines) != len(ids) + 3 or
            not all(re.fullmatch(rf"  premise {n}: {JUDGMENT}", line) for n, line in zip(ids, lines[1:])) or
            not re.fullmatch(rf"  conclusion: {JUDGMENT}", lines[-2]) or
            not re.fullmatch(r"  source formula: (?:same as conclusion|holds\([^\t]+\))", lines[-1])):
        return None
    return "\n".join(lines)


def proof_evidence(query, block, stats, ordinal):
    header, body, machine, native = block
    verdict = query["verdict"]
    require(header["query"] == ordinal and header.get("verdict") == verdict and native and native.get("semantics") and
            all(native[k] == stats.get(k) for k in native), "callback statistics or verdict mismatch")
    first, *rows = machine
    n = query["pending"]
    if verdict == "REJECT":
        stage = re.fullmatch(r"diagnostic\trejected\tstage=([^\s]+)\tindex=(-|\d+)(?:\t([^\t]+))?", first)
        require(stage and not rows and body[0] == f"readable\tquery={ordinal}\tverdict=REJECT\tstage={stage[1]}\tindex={stage[2]}",
                "mismatched rejection stage/index")
        query["stage"] = stage[1]
        if stage[1] == "proof-entry" and stage[2] != "-" and int(stage[2]) < native["proof_nodes"] and len(body) == 4:
            node = re.fullmatch(rf"  node {stage[2]}: rule=([^\s]+) premises: (none|#\d+(?: #\d+)*)", body[1])
            src = re.fullmatch(r"  source formula: (holds\(.+\))", body[2])
            if node and src and not CLIPPED.search(src[1]):
                query.update(eligible=True, representative=f"rule={node[1]}\nsource formula: {src[1]}")
    else:
        require(type(n) is int and n <= native["proof_nodes"] and
                first == f"diagnostic\tchecked\tpending={n}\tfamilies={len(rows)}", "bad obligation inventory")
        m = re.fullmatch(rf"readable\tquery={ordinal}\tverdict={verdict}\tpending={n}\tfamilies={len(rows)}\tshown=(\d+)", body[0])
        require(m and int(m[1]) <= len(rows), "bad readable family header")
        families, seen = [], set()
        for row in rows:
            match = re.fullmatch(r"obligation\t([^\t]+)\t([1-9]\d*)\t(\d+)\t([^\t]+)", row)
            require(match, "bad machine family")
            rule, count, node, shape = match.groups()
            require((rule, shape) not in seen and int(node) < native["proof_nodes"], "repeated or unmapped family")
            seen.add((rule, shape))
            families.append(dict(rule=rule, shape=shape, count=int(count), firstIndex=int(node), representative=None))
        require(sum(f["count"] for f in families) == n, "pending sum disagrees with callback")
        query.update(families=families, familiesComplete=True)
        if int(m[1]) != len(rows) or any(line.startswith("readable\tomitted\t") for line in body):
            query["reason"] = "readable family inventory truncated"
            return
        starts = [i for i, line in enumerate(body) if line.startswith("readable\tfamily=")] + [len(body) - 1]
        require(len(starts) == len(rows) + 1 and starts[0] == 1, "missing readable family")
        for i, f in enumerate(families):
            fm = re.fullmatch(rf"readable\tfamily={i + 1}/{len(rows)}\trule={re.escape(f['rule'])}\tcount={f['count']}"
                              rf"\tmembers=([1-9]\d*)\tnode={f['firstIndex']}\tnode-pending=([1-9]\d*)", body[starts[i]])
            require(fm and int(fm[1]) + int(fm[2]) - 1 <= f["count"], "unmatched readable family/node")
            f["representative"] = readable_rep(body[starts[i] + 1:starts[i + 1]], f["firstIndex"])
        query["eligible"] = any(f["representative"] is not None for f in families)
    if query["eligible"]:
        query["machine"] = "\n".join(machine) + "\n"
    elif verdict != "ACCEPT":
        query["reason"] = "no complete mapped proof-rule representative"


def bare_query(path, sha, idx, ordinal, verdict):
    pending = int(verdict.split()[1]) if re.fullmatch(r"PARTIAL [1-9]\d*", verdict) else 0 if verdict == "ACCEPT" else None
    return dict(path=path, inputSha256=sha, checkIndex=idx, unsatOrdinal=ordinal, verdict=verdict,
                pending=pending, families=[], familiesComplete=False, eligible=False)


def queries_for(adapter, harness, report, case, row, replay, checks, interactive):
    path, sha = case["path"], case["sha256"]
    if interactive:
        queries, proofs = [], []
        for check in checks:
            unsat = check["result"] == "unsat"
            verdict = check.get("verdict", "PROTOCOL_ERROR") if unsat else check["result"].upper()
            q = bare_query(path, sha, check["index"], len(proofs) + 1 if unsat else None, verdict)
            queries.append(q)
            if unsat:
                proofs.append((q, check.get("statistics", {})))
        diag = row
    else:
        verdict = row["verdict"] if row["outcome"] in PROOFS | {"SAT", "UNKNOWN"} else row["outcome"]
        q = bare_query(path, sha, 1, 1, verdict)
        queries = [q]
        if replay is None:
            return queries
        if (replay["outcome"] != row["outcome"] or not replay.get("matches_original") or
                replay.get("diagnostic_error") or row.get("statistics", {}).get("semantics") is None):
            q.update(diagnosticInvalid=True, reason="missing statistics, failed or mismatched replay")
            return queries
        diag, proofs = replay, [(q, replay.get("statistics", {}))]
    if diag["outcome"] in BAD or diag.get("readable_errors"):
        for q in queries:
            q["observedVerdict"] = q["verdict"]
            q.update(verdict=diag["outcome"] if diag["outcome"] in BAD else "PROTOCOL_ERROR",
                     diagnosticInvalid=True, pending=None, reason="incomplete or invalid session/diagnostics")
        return queries
    try:
        if interactive:
            check_callback_fields(report / diag["stdout"], harness)
        blocks = raw_blocks(report / diag["stderr"], adapter, harness)
        require(len(blocks) == len(proofs), "callback inventory length mismatch")
        for i, ((q, stats), block) in enumerate(zip(proofs, blocks), 1):
            q["raw"] = diag["stderr"]
            proof_evidence(q, block, stats, i)
            if q["eligible"] and not interactive:
                q["evidence"] = dict(code=diag["returncode"], stdout=harness.read_log(report / diag["stdout"]),
                                     stderr=q.pop("machine"))
    except (ValueError, KeyError, UnicodeError) as error:
        # An invalid callback cannot authenticate evidence elsewhere in the same transcript.
        for q in queries:
            q.update(eligible=False, diagnosticInvalid=True, familiesComplete=False, families=[], reason=str(error))
            for k in ("machine", "evidence", "representative", "stage"):
                q.pop(k, None)
            if interactive:
                q.update(observedVerdict=q["verdict"], verdict="PROTOCOL_ERROR", pending=None)
    return queries


def compact(row):
    return {k: row[k] for k in ("path", "outcome", "verdict", "returncode", "stdout", "stderr", "wall_seconds",
                                "reason", "statistics", "matches_original", "diagnostic_error", "readable_count",
                                "readable_errors", "protocol_errors") if k in row}


def verify_members(report, files, dirs):
    require({p.name for p in report.iterdir()} == dirs | {s for s in files if "/" not in s},
            "unexpected or missing adapter artifacts")
    for sub in dirs:
        d = canonical(report / sub, directory=True)
        require({f"{sub}/{p.name}" for p in d.iterdir()} == {s for s in files if s.startswith(sub + "/")},
                f"unexpected or missing {sub} logs")
    return {name: digest(report / name) for name in sorted(files)}


def observe(assets, selection_path, report, checker, source_sha):
    adapter, harness = load_tools(assets)
    canonical(report, directory=True)
    require(re.fullmatch("[0-9a-f]{40}", source_sha), "invalid checker source SHA")
    require(checker.parts[-2:] == ("checker", "checker"), "not the evaluation checker path")
    checker_hash = digest(checker)
    build = document(checker.parent.parent / "build.json")
    require(type(build["exit_code"]) is int and build["exit_code"] == 0 and build["source_sha"] == source_sha and
            checker_hash == build["checker_sha256"] and isinstance(build["checker_version"], str) and
            build["checker_version"].strip(), "changed checker or stale non-green build")
    frozen = document(selection_path)
    sel = selection(frozen, report, build, source_sha, harness)
    interactive, names = sel["interactive"], sel["paths"]
    files, dirs = {"results.jsonl", "exits.json", "selection.json"}, {"logs"}
    if frozen["manifest"] is not None:
        files.add("input-manifest.json")
    scored = results(report / "results.jsonl", names)
    replays_for = [s for s, r in scored.items() if not interactive and r["outcome"] in GAPS]
    replays = {}
    if replays_for:
        files.add("diagnostics.jsonl")
        dirs.add("diagnostic-logs")
        replays = results(report / "diagnostics.jsonl", replays_for)
        # diagnose assigns log indices in original *completion* order, not case-selection order.
        for i, name in enumerate(replays_for):
            authenticate_row(adapter, harness, report, replays[name], f"diagnostic-logs/{i:06d}", files,
                             readable=True, prior=scored[name])
    queries = []
    for i, case in enumerate(frozen["cases"]):
        name = case["path"]
        row = scored[name]
        require(row.get("input_sha256") == sel.get("input_sha256", {}).get(name) and
                row.get("logic") == sel.get("logics", {}).get(name), "row input metadata disagrees with selection")
        checks = authenticate_row(adapter, harness, report, row, f"logs/{i:06d}", files,
                                  interactive=interactive, readable=interactive)
        queries.extend(queries_for(adapter, harness, report, case, row, replays.get(name), checks, interactive))
    counts = Counter(row["outcome"] for row in scored.values())
    def failed(rows):
        return any(r["outcome"] in harness.ERRORS or r.get("readable_errors") or "diagnostic_error" in r for r in rows)
    run_exit = int(failed(scored.values()) or counts["NOT_RUN"] == len(scored) or
                   bool(frozen["manifest"]) and counts["NOT_RUN"] > 0)
    diag_exit = int(failed(replays.values())) if replays else None
    require(same(document(report / "exits.json"), {"run": run_exit, "diagnose": diag_exit}),
            "interrupted or unexplained adapter process exit")
    return dict(complete=not counts["NOT_RUN"] and all(r["outcome"] != "NOT_RUN" for r in replays.values()),
                attempted=len(scored) - counts["NOT_RUN"], counts=dict(counts), sourceSha=source_sha,
                checkerSha256=checker_hash, artifacts=verify_members(report, files, dirs), queries=queries,
                queryCounts=dict(Counter(q["verdict"].split()[0] for q in queries)),
                rows=[compact(scored[n]) for n in names], diagnostics=[compact(replays[n]) for n in names if n in replays])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("assets", "selection", "report", "checker"):
        p.add_argument("--" + arg, required=True, type=Path)
    p.add_argument("--source-sha", required=True)
    args = p.parse_args()
    print(json.dumps(observe(args.assets, args.selection, args.report, args.checker, args.source_sha),
                     allow_nan=False, separators=(",", ":")))
