#!/usr/bin/env python3
"""Summarize arithmetic comparisons, mine local legacy reductions, and join before/after runs."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import statistics

from arena_bench import dag_metrics, load_z3


def load(path):
    records = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    result = {}
    for record in records:
        key = record["file"]
        if key in result:
            raise RuntimeError(f"duplicate benchmark: {key}")
        result[key] = record
    return result


def verified(record):
    return record["status"] == "ok" and all(record["equivalence"].get(name) == "unsat" for name in
        ("arena", "legacy", "legacy_after_arena", "arena_after_legacy"))


def summarize(records):
    groups = defaultdict(list)
    for record in records.values():
        groups[record.get("logic") or "unknown"].append(record)
    result = {}
    for logic, group in sorted(groups.items()):
        ok = [r for r in group if r["status"] == "ok"]
        result[logic] = {
            "attempted": len(group), "status": dict(Counter(r["status"] for r in group)),
            "verified": sum(verified(r) for r in group),
            "nodes": {name: sum(r[name]["nodes"] for r in ok) for name in
                      ("input", "arena", "legacy", "legacy_after_arena", "arena_after_legacy")},
            "arena_ms_sum": sum(r["arena_ms"] for r in ok),
            "legacy_ms_sum": sum(r["legacy_ms"] for r in ok),
            "arena_ms_median": statistics.median(r["arena_ms"] for r in ok) if ok else None,
            "legacy_ms_median": statistics.median(r["legacy_ms"] for r in ok) if ok else None,
            "positive_legacy_gaps": sum(r["legacy_gap"] > 0 for r in ok),
            "legacy_gap_nodes": sum(max(0, r["legacy_gap"]) for r in ok),
        }
    return result


def compare(before, after):
    if before.keys() != after.keys():
        raise RuntimeError("before/after input sets differ")
    groups = defaultdict(list)
    for file, old in before.items():
        new = after[file]
        if old.get("sha256") != new.get("sha256") or old.get("logic") != new.get("logic"):
            raise RuntimeError(f"before/after input mismatch: {file}")
        if old["status"] == new["status"] == "ok":
            groups[old["logic"]].append((old, new))
    return {logic: {
        "paired_ok": len(pairs), "paired_verified": sum(verified(o) and verified(n) for o, n in pairs),
        "improved": sum(n["arena"]["nodes"] < o["arena"]["nodes"] for o, n in pairs),
        "regressed": sum(n["arena"]["nodes"] > o["arena"]["nodes"] for o, n in pairs),
        "nodes_saved": sum(o["arena"]["nodes"] - n["arena"]["nodes"] for o, n in pairs),
        "largest_changes": sorted([
            {"file": n["file"], "before": o["arena"]["nodes"], "after": n["arena"]["nodes"],
             "saved": o["arena"]["nodes"] - n["arena"]["nodes"]} for o, n in pairs
            if o["arena"]["nodes"] != n["arena"]["nodes"]], key=lambda r: -abs(r["saved"]))[:15],
        "regressions": sorted([
            {"file": n["file"], "before": o["arena"]["nodes"], "after": n["arena"]["nodes"],
             "added": n["arena"]["nodes"] - o["arena"]["nodes"]} for o, n in pairs
            if n["arena"]["nodes"] > o["arena"]["nodes"]], key=lambda r: -r["added"]),
    } for logic, pairs in sorted(groups.items())}


def mine(records, build, limit):
    z3 = load_z3(build)
    patterns = {}
    cases = sorted((r for r in records.values() if r["status"] == "ok" and r.get("gap_prefix")),
                   key=lambda r: (-r["legacy_gap"], r["file"]))[:limit]
    for record in cases:
        ctx = z3.Context()
        pending = list(z3.parse_smt2_file(record["gap_prefix"] + ".arena.smt2", ctx=ctx))
        # SMT-LIB prints negative numerals as unary minus; do not mine that parser artifact.
        numerals, scan, scanned = [], list(pending), set()
        while scan:
            term = scan.pop()
            if term.get_id() in scanned or not z3.is_app(term):
                continue
            scanned.add(term.get_id())
            scan.extend(term.children())
            if term.decl().kind() == z3.Z3_OP_UMINUS and term.num_args() == 1:
                value = term.arg(0)
                if z3.is_int_value(value):
                    numerals.append((term, z3.IntVal(-value.as_long(), ctx)))
                elif z3.is_rational_value(value):
                    numerals.append((term, z3.RealVal(str(-value.as_fraction()), ctx)))
        if numerals:
            pending = [z3.substitute(term, *numerals) for term in pending]
        seen = set()
        while pending and len(seen) < 2000:
            term = pending.pop()
            if term.get_id() in seen:
                continue
            seen.add(term.get_id())
            if not z3.is_app(term):
                continue
            pending.extend(term.children())
            if term.num_args() == 0 or not (z3.is_arith(term) or term.decl().kind() in
                    (z3.Z3_OP_EQ, z3.Z3_OP_LE, z3.Z3_OP_GE, z3.Z3_OP_LT, z3.Z3_OP_GT)):
                continue
            children = [(child, z3.simplify(child)) for child in term.children()]
            local = z3.substitute(term, *children)
            reduced = z3.simplify(local)
            if local.eq(reduced):
                continue
            old, new = dag_metrics([local])["nodes"], dag_metrics([reduced])["nodes"]
            if new >= old:
                continue
            def shape(t):
                if z3.is_rational_value(t) or z3.is_int_value(t):
                    return "NUM"
                if z3.is_const(t) and t.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    return "VAR"
                return str(t.decl().name())
            key = shape(local) + "(" + ",".join(shape(c) for c in local.children()) + ") -> " + shape(reduced)
            entry = patterns.setdefault(key, {"pattern": key, "occurrences": 0, "local_nodes_saved": 0,
                                               "examples": []})
            entry["occurrences"] += 1
            entry["local_nodes_saved"] += old - new
            if len(entry["examples"]) < 3:
                entry["examples"].append({"file": record["file"], "before": local.sexpr()[:1600],
                                           "after": reduced.sexpr()[:1600]})
    return sorted(patterns.values(), key=lambda p: (-p["occurrences"], -p["local_nodes_saved"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("--after", type=Path)
    parser.add_argument("--build", type=Path, default=Path(__file__).resolve().parents[1] / "build")
    parser.add_argument("--mine", type=int, default=0, help="maximum gap snapshots to mine")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.mine < 0:
        parser.error("--mine must be nonnegative")
    before = load(args.before)
    report = {"before": summarize(before), "before_libraries": sorted({r["library_sha256"] for r in before.values()})}
    if args.after:
        after = load(args.after)
        report.update(after=summarize(after), comparison=compare(before, after),
                      after_libraries=sorted({r["library_sha256"] for r in after.values()}))
    if args.mine:
        report["candidates"] = mine(before, args.build, args.mine)
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text)


if __name__ == "__main__":
    main()
