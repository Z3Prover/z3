#!/usr/bin/env python3
"""Profile set and counters for arena2 rewriting (ARENA2_PLAN.md 16.3 P0/P1).

select: from a full-round JSONL (arena_theory_compare.py), pick per logic the files at the
median of the arena2/simplify time ratio and the files with the largest excess time.
run: apply arena2-simplify with :arena2_profile true once per file and tabulate the phase
timers and reduce counters next to the round's simplify and arena2 times.
"""
import argparse
import json
import re
import statistics
import subprocess
from pathlib import Path

STRIP = re.compile(rb"\(\s*(check-sat|check-sat-assuming[^)]*\)|exit|get-model|get-value[^)]*\)|get-info[^)]*|"
                   rb"get-unsat-core|get-proof|get-assignment)\s*\)")
STAT = re.compile(r":\|?([^\s()|]+)\|?\s+([0-9.]+)")
TARGETS = ["QF_RDL", "QF_IDL", "QF_UFIDL", "QF_LRA", "QF_UFDT", "QF_LIA"]
CONTROLS = ["QF_BV"]


def select(jsonl, per_kind, logics, controls):
    times = {}
    for line in open(jsonl, encoding="utf-8"):
        r = json.loads(line)
        if r["config"] in ("simplify", "arena2") and r["status"] == "ok":
            times.setdefault(r["file"], {"logic": r["logic"]})[r["config"]] = r["seconds"]
    chosen = []
    for logic in logics + controls:
        rows = [(f, t) for f, t in times.items() if t["logic"] == logic and "simplify" in t and "arena2" in t]
        k = per_kind if logic in logics else 1
        rows.sort(key=lambda x: max(x[1]["arena2"], 1e-4) / max(x[1]["simplify"], 1e-4))
        mid = len(rows) // 2
        picked = [f for f, _ in rows[max(0, mid - k // 2): mid - k // 2 + k]]
        by_excess = sorted(rows, key=lambda x: x[1]["arena2"] - x[1]["simplify"], reverse=True)
        picked += [f for f, _ in by_excess if f not in picked][:k]
        chosen += [(logic, "median" if i < k else "excess", f, times[f]) for i, f in enumerate(picked)]
    return chosen


def run(z3, path, extra, timeout):
    body = STRIP.sub(b"", Path(path).read_bytes())
    tactic = f"(using-params arena2-simplify :arena2_profile true{extra})"
    script = body + f"\n(apply {tactic} :print false :print_statistics true)\n".encode()
    try:
        out = subprocess.run([str(z3), "-in", "-smt2", f"-T:{timeout}"], input=script,
                             capture_output=True, timeout=timeout + 5).stdout.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return None
    return {k: float(v) for k, v in STAT.findall(out)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("jsonl", type=Path)
    ap.add_argument("--z3", type=Path, required=True)
    ap.add_argument("--per-kind", type=int, default=3)
    ap.add_argument("--extra", default="", help="extra using-params settings, e.g. ' :arena2_theory_rewriters legacy'")
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--out", type=Path, required=True, help="markdown table")
    args = ap.parse_args()
    rows = []
    for logic, kind, f, base in select(args.jsonl, args.per_kind, TARGETS, CONTROLS):
        st = run(args.z3, f, args.extra, args.timeout)
        rows.append((logic, kind, f, base, st))
        print(logic, kind, Path(f).name, "timeout" if st is None else round(st.get("arena2-simplify.rewrite-ms", 0), 2), flush=True)
    families = sorted({k.split(".")[2] for *_, st in rows if st for k in st if k.startswith("arena2.profile.")})
    head = ["logic", "kind", "file", "simplify ms", "arena2 ms", "setup", "rewrite", "teardown", "guard",
            "visits", "failed", "done", "rewrite*", "revisits", "frames"] + [f"{fam} ms / calls / failed" for fam in families]
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for logic, kind, f, base, st in rows:
        if st is None:
            lines.append(f"| {logic} | {kind} | `{Path(f).name}` | {1000 * base['simplify']:.2f} | {1000 * base['arena2']:.2f} | timeout |")
            continue
        g = lambda k: st.get(k, 0.0)
        cells = [logic, kind, f"`{Path(f).name}`", f"{1000 * base['simplify']:.2f}", f"{1000 * base['arena2']:.2f}"]
        cells += [f"{g('arena2-simplify.' + p + '-ms'):.2f}" for p in ("setup", "rewrite", "teardown", "guard")]
        cells += [f"{g('arena.' + c):.0f}" for c in ("normalization-visits", "reduce-failed", "reduce-done",
                                                      "reduce-rewrite", "normalization-revisits", "normalization-frames")]
        cells += [f"{g(f'arena2.profile.{fam}.ms'):.2f} / {g(f'arena2.profile.{fam}.calls'):.0f} / {g(f'arena2.profile.{fam}.failed'):.0f}"
                  for fam in families]
        lines.append("| " + " | ".join(cells) + " |")
    ok = [st for *_, st in rows if st]
    def share(key):
        tot = sum(sum(st.get(f"arena2-simplify.{p}-ms", 0) for p in ("setup", "rewrite", "teardown", "guard")) for st in ok)
        return 100 * sum(st.get(key, 0) for st in ok) / tot if tot else 0
    lines.append("")
    lines.append("Phase shares over the profile set (sum of phase times): " + ", ".join(
        f"{p} {share('arena2-simplify.' + p + '-ms'):.1f}%" for p in ("setup", "rewrite", "teardown", "guard")) +
        "; plugin reduce (all families) " + f"{sum(share(f'arena2.profile.{fam}.ms') for fam in families):.1f}%.")
    visits = sum(st.get("arena.normalization-visits", 0) for st in ok)
    failed = sum(st.get("arena.reduce-failed", 0) for st in ok)
    lines.append(f"Reduce calls {visits:.0f}, of which BR_FAILED {100 * failed / visits if visits else 0:.1f}%; "
                 f"median rewrite-phase ms {statistics.median(st.get('arena2-simplify.rewrite-ms', 0) for st in ok):.2f}.")
    args.out.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
