#!/usr/bin/env python3
"""Scatterplots and summary tables for scripts/arena_theory_compare.py results.

Writes, for each comparison pair (A, B):
  <prefix>_<A>_vs_<B>_time.png   tactic seconds, log-log; timeouts and errors on bands
  <prefix>_<A>_vs_<B>_nodes.png  output num-exprs when both complete, log-log
  <prefix>_<A>_vs_<B>_categories_time.png / _categories_nodes.png
                                 the same plots with one panel per theory group
and prints Markdown tables (status counts, per-logic ratios) for ARENA_THEORY_COMPARE.md.
"""

import argparse
from collections import Counter, defaultdict
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

PAIRS = [("simplify", "arena"), ("arena", "arena_se_lin"), ("arena", "arena_se_lin_la"),
         # The column-store port (ARENA2_PLAN.md) against arena1 in each configuration.
         ("simplify", "arena2"), ("arena", "arena2"), ("arena_se_lin", "arena2_se_lin"),
         ("arena_se_lin_la", "arena2_se_lin_la"),
         # ARENA2_PLAN.md 14: the src/ast/rewriter rule source against simplify and arena2.
         ("simplify", "arena2L"), ("arena2", "arena2L"), ("arena2_se_lin", "arena2L_se_lin"),
         ("arena2_se_lin_la", "arena2L_se_lin_la")]
LABELS = {"simplify": "simplify", "arena": "arena-simplify (default)",
          "arena_se_lin": "arena-pipeline: solve-eqs + linear",
          "arena_se_lin_la": "arena-pipeline: solve-eqs + linear + lookahead",
          "arena2": "arena2-simplify",
          "arena2_se_lin": "arena2-pipeline: solve-eqs + linear",
          "arena2_se_lin_la": "arena2-pipeline: solve-eqs + linear + lookahead",
          "arena2L": "arena2-simplify, legacy rules",
          "arena2L_se_lin": "arena2-pipeline, legacy rules: solve-eqs + linear",
          "arena2L_se_lin_la": "arena2-pipeline, legacy rules: solve-eqs + linear + lookahead"}
GROUPS = ["arith", "strings", "arrays", "bv", "uf/dt", "fp", "quantified"]
COLORS = dict(zip(GROUPS, ["tab:blue", "tab:green", "tab:orange", "tab:red", "tab:purple", "tab:brown", "tab:gray"]))


def group(logic):
    if not logic.startswith("QF_"):
        return "quantified"
    t = logic[3:]
    if "FP" in t:
        return "fp"
    if t.startswith("S") or "SLIA" in t:
        return "strings"
    if t.startswith("A") or t == "AX":
        return "arrays"
    if "BV" in t:
        return "bv"
    if "UF" in t or "DT" in t:
        return "uf/dt"
    return "arith"


def geomean(values):
    values = [v for v in values if v > 0]
    return math.exp(sum(math.log(v) for v in values) / len(values)) if values else float("nan")


def load(path):
    runs = defaultdict(dict)
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        runs[r["file"]][r["config"]] = r
    return runs


def plot_pair(runs, a, b, timeout, prefix):
    floor, t_band, e_band = 1e-3, timeout * 1.6, timeout * 3.0

    def pos(r):
        if r["status"] == "ok":
            return max(r["seconds"], floor)
        return t_band if r["status"] == "timeout" else e_band

    fig, ax = plt.subplots(figsize=(7, 7))
    for g in GROUPS:
        pts = [(pos(v[a]), pos(v[b])) for v in runs.values() if a in v and b in v and group(v[a]["logic"]) == g
               and "parse" not in v[a]["status"] and "parse" not in v[b]["status"]]
        if pts:
            ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=7, alpha=0.5, c=COLORS[g], label=f"{g} ({len(pts)})")
    lo, hi = floor, e_band * 1.5
    ax.plot([lo, hi], [lo, hi], "k-", lw=0.6)
    for f in (2, 10):
        ax.plot([lo, hi], [lo * f, hi * f], "k:", lw=0.4)
        ax.plot([lo, hi], [lo / f, hi / f], "k:", lw=0.4)
    for y, name in ((t_band, "timeout"), (e_band, "error")):
        ax.axhline(y, color="0.7", lw=0.5)
        ax.axvline(y, color="0.7", lw=0.5)
        ax.text(lo * 1.1, y * 1.05, name, fontsize=7, color="0.4")
    ax.set(xscale="log", yscale="log", xlim=(lo, hi), ylim=(lo, hi),
           xlabel=f"{LABELS[a]} [s]", ylabel=f"{LABELS[b]} [s]",
           title=f"tactic time, {timeout:g}s timeout (dotted: 2x, 10x)")
    ax.legend(fontsize=7, loc="lower right", markerscale=2)
    fig.tight_layout()
    fig.savefig(f"{prefix}_{a}_vs_{b}_time.png", dpi=130)
    plt.close(fig)

    fig, ax = plt.subplots(figsize=(7, 7))
    top = 1
    for g in GROUPS:
        pts = [(v[a]["nodes_out"], v[b]["nodes_out"]) for v in runs.values() if a in v and b in v
               and group(v[a]["logic"]) == g and v[a]["status"] == v[b]["status"] == "ok"
               and v[a].get("nodes_out") and v[b].get("nodes_out")]
        if pts:
            top = max(top, max(max(p) for p in pts))
            ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=7, alpha=0.5, c=COLORS[g], label=f"{g} ({len(pts)})")
    ax.plot([1, top * 2], [1, top * 2], "k-", lw=0.6)
    ax.set(xscale="log", yscale="log", xlabel=f"{LABELS[a]} output num-exprs",
           ylabel=f"{LABELS[b]} output num-exprs", title="output size, both complete (below diagonal: B smaller)")
    ax.legend(fontsize=7, loc="lower right", markerscale=2)
    fig.tight_layout()
    fig.savefig(f"{prefix}_{a}_vs_{b}_nodes.png", dpi=130)
    plt.close(fig)


def plot_categories(runs, a, b, timeout, prefix):
    floor, t_band, e_band = 1e-3, timeout * 1.6, timeout * 3.0

    def pos(r):
        if r["status"] == "ok":
            return max(r["seconds"], floor)
        return t_band if r["status"] == "timeout" else e_band

    pairs = [v for v in runs.values() if a in v and b in v
             and "parse" not in v[a]["status"] and "parse" not in v[b]["status"]]
    for kind in ("time", "nodes"):
        fig, axes = plt.subplots(2, 4, figsize=(16, 8.4))
        for ax, g in zip(axes.flat, GROUPS + [None]):
            if g is None:
                ax.axis("off")
                continue
            vs = [v for v in pairs if group(v[a]["logic"]) == g]
            if kind == "time":
                pts = [(pos(v[a]), pos(v[b])) for v in vs]
                lo, hi = floor, e_band * 1.5
                for y in (t_band, e_band):
                    ax.axhline(y, color="0.7", lw=0.5)
                    ax.axvline(y, color="0.7", lw=0.5)
                ratios = [max(v[b]["seconds"], floor) / max(v[a]["seconds"], floor) for v in vs
                          if v[a]["status"] == v[b]["status"] == "ok"]
                note = f"geomean B/A {geomean(ratios):.2f}"
            else:
                pts = [(v[a]["nodes_out"], v[b]["nodes_out"]) for v in vs
                       if v[a]["status"] == v[b]["status"] == "ok" and v[a].get("nodes_out") and v[b].get("nodes_out")]
                lo, hi = 1, max([max(p) for p in pts], default=10) * 2
                note = (f"B smaller {sum(y < x for x, y in pts)}, larger {sum(y > x for x, y in pts)}, "
                        f"sum {sum(y for _, y in pts) / max(1, sum(x for x, _ in pts)):.3f}")
            if pts:
                ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=6, alpha=0.5, c=COLORS[g])
            ax.plot([lo, hi], [lo, hi], "k-", lw=0.6)
            ax.set(xscale="log", yscale="log", xlim=(lo, hi), ylim=(lo, hi),
                   title=f"{g} ({len(pts)})\n{note}")
            ax.title.set_fontsize(9)
            ax.tick_params(labelsize=7)
        unit = "[s]" if kind == "time" else "output num-exprs"
        fig.supxlabel(f"{LABELS[a]} {unit}")
        fig.supylabel(f"{LABELS[b]} {unit}")
        fig.suptitle(f"{LABELS[b]} vs {LABELS[a]}: {kind} per theory group"
                     + (f" ({timeout:g}s timeout; bands: timeout, error)" if kind == "time" else " (both complete)"))
        fig.tight_layout()
        fig.savefig(f"{prefix}_{a}_vs_{b}_categories_{kind}.png", dpi=110)
        plt.close(fig)


def growth_table(runs, configs):
    # Space expansion: output larger than the input formula.
    print("\n**Output larger than input** (files that complete; nodes summed over those files)\n")
    print("| config | group | files grown | input nodes | output nodes |\n|---|---|---:|---:|---:|")
    for c in configs:
        for g in GROUPS:
            grown = [v[c] for v in runs.values() if c in v and v[c]["status"] == "ok" and group(v[c]["logic"]) == g
                     and v[c].get("nodes_out") and v[c].get("nodes_in") and v[c]["nodes_out"] > v[c]["nodes_in"]]
            if grown:
                print(f"| {c} | {g} | {len(grown)} | {sum(r['nodes_in'] for r in grown)} | "
                      f"{sum(r['nodes_out'] for r in grown)} |")


def tables(runs, configs):
    print("| config | ok | timeout | error | crash | parse failure |\n|---|---:|---:|---:|---:|---:|")
    for c in configs:
        n = Counter(v[c]["status"] for v in runs.values() if c in v)
        print(f"| {c} | {n['ok']} | {n['timeout']} | {n['error']} | {n['crash']} | "
              f"{n['parse-timeout'] + n['parse-error']} |")
    for a, b in PAIRS:
        if not any(a in v and b in v for v in runs.values()):
            continue
        print(f"\n**{b} vs {a}** (ratios are B/A over files where both complete; <1 means B faster or smaller)\n")
        print("| logic | both ok | time ratio (geomean) | B >2x slower | B >2x faster | nodes ratio (geomean) | "
              "B larger | B smaller | only A ok | only B ok |")
        print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        by_logic = defaultdict(list)
        for v in runs.values():
            if a in v and b in v:
                by_logic[v[a]["logic"]].append(v)
        for logic in sorted(by_logic) + ["**all**"]:
            vs = [v for vals in by_logic.values() for v in vals] if logic == "**all**" else by_logic[logic]
            both = [v for v in vs if v[a]["status"] == v[b]["status"] == "ok"]
            t = [max(v[b]["seconds"], 1e-3) / max(v[a]["seconds"], 1e-3) for v in both]
            nodes = [(v[a]["nodes_out"], v[b]["nodes_out"]) for v in both if v[a].get("nodes_out") and v[b].get("nodes_out")]
            print(f"| {logic} | {len(both)} | {geomean(t):.2f} | {sum(x > 2 for x in t)} | {sum(x < 0.5 for x in t)} | "
                  f"{geomean([y / x for x, y in nodes]):.3f} | {sum(y > x for x, y in nodes)} | "
                  f"{sum(y < x for x, y in nodes)} | "
                  f"{sum(v[a]['status'] == 'ok' and v[b]['status'] != 'ok' for v in vs)} | "
                  f"{sum(v[b]['status'] == 'ok' and v[a]['status'] != 'ok' for v in vs)} |")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", type=Path)
    ap.add_argument("--prefix", default=r"C:\z3arena\arena_theory_compare\r0")
    ap.add_argument("--timeout", type=float, default=2.0)
    args = ap.parse_args()
    runs = load(args.results)
    Path(args.prefix).parent.mkdir(parents=True, exist_ok=True)
    configs = sorted({c for v in runs.values() for c in v}, key=lambda c: list(LABELS).index(c))
    for a, b in PAIRS:
        if a in configs and b in configs:
            plot_pair(runs, a, b, args.timeout, args.prefix)
            plot_categories(runs, a, b, args.timeout, args.prefix)
    tables(runs, configs)
    growth_table(runs, configs)


if __name__ == "__main__":
    main()
