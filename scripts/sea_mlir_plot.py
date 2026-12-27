#!/usr/bin/env python3
"""Scatter plots and summary of sea_compare.py results.

usage: plot_sea.py <csv> <png-prefix> <md-fragment> [x tag] [y label] [y tag]

x defaults to sea_dag and y to arena; any two tool tags of the CSV (sea_dag, arena,
arena2, simplify) can be compared.
"""
import csv
import math
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

TIMEOUT = 2.0


def load(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f))


def fnum(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


def tval(r, tag):
    s = r.get(f'{tag}_status')
    if s == 'ok':
        return max(fnum(r[f'{tag}_time']), 1e-3)
    if s == 'timeout':
        return None  # plotted at the cap
    return 'err'


def geomean(xs):
    xs = [x for x in xs if x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float('nan')


def main():
    rows = load(sys.argv[1])
    prefix = sys.argv[2]
    md = sys.argv[3]
    sea = sys.argv[4] if len(sys.argv) > 4 else 'sea_dag'
    z3 = sys.argv[6] if len(sys.argv) > 6 else 'arena'
    label = sys.argv[5] if len(sys.argv) > 5 else 'arena-simplify'
    lines = []
    n = len(rows)

    # time
    xs, ys, cols = [], [], []
    both = []
    to_sea = to_z3 = to_both = err_sea = err_z3 = 0
    for r in rows:
        a, b = tval(r, sea), tval(r, z3)
        if a == 'err' or b == 'err':
            err_sea += a == 'err'
            err_z3 += b == 'err'
            continue
        to_sea += a is None
        to_z3 += b is None
        to_both += a is None and b is None
        xa = TIMEOUT * 1.3 if a is None else a
        yb = TIMEOUT * 1.3 if b is None else b
        xs.append(xa)
        ys.append(yb)
        cols.append('tab:red' if (a is None) != (b is None) else 'tab:blue')
        if a is not None and b is not None:
            both.append((a, b))
    fig, ax = plt.subplots(figsize=(6.5, 6.5))
    ax.scatter(xs, ys, s=8, c=cols, alpha=0.6)
    lo, hi = 1e-3, TIMEOUT * 1.5
    ax.plot([lo, hi], [lo, hi], 'k--', lw=0.8)
    ax.axhline(TIMEOUT, color='gray', lw=0.5)
    ax.axvline(TIMEOUT, color='gray', lw=0.5)
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_xlim(lo, hi)
    ax.set_ylim(lo, hi)
    ax.set_xlabel(f'{sea} time (s)')
    ax.set_ylabel(f'z3 {label} time (s)')
    ax.set_title(f'Simplifier time, QF_BV_small, {TIMEOUT:g} s timeout\n(above the diagonal: {sea} is faster; timeouts at the edge)')
    fig.tight_layout()
    fig.savefig(prefix + '_time.png', dpi=110)
    plt.close(fig)
    ratios = [b / a for a, b in both]
    sea_faster = sum(1 for a, b in both if b > 1.2 * a and b - a > 0.05)
    z3_faster = sum(1 for a, b in both if a > 1.2 * b and a - b > 0.05)

    # nodes after
    pairs = []
    for r in rows:
        a, b, i = fnum(r.get(f'{sea}_nodes')), fnum(r.get(f'{z3}_nodes')), fnum(r.get('nodes_in'))
        if a and b and i:
            pairs.append((a, b, i, r['file']))
    fig, ax = plt.subplots(figsize=(6.5, 6.5))
    ax.scatter([p[0] for p in pairs], [p[1] for p in pairs], s=8, alpha=0.6)
    lo = min(min(p[0], p[1]) for p in pairs)
    hi = max(max(p[0], p[1]) for p in pairs)
    ax.plot([lo, hi], [lo, hi], 'k--', lw=0.8)
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_xlabel(f'{sea} DAG nodes after rewriting')
    ax.set_ylabel(f'z3 {label} DAG nodes after')
    ax.set_title(f'Nodes after simplification (one common counter)\n(above the diagonal: {sea} output is smaller)')
    fig.tight_layout()
    fig.savefig(prefix + '_nodes.png', dpi=110)
    plt.close(fig)

    # relative reduction
    fig, ax = plt.subplots(figsize=(6.5, 6.5))
    ra = [p[0] / p[2] for p in pairs]
    rb = [p[1] / p[2] for p in pairs]
    ax.scatter(ra, rb, s=8, alpha=0.6)
    lo = min(min(ra), min(rb)) / 1.2
    hi = max(max(ra), max(rb)) * 1.2
    ax.plot([lo, hi], [lo, hi], 'k--', lw=0.8)
    ax.axhline(1, color='gray', lw=0.5)
    ax.axvline(1, color='gray', lw=0.5)
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_xlabel(f'{sea}: nodes_out / nodes_in')
    ax.set_ylabel(f'z3 {label}: nodes_out / nodes_in')
    ax.set_title(f'Relative size after simplification (below 1: reduced, above 1: expanded)\n(above the diagonal: {sea} reduces more)')
    fig.tight_layout()
    fig.savefig(prefix + '_reduction.png', dpi=110)
    plt.close(fig)

    smaller_sea = sorted(((p[1] - p[0]) / p[2], p[3], int(p[0]), int(p[1]), int(p[2])) for p in pairs if p[0] < p[1])
    smaller_z3 = sum(1 for p in pairs if p[1] < p[0])
    equal = sum(1 for p in pairs if p[1] == p[0])

    lines.append(f'Files: {n}. Errors: {sea} {err_sea}, {z3} {err_z3}.')
    lines.append('')
    lines.append(f'| | {sea} | {label} |')
    lines.append('|---|---:|---:|')
    lines.append(f'| Timeouts ({TIMEOUT:g} s) | {to_sea} | {to_z3} |')
    lines.append(f'| Only this tool times out | {to_sea - to_both} | {to_z3 - to_both} |')
    lines.append(f'| Clearly faster (>1.2x and >50 ms) | {sea_faster} | {z3_faster} |')
    lines.append(f'| Smaller output | {len(smaller_sea)} | {smaller_z3} |')
    lines.append(f'| Summed time, files both complete (s) | {sum(a for a, _ in both):.1f} | {sum(b for _, b in both):.1f} |')
    lines.append(f'| Summed output nodes | {int(sum(p[0] for p in pairs))} | {int(sum(p[1] for p in pairs))} |')
    lines.append('')
    lines.append(f'Geometric mean of {z3}/{sea} time over {len(both)} files both complete: {geomean(ratios):.2f}. '
                 f'Equal output size: {equal} files. Summed input nodes over the counted files: {int(sum(p[2] for p in pairs))}.')
    lines.append('')
    lines.append(f'Largest output gaps where {sea} is smaller (difference relative to the input size):')
    lines.append('')
    lines.append(f'| File | input | {sea} | {z3} | gap |')
    lines.append('|---|---:|---:|---:|---:|')
    for g, f, a, b, i in reversed(smaller_sea[-15:]):
        lines.append(f'| {f} | {i} | {a} | {b} | {100 * g:.1f}% |')
    lines.append('')
    slow = sorted(((b / a, f) for (a, b), f in zip(both, [r['file'] for r in rows if tval(r, sea) not in (None, 'err') and tval(r, z3) not in (None, 'err')]) if b > 1.2 * a and b - a > 0.05), reverse=True)
    lines.append(f'Largest time gaps where {sea} is faster:')
    lines.append('')
    lines.append(f'| File | {sea} (s) | {z3} (s) |')
    lines.append('|---|---:|---:|')
    byf = {r['file']: r for r in rows}
    for _, f in slow[:15]:
        r = byf[f]
        lines.append(f'| {f} | {float(r[sea + "_time"]):.3f} | {float(r[z3 + "_time"]):.3f} |')
    with open(md, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
