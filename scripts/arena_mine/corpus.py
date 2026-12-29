"""Build the mining corpus list (corpus<TAB>path) for dump.py / mine_lookahead.py.

    python corpus.py --out C:\\tmp\\mine\\files.tsv --issues 6000 --max-bytes 1000000

Sources: the arena theory corpus manifest (all logics), QF_BV_small (the performance set)
and a deterministic sample of C:\\bench\\inputs\\issues (only the sampled files are read).
The issue files are labelled by their set-logic, or "issues-nologic".
"""
import argparse
import hashlib
import json
import os
import re

RX = re.compile(rb'\(set-logic\s+([A-Za-z_]+)')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--manifest', default=r'C:\smtlib-benchmarks\arena-theory-corpus.json')
    ap.add_argument('--bv-small', default=r'C:\bench\inputs\QF_BV_small')
    ap.add_argument('--issues-root', default=r'C:\bench\inputs\issues')
    ap.add_argument('--issues', type=int, default=6000)
    ap.add_argument('--theory', type=int, default=0, help='files per logic from the manifest (0: all)')
    ap.add_argument('--max-bytes', type=int, default=1_000_000)
    args = ap.parse_args()
    rows = []
    m = json.load(open(args.manifest))
    per = {}
    for it in m['files']:
        lg = it['logic']
        if args.theory and per.get(lg, 0) >= args.theory:
            continue
        if it.get('bytes', 0) > args.max_bytes:
            continue
        per[lg] = per.get(lg, 0) + 1
        rows.append(('theory-' + lg, it['file']))
    for f in sorted(os.listdir(args.bv_small)):
        p = os.path.join(args.bv_small, f)
        if f.endswith('.smt2') and os.path.getsize(p) <= args.max_bytes:
            rows.append(('QF_BV_small', p))
    issues = []
    for d in sorted(os.listdir(args.issues_root)):
        dp = os.path.join(args.issues_root, d)
        if not os.path.isdir(dp):
            continue
        for dd, _, fs in os.walk(dp):
            for f in fs:
                if f.endswith('.smt2'):
                    issues.append(os.path.join(dd, f))
    issues.sort(key=lambda p: hashlib.sha1(p.encode()).hexdigest())
    n = 0
    for p in issues:
        if n >= args.issues:
            break
        try:
            if os.path.getsize(p) > args.max_bytes:
                continue
            with open(p, 'rb') as h:
                head = h.read(4000)
        except OSError:
            continue
        mm = RX.search(head)
        rows.append(('issues-' + (mm.group(1).decode() if mm else 'nologic'), p))
        n += 1
    with open(args.out, 'w', encoding='utf-8') as f:
        for c, p in rows:
            f.write('%s\t%s\n' % (c, p))
    counts = {}
    for c, _ in rows:
        counts[c] = counts.get(c, 0) + 1
    print(len(rows), 'files;', len(issues), 'issue files seen')
    for c, k in sorted(counts.items(), key=lambda kv: -kv[1])[:40]:
        print('  %-28s %d' % (c, k))


if __name__ == '__main__':
    main()
