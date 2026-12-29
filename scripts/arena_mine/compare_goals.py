"""Compare stored goals of two tactics from a dump (ARENA_NEXT.md).

For every file with both outputs: DAG sizes (Python parse, shared subterms counted
once). Per corpus: total size ratio B/A, files where B is smaller / larger. For the
files where B is smaller, the depth-2 patterns that occur in A but not in B (removed by
B) and those B introduces are aggregated by number of files and occurrences.

    python compare_goals.py --dump C:\\tmp\\mine\\dump --a arena --b arena2 --out C:\\tmp\\mine\\fix_arena
"""
import argparse
import collections
import concurrent.futures as cf
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402


def analyse(task):
    try:
        return _analyse(task)
    except (ValueError, RecursionError, KeyError, IndexError, ZeroDivisionError, OverflowError, TypeError):
        return None


def _analyse(task):
    pa, pb, depth, max_bytes = task
    out = []
    for p in (pa, pb):
        text = smt.read_text(p, max_bytes)
        if text is None:
            return None
        bank = smt.TermBank()
        try:
            roots = smt.load_benchmark(bank, text)
        except (ValueError, RecursionError, KeyError, IndexError, ZeroDivisionError, OverflowError):
            return None
        pats = collections.Counter()
        samples = {}
        for t in bank.subterms(roots):
            if not bank.args[t] or not smt.interpreted(bank.ops[t]):
                continue
            r = smt.cut(bank, t, depth)
            if r is not None:
                k = r[0].key
                pats[k] += 1
                if k not in samples:
                    samples[k] = bank.text(t, 80)
        out.append((bank.size(roots), pats, samples))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dump', required=True)
    ap.add_argument('--a', required=True)
    ap.add_argument('--b', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--depth', type=int, default=2)
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--max-bytes', type=int, default=3_000_000)
    ap.add_argument('--patterns-for', default='smaller', choices=['smaller', 'all'])
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    runs = [json.loads(l) for l in open(os.path.join(args.dump, 'runs.jsonl'), encoding='utf-8')]
    tasks, meta = [], []
    for r in runs:
        ta, tb = r.get('tactics', {}).get(args.a), r.get('tactics', {}).get(args.b)
        if not ta or not tb or ta['status'] != 'ok' or tb['status'] != 'ok':
            continue
        pa = os.path.join(args.dump, 'goals', '%s.%s.smt2' % (r['id'], args.a))
        pb = os.path.join(args.dump, 'goals', '%s.%s.smt2' % (r['id'], args.b))
        if os.path.exists(pa) and os.path.exists(pb):
            tasks.append((pa, pb, args.depth, args.max_bytes))
            meta.append(r)
    per = collections.defaultdict(lambda: [0, 0, 0, 0, 0, 0.0, 0.0])
    removed, added = collections.Counter(), collections.Counter()
    rem_files, add_files = collections.Counter(), collections.Counter()
    samples = {}
    rows = []
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        for r, res in zip(meta, ex.map(analyse, tasks, chunksize=8)):
            if res is None:
                continue
            (sa, pa, xa), (sb, pb, xb) = res
            c = per[r['corpus']]
            c[0] += 1
            c[1] += sa
            c[2] += sb
            c[3] += sb < sa
            c[4] += sb > sa
            c[5] += r['tactics'][args.a]['time']
            c[6] += r['tactics'][args.b]['time']
            rows.append({'file': r['file'], 'corpus': r['corpus'], 'a': sa, 'b': sb,
                         'ta': r['tactics'][args.a]['time'], 'tb': r['tactics'][args.b]['time']})
            if sb < sa or args.patterns_for == 'all':
                rem = pa - pb
                add = pb - pa
                for k, v in rem.items():
                    removed[k] += v
                    rem_files[k] += 1
                    samples.setdefault(k, xa.get(k))
                for k, v in add.items():
                    added[k] += v
                    add_files[k] += 1
                    samples.setdefault(k, xb.get(k))
    tot = [0, 0, 0, 0, 0, 0.0, 0.0]
    lines = ['| corpus | files | size %s | size %s | %s/%s | %s smaller | %s larger | time %s (s) | time %s (s) |' %
             (args.a, args.b, args.b, args.a, args.b, args.b, args.a, args.b), '|---|---|---|---|---|---|---|---|---|']
    for k, c in sorted(per.items(), key=lambda kv: -kv[1][1]):
        for i in range(7):
            tot[i] += c[i]
        lines.append('| %s | %d | %d | %d | %.3f | %d | %d | %.1f | %.1f |' % (k, c[0], c[1], c[2], c[2] / c[1] if c[1] else 0, c[3], c[4], c[5], c[6]))
    lines.append('| **all** | %d | %d | %d | %.3f | %d | %d | %.1f | %.1f |' % (tot[0], tot[1], tot[2], tot[2] / tot[1] if tot[1] else 0, tot[3], tot[4], tot[5], tot[6]))
    table = '\n'.join(lines)
    open(os.path.join(args.out, 'sizes.md'), 'w', encoding='utf-8').write(table + '\n')
    with open(os.path.join(args.out, 'files.jsonl'), 'w', encoding='utf-8') as f:
        for x in sorted(rows, key=lambda x: (x['b'] - x['a']) / max(1, x['a'])):
            f.write(json.dumps(x) + '\n')
    with open(os.path.join(args.out, 'removed.jsonl'), 'w', encoding='utf-8') as f:
        for k in sorted(removed, key=lambda k: (-rem_files[k], -removed[k]))[:600]:
            f.write(json.dumps({'pattern': k, 'files': rem_files[k], 'occ': removed[k], 'sample': samples.get(k)}) + '\n')
    with open(os.path.join(args.out, 'added.jsonl'), 'w', encoding='utf-8') as f:
        for k in sorted(added, key=lambda k: (-add_files[k], -added[k]))[:600]:
            f.write(json.dumps({'pattern': k, 'files': add_files[k], 'occ': added[k], 'sample': samples.get(k)}) + '\n')
    print(table)


if __name__ == '__main__':
    main()
