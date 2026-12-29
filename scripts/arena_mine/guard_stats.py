"""How often the arena no-expand guard discards rewriting (ARENA_NEXT.md).

arena-simplify keeps the goal unchanged when the rewritten goal has more DAG nodes than the
input (arena_no_expand), first trying to keep the original of each formula whose rewrite adds
nodes. When even that grows the goal, every rewrite is dropped (goal-reverts), including pure
wins such as (or a a) -> a. This script runs `(check-sat-using (then <tactic> fail))` with -st
on each file and records the guard statistics and the size before/after.

    python guard_stats.py --files files.tsv --z3 z3.exe --out guard.jsonl
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402

STAT = re.compile(r':(arena-simplify\.(?:goal-reverts|kept-originals|skipped-roots|memory-declines)|arena-rewriter\.steps)\s+([0-9.]+)')


def one(z3, corpus, path, tactic, timeout, max_bytes):
    text = smt.read_text(path, max_bytes)
    rec = {'file': path, 'corpus': corpus}
    if text is None:
        rec['status'] = 'too-big'
        return rec
    body = smt.strip_to_assertions(text)
    def run(script, stats=False):
        try:
            p = subprocess.run([z3, '-in', '-smt2', '-T:%d' % timeout] + (['-st'] if stats else []),
                               input=(body + script).encode('utf-8', 'replace'),
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout + 15)
            return p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace')
        except subprocess.TimeoutExpired:
            return None, None

    def size(tac):
        # One process per probe: a tactic that decides the goal skips the echo after it.
        out, err = run('(apply (then %s (echo "" num-exprs)) :print false)\n' % tac)
        if out is None:
            return None
        nums = re.findall(r'^\s*([0-9.e+]+)\s*$', err, re.M)
        if nums:
            return int(float(nums[-1]))
        return 0 if '(goals' in out else None

    rec['before'] = size('skip')
    rec['after'] = size(tactic)
    rec['unguarded'] = size('(using-params %s :arena_no_expand false)' % tactic)
    out, _ = run('(check-sat-using (then %s fail))\n' % tactic, stats=True)
    for k, v in STAT.findall(out or ''):
        rec[k.split('.')[-1]] = float(v)
    rec['status'] = 'ok' if rec['before'] is not None else 'error'
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--files', required=True)
    ap.add_argument('--z3', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--tactic', default='arena-simplify')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--timeout', type=int, default=30)
    ap.add_argument('--max-bytes', type=int, default=1_000_000)
    args = ap.parse_args()
    items = []
    for l in open(args.files, encoding='utf-8'):
        c, _, p = l.rstrip('\n').partition('\t')
        if p:
            items.append((c, p))
    done = set()
    if os.path.exists(args.out):
        done = {json.loads(l)['file'] for l in open(args.out, encoding='utf-8') if l.strip()}
    items = [it for it in items if it[1] not in done]
    t0 = time.time()
    with open(args.out, 'a', encoding='utf-8') as out, cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(one, args.z3, c, p, args.tactic, args.timeout, args.max_bytes) for c, p in items]
        for i, fu in enumerate(cf.as_completed(futs)):
            out.write(json.dumps(fu.result()) + '\n')
            if i % 500 == 0:
                out.flush()
                print('%d/%d %.0fs' % (i, len(items), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
