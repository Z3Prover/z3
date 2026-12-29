"""Mine lookahead / contextual opportunities after a base simplifier (ARENA_NEXT.md).

Phase 1 (sizes): for each file, run the base tactic B once and then every follow-up F_k
from B's result (or-else branches that end in fail, so each branch restarts from the
same goal). echo probes print the goal size after B and after each B;F_k on stderr,
separated by six-digit ids. Variants that replace B (for instance B with query
lookahead) run in a second apply. Rows go to <out>/sizes.jsonl.

Phase 2 (attribution): for the files where a follow-up shrinks the goal most, both goals
are printed and their depth-2 patterns compared: the patterns that disappear show what
context (equalities, implied atoms, bounds, a second pass) removes. Aggregated over files
into <out>/removed_<F>.jsonl.

    python mine_lookahead.py sizes --out C:\\tmp\\la --z3 build\\z3.exe --files list.tsv
    python mine_lookahead.py attribute --out C:\\tmp\\la --z3 build\\z3.exe
    python mine_lookahead.py report --out C:\\tmp\\la
"""
import argparse
import collections
import concurrent.futures as cf
import json
import os
import statistics
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402

BASE = '(using-params arena-pipeline :arena_solve_eqs_drop_defs true)'
FOLLOW = [
    ('again', BASE),
    ('simplify', 'simplify'),
    ('arena-simplify', 'arena-simplify'),
    ('ctx-simplify', 'ctx-simplify'),
    ('propagate-values', 'propagate-values'),
    ('solve-eqs', 'solve-eqs'),
    ('elim-uncnstr', 'elim-uncnstr'),
    ('dom-simplify', 'dom-simplify'),
    ('ctx-solver-simplify', '(try-for ctx-solver-simplify 3000)'),
    ('propagate-ineqs', 'propagate-ineqs'),
    ('propagate-bv-bounds', 'propagate-bv-bounds'),
    ('reduce-bv-size', 'reduce-bv-size'),
    ('max-bv-sharing', 'max-bv-sharing'),
    ('solver-subsumption', '(try-for solver-subsumption 3000)'),
    ('der-qe-light', '(then der qe-light)'),
]
# Enablers: a transformation X that may grow the goal, followed by arena-simplify. Compared
# with the same pipeline without the option (simp-base / arena-simplify), a smaller result
# means X is a profitable lookahead move (a rewrite that pays off only after others).
SIMP_OPTS = ['push_ite_bv', 'push_ite_arith', 'pull_cheap_ite', 'ite_extra_rules', 'hoist_mul', 'som',
             'hoist_ite', 'blast_eq_value', 'bv_extract_prop', 'bv_ite2id', 'bv_le_extra', 'bv_le2extract',
             'mul2concat', 'split_concat_eq', 'expand_select_store', 'expand_store_eq', 'expand_select_ite',
             'eq2ineq', 'local_ctx', 'elim_ite', 'bv_not_simpl', 'sort_disjunctions']
ARENA_OPTS = ['arena_factor', 'arena_lookahead', 'arena_lookahead_arith',
              'arena_query_lookahead', 'arena_arith_eq_isolate', 'arena_dag_aware']
FOLLOW += [('simp-base', '(then simplify arena-simplify)')]
FOLLOW += [('en:' + o, '(then (using-params simplify :%s true) arena-simplify)' % o) for o in SIMP_OPTS]
FOLLOW += [('ea:' + o, '(using-params arena-simplify :%s true)' % o) for o in ARENA_OPTS]
FOLLOW += [('et:blast-term-ite', '(then blast-term-ite arena-simplify)'),
           ('et:cofactor-term-ite', '(then cofactor-term-ite arena-simplify)')]

VARIANTS = [
    ('lookahead', '(using-params arena-pipeline :arena_solve_eqs_drop_defs true :arena_query_lookahead true)'),
    ('simplify-only', 'simplify'),
]
ID0 = 900000


def script_for(body):
    """One apply per follow-up (B is recomputed): a decided goal stops `then`, so a
    shared or-else chain would skip the remaining branches."""
    parts = [body, '(echo "@@0")(apply (then %s (echo "" %d) (echo "" num-exprs)) :print false)\n' % (BASE, ID0)]
    for i, (_, f) in enumerate(FOLLOW):
        parts.append('(echo "@@%d")(apply (then %s (echo "" %d) (try-for %s 8000) (echo "" num-exprs)) :print false)\n'
                     % (1 + i, BASE, ID0 + 1 + i, f))
    for j, (_, v) in enumerate(VARIANTS):
        parts.append('(echo "@@%d")(apply (then (echo "" %d) %s (echo "" num-exprs)) :print false)\n' % (100 + j, ID0 + 100 + j, v))
    parts.append('(echo "@@end")\n')
    return ''.join(parts)


def parse_sizes(out, err):
    """Sizes by name: an int, 0 if the step decided the goal, None on error/timeout."""
    names = {0: 'base'}
    names.update({1 + i: n for i, (n, _) in enumerate(FOLLOW)})
    names.update({100 + j: n for j, (n, _) in enumerate(VARIANTS)})
    failed = set()
    cur = None
    for l in out.splitlines():
        l = l.strip()
        if l.startswith('@@'):
            cur = l[2:]
            continue
        if cur is not None and cur.isdigit() and ('(error' in l or 'failed' in l):
            failed.add(int(cur))
    vals = []
    for l in err.splitlines():
        try:
            vals.append(float(l.strip()))
        except ValueError:
            pass
    got, started, cur = {}, set(), None
    for v in vals:
        if ID0 <= v < ID0 + 1000 and v == int(v):
            cur = int(v) - ID0
            started.add(cur)
            continue
        if cur is not None and cur not in got:
            got[cur] = int(v)
    ended = set(int(x[2:]) for x in out.split() if x.startswith('@@') and x[2:].isdigit())
    res = {}
    for k, n in names.items():
        if k in got:
            res[n] = got[k]
        elif k in failed:
            res[n] = None
        elif k in started:
            res[n] = 0          # decided after the id was echoed
        elif k in ended and k == 0:
            res[n] = 0          # the base decided the goal
    return res


def run_sizes(z3, corpus, path, timeout, max_bytes):
    text = smt.read_text(path, max_bytes)
    rec = {'file': path, 'corpus': corpus}
    if text is None:
        rec['status'] = 'too-big'
        return rec
    body = smt.strip_to_assertions(text)
    t0 = time.perf_counter()
    try:
        p = subprocess.run([z3, '-in', '-smt2', 'pp.flat_assoc=false', '-T:%d' % timeout], input=script_for(body).encode('utf-8', 'replace'),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout + 15)
        out, err = p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace')
        rec['status'] = 'ok' if '@@end' in out else 'timeout'
    except subprocess.TimeoutExpired as e:
        out, err = (e.stdout or b'').decode('utf-8', 'replace'), (e.stderr or b'').decode('utf-8', 'replace')
        rec['status'] = 'timeout'
    rec['seconds'] = round(time.perf_counter() - t0, 3)
    rec['sizes'] = parse_sizes(out, err)
    return rec


def read_list(path):
    out = []
    for l in open(path, encoding='utf-8'):
        l = l.rstrip('\n')
        if not l:
            continue
        c, _, p = l.partition('\t')
        out.append((c, p) if p else ('list', c))
    return out


def cmd_sizes(args):
    os.makedirs(args.out, exist_ok=True)
    work = read_list(args.files)
    path = os.path.join(args.out, 'sizes.jsonl')
    done = set()
    if os.path.exists(path):
        for l in open(path, encoding='utf-8'):
            try:
                done.add(json.loads(l)['file'])
            except ValueError:
                pass
    work = [w for w in work if w[1] not in done]
    print('to run', len(work), 'done', len(done), flush=True)
    t0 = time.time()
    lock = threading.Lock()
    with open(path, 'a', encoding='utf-8') as out, cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(run_sizes, args.z3, c, p, args.timeout, args.max_bytes) for c, p in work]
        for i, fu in enumerate(cf.as_completed(futs)):
            r = fu.result()
            with lock:
                out.write(json.dumps(r) + '\n')
                if i % 250 == 0:
                    out.flush()
                    print('%d/%d %.0fs' % (i, len(work), time.time() - t0), flush=True)


def load_sizes(out):
    rows = []
    for l in open(os.path.join(out, 'sizes.jsonl'), encoding='utf-8'):
        try:
            rows.append(json.loads(l))
        except ValueError:
            pass
    return rows


def cmd_report(args):
    rows = load_sizes(args.out)
    ok = [r for r in rows if r.get('sizes', {}).get('base')]
    lines = ['files with a base size: %d (of %d)' % (len(ok), len(rows))]
    stats = {}
    for name in [n for n, _ in FOLLOW] + [n for n, _ in VARIANTS]:
        red, n, tot_b, tot_a, decided, worse = [], 0, 0, 0, 0, 0
        by_corpus = collections.Counter()
        for r in ok:
            b = r['sizes']['base']
            if name not in r['sizes']:
                continue
            a = r['sizes'][name]
            n += 1
            if a is None:
                continue
            if a == 0 and b > 0:
                decided += 1
            tot_b += b
            tot_a += a
            if a < b:
                red.append((b - a) / b)
                by_corpus[r['corpus']] += 1
            elif a > b:
                worse += 1
        stats[name] = {'ran': n, 'reduced': len(red), 'grew': worse, 'decided': decided,
                       'total_ratio': round(tot_a / tot_b, 4) if tot_b else None,
                       'median_reduction': round(statistics.median(red), 4) if red else 0,
                       'p90_reduction': round(sorted(red)[int(0.9 * (len(red) - 1))], 4) if red else 0,
                       'by_corpus': dict(by_corpus.most_common(8))}
    with open(os.path.join(args.out, 'report.json'), 'w') as f:
        json.dump(stats, f, indent=1)
    lines.append('%-20s %6s %7s %5s %7s %8s %8s %8s' % ('follow-up', 'ran', 'reduced', 'grew', 'decided', 'ratio', 'median', 'p90'))
    for k, s in stats.items():
        lines.append('%-20s %6d %7d %5d %7d %8s %8s %8s' % (k, s['ran'], s['reduced'], s['grew'], s['decided'],
                                                         s['total_ratio'], s['median_reduction'], s['p90_reduction']))
    # enablers: per-file gain against the baseline of the same family
    lines.append('')
    lines.append('enabler deltas (files where X;arena-simplify beats the baseline; total size ratio over files with both)')
    lines.append('%-28s %6s %6s %6s %8s' % ('enabler', 'files', 'better', 'worse', 'ratio'))
    for name in [n for n, _ in FOLLOW if n[:3] in ('en:', 'ea:', 'et:')]:
        base_name = 'simp-base' if name.startswith('en:') else 'arena-simplify'
        nb, better, worse, ta, tb = 0, 0, 0, 0, 0
        for r in ok:
            x, y = r['sizes'].get(name), r['sizes'].get(base_name)
            if x is None or y is None:
                continue
            nb += 1
            ta += x
            tb += y
            better += x < y
            worse += x > y
        stats[name]['vs_' + base_name] = {'files': nb, 'better': better, 'worse': worse,
                                          'ratio': round(ta / tb, 4) if tb else None}
        lines.append('%-28s %6d %6d %6d %8s' % (name, nb, better, worse, round(ta / tb, 4) if tb else None))
    with open(os.path.join(args.out, 'report.json'), 'w') as f:
        json.dump(stats, f, indent=1)
    print('\n'.join(lines))


# ---------------------------------------------------------------- attribution

def goal_patterns(text, depth=2, max_bytes=3_000_000):
    if text is None or len(text) > max_bytes:
        return None
    bank = smt.TermBank()
    try:
        roots = smt.load_benchmark(bank, text)
    except (ValueError, RecursionError, KeyError, IndexError, ZeroDivisionError, OverflowError):
        return None
    c = collections.Counter()
    for t in bank.subterms(roots):
        if not bank.args[t] or not smt.interpreted(bank.ops[t]):
            continue
        r = smt.cut(bank, t, depth)
        if r is not None:
            c[r[0].key] += 1
    return c


def benchmark_after(z3, body, tac, timeout):
    out = smt.run_z3(z3, body + '(echo "@@B")(apply %s :print false :print_benchmark true)\n' % tac, timeout=timeout,
                     args=['-T:%d' % timeout])
    if out is None or '@@B' not in out:
        return None
    return out.split('@@B', 1)[1]


def attribute_one(args_tuple):
    z3, path, name, tac, timeout = args_tuple
    text = smt.read_text(path, 2_000_000)
    if text is None:
        return None
    body = smt.strip_to_assertions(text)
    before = goal_patterns(benchmark_after(z3, body, BASE, timeout))
    after = goal_patterns(benchmark_after(z3, body, '(then %s %s)' % (BASE, tac), timeout))
    if before is None or after is None:
        return None
    return path, name, before - after, after - before


def cmd_attribute(args):
    rows = load_sizes(args.out)
    ok = [r for r in rows if r.get('sizes', {}).get('base')]
    tasks = []
    for name, tac in FOLLOW + VARIANTS:
        cands = []
        for r in ok:
            a = r['sizes'].get(name)
            b = r['sizes']['base']
            if a is not None and a < b:
                cands.append(((b - a) / b, r['file']))
        cands.sort(reverse=True)
        for _, f in cands[:args.per_tactic]:
            tasks.append((args.z3, f, name, tac, args.timeout))
    removed = collections.defaultdict(collections.Counter)
    added = collections.defaultdict(collections.Counter)
    files = collections.defaultdict(collections.Counter)
    t0 = time.time()
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        for i, res in enumerate(ex.map(attribute_one_variant, tasks)):
            if res is None:
                continue
            path, name, rem, add = res
            for k, v in rem.items():
                removed[name][k] += v
                files[name][k] += 1
            for k, v in add.items():
                added[name][k] += v
            if i % 50 == 0:
                print('attribute %d/%d %.0fs' % (i, len(tasks), time.time() - t0), flush=True)
    for name in removed:
        with open(os.path.join(args.out, 'removed_%s.jsonl' % name), 'w', encoding='utf-8') as f:
            for k, v in sorted(removed[name].items(), key=lambda kv: (-files[name][kv[0]], -kv[1]))[:400]:
                f.write(json.dumps({'pattern': k, 'occ': v, 'files': files[name][k]}) + '\n')
        with open(os.path.join(args.out, 'added_%s.jsonl' % name), 'w', encoding='utf-8') as f:
            for k, v in added[name].most_common(200):
                f.write(json.dumps({'pattern': k, 'occ': v}) + '\n')


def attribute_one_variant(t):
    z3, path, name, tac, timeout = t
    if name in dict(VARIANTS):
        text = smt.read_text(path, 2_000_000)
        if text is None:
            return None
        body = smt.strip_to_assertions(text)
        before = goal_patterns(benchmark_after(z3, body, BASE, timeout))
        after = goal_patterns(benchmark_after(z3, body, dict(VARIANTS)[name], timeout))
        if before is None or after is None:
            return None
        return path, name, before - after, after - before
    return attribute_one(t)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['sizes', 'attribute', 'report'])
    ap.add_argument('--out', required=True)
    ap.add_argument('--z3')
    ap.add_argument('--files')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--timeout', type=int, default=60)
    ap.add_argument('--max-bytes', type=int, default=2_000_000)
    ap.add_argument('--per-tactic', type=int, default=40)
    args = ap.parse_args()
    {'sizes': cmd_sizes, 'attribute': cmd_attribute, 'report': cmd_report}[args.cmd](args)


if __name__ == '__main__':
    main()
