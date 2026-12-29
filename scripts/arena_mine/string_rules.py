"""Measure rewrite-rule effects: num-exprs after arena-simplify / arena-pipeline and
check-sat with the pipeline in front of smt, for a baseline and a candidate configuration.
A configuration is a binary (--binary tag=path) plus optional arena tactic parameters
(--params tag=":arena_aig_rules false"); two tags may share a binary."""
import argparse, json, os, re, subprocess, sys, time, collections
import concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt

def pipe(params=''):
    return '(using-params arena-pipeline :arena_solve_eqs_drop_defs true%s)' % (' ' + params if params else '')


def size_tactics(params=''):
    simp = '(using-params arena-simplify %s)' % params if params else 'arena-simplify'
    return {'arena': simp, 'pipe': pipe(params)}


SIZE_TACTICS = size_tactics()


def num_exprs(z3, body, tac, timeout):
    try:
        q = subprocess.run([z3, '-in', '-smt2', '-T:%d' % timeout],
                           input=(body + '\n(check-sat-using (then %s (echo "" num-exprs) fail))\n' % tac).encode(),
                           capture_output=True, timeout=timeout + 15)
    except subprocess.TimeoutExpired:
        return None
    m = re.findall(r'^\s*(\d+)\s*$', q.stderr.decode(errors='replace'), re.M)
    if m:
        return int(m[-1])
    return 0 if re.search(r'^(sat|unsat)\s*$', q.stdout.decode(errors='replace'), re.M) else None


def solve(z3, body, timeout, params=''):
    t0 = time.time()
    try:
        q = subprocess.run([z3, '-in', '-smt2', '-T:%d' % timeout],
                           input=(body + '\n(check-sat-using (then %s smt))\n' % pipe(params)).encode(),
                           capture_output=True, timeout=timeout + 15)
        out = q.stdout.decode(errors='replace')
    except subprocess.TimeoutExpired:
        out = 'timeout'
    m = re.search(r'^(sat|unsat|unknown)\s*$', out, re.M)
    return (m.group(1) if m else 'error'), time.time() - t0


def one(args):
    path, corpus, binaries, size_timeout, solve_timeout = args
    text = smt.read_text(path, 2_000_000)
    if text is None:
        return None
    body = smt.strip_to_assertions(text)
    rec = {'file': path, 'corpus': corpus}
    for tag, z3, params in binaries:
        for name, tac in size_tactics(params).items():
            rec['%s_%s' % (tag, name)] = num_exprs(z3, body, tac, size_timeout)
        rec['%s_solve' % tag], rec['%s_time' % tag] = solve(z3, body, solve_timeout, params)
    return rec


def report(rows, tags):
    a, b = tags
    lines = []
    for name in SIZE_TACTICS:
        agg = collections.defaultdict(lambda: [0, 0, 0, 0, 0])
        for r in rows:
            x, y = r.get('%s_%s' % (a, name)), r.get('%s_%s' % (b, name))
            if x is None or y is None:
                continue
            for k in (r['corpus'], 'ALL'):
                g = agg[k]
                g[0] += 1; g[1] += x; g[2] += y; g[3] += y < x; g[4] += y > x
        lines.append('### num-exprs after %s (%s vs %s)\n' % (name, a, b))
        lines.append('| corpus | files | %s | %s | ratio | smaller | larger |' % (a, b))
        lines.append('|---|---|---|---|---|---|---|')
        for k, g in sorted(agg.items(), key=lambda t: (t[0] != 'ALL', t[0])):
            lines.append('| %s | %d | %d | %d | %.4f | %d | %d |' % (k, g[0], g[1], g[2], g[2] / max(g[1], 1), g[3], g[4]))
        lines.append('')
    agg = collections.defaultdict(lambda: collections.Counter())
    for r in rows:
        for k in (r['corpus'], 'ALL'):
            c = agg[k]
            c['files'] += 1
            for t in tags:
                s = r.get('%s_solve' % t)
                c['%s_solved' % t] += s in ('sat', 'unsat')
                c['%s_time' % t] += r.get('%s_time' % t) or 0
            sa, sb = r.get('%s_solve' % a), r.get('%s_solve' % b)
            if {sa, sb} == {'sat', 'unsat'}:
                c['disagree'] += 1
            c['gained'] += sa not in ('sat', 'unsat') and sb in ('sat', 'unsat')
            c['lost'] += sa in ('sat', 'unsat') and sb not in ('sat', 'unsat')
    lines.append('### check-sat with (then arena-pipeline smt)\n')
    lines.append('| corpus | files | %s solved | %s solved | gained | lost | %s time (s) | %s time (s) | sat/unsat disagreements |' % (a, b, a, b))
    lines.append('|---|---|---|---|---|---|---|---|---|')
    for k, c in sorted(agg.items(), key=lambda t: (t[0] != 'ALL', t[0])):
        lines.append('| %s | %d | %d | %d | %d | %d | %.1f | %.1f | %d |' % (
            k, c['files'], c['%s_solved' % a], c['%s_solved' % b], c['gained'], c['lost'],
            c['%s_time' % a], c['%s_time' % b], c['disagree']))
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--files', required=True, help='corpus<TAB>path lines')
    ap.add_argument('--corpus-regex', default='S|nologic|ALL$')
    ap.add_argument('--binary', action='append', required=True, help='tag=path (two)')
    ap.add_argument('--out', required=True)
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--size-timeout', type=int, default=30)
    ap.add_argument('--solve-timeout', type=int, default=10)
    ap.add_argument('--params', action='append', default=[], help='tag=":param value ..." for that tag')
    ap.add_argument('--report-only', action='store_true')
    args = ap.parse_args()
    params = dict(p.split('=', 1) for p in args.params)
    binaries = [tuple(b.split('=', 1)) for b in args.binary]
    binaries = [(t, z3, params.get(t, '')) for t, z3 in binaries]
    tags = [t for t, _, _ in binaries]
    out = os.path.join(args.out, 'runs.jsonl')
    os.makedirs(args.out, exist_ok=True)
    if not args.report_only:
        pat = re.compile(args.corpus_regex)
        tasks = []
        for line in open(args.files, encoding='utf-8'):
            corpus, path = line.rstrip('\n').split('\t', 1)
            if pat.search(corpus):
                tasks.append((path, corpus, binaries, args.size_timeout, args.solve_timeout))
        t0 = time.time()
        with open(out, 'w') as f, cf.ThreadPoolExecutor(args.jobs) as ex:
            for i, rec in enumerate(ex.map(one, tasks)):
                if rec:
                    f.write(json.dumps(rec) + '\n')
                if i % 200 == 0:
                    print('%d/%d %.0fs' % (i, len(tasks), time.time() - t0), flush=True)
    rows = [json.loads(l) for l in open(out)]
    text = report(rows, tags)
    open(os.path.join(args.out, 'report.md'), 'w').write(text + '\n')
    print(text)


if __name__ == '__main__':
    main()
