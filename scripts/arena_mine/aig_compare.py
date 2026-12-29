"""Compare the AIG simplifiers aig, aig-arena and aig-arena2 (ARENA_NEXT.md).

blast: run an approximation of the QF_BV preamble plus bit-blasting and the post-blast
       simplify/solve-eqs on each file and save the Boolean goal the AIG step would see.
aig:   run each engine on each saved goal in its own process: wall time of the step,
       size (num-exprs) before and after, and the solver result of the reduced goal
       under a short SAT budget (to catch disagreements).
solve: end-to-end check-sat with tactic.qfbv.aig_engine=0/1/2 (the QF_BV default
       tactic); -v:10 reports give the AIG step's input/output sizes and time.
report: tables and plots.

    python aig_compare.py blast --files files.tsv --out C:\\tmp\\aig --z3 z3.exe
    python aig_compare.py aig   --out C:\\tmp\\aig --z3 z3.exe
    python aig_compare.py solve --files files.tsv --out C:\\tmp\\aig --z3 z3.exe
    python aig_compare.py report --out C:\\tmp\\aig
"""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402

PREFIX = ('(using-params (then (using-params simplify :flat_and_or false) (using-params propagate-values :flat_and_or false) '
          '(using-params solve-eqs :solve_eqs.max_occs 2) elim-uncnstr bv-divrem-bounds reduce-bv-size '
          '(using-params simplify :som true :pull_cheap_ite true :local_ctx true :local_ctx_limit 10000000 :flat true :hoist_mul false :flat_and_or false) '
          '(using-params simplify :hoist_mul true :som false :flat_and_or false) bv-canonical-sums max-bv-sharing ackermannize_bv '
          'bit-blast (using-params (then simplify solve-eqs) :local_ctx true :flat false :flat_and_or false)) '
          ':elim_and true :push_ite_bv true :blast_distinct true)')
ENGINES = [('aig', 'aig'), ('aig-arena', 'aig-arena'), ('aig-arena2', 'aig-arena2')]


def fid(p):
    return hashlib.sha1(p.lower().encode()).hexdigest()[:16]


def read_list(path, corpora):
    out = []
    for l in open(path, encoding='utf-8'):
        c, _, p = l.rstrip('\n').partition('\t')
        if p and (not corpora or c in corpora):
            out.append((c, p))
    return out


def timed_run(z3, script, timeout, args=()):
    """(stdout, stderr, seconds between @@S and @@E markers or None)."""
    p = subprocess.Popen([z3, '-in', '-smt2', '-T:%d' % timeout] + list(args), stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    killer = threading.Timer(timeout + 15, p.kill)
    killer.start()
    err_chunks = []
    t_err = threading.Thread(target=lambda: err_chunks.append(p.stderr.read()), daemon=True)
    t_err.start()

    def feed():
        try:
            p.stdin.write(script.encode('utf-8', 'replace'))
            p.stdin.close()
        except OSError:
            pass
    threading.Thread(target=feed, daemon=True).start()
    out, t0, secs = [], None, None
    for line in iter(p.stdout.readline, b''):
        s = line.strip()
        if s == b'@@S':
            t0 = time.perf_counter()
        elif s == b'@@E' and t0 is not None:
            secs = time.perf_counter() - t0
        else:
            out.append(line)
    p.wait()
    killer.cancel()
    t_err.join(5)
    return b''.join(out).decode('utf-8', 'replace'), b''.join(err_chunks).decode('utf-8', 'replace'), secs


def blast_one(z3, c, path, out_dir, timeout, max_bytes):
    text = smt.read_text(path, max_bytes)
    rec = {'file': path, 'corpus': c, 'id': fid(path)}
    if text is None:
        rec['status'] = 'too-big'
        return rec
    body = smt.strip_to_assertions(text)
    script = body + '(echo "@@S")(apply %s :print false :print_benchmark true)(echo "@@E")\n' % PREFIX
    out, err, secs = timed_run(z3, script, timeout)
    if secs is None or '(check-sat)' not in out:
        rec['status'] = 'error' if secs is not None else 'timeout'
        rec['msg'] = (out + err)[:200]
        return rec
    dest = os.path.join(out_dir, 'blast', rec['id'] + '.smt2')
    with open(dest, 'w', encoding='utf-8') as f:
        f.write(out)
    rec.update(status='ok', seconds=round(secs, 3), bytes=len(out))
    return rec


def aig_one(z3, rec, eng, tac, out_dir, timeout, sat_timeout):
    path = os.path.join(out_dir, 'blast', rec['id'] + '.smt2')
    body = open(path, encoding='utf-8').read().replace('(check-sat)', '')
    script = (body + '(apply (echo "" num-exprs) :print false)\n(echo "@@S")(apply (then %s (echo "" num-exprs)) :print false)(echo "@@E")\n'
              '(check-sat-using (then %s (try-for sat %d)))\n' % (tac, tac, sat_timeout * 1000))
    out, err, secs = timed_run(z3, script, timeout)
    nums = [float(x) for x in re.findall(r'^\s*([0-9.e+]+)\s*$', err, re.M)]
    res = re.findall(r'^(sat|unsat|unknown)\s*$', out, re.M)
    r = {'id': rec['id'], 'engine': eng, 'seconds': None if secs is None else round(secs, 4),
         'before': int(nums[0]) if nums else None, 'after': int(nums[1]) if len(nums) > 1 else None,
         'result': res[-1] if res else None}
    if secs is None:
        r['status'] = 'timeout'
    elif r['after'] is None:
        r['status'] = 'decided' if '(error' not in out else 'error'
    else:
        r['status'] = 'ok'
    return r


REPORT = re.compile(r'^\((aig|aig-arena|aig-arena2|solve-eqs|bit-blaster|simplifier|sat)\s.*?:num-exprs (\d+).*?:time ([0-9.]+)', re.M)


def solve_one(z3, c, path, engine, timeout):
    t0 = time.perf_counter()
    try:
        p = subprocess.run([z3, '-v:10', 'tactic.qfbv.aig_engine=%d' % engine, '-T:%d' % timeout, path],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout + 15)
        out, err = p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace')
    except subprocess.TimeoutExpired:
        out, err = '', ''
    secs = time.perf_counter() - t0
    res = re.findall(r'^(sat|unsat|unknown|timeout)\s*$', out, re.M)
    reps = REPORT.findall(err)
    aig = [(n, int(e), float(t)) for n, e, t in reps if n.startswith('aig')]
    before = None
    for i, (n, e, t) in enumerate(reps):
        if n.startswith('aig') and i > 0:
            before = int(reps[i - 1][1])
            break
    return {'file': path, 'corpus': c, 'engine': engine, 'seconds': round(secs, 3),
            'result': res[0] if res else None, 'aig_before': before,
            'aig_after': aig[0][1] if aig else None, 'aig_time': aig[0][2] if aig else None}


def run_pool(fn, items, jobs, path, label):
    t0 = time.time()
    lock = threading.Lock()
    with open(path, 'a', encoding='utf-8') as out, cf.ThreadPoolExecutor(jobs) as ex:
        futs = [ex.submit(fn, *it) for it in items]
        for i, fu in enumerate(cf.as_completed(futs)):
            try:
                r = fu.result()
            except Exception as e:  # keep going
                r = {'status': 'crash', 'msg': repr(e)[:200]}
            with lock:
                out.write(json.dumps(r) + '\n')
                if i % 50 == 0:
                    out.flush()
                    print('%s %d/%d %.0fs' % (label, i, len(items), time.time() - t0), flush=True)


def load(path):
    if not os.path.exists(path):
        return []
    return [json.loads(l) for l in open(path, encoding='utf-8') if l.strip()]


def gm(xs):
    xs = [x for x in xs if x and x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else None


def cmd_report(args):
    blast = {r['id']: r for r in load(os.path.join(args.out, 'blast.jsonl')) if r.get('status') == 'ok'}
    aig = load(os.path.join(args.out, 'aig.jsonl'))
    by = collections.defaultdict(dict)
    for r in aig:
        if 'engine' in r:
            by[r['id']][r['engine']] = r
    lines = ['## AIG step on saved post-blast goals', '',
             'files with a post-blast goal: %d; with all three engines run: %d' % (len(blast), sum(len(v) == 3 for v in by.values())), '']
    lines.append('| engine | ok | timeout | decided | sum time (s) | gm time (s) | sum before | sum after | after/before | gm after/before |')
    lines.append('|---|---|---|---|---|---|---|---|---|---|')
    complete = [i for i, v in by.items() if all(v.get(e, {}).get('status') == 'ok' for e, _ in ENGINES)]
    for e, _ in ENGINES:
        rs = [v[e] for v in by.values() if e in v]
        ok = [r for r in rs if r['status'] == 'ok']
        cm = [by[i][e] for i in complete]
        sb = sum(r['before'] for r in cm)
        sa = sum(r['after'] for r in cm)
        lines.append('| %s | %d | %d | %d | %.2f | %.4f | %d | %d | %.3f | %.3f |' % (
            e, len(ok), sum(r['status'] == 'timeout' for r in rs), sum(r['status'] == 'decided' for r in rs),
            sum(r['seconds'] for r in cm), gm([r['seconds'] for r in cm]) or 0, sb, sa, sa / sb if sb else 0,
            gm([r['after'] / r['before'] for r in cm if r['before']]) or 0))
    lines.append('')
    lines.append('Totals over the %d goals where every engine finished.' % len(complete))
    dis = []
    for i, v in by.items():
        rs = {e: v[e].get('result') for e in v if v[e].get('result') in ('sat', 'unsat')}
        if len(set(rs.values())) > 1:
            dis.append((i, rs))
    lines.append('')
    lines.append('result disagreements (sat vs unsat) after the step: %d' % len(dis))
    for i, rs in dis[:10]:
        lines.append('- %s %s %s' % (i, blast.get(i, {}).get('file'), rs))
    solve = load(os.path.join(args.out, 'solve.jsonl'))
    if solve:
        sb = collections.defaultdict(dict)
        for r in solve:
            sb[r['file']][r['engine']] = r
        lines += ['', '## End-to-end QF_BV check-sat with tactic.qfbv.aig_engine', '']
        lines.append('| engine | solved | timeouts | sum time (s) | gm time (s) | aig steps | sum aig time (s) | sum aig before | sum aig after |')
        lines.append('|---|---|---|---|---|---|---|---|---|')
        allf = [f for f, v in sb.items() if len(v) == 3]
        for e in (0, 1, 2):
            rs = [sb[f][e] for f in allf]
            solved = [r for r in rs if r['result'] in ('sat', 'unsat')]
            steps = [r for r in rs if r['aig_after'] is not None and r['aig_before'] is not None]
            lines.append('| %s | %d | %d | %.1f | %.3f | %d | %.2f | %d | %d |' % (
                ENGINES[e][0], len(solved), len(rs) - len(solved), sum(r['seconds'] for r in rs), gm([r['seconds'] for r in rs]) or 0,
                len(steps), sum(r['aig_time'] for r in steps), sum(r['aig_before'] for r in steps), sum(r['aig_after'] for r in steps)))
        dis = [f for f in allf if len({sb[f][e]['result'] for e in (0, 1, 2)} & {'sat', 'unsat'}) > 1]
        lines.append('')
        lines.append('files: %d; sat/unsat disagreements: %d' % (len(allf), len(dis)))
        for f in dis[:10]:
            lines.append('- %s %s' % (f, {e: sb[f][e]['result'] for e in (0, 1, 2)}))
    text = '\n'.join(lines)
    open(os.path.join(args.out, 'report.md'), 'w', encoding='utf-8').write(text)
    print(text)
    plot(args.out, by, complete)


def plot(out, by, complete):
    try:
        import matplotlib
        matplotlib.use('Agg')
        import matplotlib.pyplot as plt
    except ImportError:
        return
    fig, axs = plt.subplots(1, 2, figsize=(12, 5))
    base = [by[i]['aig'] for i in complete]
    for e, mk in (('aig-arena', 'o'), ('aig-arena2', 'x')):
        xs = [by[i]['aig']['seconds'] for i in complete]
        ys = [by[i][e]['seconds'] for i in complete]
        axs[0].scatter(xs, ys, s=8, marker=mk, label=e, alpha=0.6)
        rx = [by[i]['aig']['after'] / by[i]['aig']['before'] for i in complete if by[i]['aig']['before']]
        ry = [by[i][e]['after'] / by[i][e]['before'] for i in complete if by[i][e]['before']]
        axs[1].scatter(rx, ry, s=8, marker=mk, label=e, alpha=0.6)
    lo = 1e-4
    axs[0].plot([lo, 100], [lo, 100], 'k--', lw=0.8)
    axs[0].set_xscale('log')
    axs[0].set_yscale('log')
    axs[0].set_xlabel('aig step time (s)')
    axs[0].set_ylabel('variant step time (s)')
    axs[0].set_title('AIG step time (%d goals)' % len(base))
    axs[0].legend()
    axs[1].plot([0, 1.5], [0, 1.5], 'k--', lw=0.8)
    axs[1].set_xlabel('aig: after/before num-exprs')
    axs[1].set_ylabel('variant: after/before num-exprs')
    axs[1].set_title('AIG reduction (lower is smaller)')
    axs[1].legend()
    fig.tight_layout()
    fig.savefig(os.path.join(out, 'aig_compare.png'), dpi=110)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['blast', 'aig', 'solve', 'report'])
    ap.add_argument('--out', required=True)
    ap.add_argument('--z3')
    ap.add_argument('--files')
    ap.add_argument('--corpora', default='QF_BV_small,theory-QF_BV')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--timeout', type=int, default=120)
    ap.add_argument('--sat-timeout', type=int, default=10)
    ap.add_argument('--max-bytes', type=int, default=1_000_000)
    ap.add_argument('--max-blast-bytes', type=int, default=40_000_000)
    ap.add_argument('--engines', default='aig,aig-arena,aig-arena2')
    ap.add_argument('--sample', type=int, default=0, help='aig/solve: deterministic sample of this many goals/files (0: all)')
    args = ap.parse_args()
    os.makedirs(os.path.join(args.out, 'blast'), exist_ok=True)
    corpora = set(args.corpora.split(',')) if args.corpora else None
    if args.cmd == 'blast':
        done = {r['file'] for r in load(os.path.join(args.out, 'blast.jsonl'))}
        items = [(args.z3, c, p, args.out, args.timeout, args.max_bytes) for c, p in read_list(args.files, corpora) if p not in done]
        run_pool(blast_one, items, args.jobs, os.path.join(args.out, 'blast.jsonl'), 'blast')
    elif args.cmd == 'aig':
        blast = [r for r in load(os.path.join(args.out, 'blast.jsonl')) if r.get('status') == 'ok' and r['bytes'] <= args.max_blast_bytes]
        if args.sample:
            blast = sorted(blast, key=lambda r: r['id'])[:args.sample]
        done = {(r['id'], r['engine']) for r in load(os.path.join(args.out, 'aig.jsonl')) if 'engine' in r}
        engines = [e for e in ENGINES if e[0] in args.engines.split(',')]
        items = [(args.z3, r, e, t, args.out, args.timeout, args.sat_timeout) for r in blast for e, t in engines if (r['id'], e) not in done]
        run_pool(aig_one, items, args.jobs, os.path.join(args.out, 'aig.jsonl'), 'aig')
    elif args.cmd == 'solve':
        files = read_list(args.files, corpora)
        if args.sample:
            files = sorted(files, key=lambda cp: fid(cp[1]))[:args.sample]
        done = {(r['file'], r['engine']) for r in load(os.path.join(args.out, 'solve.jsonl'))}
        items = [(args.z3, c, p, e, args.timeout) for c, p in files for e in (0, 1, 2) if (p, e) not in done]
        run_pool(solve_one, items, args.jobs, os.path.join(args.out, 'solve.jsonl'), 'solve')
    else:
        cmd_report(args)


if __name__ == '__main__':
    main()
