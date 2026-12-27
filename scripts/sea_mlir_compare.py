#!/usr/bin/env python3
"""Compare sea-mlir's sea-terms rewriter with z3's arena-simplify (and legacy
simplify, for reference) on a directory of SMT-LIB2 files.

Time is each tool's own simplification time, parsing excluded:
  z3       one z3 -in session per rep: the file is parsed, an echo marks the
           end of parsing, then (apply <tactic> :print false) is timed up to a
           second echo.
  sea      sea-terms --rewrite=<policy>, its rewrite-seconds line (a timer
           around runArena: arena import, rewriting and export; a local
           measurement patch of tools/sea-terms/sea-terms.cpp).
Best of --reps. A time above --timeout is a timeout (no node count).

Nodes: z3's num-exprs probe (unique DAG nodes of the goal, leaves included):
of arena/simplify's result goal directly, and of the input file and sea's
--out-smt2 file as parsed by z3 without rewriting. One counter for all.
"""
import argparse
import concurrent.futures as cf
import csv
import os
import re
import select
import subprocess
import tempfile
import time

# Feature configurations (--config): each pairs z3's arena pipeline, a legacy z3 tactic
# and sea-terms flags that enable the same features. Without --config, rewriting only:
# arena-simplify, simplify and sea with solve-eqs and linear equations off.
#   se         solve-eqs with definitions dropped
#   se_lin     + linear equations in canonical form
#   se_lin_la  + lookahead: z3's whole-query lookahead and sea's joint-step lookahead (on by
#              default in sea's Rewriter), plus sea's root elimination with a trial estimate
#   se_lin_la_view  se_lin_la with z3's lookahead costed by whole-query snapshots (round 17)
#   se_keep    solve-eqs with definitions kept as assertions
# sea's lookahead (Rewriter::setLookahead, kDefaultLookahead) is on unless turned off; the
# configurations without z3 lookahead pass --arena-no-lookahead (a sea-terms measurement
# patch) so that both tools run lookahead or neither does.
PIPE = '(using-params arena-pipeline :arena_solve_eqs_drop_defs {drop}{extra})'
NOLA = '--arena-no-lookahead'
LA_SEA = ['--solve-eqs=true', '--rewrite-lin-eqs=true', '--solve-eqs-drop-defs=on',
          '--rewrite-root-elim', '--root-elim-estimate=trial']
CONFIGS = {
    'se': (PIPE.format(drop='true', extra=''), '(then simplify solve-eqs)',
           ['--solve-eqs=true', '--rewrite-lin-eqs=false', '--solve-eqs-drop-defs=on', NOLA]),
    'se_lin': (PIPE.format(drop='true', extra=' :arena_linear true'), '(then simplify solve-eqs)',
               ['--solve-eqs=true', '--rewrite-lin-eqs=true', '--solve-eqs-drop-defs=on', NOLA]),
    'se_lin_la': (PIPE.format(drop='true', extra=' :arena_linear true :arena_query_lookahead true'),
                  '(then simplify solve-eqs)', LA_SEA),
    'se_lin_la_view': (PIPE.format(drop='true', extra=' :arena_linear true :arena_query_lookahead true'
                                   ' :arena_query_lookahead_local false'),
                       '(then simplify solve-eqs)', LA_SEA),
    'se_keep': (PIPE.format(drop='false', extra=''), None,
                ['--solve-eqs=true', '--rewrite-lin-eqs=false', '--solve-eqs-drop-defs=off', NOLA]),
}

CHECK = re.compile(r'\(\s*(check-sat|exit|get-model|get-info[^)]*|set-option\s+:produce-models[^)]*)\s*\)')


class Session:
    def __init__(self, z3):
        self.p = subprocess.Popen([z3, '-in'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, bufsize=0)
        self.buf = b''

    def send(self, text):
        self.p.stdin.write(text.encode())
        self.p.stdin.flush()

    def until(self, marker, deadline):
        m = marker.encode()
        fd = self.p.stdout.fileno()
        while True:
            i = self.buf.find(m)
            if i >= 0:
                out = self.buf[:i]
                self.buf = self.buf[i + len(m):]
                return out.decode(errors='replace')
            left = deadline - time.perf_counter()
            if left <= 0:
                return None
            r, _, _ = select.select([fd], [], [], left)
            if r:
                chunk = os.read(fd, 1 << 20)
                if not chunk:
                    return 'EOF:' + self.buf.decode(errors='replace')
                self.buf += chunk

    def close(self):
        try:
            self.p.kill()
        except OSError:
            pass
        self.p.wait()


def read_script(path):
    with open(path, encoding='utf-8', errors='replace') as f:
        return CHECK.sub('', f.read())


def parse_in(s, text):
    s.send(text + '\n(echo "@@P")\n')
    o = s.until('@@P', time.perf_counter() + 300)
    if o is None or o.startswith('EOF:') or '(error' in o:
        return f'parse: {(o or "timeout")[-300:]}'
    return None


def count_in(s, tactic):
    s.send(f'(apply (then {tactic} (echo "@@N" num-exprs)) :print false)\n(echo "@@E")\n')
    o = s.until('@@E', time.perf_counter() + 300)
    if o is None or o.startswith('EOF:'):
        return None
    m = re.search(r'@@N\s*(\d+)', o)
    return int(m.group(1)) if m else None


def z3_run(z3, text, tactic, limit, count):
    """Returns (seconds | None on timeout | -1 on error, message, nodes)."""
    s = Session(z3)
    try:
        err = parse_in(s, text)
        if err:
            return -1.0, err, None
        t0 = time.perf_counter()
        s.send(f'(apply {tactic} :print false)\n(echo "@@D")\n')
        o = s.until('@@D', t0 + limit + 0.2)
        dt = time.perf_counter() - t0
        if o is None or dt > limit:
            return None, '', None
        if o.startswith('EOF:') or '(error' in o:
            return -1.0, o[-300:], None
        return dt, '', (count_in(s, tactic) if count else None)
    finally:
        s.close()


def z3_count_file(z3, path):
    """DAG nodes of the goal of an SMT-LIB file as parsed by z3 (no rewriting)."""
    s = Session(z3)
    try:
        if parse_in(s, read_script(path)):
            return None
        return count_in(s, 'skip')
    finally:
        s.close()


def sea_run(cmd, limit):
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=limit + 60)
    except subprocess.TimeoutExpired:
        return None, ''
    o = p.stdout.decode(errors='replace')
    if p.returncode != 0:
        return -1.0, o[-300:]
    m = re.search(r'rewrite-seconds: (\S+)', o)
    if not m:
        return -1.0, 'no rewrite-seconds: ' + o[-200:]
    t = float(m.group(1))
    return (None if t > limit else t), o


def run_file(args, path, tmp):
    name = os.path.basename(path)
    base = os.path.join(tmp, name)
    row = {'file': name}
    notes = []
    n = z3_count_file(args.z3, path)
    row['nodes_in'] = '' if n is None else n
    text = read_script(path)
    limit = args.timeout
    for tag, tactic in (('arena', args.arena_tactic), ('arena2', args.arena2_tactic),
                        ('arena2v', args.arena2v_tactic), ('simplify', args.simplify_tactic)):
        if tag not in args.tools or not tactic:
            continue
        best, status, err, nodes = None, 'ok', '', None
        for rep in range(args.reps):
            t, msg, cnt = z3_run(args.z3, text, tactic, limit, rep == 0)
            if t is None:
                status = 'timeout'
                break
            if t < 0:
                status, err = 'error', msg
                break
            if rep == 0:
                nodes = cnt
            best = t if best is None else min(best, t)
        row[f'{tag}_status'] = status
        row[f'{tag}_time'] = f'{best:.5f}' if status == 'ok' else ''
        row[f'{tag}_nodes'] = nodes if status == 'ok' and nodes is not None else ''
        if status == 'error':
            notes.append(f'{tag}: {err}'.replace('\n', ' '))
    for pol in args.sea_policies:
        tag = f'sea_{pol}'
        out = base + f'.{tag}.out.smt2'
        flags = ['--from=smt2', f'--rewrite={pol}'] + args.sea_features + args.sea_flags
        best, status, err = None, 'ok', ''
        for rep in range(args.reps):
            cmd = [args.sea] + flags + ([f'--out-smt2={out}'] if rep == 0 else []) + [path]
            t, o = sea_run(cmd, limit)
            if t is None:
                status = 'timeout'
                break
            if t < 0:
                status, err = 'error', o
                break
            best = t if best is None else min(best, t)
            m = re.search(r'rewrite: policy=\S+ fired=(\d+) nodes-before=(\d+) nodes-after=(\d+)', o)
            if m:
                row[f'{tag}_fired'], row[f'{tag}_own_before'], row[f'{tag}_own_after'] = m.groups()
            m = re.search(r'rewrite\.lookahead: ran=(\d+) admitted=\d+ chosen=(\d+)', o)
            if m:
                row[f'{tag}_la_ran'], row[f'{tag}_la_chosen'] = m.groups()
        row[f'{tag}_status'] = status
        row[f'{tag}_time'] = f'{best:.5f}' if status == 'ok' else ''
        row[f'{tag}_nodes'] = ''
        if status == 'error':
            notes.append(f'{tag}: {err}'.replace('\n', ' '))
        if status == 'ok':
            cnt = z3_count_file(args.z3, out)
            row[f'{tag}_nodes'] = '' if cnt is None else cnt
            if cnt is None:
                notes.append(f'{tag}: count failed')
        if os.path.exists(out) and not args.keep:
            os.remove(out)
    row['note'] = ' | '.join(notes)[:600]
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--z3', required=True)
    ap.add_argument('--sea', required=True)
    ap.add_argument('--inputs', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--timeout', type=float, default=2.0)
    ap.add_argument('--jobs', type=int, default=os.cpu_count())
    ap.add_argument('--reps', type=int, default=2)
    ap.add_argument('--tools', default='arena,simplify',
                    help='comma-separated: arena, arena2 (the column-store port, ARENA2_PLAN.md), '
                         'arena2v (arena2 with --arena2v-extra parameters), simplify')
    ap.add_argument('--arena2v-extra', default=':arena2_theory_rewriters legacy',
                    help='parameters of the arena2v variant, e.g. ":arena2_theory_rewriters legacy"')
    ap.add_argument('--sea-policies', default='dag')
    ap.add_argument('--sea-flags', default='')
    ap.add_argument('--files', default='', help='comma-separated basenames to restrict to')
    ap.add_argument('--keep', action='store_true')
    ap.add_argument('--arena-extra', default='',
                    help='extra arena-pipeline parameters, e.g. ":arena_query_lookahead_max_trials 1024"')
    ap.add_argument('--config', choices=sorted(CONFIGS), help='feature configuration (default: rewriting only)')
    args = ap.parse_args()
    if args.config:
        args.arena_tactic, args.simplify_tactic, args.sea_features = CONFIGS[args.config]
        if args.arena_extra:
            args.arena_tactic = args.arena_tactic.replace('arena-pipeline ', 'arena-pipeline ' + args.arena_extra + ' ', 1)
    else:
        args.arena_tactic, args.simplify_tactic = 'arena-simplify', 'simplify'
        args.sea_features = ['--solve-eqs=false', '--rewrite-lin-eqs=false', NOLA]
    # arena2 runs the same configuration through its own tactics.
    args.arena2_tactic = args.arena_tactic.replace('arena-simplify', 'arena2-simplify').replace(
        'arena-pipeline', 'arena2-pipeline')
    if args.arena2_tactic.startswith('(using-params '):
        args.arena2v_tactic = args.arena2_tactic[:-1] + ' ' + args.arena2v_extra + ')'
    else:
        args.arena2v_tactic = f'(using-params {args.arena2_tactic} {args.arena2v_extra})'
    args.tools = args.tools.split(',')
    args.sea_policies = [p for p in args.sea_policies.split(',') if p]
    args.sea_flags = args.sea_flags.split()
    files = sorted(os.path.join(dp, f) for dp, _, fs in os.walk(args.inputs) for f in fs if f.endswith('.smt2'))
    if args.files:
        keep = set(args.files.split(','))
        files = [f for f in files if os.path.basename(f) in keep]
    files.sort(key=lambda f: -os.path.getsize(f))  # long files first
    tmp = tempfile.mkdtemp(prefix='seacmp')
    rows = []
    t0 = time.time()
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(run_file, args, f, tmp): f for f in files}
        for i, fu in enumerate(cf.as_completed(futs), 1):
            rows.append(fu.result())
            if i % 100 == 0:
                print(f'{i}/{len(files)} {time.time() - t0:.0f}s', flush=True)
    keys = []
    for r in rows:
        for k in r:
            if k not in keys:
                keys.append(k)
    rows.sort(key=lambda r: r['file'])
    with open(args.out, 'w', newline='') as f:
        w = csv.DictWriter(f, keys)
        w.writeheader()
        w.writerows(rows)
    print(f'done {len(rows)} files in {time.time() - t0:.0f}s -> {args.out}')


if __name__ == '__main__':
    main()
