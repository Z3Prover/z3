"""Run tactics on a corpus and cache the resulting goals (ARENA_NEXT.md).

For each input file, one z3 process reads the declarations/assertions and runs every
tactic in turn with (apply T :print false :print_benchmark true); echo markers give
per-tactic wall times. Outputs go to <out>/goals/<id>.<tag>.smt2 and a summary row per
file to <out>/runs.jsonl (status, seconds and bytes per tactic).

    python dump.py --out C:\\tmp\\mine --z3 build\\z3.exe --jobs 6 \\
        --corpus bv=C:\\bench\\inputs\\QF_BV_small --corpus issues=C:\\bench\\inputs\\issues:4000 \\
        --tactic skip=skip --tactic simp=simplify --tactic arena=arena-simplify
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402


def sample(files, n, salt):
    if n is None or len(files) <= n:
        return files
    return sorted(files, key=lambda f: hashlib.sha1((salt + f).encode()).hexdigest())[:n]


def file_id(path):
    return hashlib.sha1(path.lower().encode()).hexdigest()[:16]


def run_one(z3, path, tactics, timeout, max_bytes, goals_dir, keep):
    text = smt.read_text(path, max_bytes)
    rec = {'file': path, 'id': file_id(path), 'bytes': os.path.getsize(path), 'tactics': {}}
    if text is None:
        rec['status'] = 'too-big'
        return rec
    body = smt.strip_to_assertions(text)
    script = [body]
    for tag, tac in tactics:
        script.append('(echo "@@T %s")\n(apply %s :print false :print_benchmark true)\n' % (tag, tac))
    script.append('(echo "@@END")\n')
    data = ''.join(script).encode('utf-8', 'replace')
    p = subprocess.Popen([z3, '-in', '-smt2', 'pp.flat_assoc=false', '-T:%d' % timeout], stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    killer = threading.Timer(timeout + 10, p.kill)
    killer.start()
    try:
        def feed():
            try:
                p.stdin.write(data)
                p.stdin.close()
            except OSError:
                pass
        threading.Thread(target=feed, daemon=True).start()
        cur, t0, buf = None, None, []
        pre = []

        def close(now):
            if cur is None:
                return
            out = b''.join(buf).decode('utf-8', 'replace')
            ok = '(check-sat)' in out and '(error' not in out
            r = {'status': 'ok' if ok else 'error', 'time': round(now - t0, 4), 'out_bytes': len(out)}
            if not ok:
                r['msg'] = out[:300]
            elif keep:
                with open(os.path.join(goals_dir, '%s.%s.smt2' % (rec['id'], cur)), 'w', encoding='utf-8') as f:
                    f.write(out)
            rec['tactics'][cur] = r

        for line in iter(p.stdout.readline, b''):
            now = time.perf_counter()
            s = line.strip()
            if s.startswith(b'@@T ') or s == b'@@END':
                close(now)
                if s == b'@@END':
                    cur = None
                    break
                cur, t0, buf = s[4:].decode(), now, []
                continue
            if cur is None:
                pre.append(line)
            else:
                buf.append(line)
        else:
            close(time.perf_counter())
            if cur is not None:
                rec['tactics'][cur]['status'] = 'timeout'
        p.wait()
        errs = b''.join(pre).decode('utf-8', 'replace')
        rec['status'] = 'ok' if all(r['status'] == 'ok' for r in rec['tactics'].values()) and len(rec['tactics']) == len(tactics) else 'partial'
        if '(error' in errs:
            rec['input_errors'] = errs[:300]
    finally:
        killer.cancel()
        if p.poll() is None:
            p.kill()
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--z3', required=True)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=int, default=30)
    ap.add_argument('--max-bytes', type=int, default=2_000_000)
    ap.add_argument('--corpus', action='append', default=[], help='name=root[;root...][:N]')
    ap.add_argument('--files', help='file with one input path per line (corpus name "list")')
    ap.add_argument('--tactic', action='append', default=[], help='tag=tactic expression')
    ap.add_argument('--no-goals', action='store_true', help='record sizes/times only')
    args = ap.parse_args()
    tactics = [tuple(t.split('=', 1)) for t in args.tactic]
    goals = os.path.join(args.out, 'goals')
    os.makedirs(goals, exist_ok=True)
    work = []
    for c in args.corpus:
        name, spec = c.split('=', 1)
        n = None
        if spec.rsplit(':', 1)[-1].isdigit() and spec.count(':') >= 2:
            spec, n = spec.rsplit(':', 1)
            n = int(n)
        files = smt.list_files(spec.split(';'))
        files = sample(files, n, name)
        work += [(name, f) for f in files]
        print('%s: %d files' % (name, len(files)), flush=True)
    if args.files:
        for l in open(args.files, encoding='utf-8'):
            l = l.rstrip('\n')
            if l:
                c, _, p = l.partition('\t')
                work.append((c, p) if p else ('list', c))
    done = set()
    runs = os.path.join(args.out, 'runs.jsonl')
    if os.path.exists(runs):
        for l in open(runs, encoding='utf-8'):
            try:
                done.add(json.loads(l)['file'])
            except Exception:
                pass
    work = [w for w in work if w[1] not in done]
    print('to run: %d (done %d)' % (len(work), len(done)), flush=True)
    lock = threading.Lock()
    t0 = time.time()
    with open(runs, 'a', encoding='utf-8') as out, cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(run_one, args.z3, f, tactics, args.timeout, args.max_bytes, goals, not args.no_goals): (c, f) for c, f in work}
        for i, fu in enumerate(cf.as_completed(futs)):
            c, f = futs[fu]
            try:
                rec = fu.result()
            except Exception as e:  # keep going
                rec = {'file': f, 'status': 'crash', 'msg': repr(e)[:300], 'tactics': {}}
            rec['corpus'] = c
            with lock:
                out.write(json.dumps(rec) + '\n')
                if i % 200 == 0:
                    out.flush()
                    print('%d/%d %.0fs' % (i, len(work), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
