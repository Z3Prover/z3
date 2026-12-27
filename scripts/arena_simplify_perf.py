"""Compare simplify and arena-simplify tactics on a benchmark directory.

Each benchmark's (check-sat) is replaced by (check-sat-using <tactic>), output
commands after it are dropped, and the script is piped to `z3 -in -T:<t>`.
A parse-only configuration measures the shared parsing/startup baseline.
"""
import argparse, csv, os, random, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

CONFIGS = {"parse": None, "simplify": "simplify", "arena": "arena-simplify"}
CHECK = re.compile(rb"\(\s*check-sat\s*\)")


def script(path, tactic):
    data = open(path, "rb").read()
    match = CHECK.search(data)
    head = data[:match.start()] if match else data
    tail = b"" if tactic is None else b"(check-sat-using " + tactic.encode() + b")\n"
    return head + b"\n" + tail + b"(exit)\n"


def run(z3, timeout, job):
    path, config = job
    payload = script(path, CONFIGS[config])
    start = time.perf_counter()
    try:
        p = subprocess.run([z3, "-in", f"-T:{timeout}"], input=payload,
                           capture_output=True, timeout=timeout + 3)
        elapsed = time.perf_counter() - start
        out = p.stdout.decode(errors="replace").split()
        words = [w for w in out if w in ("sat", "unsat", "unknown", "timeout")]
        status = words[-1] if words else ("ok" if config == "parse" and p.returncode == 0 else "error")
        if p.returncode != 0 and status not in ("timeout",):
            status = "error" if status not in ("sat", "unsat", "unknown") else status
    except subprocess.TimeoutExpired:
        elapsed, status = time.perf_counter() - start, "killed"
    return path, config, elapsed, status


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--z3", required=True)
    ap.add_argument("--inputs", required=True)
    ap.add_argument("--timeout", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    files = sorted(os.path.join(r, f) for r, _, fs in os.walk(args.inputs) for f in fs if f.endswith(".smt2"))
    jobs = [(f, c) for f in files for c in CONFIGS]
    random.Random(0).shuffle(jobs)
    start = time.perf_counter()
    rows = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for i, row in enumerate(pool.map(lambda j: run(args.z3, args.timeout, j), jobs), 1):
            rows.append(row)
            if i % 500 == 0:
                print(f"{i}/{len(jobs)} {time.perf_counter() - start:.1f}s", flush=True)
    with open(args.out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["file", "config", "seconds", "status"])
        for path, config, elapsed, status in sorted(rows):
            w.writerow([os.path.relpath(path, args.inputs), config, f"{elapsed:.4f}", status])
    print(f"done {len(rows)} runs in {time.perf_counter() - start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
