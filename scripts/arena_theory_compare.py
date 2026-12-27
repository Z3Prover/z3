#!/usr/bin/env python3
"""Compare simplify and arena-simplify configurations on the arena theory corpus.

Each (file, configuration) pair runs in a fresh z3 process. The script is the
benchmark without check-sat/exit/get-* commands, followed by:

    (apply (echo "@@I" num-exprs) :print false)          ; input size
    (echo "@@P")
    (apply (then TACTIC (echo "@@N" num-exprs)) :print false)
    (echo "@@E")

The echo tactic writes its label to stdout and the probe value to stderr. Tactic
time is the wall time between the @@P and @@N markers on stdout, so parsing is
excluded. A run that has not printed @@N within --timeout seconds after @@P is
killed and counted as a timeout. Results are appended to a JSONL file and the
script resumes from it.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import subprocess
import threading
import time

PIPE = "(using-params arena-pipeline :arena_solve_eqs_drop_defs true{})"
CONFIGS = {
    "simplify": "simplify",
    "arena": "arena-simplify",
    "arena_se_lin": PIPE.format(" :arena_linear true"),
    "arena_se_lin_la": PIPE.format(" :arena_linear true :arena_query_lookahead true"),
}
# The column-store port (ARENA2_PLAN.md) runs each arena configuration through its own tactics.
CONFIGS.update({"arena2" + name[len("arena"):]: tactic.replace("arena-simplify", "arena2-simplify")
                .replace("arena-pipeline", "arena2-pipeline")
                for name, tactic in list(CONFIGS.items()) if name.startswith("arena")})
# ARENA2_PLAN.md 14: arena2 with the src/ast/rewriter theory rewriters as its rule source.
LEGACY = " :arena2_theory_rewriters legacy"
CONFIGS["arena2L"] = "(using-params arena2-simplify" + LEGACY + ")"
CONFIGS.update({"arena2L" + name[len("arena2"):]: tactic[:-1] + LEGACY + ")"
                for name, tactic in list(CONFIGS.items()) if name.startswith("arena2_se")})
# A/B rounds: "arena2_base" reruns arena2 under the same load as "arena2_variant", which adds the
# settings given by --variant (for example ':arena2_arith_done false'). Give the base arm the
# opposite setting with --base: generated parameter getters scan the local parameter list, so an
# arm with extra settings is slower even where they are irrelevant (a2t11: 0.88x on a QF_BV control).
CONFIGS["arena2_base"] = "(using-params arena2-simplify{})"
CONFIGS["arena2_variant"] = "(using-params arena2-simplify{})"
STRIP = re.compile(rb"\(\s*(check-sat|check-sat-assuming[^)]*\)|exit|get-model|get-value[^)]*\)|get-info[^)]*|"
                   rb"get-unsat-core|get-proof|get-assignment)\s*\)")
PARSE_LIMIT = 120.0
lock = threading.Lock()


def run(z3, path, tactic, timeout, memory):
    body = STRIP.sub(b"", Path(path).read_bytes())
    script = body + (f'\n(apply (echo "@@I" num-exprs) :print false)\n(echo "@@P")\n'
                     f'(apply (then {tactic} (echo "@@N" num-exprs)) :print false)\n(echo "@@E")\n').encode()
    proc = subprocess.Popen([str(z3), "-in", "-smt2", f"-memory:{memory}"], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out, err, marks = bytearray(), bytearray(), {}
    changed = threading.Condition()

    def pump_out():
        while chunk := proc.stdout.read1(1 << 16):
            now = time.perf_counter()
            with changed:
                out.extend(chunk)
                for tag in (b"@@P", b"@@N", b"@@E"):
                    if tag not in marks and tag in out:
                        marks[tag] = now
                changed.notify_all()
        with changed:
            marks[b"EOF"] = time.perf_counter()
            changed.notify_all()

    def pump_err():
        while chunk := proc.stderr.read1(1 << 16):
            err.extend(chunk)

    def feed():
        try:
            proc.stdin.write(script)
            proc.stdin.close()
        except OSError:
            pass

    threads = [threading.Thread(target=f, daemon=True) for f in (pump_out, pump_err, feed)]
    for t in threads:
        t.start()
    status = None
    with changed:
        if not changed.wait_for(lambda: b"@@P" in marks or b"EOF" in marks, PARSE_LIMIT):
            status = "parse-timeout"
        elif b"@@P" not in marks:
            status = "parse-error"
        elif not changed.wait_for(lambda: b"@@N" in marks or b"EOF" in marks,
                                  max(0.0, marks[b"@@P"] + timeout - time.perf_counter())):
            status = "timeout"
    if status in ("parse-timeout", "timeout"):
        proc.kill()
    try:
        proc.wait(timeout=30)
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait()
    for t in threads[:2]:
        t.join(timeout=5)
    text = out.decode("utf-8", "replace")
    tail = text.split("@@P", 1)[-1]
    numbers = [int(x) for x in re.findall(rb"^\s*(\d+)\s*$", bytes(err), re.M)]
    row = {"nodes_in": numbers[0] if numbers else None}
    if status is None:
        if b"@@N" in marks and marks[b"@@N"] - marks[b"@@P"] > timeout:
            status = "timeout"
        elif b"@@N" in marks and "(error" not in tail.split("@@N", 1)[0]:
            status = "ok"
            row["seconds"] = round(marks[b"@@N"] - marks[b"@@P"], 5)
            row["nodes_out"] = numbers[1] if len(numbers) > 1 else None
        elif b"@@E" in marks and "(error" not in tail:
            # The tactic decided the goal (true or false): `then` skips the size probe.
            if marks[b"@@E"] - marks[b"@@P"] > timeout:
                status = "timeout"
            else:
                status = "ok"
                row["decided"] = True
                row["seconds"] = round(marks[b"@@E"] - marks[b"@@P"], 5)
                row["nodes_out"] = 1
        elif "(error" in tail:
            status = "error"
        else:
            status = "crash"
    if status in ("error", "crash", "parse-error"):
        row["message"] = (tail.strip() or text.strip() or err.decode("utf-8", "replace").strip())[-400:]
        row["exit"] = proc.returncode
    row["status"] = status
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", type=Path, default=Path(r"C:\smtlib-benchmarks\arena-theory-corpus.json"))
    ap.add_argument("--z3", type=Path, default=Path(r"C:\smtlib-benchmarks\tools\z3-d88db39a9.exe"))
    ap.add_argument("--out", type=Path, required=True, help="results JSONL (appended, resumable)")
    ap.add_argument("--configs", nargs="*", default=list(CONFIGS), choices=list(CONFIGS))
    ap.add_argument("--logics", nargs="*", help="restrict to these logics")
    ap.add_argument("--timeout", type=float, default=2.0)
    ap.add_argument("--memory", type=int, default=1024, help="MB per z3 process")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--variant", default="", help="settings appended to arena2-simplify for config arena2_variant")
    ap.add_argument("--base", default="", help="settings appended to arena2-simplify for config arena2_base")
    args = ap.parse_args()
    CONFIGS["arena2_variant"] = CONFIGS["arena2_variant"].format(" " + args.variant if args.variant else "")
    CONFIGS["arena2_base"] = CONFIGS["arena2_base"].format(" " + args.base if args.base else "")
    files = json.loads(args.manifest.read_text(encoding="utf-8"))["files"]
    if args.logics:
        files = [f for f in files if f["logic"] in args.logics]
    done = set()
    if args.out.exists():
        for line in args.out.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            done.add((r["file"], r["config"]))
    jobs = [(f, c) for f in files for c in args.configs if (f["file"], c) not in done]
    print(f"{len(jobs)} runs to do, {len(done)} already recorded", flush=True)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    started, finished = time.time(), 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool, args.out.open("a", encoding="utf-8") as sink:
        futures = {pool.submit(run, args.z3, f["file"], CONFIGS[c], args.timeout, args.memory): (f, c)
                   for f, c in jobs}
        for future in as_completed(futures):
            f, c = futures[future]
            row = future.result()
            row.update(file=f["file"], config=c, logic=f["logic"], group=f["group"], family=f["family"])
            with lock:
                sink.write(json.dumps(row, sort_keys=True) + "\n")
                sink.flush()
            finished += 1
            if finished % 500 == 0 or finished == len(jobs):
                print(f"{time.strftime('%H:%M:%S')} {finished}/{len(jobs)} runs, "
                      f"{time.time() - started:.0f}s", flush=True)


if __name__ == "__main__":
    main()
