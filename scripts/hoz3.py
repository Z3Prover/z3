#!/usr/bin/env python3
"""Compare Vampire and checkout Z3 on non-modal TPTP higher-order problems (Linux/WSL)."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import hashlib
from html import escape
import os
from pathlib import Path
import re
import shutil
import signal
import sqlite3
import subprocess
import time


PROVED = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
SOLVED = PROVED | {"Satisfiable", "CounterSatisfiable"}
HISTORY_HEADER = "| Run | Z3 solved | Vampire solved | Fast Vampire proofs missed by Z3 | Suite size |"
FOCUSED_HEADER = "| Focused suite | Baseline Z3 | Patched Z3 | Suite size |"
STATUS = re.compile(r"^%\s*SZS status\s+(BUG[^\r\n]*|\w+)", re.M)
INCLUDE = re.compile(r"\binclude\s*\(\s*'([^']+)'")
COMMENTS = re.compile(r"'(?:\\.|[^'\\])*'|\"(?:\\.|[^\"\\])*\"|%[^\n]*|/\*.*?\*/", re.S)
MODAL_HEADER = re.compile(
    r"^%\s*(?:(?:Domain|Problem|Comments|Names)\s*:|----)\s*[^\n]*"
    r"(?:\b(?:modal|unimodal|bimodal|monomodal|multimodal|polymodal)\b|"
    r"\b(?:s4|s5|k4|d4)-(?:const|cumul|vary|decr))", re.I | re.M,
)
MODAL_SYNTAX = re.compile(
    r"\$(?:modal(?:ities|_(?:system|axiom)_\w+)?|(?:alethic|deontic|epistemic|doxastic)_modal"
    r"|box|dia|diamond|necessary|possible|obligatory|permissible|knows|believes)\b"
    r"|\b(?:(?:mbox|mdia|mdiamond)(?:_[a-z0-9]+)?|qML_(?:i|mu))\b"
)
MODAL_PREFIXES = (
    "$modal", "_modal", "$box", "$dia", "$necessary", "$possible",
    "$obligatory", "$permissible", "$knows", "$believes", "mbox", "mdia", "qML_",
)


def select(corpus):
    @cache
    def scan(path):
        text = path.read_text(encoding="utf-8", errors="replace")
        if MODAL_HEADER.search(text):
            return True, []
        # Skip tokenization for large classical problems with no modal or include markers.
        if "include" not in text and not any(prefix in text for prefix in MODAL_PREFIXES):
            return False, []
        formulas = COMMENTS.sub(
            lambda match: match[0] if match[0][0] in "'\"" else " ", text,
        )
        includes = []
        for name in INCLUDE.findall(formulas):
            child = corpus / name
            if not child.is_file():
                child = path.parent / name
            includes.append(child.resolve(strict=True))
        return bool(MODAL_SYNTAX.search(formulas)), includes

    def is_modal(path):
        seen, pending = set(), [path]
        while pending:
            path = pending.pop()
            if path in seen:
                continue
            seen.add(path)
            modal, includes = scan(path)
            if modal:
                return True
            pending.extend(includes)
        return False

    problems = sorted((corpus / "Problems").rglob("*^*.p"))
    if not problems:
        raise ValueError(f"No higher-order problems under {corpus / 'Problems'}")
    selected, excluded = [], []
    for path in problems:
        (excluded if is_modal(path) else selected).append(path.relative_to(corpus))
    return selected, excluded


def measure(command, path, env):
    start = time.perf_counter()
    with subprocess.Popen(
        [*command, str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env=env, start_new_session=True,
    ) as proc:
        try:
            output, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.communicate()
            return 5.0, "Timeout"
    elapsed = time.perf_counter() - start
    statuses = STATUS.findall(output.decode(errors="replace"))
    if statuses:
        return elapsed, statuses[-1]
    return elapsed, f"Exit {proc.returncode} (no SZS status)"


def run(db, corpus, problems, solver, command, workers, revision):
    env = dict(os.environ, TPTP=str(corpus))
    with open(command[0], "rb") as binary:
        digest = hashlib.file_digest(binary, "sha256").hexdigest()
    key = repr((str(corpus), solver, command, digest, workers, revision, 5))
    cached = {
        row[0]: row[1:] for row in db.execute(
            "SELECT problem, elapsed, status FROM runs WHERE config = ?", (key,)
        )
    }
    todo = [p for p in problems if p.as_posix() not in cached]
    print(f"{solver}: {len(cached)} cached, {len(todo)} to run", flush=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = pool.map(lambda path: measure(command, corpus / path, env), todo)
        for count, (problem, (elapsed, status)) in enumerate(zip(todo, results), 1):
            name = problem.as_posix()
            cached[name] = elapsed, status
            with db:
                db.execute("INSERT INTO runs VALUES (?, ?, ?, ?)", (key, name, elapsed, status))
            if count % 100 == 0:
                print(f"{solver}: {count}/{len(todo)} completed", flush=True)
    return {path.as_posix(): cached[path.as_posix()] for path in problems}, digest


def render(problems, excluded, results, commands, corpus, workers, revision, vampire_workers=None):
    out = [
        "# Higher-order TPTP benchmark results",
        "",
        f"Corpus: `{corpus.name}`. Selected {len(problems)} filenames containing `^`;",
        f"excluded {len(excluded)} modal problems, including legacy shallow embeddings.",
        "Each process gets 5 seconds of wall time and Vampire uses one portfolio worker per",
        "problem. The worker counts below are concurrent problems per measurement batch.",
        "Times include process startup.",
        "Outer timeouts are recorded as 5.000 s; solver-reported timeouts keep their measured time.",
        "`BUG` and missing statuses do not count as solves.",
        "",
        f"Z3 checkout revision: `{revision}`.",
    ]
    for solver, (values, digest) in results.items():
        solved = sum(status in SOLVED for _, status in values.values())
        batch = (vampire_workers or workers) if solver == "Vampire" else workers
        out.append(f"- {solver}: **{solved}/{len(problems)} solved**. "
                   f"`{' '.join(commands[solver])}`; binary SHA-256 `{digest}`; {batch} workers.")
    out.extend(["", "| Benchmark | Vampire time / result | Z3 time / result |", "| --- | --- | --- |"])
    for path in problems:
        row = [f"`{path.as_posix()}`"]
        for solver in ("Vampire", "Z3"):
            elapsed, status = results[solver][0][path.as_posix()]
            row.append(f"{elapsed:.3f} s / {status}")
        out.append("| " + " | ".join(row) + " |")
    return "\n".join(out) + "\n"


def fast_misses(problems, results):
    vampire, z3 = (results[solver][0] for solver in ("Vampire", "Z3"))
    for path in problems:
        name = path.as_posix()
        elapsed, status = vampire[name]
        if elapsed < 1 and status in PROVED and z3[name][1] not in SOLVED:
            yield elapsed, name


def history_rows(lines, header):
    end = lines.index(header) + 2
    rows = []
    while end < len(lines) and lines[end].startswith("|"):
        name, *counts = (field.strip() for field in lines[end].strip("|").split("|"))
        rows.append((name, *(int(value) for value in counts)))
        end += 1
    return end, rows


def progress(label, results, total, misses):
    report = Path("HOZ3_PROGRESS.md")
    lines = report.read_text(encoding="utf-8").splitlines()
    end, rows = history_rows(lines, HISTORY_HEADER)
    if "|" in label or "\n" in label or any(name == label for name, *_ in rows):
        raise ValueError(f"Invalid or duplicate progress label: {label!r}")
    z3, vampire = (sum(status in SOLVED for _, status in results[solver][0].values())
                   for solver in ("Z3", "Vampire"))
    row = (label, z3, vampire, misses, total)
    if any(entry[-1] != total for entry in rows):
        raise ValueError("Progress snapshots must use the same suite size")
    lines.insert(end, "| " + " | ".join(map(str, row)) + " |")
    report.write_text("\n".join(lines) + "\n", encoding="utf-8")
    draw_progress(lines)


def draw_progress(lines):
    _, rows = history_rows(lines, HISTORY_HEADER)
    _, focused = history_rows(lines, FOCUSED_HEADER)
    height = 125 + 72 * len(rows) + 58 * len(focused)
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="810" height="{height}" '
        f'viewBox="0 0 810 {height}" role="img" aria-labelledby="title">',
        '<title id="title">Higher-order TPTP: solved benchmarks and fast Vampire proofs missed by Z3</title>',
        '<rect width="100%" height="100%" fill="white"/>',
        '<g font-family="sans-serif" fill="#24292f">',
        '<text x="15" y="24" font-size="17">Higher-order TPTP: 5 s per solver</text>',
    ]
    series = (("Z3 solved", "#0969da"), ("Vampire solved", "#1a7f37"),
              ("Fast Vampire proofs missed by Z3", "#9a6700"))
    for x, (name, color) in zip((15, 155, 340), series):
        svg.append(f'<rect x="{x}" y="41" width="10" height="10" fill="{color}"/>')
        svg.append(f'<text x="{x + 15}" y="51" font-size="13">{name}</text>')
    for i, (name, *counts, total) in enumerate(rows):
        y = 81 + 72 * i
        svg.append(f'<text x="15" y="{y + 22}" font-size="13">{escape(name)} ({total})</text>')
        for j, (count, (_, color)) in enumerate(zip(counts, series)):
            width = 550 * count / total
            bar = y + 15 * j
            svg.append(f'<rect x="200" y="{bar}" width="{width:.2f}" height="11" fill="{color}"/>')
            svg.append(f'<text x="{207 + width:.2f}" y="{bar + 10}" font-size="12">{count}</text>')
    if not rows:
        svg.append('<text x="15" y="90" font-size="13">Full-suite baseline in progress</text>')
    y = 108 + 72 * len(rows)
    if focused:
        svg.append(f'<text x="15" y="{y}" font-size="14">Focused comparisons (baseline vs. patched Z3)</text>')
    for label, before, after, total in focused:
        y += 24
        svg.append(f'<text x="15" y="{y + 12}" font-size="13">{escape(label)}</text>')
        for offset, count, color in ((0, before, "#57606a"), (15, after, "#0969da")):
            width = 550 * count / total
            svg.append(f'<rect x="200" y="{y + offset - 7}" width="{width:.2f}" height="11" fill="{color}"/>')
            svg.append(f'<text x="{207 + width:.2f}" y="{y + offset + 2}" font-size="12">{count}/{total}</text>')
        y += 34
    svg.extend(["</g>", "</svg>"])
    Path("HOZ3_PROGRESS.svg").write_text("\n".join(svg) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--extract", type=Path, help="copy selected problem files here, preserving domain folders")
    parser.add_argument("--vampire", help="Vampire executable")
    parser.add_argument("--z3", help="Z3 executable path")
    parser.add_argument("--revision", default="unspecified", help="Z3 source revision for the report")
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--vampire-workers", type=int, help="override Vampire batch size to reuse its cache")
    parser.add_argument("--output", type=Path, default=Path("HOZ3.md"))
    parser.add_argument("--progress", metavar="LABEL", help="append a snapshot and update the progress graphic")
    args = parser.parse_args()
    if args.progress and not (args.z3 and args.vampire):
        parser.error("--progress requires both solvers")
    if args.workers < 1 or (args.vampire_workers is not None and args.vampire_workers < 1):
        parser.error("worker counts must be positive")
    corpus = args.corpus.resolve()
    problems, excluded = select(corpus)
    print(f"{len(problems)} selected; {len(excluded)} excluded as modal", flush=True)
    if args.extract:
        for path in problems:
            target = args.extract / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(corpus / path, target)
        (args.extract / "modal-excluded.txt").write_text(
            "".join(f"{p.as_posix()}\n" for p in excluded), encoding="utf-8",
        )
    commands = {}
    if args.vampire:
        commands["Vampire"] = [
            args.vampire, "--input_syntax", "tptp", "--mode", "portfolio",
            "--schedule", "casc", "--cores", "1", "--randomize_seed_for_portfolio_workers", "off", "-t", "5",
        ]
    if args.z3:
        commands["Z3"] = [args.z3, "-tptp", "-T:5", f"tptp.root={corpus}"]
    if not commands:
        return
    for command in commands.values():
        executable = shutil.which(command[0])
        if executable is None:
            parser.error(f"Cannot find executable: {command[0]}")
        command[0] = executable
    with sqlite3.connect(corpus.parent / f"{corpus.name}-hoz3.sqlite3") as db:
        db.execute("""CREATE TABLE IF NOT EXISTS runs (
            config TEXT, problem TEXT, elapsed REAL, status TEXT, PRIMARY KEY (config, problem)
        )""")
        results = {
            solver: run(db, corpus, problems, solver, command,
                        (args.vampire_workers or args.workers) if solver == "Vampire" else args.workers,
                        args.revision if solver == "Z3" else "")
            for solver, command in commands.items()
        }
    if len(commands) == 2:
        args.output.write_text(
            render(problems, excluded, results, commands, corpus, args.workers, args.revision,
                   args.vampire_workers),
            encoding="utf-8",
        )
        candidates = sorted(fast_misses(problems, results))
        for elapsed, name in candidates:
            print(f"{elapsed:.6f} s {name}")
        if args.progress:
            progress(args.progress, results, len(problems), len(candidates))


if __name__ == "__main__":
    main()
