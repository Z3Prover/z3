#!/usr/bin/env python3
"""Freeze a CoZ3 QF_BV cohort, benchmark Z3, and render paired scatter plots."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tarfile
import time
from urllib.request import urlopen


BASE = "https://raw.githubusercontent.com/Z3Prover/coz3/6d99fa4c7dbd4b1649c2bc05845631152c0a320c/"
ARCHIVE_MD5 = "9bb268ced812a004edfd9876aea025bb"
REPORTS = {
    "1569": "run-1569-arena-qfbv-simplify-6c9e7201-stats.md",
    "1578": "run-1578-arena-qfbv-arena-simplify-a09f1133-stats.md",
    "1583": "run-1583-arena-qfbv-arena-simplify-solve-eqs-stats.md",
    "1584": "run-1584-arena-qfbv-solve-eqs-arena-stats.md",
}
SOLVED = {"sat", "unsat"}
SEED = b"arena-solve-eqs-v1\0"


def write_json(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def read_report(path):
    rows = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|non-incremental/QF_BV/"):
            continue
        name, seconds, _, status, *_ = (s.strip() for s in line.split("|")[1:])
        if name in rows:
            raise ValueError(f"duplicate benchmark: {name}")
        rows[name] = (float(seconds.removesuffix("s")), status)
    if not rows:
        raise ValueError(f"empty CoZ3 report: {path}")
    return rows


def family(path):
    return "/".join(path.split("/")[2:-1][:2])


def summarize(before, after):
    common = sorted(before.keys() & after.keys())
    solved_both = [p for p in common if before[p][1] in SOLVED and after[p][1] in SOLVED]
    gains = [p for p in common if before[p][1] not in SOLVED and after[p][1] in SOLVED]
    losses = [p for p in common if before[p][1] in SOLVED and after[p][1] not in SOLVED]
    return {
        "paired": len(common),
        "before_status": dict(Counter(before[p][1] for p in common)),
        "after_status": dict(Counter(after[p][1] for p in common)),
        "gains": len(gains),
        "losses": len(losses),
        "disagreements": sorted(p for p in solved_both if before[p][1] != after[p][1]),
        "gain_families": Counter(map(family, gains)).most_common(12),
        "loss_families": Counter(map(family, losses)).most_common(12),
        "capped_before_s": round(math.fsum(min(before[p][0], 5) for p in common), 3),
        "capped_after_s": round(math.fsum(min(after[p][0], 5) for p in common), 3),
        "geomean_ratio_solved": round(math.exp(statistics.fmean(
            math.log(max(after[p][0], 0.001) / max(before[p][0], 0.001)) for p in solved_both
        )), 4) if solved_both else None,
    }


def prepare(work):
    work.mkdir(parents=True, exist_ok=True)
    reports, hashes = {}, {}
    for run, name in REPORTS.items():
        path = work / name
        if not path.exists():
            with urlopen(BASE + name, timeout=60) as response:
                path.write_bytes(response.read())
        hashes[run] = hashlib.sha256(path.read_bytes()).hexdigest()
        reports[run] = read_report(path)
    reference = reports["1569"]
    eligible = [p for p, (seconds, status) in reference.items() if seconds > 2 and status in SOLVED]
    cohort = sorted(eligible, key=lambda p: hashlib.sha256(SEED + p.encode()).digest())[:1000]
    if len(cohort) != 1000:
        raise ValueError(f"too few eligible files: {len(eligible)}")
    (work / "cohort.txt").write_bytes(("\n".join(cohort) + "\n").encode())
    write_json(work / "coz3.json", {
        "hashes": hashes,
        "eligible": len(eligible),
        "cohort_sha256": hashlib.sha256((work / "cohort.txt").read_bytes()).hexdigest(),
        "1569-1584": summarize(reference, reports["1584"]),
        "1578-1583": summarize(reports["1578"], reports["1583"]),
    })
    write_json(work / "coz3-cohort.json", {
        "rows": {p: [reference[p], reports["1584"][p]] for p in cohort},
    })


def extract(work, archive):
    from compression import zstd

    cohort = (work / "cohort.txt").read_text(encoding="utf-8").splitlines()
    missing = set(cohort)
    root = work / "corpus"
    sha256, md5 = hashlib.sha256(), hashlib.md5(usedforsecurity=False)
    with archive.open("rb") as source:
        while chunk := source.read(1 << 20):
            sha256.update(chunk)
            md5.update(chunk)
    if md5.hexdigest() != ARCHIVE_MD5:
        raise ValueError("archive does not match the Zenodo corpus")
    with zstd.open(archive, "rb") as compressed, \
            tarfile.open(fileobj=compressed, mode="r|", bufsize=1 << 20) as stream:
        for member in stream:
            path = member.name.removeprefix("./")
            if path not in missing or not member.isfile():
                continue
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            with stream.extractfile(member) as source, target.open("wb") as output:
                shutil.copyfileobj(source, output)
            missing.remove(path)
            if not missing:
                break
    if missing:
        raise ValueError(f"{len(missing)} frozen paths not found in {archive}")
    write_json(work / "extraction.json", {
        "files": len(cohort),
        "archive_sha256": sha256.hexdigest(),
    })


def run(args):
    cohort = (args.work / "cohort.txt").read_text(encoding="utf-8").splitlines()
    root = args.work / "corpus"
    missing = [p for p in cohort if not (root / p).is_file()]
    if len(cohort) != 1000 or len(set(cohort)) != 1000 or missing:
        raise ValueError(f"incomplete cohort: {len(cohort)} entries, {len(missing)} missing")
    modes = [option == "arena" for option in args.mode]
    binaries = [p.resolve() for p in args.z3]
    if len(modes) != len(binaries):
        raise ValueError("one --mode is required per --z3")
    # Optional per-arm extra parameters ("" for none), e.g. --opt "" --opt "rewriter.x=false".
    extra = args.opt or [""] * len(binaries)
    if len(extra) != len(binaries):
        raise ValueError("one --opt is required per --z3 when any is given")
    commands = [[str(z3), "-T:5", "-st", "model_validate=true",
                 f"tactic.arena_solve_eqs={str(mode).lower()}", *opt.split()]
                for z3, mode, opt in zip(binaries, modes, extra)]
    stats_pattern = re.compile(
        r"^[ \t]*\(?:((?:arena-solve-eqs|arena-pipeline|arena-elim-unconstrained)[-.][\w.-]+|"
        r"arena-elim-unconstrained|elim-unconstrained|solve-eqs-elim-vars)[ \t]+(\d+(?:\.\d+)?)[ \t]*\)?$", re.M)

    def execute(command, path):
        start = time.perf_counter()
        try:
            result = subprocess.run([*command, str(root / path)], capture_output=True,
                                    text=True, errors="replace", timeout=10)
        except subprocess.TimeoutExpired:
            return [time.perf_counter() - start, "hard-timeout", {}]
        status = next((s for s in result.stdout.splitlines() if s in SOLVED | {"unknown", "timeout"}), "error")
        error = result.returncode not in (0, 1) or (result.returncode == 1 and status != "timeout")
        if error or "(error " in result.stdout or result.stderr.strip():
            status = "error"
        return [time.perf_counter() - start, status,
                {key: int(float(value)) for key, value in stats_pattern.findall(result.stdout)}]

    def paired(item):
        index, path = item
        values = [None] * len(commands)
        for offset in range(len(commands)):
            i = (index + offset) % len(commands)
            values[i] = execute(commands[i], path)
        return path, values

    start = time.perf_counter()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = dict(pool.map(paired, enumerate(cohort)))
    write_json(args.output, {
        "commands": commands,
        "sha256": [hashlib.sha256(p.read_bytes()).hexdigest() for p in binaries],
        "jobs": args.jobs,
        "wall_s": round(time.perf_counter() - start, 3),
        "cohort_sha256": hashlib.sha256((args.work / "cohort.txt").read_bytes()).hexdigest(),
        "rows": rows,
    })
    if len(commands) == 2:
        print(json.dumps(summarize(*({p: v[i] for p, v in rows.items()} for i in range(2))), indent=2))


def plot(args):
    from PIL import Image, ImageDraw

    data = json.loads(args.results.read_text(encoding="utf-8"))
    rows = data["rows"]
    before, after = ({p: v[i] for p, v in rows.items()} for i in range(2))
    summary = summarize(before, after)
    image = Image.new("RGB", (820, 820), "#ffffff")
    draw = ImageDraw.Draw(image)
    lo, hi, top, bottom = 110, 760, 85, 735

    def x(t):
        return lo + (hi - lo) * math.log(max(0.01, min(5, t)) / 0.01) / math.log(500)

    def y(t):
        return bottom - (x(t) - lo)

    for t in [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 5]:
        draw.line((x(t), top, x(t), bottom), fill="#e2e8f0")
        draw.line((lo, y(t), hi, y(t)), fill="#e2e8f0")
        draw.text((x(t), bottom + 4), str(t), fill="#334155", anchor="mt")
        draw.text((lo - 7, y(t)), str(t), fill="#334155", anchor="rm")
    draw.line((lo, bottom, hi, top), fill="#64748b", width=2)
    marks = Image.new("RGBA", image.size)
    dots = ImageDraw.Draw(marks)
    for path in rows:
        a, b = before[path], after[path]
        u, v = x(a[0]), y(b[0])
        color = "#2563eb" if a[1] in SOLVED and b[1] in SOLVED else (
            "#15803d" if b[1] in SOLVED else "#c2410c" if a[1] in SOLVED else "#64748b")
        dots.ellipse((u - 2, v - 2, u + 2, v + 2), fill=color + "a0")
    image.paste(marks, (0, 0), marks)
    draw.text((lo, 21), args.title, fill="#0f172a", font_size=22)
    draw.text((lo, 53), f"{len(rows):,} files | {summary['gains']} gained / {summary['losses']} lost | "
              f"capped time {summary['capped_before_s']:.1f} -> {summary['capped_after_s']:.1f} s",
              fill="#334155", font_size=15)
    draw.text((lo, 762), f"X: {args.before} (seconds)    Y: {args.after} (seconds)",
              fill="#0f172a", font_size=15)
    draw.text((lo, 788), "Blue: both solved   Green: gained   Orange: lost   Gray: neither solved   Lower is faster",
              fill="#334155")
    image.save(args.output)
    print(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    prep = sub.add_parser("prepare")
    prep.add_argument("work", type=Path)
    unpack = sub.add_parser("extract")
    unpack.add_argument("work", type=Path)
    unpack.add_argument("archive", type=Path)
    bench = sub.add_parser("run")
    bench.add_argument("work", type=Path)
    bench.add_argument("output", type=Path)
    bench.add_argument("--z3", type=Path, action="append", required=True)
    bench.add_argument("--mode", choices=("legacy", "arena"), action="append", required=True)
    bench.add_argument("--opt", action="append", help="extra parameters for the matching --z3 arm")
    bench.add_argument("--jobs", type=int, default=8)
    draw = sub.add_parser("plot")
    draw.add_argument("results", type=Path)
    draw.add_argument("output", type=Path)
    draw.add_argument("--title", required=True)
    draw.add_argument("--before", required=True)
    draw.add_argument("--after", required=True)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.work)
    elif args.action == "extract":
        extract(args.work, args.archive)
    elif args.action == "run":
        run(args)
    else:
        plot(args)


if __name__ == "__main__":
    main()
