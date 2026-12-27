#!/usr/bin/env python3
"""Replay contextual-equation fixtures and validate models of original goals."""

import argparse
import difflib
from pathlib import Path
import re
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", type=Path, required=True)
    parser.add_argument("--case", default="*")
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    solver = args.z3.resolve(strict=True)
    cases = sorted(Path(__file__).resolve().parent.glob(args.case + ".smt2"))
    if not cases:
        parser.error("no matching fixtures")
    failures = 0
    for source in cases:
        try:
            result = subprocess.run(
                [str(solver), "model_validate=true", str(source)],
                capture_output=True, timeout=60,
            )
        except subprocess.TimeoutExpired:
            print(f"FAIL {source.name}: timeout")
            failures += 1
            continue
        output = result.stdout.decode("utf-8").replace("\r\n", "\n")
        statuses = re.findall(r"^(sat|unsat|unknown)$", output, re.MULTILINE)
        if (result.returncode or result.stderr or "(error " in output
                or statuses not in (["sat"], ["unsat"])):
            print(f"FAIL {source.name}: exit {result.returncode}\n{output}")
            print(result.stderr.decode("utf-8", errors="replace"))
            failures += 1
            continue
        snapshot = source.with_suffix(".out")
        if args.update:
            snapshot.write_bytes(output.encode("utf-8"))
        elif not snapshot.exists():
            print(f"FAIL {source.name}: missing .out")
            failures += 1
        elif snapshot.read_text(encoding="utf-8") != output:
            failures += 1
            print("".join(difflib.unified_diff(
                snapshot.read_text(encoding="utf-8").splitlines(keepends=True),
                output.splitlines(keepends=True), fromfile=str(snapshot), tofile="actual",
            )))
    print(f"{len(cases)} fixtures, {failures} failures; model_validate=true")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
