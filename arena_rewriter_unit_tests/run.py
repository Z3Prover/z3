#!/usr/bin/env python3
"""Replay paired public-tactic fixtures against checked-in stdout snapshots."""

import argparse
import difflib
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", type=Path, required=True)
    parser.add_argument("--update", action="store_true", help="regenerate .out files")
    parser.add_argument("--case", default="*", help="fixture stem glob")
    args = parser.parse_args()
    solver = args.z3.resolve(strict=True)
    cases = sorted(root.glob(args.case + ".smt2"))
    if not cases:
        parser.error("no matching fixtures")
    failures = 0
    differences = []
    for source in cases:
        text = source.read_text(encoding="utf-8")
        if "(apply simplify)" not in text or "(apply arena-simplify)" not in text:
            print(f"FAIL {source.name}: missing default tactic pair")
            failures += 1
            continue
        try:
            result = subprocess.run(
                [str(solver), str(source)], capture_output=True, timeout=30
            )
        except subprocess.TimeoutExpired:
            print(f"FAIL {source.name}: timeout")
            failures += 1
            continue
        output = result.stdout.decode("utf-8").replace("\r\n", "\n")
        if result.returncode or result.stderr or "(error " in output:
            print(f"FAIL {source.name}: exit {result.returncode}")
            print(output + result.stderr.decode("utf-8", errors="replace"))
            failures += 1
            continue
        if not output.startswith("simplify\n") or "\narena-simplify\n" not in output:
            print(f"FAIL {source.name}: missing tactic output")
            failures += 1
            continue
        legacy, arena = output.removeprefix("simplify\n").split("\narena-simplify\n", 1)
        arena = arena.split("\nextra:", 1)[0]
        if legacy.strip() != arena.strip():
            differences.append(source.stem)
        expected = source.with_suffix(".out")
        if args.update:
            expected.write_bytes(output.encode("utf-8"))
        elif not expected.exists():
            print(f"FAIL {source.name}: missing .out")
            failures += 1
        else:
            saved = expected.read_text(encoding="utf-8")
            if saved != output:
                failures += 1
                print("".join(difflib.unified_diff(
                    saved.splitlines(keepends=True),
                    output.splitlines(keepends=True),
                    fromfile=str(expected), tofile="actual",
                )))
    print(f"{len(cases)} fixtures, {failures} failures; "
          f"{len(differences)} default-pair textual differences")
    for name in differences:
        print(f"  DIFFERENT {name}")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
