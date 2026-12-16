#!/usr/bin/env python3
"""Replay legacy/arena elimination fixtures with original-model validation."""

import argparse
import difflib
from pathlib import Path
import re
import subprocess
import sys


def model_values(output):
    roots = []
    stack = [roots]
    for token in re.findall(r'"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()]+', output):
        if token == "(":
            item = []
            stack[-1].append(item)
            stack.append(item)
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unbalanced solver output")
            stack.pop()
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError("unbalanced solver output")
    return [
        item for item in roots if isinstance(item, list) and item
        and all(isinstance(pair, list) and len(pair) == 2
                and pair[1] in ("true", "false") for pair in item)
    ]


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
        text = source.read_text(encoding="utf-8")
        expected = re.search(r"^; expected: (.+)$", text, re.MULTILINE)
        paired = "(then elim-uncnstr2 smt)" in text
        if (not expected or "elim-unconstrained-arena" not in text
                or not (paired or "; arena-only:" in text)):
            parser.error(f"{source.name}: missing tactic pair or expected statuses")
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
        try:
            checks = model_values(output)
            valid = (len(checks) == text.count("(get-value ")
                     and all(pair[1] == "true" for check in checks for pair in check))
        except ValueError:
            valid = False
        if (result.returncode or result.stderr or "(error " in output
                or statuses != expected[1].split() or not valid):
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
