#!/usr/bin/env python3
"""Print, as JSON, how each merged pull request changed the Lean Arena's results, oldest first.

It reads every version of lean/arena/results.json on the first-parent history of HEAD, which must be
complete (a blobless clone will do). lean_arena_page.py --history shows the output.
"""

import json
from pathlib import Path
import re
import subprocess

from lean_arena_page import acceptance

RESULTS = "lean/arena/results.json"


def git(*args):
    return subprocess.run(["git", *args], cwd=Path(__file__).resolve().parents[1], check=True,
                          capture_output=True, text=True, encoding="utf-8").stdout


def changes(versions):
    """The changes over versions: (subject, date, contents of results.json) of each commit."""
    entries, before, before_rules = [], None, None
    for subject, date, data in versions:
        number = re.search(r"\s*\(#(\d+)\)$", subject)
        if not number:  # not a pull request; its changes count for the next one
            continue
        tests = {f'{rule["key"]}: {test["name"]}': acceptance(test) == "all"
                 for rule in data["rows"] for test in rule["tests"]}
        rules = {rule["key"] for rule in data["rows"] if rule["verified"] == "ACCEPT"}
        entry = dict(pr=int(number[1]), title=subject[:number.start()], date=date,
                     accepted=sum(tests.values()), total=len(tests))
        if before is not None:
            added = tests.keys() - before.keys()
            kept = tests.keys() & before.keys()
            entry["change"] = dict(
                newly_accepted=sum(tests[name] and not before[name] for name in kept),
                lost=sorted(name for name in kept if before[name] and not tests[name]),
                added=len(added), added_accepted=sum(tests[name] for name in added),
                removed=len(before.keys() - tests.keys()),
                rules_gained=sorted(rules - before_rules), rules_lost=sorted(before_rules - rules))
        entries.append(entry)
        before, before_rules = tests, rules
    return entries


def main():
    log = git("log", "--first-parent", "--reverse", "--format=%H%x09%cs%x09%s", "HEAD", "--", RESULTS)
    commits = [line.split("\t", 2) for line in log.splitlines()]
    versions = [(subject, date, json.loads(git("show", f"{sha}:{RESULTS}"))) for sha, date, subject in commits]
    print(json.dumps(changes(versions), indent=1))


if __name__ == "__main__":
    main()
