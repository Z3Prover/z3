#!/usr/bin/env python3
"""Render the public Lean Arena page from a nightly run's merged rule records."""

import argparse
from datetime import datetime, timezone
from html import escape
from pathlib import Path

from lean_proof_summary import ARENA_COLUMNS, arena_results, read_records


def page(records, revision, run_id, date):
    results = arena_results(records)
    if not results:
        raise ValueError("the Lean Arena run has no per-rule results")
    cases = sum(row[3] for row in results)
    passed = sum(row[2] for row in results)
    targeted = sum(bool(row[3]) for row in results)
    headings = "".join(f'<th scope="col">{escape(column)}</th>' for column in ARENA_COLUMNS)
    rows = []
    for key, group, ok, total, scripts, verified in results:
        cells = "".join(f"<td>{escape(text)}</td>" for text in (group, f"{ok}/{total}", scripts, verified))
        rows.append(f'<tr><th scope="row"><code>{escape(key)}</code></th>{cells}</tr>')
    return f"""<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean Arena: Z3 inference rules</title>
<style>
  :root {{ color-scheme: light dark; }}
  body {{ font: 1rem system-ui, sans-serif; max-width: 70rem; margin: auto; padding: 1rem; }}
  .results {{ overflow-x: auto; }}
  table {{ width: 100%; border-collapse: collapse; }}
  th, td {{ text-align: left; padding: .5rem; border-bottom: 1px solid GrayText; }}
</style>
<h1>Lean Arena: Z3 inference rules</h1>
<p>Measured {escape(date)} on Z3 revision <code>{escape(revision[:12])}</code>.
<a href="https://github.com/Z3Prover/z3/actions/runs/{run_id}">Nightly run and logs</a>.</p>
<p><strong>{passed}/{cases} cases passed</strong>, targeting {targeted} of {len(results)} catalog rules.</p>
<p>The case count measures pinned expectations. The route columns show what the checkers accepted:
ACCEPT (all sampled steps), PARTIAL (some), FAIL or UNSUPPORTED (none), UNSOUND (a mutant accepted),
NO CASE (no observed step), and N/A (verified checker not applicable).</p>
<div class="results">
<table>
<thead><tr>{headings}</tr></thead>
<tbody>
{chr(10).join(rows)}
</tbody>
</table>
</div>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--run-id", type=int, required=True)
    args = parser.parse_args()
    date = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    print(page(read_records(args.records), args.revision, args.run_id, date), end="")


if __name__ == "__main__":
    main()
