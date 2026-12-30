#!/usr/bin/env python3
"""Render the public Lean Arena page, lean-arena.html, from the recorded lean/arena/results.json."""

import argparse
from collections import Counter
from datetime import datetime, timezone
from html import escape
import json
from math import cos, pi, sin
from pathlib import Path
import re

from lean_proof_summary import ARENA_COLUMNS, arena_results, arena_rule_label


COLORS = {
    "ACCEPT": "#34d399",
    "PARTIAL": "#fb923c",
    "UNSUPPORTED": "#c084fc",
    "FAIL": "#f87171",
    "UNSOUND": "#f472b6",
    "NO CASE": "none",
    "N/A": "#4b5563",
}


def link(content, revision, rule, test=None, label=None):
    """content as a link to a rule's directory of unit tests, or to one unit test's. label is the
    accessible name of a link without text."""
    path = "/".join([rule["slug"]] + ([test["name"]] if test else []))
    url = f"https://github.com/Z3Prover/z3/tree/{revision}/lean/python/data/arena/rules/{path}"
    name = f' aria-label="{escape(label)}"' if label else ""
    return f'<a href="{escape(url)}"{name}>{content}</a>'


def case_status(test, route):
    states = set(test.get("observed", {}).get(route, {}).values())
    if "UNSOUND" in states:
        return "UNSOUND"
    if states == {"ACCEPT"}:
        return "ACCEPT"
    if states & {"ACCEPT", "PARTIAL"}:
        return "PARTIAL"
    if states:
        return "UNSUPPORTED" if states == {"UNSUPPORTED"} else "FAIL"
    return None


def acceptance(test):
    """How much of a case Lean accepts: "all" of its checked steps on every route that applies,
    "some", or "none". Independent of what its test.json expects."""
    states = {case_status(test, route) for route in ("scripts", "verified")} - {None}
    if states == {"ACCEPT"}:
        return "all"
    return "some" if states & {"ACCEPT", "PARTIAL"} else "none"


# What the messages of the refused steps mean. A message without an entry is shown as it is.
GAPS = [
    (r"^quantified formulas:", "Quantified formulas (\u2200, \u2203) cannot be stated in Lean yet"),
    (r"^equisatisfiability \(~\):", "Steps that only preserve satisfiability (~), such as the introduction of "
                                    "Skolem functions, cannot be stated in Lean yet"),
    (r"^the entry lists no literals:", "The clause of a quantifier instance is only inside its hint, which is not read yet"),
    (r"^unsupported sort: BitVec", "Steps over bit-vectors of this form are not supported"),
    (r"^th-lemma without a replayable theory hint: array", "Array lemmas of the older proof format have no hint to replay"),
    (r"^unsupported term congruence", "Congruence over this kind of term, such as an array read, is not supported"),
    (r"^the cut-out step is not valid SMT-LIB:", "The step uses symbols internal to Z3, so it cannot be tested by itself"),
]
REJECTED = "A step of Z3 was rejected, not just unsupported: possibly a defect of the exporter or the checker"
ONE_ROUTE = "Checked by the Lean scripts only: the verified checker does not read these steps of the older proof format yet"
UNTESTED = "No case makes Z3 use the rule yet, so nothing is known"


def gap(result):
    """Why a route did not accept a step, in words."""
    if result["outcome"] != "UNSUPPORTED":
        return REJECTED
    detail = result.get("detail") or "Unsupported, without a reason"
    return next((text for pattern, text in GAPS if re.search(pattern, detail)), detail[:200])


def gaps(records):
    """[(gap, rules without any accepted step, rules with some)], the gaps of most rules first. A
    step is a gap when no route accepts it; its reason is the verified checker's if that ran."""
    found = {}
    for rule in records:
        reasons, accepted = set(), False
        for step in rule.get("instances", ()):
            routes = [route for route in (step.get("verified"), step) if route and route.get("outcome")]
            if any(route["outcome"] == "ACCEPTED" for route in routes):
                accepted = True
            elif routes and routes[0]["outcome"] != "SKIPPED":
                reasons.add(gap(routes[0]))
        for reason in reasons:
            found.setdefault(reason, ([], []))[accepted].append(rule)
    rows = sorted(((reason, *rules) for reason, rules in found.items()),
                  key=lambda row: (-len(row[1]) - len(row[2]), row[0]))
    one_route = [rule for rule in records if rule["verified"] == "N/A" and rule["status"] in ("ACCEPT", "PARTIAL")]
    untested = [rule for rule in records if not rule["tests"]]
    return rows + [row for row in ((ONE_ROUTE, [], one_route), (UNTESTED, untested, [])) if row[1] or row[2]]


def gap_table(records, revision):
    def names(rules):
        labels = [f'<code>{escape(rule["key"])}</code>' for rule in rules]
        return ", ".join(link(label, revision, rule) if rule["tests"] else label
                         for label, rule in zip(labels, rules)) or "-"

    rows = [f'<tr><th scope="row">{escape(reason)}</th><td>{names(none)}</td><td>{names(some)}</td></tr>'
            for reason, none, some in gaps(records)]
    if not rows:
        return ""
    return f"""<h2>What Lean cannot check yet</h2>
<p>Grouped by the reason recorded for each refused step. A rule can have more than one gap.</p>
<div class="results">
<table class="gaps">
<thead><tr><th scope="col">Gap</th><th scope="col">Rules with no accepted step</th>
<th scope="col">Rules with some accepted steps</th></tr></thead>
<tbody>
{chr(10).join(rows)}
</tbody>
</table>
</div>
<h2>Results by rule</h2>"""


def missed_banner(records, revision):
    """A banner that names the cases that missed their expectations, or nothing if there are none."""
    missed = [(rule, test) for rule in records for test in rule["tests"] if test["problems"]]
    if not missed:
        return ""
    names = "\n".join(f'<li>{link(escape(rule["key"] + ": " + test["name"]), revision, rule, test)}</li>'
                      for rule, test in missed)
    count = "1 case" if len(missed) == 1 else f"{len(missed)} cases"
    return f"""<div class="missed">
<strong>{count} missed expectations</strong>, marked with a red ring below:
<ul>
{names}
</ul>
</div>
"""


def rule_graphic(rule, revision):
    key = escape(rule["key"])
    scripts, verified = rule["status"], rule["verified"]
    label = f"{key}: Lean scripts {scripts}, verified checker {verified}"
    core = []
    parts = [f'<li class="rule" data-rule="{key}"><svg width="64" height="62" viewBox="0 0 64 62" '
             f'role="group" aria-label="{label}"><title>{label}</title>']
    if scripts == "NO CASE" and verified in ("NO CASE", "N/A"):
        core.append('<circle cx="32" cy="31" r="15" fill="none" stroke="#9ca3af" stroke-dasharray="3 3"/>')
    else:
        core.extend(
            f'<path d="M32 16a15 15 0 0 {sweep} 0 30Z" fill="{COLORS[status]}"/>'
            for sweep, status in enumerate((scripts, verified))
        )
        core.append('<circle cx="32" cy="31" r="15" fill="none" stroke="#9ca3af" stroke-width=".75"/>')
        core.append('<path d="M32 16v30" stroke="#111827"/>')
    core = "".join(core)
    parts.append(link(core, revision, rule, label=f"Tests of {rule['key']}") if rule["tests"] else core)
    for route, side, name in (("scripts", -1, "Lean scripts"), ("verified", 1, "Verified checker")):
        dots = [(i, status, test) for i, test in enumerate(rule["tests"], 1)
                if (status := case_status(test, route))]
        # A transparent target reaches at most halfway to the next dot.
        target = min(4, 22 * sin(pi / (2 * len(dots)))) if dots else 0
        for n, (i, status, test) in enumerate(dots):
            angle = pi * ((n + .5) / len(dots) - .5)
            x, y = 32 + side * 22 * cos(angle), 31 + 22 * sin(angle)
            radius, ring = 2, ""
            if test["problems"]:
                radius = 3
                ring = f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5" fill="none" stroke="#ef4444" stroke-width="1.5"/>'
            note = "; expectations not met" if test["problems"] else ""
            case = f'Case {i} ({test["name"]}), {name}: {status}{note}'
            parts.append(link(f'<g><title>{escape(case)}</title><circle cx="{x:.2f}" cy="{y:.2f}" r="{target:.2f}" fill-opacity="0"/>'
                              f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{radius}" fill="{COLORS[status]}"/>{ring}</g>',
                              revision, rule, test, case))
    label = f'<code>{escape(arena_rule_label(rule["key"], rule["group"]))}</code>'
    parts.append(f'</svg>{link(label, revision, rule) if rule["tests"] else label}</li>')
    return "".join(parts)


def coverage_graphic(records, revision):
    groups = {}
    for rule in records:
        groups.setdefault(rule["group"], []).append(rule)
    panels = []
    for group, rules in groups.items():
        wide = " wide" if len(rules) > 12 else ""
        panels.append(f'<div class="rule-group{wide}"><h2>{escape(group)}</h2><ul>'
                      + "".join(rule_graphic(rule, revision) for rule in rules) + "</ul></div>")
    return '<figure class="coverage" aria-label="Inference rule coverage graphic">\n' + "\n".join(panels) + "\n</figure>"


def page(data, revision):
    """The page of data, the contents of results.json at the Z3 commit revision."""
    records = data["rows"]
    results = arena_results(records)
    if not results:
        raise ValueError("the Lean Arena results have no rules")
    cases = sum(row[3] for row in results)
    passed = sum(row[2] for row in results)
    targeted = sum(bool(row[3]) for row in results)
    accepted = Counter(acceptance(test) for rule in records for test in rule["tests"])
    columns = list(ARENA_COLUMNS)
    columns.insert(2, "Accepted by Lean")
    headings = "".join(f'<th scope="col">{escape(column)}</th>' for column in columns)
    rows = []
    for rule, (key, group, ok, total, scripts, verified) in zip(records, results):
        ratio = f"{ok}/{total}"
        full = sum(acceptance(test) == "all" for test in rule["tests"])
        cells = "".join(f"<td>{text}</td>" for text in (
            escape(group), f"{full}/{total}", link(ratio, revision, rule) if total else ratio, escape(scripts), escape(verified)))
        label = escape(arena_rule_label(key, group))
        rows.append(f'<tr><th scope="row" title="{escape(key)}"><code>{label}</code></th>{cells}</tr>')
    date = datetime.fromisoformat(data["timestamp"]).astimezone(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    recorded = f"https://github.com/Z3Prover/z3/blob/{revision}/lean/arena/results.json"
    legend = " ".join(
        f'<span><i class="swatch" style="background:{color}"></i>{status}</span>'
        for status, color in COLORS.items() if status != "NO CASE"
    )
    return f"""<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean Arena: Z3 inference rules</title>
<style>
  :root {{ color-scheme: light dark; }}
  body {{ font: 1rem system-ui, sans-serif; max-width: 70rem; margin: auto; padding: 1rem; }}
  .coverage {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(min(18rem, 100%), 1fr));
    gap: 1rem; margin: 0 0 1.5rem; }}
  .rule-group {{ background: #111827; color: #e5e7eb; padding: 1rem; border-radius: .5rem; }}
  .rule-group.wide {{ grid-column: 1 / -1; }}
  .rule-group h2 {{ margin: 0 0 .5rem; font-size: 1rem; }}
  .rule-group ul {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(5.5rem, 1fr));
    gap: .5rem; padding: 0; margin: 0; list-style: none; }}
  .rule {{ display: flex; flex-direction: column; align-items: center; text-align: center;
    overflow-wrap: anywhere; font-size: .8rem; }}
  .rule a {{ color: inherit; }}
  .legend {{ display: flex; flex-wrap: wrap; gap: .75rem; }}
  .swatch {{ display: inline-block; width: .75rem; height: .75rem; margin-right: .25rem;
    border-radius: 50%; border: 1px solid GrayText; }}
  .missed {{ background: #b91c1c; color: white; padding: 1rem; margin: 0 0 1rem; border-radius: .5rem; }}
  .missed a {{ color: inherit; }}
  .missed ul {{ margin: .5rem 0 0; }}
  .results {{ overflow-x: auto; }}
  table {{ width: 100%; border-collapse: collapse; }}
  .gaps th[scope=row] {{ width: 40%; font-weight: normal; }}
  .gaps td, .gaps th {{ vertical-align: top; }}
  th, td {{ text-align: left; padding: .5rem; border-bottom: 1px solid GrayText; }}
</style>
<main>
{missed_banner(records, revision)}{coverage_graphic(records, revision)}
<h1>Lean Arena: Z3 inference rules</h1>
<p>Measured {date}; <a href="{escape(recorded)}">results</a> recorded in Z3 revision
<code>{escape(revision[:12])}</code>.</p>
<p><strong>{accepted["all"]} of {cases} cases fully accepted by Lean</strong>, {accepted["some"]} in part,
{accepted["none"]} not at all. The cases target {targeted} of {len(results)} catalog rules.</p>
<p>{passed}/{cases} cases as expected: a case may record that Lean does not support its rule yet.</p>
{gap_table(records, revision)}
<p>Each disk is one inference rule: Lean scripts on the left, verified checker on the right.
Dots show observed case results.{" A red ring marks a case that missed its expectations." if passed < cases else ""}
A dashed disk means no rule step was observed. Hover over a disk or dot for its status; click a disk for
the rule's unit tests on GitHub, a dot for one test: its formula and what it expects.</p>
<p class="legend">{legend}</p>
<p>The case count measures pinned expectations, not support: a case that expects nothing yet records a
gap, so a rule can have all its cases as expected and still be UNSUPPORTED. The route columns show what the checkers accepted:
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
</main>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, help="lean/arena/results.json")
    parser.add_argument("--revision", required=True, help="the Z3 commit that has these results")
    args = parser.parse_args()
    print(page(json.loads(args.results.read_text(encoding="utf-8")), args.revision), end="")


if __name__ == "__main__":
    main()
