#!/usr/bin/env python3
"""Render the public Lean Proof Checker page, lean-proof-checker.html, from the recorded lean/proof_checker/results.json."""

import argparse
from datetime import datetime, timezone
from html import escape
import json
from math import cos, pi, sin
from pathlib import Path
import re

from lean_proof_summary import PROOF_CHECKER_COLUMNS, proof_checker_results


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
    url = f"https://github.com/Z3Prover/z3/tree/{revision}/lean/python/data/proof_checker/rules/{path}"
    name = f' aria-label="{escape(label)}"' if label else ""
    return f'<a href="{escape(url)}"{name}>{content}</a>'


def case_status(test, route):
    states = set(test.get("observed", {}).get(route, {}).values())
    if "UNSOUND" in states:
        return "UNSOUND"
    if states == {"ACCEPT"}:
        return "ACCEPT"
    if states:  # one step that is not accepted stops the test
        return "FAIL" if "FAIL" in states else "UNSUPPORTED"
    return None


def is_accepted(test):
    """Whether every route that applies accepts the whole case. Independent of what its test.json expects."""
    return {case_status(test, route) for route in ("scripts", "verified")} - {None} == {"ACCEPT"}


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
    (r"uses a lemma of the nonlinear solver, which is not certified",
     "The Lean scripts have no proof of this lemma of Z3's nonlinear arithmetic solver"),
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
            stuck = stuck_step(rule, test, route)
            if status == "UNSUPPORTED" and stuck and stuck["outcome"] == "REJECTED":
                status = "FAIL"  # a PARTIAL observation does not say which
            angle = pi * ((n + .5) / len(dots) - .5)
            x, y = 32 + side * 22 * cos(angle), 31 + 22 * sin(angle)
            radius, ring = 2, ""
            if test["problems"]:
                radius = 3
                ring = f'<circle cx="{x:.2f}" cy="{y:.2f}" r="5" fill="none" stroke="#ef4444" stroke-width="1.5"/>'
            note = "; expectations not met" if test["problems"] else ""
            case = f'Case {i} ({test["name"]}), {name}: {status}{note}'
            parts.append(link(f'<g data-case="{escape(rule["slug"])}/{escape(test["name"])}" data-route="{route}" data-status="{status}"><title>{escape(case)}</title><circle cx="{x:.2f}" cy="{y:.2f}" r="{target:.2f}" fill-opacity="0"/>'
                              f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{radius}" fill="{COLORS[status]}"/>{ring}</g>',
                              revision, rule, test, case))
    label = f"<code>{key}</code>"
    parts.append(f'</svg>{link(label, revision, rule) if rule["tests"] else label}</li>')
    return "".join(parts)


def coverage_graphic(records, revision):
    return ('<figure class="coverage" aria-label="Unit tests by inference rule"><ul>\n'
            + "\n".join(rule_graphic(rule, revision) for rule in records) + "\n</ul></figure>")


def stuck_step(rule, test, route):
    """The first step of a unit test that a route does not accept, with the obstacle, or None."""
    for step in rule.get("instances", ()):
        result = step if route == "scripts" else step.get("verified")
        if step.get("test") != test["name"] or not result or result.get("outcome") in (None, "ACCEPTED"):
            continue
        detail = result.get("detail") or "none was recorded"
        explanation = step.get("explanation") or {}
        return dict(outcome=result["outcome"], claim=explanation.get("claim") or step["conclusion"],
                    given=explanation.get("given") or [],
                    reason=next((text for pattern, text in GAPS if re.search(pattern, detail)), detail[:400]))
    return None


def test_details(records):
    """{"SLUG/TEST": what the panel of a unit test shows}: its problem and, for each route, the step
    that stopped it, or None if the route accepts the test."""
    data = Path(__file__).resolve().parents[1] / "lean/python/data/proof_checker"
    meanings = {rule["key"]: rule["description"]  # newer than the one in the results
                for group in json.loads((data / "catalog.json").read_text(encoding="utf-8")) for rule in group["rules"]}
    details = {}
    for rule in records:
        for test in rule["tests"]:
            source = data / "rules" / rule["slug"] / test["name"] / "input.smt2"
            text = source.read_text(encoding="utf-8").strip() if source.is_file() else ""
            routes = [route for route in ("scripts", "verified") if case_status(test, route)]
            details[f'{rule["slug"]}/{test["name"]}'] = dict(
                rule=rule["key"], name=test["name"], description=test.get("description", ""),
                meaning=meanings.get(rule["key"]) or rule.get("description", ""), routes=len(routes),
                stuck={route: stuck_step(rule, test, route) for route in routes},
                input=text if len(text) <= 1500 else text[:1500] + "\n... (cut; the whole problem is on GitHub)")
    return details


def details_panel(records):
    data = json.dumps(test_details(records), ensure_ascii=False).replace("<", "\\u003c")
    script = (Path(__file__).parent / "lean_proof_checker_details.js").read_text(encoding="utf-8")
    return f"""<dialog id="case-details" aria-labelledby="case-title"></dialog>
<script type="application/json" id="case-data">{data}</script>
<script>
{script}</script>
"""


RECENT = 10  # pull requests shown at once; the older ones are folded


def progress_section(history):
    """A strip of the accepted and other unit tests after each pull request, newest first."""
    if not history:
        return ""
    longest = max(entry["total"] for entry in history)

    def count(number, noun):
        return f"{number} {noun}" + ("" if number == 1 else "s")

    def rules(keys):
        return ", ".join(f"<code>{escape(key)}</code>" for key in keys)

    def change(entry):
        if "change" not in entry:
            return "Start of the record"
        made, parts = entry["change"], []
        if made["lost"]:
            parts.append(f'<strong class="lost">no longer accepted: {escape(", ".join(made["lost"]))}</strong>')
        if made["newly_accepted"]:
            parts.append(f'{count(made["newly_accepted"], "older test")} now accepted')
        if made["added"]:
            parts.append(f'{count(made["added"], "test")} added, {made["added_accepted"]} accepted')
        if made["removed"]:
            parts.append(f'{count(made["removed"], "test")} removed')
        if made["rules_gained"]:
            parts.append(f'verified checker now accepts {rules(made["rules_gained"])}')
        return "; ".join(parts) or "No change in the unit tests"

    def item(entry):
        number, accepted = entry["pr"], entry["accepted"]
        other = entry["total"] - accepted
        segments = "".join(
            f'<span class="{kind}" style="flex-grow:{tests}" title="#{number}: {tests} {label}">{tests}</span>'
            for tests, kind, label in ((accepted, "accepted", "accepted"), (other, "other", "not accepted")) if tests)
        date = datetime.fromisoformat(entry["date"]).strftime("%b %d, %Y").replace(" 0", " ")
        return f"""<li><a href="https://github.com/Z3Prover/z3/pull/{number}">#{number}</a> <span class="note">{date}</span> {escape(entry["title"])}
<div class="strip" style="width:{45 * entry["total"] / longest:.1f}%" role="img" aria-label="{accepted} accepted, {other} not accepted">{segments}</div>
<div class="note">{change(entry)}</div></li>"""

    items = [item(entry) for entry in reversed(history)]
    older = "\n".join(items[RECENT:])
    older = f"<details><summary>{count(len(items) - RECENT, 'older pull request')}</summary><ul>\n{older}\n</ul></details>" if older else ""
    return f"""<h2 id="progress">Progress by upstream PR</h2>
<p>Unit tests after each merged pull request, newest first; a longer strip means more tests. New tests often record what
Lean cannot check yet, so the purple part can grow without anything getting worse.</p>
<div class="progress">
<p class="legend"><span><i class="swatch accepted"></i>accepted</span> <span><i class="swatch other"></i>not accepted</span></p>
<ul>
{chr(10).join(items[:RECENT])}
</ul>{older}
</div>
"""


def benchmark_section(benchmarks, records, revision):
    """The graphs of benchmarks.json: the rules in the verified proofs of whole benchmarks."""
    if not benchmarks:
        return ""
    tests = {rule["key"]: f"https://github.com/Z3Prover/z3/tree/{revision}/lean/python/data/proof_checker/rules/{rule['slug']}"
             for rule in records if rule["tests"]}
    data = json.dumps(dict(formats=benchmarks["formats"], labels=benchmarks.get("labels", {}), tests=tests), ensure_ascii=False).replace("<", "\\u003c")
    graphs = []
    for proofs in benchmarks["formats"]:
        families = proofs["families"].values()
        verified, total = sum(f["verified"] for f in families), sum(f["total"] for f in families)
        key, title = escape(proofs["key"]), escape(proofs["title"])
        graphs.append(f"""<h3>{title}: {verified} of {total} benchmarks verified</h3>
<svg class="graph" id="graph-{key}" role="group" aria-label="{title}"></svg>
<div id="details-{key}" aria-live="polite"></div>""")
    date = datetime.fromisoformat(benchmarks["timestamp"]).astimezone(timezone.utc).strftime("%Y-%m-%d")
    limit = benchmarks.get("lean_limit")
    limit = f", with {limit} seconds for each Lean check" if limit else ""
    script = (Path(__file__).parent / "lean_proof_checker_graph.js").read_text(encoding="utf-8")
    return f"""<h2 id="benchmarks">Whole benchmarks and the rules their verified proofs use</h2>
<p>Unlike the unit tests, these are complete SMT-LIB and F* problems, checked on {date} with Z3 revision
<code>{escape(benchmarks["revision"][:12])}</code>{limit}. A box is a family of benchmarks, colored from red (Lean verifies none) to green (all).
Lines show the rules in the proofs that Lean verified: a rule is closer to a family, and its line thicker, the more of the
family's verified proofs use it. Other rules may occur in proofs that Lean cannot check yet. Lean verifies no benchmark
of the families with a dashed border. Click a family for its benchmarks, a rule for the families that use it.</p>
{chr(10).join(graphs)}
<script type="application/json" id="graph-data">{data}</script>
<script>
{script}</script>
"""


def page(data, revision, benchmarks=None, history=None):
    """The page of data, the contents of results.json at the Z3 commit revision, and of benchmarks,
    those of benchmarks.json. history is the output of lean_proof_checker_history.py."""
    records = data["rows"]
    if not records:
        raise ValueError("the Lean Proof Checker results have no rules")
    # The page shows the unit tests: a rule without one is only named, among the gaps.
    tested = sorted((rule for rule in records if rule["tests"]), key=lambda rule: rule["key"])
    results = proof_checker_results(tested)
    graphic = coverage_graphic(tested, revision)
    cases = sum(row[3] for row in results)
    passed = sum(row[2] for row in results)
    accepted = sum(is_accepted(test) for rule in tested for test in rule["tests"])
    columns = [column for column in PROOF_CHECKER_COLUMNS if column != "Group"]
    columns.insert(1, "Accepted by Lean")
    headings = "".join(f'<th scope="col">{escape(column)}</th>' for column in columns)
    rows = []
    for rule, (key, _, ok, total, scripts, verified) in zip(tested, results):
        ratio = f"{ok}/{total}"
        full = sum(is_accepted(test) for test in rule["tests"])
        cells = "".join(f"<td>{text}</td>" for text in (
            f"{full}/{total}", link(ratio, revision, rule), escape(scripts), escape(verified)))
        rows.append(f'<tr><th scope="row"><code>{escape(key)}</code></th>{cells}</tr>')
    date = datetime.fromisoformat(data["timestamp"]).astimezone(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    recorded = f"https://github.com/Z3Prover/z3/blob/{revision}/lean/proof_checker/results.json"
    legend = " ".join(
        f'<span><i class="swatch" style="background:{color}"></i>{status}</span>'
        for status, color in COLORS.items() if status != "NO CASE"
    )
    return f"""<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean Proof Checker: Z3 inference rules</title>
<style>
  :root {{ color-scheme: light dark; }}
  body {{ font: 1rem system-ui, sans-serif; max-width: 70rem; margin: auto; padding: 1rem; }}
  .coverage {{ background: #111827; color: #e5e7eb; padding: 1rem; margin: 0 0 1.5rem; border-radius: .5rem; }}
  .coverage ul {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(6.5rem, 1fr));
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
  .coverage a:has([data-case]) {{ cursor: pointer; }}
  #case-details {{ max-width: 44rem; width: calc(100% - 2rem); max-height: 85vh; box-sizing: border-box; overflow: auto;
    background: #1f2937; color: #e5e7eb; border: 1px solid #6b7280; border-radius: .5rem; padding: 1rem 1.25rem; }}
  #case-details::backdrop {{ background: rgb(0 0 0 / .6); }}
  #case-details button {{ float: right; font: inherit; }}
  #case-details h2 {{ margin: 0 0 .5rem; font-size: 1.2rem; }}
  #case-details h3 {{ margin: 1rem 0 .25rem; font-size: 1rem; }}
  #case-details p {{ margin: .35rem 0; }}
  #case-details pre {{ background: #111827; padding: .5rem; margin: .35rem 0; border-radius: .25rem; white-space: pre-wrap;
    overflow-wrap: anywhere; }}
  #case-details a {{ color: #93c5fd; }}
  #case-details .good {{ color: #34d399; }}
  #case-details .bad {{ color: #d8b4fe; }}
  #case-details .obstacle {{ border-left: 3px solid #c084fc; padding-left: .5rem; }}
  .progress {{ background: #111827; color: #e5e7eb; padding: 1rem; border-radius: .5rem; }}
  .progress a {{ color: inherit; }}
  .progress ul {{ list-style: none; margin: 0; padding: 0; }}
  .progress li {{ padding: .7rem 0; border-top: 1px solid #374151; }}
  .progress .legend {{ margin: 0 0 .75rem; }}
  .progress .note {{ color: #9ca3af; font-size: .875rem; }}
  .progress .lost {{ color: #fca5a5; }}
  .progress .accepted {{ background: #047857; }}
  .progress .other {{ background: #9333ea; }}
  .strip {{ display: flex; gap: 2px; margin: .35rem 0; border-radius: 4px; overflow: hidden; }}
  .strip span {{ flex-basis: 0; min-width: 2rem; box-sizing: border-box; padding: 0 .5rem; color: white;
    font-size: .8rem; font-weight: 600; line-height: 1.15rem; }}
  .strip .other {{ text-align: right; }}
  .graph {{ width: 100%; height: auto; background: #111827; border-radius: .5rem; }}
  .graph text {{ font: 13px ui-monospace, monospace; fill: #e5e7eb; text-anchor: middle; pointer-events: none; }}
  .graph .family text {{ font-weight: 700; fill: #111827; }}
  .graph .family .note {{ font: 11px system-ui, sans-serif; }}
  .graph .node {{ cursor: pointer; }}
  .graph .dim {{ opacity: .1; }}
  .results {{ overflow-x: auto; }}
  table {{ width: 100%; border-collapse: collapse; }}
  .gaps th[scope=row] {{ width: 40%; font-weight: normal; }}
  .gaps td, .gaps th {{ vertical-align: top; }}
  th, td {{ text-align: left; padding: .5rem; border-bottom: 1px solid GrayText; }}
</style>
<main>
{missed_banner(records, revision)}{graphic}
<h1>Lean Proof Checker: Z3 inference rules</h1>
<p>Measured {date}; <a href="{escape(recorded)}">results</a> recorded in Z3 revision
<code>{escape(revision[:12])}</code>.</p>
<p><strong>{accepted} of {cases} cases accepted by Lean</strong>: every step got through each checker
that reads its rule. The cases are unit tests of {len(tested)} of the {len(records)} inference rules.</p>
{f"<p>Each of the other {cases - accepted} has a step that Lean cannot check yet. Click one of its dots above to see what stopped it.</p>" if accepted < cases else ""}
{'<p>See also the <a href="#benchmarks">whole benchmarks</a> that Lean verifies.</p>' if benchmarks else ""}
{progress_section(history)}{gap_table(records, revision)}
<p>Each disk is one inference rule with unit tests: Lean scripts on the left, verified checker on the right.
Dots show observed case results.{" A red ring marks a case that missed its expectations." if passed < cases else ""}
{"A dashed disk means no rule step was observed. " if "stroke-dasharray" in graphic else ""}Hover over a disk or dot for its status; click a disk for
the rule's unit tests on GitHub, a dot for one test: whether it got through, and if not, what stopped it.</p>
<p class="legend">{legend}</p>
<p>Each case records the result it should have today. "Cases as expected" counts the cases that had it,
so a rule that Lean does not support yet can have all its cases as expected. The route columns show what the checkers accepted:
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
{benchmark_section(benchmarks, records, revision)}{details_panel(tested)}</main>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, help="lean/proof_checker/results.json")
    parser.add_argument("--revision", required=True, help="the Z3 commit that has these results")
    parser.add_argument("--history", type=Path, help="output of lean_proof_checker_history.py")
    parser.add_argument("--benchmarks", type=Path, help="lean/proof_checker/benchmarks.json")
    args = parser.parse_args()
    benchmarks = json.loads(args.benchmarks.read_text(encoding="utf-8")) if args.benchmarks else None
    history = json.loads(args.history.read_text(encoding="utf-8")) if args.history else None
    print(page(json.loads(args.results.read_text(encoding="utf-8")), args.revision, benchmarks, history), end="")


if __name__ == "__main__":
    main()
