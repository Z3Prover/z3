"""Record which rules the Lean-verified proofs of whole benchmarks use, for lean-proof-checker.html.

    python3 lean_proof_checker_benchmarks.py ARCHIVE... --revision SHA --timestamp TIME

ARCHIVE is a lean-shard-probe-* artifact (.zip) of the nightly's Lean boundary probe, SHA and TIME
the Z3 commit and the start of that run. It writes lean/proof_checker/benchmarks.json, without the graph's
layout, which scripts/lean_proof_checker_layout.mjs adds.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path, PurePosixPath
import warnings
import zipfile

import lean_proof_checker
import proof_certificate
import proof_clause_log

FORMATS = (("smt-clause-log-nopp", "Newer proof format (clause log)"),
           ("legacy-proof-object", "Older proof format (proof object)"))
# Rules whose name in the log misleads: the name and the explanation that the page shows.
LABELS = {"log nla-unsupported": [
    "nla (no evidence from Z3)",
    "A lemma of Z3's nonlinear arithmetic solver that Z3 logs as nla-unsupported, because it has no evidence for it "
    "in a form it can write down. The Lean exporter looks for its own evidence, and rejects a proof that relies on "
    "a lemma without any."]}
OUTPUT = Path(__file__).resolve().parents[1] / "proof_checker" / "benchmarks.json"


def log_rules(text):
    """{rule: steps} of a clause log, under the names of catalog.json."""
    entries = proof_clause_log._sexpressions(text)
    hints = {entry[1]: entry[3] for entry in entries if entry[0] == "define-const" and entry[2] == "Proof"}
    definitions = {entry[1]: entry[3] for entry in entries if entry[0] == "define-const"}
    rules = Counter()
    for entry in entries:
        if entry[0] not in ("assume", "infer"):
            continue
        # The trimmer appends the numbers of the clauses a step depends on.
        if isinstance(entry[-1], str) and isinstance(hints.get(entry[-1]), list) and hints[entry[-1]][0] == "deps":
            entry = entry[:-1]
        if entry[0] == "assume" or entry[-1] == "rup" or entry[-1] in hints:
            rules[lean_proof_checker._log_row(entry, definitions)] += 1
    return dict(sorted(rules.items()))


def verified_rules(record, archive):
    """(rules, note) of a verified proof. A clause log is reduced to the steps the proof needs, if Z3
    can trim it."""
    if record["cell"] == "legacy-proof-object":
        return dict(sorted(record["rules"].items())), ""
    directory = "lean-probe/" + record["artifacts"].split("/lean-probe/", 1)[1]
    core = directory + "/clause-core.log"
    if core in archive.namelist():
        return log_rules(archive.read(core).decode()), ""
    text = archive.read(directory + "/clause.log").decode()
    proof_clause_log._TRIM_THRESHOLD = 0  # the exporter does not trim a short log
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        core = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), text, 60, 4096)
    return log_rules(str(core)), "from the whole log, some steps may not be needed" if core is text else ""


def benchmarks(path):
    """([(format, family, [name, status, rules or None, note])], {limit in seconds of a Lean check
    that timed out}) of one archive."""
    rows, limits, cells = [], set(), dict(FORMATS)
    with zipfile.ZipFile(path) as archive:
        name = next(name for name in archive.namelist() if name.endswith("lean-probe.jsonl"))
        for line in archive.read(name).decode().splitlines():
            record = json.loads(line)
            if record["cell"] not in cells:
                continue
            verified = record["status"] == "lean-verified"
            if record.get("error") == "Lean checking timed out":
                limits.add(round(record["check_time"]))
            family = "F*" if record["logic"] == "logic_unknown" else record["logic"]
            rules, note = verified_rules(record, archive) if verified else (
                None, " ".join((record.get("error") or "").split())[:160])
            rows.append((record["cell"], family, [
                PurePosixPath(record["benchmark"]).name, record["status"], rules, note]))
    return rows, limits


def collect(rows):
    formats = []
    for cell, title in FORMATS:
        families = {}
        for _, family, benchmark in sorted(row for row in rows if row[0] == cell):
            families.setdefault(family, []).append(benchmark)
        formats.append(dict(key=cell, title=title, families={
            family: dict(total=len(items), verified=sum(item[2] is not None for item in items),
                         rules=dict(sorted(Counter(rule for item in items for rule in item[2] or ()).items())),
                         benchmarks=items)
            for family, items in families.items()}))
    return formats


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("archives", nargs="+", type=Path)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--timestamp", required=True)
    args = parser.parse_args()
    with ProcessPoolExecutor(4) as pool:
        parts = list(pool.map(benchmarks, args.archives))
    rows = [row for part, _ in parts for row in part]
    limits = set().union(*(limits for _, limits in parts))
    data = dict(timestamp=args.timestamp, revision=args.revision, lean_limit=max(limits, default=None),
                labels=LABELS, formats=collect(rows))
    OUTPUT.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
