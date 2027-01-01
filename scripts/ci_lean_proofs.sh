#!/usr/bin/env bash
# Check Z3's native proofs in Lean: the per-rule Lean Proof Checker cases, the Lean reconstruction tests,
# the z3test proof script tests, and the Lean-certified Boolean and QF_LRA proof matrices.
# Optionally probe how far certification reaches on further benchmarks. Writes a Markdown summary
# (scripts/lean_proof_summary.py) for .github/workflows/lean-proofs.yml.
set -uo pipefail

usage() {
    cat <<'EOF'
Usage: scripts/ci_lean_proofs.sh [options]

Check Z3's native proofs in Lean against an existing build. Every check runs even if an
earlier one fails. The script exits nonzero if any check failed.

Options:
  --z3 PATH        z3 executable (default: build/z3). Its directory's python/ subdirectory
                   is put on PYTHONPATH.
  --z3test DIR     z3test checkout (default: z3test)
  --out DIR        output directory (default: $RUNNER_TEMP if set, otherwise lean-proof-out)
  --timeout SEC    per-benchmark timeout passed to proof_matrix.py (default: 30)
  --install-lean   install elan and the toolchain pinned in lean/lean-toolchain first
  --probe DIR      also run the boundary probe over the .smt2 files below DIR (repeatable):
                   both Lean cells, informational only. Inputs that are not certified do
                   not fail the run; a harness or configuration error does.
  --probe-timeout SEC       solver limit per probed benchmark (default: 10)
  --probe-lean-timeout SEC  reconstruction and Lean limit per probed benchmark (default: 20)
  --probe-jobs N   probe processes run in parallel (default: 2; each Lean check may use 8 GB)
  --probe-only     skip the gated checks and run only the probe (one CI job per corpus)
  --shard I/N      run only shard I of N, so that N jobs together run everything once: the
                   Lean reconstruction tests and the probed benchmarks are dealt round-robin
                   over the shards; the Lean Proof Checker and other gated checks run in shard 1
                   (default: 1/1)
  --jobs N         run the Lean reconstruction and Lean Proof Checker tests in up to N processes at once
                   (default: 1; each Lean check may use 8 GB)
  --merge DIR      run nothing: summarize the output directories of the shards of one run,
                   downloaded to DIR (repeatable). Pass the --probe and limit options the
                   shards ran with, so that the summary names the corpora and the limits.
  -h, --help       show this help

Writes to the output directory: lean-proof-summary.md (also appended to $GITHUB_STEP_SUMMARY,
except by a shard of several), lean-proof-matrix.jsonl, lean-proof-artifacts/, lean-proof-logs/,
lean-proof-checker.jsonl (one record per inference rule), and with --probe also lean-probe.jsonl and lean-probe/.

Environment: PYTHON selects the Python interpreter (default: python3).
Z3_LEAN_PROOF_CHECKER_DIR selects the rule catalog and fixtures (default: lean/python/data/proof_checker).
EOF
}

repo_dir="$(CDPATH='' cd -- "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
z3="build/z3" z3test="z3test" out="${RUNNER_TEMP:-lean-proof-out}" timeout=30 install_lean=0
probe_dirs=() probe_timeout=10 probe_lean_timeout=20 probe_jobs=2 probe_only=0
shard_index=1 shard_count=1 jobs=1 merge_dirs=()
while (( $# )); do
    case "$1" in
        --z3) z3="$2"; shift 2 ;;
        --z3test) z3test="$2"; shift 2 ;;
        --out) out="$2"; shift 2 ;;
        --timeout) timeout="$2"; shift 2 ;;
        --install-lean) install_lean=1; shift ;;
        --probe) probe_dirs+=("$2"); shift 2 ;;
        --probe-timeout) probe_timeout="$2"; shift 2 ;;
        --probe-lean-timeout) probe_lean_timeout="$2"; shift 2 ;;
        --probe-jobs) probe_jobs="$2"; shift 2 ;;
        --probe-only) probe_only=1; shift ;;
        --shard) shard_index="${2%%/*}" shard_count="${2#*/}"; shift 2 ;;
        --jobs) jobs="$2"; shift 2 ;;
        --merge) merge_dirs+=("$2"); shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) printf 'ci_lean_proofs.sh: unknown argument: %s\n' "$1" >&2; usage >&2; exit 2 ;;
    esac
done

abspath() { (CDPATH='' cd -- "$(dirname -- "$1")" && printf '%s/%s\n' "$(pwd -P)" "$(basename -- "$1")"); }
[[ -x "$z3" ]] || { printf 'ci_lean_proofs.sh: z3 executable not found: %s\n' "$z3" >&2; exit 2; }
[[ "$shard_index" =~ ^[0-9]+$ && "$shard_count" =~ ^[0-9]+$ ]] && (( 1 <= shard_index && shard_index <= shard_count )) \
    || { printf 'ci_lean_proofs.sh: --shard expects I/N with 1 <= I <= N\n' >&2; exit 2; }
[[ "$jobs" =~ ^[1-9][0-9]*$ && "$probe_jobs" =~ ^[1-9][0-9]*$ ]] \
    || { printf 'ci_lean_proofs.sh: --jobs and --probe-jobs expect a positive number\n' >&2; exit 2; }
for dir in ${merge_dirs[@]+"${merge_dirs[@]}"}; do
    [[ -d "$dir" ]] || { printf 'ci_lean_proofs.sh: shard output directory not found: %s\n' "$dir" >&2; exit 2; }
done
[[ -d "$z3test/scripts/proofs" ]] || { printf 'ci_lean_proofs.sh: not a z3test checkout: %s\n' "$z3test" >&2; exit 2; }
(( probe_only && ! ${#probe_dirs[@]} )) && { echo 'ci_lean_proofs.sh: --probe-only requires --probe' >&2; exit 2; }
for dir in ${probe_dirs[@]+"${probe_dirs[@]}"}; do
    [[ -d "$dir" ]] || { printf 'ci_lean_proofs.sh: probe directory not found: %s\n' "$dir" >&2; exit 2; }
done
mkdir -p "$out"
z3="$(abspath "$z3")" z3test="$(abspath "$z3test")" out="$(abspath "$out")"

if (( install_lean && ! ${#merge_dirs[@]} )); then
    curl --proto '=https' --tlsv1.2 -sSf https://elan.lean-lang.org/elan-init.sh -o "$out/elan-init.sh"
    sh "$out/elan-init.sh" -y --no-modify-path --default-toolchain none
    "$HOME/.elan/bin/elan" toolchain install "$(< "$repo_dir/lean/lean-toolchain")"
    [[ -n "${GITHUB_PATH:-}" ]] && echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
    export PATH="$HOME/.elan/bin:$PATH"
fi

# Build the Lean project once, before any check runs, and let no check build it again: a build
# that finds nothing to do still costs every Lean check a lake run, and the processes that check
# at once (--jobs, --probe-jobs) would otherwise build in one project directory concurrently.
# If it fails, the checks build as they would alone and report the failure themselves.
if (( ! ${#merge_dirs[@]} )) && "$repo_dir/scripts/check_lean.sh"; then
    export Z3_LEAN_SKIP_BUILD=1
fi

python_dir="$(dirname "$z3")/python"
export Z3_EXE="$z3" Z3_SOURCE="$repo_dir" PYTHONPATH="$python_dir${PYTHONPATH:+:$PYTHONPATH}"
artifacts="$out/lean-proof-artifacts" matrix="$out/lean-proof-matrix.jsonl" lean="$z3test/regressions/proofs/lean"
probe_out="$out/lean-probe" probe_matrix="$out/lean-probe.jsonl" logs="$out/lean-proof-logs"
checks="$logs/checks.tsv" summary_file="$out/lean-proof-summary.md" proof_checker="$out/lean-proof-checker.jsonl"
rm -rf "${out:?}/lean-proof-artifacts" "${out:?}/lean-probe" "${out:?}/lean-proof-logs"
rm -f "$matrix" "$probe_matrix" "$summary_file" "$proof_checker"
mkdir -p "$logs"

py="${PYTHON:-python3}" rows="" failed=0 count=0
# check NAME KIND gate|probe COMMAND...: run one check, keep its output in a log for the summary,
# and record it in the check list. A gating check fails the run on any nonzero exit status. The
# probe exits 1 whenever an input is not certified, its normal outcome; a higher status is an error.
check() {
    local name="$1" kind="$2" role="$3" start=$SECONDS rc log; shift 3
    count=$(( count + 1 )); log="$logs/check-$count-$kind.log"
    [[ -n "${GITHUB_ACTIONS:-}" ]] && echo "::group::$name"
    printf '\n===== %s\n$ %s\n' "$name" "$*"
    (cd "$repo_dir" && "$@") 2>&1 | tee "$log"; rc=${PIPESTATUS[0]}
    [[ -n "${GITHUB_ACTIONS:-}" ]] && echo "::endgroup::"
    printf '%s\t%s\t%s\t%d\t%d\t%s\n' "$name" "$kind" "$role" "$rc" "$(( SECONDS - start ))" "$log" >> "$checks"
    if (( rc == 0 )) || [[ "$role" == probe && $rc == 1 ]]; then
        rows+="| $name | pass | $(( SECONDS - start ))s |"$'\n'
    else
        rows+="| $name | **FAIL** (exit $rc) | $(( SECONDS - start ))s |"$'\n'; failed=1
        [[ -n "${GITHUB_ACTIONS:-}" ]] && echo "::error::$name failed (exit $rc)"
    fi
}

# probe_part LIST: run both Lean cells over one benchmark list of the probe; print its log when done.
# A benchmark whose proof-free run timed out is not run again with proofs, where z3test supports it.
probe_part() {
    local list="$1" base="${1%.txt}" rc
    # shellcheck disable=SC2086  # probe_skip is one option or none
    "$py" "$z3test/scripts/proofs/proof_matrix.py" --z3 "$Z3_EXE" --z3-source "$Z3_SOURCE" $probe_skip \
        --lean --cells legacy-proof-object,smt-clause-log-nopp --timeout "$probe_timeout" \
        --lean-timeout "$probe_lean_timeout" --lean-artifacts "$base.artifacts" --out "$base.jsonl" \
        "$list" > "$base.log" 2>&1
    rc=$?
    echo "$rc" > "$base.rc"
    printf -- '--- %s (exit %d)\n' "$(< "$base.label")" "$rc"
    cat "$base.log"
}

# probe: deal the benchmarks below the probe directories round-robin, first over the shards and
# then over 4 lists per parallel process of this shard, and run the lists, probe_jobs at a time.
# Neighbouring benchmarks of one family tend to cost alike, and a logic's benchmarks are
# neighbours; dealing them out keeps one slow logic from setting the length of the run.
probe() {
    local dir i n status=0 rc all="$probe_out/all.txt"
    mkdir -p "$probe_out"
    for dir in "${probe_dirs[@]}"; do
        find "$(abspath "$dir")" -name '*.smt2' -type f | LC_ALL=C sort
    done > "$all"
    [[ -s "$all" ]] || { echo "no .smt2 files below the probe directories" >&2; return 2; }
    n=$(( probe_jobs * 4 ))
    awk -v shard="$shard_index" -v shards="$shard_count" -v lists="$n" -v dir="$probe_out" '
        (NR - 1) % shards == shard - 1 { print > (dir "/part-" (int((NR - 1) / shards) % lists) ".txt") }' "$all"
    for (( i = 0; i < n; i++ )); do
        [[ -s "$probe_out/part-$i.txt" ]] || continue
        printf 'shard %d/%d, list %d: %d benchmarks\n' "$shard_index" "$shard_count" "$i" \
            "$(wc -l < "$probe_out/part-$i.txt")" > "$probe_out/part-$i.label"
    done
    probe_skip=""
    grep -q -e '--skip-after-reference-timeout' "$z3test/scripts/proofs/proof_matrix.py" \
        && probe_skip="--skip-after-reference-timeout"
    export -f probe_part
    export py z3test probe_timeout probe_lean_timeout probe_skip
    for (( i = 0; i < n; i++ )); do
        [[ -s "$probe_out/part-$i.txt" ]] && printf '%s\n' "$probe_out/part-$i.txt"
    done | xargs -P "$probe_jobs" -n 1 bash -c 'probe_part "$1"' _
    for (( i = 0; i < n; i++ )); do
        [[ -s "$probe_out/part-$i.txt" ]] || continue
        rc="$(cat "$probe_out/part-$i.rc" 2>/dev/null || echo 2)"
        (( rc > status )) && status=$rc
        cat "$probe_out/part-$i.jsonl" >> "$probe_matrix" 2>/dev/null
    done
    return "$status"
}

# Lean Proof Checker's unittest setup runs the whole campaign, so run this suite only once, on shard 1.
proof_checker_tests() {
    Z3_LEAN_PROOF_CHECKER_JOBS="$jobs" Z3_LEAN_PROOF_CHECKER_RESULTS="$proof_checker" \
        "$py" -m unittest discover -s lean/python -p lean_proof_checker_tests.py -v || return $?
    if [[ ! -s "$proof_checker" ]]; then
        echo "Lean Proof Checker did not produce per-rule results" >&2
        return 1
    fi
}

# reconstruction_tests: run this shard's Lean reconstruction tests in `jobs` processes, each its
# own shard of shard_count * jobs, and print their logs in order once all are done.
reconstruction_tests() {
    local i status=0 rc pids=() total=$(( shard_count * jobs )) first=$(( (shard_index - 1) * jobs + 1 ))
    local args=(scripts/unittest_shard.py -s lean/python -p 'test_proof_to_lean*.py')
    if (( jobs == 1 )); then
        "$py" "${args[@]}" --shard "$shard_index/$shard_count"
        return
    fi
    for (( i = 0; i < jobs; i++ )); do
        "$py" "${args[@]}" --shard "$(( first + i ))/$total" > "$logs/reconstruction-$i.out" 2>&1 &
        pids+=($!)
    done
    for (( i = 0; i < jobs; i++ )); do
        wait "${pids[$i]}"; rc=$?
        (( rc > status )) && status=$rc
        cat "$logs/reconstruction-$i.out"; rm -f "$logs/reconstruction-$i.out"
    done
    return "$status"
}

# merge: combine the output directories of the shards into this directory's check list, logs and
# records. A check that several shards ran is one row: its worst exit status, its longest time
# (the shards ran at once), and the shards' logs one after the other. Prints the fallback rows of
# the check table; exits 1 if a check failed.
merge() {
    "$py" - "$logs" "$matrix" "$probe_matrix" "$proof_checker" "${merge_dirs[@]}" <<'PYTHON'
import sys
from pathlib import Path

logs, matrix, probe, proof_checker = (Path(a) for a in sys.argv[1:5])
checks = {}
for shard in map(Path, sys.argv[5:]):
    tsv = shard / "lean-proof-logs" / "checks.tsv"
    for line in tsv.read_text(encoding="utf-8").splitlines() if tsv.is_file() else []:
        fields = line.split("\t")
        if len(fields) < 5:
            continue
        name, kind, role, code, seconds = fields[:5]
        check = checks.setdefault(name, {"kind": kind, "role": role, "exit": 0, "seconds": 0, "logs": []})
        check["exit"] = max(check["exit"], int(code))
        check["seconds"] = max(check["seconds"], int(seconds))
        if len(fields) > 5 and fields[5]:
            log = shard / "lean-proof-logs" / Path(fields[5]).name
            if log.is_file():
                check["logs"].append(log)
    for target in (matrix, probe, proof_checker):
        if (shard / target.name).is_file():
            with target.open("a", encoding="utf-8") as stream:
                stream.write((shard / target.name).read_text(encoding="utf-8"))
if any(check["role"] == "gate" for check in checks.values()) and not proof_checker.is_file():
    name = "Lean Proof Checker inference rule tests"
    if name not in checks or checks[name]["exit"] == 0:
        print("ci_lean_proofs.sh: Lean Proof Checker results missing from shard artifacts", file=sys.stderr)
        checks[name] = {"kind": "proof_checker", "role": "gate", "exit": 1, "seconds": 0, "logs": []}
failed = 0
with (logs / "checks.tsv").open("w", encoding="utf-8") as tsv:
    for count, (name, check) in enumerate(checks.items(), 1):
        log = logs / ("check-%d-%s.log" % (count, check["kind"]))
        log.write_text("".join(p.read_text(encoding="utf-8", errors="replace") for p in check["logs"]),
                       encoding="utf-8")
        tsv.write("%s\t%s\t%s\t%d\t%d\t%s\n" % (name, check["kind"], check["role"], check["exit"],
                                                 check["seconds"], log))
        bad = check["exit"] != 0 and (check["role"] != "probe" or check["exit"] != 1)
        failed |= bad
        print("| %s | %s | %ds |" % (name, "**FAIL** (exit %d)" % check["exit"] if bad else "pass",
                                     check["seconds"]))
if not checks:
    print("ci_lean_proofs.sh: no check list found in the shard directories", file=sys.stderr)
    failed = 1
sys.exit(failed)
PYTHON
}

if (( ${#merge_dirs[@]} )); then
    rows="$(merge)"$'\n' || failed=1
elif (( ! probe_only )); then
    if (( shard_index == 1 )); then
        check "Lean Proof Checker inference rule tests" proof_checker gate proof_checker_tests
    fi
    check "Lean reconstruction tests" unittest gate reconstruction_tests
fi
if (( ! ${#merge_dirs[@]} && ! probe_only && shard_index == 1 )); then
    check "z3test proof script tests" unittest gate \
        "$py" -m unittest discover -s "$z3test/scripts/proofs" -p 'test_proof*.py' -v
    check "Lean-certified Boolean matrix (legacy proof object)" matrix gate \
        "$py" "$z3test/scripts/proofs/proof_matrix.py" --z3 "$Z3_EXE" --z3-source "$Z3_SOURCE" \
            --lean --cells legacy-proof-object --timeout "$timeout" \
            --lean-artifacts "$artifacts" --out "$matrix" \
            "$lean"/boolean_*.smt2 "$lean/unit_resolution.smt2"
    check "Lean-certified QF_LRA matrix (clause log)" matrix gate \
        "$py" "$z3test/scripts/proofs/proof_matrix.py" --z3 "$Z3_EXE" --z3-source "$Z3_SOURCE" \
            --lean --cells smt-clause-log-nopp --timeout "$timeout" \
            --lean-artifacts "$artifacts" --out "$matrix" \
            "$lean"/lra_*.smt2
fi
if (( ${#probe_dirs[@]} && ! ${#merge_dirs[@]} )); then
    check "Boundary probe" probe probe probe
fi

summary_args=(--checks "$checks" --source "$repo_dir" --z3test "$z3test" --gate "$matrix" --proof-checker "$proof_checker")
summary_args+=(--context "z3 $(git -C "$repo_dir" rev-parse --short=12 HEAD 2>/dev/null || echo '(unknown commit)'), $("$z3" --version 2>/dev/null | head -1)")
summary_args+=(--context "z3test $(git -C "$z3test" rev-parse --short=12 HEAD 2>/dev/null || echo '(unknown commit)'), Lean $(< "$repo_dir/lean/lean-toolchain")$( (( probe_only )) || echo ", gate solver limit ${timeout}s")")
if (( ${#probe_dirs[@]} )); then
    summary_args+=(--probe "$probe_matrix" --probe-timeout "$probe_timeout" --probe-lean-timeout "$probe_lean_timeout")
    for dir in "${probe_dirs[@]}"; do
        dir="$(abspath "$dir")"
        case "$dir/" in
            "$z3test"/*) label="z3test ${dir#"$z3test"/}" ;;
            "$repo_dir"/*) label="z3 ${dir#"$repo_dir"/}" ;;
            *) label="$dir" ;;
        esac
        summary_args+=(--corpus "$label=$dir")
    done
fi
if [[ -n "${GITHUB_RUN_ID:-}" ]]; then
    summary_args+=(--artifacts-url "${GITHUB_SERVER_URL:-https://github.com}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID}#artifacts")
fi
if ! "$py" "$repo_dir/scripts/lean_proof_summary.py" "${summary_args[@]}" > "$summary_file"; then
    [[ -n "${GITHUB_ACTIONS:-}" ]] && echo "::warning::the detailed Lean proof summary failed; reporting the check table only"
    printf '## Lean proof checks\n\n| check | result | time |\n| --- | --- | --- |\n%s' "$rows" > "$summary_file"
fi
printf '\n'; cat "$summary_file"
# A shard's summary covers part of the run; the job that merges the shards reports the whole.
(( shard_count == 1 )) && [[ -n "${GITHUB_STEP_SUMMARY:-}" ]] && cat "$summary_file" >> "$GITHUB_STEP_SUMMARY"
exit $failed
