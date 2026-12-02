param([ValidateSet('baseline', 'validation')][string]$Phase = 'baseline')

$ErrorActionPreference = 'Stop'
$task = Get-Content -LiteralPath (Join-Path $env:SWARM_ROOT 'task.json') -Raw | ConvertFrom-Json
if ($task.waiting_for_integration) { exit 0 }
if ($Phase -eq 'validation') {
    $handoff = Get-Content -LiteralPath (Join-Path $task.output_directory 'handoff.json') -Raw | ConvertFrom-Json
    if (-not $handoff.has_patch) { exit 0 }
}
$prepared = if ($Phase -eq 'validation') { $task.prepared_validation } else { $task.prepared_checker }
if (-not $prepared.ready -or $prepared.source_sha -ne $task.source_sha) {
    throw "$Phase requires a successfully verified native checker."
}
$report = Join-Path $task.output_directory $Phase
New-Item -ItemType Directory -Force -Path $report | Out-Null

function WslPath([string]$Value) {
    $full = [IO.Path]::GetFullPath($Value)
    if ($full -notmatch '^[A-Za-z]:\\') { throw "Expected a local Windows path: $Value" }
    return '/mnt/' + $full.Substring(0, 1).ToLowerInvariant() + '/' + $full.Substring(3).Replace('\', '/')
}

$cases = @(Get-Content -LiteralPath $task.selected_cases -Raw | ConvertFrom-Json)
foreach ($inputCase in $cases) {
    $blob = & git -C $task.source_directory -c "safe.directory=$($task.source_directory)" hash-object "--path=$($inputCase.git_path)" -- $inputCase.source_path
    if ($LASTEXITCODE -ne 0 -or $blob.Trim() -ne $inputCase.git_blob) { throw 'Pinned benchmark input changed.' }
    $target = Join-Path $task.benchmark_corpus $inputCase.git_path
    New-Item -ItemType Directory -Force -Path (Split-Path -Parent $target) | Out-Null
    Copy-Item -LiteralPath $inputCase.source_path -Destination $target
}
$replay = WslPath (Join-Path $env:GITHUB_WORKSPACE 'pulse-control\fstar\tools\run_independent_incremental.py')
$corpus = WslPath $task.benchmark_corpus
$output = WslPath (Join-Path $report 'replay')
& wsl.exe --exec python3 $replay --checker $prepared.checker_wsl --corpus $corpus `
    --corpus-commit $task.source_sha --output $output --solver-timeout-ms 10000 `
    --case-timeout-seconds 120 --total-timeout-seconds 600 --memory-limit-mb 4096
if ($LASTEXITCODE -ne 0) { throw "$Phase incremental replay failed." }
$replayDirectory = Join-Path $report 'replay'
foreach ($name in @('summary.json', 'results.jsonl', 'selection.json')) {
    Copy-Item -LiteralPath (Join-Path $replayDirectory $name) -Destination (Join-Path $report $name)
}
$summary = Get-Content -LiteralPath (Join-Path $report 'summary.json') -Raw | ConvertFrom-Json
$selection = Get-Content -LiteralPath (Join-Path $report 'selection.json') -Raw | ConvertFrom-Json
if ($summary.sessions_completed -ne $selection.selected -or -not $summary.proof_verdicts -or $summary.proof_unknown) {
    throw "$Phase did not complete the pinned sessions with known UNSAT proof verdicts. See retained replay logs."
}
@{source_sha = $task.source_sha; phase = $Phase; tests = ($Phase -eq 'validation')} |
    ConvertTo-Json | Set-Content -LiteralPath (Join-Path $report 'build-passed.json') -Encoding utf8
if ($Phase -eq 'baseline') {
    $needsRepair = ($summary.proof_partial -gt 0 -or $summary.proof_reject -gt 0)
    "needs-repair=$($needsRepair.ToString().ToLowerInvariant())" | Out-File -LiteralPath $env:GITHUB_OUTPUT -Encoding utf8 -Append
    if (-not $needsRepair) {
        'No gap found in the pinned sample. The native incremental baseline is retained; no repair is claimed.' |
            Set-Content -LiteralPath (Join-Path $task.output_directory 'report.md') -Encoding utf8
    }
}
