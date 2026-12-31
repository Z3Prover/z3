param([ValidateSet('baseline', 'validation')][string]$Phase = 'baseline')

$ErrorActionPreference = 'Stop'
$task = Get-Content -LiteralPath (Join-Path $env:SWARM_ROOT 'task.json') -Raw | ConvertFrom-Json
if ($task.waiting_for_integration) { exit 0 }
if ($Phase -eq 'validation') {
    $handoff = Get-Content -LiteralPath (Join-Path $task.output_directory 'handoff.json') -Raw | ConvertFrom-Json
    if (-not $handoff.has_patch) { exit 0 }
}

function WslPath([string]$Value) {
    $full = [IO.Path]::GetFullPath($Value)
    if ($full -notmatch '^[A-Za-z]:\\') { throw "Expected a local Windows path: $Value" }
    return '/mnt/' + $full.Substring(0, 1).ToLowerInvariant() + '/' + $full.Substring(3).Replace('\', '/')
}

$tool = Join-Path $env:GITHUB_WORKSPACE 'pulse-control\fstar\tools\run_swarm_scope.py'
& wsl.exe --exec python3 (WslPath $tool) --root (WslPath $env:SWARM_ROOT) `
    --source (WslPath $task.source_directory) --corpus (WslPath $task.corpus_directory) --phase $Phase
if ($LASTEXITCODE -ne 0) { throw "$Phase scope replay failed; see retained scope and replay logs." }
if ($Phase -eq 'baseline') {
    $selection = Get-Content -LiteralPath (Join-Path $task.output_directory 'repair-selection.json') -Raw | ConvertFrom-Json
    "needs-repair=$($selection.needs_repair.ToString().ToLowerInvariant())" |
        Out-File -LiteralPath $env:GITHUB_OUTPUT -Encoding utf8 -Append
}
