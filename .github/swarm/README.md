# Pulse checker swarm

Control and task source: `Z3Prover/z3:feat/fstar-independent-proof-checker`.
Worker execution: all four Windows runners made available to `Z3Prover/z3`.
`NikolajBjorner/z3` hosts only the public dashboard. No source changes are
integrated by workers. The older fork source is not used as a checker baseline.

## Dashboard

Open **https://nikolajbjorner.github.io/z3/** after deployment. It polls public
Actions metadata every five minutes and shows worker jobs, active steps, recent
rounds and links to artifacts. It also reads sanitized machine analysis from the
upstream data-only `pulse-swarm-reports` branch, without browser authentication.
It never fetches tokens, prompts, transcripts or raw agent reports.
Public API limits are shared by clients on the same IP address.
Runner service online/offline state requires an admin API and is deliberately
shown as unknown when no swarm job is active, not guessed from past jobs.

### Failure and rule analysis

The outcome cards distinguish no patch, failed full verification and measured
candidate improvement. F* failures include the allowlisted module/line and a
failure category; links show the pinned base, not an uncommitted candidate.
Filter the unchecked-obligation section by family, benchmark or judgement shape.
Expand a family and then an example for its query ordinal, representative
document-node index, occurrence count, input SHA-256 and source link.
`obligation` diagnostics encode family, **occurrence count**, first node and lossy
judgement fingerprint; the count is not a query ordinal. Attribution requires
complete query accounting, matching UNSAT diagnostic blocks and pending totals.
Timeouts/unknowns and missing diagnostics are explicit, not treated as ACCEPT.
Wrappers such as `nnf-neg` may depend on the same underlying gap: family counts
are neither counts of missing implementations nor independent root causes.

For a thorough investigation, download the run artifact and use the exact source
SHA and original benchmark bytes. Inspect `scope/replay/results.jsonl` and the
corresponding `logs/*.stderr`, then the selected benchmark's `baseline/replay`
and `validation/replay`. Compare identical query ordinals and pending groups;
inspect native translation, semantic checker guards, binder/sort side conditions
and resource limits before concluding that a new rule is needed. Derive a
semantic lemma/certificate and add positive plus malformed/negative tests.
Agent obstacle categories and next steps are explicitly unverified hypotheses;
the detailed conditions, commands and experiments remain in `report.md` and logs.
An experimental ACCEPT is not a validated improvement. A rule-family improvement
requires fresh full verification/tests, same-input non-regressing replay, fewer
pending obligations and a matching reduction in that family's diagnostics.
Successful candidates are still proposals, not independently certified changes.

Before inference, trusted control code captures `baseline-analysis.json` inside
the immutable `pulse-swarm-accepted-<lane>` artifact. After validation it creates
the constrained `pulse-swarm-analysis-<lane>` artifact. A hosted non-AI job reads
only these artifacts, rejects unexpected files/pins/lanes/attempts, cross-checks
successful validation steps and publishes JSON to `pulse-swarm-reports` with a
non-force update. Only this publisher receives `contents: write`; resolve and
self-hosted worker jobs explicitly retain `contents: read`. The reusable caller
delegates that maximum permission, but no write token reaches agent inference.
The publisher's token is repository-wide: trusted code enforces the data-branch
restriction. No new secret, inference call, worker dispatch or source integration
is involved. Reporting failures do not relax any checker gate.

`latest.json` never moves backwards to an older run/attempt. `index.json` lists
the most recent 20 analyses; per-attempt `runs/<run>-<attempt>.json` files remain
available. Data identifies source, control and report-generator commits.
Historical backfills are labeled: their baseline analysis was reconstructed from
retained artifacts, not archived before inference. The page labels a snapshot
from a different activity round, and reporting outages do not block live activity.
Sanitized data does not replace the full patches/logs: their 30-day artifact
retention still applies, so archive candidates needed for longer investigations.

## Operation

The upstream `pulse-swarm-workers.yml` calls `pulse-swarm-execute.yml` from the
same immutable dispatch commit. Manual dispatch works on the feature branch.
Work requires approved `expected_source_sha` and `expected_control_sha` inputs.
Before checkout or runner assignment, the hosted coordination job rejects missing
pins, non-manual or non-feature-branch dispatches, or a dispatch SHA different from the approved
control SHA. It resolves checker source only by its approved immutable SHA and
selects exact retained public report attempts from `Z3Prover/z3`, and pins the
public `Z3Prover/z3test` corpus. There is no dependency on `Z3Prover/bench` or a
private-repository credential. Missing reports require a fresh public baseline.
The F* build query logs are stored in `Z3Prover/z3test` under
`regressions/fstar-checker/fstar-build`; replay
their incremental command streams with the checker's interactive mode.
Every worker consumes
that same plan, in an isolated checkout with its own build directory. This
design keeps control on the feature branch without a cross-repository write
token. The upstream `pulse-swarm.yml` additionally validates plans on pushes
to the feature branch and on manual dispatch; it is not the hourly trigger.

| Lane | Dedicated runner label | Focus |
| --- | --- | --- |
| fstar-1 | pulse-swarm-fstar-1 | F* benchmark shard 1 on CPC-nbjor-HZLBA |
| fstar-2 | pulse-swarm-fstar-2 | F* benchmark shard 2 on CPC-nbjor-EIJKW |
| fstar-3 | pulse-swarm-fstar-3 | F* benchmark shard 3 on CPC-nbjor-NH19N |
| fstar-4 | pulse-swarm-fstar-4 | F* benchmark shard 4 on CPC-nbjor-3BRFU |

Every lane targets missing semantic arguments in PARTIAL proofs from the vendored F* query
logs, rather than investigating a separate QF_BV or QF_FF corpus. The harness
sorts the tracked `.smt2` paths and assigns them round-robin to four disjoint
shards. `benchmark-selection.json` records the pinned source, original Git blob
hashes and assigned input paths. Every uncached input in that manifest is included
in the scope replay, rather than stopping at the first PARTIAL proof. The existing
ten-minute scan budget is shared fairly among the remaining inputs, with the same
120-second per-input ceiling, 10-second solver timeout and 4-GiB memory limit.
Timeouts, errors, unknown results and exhausted-budget inputs remain explicit;
none can become an ACCEPT skip. `scope/summary.json` separates fresh attempts from
historical skips. Full input command counts must match the observed query stream.
Exactly one completed PARTIAL benchmark is selected and replayed again, preserving
its original bytes, full interactive context, query ordinals and pending counts.
Only a reproducible PARTIAL benchmark can authorize inference. The agent and final
candidate validation use that one fixed benchmark, not another sample.

Each worker resolves its latest `pulse-swarm-accepted-<lane>` artifact when it starts,
so queued rounds can consume their predecessor's results. Complete ACCEPT receipts
are archived before inference in a separate immutable artifact, never restored from
agent-editable handoffs. They require at least one UNSAT check, every input query
completed, every UNSAT verdict ACCEPT and no unknown results or pending obligations.
Original inputs stay in the immutable Git corpus. Receipts retain input SHA-256/Git
blob, checker binary/source identities, query counts and a digest of the measured row.
Reuse requires matching bytes, tracked checker/build/replay sources and configuration,
plus the actual F*, OCaml, Zarith and C++ driver fingerprints. Workflow-only source
revisions do not discard matching receipts; checker/protocol/toolchain changes do.
Each active round carries the ledger forward for another 30 days. Missing, expired
or mismatched archives cause fresh attempts, never assumed ACCEPT results. Candidate
results cannot enter this archive until integrated and measured as a pinned baseline.

Worker rounds do not wait for an entire previous round to finish. The hosted
coordinator queues each lane independently; an idle runner starts immediately,
while work for a busy runner stays queued. Keep exactly one runner service per
machine, with its dedicated label: GitHub's runner queue serializes jobs on that
machine without cancelling pending work. At most four worker jobs run concurrently.
Do not dispatch another copy of a round already queued for the same revision.

An explicitly approved manual dispatch can set `repeat_until_complete=true`.
The hosted continuation job reads the projected immutable round report and actual
Jobs gates, then dispatches one successor with the SAME source/control pins.
Its separate token has Actions write only, not Contents write or inference access.
It pauses for missing evidence, preparation/reproduction/inference failure,
changed control HEAD, another active/queued round, or a verified candidate awaiting
integration. Routine no-patch attempts rotate targets and continue. Zero observed
PARTIAL results is not completion if UNKNOWN, TIMEOUT, REJECT or incomplete traces
remain. The CLI monitor corrects confirmed pauses; it is not needed for routine
continuation and never grants itself wider bounds or automatic integration.

Work jobs have a 270-minute overall limit: up to 90 minutes to build/verify the
pinned native baseline without inference, up to 15 minutes for full-scope replay and target reproduction, at most 40 minutes of agent
execution, and up to 90 minutes for fresh-cache candidate verification/tests and
the same-query replay. These step limits share the overall job limit; they are
not additive allocations. Failed preparation
or an unsuccessful obligation-free interactive smoke check prevents inference.
Z3 builds disable unit-test executables and API examples, including OCaml
build-time binding tests. Fresh F* verification, the native checker smoke check,
benchmark replay, and candidate checker validation remain required.
Each worker builds Z3 only once, inside WSL: the installed Linux executable is
selected explicitly for Linux F* verification/extraction, and the same installation's
static library and OCaml bindings are linked into the checker. No Windows Z3 build
or Windows F* installation is used. Linux F* 2026.10.25 and PowerShell 7.7.0 are
bootstrapped from SHA-256-verified portable archives into the private job workspace.
Portable tools use a securely allocated per-job directory under WSL's native
`/var/tmp`, not volatile `/tmp`. It survives WSL idle shutdowns and is removed at
job cleanup. F* extraction, checker outputs and retained reports stay in the
isolated Windows job directory, accessed through its WSL mount.
Portable tools remain job-local, but C++ build/install state now persists under
`/var/tmp/pulse-swarm-cache-v1/<lane>/<context>/z3` at a stable absolute path.
A frozen pre-agent snapshot is restored only when its SHA-256 matches the immutable
ACCEPT artifact's build receipt. Source/build-script/toolchain/path changes change
the key; missing or changed snapshots force a cold build. Post-agent active build
files are never trusted across rounds. Keep at most two native contexts per lane.
Verified baseline F* checked files can be reused only for an identical checker
context; final candidate F* caches/extraction remain fresh. If full baseline proof
verification fails after C++ succeeds, a source-unchanged native Z3 UNSAT smoke
test may preserve a C++-only snapshot with no F* checked files. It does not mark
checker verification successful or permit inference. Full baseline tests now run
before inference too, so unrelated full-proof failures block agent spending.
The agent receives the executable and reusable build arguments.
Candidate validation verifies changed F* tests and their dependencies before
unrelated tests, retaining the complete fresh-cache verification scope. Extracted
OCaml modules are compiled once, then linked into both the checker and native tests.
Probe and preflight jobs retain their 60-minute limit, and authentication probes
retain their 30-AI-credit allowance. Each repair worker has a 600-AI-credit
**soft** limit per round (2,400 across four workers; a response can overshoot it).
One session shares that allowance across at most three repair strategies and
two autopilot continuations. Actual `totalNanoAiu` usage is recorded;
missing/incomplete usage stops further attempts. All strategies share the same
40-minute deadline. Already-running rounds retain their pinned configuration.
No-patch attempts preserve their reports and
try another observed family/strategy on the same input; the first patch proceeds
to the unchanged full candidate gate. This is not a shared
account budget or a hard spending cap. Builds use at most 24 threads, reserving
two CPUs on smaller machines. Agents must not launch other agents or concurrent
builds. Only trusted upstream code runs on these persistent runners;
there are no issue/comment or pull-request-head triggers.

Each lane uploads `pulse-swarm-result-<lane>` for 30 days: a bounded `change.patch`
when applicable, `report.md`, trusted `handoff.json`, `usage.json` when the CLI
exits normally, and `agent.log`. Preparation metadata, logs and scope reports are
retained alongside them, together with baseline/candidate per-query verdicts and
`progress.json`. An agent exit or an empty patch is not a repaired gap. An improved
candidate must reduce pending obligations or turn a query into ACCEPT, without
changing inputs/solver verdicts or regressing an already checked query. Failed or
incomplete replay/verification remains a failed work job. These measurements do
not independently certify the candidate's semantics.
These are GitHub artifacts, not website content.
Artifacts/logs must not contain credentials. An interrupted session may have no
usage JSON. A candidate is never labeled independently verified by the harness.
Full fresh-cache verification may exceed a single job; that remains explicit
in the handoff. Humans review and apply patches to the recorded upstream base.

The most recent available handoff for each lane is restored independently, even
after partial-round failures. An unchanged source/evidence fingerprint with a
verified improved patch skips inference and carries that candidate forward.
Unvalidated patches do not permanently disable a lane; subsequent rounds rotate
to the next reproducible PARTIAL input after the prior target. Updated input
evidence or source permits a new bounded investigation using the old handoff.
History beyond the five recent rounds / artifact retention window is not a
durable backlog. Integrate or archive candidates before retention expires.

## Setup and controls

1. Have an upstream administrator register the four runners with `Z3Prover/z3`,
   or grant it access through an organization runner group, and assign the labels
   in `config.json`. Keep one runner service per machine. Preinstall Windows/WSL
   with Linux C++20, CMake, Ninja or GNU Make, Python, Git, curl/tar/sha256sum and the OCaml 5.3.0
   switch `fstar53` with Zarith required by `fstar/tools/build_ocaml_checker.ps1`;
   agents report missing prerequisites rather than modifying shared toolchains.
   PowerShell 7 and Linux F* are bootstrapped from pinned, SHA-256-verified portable
   archives. Builds and downloads are job-local; Visual Studio is not required.
2. No personal Copilot token or runner login is required. Workers use
   `permissions: copilot-requests: write` and pass their short-lived upstream
   `${{ github.token }}` as `COPILOT_GITHUB_TOKEN` only during inference.
   This is the existing organization-owned Actions authentication mechanism;
   a personal-fork workflow token cannot substitute for it. GitHub App tokens
   used for repository APIs are separate, and the existing CI App cannot
   administer runners. Do not copy its private key or a coordinator credential.
   Organizational policies still apply. The pinned CLI is extracted from its official GitHub
   release archive and SHA-256-verified in each job's temp directory; npm is not
   used. Update the pinned archive digest when changing the CLI version.
   Configuration and execution must both select upstream `github-actions` mode.
   Test the token independently with
   `gh workflow run pulse-swarm.yml --repo Z3Prover/z3 --ref feat/fstar-independent-proof-checker -f probe_auth=true`.
3. After committing, testing and pushing this upstream branch, run
   `node .github/scripts/pulse-swarm-deploy.cjs` from an authenticated checkout.
   It publishes only the dashboard launcher to the hosting fork's default branch
   and configures Actions-based Pages without overwriting an existing
   differently configured Pages site. It requires fork admin access and the
   `workflow` OAuth scope. Upstream task/control code stays on this feature branch.
   Publish the site with
   `gh workflow run pulse-swarm-dashboard.yml --repo NikolajBjorner/z3`.
   Site publication uses a hosted Ubuntu runner so moving the Windows workers
   does not break dashboard deployment. This helper never writes upstream's default branch.
4. Probe readiness:
   `gh workflow run pulse-swarm-workers.yml --repo Z3Prover/z3 --ref feat/fstar-independent-proof-checker -f mode=preflight`.
   This executes real build-prerequisite checks without inference. Windows runners
   must not run as LocalSystem: WSL rejects that account even with Visual Studio
   installed. Use a regular Windows service account with its WSL distribution,
   OCaml 5.3.0 switch `fstar53` and dependencies configured. Change service logon
   through Windows administration; never put the account password in a workflow.
   The check uses Linux build tools in WSL; no Windows compiler is required.
   All modes fail before inference if these checks fail, retaining a
   `pulse-swarm-readiness-<lane>` artifact and job summary instead of reporting
   successful-but-blocked work. After prerequisites pass, `-f mode=probe` makes
   one minimal authentication request per runner.
   Use `-f mode=prepare` for a build-only validation round on this feature branch.
   Source and control code are pinned to the dispatch commit. Each lane has a
   60-minute preparation limit and 120-minute job limit, builds its checker once,
   and requires an obligation-free interactive UNSAT/ACCEPT smoke result.
   This mode does not install or run Copilot, resume handoffs, or investigate
   benchmarks; plans have zero AI credits. Its build and smoke evidence is retained
   as `pulse-swarm-preparation-<lane>`, separately from work-round handoffs.
   Start work with the same command using `-f mode=work`,
   `-f expected_source_sha=<approved-checker-sha>`, and
   `-f expected_control_sha=<approved-dispatch-commit-sha>`. The checker SHA can
   remain the previously validated revision after control-only fixes.
   Follow progress in the
   dashboard or GitHub Actions. For failed probes inspect the lane's probe artifact.
5. Hourly work remains held: scheduled events have no approval pins and fail closed.
   Repeated operation needs a separately reviewed coordinator that dispatches approved
   source/control pairs; merging the cron launcher alone does not activate work.
   GitHub does not schedule workflows from feature branches. Do not enable the
   obsolete personal-fork worker schedule.

Pause future rounds with
`gh workflow disable pulse-swarm-workers.yml --repo Z3Prover/z3`.
Cancel any already-running round separately in Actions. Re-enable with
`gh workflow enable pulse-swarm-workers.yml --repo Z3Prover/z3`.
Change task scope/limits in the upstream configuration and prompt; update the
upstream launcher if its schedule changes, or the feature-branch reusable workflow
if its steps change.
After site changes rerun deployment. No local server must stay running.

Validate orchestration with `node --test .github/scripts/pulse-swarm.test.cjs`.
This does not validate any proposed checker fix. Checker changes require their
own fresh-cache proofs, native tests and exact-input benchmark replays.
