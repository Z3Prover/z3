# Pulse checker swarm

Control and task source: `Z3Prover/z3:feat/fstar-independent-proof-checker`.
Execution backend only: the three Windows runners registered to
`NikolajBjorner/z3`. No source changes are integrated into either repository by
workers. The older fork source is not used as a checker baseline.

## Dashboard

Open **https://nikolajbjorner.github.io/z3/** after deployment. It polls public
Actions metadata every five minutes and shows worker jobs, active steps, recent
rounds and links to artifacts. It never fetches tokens, prompts, transcripts or
report contents. Public API limits are shared by clients on the same IP address.
Runner service online/offline state requires an admin API and is deliberately
shown as unknown when no swarm job is active, not guessed from past jobs.

## Operation

The fork's thin `pulse-swarm-workers.yml` runs hourly at :17 UTC (Actions may delay
scheduled work). A short self-hosted coordination job resolves the upstream feature branch
to an immutable control SHA, loads its configuration, pins checker source, and
selects exact retained public report attempts from `Z3Prover/z3`, and pins the
public `Z3Prover/z3test` corpus. There is no dependency on `Z3Prover/bench` or a
private-repository credential. Missing reports require a fresh public baseline.
The F* build query logs are vendored in `fstar/benchmarks/fstar-build`; replay
their incremental command streams with the checker's interactive mode.
Every worker consumes
that same plan, in an isolated checkout with its own build directory. This
polling design works for a non-default upstream branch without a cross-repository
write token. The upstream `pulse-swarm.yml` additionally validates plans on pushes
to the feature branch and on manual dispatch; it is not the hourly trigger.

| Lane | Dedicated runner label | Focus |
| --- | --- | --- |
| qfbv | pulse-swarm-qfbv | Bit-vector certificates and 300 fixed QF_BV inputs |
| qfff | pulse-swarm-qfff | Finite fields and 25 generated QF_FF inputs |
| general | pulse-swarm-general | F* build obligations, other cohorts, verification blockers |

At most three jobs run concurrently, one per runner. Each job has a 60-minute
limit, including at most 40 minutes of agent execution. Each session has a
30-AI-credit **soft** limit (a response can overshoot it). This is not a shared
account budget or a hard spending cap. Builds use at most 24 threads, reserving
two CPUs on smaller machines. Agents must not launch other agents or concurrent
builds. Only trusted upstream code runs on these persistent, dedicated machines;
there are no issue/comment or pull-request-head triggers.

Each lane uploads `pulse-swarm-result-<lane>` for 30 days: a bounded `change.patch`
when applicable, `report.md`, trusted `handoff.json`, `usage.json` when the CLI
exits normally, and `agent.log`. These are GitHub artifacts, not website content.
Artifacts/logs must not contain credentials. An interrupted session may have no
usage JSON. A candidate is never labeled independently verified by the harness.
Full fresh-cache verification may exceed a single job; that remains explicit
in the handoff. Humans review and apply patches to the recorded upstream base.

The most recent available handoff for each lane is restored independently, even
after partial-round failures. An unchanged source/evidence fingerprint with a
pending patch skips inference and carries that candidate forward. Updated input
evidence or source permits a new bounded investigation using the old handoff.
History beyond the five recent rounds / artifact retention window is not a
durable backlog. Integrate or archive candidates before retention expires.

## Setup and controls

1. Register the three runners in the execution repository and assign the labels
   in `config.json`. Keep one runner service per machine. Preinstall Windows/WSL,
   C++20, CMake/Ninja, Python, the pinned F*/Cherry tools and OCaml switch required
   by `fstar/tools/build_ocaml_checker.ps1`; agents report missing prerequisites
   rather than modifying shared toolchains. PowerShell 7 is bootstrapped from a
   pinned, SHA-256-verified portable archive. Builds and downloads are job-local.
2. Authenticate Copilot **as the runner service account** on each machine, or set
   the execution repository's Actions secret `COPILOT_GITHUB_TOKEN` to a token
   authorized for Copilot requests. A workflow `GITHUB_TOKEN` is not a substitute.
   No inference credential is copied from the coordinator. Organizational
   policies still apply. The pinned CLI is extracted from its official GitHub
   release archive and SHA-256-verified in each job's temp directory; npm is not
   used. Update the pinned archive digest when changing the CLI version.
   With `authentication: repository-secret` (the default), coordination stops
   before worker downloads or inference if the secret is missing. To use the
   runner accounts' local logins instead, set `authentication` to `runner-login`.
3. After committing, testing and pushing this upstream branch, run
   `node .github/scripts/pulse-swarm-deploy.cjs` from an authenticated checkout.
   It adds only thin worker/dashboard launchers to the fork's default branch,
   enables workers, and configures Actions-based Pages without overwriting an existing
   differently configured Pages site. It requires fork admin access and the
   `workflow` OAuth scope. Upstream task/control code stays on this feature branch.
   Publish the site with
   `gh workflow run pulse-swarm-dashboard.yml --repo NikolajBjorner/z3`.
   Site packaging/deployment uses a self-hosted runner, not hosted build capacity.
4. Probe readiness:
   `gh workflow run pulse-swarm-workers.yml --repo NikolajBjorner/z3 -f mode=probe`.
   This makes one minimal inference request per runner and records tool availability.
   Start work with the same command using `-f mode=work`. Follow progress in the
   dashboard or GitHub Actions. For failed probes inspect the lane's probe artifact.

Pause future rounds with
`gh workflow disable pulse-swarm-workers.yml --repo NikolajBjorner/z3`.
Cancel any already-running round separately in Actions. Re-enable with
`gh workflow enable pulse-swarm-workers.yml --repo NikolajBjorner/z3`.
Change task scope/limits in the upstream configuration and prompt; update the
launcher template and redeploy if its scheduling or step timeouts change.
After site changes rerun deployment. No local server must stay running.

Validate orchestration with `node --test .github/scripts/pulse-swarm.test.cjs`.
This does not validate any proposed checker fix. Checker changes require their
own fresh-cache proofs, native tests and exact-input benchmark replays.
