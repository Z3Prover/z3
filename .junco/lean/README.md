# Lean proofs loop

A Junco workflow (`wf.yml`, runner `wf.ts`) that extends what Lean certifies of Z3's native proofs. It runs forever on `feat/junco-lean-proofs` of `elefthei/z3`, the head of one pull request on `Z3Prover/z3`. Every approved round is pushed to that branch with one comment on the pull request. Nothing else is published.

## One round

`Driver` (code) merges `Z3Prover/z3` `master` into the branch, builds, and hands the round from role to role:

1. `TestGenerator` picks one gap in the Z3 -> Lean certificate pipeline and commits tests that fail.
2. `Implementer` makes them pass and writes the round's PR text.
3. The gate runs the jobs of `.github/workflows/lean-proofs.yml` on the loop machine, as code nodes: `Build` (z3 and the Lean project, once), then `LeanProofs` (4 shards of the gated checks, 2 processes each) and `LeanProbe` (3 shards of the boundary probe per corpus) at once, then `Report` (the shards merged into `iter-NNN/gate/lean-proof-summary.md`). A failed gate goes back to the Implementer until it passes or the Implementer aborts the round.
4. `Reviewer` reads the change and the gate result and answers `VERDICT: APPROVE` or `VERDICT: REQUEST_CHANGES`.

An approved round is pushed and commented on the pull request: PR text, gate table, review. A rejected or aborted round is reset and noted in `BACKLOG.md`. A failed driver step or role goes to `Recovery` and then runs again; the loop exits only when Recovery gives up.

Lean proof work keeps the layout of Z3Prover/z3#11967: exporter and clause-log replay in `examples/python/proof_certificate.py` and `proof_clause_log.py`, reconstruction in `proof_to_lean.py`, the Lean library in `lean/`, tests in `examples/python/test_proof_certificate.py` and `test_proof_to_lean_*.py`, CI in `scripts/ci_lean_proofs.sh` and `lean-proofs.yml`. The agents do not change `.junco/`.

## Run

Requires Linux with a btrfs mount at `/btrfs`, Bun, a built Junco checkout with its frontend client (`$JUNCO` or `~/git/junco`), cmake, a C++ compiler, python3, elan with the toolchain of `lean/lean-toolchain`, `gh` logged in as the owner of `elefthei/z3`, a saved GitHub Copilot Pi login, Grafana at `GRAFANA_URL` (default `http://localhost:8000`), and the open pull request `elefthei:feat/junco-lean-proofs` → `Z3Prover/z3`.

Run from a checkout other than the loop's worktree, which the loop resets, and one that does not have `feat/junco-lean-proofs` checked out, which the loop's worktree owns:

```sh
cd .junco/lean
bun run link      # links $JUNCO or ~/git/junco into node_modules
bun run check     # TypeScript and wf.test.ts: no model calls, no network
systemd-run --user --scope -p Delegate=yes -- bun run wf.ts --gate   # the gate alone on the branch tip
systemd-run --user --unit=junco-lean --collect -p Delegate=yes -p Restart=always -p RestartSec=300 \
  -p StandardOutput=append:/btrfs/junco-lean/loop.log -p StandardError=append:/btrfs/junco-lean/loop.log \
  -E PATH --setenv=GIT_TERMINAL_PROMPT=0 --setenv=GIT_EDITOR=true --setenv=GH_PROMPT_DISABLED=1 \
  --working-directory="$PWD" -- "$(command -v bun)" run wf.ts
```

The service restarts the loop five minutes after it exits; a restart discards a half-finished round. Stop it with `systemctl --user stop junco-lean`. `Delegate=yes` matters: Junco's agent shell needs a delegated cgroup v2 subtree.

`--gate` runs Build, the shards and Report once on the branch tip, with no agents and nothing pushed, prints the check table and exits 1 if the gate fails. Do not run it while the loop runs: both use the same worktree. Other flags: `--rounds N` stops after N rounds, `--no-push` keeps approved rounds local, `--skip-build` reuses the existing build.

- `JUNCO_LEAN_REPO` (default `~/git/z3-lev`): the clone of the fork the loop works from. No remote of it may push to `Z3Prover/z3`.
- `JUNCO_LEAN_STATE` (default `/btrfs/junco-lean`): a btrfs subvolume, created if missing, with `worktree/` (the branch; z3 built in `worktree/build`), `z3test/`, `HISTORY.md`, `BACKLOG.md`, `gate/` (the last `--gate` run) and `iter-NNN/` per round (`TESTS.md`, `CHANGE_SUMMARY.md`, `PR_BODY.md`, `REVIEW.md`, `gate/`).

The Monitor is at `http://0.0.0.0:3001`. It listens on all interfaces without authentication; use a trusted network. Grafana gets the probe `lean_verified_certificates` once per gate: the Lean-verified records of the gated matrices and the boundary probe (dashboard "Z3 proof objects").

The agents share the operator's UID; their shell is not a sandbox. Each of their commands is killed after 45 minutes of CPU time.
