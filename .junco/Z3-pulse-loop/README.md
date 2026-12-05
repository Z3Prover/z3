# Z3 Pulse proof factory

A Junco workflow (`continuous.yml`, entry point `continuous.ts`) that runs continuously against `Z3Prover/z3:feat/fstar-independent-proof-checker`. It is one streaming graph with two independent lanes:

- **Proof terms.** Builds Z3 from the branch tip, then rotates through the six [bench regression cohorts](https://github.com/Z3Prover/bench/actions/runs/42064291043) and asks Z3 for a proof term for every UNSAT query. The terms stay on the factory disk under `/btrfs/z3-proof-factory/state/certificates/`.
- **Checker.** Strictly builds the Pulse checker, measures where it cannot yet check Z3's proofs, and assigns one gap or one compiler failure to `ProofAuthor`. The host verifies every answer itself: strict build, the edited tests, and the 242 control cases. A gap that needs array, bit-vector or finite-field semantics becomes a theory law request instead: `ProofAuthor` proves the law as one module `fstar/theories/Z3Law<Theory><Name>.fst` (`theory.ts`), the host checks it with F* (warnings as errors, no admits, tactics or unsafe options), and `TargetGenerator` reviews the statement.

Graph nodes: `Factory` runs both lanes; `TargetGenerator`, `ProofAuthor` and `Supervisor` are agents; `Record` streams each result to the Monitor and publishes. After 3 scanned checker rounds in a row without a verified proof or theory lemma, `Supervisor` (`supervisor.ts`) reads the round notes and the workflow and proof sources (read-only), then replaces the advisory guidance appended to the other agents' tasks and may bench up to 3 cohorts for 1–12 turns each. It cannot edit code or change a host check.

## What gets published

When a checker round is verified, `Record` pushes its `fstar/` change to `elefthei/z3:feat/fstar-proofs-junco` as one `Verified Pulse proof: …` commit, fast-forward only. An accepted theory lemma is pushed to the same branch as a `Verified theory lemma: …` commit that adds the module and its entry in `fstar/theories/index.json` (law, main lemma, base commit). Each start reloads that library from the branch. Nothing else is pushed; proof terms, logs and traces stay local. A target or a theory law gets at most 5 ProofAuthor attempts before the lane moves to the next cohort. The library is outside the checker build: a lemma changes no checker verdict until reviewed code uses it.

## Run

Requires Linux, a writable Btrfs mount at `/btrfs` with `user_subvol_rm_allowed`, Bun, a built Junco checkout with its frontend client, `pwsh`, CMake/C++/GMP, Python 3.12, the F* v2026.10.25 release, the `aeneas` OCaml 5.3.0 switch with `ocamlfind` and `zarith`, a clean z3test checkout at `91c60596fd6a43de189a1ccba8080a3b48797537` in `/btrfs/Z3-pulse-loop/z3test`, and a `gh` login that may push to `elefthei/z3`.

```sh
cd .junco/Z3-pulse-loop
bun run link      # links $JUNCO or $HOME/git/junco into node_modules
bun run check     # TypeScript only
```

Put three `NAME=/absolute/path` lines in a private `~/.config/z3-proof-factory.env`:

- `FSTAR_EXE`: the F* v2026.10.25 executable.
- `Z3_PULSE_LOOP_MODEL_STORE`: the Pi model catalog holding the saved Copilot login. It is read offline.
- `PULSE_DISCOVERY_ASSETS`: a private directory named `pulse-discovery-assets`. The factory keeps its private Z3 clone next to it as `private-proof-source`.

Install `z3-proof-factory.service` in `~/.config/systemd/user/` (it expects this checkout at `~/.local/state/z3-proof-factory-src/z3`), then `systemctl --user daemon-reload` and `systemctl --user enable --now z3-proof-factory.service`.

Every start is fresh: `fresh-factory.py` deletes the previous run (the `private-proof-source` clone and its state under `/btrfs/z3-proof-factory`: proof edits, proof terms and trace), then starts at the current branch tip. There is no resume.

The Monitor is at `http://127.0.0.1:3000/`. It listens on all interfaces without authentication; use a trusted network.

## Discovery assets

Provision once on the host. `A` is `$PULSE_DISCOVERY_ASSETS`, `PUB` is the Z3 checkout next to it, `Z3TEST` is the z3test checkout.

```sh
(umask 077; mkdir -m 700 -- "$A" &&
 uv venv --python /usr/bin/python3.12 "$A/venv" &&
 uv pip install --python "$A/venv/bin/python" 'zstandard==0.25.0')
"$A/venv/bin/python" -IBS cohorts.py provision --assets "$A" --repo "$PUB" --z3test "$Z3TEST"
```
