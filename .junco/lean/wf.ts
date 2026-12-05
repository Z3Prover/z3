/**
 * Lean proofs loop as a Junco workflow; see wf.yml for the graph.
 *
 * One persistent graph runs forever around the code node Driver: each round it merges BASE_BRANCH
 * of PR_REPO into PR_BRANCH and builds, then assigns TestGenerator and Implementer. The change then
 * passes the gate, the jobs of .github/workflows/lean-proofs.yml as code nodes on this machine:
 * Build (z3 and the Lean project, once), then LeanProofs (the gated checks, in shards) and LeanProbe
 * (the boundary probe, in shards) at once, then Report (the shards merged into one summary and one
 * verdict). A failed gate goes back to the Implementer, a passed one to the Reviewer. An approved
 * round is pushed to the branch, the head of the one pull request on PR_REPO, and commented there;
 * a rejected or aborted round is dropped. A failed step goes to the Recovery agent and then runs
 * again; the loop ends only when Recovery gives up (exit 1) or under --rounds N. SIGINT exits 130.
 *
 * Usage: systemd-run --user --scope -p Delegate=yes -- bun run wf.ts [--rounds N] [--no-push] [--skip-build] [--gate]
 * (marsh, junco's agent shell, needs a delegated cgroup v2 subtree; outside one every external
 * command of the agents fails closed with "cgroup resource control unavailable.")
 * --gate runs the gate once on the branch tip (no agents, nothing pushed), prints its check table,
 * and exits 1 if it fails.
 * Environment: JUNCO_LEAN_REPO (~/git/z3-lev): the fork clone the loop works from, never checked out
 * directly; JUNCO_LEAN_STATE (/btrfs/junco-lean): a btrfs subvolume (created if missing) holding the
 * worktree `worktree/` (a `git worktree` of the clone on PR_BRANCH, z3 built in `worktree/build`),
 * `z3test/`, HISTORY.md, BACKLOG.md, gate/ (the last --gate run) and iter-NNN/. GRAFANA_URL
 * (http://localhost:8000). The Junco Monitor serves the live graph on http://0.0.0.0:3001.
 * Prerequisites: Bun, a Junco checkout linked by `bun run link` with its native addon and a built
 * junco-frontend client, cmake/make/python3/elan/btrfs on PATH, gh authenticated as the fork owner
 * unless --no-push or --gate, the branch FORK:PR_BRANCH and its open pull request on PR_REPO
 * (created by hand, once), a saved GitHub Copilot Pi login for the ladder's model, Grafana.
 */
import { existsSync } from "node:fs";
import { appendFile, mkdir, readdir, readFile, rm, stat, writeFile } from "node:fs/promises";
import { homedir } from "node:os";
import { join } from "node:path";
import { ModelRuntime } from "@earendil-works/pi-coding-agent";
import { graph, JuncoGraph, schedules, syntax, tools, tracer } from "junco";
import { JuncoFrontend } from "junco-frontend";
import type { TSchema } from "typebox";

/** Parsed at import: schema, edge and trigger errors surface before any model or repository access. */
export const document = syntax.parse(await readFile(new URL("./wf.yml", import.meta.url), "utf8"));

/** Grafana dashboard every GrafanaRecorder measurement of the loop lands on (UID and title). */
const DASHBOARD = { uid: "Z3-proof-objects", title: "Z3 proof objects" };
/** The probe the gate's Report records once per gate (one sample each): Lean-verified records of the gated matrices and the boundary probe. */
const probe = (labels = "") => `junco_probe_value{dashboard="${DASHBOARD.uid}",edge_id="lean_verified_certificates"${labels}}`;
/** Custom panels below junco's managed ones; "so far" spans every round and run on the dashboard. */
const PANELS: tracer.GrafanaPanel[] = [
  { title: "Lean-verified certificates so far", expr: `sum(sum_over_time(${probe()}[$__range]))`, unit: "short", description: "Sum over every gate of the count the gate's Report recorded: the Lean-verified records of the gated matrices and the boundary probe." },
  { title: "Rounds with a Lean-verified matrix", expr: `sum(count_over_time(${probe()}[$__range]))`, unit: "short", description: "Gates whose count the gate's Report recorded." },
  { title: "Lean-verified certificates, latest round", expr: `last_over_time(${probe(',stream="$stream"')}[$__range])`, unit: "short", description: "The latest count the gate's Report recorded on the selected run: the Lean-verified records of the gated matrices and the boundary probe." },
  { title: "Lean-verified certificates per round", expr: probe(), kind: "timeseries", unit: "short", description: "One point per gate, as the gate's Report recorded it." },
];

// Verified 2026-12-04: github-copilot/claude-opus-5.5 is in the saved Pi catalog with a saved github-copilot login and supports thinking "high"; Opus 5.5 is Anthropic's current Opus (https://www.anthropic.com/news/claude-opus-5-5, https://docs.anthropic.com/en/docs/about-claude/models/all-models).
const provider = "github-copilot";
export const LADDER = schedules.uniformLadder({ model: `${provider}/claude-opus-5.5`, thinking: "high" });

/** The fork whose branch PR_BRANCH heads the one pull request on PR_REPO; BASE_BRANCH of PR_REPO is merged at every round start. */
const FORK = "elefthei/z3", PR_REPO = "Z3Prover/z3", BASE_BRANCH = "master", PR_BRANCH = "feat/junco-lean-proofs", BUILD_JOBS = "12";
/** lean-proofs.yml's shard counts (its env SHARDS and PROBE_SHARDS), the --jobs of a gated shard, and its input defaults. */
const SHARDS = 4, PROBE_SHARDS = 3, JOBS = "2";
const LIMITS = ["--timeout", "30", "--probe-timeout", "10", "--probe-lean-timeout", "10"];
/** lean-proofs.yml's probe corpora (matrix.corpus): id and benchmark directories. */
const corpora = (round: Round) => [
  { id: "smtlib-sample", dirs: [join(round.z3testDir, "regressions", "smtlib-sample")] },
  { id: "fstar", dirs: [join(round.z3testDir, "regressions", "fstar"), join(round.repoDir, "fstar", "benchmarks", "smtlib-sample")] },
];

const state = process.env.JUNCO_LEAN_STATE ?? "/btrfs/junco-lean";
const paths = {
  sourceRepo: process.env.JUNCO_LEAN_REPO ?? join(homedir(), "git", "z3-lev"),
  seed: state,
  repoDir: join(state, "worktree"),
  buildDir: join(state, "worktree", "build"),
  z3testDir: join(state, "z3test"),
  stateDir: state,
};

export type Role = "TestGenerator" | "Implementer" | "Reviewer" | "Recovery";

/** Run-long state and settings; beginRound advances the round number, dir and start commit. */
export type Round = {
  /** Rounds to run before the Driver returns; Infinity runs forever. */
  readonly rounds: number;
  readonly skipBuild: boolean;
  readonly buildJobs: string;
  /** --gate: run the gate once on the branch tip, no rounds. */
  readonly gateOnly: boolean;
  iter: number;
  /** The loop branch on the fork (PR_BRANCH): the head of the one pull request. */
  readonly branch: string;
  /** The round's start commit: the branch head after merging the base. */
  baseSha: string;
  /** Git URL or path of the pull request's base repository; its `baseBranch` is merged at every round start. */
  readonly baseRepo: string;
  readonly baseBranch: string;
  readonly fork: string;
  readonly repoDir: string;
  readonly buildDir: string;
  readonly z3testDir: string;
  readonly stateDir: string;
  roundDir: string;
  readonly noPush: boolean;
  /** The one pull request; absent under --no-push. */
  readonly pr?: { repo: string; number: number; url: string };
};

export const HISTORY_HEADER = "# Loop history\n\n| round | finished | outcome | commits | review |\n| --- | --- | --- | --- | --- |\n";

/** What completes each role's assignment (the Task spec). */
const SPEC: Record<Role, string> = {
  TestGenerator: "Failing tests pinning one coverage gap are committed on the branch and TESTS.md is in the round dir.",
  Implementer: "The round's tests pass, the change is committed, and CHANGE_SUMMARY.md, PR_TITLE.txt and PR_BODY.md (or ABORT.md) are in the round dir.",
  Reviewer: "A review whose first line is VERDICT: APPROVE or VERDICT: REQUEST_CHANGES.",
  Recovery: "A reply whose first line is RECOVERY: RETRY or RECOVERY: GIVE_UP.",
};

const git = (round: Round, ...args: string[]) => Bun.$`git -C ${round.repoDir} ${args}`.quiet();

async function head(round: Round): Promise<string> {
  return (await git(round, "rev-parse", "HEAD")).text().trim();
}

/** loop.sh commit_leftovers: the branch must carry the complete change. */
async function commitLeftovers(round: Round, who: string): Promise<void> {
  if (!(await git(round, "status", "--porcelain")).text().trim()) return;
  await git(round, "add", "-A");
  await git(round, "commit", "-q", "-m", `Loop driver: include changes left uncommitted by the ${who}`);
}

/** A failure as Recovery reads it: a shell error with the tail of its output. */
function describe(error: unknown): string {
  if (error instanceof Bun.$.ShellError) return `${error.message}\n${`${error.stdout}\n${error.stderr}`.trim().slice(-4000)}`;
  return String(error);
}

async function readRequired(round: Round, file: string, who: Role): Promise<string> {
  const path = join(round.roundDir, file);
  const text = existsSync(path) ? (await readFile(path, "utf8")).trim() : "";
  if (!text) throw new Error(`${who} wrote no ${file} in ${round.roundDir}`);
  return text;
}

/** The "Where you are" block of every assignment (loop.sh renders it into each prompt). */
export function whereYouAre(round: Round): string {
  return [
    `Round ${round.iter}. Repository: ${round.repoDir}, a worktree of a clone of ${round.fork} (origin). Branch \`${round.branch}\`${round.pr ? `, the head of ${round.pr.url}, the one pull request that collects every approved round` : ""}; this round starts at ${round.baseSha}, with \`${round.baseBranch}\` of ${round.baseRepo} merged in.`,
    `Z3 is built in ${round.buildDir} (Release, Python bindings). Before Python tests run: \`export PYTHONPATH=${round.buildDir}/python Z3_EXE=${round.buildDir}/z3 Z3_SOURCE=${round.repoDir}\` (repeat it in every shell command; shells do not persist). Rebuild with \`cmake --build ${round.buildDir} --parallel 12\` (Makefiles; a target: \`cmake --build ${round.buildDir} --target test-z3\`).`,
    `z3test checkout (reference only): ${round.z3testDir}. Loop state: ${round.stateDir} (BACKLOG.md; earlier rounds under iter-*/, each gated one with its merged gate summary gate/lean-proof-summary.md). Round dir for your files: ${round.roundDir}.`,
    `After the Implementer's reply the driver runs the gate on this build: the jobs of .github/workflows/lean-proofs.yml (one build, ${SHARDS} shards of the gated checks, ${PROBE_SHARDS} boundary-probe shards per corpus, one merged report). Run the tests you touch or may affect, by module, not the whole Lean reconstruction suite.`,
    `Shell use is restricted by role: git without push, python3, cmake, make, the Lean tools, read-only gh queries, and Unix text utilities; a command is killed after 45 minutes of CPU time. Never push, never open or edit pull requests, never touch master or any remote; the driver does that.`,
  ].join("\n");
}

/** The next round number: above every round dir in the state dir. */
export async function nextIter(round: Round): Promise<number> {
  const taken = (await readdir(round.stateDir)).map((d) => Number(/^iter-(\d+)$/.exec(d)?.[1])).filter(Number.isInteger);
  return Math.max(round.iter, ...taken) + 1;
}

/**
 * Start round `iter` on the branch: merge the base branch (a conflict throws and leaves the merge
 * for Recovery); returns the TestGenerator's assignment. Re-runnable after a failure.
 */
export async function beginRound(round: Round, iter: number): Promise<string> {
  round.iter = iter;
  round.roundDir = join(round.stateDir, `iter-${String(iter).padStart(3, "0")}`);
  await mkdir(join(round.roundDir, "scratch"), { recursive: true });
  round.baseSha = await head(round);
  await git(round, "fetch", "-q", round.baseRepo, round.baseBranch);
  await git(round, "merge", "-q", "--no-edit", "FETCH_HEAD");
  round.baseSha = await head(round);
  return `${whereYouAre(round)}\n\nPick one coverage gap of the Z3 -> Lean certificate pipeline, pin it with tests committed on \`${round.branch}\` that fail against the current build, and write ${round.roundDir}/TESTS.md.`;
}

/** What travels down the gate: its output directory, and what failed upstream. */
type GateRequest = { dir: string; error?: string };
/** The Report's verdict: `failed` when the build, a shard or a gating check failed; `text` is the Markdown evidence. */
export type GateResult = { failed: boolean; text: string };

/**
 * One run of scripts/ci_lean_proofs.sh on the round's build, killed after `minutes` (the job's
 * timeout-minutes). Build has built the Lean project, so Z3_LEAN_SKIP_BUILD keeps runs that work
 * at once from running `lake build` in the one project directory.
 */
function ci(round: Round, out: string, minutes: number, args: string[]) {
  return Bun.$`timeout ${`${minutes}m`} scripts/ci_lean_proofs.sh --z3 ${join(round.buildDir, "z3")} --z3test ${round.z3testDir} --out ${out} ${LIMITS} ${args}`
    .cwd(round.repoDir).env({ ...process.env, Z3_LEAN_SKIP_BUILD: "1" }).quiet().nothrow();
}

/**
 * A job of the gate as a persistent node: each request on `from` is forwarded on every edge of
 * `to` once `work` has run, with what `work` reports as failed. A request that already carries
 * an error is forwarded untouched, as a job whose `needs` failed is skipped. Nothing is thrown:
 * a node error would end the loop.
 */
function job(from: string, to: string[], work: (round: Round, dir: string) => Promise<string | undefined>): syntax.DeterministicNode<Round> {
  return (c) => new graph.nodes.Deterministic<TSchema, unknown>(async function* () {
    let view = yield [];
    while (true) {
      const request = view.messages.get(graph.EdgeId.create(from))?.[0] as GateRequest;
      let error = request.error;
      try {
        error ??= await work(c.context, request.dir);
      } catch (failure) {
        error = describe(failure);
      }
      const next: GateRequest = error === undefined ? { dir: request.dir } : { dir: request.dir, error };
      view = yield to.map((id) => graph.Message.create(c.edges.get(id)!, next));
    }
  }, c.policy);
}

/** Run the shards of one job at once; what did not exit 0, one line each. */
async function shards(round: Round, dir: string, minutes: number, runs: { name: string; args: string[] }[]): Promise<string | undefined> {
  const failed = await Promise.all(runs.map(async ({ name, args }) => {
    const { exitCode } = await ci(round, join(dir, "shards", name), minutes, args);
    return exitCode === 0 ? [] : [`${name} exited ${exitCode}`];
  }));
  return failed.flat().join("\n") || undefined;
}

/** lean-proofs.yml's `build` job: z3 and the Lean project, built once for every shard of the gate. */
export const Build = job("Driver~>Build", ["Build~>LeanProofs", "Build~>LeanProbe"], async (round, dir) => {
  await rm(dir, { recursive: true, force: true });
  await mkdir(dir, { recursive: true });
  if (!round.skipBuild) await build(round, dir);
  return undefined;
});

/** lean-proofs.yml's `lean-proofs` job: the gated checks in SHARDS shards of JOBS processes, 90 minutes each. */
export const LeanProofs = job("Build~>LeanProofs", ["LeanProofs~>Report"], (round, dir) =>
  shards(round, dir, 90, Array.from({ length: SHARDS }, (_, i) => ({ name: `checks-${i + 1}`, args: ["--shard", `${i + 1}/${SHARDS}`, "--jobs", JOBS] }))));

/** lean-proofs.yml's `lean-probe` job: the informational boundary probe, PROBE_SHARDS shards per corpus, 180 minutes each. */
export const LeanProbe = job("Build~>LeanProbe", ["LeanProbe~>Report"], (round, dir) =>
  shards(round, dir, 180, corpora(round).flatMap(({ id, dirs }) => Array.from({ length: PROBE_SHARDS }, (_, i) => ({
    name: `probe-${id}-${i + 1}`, args: ["--probe-only", ...dirs.flatMap((d) => ["--probe", d]), "--shard", `${i + 1}/${PROBE_SHARDS}`],
  })))));

/** The statuses of proof_matrix.py's records in `file` (JSON lines); none when it is missing. */
async function statuses(file: string): Promise<unknown[]> {
  if (!existsSync(file)) return [];
  return (await readFile(file, "utf8")).split("\n").filter(Boolean).map((line) => {
    const record: unknown = JSON.parse(line);
    return typeof record === "object" && record !== null && "status" in record ? record.status : undefined;
  });
}

/**
 * Merge the shards under `dir`/shards into `dir` (lean-proof-summary.md, lean-proof-logs/, the
 * record files) and decide the gate: failed when a job reported `errors` or the merge finds a
 * failed gating check. Records the Grafana probe. The shard outputs are removed: the merged
 * logs hold every shard's log, and the shards' Lean files would grow the state every round.
 */
async function report(round: Round, dir: string, errors: string[], recorder: syntax.CodeContext["recorder"]): Promise<GateResult> {
  const shardsDir = join(dir, "shards");
  const merged = existsSync(shardsDir) ? (await readdir(shardsDir)).sort().flatMap((name) => ["--merge", join(shardsDir, name)]) : [];
  if (merged.length === 0) return { failed: true, text: errors.join("\n") || "the gate ran no shard" };
  const merge = await ci(round, dir, 30, [...merged, ...corpora(round).flatMap(({ dirs }) => dirs.flatMap((d) => ["--probe", d]))]);
  await rm(shardsDir, { recursive: true, force: true });
  const checks = join(dir, "lean-proof-logs", "checks.tsv");
  const rows = (existsSync(checks) ? await readFile(checks, "utf8") : "").split("\n").filter(Boolean).map((line) => {
    const [name, , role, code, seconds] = line.split("\t");
    return `| ${name} | ${code === "0" || (role === "probe" && code === "1") ? "pass" : `**FAIL** (exit ${code})`} | ${seconds}s |`;
  });
  const gated = await statuses(join(dir, "lean-proof-matrix.jsonl")), probed = await statuses(join(dir, "lean-probe.jsonl"));
  const verified = (records: unknown[]) => records.filter((status) => status === "lean-verified").length;
  recorder?.record({ resource: "probe", kind: "probe", edgeId: "lean_verified_certificates", value: verified(gated) + verified(probed) });
  return {
    failed: merge.exitCode !== 0 || errors.length > 0,
    text: ["| check | result | time |", "| --- | --- | --- |", ...rows, "", `Lean-verified records: ${verified(gated)} of ${gated.length} gated, ${verified(probed)} of ${probed.length} probed.`, ...errors].join("\n"),
  };
}

/** lean-proofs.yml's `report` job: one summary and one verdict for the Driver once both shard jobs are done. */
export const Report: syntax.DeterministicNode<Round> = (c) => new graph.nodes.Deterministic<TSchema, unknown>(async function* () {
  let view = yield [];
  while (true) {
    const requests = ["LeanProofs~>Report", "LeanProbe~>Report"].map((id) => view.messages.get(graph.EdgeId.create(id))?.[0] as GateRequest);
    let result: GateResult;
    try {
      result = await report(c.context, requests[0]!.dir, [...new Set(requests.flatMap((request) => request.error ?? []))], c.recorder);
    } catch (failure) {
      result = { failed: true, text: describe(failure) };
    }
    view = yield [graph.Message.create(c.edges.get("Report~>Driver")!, result)];
  }
}, c.policy);

/** The TestGenerator's tests are committed and described; returns the Implementer's assignment. */
async function checkTests(round: Round, report: string): Promise<string> {
  await commitLeftovers(round, "test generator");
  if ((await head(round)) === round.baseSha) throw new Error("TestGenerator committed no tests");
  const tests = await readRequired(round, "TESTS.md", "TestGenerator");
  return `${whereYouAre(round)}\n\nTest generator report (evidence):\n${report}\n\n${round.roundDir}/TESTS.md:\n${tests}\n\nMake these committed tests pass with the smallest sound change, verify, commit, and write CHANGE_SUMMARY.md, PR_TITLE.txt and PR_BODY.md in the round dir.`;
}

/** The Implementer's change and PR text are in place; returns the Reviewer's assignment, or the Implementer's abort reason. */
async function checkChange(round: Round, report: string): Promise<{ title: string; assignment: string } | { abort: string }> {
  await commitLeftovers(round, "implementer");
  const abort = join(round.roundDir, "ABORT.md");
  if (existsSync(abort)) return { abort: (await readFile(abort, "utf8")).trim().split("\n")[0] ?? "" };
  const title = (await readRequired(round, "PR_TITLE.txt", "Implementer")).split("\n")[0]!;
  await readRequired(round, "PR_BODY.md", "Implementer");
  return {
    title,
    assignment: `${whereYouAre(round)}\n\nThe round's change is \`git diff ${round.baseSha}...HEAD\`; the driver pushes it to the pull request only after VERDICT: APPROVE.\nTitle: ${title}\n\nImplementer report (evidence):\n${report}\n\nRead ${round.roundDir}/TESTS.md, CHANGE_SUMMARY.md and PR_BODY.md, verify the claims, and reply with the review; first line VERDICT: APPROVE or VERDICT: REQUEST_CHANGES.`,
  };
}

/** Discard anything the Reviewer changed since `reviewBase` and record REVIEW.md; a review without a verdict line requests changes. */
async function checkReview(round: Round, reviewBase: string, report: string): Promise<{ review: string; approved: boolean }> {
  if ((await head(round)) !== reviewBase || (await git(round, "status", "--porcelain")).text().trim()) {
    await git(round, "reset", "-q", "--hard", reviewBase);
  }
  let review = report;
  if (!/^VERDICT: (APPROVE|REQUEST_CHANGES)\b/.test(review)) review = `VERDICT: REQUEST_CHANGES\n\n## Summary\nThe reviewer produced no verdict line; its final message follows.\n\n${review}`;
  await writeFile(join(round.roundDir, "REVIEW.md"), `${review}\n`);
  return { review, approved: review.startsWith("VERDICT: APPROVE") };
}

/** Append the round's row to HISTORY.md and log it. */
async function record(round: Round, outcome: string, note: string): Promise<void> {
  const line = note.split("\n")[0];
  await appendFile(join(round.stateDir, "HISTORY.md"), `| ${round.iter} | ${new Date().toISOString().slice(0, 16)} | ${outcome} | ${round.baseSha.slice(0, 9)}..${(await git(round, "rev-parse", "--short", "HEAD")).text().trim()} | ${line} |\n`);
  console.error(`round ${round.iter} ${outcome}: ${line}`);
}

/** A rejected or aborted round: record it, reset the branch to the round's start, note it in the backlog. */
async function dropRound(round: Round, why: string): Promise<void> {
  await record(round, "dropped", why);
  await git(round, "reset", "-q", "--hard", round.baseSha);
  await appendFile(join(round.stateDir, "BACKLOG.md"), `\n- Round ${round.iter} was dropped (${why.split("\n")[0]}); its commits are not on \`${round.branch}\`. See ${round.roundDir}.\n`);
}

/** Push the approved round to the pull request's branch and post its PR text, gate result and review there. */
async function publish(round: Round, title: string, review: string, gate: string): Promise<void> {
  await git(round, "push", "-q", "origin", round.branch);
  if (!round.pr) return;
  const comment = join(round.roundDir, "PR_COMMENT.md");
  const body = (await readFile(join(round.roundDir, "PR_BODY.md"), "utf8")).trim();
  await writeFile(comment, `## Round ${round.iter}: ${title}\n\n${body}\n\n---\n\n### Gate\n\n${gate}\n\n---\n\n${review}\n`);
  await Bun.$`gh pr comment ${round.pr.number} -R ${round.pr.repo} --body-file ${comment}`.quiet();
}

type Steps<T> = AsyncGenerator<graph.NodeYield<TSchema>, T, graph.ParentView<TSchema, unknown>>;

/**
 * The hub: runs the rounds, sends each role its assignment and checks the report it returns.
 * A failed step or role goes to Recovery, then runs again; Recovery giving up ends the loop.
 */
export const Driver: syntax.DeterministicNode<Round> = (c) => {
  const round = c.context;
  return new graph.nodes.Deterministic<TSchema, unknown>(async function* (signal) {
    yield []; // primed; the first delivery is the start signal
    /** Send `who` an assignment; its report once it settles. */
    async function* ask(who: Role, text: string): Steps<string> {
      const view = yield [graph.Message.create(c.edges.get(`Driver~>${who}`)!, graph.nodes.Task.create({ kind: "prompt", text, spec: SPEC[who] }))];
      return syntax.finalText(view.messages.get(graph.EdgeId.create(`${who}~>Driver`))?.[0], who);
    }
    /** Recovery's report on a failure; throws (ending the loop) when it gives up or fails itself. */
    async function* recover(problem: string): Steps<string> {
      console.error(`round ${round.iter}: recovery after: ${problem.split("\n")[1] ?? problem}`);
      const report = yield* ask("Recovery", `${whereYouAre(round)}\n\n${problem}\n\nFind the cause, repair what blocks a retry, and reply; first line RECOVERY: RETRY or RECOVERY: GIVE_UP.`);
      if (!report.startsWith("RECOVERY: RETRY")) throw new Error(`Recovery gave up: ${report}`);
      return report;
    }
    /** A driver step; on failure Recovery repairs, then the step runs again. */
    async function* attempt<T>(what: string, run: () => Promise<T>): Steps<T> {
      while (true) {
        let failure: string;
        try {
          return await run();
        } catch (error) {
          signal.throwIfAborted();
          failure = describe(error);
        }
        yield* recover(`The driver step "${what}" failed:\n${failure}\n\nThe driver runs this step again after your reply.`);
      }
    }
    /** A role's assignment; when its report or `check` fails, Recovery repairs, then the role tries again. */
    async function* phase<T>(who: Role, text: string, check: (report: string) => Promise<T>): Steps<T> {
      while (true) {
        let failure: string;
        try {
          return await check(yield* ask(who, text));
        } catch (error) {
          signal.throwIfAborted();
          failure = describe(error);
        }
        const recovery = yield* recover(`The ${who} did not complete its assignment:\n${failure}\n\nThe driver asks the ${who} to try again after your reply.`);
        text = `${whereYouAre(round)}\n\nYour last reply did not complete this round's assignment:\n${failure}\n\nRecovery agent's report:\n${recovery}\n\nContinue the same assignment from the current state of the branch and the round dir, finish it, and reply as the assignment requires.`;
      }
    }
    /** The gate on the branch's head: Build, then the check and probe shards at once, then Report; its verdict. */
    async function* gate(dir: string): Steps<GateResult> {
      const view = yield [graph.Message.create(c.edges.get("Driver~>Build")!, { dir })];
      const result = view.messages.get(graph.EdgeId.create("Report~>Driver"))?.[0] as GateResult | undefined;
      if (result === undefined) throw new Error("the gate returned no report");
      return result;
    }
    if (round.gateOnly) {
      const result = yield* gate(join(round.stateDir, "gate"));
      if (result.failed) throw new Error(result.text);
      console.error(result.text);
      return result.text;
    }
    let review = "";
    for (let n = 0; n < round.rounds; n++) {
      signal.throwIfAborted();
      const iter = await nextIter(round);
      const tests = yield* attempt("begin the round: merge the base branch, build", async () => {
        const text = await beginRound(round, iter);
        console.error(`=== round ${round.iter}: branch ${round.branch} from ${round.baseSha.slice(0, 9)} ===`);
        if (!round.skipBuild) await build(round, round.roundDir);
        return text;
      });
      let change = yield* phase("Implementer", yield* phase("TestGenerator", tests, (report) => checkTests(round, report)), (report) => checkChange(round, report));
      const gateDir = join(round.roundDir, "gate");
      let passed = "";
      while (!("abort" in change)) {
        const checked = yield* gate(gateDir);
        console.error(`round ${round.iter}: gate ${checked.failed ? "failed" : "passed"}`);
        if (!checked.failed) {
          passed = checked.text;
          break;
        }
        change = yield* phase("Implementer", `${whereYouAre(round)}\n\nThe gate failed on the branch as you left it:\n${checked.text}\n\nIts merged summary (lean-proof-summary.md) and logs (lean-proof-logs/) are under ${gateDir}. Make the gate pass (a check that already failed at ${round.baseSha} counts too), commit, bring CHANGE_SUMMARY.md, PR_TITLE.txt and PR_BODY.md up to date, and reply; or write ABORT.md if that cannot be done soundly in this round.`, (report) => checkChange(round, report));
      }
      if ("abort" in change) {
        review = `ABORT: ${change.abort}`;
        await dropRound(round, review);
        continue;
      }
      const { title, assignment } = change;
      const reviewBase = await head(round);
      const verdict = yield* phase("Reviewer", `${assignment}\n\nThe driver's gate passed on this change (its merged summary and logs are under ${gateDir}):\n${passed}`, (report) => checkReview(round, reviewBase, report));
      review = verdict.review;
      if (!verdict.approved) {
        await dropRound(round, review);
        continue;
      }
      if (!round.noPush) yield* attempt("push the round and comment on the pull request", () => publish(round, title, review, passed));
      await record(round, round.noPush ? "approved (--no-push)" : "pushed", review);
    }
    return review;
  }, c.policy);
};

/** loop.sh preflight: the state subvolume, the worktree of the clone on `branch` (as on the fork; a half-finished round is discarded), and z3test. */
async function preflight(branch: string, signal: AbortSignal): Promise<void> {
  if (!existsSync(paths.seed)) await Bun.$`btrfs subvolume create ${paths.seed}`.quiet();
  if ((await stat(paths.seed)).ino !== 256) throw new Error(`${paths.seed} is not a btrfs subvolume; run: btrfs subvolume create ${paths.seed}`);
  if (!existsSync(join(paths.sourceRepo, ".git"))) throw new Error(`${paths.sourceRepo} is not a Git clone (JUNCO_LEAN_REPO)`);
  if (/Z3Prover\/z3\b.*\(push\)/.test((await Bun.$`git -C ${paths.sourceRepo} remote -v`.quiet().text()))) throw new Error("a remote of the clone can push to Z3Prover/z3; run: git remote set-url --push <remote> DISABLED");
  if (!existsSync(join(paths.repoDir, ".git"))) {
    await Bun.$`git -C ${paths.sourceRepo} fetch -q origin`.quiet();
    await Bun.$`git -C ${paths.sourceRepo} worktree add -q --detach ${paths.repoDir} origin/HEAD`.quiet();
  }
  if (!existsSync(join(paths.z3testDir, ".git"))) await Bun.$`git clone -q --depth 1 https://github.com/Z3Prover/z3test.git ${paths.z3testDir}`.quiet();
  else await Bun.$`git -C ${paths.z3testDir} pull -q --ff-only`.quiet().nothrow();
  await Bun.$`git -C ${paths.repoDir} fetch -q origin ${branch}`.quiet();
  await Bun.$`git -C ${paths.repoDir} checkout -q -f -B ${branch} FETCH_HEAD`.quiet();
  signal.throwIfAborted();
}

/** loop.sh build_z3: the Release build and the Lean project; logs in `logDir`. */
async function build(round: Round, logDir: string): Promise<void> {
  if (!existsSync(join(round.buildDir, "CMakeCache.txt"))) {
    console.error(`configuring z3 build in ${round.buildDir} (log: ${logDir}/configure.log)`);
    await writeFile(join(logDir, "configure.log"), await Bun.$`cmake -S ${round.repoDir} -B ${round.buildDir} -DCMAKE_BUILD_TYPE=Release -DZ3_BUILD_PYTHON_BINDINGS=ON`.quiet().text());
  }
  console.error(`building z3 (log: ${logDir}/build.log)`);
  await writeFile(join(logDir, "build.log"), await Bun.$`cmake --build ${round.buildDir} --parallel ${round.buildJobs}`.quiet().text());
  console.error(`building the Lean project (log: ${logDir}/lean-build.log)`);
  await writeFile(join(logDir, "lean-build.log"), await Bun.$`./scripts/check_lean.sh`.cwd(round.repoDir).quiet().text());
}

/** One persistent graph; `run()` returns only under --rounds N or --gate (the Driver reaches $sink) or on failure. */
export async function runLoop(ladder: schedules.ModelLadder, tracers: readonly tracer.DataflowTracer[], recorder: syntax.JuncoArgs["recorder"], signal: AbortSignal,
  settings: Pick<Round, "baseBranch" | "baseRepo" | "branch" | "fork" | "noPush" | "pr" | "rounds" | "skipBuild" | "buildJobs" | "gateOnly">): Promise<void> {
  const history = join(paths.stateDir, "HISTORY.md");
  if (!existsSync(history)) await writeFile(history, HISTORY_HEADER);
  const round: Round = { iter: 0, baseSha: "", roundDir: "", ...settings, ...paths };
  // ponytail: EmptyPolicy because roles run strictly one after another on one branch; LockPolicy
  // would make the Implementer wait on files the TestGenerator wrote until it released them.
  // An agent's command is killed after 45 minutes of CPU time, so a hung test cannot park a round forever.
  const collection = await tools.ToolCollection.create(paths.repoDir, { policy: tools.EmptyPolicy, recorder, bash: { commandPrefix: "ulimit -t 2700" } });
  try {
    const execution = await JuncoGraph.fromYaml(document, {
      args: { cwd: paths.repoDir, policy: tools.EmptyPolicy, collection, tracers, recorder, context: round, signal, code: { Driver, Build, LeanProofs, LeanProbe, Report } },
      parameters: { scheduler: () => schedules.parallel(), ladder },
    });
    try {
      execution.graph.source.enqueue({ messages: new Map([[graph.EdgeId.create("start"), ["start"]]]), values: new Map() });
      await execution.run({ signal });
    } finally {
      await execution.graph.close();
    }
  } finally {
    await collection.close();
  }
}

export async function main(args: readonly string[], signal: AbortSignal): Promise<void> {
  const gateOnly = args.includes("--gate"), noPush = gateOnly || args.includes("--no-push"), skipBuild = args.includes("--skip-build");
  let pr: Round["pr"];
  if (!noPush) {
    const login = (await Bun.$`gh api user -q .login`.quiet().text()).trim();
    if (!FORK.startsWith(`${login}/`)) throw new Error(`gh is logged in as ${login}, but the fork is ${FORK}; use --no-push or log in as the fork owner`);
    const prHead = `${FORK.split("/")[0]}:${PR_BRANCH}`;
    const view = await Bun.$`gh pr view ${prHead} -R ${PR_REPO} --json number,url,state`.quiet().nothrow();
    const found = view.exitCode === 0 ? (view.json() as { number: number; url: string; state: string }) : undefined;
    if (found?.state !== "OPEN") throw new Error(`no open pull request ${prHead} -> ${PR_REPO}; create the branch and the pull request first`);
    pr = { repo: PR_REPO, number: found.number, url: found.url };
    console.error(`pull request: ${pr.url}`);
  }
  const models = await ModelRuntime.create({ allowModelNetwork: true, refreshOnCreate: false, signal });
  let refreshed = await models.refresh({ allowNetwork: true, signal });
  // The cold Copilot token exchange regularly overruns pi-ai's 5 s catalog timeout once; the warm retry takes ~2 s.
  if (!refreshed.aborted && refreshed.errors.size > 0) refreshed = await models.refresh({ allowNetwork: true, signal });
  if (refreshed.aborted || refreshed.errors.size > 0) {
    throw new AggregateError([
      ...(refreshed.aborted ? [new Error("Model catalog refresh aborted")] : []),
      ...[...refreshed.errors].map(([provider, error]) => new Error(`${provider}: ${error.message}`, { cause: error })),
    ], "Model catalog refresh failed");
  }
  if (!(await models.listCredentials({ signal })).some(({ providerId }) => providerId === provider)) throw new Error(`no saved Pi login for provider ${provider}`);
  const ladder = new schedules.ModelLadder(models, LADDER); // rejects models absent from the catalog or unsupported thinking
  await preflight(PR_BRANCH, signal);
  const at = args.indexOf("--rounds");
  const rounds = at < 0 ? Infinity : Number(args[at + 1]);
  process.env.PYTHONPATH = join(paths.buildDir, "python");
  process.env.Z3_EXE = join(paths.buildDir, "z3");
  process.env.Z3_SOURCE = paths.repoDir;
  // Grafana: one metrics session for the whole run; all metrics and probes carry dashboard=DASHBOARD.uid.
  const recorder = await tracer.GrafanaRecorder.create({ url: process.env.GRAFANA_URL, dashboard: DASHBOARD.uid, title: DASHBOARD.title, panels: PANELS });
  console.error(`grafana: ${recorder.dashboardUrl}`);
  try {
    const frontend = await JuncoFrontend.listen({ host: "0.0.0.0", port: 3001 });
    console.error(`monitor: ${frontend.url}`);
    try {
      await runLoop(ladder, [frontend], recorder, signal, {
        baseBranch: BASE_BRANCH, baseRepo: `https://github.com/${PR_REPO}.git`, branch: PR_BRANCH, fork: FORK,
        noPush, pr, rounds, skipBuild, buildJobs: BUILD_JOBS, gateOnly,
      });
    } finally {
      await frontend.close();
    }
  } finally {
    // A failed metrics push must not hide the loop's own error.
    await recorder.close().catch((error: unknown) => console.error(String(error)));
  }
}

if (import.meta.main) {
  const interrupt = new AbortController();
  process.once("SIGINT", () => interrupt.abort(new Error("SIGINT")));
  try {
    await main(process.argv.slice(2), interrupt.signal);
  } catch (error) {
    console.error(error);
    process.exitCode = interrupt.signal.aborted ? 130 : 1;
  }
}
