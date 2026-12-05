import { test } from "bun:test";
import assert from "node:assert/strict";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { AssistantMessage } from "@earendil-works/pi-ai";
import { graph, tools } from "junco";
import { Type } from "typebox";
import { Build, Driver, HISTORY_HEADER, LeanProbe, LeanProofs, Report, type GateResult, type Round } from "./wf.ts";

const usage = { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, totalTokens: 0, cost: { input: 0, output: 0, cacheRead: 0, cacheWrite: 0, total: 0 } };
const report = (text: string): AssistantMessage => ({ role: "assistant", stopReason: "stop", content: [{ type: "text", text }], api: "test", provider: "test", model: "test", usage, timestamp: 0 });

test("Driver runs rounds through the roles, recovers, pushes approved rounds and drops the rest", async () => {
  const root = await mkdtemp(join(tmpdir(), "lean-loop-"));
  const repoDir = join(root, "repo"), origin = join(root, "origin.git"), base = join(root, "base.git");
  const git = (...args: string[]) => Bun.$`git -C ${repoDir} ${args}`.quiet();
  const text = async (...args: string[]) => (await git(...args)).text().trim();
  const originTip = async () => (await Bun.$`git -C ${origin} rev-parse loop/lean`.quiet().text()).trim();
  const round: Round = { rounds: 4, skipBuild: true, gateOnly: false, buildJobs: "1", iter: 0, branch: "loop/lean", baseSha: "", roundDir: "", baseRepo: base, baseBranch: "master", fork: "test/fork", repoDir, buildDir: "build", z3testDir: "z3test", stateDir: root, noPush: false };
  const edges = new Map(["TestGenerator", "Implementer", "Reviewer", "Recovery", "Build"].map((who) => [`Driver~>${who}`, graph.Edge.message(`Driver~>${who}`, Type.Unknown())]));
  const d = await Driver({ context: round, policy: tools.EmptyPolicy, graph: undefined as never, label: "check", node: "Driver", edges });
  /** Deliver one payload on `edgeId`; the Task the Driver sends next, with its edge (a gate request as JSON). */
  async function send(edgeId: string, payload: unknown): Promise<{ to: string; text: string }> {
    const step = await d.next({ messages: new Map([[graph.EdgeId.create(edgeId), [payload]]]), values: new Map() });
    assert.equal(step.done, false);
    const batch = step.value as graph.Message<never>[];
    assert.equal(batch.length, 1, "one assignment at a time");
    const to = String(batch[0]!.id);
    if (to === "Driver~>Build") return { to, text: JSON.stringify(batch[0]!.payload) };
    const task: unknown = batch[0]!.payload;
    assert.ok(task && typeof task === "object" && "kind" in task && task.kind === "prompt" && "text" in task && typeof task.text === "string" && "spec" in task && typeof task.spec === "string" && "taskId" in task, `not a Task: ${JSON.stringify(task)}`);
    return { to, text: task.text };
  }
  /** Write the round's tests and TESTS.md; the TestGenerator's report must reach the Implementer. */
  async function tests(content: string) {
    await writeFile(join(repoDir, "tests"), content);
    await writeFile(join(round.roundDir, "TESTS.md"), "Failing coverage test\n");
    const next = await send("TestGenerator~>Driver", report("Pinned the gap"));
    assert.equal(next.to, "Driver~>Implementer");
    assert.match(next.text, /Pinned the gap[\s\S]*Failing coverage test/);
    assert.equal(await text("status", "--porcelain"), "", "leftover tests are committed");
  }
  /** Answer the gate request the Driver sends after the Implementer; what the Driver sends next. */
  async function gate(next: { to: string; text: string }, failed: boolean) {
    assert.equal(next.to, "Driver~>Build");
    assert.deepEqual(JSON.parse(next.text), { dir: join(round.roundDir, "gate") });
    return send("Report~>Driver", { failed, text: `| Lean reconstruction tests | ${failed ? "**FAIL** (exit 1)" : "pass"} | 9s |` });
  }
  /** Write the PR files; the Implementer's change must pass the gate before it reaches the Reviewer. */
  async function change(failFirst = false) {
    await writeFile(join(round.roundDir, "PR_TITLE.txt"), "Close coverage gap\n");
    await writeFile(join(round.roundDir, "PR_BODY.md"), "Verified change\n");
    let next = await send("Implementer~>Driver", report("Implemented"));
    if (failFirst) {
      next = await gate(next, true);
      assert.equal(next.to, "Driver~>Implementer");
      assert.match(next.text, /The gate failed[\s\S]*\*\*FAIL\*\* \(exit 1\)/);
      next = await send("Implementer~>Driver", report("Fixed"));
    }
    next = await gate(next, false);
    assert.equal(next.to, "Driver~>Reviewer");
    assert.match(next.text, /Title: Close coverage gap[\s\S]*gate passed[\s\S]*Lean reconstruction tests \| pass/);
  }
  try {
    await d.next();
    await Bun.$`git init -q --bare ${origin}`.quiet();
    await Bun.$`git init -q --bare -b master ${base}`.quiet();
    await Bun.$`git init -q -b master ${repoDir}`.quiet();
    await git("config", "user.name", "Loop check");
    await git("config", "user.email", "check@example.invalid");
    await writeFile(join(repoDir, "base"), "base\n");
    await git("add", ".");
    await git("commit", "-qm", "base");
    await git("remote", "add", "origin", origin);
    await git("push", "-q", base, "master");
    await git("push", "-q", "origin", "master:refs/heads/loop/lean");
    await git("checkout", "-q", "-B", "loop/lean");
    await writeFile(join(root, "HISTORY.md"), HISTORY_HEADER);
    const history = () => readFile(join(root, "HISTORY.md"), "utf8");

    // Round 1: Recovery after a failed check, then the TestGenerator retries; a failed gate returns to the Implementer; approved and pushed.
    let next = await send("$source~>Driver", "start");
    assert.equal(next.to, "Driver~>TestGenerator");
    assert.match(next.text, /^Round 1\./);
    assert.equal(await text("branch", "--show-current"), "loop/lean");
    assert.equal(round.baseSha, await text("rev-parse", "HEAD"));
    next = await send("TestGenerator~>Driver", report("Wrote nothing"));
    assert.equal(next.to, "Driver~>Recovery");
    assert.match(next.text, /committed no tests/);
    next = await send("Recovery~>Driver", report("RECOVERY: RETRY\nNothing was broken."));
    assert.equal(next.to, "Driver~>TestGenerator");
    assert.match(next.text, /committed no tests[\s\S]*Nothing was broken\./);
    await tests("round 1\n");
    await change(true);
    const clone = join(root, "clone");
    await Bun.$`git clone -q ${base} ${clone} && git -C ${clone} -c user.name=Base -c user.email=base@example.invalid commit -q --allow-empty -m "base moved"`.quiet();
    await Bun.$`git -C ${clone} push -q origin master`.quiet();
    const moved = (await Bun.$`git -C ${clone} rev-parse HEAD`.quiet().text()).trim();
    await writeFile(join(repoDir, "tests"), "reviewer edit to discard\n");
    next = await send("Reviewer~>Driver", report("VERDICT: APPROVE\n\nLooks right."));
    assert.equal(next.to, "Driver~>TestGenerator");
    assert.match(next.text, /^Round 2\./);
    assert.match((await Bun.$`git -C ${origin} log --format=%s loop/lean`.quiet().text()), /include changes left uncommitted by the test generator/, "the approved round is pushed");
    assert.equal(await readFile(join(repoDir, "tests"), "utf8"), "round 1\n", "reviewer edits are discarded");
    assert.match(await history(), /\| 1 \| .*\| pushed \| .*\| VERDICT: APPROVE \|/);
    assert.equal((await git("merge-base", "--is-ancestor", moved, "HEAD").nothrow()).exitCode, 0, "the next round merges the moved base");
    const pushed = await originTip();

    // Round 2: no verdict line requests changes; dropped, not pushed.
    await tests("round 2\n");
    await change();
    next = await send("Reviewer~>Driver", report("No verdict supplied"));
    assert.equal(next.to, "Driver~>TestGenerator");
    assert.match(next.text, /^Round 3\./);
    assert.equal(await originTip(), pushed, "a rejected round is not pushed");
    assert.equal(await readFile(join(repoDir, "tests"), "utf8"), "round 1\n", "a rejected round is reset");
    assert.match(await history(), /\| 2 \| .*\| dropped \| .*\| VERDICT: REQUEST_CHANGES \|/);
    assert.match(await readFile(join(root, "BACKLOG.md"), "utf8"), /Round 2 was dropped/);
    assert.match(await readFile(join(root, "iter-002", "REVIEW.md"), "utf8"), /^VERDICT: REQUEST_CHANGES[\s\S]*No verdict supplied/);

    // Round 3: the Implementer aborts; dropped without a review.
    await tests("round 3\n");
    await writeFile(join(round.roundDir, "ABORT.md"), "Cannot close the gap soundly\n");
    next = await send("Implementer~>Driver", report("Aborted implementation"));
    assert.equal(next.to, "Driver~>TestGenerator");
    assert.match(next.text, /^Round 4\./);
    assert.match(await history(), /\| 3 \| .*\| dropped \| .*\| ABORT: Cannot close the gap soundly \|/);

    // Round 4: Recovery gives up and the loop ends.
    next = await send("TestGenerator~>Driver", report("Wrote nothing"));
    assert.equal(next.to, "Driver~>Recovery");
    await assert.rejects(send("Recovery~>Driver", report("RECOVERY: GIVE_UP\nThe branch is gone.")), /Recovery gave up/);
  } finally {
    await d.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("--gate runs the gate alone and fails with its evidence", async () => {
  const round: Round = { rounds: 0, skipBuild: true, gateOnly: true, buildJobs: "1", iter: 0, branch: "b", baseSha: "", roundDir: "", baseRepo: "", baseBranch: "master", fork: "test/fork", repoDir: "/repo", buildDir: "/repo/build", z3testDir: "/z3test", stateDir: "/state", noPush: true };
  const d = await Driver({ context: round, policy: tools.EmptyPolicy, graph: undefined as never, label: "check", node: "Driver", edges: new Map([["Driver~>Build", graph.Edge.message("Driver~>Build", Type.Unknown())]]) });
  const view = (edgeId: string, payload: unknown) => ({ messages: new Map([[graph.EdgeId.create(edgeId), [payload]]]), values: new Map() });
  try {
    await d.next();
    const step = await d.next(view("$source~>Driver", "start"));
    assert.deepEqual((step.value as graph.Message<never>[])[0]!.payload, { dir: "/state/gate" });
    await assert.rejects(d.next(view("Report~>Driver", { failed: true, text: "red check" })), /red check/);
  } finally {
    await d.close();
  }
});

test("the gate runs lean-proofs.yml's shards on one build and merges them", async () => {
  const root = await mkdtemp(join(tmpdir(), "junco-lean-gate-"));
  const repoDir = join(root, "repo"), dir = join(root, "gate"), calls = join(root, "calls");
  const round: Round = { rounds: 0, skipBuild: true, gateOnly: true, buildJobs: "1", iter: 0, branch: "b", baseSha: "", roundDir: "", baseRepo: "", baseBranch: "master", fork: "test/fork", repoDir, buildDir: join(repoDir, "build"), z3testDir: join(root, "z3test"), stateDir: root, noPush: true };
  // A stand-in for scripts/ci_lean_proofs.sh: logs Z3_LEAN_SKIP_BUILD and its arguments; a merge writes the merged check list and records.
  await mkdir(join(repoDir, "scripts"), { recursive: true });
  await writeFile(join(repoDir, "scripts", "ci_lean_proofs.sh"), [
    "#!/bin/bash",
    `echo "$Z3_LEAN_SKIP_BUILD $*" >> ${calls}`,
    'while (( $# )); do [[ $1 == --out ]] && out=$2; [[ $1 == --merge ]] && merge=1; shift; done',
    'mkdir -p "$out/lean-proof-logs"',
    '[[ -n $merge ]] || exit "${STUB_EXIT:-0}"',
    `printf 'Lean reconstruction tests\\tunittest\\tgate\\t0\\t7\\tx.log\\nBoundary probe\\tprobe\\tprobe\\t1\\t9\\ty.log\\n' > "$out/lean-proof-logs/checks.tsv"`,
    `printf '{"status":"lean-verified"}\\n{"status":"timeout"}\\n' > "$out/lean-proof-matrix.jsonl"`,
    "",
  ].join("\n"), { mode: 0o755 });
  /** `definition` as a primed node; the returned function delivers one payload per edge and returns what the node sends. */
  async function node(definition: typeof Build, ids: string[]) {
    const n = await definition({ context: round, policy: tools.EmptyPolicy, graph: undefined as never, label: "check", node: "n", edges: new Map(ids.map((id) => [id, graph.Edge.message(id, Type.Unknown())])) });
    await n.next();
    return async (inputs: Record<string, unknown>) => {
      const step = await n.next({ messages: new Map(Object.entries(inputs).map(([id, payload]) => [graph.EdgeId.create(id), [payload]])), values: new Map() });
      return (step.value as graph.Message<never>[]).map((message) => ({ to: String(message.id), payload: message.payload as unknown }));
    };
  }
  const logged = async () => (await readFile(calls, "utf8")).trim().split("\n");
  try {
    const build = await node(Build, ["Driver~>Build", "Build~>LeanProofs", "Build~>LeanProbe"]);
    assert.deepEqual(await build({ "Driver~>Build": { dir } }), [{ to: "Build~>LeanProofs", payload: { dir } }, { to: "Build~>LeanProbe", payload: { dir } }]);
    const proofs = await node(LeanProofs, ["Build~>LeanProofs", "LeanProofs~>Report"]);
    assert.deepEqual(await proofs({ "Build~>LeanProofs": { dir } }), [{ to: "LeanProofs~>Report", payload: { dir } }]);
    const probe = await node(LeanProbe, ["Build~>LeanProbe", "LeanProbe~>Report"]);
    assert.deepEqual(await probe({ "Build~>LeanProbe": { dir } }), [{ to: "LeanProbe~>Report", payload: { dir } }]);
    const runs = await logged();
    assert.equal(runs.length, 10);
    assert.ok(runs.every((call) => call.startsWith("1 ")), "no shard builds the Lean project");
    for (const i of [1, 2, 3, 4]) assert.equal(runs.filter((call) => call.endsWith(`--shard ${i}/4 --jobs 2`)).length, 1, "each gated shard runs once");
    for (const i of [1, 2, 3]) assert.equal(runs.filter((call) => call.includes("--probe-only") && call.endsWith(`--shard ${i}/3`)).length, 2, "each probe shard runs once per corpus");
    const report = await node(Report, ["LeanProofs~>Report", "LeanProbe~>Report", "Report~>Driver"]);
    const [green] = await report({ "LeanProofs~>Report": { dir }, "LeanProbe~>Report": { dir } });
    assert.equal((green!.payload as GateResult).failed, false);
    assert.match((green!.payload as GateResult).text, /Lean reconstruction tests \| pass \| 7s[\s\S]*Boundary probe \| pass \| 9s[\s\S]*1 of 2 gated, 0 of 0 probed/);
    assert.equal(((await logged()).at(-1)!.match(/--merge /g) ?? []).length, 10, "every shard is merged");
    // A failed build skips the shards and fails the gate without a merge.
    assert.deepEqual(await proofs({ "Build~>LeanProofs": { dir, error: "no build" } }), [{ to: "LeanProofs~>Report", payload: { dir, error: "no build" } }]);
    const [unbuilt] = await report({ "LeanProofs~>Report": { dir, error: "no build" }, "LeanProbe~>Report": { dir, error: "no build" } });
    assert.deepEqual(unbuilt!.payload, { failed: true, text: "no build" });
    // A shard that does not exit 0 fails the gate even when the merge finds no failed check.
    process.env.STUB_EXIT = "3";
    const [red] = await proofs({ "Build~>LeanProofs": { dir } });
    delete process.env.STUB_EXIT;
    assert.match((red!.payload as { error: string }).error, /^checks-1 exited 3\n/);
    const [failed] = await report({ "LeanProofs~>Report": red!.payload, "LeanProbe~>Report": { dir } });
    assert.equal((failed!.payload as GateResult).failed, true);
    assert.match((failed!.payload as GateResult).text, /checks-4 exited 3/);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});
