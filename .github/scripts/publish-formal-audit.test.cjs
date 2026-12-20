const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const nodeTest = require("node:test");

function registerPublisherTests(backend) {
    const test = (name, run) => nodeTest(`${backend}: ${name}`, run);
    const { publish, validatePayload, marker } = require(`./publish-${backend}-audit.cjs`);
    const extension = { fstar: ".fst", vercors: ".cpp", "sea-mlir": ".mlir" }[backend];
    const language = { fstar: "fstar", vercors: "cpp", "sea-mlir": "mlir" }[backend];
    const source = { fstar: "module PrAudit\n", vercors: "int audit() { return 0; }\n",
        "sea-mlir": "sea.program @main { sea.halt }\n" }[backend];
    const commitSources = backend === "vercors";

    const sha = "a".repeat(40);
    function payload(overrides = {}) {
        return JSON.stringify({
            head_sha: sha, verdict: "proved", summary: "One selected arithmetic obligation checked.",
            report: "Scoped audit report.", verification_log: "Verifier exited 0.",
            files: [{ name: `PrAudit${extension}`, content: source }], ...overrides,
        });
    }

    function fixture(t, overrides = {}) {
        const dir = fs.mkdtempSync(path.join(os.tmpdir(), `${backend}-nfv-test-`));
        t.after(() => fs.rmSync(dir, { recursive: true }));
        const pr = {
            number: 7, state: "open",
            head: { sha, ref: "feature", repo: { full_name: "Z3Prover/z3" } },
            base: { ref: "master", sha: "b".repeat(40) },
            ...overrides,
        };
        const commits = [], comments = [], outputs = [];
        const args = {
            context: {
                repo: { owner: "Z3Prover", repo: "z3" }, payload: { pull_request: pr },
                serverUrl: "https://github.com", runId: 99,
            },
            github: {
                rest: {
                    pulls: { get: async () => ({ data: pr }) },
                    issues: { listComments() {}, createComment: async item => comments.push(item) },
                },
                paginate: async () => [],
                graphql: async (query, variables) => {
                    commits.push(variables.input);
                    return { createCommitOnBranch: { commit: { url: "https://github.com/commit/audit" } } };
                },
            },
            core: { info() {}, setOutput: (...values) => outputs.push(values) },
            payload: payload(), artifactDir: path.join(dir, "artifact"),
        };
        return { args, pr, commits, comments, outputs };
    }

    test("same-repository publication uses the backend's evidence destination", async t => {
        const { args, commits, comments, outputs } = fixture(t);
        if (!commitSources)
            args.github.graphql = async () => { throw new Error("F* must not write to the PR branch"); };
        assert.equal((await publish(args)).status, commitSources ? "committed" : "artifact");
        assert.equal(commits.length, commitSources ? 1 : 0);
        if (commitSources) {
            assert.equal(commits[0].expectedHeadOid, sha);
            assert.equal(commits[0].branch.branchName, "feature");
            assert.equal(commits[0].fileChanges.additions.length, 4);
            for (const file of commits[0].fileChanges.additions)
                assert.ok(file.path.startsWith(`${backend}/audits/pr-7/${sha}/`));
        }
        assert.equal(fs.readFileSync(path.join(args.artifactDir, `PrAudit${extension}`), "utf8"), source);
        assert.equal(fs.readFileSync(path.join(args.artifactDir, "REPORT.md"), "utf8"), "Scoped audit report.");
        assert.equal(fs.readFileSync(path.join(args.artifactDir, "verification.log"), "utf8"), "Verifier exited 0.");
        assert.deepEqual(outputs, [["artifact-path", args.artifactDir]]);
        const manifest = JSON.parse(fs.readFileSync(path.join(args.artifactDir, "manifest.json")));
        assert.equal(manifest.base_sha, "b".repeat(40));
        assert.equal(manifest.path_prefix, `${backend}/audits/pr-7/${sha}/`);
        assert.equal(manifest.files.length, 3);
        assert.equal(comments.length, 1);
        assert.equal(comments[0].body.includes("https://github.com/commit/audit"), commitSources);
        assert.ok(comments[0].body.includes("https://github.com/Z3Prover/z3/actions/runs/99"));
        if (!commitSources)
            assert.ok(comments[0].body.includes("no branch writes"));
        assert.ok(comments[0].body.includes(`\`\`\`${language}\n${source}\n\`\`\``));
        assert.ok(comments[0].body.includes(marker(sha)));
    });

    test("forks receive artifacts and a comment without any commit", async t => {
        const { args, commits, comments } = fixture(t, {
            head: { sha, ref: "feature", repo: { full_name: "contributor/z3" } },
        });
        assert.equal((await publish(args)).status, "artifact");
        assert.equal(commits.length, 0);
        assert.equal(comments.length, 1);
        assert.ok(fs.existsSync(path.join(args.artifactDir, `PrAudit${extension}`)));
        assert.ok(comments[0].body.includes("no branch writes"));
        assert.ok(comments[0].body.includes(`\`\`\`${language}\n${source}\n\`\`\``));
    });

    test("model previews share a 5,000-character budget while preserving full sources", async t => {
        for (const lengths of [[4999], [5000], [5001], [3000, 3000]]) {
            const { args, comments } = fixture(t);
            const files = lengths.map((length, i) => {
                const prefix = `${source}// `;
                return { name: `PrAudit${i}${extension}`, content: prefix + String(i).repeat(length - prefix.length) };
            });
            args.payload = payload({ files });
            await publish(args);
            const model = files.map(file => file.content).join("\n\n");
            const preview = model.slice(0, 5000);
            assert.ok(comments[0].body.includes(`\n\`\`\`${language}\n${preview}\n\`\`\`\n`));
            assert.equal(comments[0].body.includes("Preview truncated"), model.length > 5000);
            for (const file of files)
                assert.equal(fs.readFileSync(path.join(args.artifactDir, file.name), "utf8"), file.content);
        }
    });

    test("model previews preserve Unicode characters and contain embedded Markdown fences", async t => {
        const { args, comments } = fixture(t);
        const prefix = "module PrAudit\n(*\n```\n````\n</details>\n@everyone\n";
        const preview = prefix + "\u{1f642}".repeat(5000 - prefix.length);
        args.payload = payload({ files: [{ name: `PrAudit${extension}`, content: preview + "OMITTED *)" }] });
        await publish(args);
        assert.ok(comments[0].body.includes(`\n\`\`\`\`\`${language}\n${preview}\n\`\`\`\`\`\n`));
        assert.ok(!comments[0].body.includes("OMITTED"));
        assert.ok(comments[0].body.includes("Preview truncated"));
    });

    test("inconclusive audits without sources omit the model preview", async t => {
        const { args, comments } = fixture(t);
        args.payload = payload({ verdict: "inconclusive", files: [] });
        await publish(args);
        assert.equal(comments.length, 1);
        assert.ok(comments[0].body.includes("NFV audit: inconclusive"));
        assert.ok(!comments[0].body.includes(`\n\`\`\`${language}\n`));
        assert.ok(!comments[0].body.includes("Preview truncated"));
    });

    test("comments are collapsed and agent text cannot close the block early", async t => {
        const { args, comments } = fixture(t);
        args.payload = payload({ summary: "Checked.</details></SUMMARY> visible?" });
        await publish(args);
        const body = comments[0].body;
        assert.ok(body.startsWith(`${marker(sha)}\n<details><summary><b>`));
        assert.ok(body.includes(`NFV audit: no refutations found (proved)</b> · head <code>${sha.slice(0, 12)}</code></summary>\n\n`));
        assert.ok(body.includes("Checked.<\\/details><\\/SUMMARY> visible?"));
        assert.equal(body.match(/<\/details>/g).length, 1);
        assert.ok(/\n\n<\/details>\n\n<!-- gh-aw-workflow-id: [a-z-]+-nfv-audit -->$/.test(body));
    });

    test("refutations are shown open and inconclusive audits stay collapsed", async t => {
        const refuted = fixture(t);
        refuted.args.payload = payload({ verdict: "counterexample" });
        await publish(refuted.args);
        const open = refuted.comments[0].body;
        assert.ok(open.startsWith(`${marker(sha)}\n## `));
        assert.ok(open.includes(`NFV audit: refutation found (counterexample) · head <code>${sha.slice(0, 12)}</code>\n\n`));
        assert.ok(!/<details>|<\/details>/.test(open));
        assert.ok(/\)\.\n\n<!-- gh-aw-workflow-id: [a-z-]+-nfv-audit -->$/.test(open));

        const inconclusive = fixture(t);
        inconclusive.args.payload = payload({ verdict: "inconclusive", files: [] });
        await publish(inconclusive.args);
        const collapsed = inconclusive.comments[0].body;
        assert.ok(collapsed.includes("<details><summary><b>"));
        assert.ok(collapsed.includes("NFV audit: inconclusive</b> · head"));
        assert.ok(!collapsed.includes("no refutations found"));
        assert.equal(collapsed.match(/<\/details>/g).length, 1);
    });

    test("stale, closed, and duplicate audits do not publish", async t => {
        for (const state of ["stale", "closed", "duplicate"]) {
            const { args, pr, commits, comments, outputs } = fixture(t);
            if (state === "stale")
                args.github.rest.pulls.get = async () => ({ data: { ...pr, head: { ...pr.head, sha: "c".repeat(40) } } });
            else if (state === "closed")
                args.github.rest.pulls.get = async () => ({ data: { ...pr, state: "closed" } });
            else
                args.github.paginate = async () => [{
                    user: { type: "Bot" }, body: marker(sha),
                }];
            assert.equal((await publish(args)).status, state === "duplicate" ? "duplicate" : "stale");
            assert.equal(commits.length + comments.length + outputs.length, 0);
        }
    });

    if (commitSources) {
        test("a head race fails explicitly without posting a success comment", async t => {
            const { args, comments } = fixture(t);
            args.github.graphql = async () => { throw new Error("expectedHeadOid does not match"); };
            await assert.rejects(publish(args), /expectedHeadOid/);
            assert.equal(comments.length, 0);
        });
    }

    test("staged output cannot write to GitHub", async t => {
        const { args, commits, comments } = fixture(t);
        assert.equal((await publish({ ...args, staged: true })).status, "staged");
        assert.equal(commits.length + comments.length, 0);
    });

    test("payload validation rejects paths, duplicate files, mismatched SHAs, and false conclusive bundles", () => {
        for (const name of [`../Evil${extension}`, `/Evil${extension}`, `.github/workflows/Evil${extension}`,
            "Evil.fsti", `Evil\\Escape${extension}`, backend === "fstar" ? "Evil.cpp" : "Evil.fst"]) {
            assert.throws(() => validatePayload(payload({ files: [{ name, content: "bad" }] }), sha));
        }
        const file = { name: `PrAudit${extension}`, content: source };
        assert.throws(() => validatePayload(payload({ files: [file, file] }), sha));
        assert.throws(() => validatePayload(payload({ files: [file, { ...file, name: `PRAudit${extension}` }] }), sha));
        assert.throws(() => validatePayload(payload({ head_sha: "c".repeat(40) }), sha));
        assert.throws(() => validatePayload(payload({ files: [] }), sha));
        assert.throws(() => validatePayload(payload({ verdict: "safe" }), sha));
        assert.throws(() => validatePayload(payload({ verdict: "inconclusive", files: [{
            name: backend === "sea-mlir" ? "PrAudit.cpp" : file.name, content: "x".repeat(65537),
        }] }), sha));
        assert.throws(() => validatePayload("x".repeat(256 * 1024 + 1), sha));
        assert.equal(validatePayload(payload({ verdict: "inconclusive", files: [] }), sha).verdict, "inconclusive");
    });

    test("the other verifier's marker does not suppress this audit", async t => {
        const { args, comments } = fixture(t);
        const other = backend === "fstar" ? "vercors" : "fstar";
        args.github.paginate = async () => [{
            user: { type: "Bot" }, body: `<!-- ${other}-nfv-audit:${sha} -->`,
        }];
        await publish(args);
        assert.equal(comments.length, 1);
    });

    test("manual dispatch publishes only for the requested open PR revision", async t => {
        const { args, commits } = fixture(t);
        args.context.eventName = "workflow_dispatch";
        args.context.payload = { inputs: { pr_number: "7", head_sha: sha } };
        assert.equal((await publish(args)).status, commitSources ? "committed" : "artifact");
        assert.equal(commits.length, commitSources ? 1 : 0);
        if (commitSources)
            assert.equal(commits[0].expectedHeadOid, sha);
    });

    if (backend === "sea-mlir") {
        test("oversized MLIR uses a bounded PR preview and preserves complete replay artifacts", async t => {
            for (const translation of ["compiled-source", "handwritten-model"]) {
                for (const content of ["x".repeat(65536), "x".repeat(65537), "\u00e9".repeat(54 * 1024)]) {
                    const { args, comments } = fixture(t);
                    const files = [
                        ...(translation === "compiled-source"
                            ? [{ name: "Audit.cpp", content: "int main() { return 0; }" }] : []),
                        { name: "Audit.mlir", content },
                    ];
                    args.payload = payload({ translation, files: Object.fromEntries(
                        files.map(file => [file.name, file.content])) });
                    await publish(args);
                    assert.equal(comments.length, 1);
                    const body = comments[0].body;
                    const oversized = Buffer.byteLength(content) > 65536;
                    assert.equal(body.includes("Oversized MLIR (preview only)"), oversized);
                    assert.ok(Buffer.byteLength(body) < 65536);
                    assert.ok(!body.includes(content));
                    if (oversized) {
                        assert.ok(body.includes(`Audit.mlir\x60 (${Buffer.byteLength(content)} bytes)`));
                        assert.ok(body.includes("truncated PR previews are not replayable"));
                    }
                    if (translation === "handwritten-model") {
                        assert.ok(body.includes(`\n\x60\x60\x60mlir\n${content.slice(0, 5000)}\n\x60\x60\x60`));
                        assert.ok(body.includes("Preview truncated"));
                    }
                    assert.equal(fs.readFileSync(path.join(args.artifactDir, "Audit.mlir"), "utf8"), content);
                    const manifest = JSON.parse(fs.readFileSync(path.join(args.artifactDir, "manifest.json")));
                    assert.equal(manifest.files.find(file => file.name === "Audit.mlir").sha256,
                        require("node:crypto").createHash("sha256").update(content).digest("hex"));
                }
            }
        });

        test("the old MLIR-first audit does not suppress a source-first rerun", async t => {
            const { args, comments } = fixture(t);
            args.github.paginate = async () => [{
                user: { type: "Bot" }, body: `<!-- sea-mlir-nfv-audit:${sha} -->`,
            }];
            await publish(args);
            assert.equal(comments.length, 1);
            assert.ok(comments[0].body.includes(`<!-- sea-mlir-nfv-audit:source-v3:${sha} -->`));
            assert.ok(comments[0].body.includes("MODEL ONLY"));
            const manifest = JSON.parse(fs.readFileSync(path.join(args.artifactDir, "manifest.json")));
            assert.equal(manifest.translation, "handwritten-model");
        });

        test("compiled-source publication preserves C++ dependencies and labels the evidence", async t => {
            const { args, comments, commits } = fixture(t);
            const files = [
                { name: "Audit.cpp", content: '#include "Audit.hpp"\nint main() { return audit(); }\n' },
                { name: "Audit.hpp", content: "int audit() { return 0; }\n" },
                { name: "Audit.mlir", content: source },
            ];
            args.payload = payload({ translation: "compiled-source", files });
            await publish(args);
            assert.equal(commits.length, 0);
            assert.ok(comments[0].body.includes("Evidence: compiled C/C++ extract"));
            assert.ok(comments[0].body.includes(`\n\x60\x60\x60cpp\n${files[0].content}`));
            assert.ok(!comments[0].body.includes("MODEL ONLY"));
            const manifest = JSON.parse(fs.readFileSync(path.join(args.artifactDir, "manifest.json")));
            assert.equal(manifest.translation, "compiled-source");
            assert.equal(manifest.audit_version, "source-v3");
            for (const file of files) {
                assert.equal(fs.readFileSync(path.join(args.artifactDir, file.name), "utf8"), file.content);
                assert.equal(manifest.files.find(entry => entry.name === file.name).sha256,
                    require("node:crypto").createHash("sha256").update(file.content).digest("hex"));
            }
        });

        test("translation labels cannot claim compiled evidence without source and generated MLIR", () => {
            const model = { name: "Audit.mlir", content: source };
            const sourceUnit = { name: "Audit.cpp", content: "int main() { return 0; }" };
            for (const verdict of ["proved", "inconclusive"]) {
                for (const files of [[model], [sourceUnit], [model, { name: "Audit.hpp", content: "int audit();" }]])
                    assert.throws(() => validatePayload(payload({ verdict, translation: "compiled-source", files }), sha));
                assert.equal(validatePayload(payload({ verdict, translation: "compiled-source",
                    files: [model, sourceUnit] }), sha).translation, "compiled-source");
            }
            assert.equal(validatePayload(payload({
                verdict: "inconclusive", translation: "compiled-source", files: [],
            }), sha).translation, "unavailable");
            assert.throws(() => validatePayload(payload({ translation: "source-proof" }), sha), /translation kind/);
            assert.throws(() => validatePayload(payload({ translation: "unavailable" }), sha), /inconclusive/);
            assert.equal(validatePayload(payload({ verdict: "inconclusive", translation: "unavailable", files: [] }), sha)
                .translation, "unavailable");
        });

        test("manual dispatch publishes evidence for a non-default-base PR without committing", async t => {
            const { args, commits, comments } = fixture(t, {
                base: { ref: "proof-checker", sha: "b".repeat(40) },
            });
            args.context.eventName = "workflow_dispatch";
            args.context.payload = { inputs: { pr_number: "7", head_sha: sha } };
            assert.equal((await publish(args)).status, "artifact");
            assert.equal(commits.length, 0);
            assert.equal(comments.length, 1);
        });
    }

    test("manual dispatch rejects invalid, closed, stale, and wrong-base targets", async t => {
        for (const kind of ["invalid-number", "invalid-sha", "closed", "stale",
            ...(backend === "sea-mlir" ? [] : ["wrong-base"])]) {
            const { args, pr, commits, comments, outputs } = fixture(t);
            args.context.eventName = "workflow_dispatch";
            args.context.payload = { inputs: { pr_number: "7", head_sha: sha } };
            if (kind === "invalid-number")
                args.context.payload.inputs.pr_number = "../7";
            else if (kind === "invalid-sha")
                args.context.payload.inputs.head_sha = "HEAD";
            else if (kind === "closed")
                pr.state = "closed";
            else if (kind === "stale")
                pr.head.sha = "c".repeat(40);
            else
                pr.base.ref = "other";
            await assert.rejects(publish(args), /Manual audit/);
            assert.equal(commits.length + comments.length + outputs.length, 0);
        }
    });
}

for (const backend of ["fstar", "vercors", "sea-mlir"])
    registerPublisherTests(backend);

nodeTest("sea-mlir tool calls preserve arguments and exits and kill unresponsive process trees within one minute",
    { skip: process.platform === "win32", timeout: 75000 }, () => {
        require("node:child_process").execFileSync("bash", [path.join(__dirname, "sea-mlir-tool.test.sh")],
            { timeout: 70000, stdio: "pipe" });
    });

nodeTest("sea-mlir dispatch supports PRs targeting a non-default branch without branch writes", async t => {
    const { resolvePullRequest } = require("./publish-formal-audit.cjs");
    const sha = "a".repeat(40);
    const pr = { state: "open", head: { sha }, base: { ref: "proof-checker" } };
    const github = { rest: { pulls: { get: async () => ({ data: pr }) } } };
    const context = { eventName: "workflow_dispatch", repo: {},
        payload: { inputs: { pr_number: "7", head_sha: sha } } };
    assert.equal(await resolvePullRequest(github, context, null), pr);
    await assert.rejects(resolvePullRequest(github, context), /unsupported base/);
});

nodeTest("sea-mlir conclusive bundles require an MLIR model, not just a C extract", () => {
    const { validatePayload } = require("./publish-sea-mlir-audit.cjs");
    const data = { head_sha: "a".repeat(40), verdict: "proved", summary: "Selected extract",
        report: "Scoped report", verification_log: "Checked",
        files: [{ name: "Audit.c", content: "int main(void) { return 0; }" }] };
    assert.throws(() => validatePayload(JSON.stringify(data), data.head_sha), /verification unit/);
    data.files.push({ name: "Audit.mlir", content: "sea.program @main { sea.halt }" });
    assert.equal(validatePayload(JSON.stringify(data), data.head_sha).files.length, 2);
});

nodeTest("sea-mlir normalizes filename/content maps while retaining all publication bounds", () => {
    const { validatePayload } = require("./publish-sea-mlir-audit.cjs");
    const data = { head_sha: "a".repeat(40), verdict: "inconclusive", summary: "Selected extract",
        report: "Scoped report", verification_log: "Checked",
        files: { "Audit.mlir": "sea.program @main { sea.halt }" } };
    assert.deepEqual(validatePayload(JSON.stringify(data), data.head_sha).files,
        [{ name: "Audit.mlir", content: data.files["Audit.mlir"] }]);
    for (const files of [
        { "../Audit.mlir": "model" },
        { "Audit.mlir": "a", "AUDIT.mlir": "b" },
        { "Audit.mlir": { content: "nested model" } },
        { "Audit.cpp": "x".repeat(65537) },
        Object.fromEntries(Array.from({ length: 9 }, (_, i) => [`Audit${i}.mlir`, "model"])),
        null, "Audit.mlir",
    ])
        assert.throws(() => validatePayload(JSON.stringify({ ...data, files }), data.head_sha));
});

nodeTest("VerCors accepts flat C++ headers but requires a verification unit for conclusive results", () => {
    const { validatePayload } = require("./publish-vercors-audit.cjs");
    const header = { name: "Audit.hpp", content: "int audit();" };
    const data = { head_sha: "a".repeat(40), verdict: "proved", summary: "Selected extract",
        report: "Scoped report", verification_log: "Checked", files: [header] };
    assert.throws(() => validatePayload(JSON.stringify(data), data.head_sha), /verification unit/);
    data.files.push({ name: "Audit.cpp", content: "int audit() { return 0; }" });
    assert.equal(validatePayload(JSON.stringify(data), data.head_sha).files.length, 2);
});
