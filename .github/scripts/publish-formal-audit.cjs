const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

const profiles = {
    fstar: {
        label: "F*", title: "Fstar NFV PR audit", language: "fstar",
        commitSources: false,
        filename: /^[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\.fst$/,
        preview: "F* model",
        scope: "This is a scoped semantic source audit, not mechanized verification of the C++ implementation or the entire PR.",
    },
    vercors: {
        label: "VerCors", title: "VerCors C++ NFV PR audit", language: "cpp",
        commitSources: true,
        filename: /^[A-Za-z][A-Za-z0-9_]*\.(?:cpp|hpp)$/,
        preview: "VerCors C++ audit sources",
        scope: "This verifies selected annotated C++ extracts within VerCors's supported semantics, not the complete C++ implementation or the entire PR. Source correspondence and environment assumptions remain explicit review obligations.",
    },
    "sea-mlir": {
        label: "sea-mlir", title: "sea-mlir NFV PR audit", language: "mlir",
        commitSources: false, anyBase: true,
        markerVersion: "source-v3",
        filename: /^[A-Za-z][A-Za-z0-9_]*\.(?:mlir|c|cpp|h|hpp)$/,
        preview: "sea-mlir audit models",
        scope: "This checks selected translated models with the pinned sea-mlir release, not the complete C++ implementation or the entire PR. Source correspondence, C++ undefined behavior, bounds, and environment assumptions remain explicit review obligations. Solver-backed unsat is not an independently checked proof certificate.",
    },
};

function validatePayload(text, expectedSha, profile) {
    if (typeof text !== "string" || Buffer.byteLength(text) > 256 * 1024)
        throw new Error("Audit payload exceeds 256 KiB or is not a string");
    const data = JSON.parse(text);
    if (data.head_sha !== expectedSha || !/^[0-9a-f]{40}$/.test(expectedSha))
        throw new Error("Audit revision does not match the triggering head");
    if (!["proved", "counterexample", "inconclusive"].includes(data.verdict))
        throw new Error("Invalid audit verdict");
    for (const key of ["summary", "report", "verification_log"]) {
        if (typeof data[key] !== "string" || !data[key].trim())
            throw new Error(`Missing audit ${key}`);
    }
    if (data.summary.length > 2000 || data.report.length > 48000)
        throw new Error("Audit summary or report exceeds its limit");
    if (profile.language === "mlir" && data.files &&
        typeof data.files === "object" && !Array.isArray(data.files))
        data.files = Object.entries(data.files).map(([name, content]) => ({ name, content }));
    if (!Array.isArray(data.files) || data.files.length > 8)
        throw new Error("Expected at most eight proof modules");
    const names = new Set();
    for (const file of data.files) {
        if (!file || typeof file.name !== "string" ||
            !profile.filename.test(file.name) ||
            names.has(file.name.toLowerCase()))
            throw new Error("Invalid or duplicate proof module filename");
        if (typeof file.content !== "string" || !file.content.trim() ||
            (Buffer.byteLength(file.content) > 64 * 1024 &&
             !(profile.language === "mlir" && file.name.endsWith(".mlir"))))
            throw new Error("Empty or oversized proof module");
        names.add(file.name.toLowerCase());
    }
    if (data.verdict !== "inconclusive" && data.files.length === 0)
        throw new Error("A conclusive audit requires proof sources");
    if (profile.language === "cpp" && data.verdict !== "inconclusive" &&
        !data.files.some(file => file.name.endsWith(".cpp")))
        throw new Error("A conclusive C++ audit requires a .cpp verification unit");
    if (profile.language === "mlir" && data.verdict !== "inconclusive" &&
        !data.files.some(file => file.name.endsWith(".mlir")))
        throw new Error("A conclusive sea-mlir audit requires a .mlir verification unit");
    if (profile.language === "mlir") {
        data.translation ??= data.files.length ? "handwritten-model" : "unavailable";
        if (!["compiled-source", "handwritten-model", "unavailable"].includes(data.translation))
            throw new Error("Invalid sea-mlir translation kind");
        const hasCompiledSource = data.files.some(file => /\.(?:c|cpp)$/.test(file.name));
        const hasMlir = data.files.some(file => file.name.endsWith(".mlir"));
        if (data.translation === "compiled-source" && (!hasCompiledSource || !hasMlir)) {
            if (data.verdict === "inconclusive" && data.files.length === 0)
                data.translation = "unavailable";
            else
                throw new Error("Compiled-source evidence requires C/C++ source and generated MLIR");
        }
        if (data.translation === "unavailable" && data.verdict !== "inconclusive")
            throw new Error("Unavailable translation must be inconclusive");
    }
    return data;
}

function auditMarker(backend, profile, sha) {
    return `<!-- ${backend}-nfv-audit:${profile.markerVersion ? profile.markerVersion + ":" : ""}${sha} -->`;
}

async function resolvePullRequest(github, context, baseRef = "master") {
    if (context.eventName !== "workflow_dispatch")
        return context.payload.pull_request;
    const { pr_number, head_sha } = context.payload.inputs || {};
    if (!/^[1-9][0-9]*$/.test(pr_number) || !Number.isSafeInteger(Number(pr_number)) ||
        !/^[0-9a-f]{40}$/.test(head_sha))
        throw new Error("Manual audit requires a PR number and exact head SHA");
    const { data: pr } = await github.rest.pulls.get({
        ...context.repo, pull_number: Number(pr_number),
    });
    if (pr.state !== "open" || (baseRef && pr.base.ref !== baseRef) || pr.head.sha !== head_sha)
        throw new Error("Manual audit target is closed, stale, or has an unsupported base");
    return pr;
}

async function publish({ github, context, core, payload, artifactDir, staged = false }, backend, profile) {
    const baseRef = profile.anyBase ? null : "master";
    const eventPr = await resolvePullRequest(github, context, baseRef);
    if (!eventPr || !Number.isSafeInteger(eventPr.number) || eventPr.number < 1)
        throw new Error("Publication requires a triggering pull request");
    const data = validatePayload(payload, eventPr.head.sha, profile);
    const repo = context.repo;
    const { data: pr } = await github.rest.pulls.get({
        ...repo, pull_number: eventPr.number,
    });
    if (pr.state !== "open" || pr.head.sha !== eventPr.head.sha ||
        pr.head.ref !== eventPr.head.ref || pr.base.ref !== eventPr.base.ref ||
        (baseRef && pr.base.ref !== baseRef) ||
        pr.head.repo?.full_name !== eventPr.head.repo?.full_name) {
        core.info("Skipping stale or closed PR audit");
        return { status: "stale" };
    }
    const marker = auditMarker(backend, profile, data.head_sha);
    const comments = await github.paginate(github.rest.issues.listComments, {
        ...repo, issue_number: pr.number, per_page: 100,
    });
    if (comments.some(comment => comment.user?.type === "Bot" &&
        comment.body?.includes(marker))) {
        core.info("Skipping an already published revision");
        return { status: "duplicate" };
    }
    const prefix = `${backend}/audits/pr-${pr.number}/${data.head_sha}/`;
    const files = [
        ...data.files,
        { name: "REPORT.md", content: data.report },
        { name: "verification.log", content: data.verification_log },
    ];
    const runUrl = `${context.serverUrl}/${repo.owner}/${repo.repo}/actions/runs/${context.runId}`;
    const manifest = {
        pull_request: pr.number, head_sha: data.head_sha,
        base_sha: eventPr.base.sha, path_prefix: prefix,
        verdict: data.verdict, run_url: runUrl,
        ...(profile.language === "mlir" ? {
            translation: data.translation, audit_version: profile.markerVersion,
        } : {}),
        files: files.map(file => ({
            name: file.name,
            sha256: crypto.createHash("sha256").update(file.content).digest("hex"),
        })),
    };
    files.push({ name: "manifest.json", content: JSON.stringify(manifest, null, 2) + "\n" });
    fs.mkdirSync(artifactDir, { recursive: true });
    for (const file of files)
        fs.writeFileSync(path.join(artifactDir, file.name), file.content, { flag: "wx" });
    core.setOutput("artifact-path", artifactDir);

    const sameRepo = pr.head.repo.full_name.toLowerCase() ===
        `${repo.owner}/${repo.repo}`.toLowerCase();
    const commitToBranch = sameRepo && profile.commitSources;
    if (commitToBranch && pr.head.ref === pr.base.ref)
        throw new Error("Refusing to modify the base branch");
    if (staged) {
        core.info(`Staged audit: ${commitToBranch ? "commit" : "artifact only"} for ${prefix}`);
        return { status: "staged" };
    }
    let commitUrl;
    if (commitToBranch) {
        // No PR checkout or force push: GitHub appends to exactly the audited head.
        const result = await github.graphql(`
          mutation($input: CreateCommitOnBranchInput!) {
            createCommitOnBranch(input: $input) { commit { url } }
          }`, {
            input: {
                branch: {
                    repositoryNameWithOwner: `${repo.owner}/${repo.repo}`,
                    branchName: pr.head.ref,
                },
                expectedHeadOid: data.head_sha,
                message: { headline: `Add ${profile.label} NFV audit for #${pr.number} at ${data.head_sha.slice(0, 12)}` },
                fileChanges: {
                    additions: files.map(file => ({
                        path: prefix + file.name,
                        contents: Buffer.from(file.content).toString("base64"),
                    })),
                },
            },
        });
        commitUrl = result.createCommitOnBranch.commit.url;
    }
    const evidence = commitUrl
        ? `Audit sources, report, and verification log: ${commitUrl}`
        : "Download the audit sources, report, and log from the run artifacts; no branch writes were attempted.";
    // Neutralize mentions, and keep agent text from closing the collapsed block early.
    const summary = data.summary.replace(/@/g, "@\u200b").replace(/<\/(details|summary)/gi, "<\\/$1");
    const compiledSource = profile.language === "mlir" && data.translation === "compiled-source";
    const oversizedModels = profile.language === "mlir" ? data.files.filter(file =>
        file.name.endsWith(".mlir") && Buffer.byteLength(file.content) > 64 * 1024) : [];
    const previewFiles = compiledSource
        ? data.files.filter(file => /\.(?:c|cpp|h|hpp)$/.test(file.name)) : data.files;
    const modelCharacters = Array.from(previewFiles.map(file => file.content).join("\n\n"));
    const preview = modelCharacters.slice(0, 5000).join("");
    const fenceLength = Math.max(3, ...Array.from(preview.matchAll(/`+/g), match => match[0].length + 1));
    const fence = "`".repeat(fenceLength);
    const modelPreview = modelCharacters.length ? [
        "", `### ${compiledSource ? "Compiled C/C++ audit extracts" : profile.preview}`, "",
        `${fence}${compiledSource ? "cpp" : profile.language}`, preview, fence,
        ...(modelCharacters.length > 5000
            ? ["", "Preview truncated to 5,000 characters; full sources are linked above."]
            : []),
    ] : [];
    // A refutation (counterexample) is shown open. Proved and inconclusive reports are
    // collapsed to their verdict line; verdict and head_sha are validated above, so
    // they are safe in raw HTML.
    const refuted = data.verdict === "counterexample";
    const headline = data.verdict === "proved" ? "no refutations found (proved)" : data.verdict;
    const head = `head <code>${data.head_sha.slice(0, 12)}</code>`;
    const body = [
        marker,
        refuted
            ? `## ${profile.label} NFV audit: refutation found (counterexample) · ${head}`
            : `<details><summary><b>${profile.label} NFV audit: ${headline}</b> · ${head}</summary>`,
        "", `Audited head: \`${data.head_sha}\``, "", summary, "", evidence,
        ...(profile.language === "mlir" ? ["", compiledSource
            ? "**Evidence: compiled C/C++ extract -> Clang 18 -> SeaHorn -> sea-mlir.**"
            : data.translation === "handwritten-model"
                ? "**MODEL ONLY: hand-written MLIR, not source verification.**"
                : "**No completed source translation or model verification.**"] : []),
        `[Workflow run and downloadable evidence (30-day retention)](${runUrl})`,
        ...(oversizedModels.length ? ["",
            `**Oversized MLIR (preview only):** ${oversizedModels.map(file => `\`${file.name}\` (${Buffer.byteLength(file.content)} bytes)`).join(", ")}. Full, unmodified models are retained in the run artifacts; truncated PR previews are not replayable.`,
        ] : []),
        ...modelPreview, "",
        profile.scope,
        "An inconclusive result or an unproved obligation is not evidence of correctness.",
        "", `Generated by [${profile.title}](${runUrl}).`,
        ...(refuted ? [""] : ["", "</details>", ""]),
        `<!-- gh-aw-workflow-id: ${backend}-nfv-audit -->`,
    ].join("\n");
    await github.rest.issues.createComment({
        ...repo, issue_number: pr.number, body,
    });
    return { status: commitToBranch ? "committed" : "artifact", commitUrl };
}

function forBackend(backend) {
    if (!Object.hasOwn(profiles, backend))
        throw new Error("Unknown formal audit backend");
    const profile = profiles[backend];
    return {
        publish: args => publish(args, backend, profile),
        validatePayload: (text, expectedSha) => validatePayload(text, expectedSha, profile),
        marker: sha => auditMarker(backend, profile, sha),
    };
}

module.exports = { forBackend, resolvePullRequest };
