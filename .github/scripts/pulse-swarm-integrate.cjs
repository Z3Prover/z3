const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const {execFileSync} = require('node:child_process');
const {readArtifacts, roundReport, verifyJobEvidence} = require('./pulse-swarm-report.cjs');
const {candidateTree} = require('./pulse-swarm-pr.cjs');
const {initialize, compareReplays, trustedGitEnvironment} = require('./pulse-swarm-worker.cjs');
const config = require('../swarm/config.json');

const repo = {owner: 'Z3Prover', repo: 'z3'};
const branch = 'feat/fstar-independent-proof-checker';
const sha = value => /^[a-f0-9]{40}$/.test(value || '');
const hash = value => crypto.createHash('sha256').update(value).digest('hex');
function requireCondition(condition, message) { if (!condition) throw new Error(message); }
function read(filename, limit = 8 * 1024 * 1024) {
    const stat = fs.lstatSync(filename);
    requireCondition(stat.isFile() && !stat.isSymbolicLink() && stat.size <= limit, 'Invalid integration evidence file');
    return fs.readFileSync(filename);
}
const json = filename => JSON.parse(read(filename).toString('utf8').replace(/^\uFEFF/, ''));
const write = (filename, value) => fs.writeFileSync(filename, JSON.stringify(value, null, 2));
function git(source, args, input, index) {
    return execFileSync('git', ['-c', 'core.autocrlf=false', ...args], {cwd: source, input,
        env: {...trustedGitEnvironment(source), ...(index ? {GIT_INDEX_FILE: index} : {})},
        encoding: 'utf8', timeout: 30000,
        maxBuffer: 12 * 1024 * 1024, stdio: ['pipe', 'pipe', 'pipe']});
}

function allowed(name) {
    return /^fstar\/[A-Za-z][A-Za-z0-9_.-]*\.fsti?$/.test(name) ||
        ['fstar/tools/test_native_bridge.ml', 'fstar/tools/test_native_checker.py'].includes(name);
}

function treeFile(source, tree, name) {
    const entry = git(source, ['ls-tree', tree, '--', name]).trim();
    if (!entry) return null;
    const match = /^100644 blob ([a-f0-9]{40})\t/.exec(entry);
    requireCondition(match, 'Candidate file is not a regular non-executable source');
    const text = git(source, ['cat-file', 'blob', match[1]]);
    requireCondition(!text.includes('\0') && git(source, ['hash-object', '--stdin'], text).trim() === match[1],
        'Candidate source must be lossless UTF-8 text');
    return {sha: match[1], text, lines: text.match(/[^\n]*\n|[^\n]+$/g) || []};
}

function combinePatches(source, baseSha, directory, patches) {
    const temporary = fs.mkdtempSync(path.join(directory, 'candidate-indexes-'));
    const files = new Map();
    try {
        const index = path.join(temporary, 'index');
        for (const candidate of [...patches].sort((a, b) => a.lane.localeCompare(b.lane))) {
            git(source, ['read-tree', baseSha], undefined, index);
            // Every original patch must apply independently to the same base, without a three-way merge.
            git(source, ['apply', '--cached', '--whitespace=nowarn', '-'], candidate.patch, index);
            const tree = git(source, ['write-tree'], undefined, index).trim();
            for (const name of candidate.names) {
                if (!files.has(name)) files.set(name, {base: treeFile(source, baseSha, name), versions: []});
                const file = files.get(name), next = treeFile(source, tree, name), edits = [];
                if (file.base && next) {
                    const diff = git(source, ['diff', '--no-ext-diff', '--no-textconv', '--unified=0', baseSha, tree, '--', name]);
                    for (const hunk of diff.matchAll(/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/gm)) {
                        const count = Number(hunk[2] ?? 1), added = Number(hunk[4] ?? 1);
                        const start = Number(hunk[1]) - (count ? 1 : 0);
                        const newStart = Number(hunk[3]) - (added ? 1 : 0);
                        requireCondition(start >= 0 && start + count <= file.base.lines.length &&
                            newStart >= 0 && newStart + added <= next.lines.length, 'Invalid candidate edit range');
                        edits.push({start, count, text: next.lines.slice(newStart, newStart + added).join('')});
                    }
                    requireCondition(edits.length > 0, 'Candidate file has no textual edits');
                }
                file.versions.push({next, edits});
            }
        }
        git(source, ['read-tree', baseSha], undefined, index);
        for (const [name, file] of files) {
            let text;
            if (!file.base || file.versions.some(v => !v.next)) {
                requireCondition(new Set(file.versions.map(v => v.next?.sha ?? null)).size === 1,
                    `Conflicting candidate creation or deletion: ${name}`);
                if (!file.versions[0].next) {
                    git(source, ['update-index', '--force-remove', '--', name], undefined, index);
                    continue;
                }
                text = file.versions[0].next.text;
            } else {
                const groups = new Map();
                for (const {edits} of file.versions) for (const edit of edits) {
                    const key = `${edit.start}:${edit.count}`;
                    if (!groups.has(key)) groups.set(key, {...edit, additions: new Set()});
                    const group = groups.get(key);
                    if (group.additions.has(edit.text)) continue;
                    requireCondition(!group.additions.size || (!edit.count &&
                        ['fstar/tools/test_native_bridge.ml', 'fstar/tools/test_native_checker.py'].includes(name)),
                    `Conflicting candidate edits: ${name}`);
                    group.additions.add(edit.text);
                }
                const edits = [...groups.values()].sort((a, b) => a.start - b.start || a.count - b.count);
                const result = []; let cursor = 0;
                for (const edit of edits) {
                    requireCondition(edit.start >= cursor, `Overlapping candidate edits: ${name}`);
                    result.push(file.base.lines.slice(cursor, edit.start).join(''), ...edit.additions);
                    cursor = edit.start + edit.count;
                }
                result.push(file.base.lines.slice(cursor).join(''));
                text = result.join('');
            }
            const blob = git(source, ['hash-object', '-w', '--stdin'], text).trim();
            git(source, ['update-index', '--add', '--cacheinfo', `100644,${blob},${name}`], undefined, index);
        }
        const tree = git(source, ['write-tree'], undefined, index).trim();
        return Buffer.from(git(source, ['diff', '--binary', '--no-ext-diff', baseSha, tree, '--', 'fstar']));
    } finally { fs.rmSync(temporary, {recursive: true, force: true}); }
}

async function noOtherRound(github, sourceRun) {
    for (const status of ['in_progress', 'queued', 'waiting', 'pending', 'requested']) {
        const {data} = await github.rest.actions.listWorkflowRuns({...repo,
            workflow_id: 'pulse-swarm-workers.yml', branch, status, per_page: 10});
        requireCondition(data.workflow_runs.length < 10 && data.workflow_runs.every(r => r.id === sourceRun ||
            r.id === Number(process.env.GITHUB_RUN_ID)), 'Another swarm round is active or queued');
    }
}

function checkContext(context, baseSha) {
    requireCondition(context.repo.owner === repo.owner && context.repo.repo === repo.repo &&
        context.eventName === 'workflow_dispatch' && context.ref === `refs/heads/${branch}` &&
        sha(baseSha) && context.sha === baseSha && config.integrate_improvements === true &&
        config.source_ref === branch && config.source_repository === 'Z3Prover/z3',
    'Integration requires an approved immutable upstream feature dispatch');
}

async function prepareIntegration({github, context, runId, attempt, baseSha, directory, source}) {
    checkContext(context, baseSha);
    requireCondition(Number.isSafeInteger(runId) && runId > 0 && Number.isSafeInteger(attempt) && attempt > 0,
        'Invalid candidate round');
    const {data: run} = await github.rest.actions.getWorkflowRun({...repo, run_id: runId});
    requireCondition(run.repository.full_name === 'Z3Prover/z3' && run.head_repository.full_name === 'Z3Prover/z3' &&
        run.path === '.github/workflows/pulse-swarm-workers.yml' && run.event === 'workflow_dispatch' &&
        run.head_branch === branch && sha(run.head_sha) && run.run_attempt === attempt &&
        (runId === context.runId || run.status === 'completed'),
    'Candidate round provenance or attempt changed');
    await noOtherRound(github, runId);
    const first = json(path.join(directory, 'baselines', 'pulse-swarm-accepted-fstar-1', 'baseline-analysis.json'));
    const corpusPlan = json(path.join(directory, 'plan.json'));
    requireCondition(corpusPlan.source_sha === first.source_sha &&
        corpusPlan.corpus_repository === 'Z3Prover/z3test' && sha(corpusPlan.corpus_sha),
    'Missing pinned candidate corpus provenance');
    const expected = {runId, attempt, sourceSha: first.source_sha, controlSha: run.head_sha};
    const baselines = readArtifacts(path.join(directory, 'baselines'), 'baseline', expected);
    const outcomes = readArtifacts(path.join(directory, 'outcomes'), 'outcome', expected);
    const report = roundReport({...expected, baselines, outcomes, generatorSha: baseSha});
    requireCondition(report.corpus_sha === corpusPlan.corpus_sha, 'Candidate corpus provenance mismatch');
    requireCondition(report.lanes.every(l => l.baseline && l.outcome), 'Incomplete four-lane evidence');
    const {data} = await github.rest.actions.listJobsForWorkflowRunAttempt({...repo, run_id: runId,
        attempt_number: attempt, per_page: 100});
    requireCondition(data.jobs.length < 100, 'Ambiguous candidate job evidence');
    verifyJobEvidence(outcomes, data.jobs);
    const candidates = report.lanes.filter(l => l.outcome.validation_passed);
    for (const lane of report.lanes) {
        const matches = data.jobs.filter(j => j.name.split(' / ').at(-1).startsWith(`${lane.id} on `));
        requireCondition(matches.length === 1 && matches[0].steps.some(s =>
            s.name === 'Prepare verified native checker without inference' && s.conclusion === 'success') &&
            (!lane.outcome.validation_passed || matches[0].steps.some(s =>
                s.name === 'Scan the assigned scope and pin one reproducible PARTIAL benchmark' && s.conclusion === 'success')),
        'Missing official baseline verification or reproduction');
        if (lane.outcome.validation_passed) requireCondition(matches[0].steps.some(s =>
            s.name === 'Retain verified candidate patch for pull request' && s.conclusion === 'success'),
        'Verified candidate patch was not retained');
    }
    if (!candidates.length) return {status: 'no-candidates'};
    const head = (await github.rest.repos.getCommit({...repo, ref: branch})).data.sha;
    requireCondition(head === baseSha && git(source, ['rev-parse', 'HEAD']).trim() === baseSha &&
        !git(source, ['status', '--porcelain']).trim(), 'Integration base moved or checkout is dirty');
    const changes = [], patches = [];
    const candidateRoot = path.join(directory, 'candidates');
    const singleArtifact = candidates.length === 1 && fs.readdirSync(candidateRoot).join() === 'change.patch';
    for (const lane of candidates) {
        const folder = singleArtifact ? candidateRoot : path.join(candidateRoot, `pulse-swarm-candidate-${lane.id}`);
        requireCondition(!fs.lstatSync(folder).isSymbolicLink() && fs.readdirSync(folder).join() === 'change.patch',
            'Unexpected candidate artifact files');
        const patch = read(path.join(folder, 'change.patch'), 3 * 1024 * 1024);
        requireCondition(patch.length > 0 && hash(patch) === lane.outcome.patch_sha256, 'Verified patch digest mismatch');
        const names = git(source, ['apply', '--numstat', '-z', '-'], patch).split('\0').filter(Boolean)
            .map(row => /^(?:\d+)\t(?:\d+)\t(.+)$/.exec(row)?.[1]);
        requireCondition(names.length > 0 && names.length <= 32 && new Set(names).size === names.length &&
            names.every(name => name && allowed(name)), 'Patch modifies the corpus, harness or unsupported files');
        const summary = git(source, ['apply', '--summary', '-'], patch).trim();
        requireCondition(!summary || summary.split('\n').every(line =>
            /^(?:create|delete) mode 100644 /.test(line.trim())), 'Only regular non-executable candidate sources are eligible');
        patches.push({lane: lane.id, patch, names});
        changes.push({lane: lane.id, patch_sha256: hash(patch), queries: lane.outcome.query_changes});
    }
    const combined = combinePatches(source, baseSha, directory, patches);
    requireCondition(combined.length > 0 && combined.length <= 3 * 1024 * 1024, 'Invalid combined candidate size');
    git(source, ['update-index', '--refresh']);
    git(source, ['apply', '--index', '--whitespace=nowarn', '-'], combined);
    const patch = Buffer.from(git(source, ['diff', '--binary', '--no-ext-diff', baseSha, '--', 'fstar']));
    requireCondition(patch.length > 0 && patch.length <= 3 * 1024 * 1024 &&
        git(source, ['ls-files', '--stage', '-z', '--', 'fstar']).split('\0').filter(Boolean)
            .every(line => /^100644 [a-f0-9]{40} 0\t/.test(line)), 'Invalid combined candidate');
    const targets = report.lanes.map(l => l.baseline.target).filter(Boolean).map(t =>
        ({path: t.path, sha256: t.sha256, expected_queries: t.expected_queries}));
    requireCondition(targets.length > 0 && targets.length <= 4 && changes.every(c => c.queries.every(q =>
        targets.some(t => t.path === q.path && t.sha256 === q.sha256))), 'Missing immutable replay targets');
    const plan = {schema_version: 1, source_run: runId, source_attempt: attempt,
        source_sha: report.source_sha, control_sha: baseSha, base_sha: baseSha,
        corpus_sha: corpusPlan.corpus_sha,
        patch_sha256: hash(patch), tree_sha: git(source, ['write-tree']).trim(), changes, targets};
    fs.writeFileSync(path.join(directory, 'integration.patch'), patch);
    write(path.join(directory, 'integration.json'), plan);
    return {status: 'planned', plan};
}

function checkReplays(plan, before, after) {
    for (const rows of [before, after]) {
        requireCondition(rows.length === plan.targets.length, 'Missing integration replay targets');
        for (let i = 0; i < rows.length; i++) {
            const row = rows[i], target = plan.targets[i];
            requireCondition(row.path === target.path && row.sha256 === target.sha256 && row.outcome === 'COMPLETED' &&
                row.expected_queries === target.expected_queries && row.queries?.length === target.expected_queries &&
                row.queries.every((q, index) => q.query === index + 1 && ['sat', 'unsat'].includes(q.solver) &&
                    (q.solver === 'sat' || (['ACCEPT', 'PARTIAL'].includes(q.verdict) &&
                    Number.isSafeInteger(q.pending) && q.pending >= 0 && ((q.verdict === 'ACCEPT') === (q.pending === 0))))),
            'Incomplete, unknown, rejected or mismatched integration replay');
        }
    }
    const progress = compareReplays(before, after);
    requireCondition(progress.improved_queries > 0, 'Combined checker has no measured improvement');
    for (const change of plan.changes) for (const expected of change.queries) {
        const row = after.find(r => r.path === expected.path && r.sha256 === expected.sha256);
        const query = row?.queries.find(q => q.query === expected.query);
        const baseline = before.find(r => r.path === expected.path && r.sha256 === expected.sha256)
            ?.queries.find(q => q.query === expected.query);
        const reduction = expected.before_pending - expected.after_pending;
        requireCondition(baseline?.solver === 'unsat' && query?.solver === 'unsat' &&
            reduction > 0 && baseline.pending - query.pending >= reduction &&
            ((expected.after_pending !== 0 && expected.after_verdict !== 'ACCEPT') || query.verdict === 'ACCEPT'),
        'Combined checker lost an individually validated improvement');
    }
    return progress;
}

function certify({directory, root, source}) {
    const plan = json(path.join(directory, 'integration.json'));
    const patch = read(path.join(directory, 'integration.patch'));
    const prepared = json(path.join(root, 'output', 'validation-preparation.json'));
    requireCondition(prepared.ready && prepared.isolated === true && prepared.fresh_production_rebuild === true &&
        prepared.source_sha === plan.base_sha && prepared.control_sha === plan.control_sha &&
        prepared.patch_sha256 === plan.patch_sha256 && hash(patch) === plan.patch_sha256 &&
        hash(git(source, ['diff', '--binary', '--no-ext-diff', plan.base_sha, '--', 'fstar'])) === plan.patch_sha256,
    'Combined verified source or preparation receipt changed');
    const progress = checkReplays(plan, json(path.join(root, 'output', 'integration-baseline.json')),
        json(path.join(root, 'output', 'integration-validation.json')));
    const receipt = {schema_version: 1, plan_sha256: hash(read(path.join(directory, 'integration.json'))),
        base_sha: plan.base_sha, control_sha: plan.control_sha, patch_sha256: plan.patch_sha256,
        ...progress, validation_passed: true, isolated: true, fresh_production_rebuild: true, independently_certified: false};
    write(path.join(root, 'output', 'integration-receipt.json'), receipt);
    return receipt;
}

async function publishIntegration({github, context, directory, receiptDirectory, jobs, validationJobId}) {
    const plan = json(path.join(directory, 'integration.json'));
    checkContext(context, plan.base_sha);
    const receipt = json(path.join(receiptDirectory, 'integration-receipt.json'));
    const job = jobs.find(j => j.id === validationJobId);
    requireCondition(job?.conclusion === 'success' && [
        'Prepare verified native checker without inference',
        'Verify the current base and replay every selected input',
        'Fresh-cache combined verification, tests and identical-input replay',
        'Retain the combined validation receipt',
    ].every(name => job.steps.some(s => s.name === name && s.conclusion === 'success')),
    'Missing official combined-validation evidence');
    const patch = read(path.join(directory, 'integration.patch'));
    requireCondition(receipt.schema_version === 1 && receipt.validation_passed === true &&
        receipt.isolated === true && receipt.fresh_production_rebuild === true &&
        receipt.plan_sha256 === hash(read(path.join(directory, 'integration.json'))) &&
        receipt.base_sha === plan.base_sha && receipt.control_sha === context.sha &&
        receipt.patch_sha256 === plan.patch_sha256 && hash(patch) === plan.patch_sha256 &&
        Number.isSafeInteger(receipt.improved_queries) && receipt.improved_queries > 0,
    'Combined validation receipt does not match the hosted plan');
    checkReplays(plan, json(path.join(receiptDirectory, 'integration-baseline.json')),
        json(path.join(receiptDirectory, 'integration-validation.json')));
    await noOtherRound(github, plan.source_run);
    const api = github.rest.git;
    const tree = await candidateTree({github, sourceSha: plan.base_sha, patch});
    requireCondition(tree === plan.tree_sha, 'Reconstructed combined source differs from the verified tree');
    const current = (await api.getRef({...repo, ref: `heads/${branch}`})).data.object.sha;
    const message = `Integrate verified Pulse improvements from ${plan.source_run}-${plan.source_attempt}\n\n` +
        `Combined patch SHA256: ${plan.patch_sha256}\n` +
        `Validation: https://github.com/Z3Prover/z3/actions/runs/${context.runId}\n\n` +
        'Co-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>';
    if (current !== plan.base_sha) {
        const commit = (await api.getCommit({...repo, commit_sha: current})).data;
        requireCondition(commit.tree.sha === tree && commit.parents.length === 1 &&
            commit.parents[0].sha === plan.base_sha && commit.message === message,
        'Feature branch moved; refusing to overwrite or rebase');
        return current;
    }
    const commit = (await api.createCommit({...repo, tree, parents: [plan.base_sha], message})).data;
    // A competing descendant is not an ancestor of this single-parent commit,
    // so the non-forced update rejects it instead of discarding its changes.
    try { await api.updateRef({...repo, ref: `heads/${branch}`, sha: commit.sha, force: false}); }
    catch (error) {
        const actual = (await api.getRef({...repo, ref: `heads/${branch}`})).data.object.sha;
        if (actual !== commit.sha) throw error;
    }
    requireCondition((await api.getRef({...repo, ref: `heads/${branch}`})).data.object.sha === commit.sha,
        'Feature head changed after integration');
    return commit.sha;
}

if (require.main === module) {
    try {
        const root = process.env.SWARM_ROOT, source = process.env.SWARM_SOURCE;
        const directory = path.join(root, 'integration');
        const plan = json(path.join(directory, 'integration.json'));
        const command = process.argv[2];
        if (command === 'init') initialize({root, source, lane: 'fstar-1', runner: process.env.RUNNER_NAME,
            corpus: path.join(path.dirname(source), 'pulse-corpus'),
            focus: 'Combined integration validation without inference',
            plan: {mode: 'work', source_sha: plan.base_sha, corpus_sha: plan.corpus_sha, evidence: []},
            promptFile: path.join(__dirname, '..', 'swarm', 'task.md')});
        else if (command === 'apply') {
            const patch = read(path.join(directory, 'integration.patch'));
            requireCondition(hash(patch) === plan.patch_sha256 && !git(source, ['status', '--porcelain']).trim(),
                'Integration patch or clean baseline changed');
            git(source, ['update-index', '--refresh']);
            git(source, ['apply', '--index', '--whitespace=nowarn', '-'], patch);
            fs.writeFileSync(path.join(root, 'output', 'change.patch'), patch);
            write(path.join(root, 'output', 'handoff.json'), {has_patch: true});
        } else if (command === 'certify') certify({directory, root, source});
        else throw new Error('Unsupported integration command');
    } catch (error) { console.error(error.message); process.exitCode = 1; }
}

module.exports = {allowed, noOtherRound, prepareIntegration, checkReplays, certify, publishIntegration};
