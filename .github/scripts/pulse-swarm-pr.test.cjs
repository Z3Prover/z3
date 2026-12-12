const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const {roundReport} = require('./pulse-swarm-report.cjs');
const {publishCandidates} = require('./pulse-swarm-pr.cjs');

const patch = 'diff --git a/fstar/Example.fst b/fstar/Example.fst\n' +
    'index 1111111..2222222 100644\n--- a/fstar/Example.fst\n+++ b/fstar/Example.fst\n' +
    '@@ -1 +1,2 @@\n module Example\n+let repair = 1\n';

function fixture(t) {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-pr-test-'));
    t.after(() => fs.rmSync(directory, {recursive: true, force: true}));
    const meta = {run_id: 42, attempt: 2, lane: 'fstar-1', source_sha: 'a'.repeat(40), control_sha: 'b'.repeat(40)};
    const benchmark = 'fstar/benchmarks/fstar-build/pulse/example.smt2';
    const target = {path: benchmark, sha256: 'c'.repeat(64), git_blob: 'd'.repeat(40), status: 'PARTIAL',
        expected_queries: 1, observed_queries: 1, diagnostics_complete: true,
        groups: [{family: 'quant-intro', query: 1, count: 2, first_node: 7, shape: 'eq(x,x)', shape_truncated: false}]};
    const baseline = {...meta, origin: 'immutable-pre-agent', assigned: 1, attempted: 1, skipped_accepted: 0,
        scope_complete: true, cases: [target], target};
    const outcome = {...meta, status: 'improved-candidate', has_patch: true, validation_passed: true,
        independently_certified: false, investigations: [],
        query_changes: [{path: benchmark, sha256: target.sha256, query: 1, before_pending: 2, after_pending: 1}],
        improved_rules: [{family: 'quant-intro', path: benchmark, query: 1, before: 2, after: 1}]};
    const jobs = [{name: 'swarm / fstar-1 on worker', steps: [
        'Fresh-cache verification and same-query candidate replay',
        'Record measured proof-gap progress rather than agent completion',
        'Summarize failure phase and measured rule improvements without transcripts',
        'Retain sanitized outcome separately from agent reports',
        'Retain verified candidate patch for pull request'].map(name => ({name, conclusion: 'success'}))}];
    const writes = [], pulls = [];
    let branch = null, base = meta.source_sha, changedBranch = false;
    const github = {rest: {git: {
        getCommit: async args => ({data: args.commit_sha === meta.source_sha ? {tree: {sha: 'root-tree'}} :
            {tree: {sha: changedBranch ? 'different-tree' : 'candidate-tree'}, parents: [{sha: meta.source_sha}]}}),
        getTree: async args => ({data: {tree: args.tree_sha === 'root-tree' ?
            [{path: 'fstar', type: 'tree', mode: '040000', sha: 'fstar-tree'}] :
            [{path: 'Example.fst', type: 'blob', mode: '100644', sha: 'original-blob'}]}}),
        getBlob: async () => ({data: {encoding: 'base64', size: 15,
            content: Buffer.from('module Example\n').toString('base64')}}),
        createTree: async args => { writes.push(['tree', args]); return {data: {sha: 'candidate-tree'}}; },
        getRef: async args => {
            if (args.ref === 'heads/feat/fstar-independent-proof-checker') return {data: {object: {sha: base}}};
            assert.equal(args.ref, 'heads/pulse-swarm/42-2/fstar-1');
            if (!branch) throw Object.assign(new Error('missing'), {status: 404});
            return {data: {object: {sha: branch}}};
        },
        createCommit: async args => { writes.push(['commit', args]); return {data: {sha: 'candidate-commit'}}; },
        createRef: async args => { writes.push(['ref', args]); branch = args.sha; },
        updateRef: async () => assert.fail('Never update or force-push any existing branch'),
    }, pulls: {
        list: async args => {
            assert.equal(args.base, 'feat/fstar-independent-proof-checker');
            assert.equal(args.head, 'Z3Prover:pulse-swarm/42-2/fstar-1');
            assert.equal(args.state, 'all');
            return {data: pulls};
        },
        create: async args => { writes.push(['pr', args]);
            pulls.push({html_url: 'https://github.com/Z3Prover/z3/pull/999', state: 'open'});
            return {data: pulls[0]}; },
    }}};
    const writePatch = value => {
        const folder = path.join(directory, 'pulse-swarm-candidate-fstar-1');
        fs.mkdirSync(folder, {recursive: true});
        fs.writeFileSync(path.join(folder, 'change.patch'), value);
        outcome.patch_sha256 = crypto.createHash('sha256').update(value).digest('hex');
    };
    writePatch(patch);
    const report = () => roundReport({runId: 42, attempt: 2, sourceSha: meta.source_sha,
        controlSha: meta.control_sha, baselines: [baseline], outcomes: [outcome]});
    const publish = () => publishCandidates({github, report: report(), jobs, directory});
    return {directory, meta, baseline, outcome, jobs, github, writes, pulls, writePatch, publish,
        advanceBase: () => { base = 'e'.repeat(40); }, changeBranch: () => { changedBranch = true; }};
}

test('validated patches open one reviewable PR into their source branch, with measured rules and no merge', async t => {
    const f = fixture(t);
    assert.equal((await f.publish())[0].status, 'created');
    const tree = f.writes.find(([kind]) => kind === 'tree')[1];
    assert.equal(tree.base_tree, 'root-tree');
    assert.deepEqual(tree.tree, [{path: 'fstar/Example.fst', mode: '100644', type: 'blob',
        content: 'module Example\nlet repair = 1\n'}]);
    const commit = f.writes.find(([kind]) => kind === 'commit')[1];
    assert.deepEqual(commit.parents, [f.meta.source_sha]);
    assert.match(commit.message, /Co-authored-by: Copilot/);
    assert.equal(f.writes.find(([kind]) => kind === 'ref')[1].ref, 'refs/heads/pulse-swarm/42-2/fstar-1');
    const pr = f.writes.find(([kind]) => kind === 'pr')[1];
    assert.equal(pr.base, 'feat/fstar-independent-proof-checker');
    assert.equal(pr.draft, false);
    assert.match(pr.body, /quant-intro, query 1: 2 -> 1/);
    assert.match(pr.body, /Not independently certified/);
    assert.match(pr.body, new RegExp(f.outcome.patch_sha256));
    f.pulls[0].state = 'closed';
    assert.equal((await f.publish())[0].status, 'existing');
    assert.equal(f.writes.filter(([kind]) => kind === 'pr').length, 1);
    assert.equal(f.writes.filter(([kind]) => kind === 'ref').length, 1);
    f.changeBranch();
    assert.match((await f.publish())[0].error, /refusing to overwrite/);
});

test('a single flattened download publishes its digest-bound candidate only once', async t => {
    const f = fixture(t), folder = path.join(f.directory, 'pulse-swarm-candidate-fstar-1');
    fs.renameSync(path.join(folder, 'change.patch'), path.join(f.directory, 'change.patch'));
    fs.rmdirSync(folder);
    assert.equal((await f.publish())[0].status, 'created');
    assert.equal((await f.publish())[0].status, 'existing');
    assert.equal(f.writes.filter(([kind]) => kind === 'pr').length, 1);
});

test('flattened PR downloads reject extra files and digest drift before writes', async t => {
    for (const variant of ['extra', 'digest']) await t.test(variant, async t => {
        const f = fixture(t), folder = path.join(f.directory, 'pulse-swarm-candidate-fstar-1');
        fs.renameSync(path.join(folder, 'change.patch'), path.join(f.directory, 'change.patch'));
        fs.rmdirSync(folder);
        if (variant === 'extra') {
            fs.writeFileSync(path.join(f.directory, 'extra.txt'), 'unexpected');
            await assert.rejects(f.publish, /Unexpected candidate artifact/);
        } else {
            fs.appendFileSync(path.join(f.directory, 'change.patch'), '\n');
            assert.match((await f.publish())[0].error, /digest mismatch/);
        }
        assert.equal(f.writes.length, 0);
    });
});

test('advancing the source branch creates a draft requiring revalidation, never an automatic rebase', async t => {
    const f = fixture(t);
    f.advanceBase();
    assert.equal((await f.publish())[0].status, 'draft');
    const pr = f.writes.find(([kind]) => kind === 'pr')[1];
    assert.equal(pr.draft, true);
    assert.match(pr.body, /requires revalidation/);
});

test('missing validation, wrong provenance, mismatched patches and failed upload never publish', async t => {
    const f = fixture(t);
    f.jobs[0].steps[0].conclusion = 'failure';
    await assert.rejects(f.publish, /schema/);
    f.jobs[0].steps[0].conclusion = 'success';
    f.jobs[0].steps.at(-1).conclusion = 'failure';
    assert.match((await f.publish())[0].error, /not retained/);
    f.jobs[0].steps.at(-1).conclusion = 'success';
    f.outcome.patch_sha256 = 'f'.repeat(64);
    assert.match((await f.publish())[0].error, /digest mismatch/);
    f.outcome.source_sha = 'e'.repeat(40);
    await assert.rejects(async () => f.publish(), /provenance/);
    assert.equal(f.writes.length, 0);
});

test('traversal, workflow writes, immutable benchmarks, symlinks, executable modes and malformed patches fail closed', async t => {
    const f = fixture(t);
    for (const value of [
        patch.replaceAll('fstar/Example.fst', '../outside.fst'),
        patch.replaceAll('fstar/Example.fst', '.github/workflows/evil.yml'),
        patch.replaceAll('fstar/Example.fst', 'fstar/benchmarks/fstar-build/evil.smt2'),
        patch.replace('index 1111111..2222222 100644', 'old mode 100644\nnew mode 120000\nindex 1111111..2222222'),
        patch.replace('index 1111111..2222222 100644', 'old mode 100644\nnew mode 100755\nindex 1111111..2222222'),
        'not a patch\n',
    ]) {
        f.writePatch(value);
        assert.equal((await f.publish())[0].status, 'failed');
        assert.equal(f.writes.length, 0);
    }
});

test('no measured improvement produces no PR or repository API calls', async t => {
    const f = fixture(t);
    fs.rmSync(path.join(f.directory, 'pulse-swarm-candidate-fstar-1'), {recursive: true});
    Object.assign(f.outcome, {status: 'no-repair', has_patch: false, validation_passed: false,
        query_changes: [], improved_rules: []});
    delete f.outcome.patch_sha256;
    assert.deepEqual(await f.publish(), []);
    assert.equal(f.writes.length, 0);
});
