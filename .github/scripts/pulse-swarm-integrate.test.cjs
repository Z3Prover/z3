const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const {execFileSync} = require('node:child_process');
const {prepareIntegration, checkReplays, certify, publishIntegration} = require('./pulse-swarm-integrate.cjs');
const hash = value => crypto.createHash('sha256').update(value).digest('hex');
const branch = 'feat/fstar-independent-proof-checker';

function fixture(t, {newModule = false, sharedProduction = false, sharedTests = false,
    conflictingProduction = false, deleteFirst = false, noFinalNewline = false, singleCandidate = false} = {}) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-integration-test-'));
    t.after(() => fs.rmSync(root, {recursive: true, force: true}));
    const source = path.join(root, 'source'), directory = path.join(root, 'evidence');
    fs.mkdirSync(path.join(source, 'fstar'), {recursive: true});
    const git = (...args) => execFileSync('git', ['-c', 'core.autocrlf=false', ...args], {cwd: source, encoding: 'utf8'}).trim();
    git('init', '-q'); git('config', 'user.name', 'test'); git('config', 'user.email', 'test@example.invalid');
    git('config', 'core.autocrlf', 'false');
    for (let n = 1; n <= 2; n++) fs.writeFileSync(path.join(source, 'fstar', `Example${n}.fst`),
        `module Example${n}${noFinalNewline ? '' : '\n'}`);
    const native = path.join(source, 'fstar', 'tools', 'test_native_bridge.ml');
    const nativeBase = 'let first = 0\nlet second = 0\n';
    if (sharedTests) {fs.mkdirSync(path.dirname(native), {recursive: true}); fs.writeFileSync(native, nativeBase);}
    const benchmarks = path.join(root, 'pulse-corpus', 'regressions', 'fstar-checker', 'fstar-build', 'pulse');
    fs.mkdirSync(benchmarks, {recursive: true});
    for (let n = 1; n <= 4; n++) fs.writeFileSync(path.join(benchmarks, `${n}.smt2`), '(assert false)\n(check-sat)\n');
    const corpus = path.join(root, 'pulse-corpus');
    const corpusGit = (...args) => execFileSync('git', ['-c', 'core.autocrlf=false', ...args],
        {cwd: corpus, encoding: 'utf8'}).trim();
    corpusGit('init', '-q'); corpusGit('add', '.');
    corpusGit('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '-qm', 'corpus');
    const corpusSha = corpusGit('rev-parse', 'HEAD');
    git('add', '.'); git('commit', '-qm', 'base');
    const baseSha = git('rev-parse', 'HEAD'), jobs = [], writes = [], baselines = [], outcomes = [];
    fs.mkdirSync(directory, {recursive: true});
    fs.writeFileSync(path.join(directory, 'plan.json'), JSON.stringify({source_sha: baseSha,
        corpus_repository: 'Z3Prover/z3test', corpus_sha: corpusSha}));
    for (let n = 1; n <= 4; n++) {
        const lane = `fstar-${n}`, meta = {run_id: 42, attempt: 2, lane, source_sha: baseSha, control_sha: baseSha};
        const target = {path: `regressions/fstar-checker/fstar-build/pulse/${n}.smt2`, sha256: String(n).repeat(64),
            git_blob: String(n).repeat(40), status: 'PARTIAL', expected_queries: 1, observed_queries: 1,
            diagnostics_complete: true, groups: [{family: 'quant-intro', query: 1, count: 2,
                first_node: 7, shape: 'eq(x,x)', shape_truncated: false}]};
        const baseline = {...meta, corpus_sha: corpusSha, origin: 'immutable-pre-agent', assigned: 1, attempted: 1,
            skipped_accepted: 0, scope_complete: true, cases: [target], target};
        const candidate = n <= (singleCandidate ? 1 : 2);
        const outcome = {...meta, status: candidate ? 'improved-candidate' : 'no-repair', has_patch: candidate,
            validation_passed: candidate, independently_certified: false, investigations: [],
            query_changes: candidate ? [{path: target.path, sha256: target.sha256, query: 1, before_pending: 2, after_pending: 1}] : [],
            improved_rules: candidate ? [{family: 'quant-intro', path: target.path, query: 1, before: 2, after: 1}] : []};
        if (candidate) {
            const number = sharedProduction ? 1 : n;
            const filename = path.join(source, 'fstar', `Example${number}.fst`);
            if (deleteFirst && n === 1) fs.rmSync(filename);
            else fs.writeFileSync(filename, `module Example${number}\nlet repair = ${conflictingProduction ? n : 1}` +
                (noFinalNewline ? '' : '\n'));
            if (sharedTests) fs.writeFileSync(native, sharedTests === 'conflict' ?
                nativeBase.replace('let first = 0', `let first = ${n}`) : sharedTests === 'overlap' ?
                (n === 1 ? 'let both = 1\n' : nativeBase.replace('let second = 0', 'let second = 2')) :
                nativeBase.replace('let second', `let lane_${n} = 1\nlet second`));
            let patch = execFileSync('git', ['diff', '--binary', 'HEAD'], {cwd: source});
            if (newModule && (n === 2 || ['shared', 'conflict'].includes(newModule))) patch = Buffer.concat([patch, Buffer.from(
                'diff --git a/fstar/Added.fst b/fstar/Added.fst\nnew file mode 100644\n' +
                '--- /dev/null\n+++ b/fstar/Added.fst\n@@ -0,0 +1 @@\n+module Added' +
                (newModule === 'conflict' ? n : '') + '\n')]);
            fs.writeFileSync(filename, `module Example${number}${noFinalNewline ? '' : '\n'}`);
            if (sharedTests) fs.writeFileSync(native, nativeBase);
            const folder = path.join(directory, 'candidates', `pulse-swarm-candidate-${lane}`);
            fs.mkdirSync(folder, {recursive: true}); fs.writeFileSync(path.join(folder, 'change.patch'), patch);
            outcome.patch_sha256 = hash(patch);
        }
        for (const [kind, name, value] of [['baselines', 'accepted', baseline], ['outcomes', 'analysis', outcome]]) {
            const folder = path.join(directory, kind, `pulse-swarm-${name}-${lane}`);
            fs.mkdirSync(folder, {recursive: true});
            fs.writeFileSync(path.join(folder, kind === 'baselines' ? 'baseline-analysis.json' : 'outcome.json'), JSON.stringify(value));
        }
        baselines.push(baseline); outcomes.push(outcome);
        jobs.push({name: `swarm / ${lane} on worker`, conclusion: 'success', steps: [
            'Prepare verified native checker without inference',
            'Scan the assigned scope and pin one reproducible PARTIAL benchmark',
            'Fresh-cache verification and same-query candidate replay',
            'Record measured proof-gap progress rather than agent completion',
            'Summarize failure phase and measured rule improvements without transcripts',
            'Retain sanitized outcome separately from agent reports',
            'Retain verified candidate patch for pull request',
        ].map(name => ({name, conclusion: 'success'}))});
    }
    const context = {repo: {owner: 'Z3Prover', repo: 'z3'}, eventName: 'workflow_dispatch',
        ref: `refs/heads/${branch}`, sha: baseSha, runId: 99};
    const run = {repository: {full_name: 'Z3Prover/z3'}, head_repository: {full_name: 'Z3Prover/z3'},
        path: '.github/workflows/pulse-swarm-workers.yml', event: 'workflow_dispatch',
        head_branch: branch, head_sha: baseSha, run_attempt: 2, status: 'completed'};
    let head = baseSha, created, nextTree;
    const github = {rest: {actions: {
        getWorkflowRun: async () => ({data: run}),
        listWorkflowRuns: async () => ({data: {workflow_runs: []}}),
        listJobsForWorkflowRunAttempt: async () => ({data: {jobs}}),
    }, repos: {getCommit: async () => ({data: {sha: head}})}, git: {
        getCommit: async args => ({data: args.commit_sha === baseSha ? {tree: {sha: git('rev-parse', `${baseSha}^{tree}`)}} :
            created || {tree: {sha: 'd'.repeat(40)}, parents: [{sha: baseSha}], message: 'another change'}}),
        getTree: async args => ({data: {tree: git('ls-tree', args.tree_sha).split('\n').map(line => {
            const [, mode, type, sha, name] = /^(\d+) (\w+) ([a-f0-9]+)\t(.+)$/.exec(line);
            return {mode, type, sha, path: name};
        })}}),
        getBlob: async args => {const bytes = execFileSync('git', ['cat-file', 'blob', args.file_sha], {cwd: source});
            return {data: {encoding: 'base64', size: bytes.length, content: bytes.toString('base64')}};},
        createTree: async args => {writes.push(['tree', args]); return {data: {sha: nextTree}};},
        getRef: async args => {assert.equal(args.ref, `heads/${branch}`); return {data: {object: {sha: head}}};},
        createCommit: async args => {writes.push(['commit', args]); created = {...args, tree: {sha: args.tree}, parents: args.parents.map(sha => ({sha}))};
            return {data: {sha: 'f'.repeat(40)}};},
        updateRef: async args => {assert.equal(args.ref, `heads/${branch}`); assert.equal(args.force, false);
            writes.push(['update', args]); head = args.sha;},
    }}};
    const prepare = async () => {
        const result = await prepareIntegration({github, context, runId: 42, attempt: 2, baseSha, directory, source});
        nextTree = result.plan?.tree_sha;
        return result;
    };
    const validationJob = {id: 777, conclusion: 'success', steps: [
        'Prepare verified native checker without inference',
        'Verify the current base and replay every selected input',
        'Fresh-cache combined verification, tests and identical-input replay',
        'Retain the combined validation receipt'].map(name => ({name, conclusion: 'success'}))};
    const receiptDirectory = path.join(root, 'output'); fs.mkdirSync(receiptDirectory);
    const rows = baselines.map(b => ({path: b.target.path, sha256: b.target.sha256, outcome: 'COMPLETED',
        expected_queries: 1, queries: [{query: 1, solver: 'unsat', verdict: 'PARTIAL', pending: 2}]}));
    const before = structuredClone(rows), after = structuredClone(rows);
    after[0].queries[0].pending = after[1].queries[0].pending = 1;
    const validate = () => {
        const plan = JSON.parse(fs.readFileSync(path.join(directory, 'integration.json')));
        for (const [filename, value] of Object.entries({'validation-preparation.json': {ready: true,
            source_sha: baseSha, control_sha: baseSha, patch_sha256: plan.patch_sha256,
            isolated: true, fresh_production_rebuild: true},
        'integration-baseline.json': before, 'integration-validation.json': after}))
            fs.writeFileSync(path.join(receiptDirectory, filename), JSON.stringify(value));
        return certify({directory, root, source});
    };
    const publish = () => publishIntegration({github, context, directory, receiptDirectory,
        jobs: [validationJob], validationJobId: 777});
    return {source, directory, root, github, context, run, baseSha, corpusSha, baselines, outcomes, jobs,
        before, after, prepare, validate, publish, writes, validationJob,
        advance: value => {head = value;}};
}

test('assembles exact eligible patches, certifies combined replay and updates only the feature once', async t => {
    const f = fixture(t), result = await f.prepare();
    assert.equal(result.status, 'planned'); assert.equal(result.plan.changes.length, 2);
    assert.equal(result.plan.corpus_sha, f.corpusSha);
    assert.equal(f.validate().improved_queries, 2);
    assert.equal(await f.publish(), 'f'.repeat(40));
    assert.equal(await f.publish(), 'f'.repeat(40));
    assert.equal(f.writes.filter(([kind]) => kind === 'update').length, 1);
    const commit = f.writes.find(([kind]) => kind === 'commit')[1];
    assert.deepEqual(commit.parents, [f.baseSha]);
    assert.match(commit.message, /Co-authored-by: Copilot/);
    const tree = f.writes.find(([kind]) => kind === 'tree')[1];
    assert.deepEqual(tree.tree.map(v => v.path), ['fstar/Example1.fst', 'fstar/Example2.fst']);
    assert.ok(tree.tree.every(v => v.content.endsWith('let repair = 1\n')));
});

test('a single flattened download retains exact candidate identity and all replay targets', async t => {
    const f = fixture(t, {singleCandidate: true});
    const root = path.join(f.directory, 'candidates'), folder = path.join(root, 'pulse-swarm-candidate-fstar-1');
    fs.renameSync(path.join(folder, 'change.patch'), path.join(root, 'change.patch'));
    fs.rmdirSync(folder);
    const {plan} = await f.prepare();
    assert.deepEqual(plan.changes.map(c => c.patch_sha256), [f.outcomes[0].patch_sha256]);
    assert.equal(plan.targets.length, 4);
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'Example1.fst'), 'utf8'),
        'module Example1\nlet repair = 1\n');
});

test('flattened downloads reject ambiguous candidates, extra files and digest drift', async t => {
    for (const variant of ['ambiguous', 'extra', 'digest']) await t.test(variant, async t => {
        const f = fixture(t, {singleCandidate: variant !== 'ambiguous'});
        const root = path.join(f.directory, 'candidates');
        const folder = path.join(root, 'pulse-swarm-candidate-fstar-1');
        fs.renameSync(path.join(folder, 'change.patch'), path.join(root, 'change.patch'));
        fs.rmdirSync(folder);
        if (variant === 'extra') fs.writeFileSync(path.join(root, 'extra.txt'), 'unexpected');
        if (variant === 'digest') fs.appendFileSync(path.join(root, 'change.patch'), '\n');
        await assert.rejects(f.prepare);
        assert.equal(execFileSync('git', ['status', '--porcelain'], {cwd: f.source, encoding: 'utf8'}).trim(), '');
        assert.equal(f.writes.length, 0);
    });
});

test('integration rejects source drift, other rounds, changed digests and missing official verification', async t => {
    for (const variant of ['drift', 'active', 'digest', 'verification', 'provenance', 'corpus']) await t.test(variant, async t => {
        const f = fixture(t);
        if (variant === 'drift') f.advance('e'.repeat(40));
        if (variant === 'active') f.github.rest.actions.listWorkflowRuns = async () => ({data: {workflow_runs: [{id: 123}]}});
        if (variant === 'digest') fs.appendFileSync(path.join(f.directory, 'candidates/pulse-swarm-candidate-fstar-1/change.patch'), '\n');
        if (variant === 'verification') f.jobs[0].steps[0].conclusion = 'failure';
        if (variant === 'provenance') f.run.head_repository.full_name = 'untrusted/fork';
        if (variant === 'corpus') fs.writeFileSync(path.join(f.directory, 'plan.json'), JSON.stringify({
            source_sha: f.baseSha, corpus_repository: 'untrusted/fork', corpus_sha: f.corpusSha}));
        await assert.rejects(f.prepare);
        assert.equal(f.writes.length, 0);
    });

});

test('excluded lanes with failed reproduction do not block validated candidates or lose retained replay targets', async t => {
    for (const hasTarget of [true, false]) await t.test(`target=${hasTarget}`, async t => {
        const f = fixture(t);
        f.jobs[2].conclusion = 'failure';
        f.jobs[2].steps[1].conclusion = 'failure';
        if (!hasTarget) {
            const baseline = {...f.baselines[2], target: null};
            fs.writeFileSync(path.join(f.directory, 'baselines', 'pulse-swarm-accepted-fstar-3',
                'baseline-analysis.json'), JSON.stringify(baseline));
        }
        const {plan} = await f.prepare();
        assert.deepEqual(plan.changes.map(c => c.lane), ['fstar-1', 'fstar-2']);
        assert.deepEqual(plan.targets.map(target => target.path),
            f.baselines.filter((b, i) => hasTarget || i !== 2).map(b => b.target.path));
        assert.equal(f.writes.length, 0);
    });
});

test('candidate reproduction and every lane baseline verification remain mandatory', async t => {
    for (const [lane, step] of [[0, 1], [2, 0]]) await t.test(`lane=${lane + 1}, step=${step}`, async t => {
        const f = fixture(t);
        f.jobs[lane].steps[step].conclusion = 'failure';
        await assert.rejects(f.prepare, /Missing official baseline verification or reproduction/);
        assert.equal(f.writes.length, 0);
        assert.equal(execFileSync('git', ['status', '--porcelain'], {cwd: f.source, encoding: 'utf8'}).trim(), '');
    });
});

test('identical production edits are applied once while all independently validated native tests are retained', async t => {
    const f = fixture(t, {sharedProduction: true, sharedTests: true}), {plan} = await f.prepare();
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'Example1.fst'), 'utf8'),
        'module Example1\nlet repair = 1\n');
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'tools', 'test_native_bridge.ml'), 'utf8'),
        'let first = 0\nlet lane_1 = 1\nlet lane_2 = 1\nlet second = 0\n');
    assert.deepEqual(plan.changes.map(c => c.patch_sha256), f.outcomes.slice(0, 2).map(o => o.patch_sha256));
    assert.equal(f.validate().improved_queries, 2);
    assert.equal(await f.publish(), 'f'.repeat(40));
});

test('real production, native test and deletion conflicts fail before changing the checkout', async t => {
    for (const options of [{sharedProduction: true, conflictingProduction: true},
        {sharedTests: 'conflict'}, {sharedTests: 'overlap'}, {newModule: 'conflict'},
        {sharedProduction: true, deleteFirst: true}]) await t.test(JSON.stringify(options), async t => {
        const f = fixture(t, options);
        await assert.rejects(f.prepare, /(?:Conflicting|Overlapping) candidate/);
        assert.equal(execFileSync('git', ['status', '--porcelain'], {cwd: f.source, encoding: 'utf8'}).trim(), '');
        assert.equal(f.writes.length, 0);
    });
});

test('identical new regular modules are retained once without losing candidate provenance', async t => {
    const f = fixture(t, {newModule: 'shared'}), {plan} = await f.prepare();
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'Added.fst'), 'utf8'), 'module Added\n');
    assert.deepEqual(plan.changes.map(c => c.patch_sha256), f.outcomes.slice(0, 2).map(o => o.patch_sha256));
    assert.equal(f.validate().improved_queries, 2);
});

test('candidate text without a final newline remains byte-exact', async t => {
    const f = fixture(t, {noFinalNewline: true}); await f.prepare();
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'Example1.fst'), 'utf8'),
        'module Example1\nlet repair = 1');
    assert.equal(f.validate().improved_queries, 2);
});

test('combined replays preserve every query and every separately validated improvement', async t => {
    const f = fixture(t), {plan} = await f.prepare();
    for (const mutate of [rows => rows.pop(), rows => {rows[0].queries[0].solver = 'unknown';},
        rows => {rows[0].queries[0].verdict = 'REJECT';}, rows => {rows[0].queries[0].pending = 2;},
        rows => {rows[2].queries[0].pending = 3;}, rows => {rows[0].sha256 = 'f'.repeat(64);},
        rows => {rows[0].outcome = 'TIMEOUT';}]) {
        const rows = structuredClone(f.after); mutate(rows);
        assert.throws(() => checkReplays(plan, f.before, rows));
    }
    assert.equal(checkReplays(plan, f.before, f.after).improved_queries, 2);
});

test('combined certification measures reductions against its own baseline without losing ACCEPT claims', () => {
    const target = {path: 'fstar/benchmarks/fstar-build/example.smt2', sha256: 'a'.repeat(64), expected_queries: 1};
    const expected = {...target, query: 1, before_pending: 4, after_pending: 3};
    const plan = {targets: [target], changes: [{queries: [expected]}]};
    const rows = pending => [{...target, outcome: 'COMPLETED', queries: [{
        query: 1, solver: 'unsat', verdict: pending === 0 ? 'ACCEPT' : 'PARTIAL', pending}]}];
    assert.equal(checkReplays(plan, rows(5), rows(4)).improved_queries, 1);
    assert.equal(checkReplays(plan, rows(3), rows(2)).improved_queries, 1);
    expected.after_pending = 2;
    assert.throws(() => checkReplays(plan, rows(3), rows(2)), /lost an individually validated improvement/);
    expected.before_pending = 1;
    expected.after_pending = 0;
    assert.throws(() => checkReplays(plan, rows(3), rows(2)), /lost an individually validated improvement/);
    assert.equal(checkReplays(plan, rows(3), rows(0)).improved_queries, 1);
});

test('failed combined gates, changed receipts, moved heads and non-fast-forward races never integrate', async t => {
    for (const variant of ['job', 'receipt', 'head', 'race', 'isolation']) await t.test(variant, async t => {
        const f = fixture(t); await f.prepare(); f.validate();
        if (variant === 'job') f.validationJob.steps[1].conclusion = 'failure';
        if (variant === 'receipt') fs.appendFileSync(path.join(f.directory, 'integration.patch'), '\n');
        if (variant === 'head') f.advance('e'.repeat(40));
        if (variant === 'race') f.github.rest.git.updateRef = async () => {f.advance('e'.repeat(40)); throw new Error('non-fast-forward');};
        if (variant === 'isolation') {
            const name = path.join(f.root, 'output', 'integration-receipt.json');
            fs.writeFileSync(name, JSON.stringify({...JSON.parse(fs.readFileSync(name)), isolated: false}));
        }
        await assert.rejects(f.publish);
        assert.equal(f.writes.filter(([kind]) => kind === 'update').length, 0);
    });
});

test('an acknowledged feature update is reconciled after an ambiguous API error without a second write', async t => {
    const f = fixture(t); await f.prepare(); f.validate();
    const update = f.github.rest.git.updateRef;
    f.github.rest.git.updateRef = async args => {await update(args); throw new Error('connection lost after update');};
    assert.equal(await f.publish(), 'f'.repeat(40));
    assert.equal(f.writes.filter(([kind]) => kind === 'update').length, 1);
});

test('validation CLI initializes, applies the exact hosted patch and certifies the actual working tree', async t => {
    const f = fixture(t, {newModule: true}); await f.prepare();
    const integration = path.join(f.root, 'integration');
    fs.mkdirSync(integration);
    for (const name of ['integration.json', 'integration.patch'])
        fs.copyFileSync(path.join(f.directory, name), path.join(integration, name));
    const patch = fs.readFileSync(path.join(integration, 'integration.patch'));
    execFileSync('git', ['apply', '--reverse', '--index', '-'], {cwd: f.source, input: patch});
    const script = path.join(__dirname, 'pulse-swarm-integrate.cjs');
    const env = {...process.env, SWARM_ROOT: f.root, SWARM_SOURCE: f.source, RUNNER_NAME: 'isolated-test'};
    const cli = command => execFileSync(process.execPath, [script, command], {env, encoding: 'utf8'});
    cli('init');
    const task = JSON.parse(fs.readFileSync(path.join(f.root, 'task.json')));
    assert.equal(task.source_sha, f.baseSha);
    assert.equal(task.corpus_sha, f.corpusSha);
    assert.equal(task.build_jobs <= 24, true);
    cli('apply');
    assert.equal(fs.readFileSync(path.join(f.source, 'fstar', 'Added.fst'), 'utf8'), 'module Added\n');
    assert.deepEqual(fs.readFileSync(path.join(f.root, 'output', 'change.patch')), patch);
    f.validate();
    cli('certify');
    assert.equal(JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'integration-receipt.json'))).validation_passed, true);
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example1.fst'), 'let unverified = 2\n');
    assert.throws(() => cli('certify'), /Combined verified source or preparation receipt changed/);
});
