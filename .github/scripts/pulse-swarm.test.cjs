const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {execFileSync, spawnSync} = require('node:child_process');
const {selectReport, workerMatrix, prepare} = require('./pulse-swarm.cjs');
const {initialize, finalize, prepareChecker, trustedGitEnvironment} = require('./pulse-swarm-worker.cjs');
const {laneJob, selectRounds, jobActivity} = require('../swarm/site/app.js');
const {checkReadiness} = require('./pulse-swarm-preflight.cjs');

function readinessExecutor(overrides = {}) {
    return (file, args) => {
        if (file in overrides) return overrides[file];
        if (file === 'whoami.exe') return {status: 0, stdout: '"worker","S-1-5-21-1-2-3-1001"'};
        if (file.endsWith('vswhere.exe')) return {status: 0, stdout: 'C:\\VS'};
        if (file === 'where.exe') return {status: 1};
        if (file === 'python.exe') return {status: 0, stdout: 'Python 3.14.0'};
        if (file.endsWith('fstar.exe')) return {status: 0, stdout: 'F* 2026.10.25'};
        return {status: 0, stdout: 'available'};
    };
}

test('build readiness rejects LocalSystem before attempting WSL or inference', () => {
    const calls = [];
    const result = checkReadiness({execute: (file, args) => {
        calls.push(file);
        return {status: 0, stdout: '"NT AUTHORITY\\SYSTEM","S-1-5-18"'};
    }});
    assert.equal(result.ready, false);
    assert.match(result.checks[0].detail, /WSL cannot run as LocalSystem/);
    assert.deepEqual(calls, ['whoami.exe']);
});

test('build readiness recovers bundled Visual Studio CMake and Ninja without host installation', () => {
    const result = checkReadiness({execute: readinessExecutor(), exists: () => true, env: {}});
    assert.equal(result.ready, true);
    assert.deepEqual(result.paths, [
        'C:\\Program Files (x86)\\Microsoft Visual Studio\\Installer',
        'C:\\VS\\Common7\\IDE\\CommonExtensions\\Microsoft\\CMake\\CMake\\bin',
        'C:\\VS\\Common7\\IDE\\CommonExtensions\\Microsoft\\CMake\\Ninja']);
});

test('successful identity discovery cannot mask a WSL execution failure', () => {
    const result = checkReadiness({execute: readinessExecutor({'wsl.exe': {
        status: 4294967295, stderr: 'W\0S\0L\0_\0E\0_\0L\0O\0C\0A\0L\0_\0S\0Y\0S\0T\0E\0M\0'}}),
        exists: () => true, env: {}});
    assert.equal(result.ready, false);
    assert.equal(result.checks.find(check => check.name === 'WSL OCaml build tools').ok, false);
});

test('build readiness rejects unavailable Python and the wrong F* version', () => {
    const result = checkReadiness({execute: readinessExecutor({
        'python.exe': {status: null, error: {message: 'not found'}},
        'C:\\fstar\\fstar\\bin\\fstar.exe': {status: 0, stdout: 'F* 2025.01.01'}}),
        exists: () => true, env: {}});
    assert.equal(result.ready, false);
    assert.deepEqual(result.checks.filter(check => !check.ok).map(check => check.name), ['Python', 'F* 2026.10.25']);
});

test('dashboard identifies worker lanes inside reusable workflow job names', () => {
    const direct = {name: 'qfbv on worker-one'};
    const nested = {name: 'swarm / qfff on worker-two'};
    const jobs = [{name: 'swarm / resolve'}, direct, nested];
    assert.equal(laneJob(jobs, {id: 'qfbv'}), direct);
    assert.equal(laneJob(jobs, {id: 'qfff'}), nested);
    assert.equal(laneJob(jobs, {id: 'general'}), undefined);
});

test('dashboard shows the failed preflight rather than a newer skipped registration run', () => {
    const registration = {id: 3, event: 'push', status: 'completed', conclusion: 'skipped'};
    const preflight = {id: 2, event: 'workflow_dispatch', status: 'completed', conclusion: 'failure'};
    const work = {id: 1, event: 'workflow_dispatch', status: 'completed', conclusion: 'success'};
    const selection = selectRounds([registration, preflight, work]);
    assert.equal(selection.current, preflight);
    assert.equal(selection.previous, work);
    assert.deepEqual(selection.runs, [preflight, work]);
    assert.equal(jobActivity({status: 'completed', steps: [
        {name: 'Verify actual Windows and WSL build prerequisites without inference', conclusion: 'failure'},
        {name: 'Clean temporary files', conclusion: 'success'},
    ]}), 'Failed at: Verify actual Windows and WSL build prerequisites without inference');
});

const sha = 'a'.repeat(40);
const started = '2026-12-01T10:00:00Z';
const run = {id: 42, run_attempt: 2, run_started_at: started};
const artifact = {id: 7, name: 'pulse-checker-report-42-2', created_at: started, size_in_bytes: 100, expired: false};

test('evidence binds the exact producer attempt and rejects expired, oversized and ambiguous reports', () => {
    assert.equal(selectReport(run, [artifact], 'regressions').id, 7);
    for (const change of [{name: 'pulse-checker-report-42-1'}, {expired: true},
        {size_in_bytes: 101 * 1024 * 1024}, {created_at: '2026-12-01T09:00:00Z'}])
        assert.equal(selectReport(run, [{...artifact, ...change}], 'regressions'), undefined);
    assert.throws(() => selectReport(run, [artifact, {...artifact, id: 8}], 'regressions'), /Ambiguous/);
});

test('partial previous rounds retain each lane independently; stale plans never start agents', async () => {
    const config = {execution_repository: 'owner/workers', source_repository: 'Z3Prover/z3',
        credits_per_worker: 30, lanes: [{id: 'qfbv'}, {id: 'qfff'}]};
    const task = {source_sha: sha, source_repository: config.source_repository,
        corpus_sha: sha, corpus_repository: 'Z3Prover/z3test',
        created_at: new Date().toISOString(), credits: 30, evidence: []};
    const actions = {listWorkflowRuns: async () => ({data: {workflow_runs: [{id: 3}, {id: 2}]}}),
        listWorkflowRunArtifacts: 'artifacts'};
    const github = {rest: {actions}, paginate: async (_, {run_id}) => [
        {id: run_id * 10, name: `pulse-swarm-result-${run_id === 3 ? 'qfbv' : 'qfff'}`, expired: false},
    ]};
    const args = {github, config, task, context: {repo: {owner: 'owner', repo: 'workers'}, runId: 4},
        core: {setOutput() {}}};
    const matrix = await workerMatrix(args);
    assert.deepEqual(matrix.include.map(l => [l.previous_run, l.previous_artifact]), [[3, 30], [2, 20]]);
    await assert.rejects(workerMatrix({...args, task: {...task,
        created_at: new Date(Date.now() - 3 * 3600000).toISOString()}}), /stale/);
});

test('expired reports fall back to a pinned public corpus without accessing any private repository', async t => {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-plan-test-'));
    t.after(() => fs.rmSync(directory, {recursive: true, force: true}));
    const config = {repository: 'Z3Prover/z3', source_repository: 'Z3Prover/z3', source_ref: 'feature'};
    const requests = [];
    const getCommit = async args => { requests.push(args); return {data: {sha}}; };
    const listWorkflowRuns = async args => { requests.push(args); return {data: {workflow_runs: []}}; };
    const github = {rest: {repos: {getCommit}, actions: {listWorkflowRuns}}};
    const core = {summary: {addHeading() {return this;}, addRaw() {return this;}, async write() {}}};
    const task = await prepare({github, config, context: {repo: {owner: 'Z3Prover', repo: 'z3'}}, core, directory});
    assert.equal(task.corpus_repository, 'Z3Prover/z3test');
    assert.equal(task.corpus_sha, sha);
    assert.deepEqual(task.evidence, []);
    assert.ok(requests.every(r => r.owner === 'Z3Prover' && ['z3', 'z3test'].includes(r.repo)));
});

function fixture(t) {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-test-'));
    t.after(() => fs.rmSync(root, {recursive: true, force: true}));
    const source = path.join(root, 'source');
    fs.mkdirSync(path.join(source, 'fstar'), {recursive: true});
    fs.writeFileSync(path.join(source, 'fstar', 'Example.fst'), 'module Example\n');
    const git = (...args) => execFileSync('git', args, {cwd: source, encoding: 'utf8'}).trim();
    git('init', '--quiet');
    git('add', '.');
    git('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'baseline');
    const base = git('rev-parse', 'HEAD');
    const plan = {source_sha: base, corpus_sha: sha,
        evidence: [{repository: 'Z3Prover/z3', run_id: 42, attempt: 2, artifact_id: 7}]};
    const args = {root, source, plan, lane: 'qfbv', runner: 'worker', focus: 'bit vectors',
        promptFile: path.join(__dirname, '..', 'swarm', 'task.md')};
    initialize(args);
    return {...args, git};
}

test('exports new and modified F* sources against the pinned base, without claiming verification', t => {
    const f = fixture(t);
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let x = 1\n');
    fs.writeFileSync(path.join(f.source, 'fstar', 'New.fst'), 'module New\n');
    const result = finalize({...f, outcome: 'failure'});
    assert.equal(result.status, 'candidate');
    assert.equal(result.agent_outcome, 'failure');
    assert.match(fs.readFileSync(path.join(f.root, 'output', 'change.patch'), 'utf8'), /New\.fst/);
    assert.match(fs.readFileSync(path.join(f.root, 'output', 'report.md'), 'utf8'), /Incomplete/);
});

test('worker initialization handles a pinned checkout retained from the former service account', t => {
    const f = fixture(t);
    fs.writeFileSync(path.join(f.root, 'plan.json'), JSON.stringify(f.plan));
    const env = {...process.env, GIT_TEST_ASSUME_DIFFERENT_OWNER: '1', GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_COUNT: '0',
        GIT_CONFIG_GLOBAL: path.join(f.root, 'isolated.gitconfig'), LC_ALL: 'C',
        SWARM_ROOT: f.root, SWARM_SOURCE: f.source, SWARM_LANE: f.lane,
        SWARM_PROMPT: f.promptFile, SWARM_FOCUS: f.focus, RUNNER_NAME: f.runner};
    const raw = spawnSync('git', ['rev-parse', 'HEAD'], {cwd: f.source, env, encoding: 'utf8'});
    assert.notEqual(raw.status, 0);
    assert.match(raw.stderr, /dubious ownership/);
    const initialized = spawnSync(process.execPath, [path.join(__dirname, 'pulse-swarm-worker.cjs'), 'init'],
        {env, encoding: 'utf8'});
    assert.equal(initialized.status, 0, initialized.stderr);
    assert.equal(JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8')).source_sha, f.plan.source_sha);
});

test('agent Git trust is limited to its checkout and preserves inherited command configuration', t => {
    const f = fixture(t);
    const other = fixture(t);
    const env = trustedGitEnvironment(f.source, {...process.env,
        GIT_TEST_ASSUME_DIFFERENT_OWNER: '1', GIT_CONFIG_NOSYSTEM: '1',
        GIT_CONFIG_GLOBAL: path.join(f.root, 'isolated.gitconfig'), LC_ALL: 'C',
        GIT_CONFIG_COUNT: '1', GIT_CONFIG_KEY_0: 'test.existing', GIT_CONFIG_VALUE_0: 'retained'});
    const git = (cwd, args) => spawnSync('git', args, {cwd, env, encoding: 'utf8'});
    assert.equal(git(f.source, ['rev-parse', 'HEAD']).status, 0);
    assert.equal(git(f.source, ['config', '--get', 'test.existing']).stdout.trim(), 'retained');
    const foreign = git(other.source, ['rev-parse', 'HEAD']);
    assert.notEqual(foreign.status, 0);
    assert.match(foreign.stderr, /dubious ownership/);
    assert.equal(fs.existsSync(env.GIT_CONFIG_GLOBAL), false);
});

function preparationFixture(t) {
    const f = fixture(t);
    const task = JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8'));
    task.fstar_executable = path.join(f.root, 'fstar.exe');
    fs.writeFileSync(path.join(f.root, 'task.json'), JSON.stringify(task));
    fs.mkdirSync(path.join(f.root, 'readiness'));
    fs.writeFileSync(path.join(f.root, 'readiness', 'readiness.json'), JSON.stringify({
        ready: true, visual_studio: 'C:\\VS', fstar: task.fstar_executable}));
    return {...f, task};
}

function preparationExecutor(f, calls, {buildStatus = 0,
    verdict = 'unsat\n; proof-check ACCEPT\n; proof-stats solve_ms=1 marshal_ms=1 check_ms=1\n'} = {}) {
    return (file, args, options) => {
        calls.push({file, args, options});
        if (file === 'wsl.exe' && args[1] === 'wslpath')
            return {status: 0, stdout: '/mnt/c/prepared checker\n'};
        if (file === 'pwsh') {
            if (buildStatus === 0) {
                const native = path.join(f.task.build_directory, 'native');
                fs.mkdirSync(native);
                fs.writeFileSync(path.join(native, 'checker'), 'fixture native checker');
            }
            return {status: buildStatus};
        }
        assert.deepEqual(args, ['--exec', '/mnt/c/prepared checker/native/checker', '--interactive', '--diagnostics']);
        assert.match(options.input, /\(assert \(not x\)\)\n\(check-sat\)/);
        return {status: 0, stdout: verdict, stderr: ''};
    };
}

test('preparation supplies an isolated verified baseline without forwarding inference credentials', t => {
    const f = preparationFixture(t);
    const calls = [];
    const prepared = prepareChecker({...f, execute: preparationExecutor(f, calls),
        env: {GH_TOKEN: 'not-forwarded', GITHUB_TOKEN: 'not-forwarded', COPILOT_GITHUB_TOKEN: 'not-forwarded'}});
    assert.equal(prepared.ready, true);
    assert.equal(prepared.source_sha, f.plan.source_sha);
    assert.equal(prepared.arguments.ExtractDir, path.join(f.task.build_directory, 'extract'));
    assert.equal(prepared.arguments.BuildJobs, f.task.build_jobs);
    assert.ok(!prepared.arguments.CacheDir.startsWith(f.source + path.sep));
    for (const {options} of calls) {
        for (const name of ['GH_TOKEN', 'GITHUB_TOKEN', 'COPILOT_GITHUB_TOKEN']) assert.equal(options.env[name], undefined);
        assert.equal(options.env.CMAKE_GENERATOR, 'Ninja');
    }
    assert.equal(JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8')).prepared_checker.ready, true);
    assert.equal(f.git('status', '--porcelain'), '');
});

for (const [failure, options] of [['native build', {buildStatus: 1}],
    ['PARTIAL smoke verdict', {verdict: 'unsat\n; proof-check PARTIAL 1\n'}]]) {
    test(`failed ${failure} blocks actual worker inference and retains the blocker`, t => {
        const f = preparationFixture(t);
        const calls = [];
        assert.throws(() => prepareChecker({...f, execute: preparationExecutor(f, calls, options)}),
            /Native build preparation failed|obligation-free interactive smoke test/);
        const prepared = JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'preparation.json'), 'utf8'));
        assert.equal(prepared.ready, false);
        assert.match(fs.readFileSync(path.join(f.root, 'output', 'report.md'), 'utf8'), /BLOCKED before inference/);
        if (options.buildStatus) assert.equal(calls.length, 2);
        const result = spawnSync(process.execPath, [path.join(__dirname, 'pulse-swarm-worker.cjs'), 'run'],
            {encoding: 'utf8', env: {...process.env, SWARM_ROOT: f.root, SWARM_SOURCE: f.source,
                SWARM_CLI: 'must-not-start'}});
        assert.notEqual(result.status, 0);
        assert.match(result.stderr, /preparation did not pass; no inference started/);
        assert.equal(fs.existsSync(path.join(f.root, 'output', 'agent.log')), false);
    });
}

test('preparation rejects a stale source pin before invoking any build tool', t => {
    const f = preparationFixture(t);
    fs.writeFileSync(path.join(f.root, 'task.json'), JSON.stringify({...f.task, source_sha: sha}));
    assert.throws(() => prepareChecker({...f, execute: () => assert.fail('Unexpected tool execution')}),
        /clean pinned source/);
});

test('four F* benchmark shards cover the pinned inputs exactly once with original blob hashes', t => {
    const f = fixture(t);
    const corpus = path.join(f.source, 'fstar', 'benchmarks', 'fstar-build');
    fs.mkdirSync(corpus, {recursive: true});
    for (let i = 0; i < 9; ++i) fs.writeFileSync(path.join(corpus, `${i}.smt2`), `(assert (= ${i} ${i}))\n`);
    f.git('add', '.');
    f.git('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'corpus');
    const plan = {...f.plan, source_sha: f.git('rev-parse', 'HEAD')};
    const selections = Array.from({length: 4}, (_, i) => {
        const task = initialize({...f, plan, lane: `fstar-${i + 1}`});
        const selection = JSON.parse(fs.readFileSync(task.benchmark_selection, 'utf8'));
        assert.equal(selection.source_sha, plan.source_sha);
        assert.equal(selection.shard, i);
        assert.equal(task.benchmark_input_count, selection.inputs.length);
        return selection.inputs;
    });
    assert.deepEqual(selections.map(inputs => inputs.length), [3, 2, 2, 2]);
    const inputs = selections.flat();
    assert.equal(new Set(inputs.map(input => input.git_path)).size, 9);
    for (const input of inputs) assert.equal(input.git_blob, f.git('rev-parse', `HEAD:${input.git_path}`));
    assert.throws(() => initialize({...f, plan, lane: 'fstar-5'}), /Invalid worker lane/);
});

test('out-of-scope edits are retained as a rejected handoff, never exported as patches', t => {
    const f = fixture(t);
    fs.writeFileSync(path.join(f.source, 'unsafe.yml'), 'unapproved workflow\n');
    assert.throws(() => finalize({...f, outcome: 'success'}), /Out-of-scope/);
    const output = path.join(f.root, 'output');
    assert.equal(JSON.parse(fs.readFileSync(path.join(output, 'handoff.json'))).status, 'rejected');
    assert.equal(fs.existsSync(path.join(output, 'change.patch')), false);
});

test('workers cannot export edits to the immutable benchmark input corpus', t => {
    const f = fixture(t);
    const corpus = path.join(f.source, 'fstar', 'benchmarks', 'fstar-build');
    fs.mkdirSync(corpus, {recursive: true});
    fs.writeFileSync(path.join(corpus, 'case.smt2'), '(assert false)\n');
    assert.throws(() => finalize({...f, outcome: 'success'}), /Out-of-scope/);
    assert.equal(fs.existsSync(path.join(f.root, 'output', 'change.patch')), false);
});

test('an unchanged source/evidence round preserves a candidate without calling an agent', t => {
    const f = fixture(t);
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let x = 1\n');
    finalize({...f, outcome: 'success'});
    fs.renameSync(path.join(f.root, 'output'), path.join(f.root, 'previous'));
    const next = initialize(f);
    assert.equal(next.waiting_for_integration, true);
    assert.equal(finalize({...f, outcome: 'success'}).status, 'awaiting-integration');
    const changed = initialize({...f, plan: {...f.plan, evidence: [{...f.plan.evidence[0], attempt: 3}]}});
    assert.equal(changed.waiting_for_integration, false);
});
