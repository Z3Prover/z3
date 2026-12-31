const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {execFileSync, spawnSync} = require('node:child_process');
const {selectReport, workerMatrix, prepare, acceptedArchive} = require('./pulse-swarm.cjs');
const {initialize, finalize, prepareChecker, trustedGitEnvironment, compareReplays, recordProgress, wslWorkspace, run: runWorker} = require('./pulse-swarm-worker.cjs');
const {laneJob, selectRounds, jobActivity} = require('../swarm/site/app.js');
const {checkReadiness} = require('./pulse-swarm-preflight.cjs');

function readinessExecutor(overrides = {}) {
    return (file, args) => {
        if (file in overrides) return overrides[file];
        if (file === 'whoami.exe') return {status: 0, stdout: '"worker","S-1-5-21-1-2-3-1001"'};
        assert.equal(file, 'wsl.exe');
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

test('build readiness requires only WSL tools, not Windows C++ or Fstar installations', () => {
    const calls = [];
    const execute = readinessExecutor();
    const result = checkReadiness({execute: (file, args) => {
        calls.push({file, args});
        return execute(file, args);
    }});
    assert.equal(result.ready, true);
    assert.equal(result.build_platform, 'wsl');
    assert.deepEqual(calls.map(call => call.file), ['whoami.exe', 'wsl.exe']);
    assert.match(calls[1].args.at(-1), /cmake python3 curl tar sha256sum git/);
    assert.match(calls[1].args.at(-1), /command -v ninja \|\| command -v make/);
});

test('successful identity discovery cannot mask a WSL execution failure', () => {
    const result = checkReadiness({execute: readinessExecutor({'wsl.exe': {
        status: 4294967295, stderr: 'W\0S\0L\0_\0E\0_\0L\0O\0C\0A\0L\0_\0S\0Y\0S\0T\0E\0M\0'}}),
        exists: () => true, env: {}});
    assert.equal(result.ready, false);
    assert.equal(result.checks.find(check => check.name === 'WSL OCaml build tools').ok, false);
});

test('build readiness blocks when Linux prerequisites fail', () => {
    const result = checkReadiness({execute: readinessExecutor({
        'wsl.exe': {status: 1, stderr: 'ninja not found'}})});
    assert.equal(result.ready, false);
    assert.deepEqual(result.checks.filter(check => !check.ok).map(check => check.name), ['WSL OCaml build tools']);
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

test('preparation-only plans pin the dispatch revision without evidence or handoff history', async t => {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-prepare-test-'));
    t.after(() => fs.rmSync(directory, {recursive: true, force: true}));
    const pinned = 'b'.repeat(40), requests = [];
    const config = {repository: 'Z3Prover/z3', execution_repository: 'Z3Prover/z3',
        source_repository: 'Z3Prover/z3', source_ref: 'mutable-branch', credits_per_worker: 30,
        lanes: [1, 2, 3, 4].map(i => ({id: `fstar-${i}`}))};
    const github = {rest: {repos: {getCommit: async args => {
        requests.push(args);
        return {data: {sha: args.repo === 'z3' ? pinned : sha}};
    }}, actions: {listWorkflowRuns: () => assert.fail('Preparation must not query history')}}};
    const context = {repo: {owner: 'Z3Prover', repo: 'z3'}, sha: pinned};
    const core = {setOutput() {}, summary: {
        addHeading() {return this;}, addRaw() {return this;}, async write() {},
    }};
    const args = {github, context, core, config, directory, mode: 'prepare'};
    const task = await prepare(args);
    const matrix = await workerMatrix({...args, task});
    assert.deepEqual(requests.map(r => [r.repo, r.ref]), [['z3', pinned], ['z3test', 'master']]);
    assert.equal(task.credits, 0);
    assert.deepEqual(task.evidence, []);
    assert.equal(matrix.include.length, 4);
    assert.ok(matrix.include.every(lane => !lane.previous_run && !lane.previous_artifact));
    await assert.rejects(prepare({...args, context: {...context, sha: 'feature'}}), /pinned dispatch revision/);
    await assert.rejects(workerMatrix({...args, task: {...task, credits: 30}}), /Invalid or stale/);
});

test('work control rejects missing approvals and dispatch drift before any checkout or worker', async () => {
    const workflow = fs.readFileSync(path.join(__dirname, '..', 'workflows', 'pulse-swarm-execute.yml'), 'utf8');
    const section = workflow.split('- name: Resolve trusted upstream control revision')[1]
        .split('- name: Checkout trusted control code')[0];
    const script = section.split('script: |')[1].trim().split(/\r?\n/)
        .map(line => line.trimStart()).join('\n');
    const AsyncFunction = Object.getPrototypeOf(async () => {}).constructor;
    const resolve = new AsyncFunction('github', 'context', 'core', 'process', script);
    const control = 'c'.repeat(40), source = 'b'.repeat(40);
    const context = {eventName: 'workflow_dispatch',
        ref: 'refs/heads/feat/fstar-independent-proof-checker', sha: control};
    const env = {MODE: 'work', EXPECTED_SOURCE_SHA: source, EXPECTED_CONTROL_SHA: control};
    const requests = [], outputs = {};
    const github = {rest: {repos: {getCommit: async args => {
        requests.push(args.ref);
        return {data: {sha: args.ref === control ? control : sha}};
    }}}};
    const core = {setOutput(name, value) {outputs[name] = value;}};
    await resolve(github, context, core, {env});
    assert.deepEqual(requests, [control]);
    assert.equal(outputs.sha, control);
    await resolve(github, context, core, {env: {MODE: 'prepare'}});
    assert.equal(outputs.sha, control);
    for (const change of [
        {env: {MODE: ''}},
        {env: {...env, EXPECTED_SOURCE_SHA: ''}},
        {env: {...env, EXPECTED_SOURCE_SHA: 'mutable-branch'}},
        {env: {...env, EXPECTED_CONTROL_SHA: ''}},
        {context: {...context, sha}},
        {context: {...context, eventName: 'schedule'}},
        {context: {...context, ref: 'refs/heads/master'}},
    ]) {
        const blocked = {rest: {repos: {getCommit() {assert.fail('Unapproved execution queried control code');}}}};
        await assert.rejects(resolve(blocked, change.context || context, core,
            {env: change.env || env}), /requires/);
    }
    await assert.rejects(resolve({rest: {repos: {getCommit: async () => ({data: {sha}})}}},
        context, core, {env}), /does not match the dispatch/);
});

test('work planning uses only the approved source SHA even when the branch has advanced', async t => {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-pinned-work-test-'));
    t.after(() => fs.rmSync(directory, {recursive: true, force: true}));
    const pinned = 'b'.repeat(40), requests = [];
    const config = {repository: 'Z3Prover/z3', source_repository: 'Z3Prover/z3',
        source_ref: 'mutable-branch', credits_per_worker: 30};
    const github = {rest: {repos: {getCommit: async args => {
        requests.push(args.ref);
        return {data: {sha: args.repo === 'z3' && args.ref === pinned ? pinned : sha}};
    }}, actions: {listWorkflowRuns: async () => ({data: {workflow_runs: []}})}}};
    const core = {summary: {addHeading() {return this;}, addRaw() {return this;}, async write() {}}};
    const args = {github, core, config, directory, sourceSha: pinned,
        context: {repo: {owner: 'Z3Prover', repo: 'z3'}, sha}};
    const task = await prepare(args);
    assert.deepEqual(requests, [pinned, 'master']);
    assert.equal(task.source_ref, pinned);
    assert.equal(task.source_sha, pinned);
    assert.equal(task.credits, 30);
    for (const sourceSha of ['', 'mutable-branch'])
        await assert.rejects(prepare({...args, sourceSha}), /requires an immutable revision/);
    github.rest.repos.getCommit = async () => ({data: {sha}});
    await assert.rejects(prepare(args), /Invalid source revision/);
});

test('preparation-only tasks cannot invoke work or probe inference even with a ready checker', t => {
    const f = fixture(t);
    const taskFile = path.join(f.root, 'task.json');
    const task = JSON.parse(fs.readFileSync(taskFile, 'utf8'));
    task.mode = 'prepare';
    task.credits = 0;
    task.prepared_checker = {ready: true, source_sha: task.source_sha,
        checker_windows: path.join(f.source, 'fstar', 'Example.fst')};
    fs.writeFileSync(taskFile, JSON.stringify(task));
    for (const command of ['run', 'probe']) {
        const result = spawnSync(process.execPath, [path.join(__dirname, 'pulse-swarm-worker.cjs'), command],
            {encoding: 'utf8', env: {...process.env, SWARM_ROOT: f.root, SWARM_SOURCE: f.source,
                SWARM_CLI: process.execPath}});
        assert.equal(result.status, 1);
        assert.match(result.stderr, /Preparation-only tasks cannot run inference/);
        assert.equal(fs.existsSync(path.join(f.root, 'output', 'agent.log')), false);
        assert.equal(fs.existsSync(path.join(f.root, 'probe', 'agent.log')), false);
    }
});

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
    fs.mkdirSync(path.join(f.root, 'readiness'));
    fs.writeFileSync(path.join(f.root, 'readiness', 'readiness.json'), JSON.stringify({
        ready: true, build_platform: 'wsl'}));
    return {...f, task, env: {GITHUB_RUN_ID: '42', GITHUB_RUN_ATTEMPT: '1', SWARM_LANE: task.lane,
        SWARM_CONTROL_SHA: f.plan.source_sha,
        SWARM_WSL_ROOT: `/var/tmp/pulse-swarm-42-1-${task.lane}-AbCd1234`}};
}

test('persistent WSL build workspace is job-scoped, published once, and cleaned without forwarding credentials', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-wsl-test-'));
    t.after(() => fs.rmSync(root, {recursive: true, force: true}));
    const env = {GITHUB_RUN_ID: '42', GITHUB_RUN_ATTEMPT: '1', SWARM_LANE: 'fstar-2',
        GITHUB_ENV: path.join(root, 'environment'), GH_TOKEN: 'not-forwarded',
        GITHUB_TOKEN: 'not-forwarded', COPILOT_GITHUB_TOKEN: 'not-forwarded'};
    const directory = '/var/tmp/pulse-swarm-42-1-fstar-2-AbCd1234';
    const calls = [];
    const execute = (file, args, options) => {
        calls.push(args);
        assert.equal(file, 'wsl.exe');
        for (const name of ['GH_TOKEN', 'GITHUB_TOKEN', 'COPILOT_GITHUB_TOKEN'])
            assert.equal(options.env[name], undefined);
        return {status: 0, stdout: directory + '\n'};
    };
    assert.equal(wslWorkspace({action: 'create', env, execute}), directory);
    assert.equal(fs.readFileSync(env.GITHUB_ENV, 'utf8'), `SWARM_WSL_ROOT=${directory}\n`);
    const allocated = {...env, SWARM_WSL_ROOT: directory};
    assert.equal(wslWorkspace({env: allocated, execute}), directory);
    assert.throws(() => wslWorkspace({action: 'create', env: allocated, execute}), /fresh job/);
    wslWorkspace({action: 'cleanup', env: allocated, execute});
    assert.deepEqual(calls, [['--exec', 'mktemp', '-d', '/var/tmp/pulse-swarm-42-1-fstar-2-XXXXXXXX'],
        ['--exec', 'rm', '-rf', '--', directory]]);
    for (const unsafe of ['/var/tmp', '/tmp/pulse-swarm-42-1-fstar-2-AbCd1234',
        directory + '/../', directory.replace('-42-', '-43-'),
        directory + '\nSWARM_WSL_ROOT=/tmp', '/mnt/c/build'])
        assert.throws(() => wslWorkspace({action: 'cleanup', env: {...env, SWARM_WSL_ROOT: unsafe},
            execute: () => assert.fail('Unexpected deletion')}), /Unexpected WSL workspace/);
});

test('WSL workspace allocation failures block use and environment failures roll back only the allocated directory', t => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-swarm-wsl-test-'));
    t.after(() => fs.rmSync(root, {recursive: true, force: true}));
    const env = {GITHUB_RUN_ID: '42', GITHUB_RUN_ATTEMPT: '1', SWARM_LANE: 'fstar-2', GITHUB_ENV: root};
    const directory = '/var/tmp/pulse-swarm-42-1-fstar-2-AbCd1234';
    for (const result of [{status: 1, stderr: 'WSL unavailable'}, {status: 0, stdout: '/tmp'}])
        assert.throws(() => wslWorkspace({action: 'create', env, execute: () => result}), /allocation failed/);
    const calls = [];
    assert.throws(() => wslWorkspace({action: 'create', env, execute: (file, args) => {
        calls.push(args);
        return {status: 0, stdout: directory};
    }}));
    assert.deepEqual(calls.at(-1), ['--exec', 'rm', '-rf', '--', directory]);
    assert.throws(() => wslWorkspace({action: 'cleanup', env: {...env, SWARM_WSL_ROOT: directory},
        execute: () => ({status: 1, stderr: 'cleanup unavailable'})}), /cleanup failed/);
});

function preparationExecutor(f, calls, {buildStatus = 0,
    verdict = 'unsat\n; proof-check ACCEPT\n; proof-stats solve_ms=1 marshal_ms=1 check_ms=1\n'} = {}) {
    return (file, args, options) => {
        calls.push({file, args, options});
        if (file === 'wsl.exe' && args[1] === 'wslpath')
            return {status: 0, stdout: args.at(-1) === f.root ? '/mnt/c/prepared checker\n' : '/mnt/c/source checkout\n'};
        if (file === 'pwsh') {
            if (buildStatus === 0) {
                const prepared = JSON.parse(fs.readFileSync(options.env.SWARM_BUILD_PARAMETERS, 'utf8'));
                fs.mkdirSync(path.dirname(prepared.checker_windows));
                fs.writeFileSync(prepared.checker_windows, 'fixture native checker');
            }
            return {status: buildStatus};
        }
        const prepared = JSON.parse(fs.readFileSync(options.env.SWARM_BUILD_PARAMETERS, 'utf8'));
        assert.deepEqual(args, ['--exec', prepared.checker_wsl, '--interactive', '--diagnostics']);
        assert.match(options.input, /\(assert \(not x\)\)\n\(check-sat\)/);
        return {status: 0, stdout: verdict, stderr: ''};
    };
}

test('preparation supplies an isolated verified baseline without forwarding inference credentials', t => {
    const f = preparationFixture(t);
    const calls = [];
    const prepared = prepareChecker({...f, execute: preparationExecutor(f, calls),
        env: {...f.env, GH_TOKEN: 'not-forwarded', GITHUB_TOKEN: 'not-forwarded', COPILOT_GITHUB_TOKEN: 'not-forwarded'}});
    assert.equal(prepared.ready, true);
    assert.equal(prepared.source_sha, f.plan.source_sha);
    assert.equal(prepared.control_sha, f.plan.source_sha);
    assert.equal(prepared.arguments.ExtractDir, '/mnt/c/prepared checker/build/extract');
    assert.equal(prepared.arguments.BuildJobs, f.task.build_jobs);
    assert.equal(prepared.arguments.RunTests, true);
    assert.equal(prepared.arguments.Z3WindowsBuildDir, `${f.env.SWARM_WSL_ROOT}/z3`);
    assert.equal(prepared.arguments.Z3InstallDir, `${f.env.SWARM_WSL_ROOT}/z3/install`);
    assert.equal(prepared.arguments.Z3BuildDir, undefined);
    assert.equal(prepared.arguments.FstarExe, `${f.env.SWARM_WSL_ROOT}/tools/fstar/bin/fstar.exe`);
    assert.deepEqual(prepared.wsl_arguments.slice(0, 8), ['--exec', 'timeout', '--kill-after=30s', '5100s', 'bash',
        '/mnt/c/prepared checker/pulse-swarm-prepare-wsl.sh', f.env.SWARM_WSL_ROOT, '/mnt/c/source checkout']);
    assert.equal(calls.filter(call => call.file === 'pwsh').length, 1);
    assert.doesNotMatch(calls.find(call => call.file === 'pwsh').args.at(-1), /vcvars|ComSpec|build_ocaml_checker/);
    assert.ok(!prepared.arguments.CacheDir.startsWith(f.source + path.sep));
    for (const {options} of calls) {
        for (const name of ['GH_TOKEN', 'GITHUB_TOKEN', 'COPILOT_GITHUB_TOKEN']) assert.equal(options.env[name], undefined);
        assert.equal(options.env.CMAKE_GENERATOR, 'Ninja');
    }
    assert.equal(JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8')).prepared_checker.ready, true);
    assert.equal(f.git('status', '--porcelain'), '');
});

test('preparation-only mode reserves cache handoff time inside its shorter Actions limit', t => {
    const f = preparationFixture(t);
    fs.writeFileSync(path.join(f.root, 'task.json'), JSON.stringify({...f.task, mode: 'prepare'}));
    const prepared = prepareChecker({...f, execute: preparationExecutor(f, [])});
    assert.deepEqual(prepared.wsl_arguments.slice(0, 5), ['--exec', 'timeout', '--kill-after=30s', '3300s', 'bash']);
    assert.equal(prepared.arguments.RunTests, true);
});

for (const [failure, options] of [['native build', {buildStatus: 1}],
    ['bounded build timeout', {buildStatus: 124}],
    ['PARTIAL smoke verdict', {verdict: 'unsat\n; proof-check PARTIAL 1\n'}]]) {
    test(`failed ${failure} blocks actual worker inference and retains the blocker`, t => {
        const f = preparationFixture(t);
        const calls = [];
        assert.throws(() => prepareChecker({...f, execute: preparationExecutor(f, calls, options)}),
            /Native build preparation failed|obligation-free interactive smoke test/);
        const prepared = JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'preparation.json'), 'utf8'));
        assert.equal(prepared.ready, false);
        assert.match(fs.readFileSync(path.join(f.root, 'output', 'report.md'), 'utf8'), /BLOCKED before inference/);
        if (options.buildStatus) assert.equal(calls.length, 3);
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

test('preparation retains the actual WSL startup failure instead of inferring missing tools', t => {
    const f = preparationFixture(t);
    assert.throws(() => prepareChecker({...f, execute: () => ({status: null,
        error: new Error('spawnSync wsl.exe ETIMEDOUT')})}), /WSL build-path conversion failed:.*ETIMEDOUT/);
    const prepared = JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'preparation.json'), 'utf8'));
    assert.equal(prepared.ready, false);
    assert.match(prepared.error, /ETIMEDOUT/);
});

for (const mode of ['preserve', 'timeout', 'dirty-source', 'failed-smoke']) {
    test(`failed full verification retains C++ only with a clean source and passing smoke: ${mode}`, t => {
        const f = preparationFixture(t), original = preparationExecutor(f, [], {buildStatus: mode === 'timeout' ? 124 : 1});
        f.task.cpp_context = 'a'.repeat(64);
        fs.writeFileSync(path.join(f.root, 'task.json'), JSON.stringify(f.task));
        const actions = [];
        const execute = (file, args, options) => {
            if (file === 'wsl.exe' && args[1] === 'wslpath')
                return {status: 0, stdout: args.at(-1) === f.root ? '/mnt/c/prepared checker' : '/mnt/c/source checkout'};
            if (file === 'wsl.exe' && args.includes('pulse-cache')) {
                const action = args.includes('snapshot') ? 'snapshot' : 'restore'; actions.push(action);
                if (action === 'snapshot') assert.ok(args.includes('--cpp-only'));
                return {status: 0, stdout: JSON.stringify({z3: '/var/tmp/fixture/z3', key: 'b'.repeat(64), restored: false})};
            }
            if (file === 'pwsh' && mode === 'dirty-source')
                fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let untrusted = 1\n');
            if (file === 'wsl.exe' && args.at(-1) === '-in') {
                assert.equal(options.input, '(assert false)\n(check-sat)\n');
                return {status: 0, stdout: mode === 'failed-smoke' ? 'unknown' : 'unsat'};
            }
            return original(file, args, options);
        };
        assert.throws(() => prepareChecker({...f, env: {...f.env, SWARM_CACHE_HELPER: 'fixture-cache.py'}, execute}), /Native build preparation failed/);
        assert.deepEqual(actions, ['preserve', 'timeout'].includes(mode) ? ['restore', 'snapshot'] : ['restore']);
        const prepared = JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'preparation.json')));
        assert.equal(prepared.ready, false);
        assert.equal(prepared.build_exit_code, mode === 'timeout' ? 124 : 1);
    });
}

test('preparation and candidate validation use separate native checked caches', t => {
    const f = preparationFixture(t), original = preparationExecutor(f, []);
    f.task.cpp_context = 'a'.repeat(64);
    fs.writeFileSync(path.join(f.root, 'task.json'), JSON.stringify(f.task));
    const env = {...f.env, SWARM_CACHE_HELPER: 'fixture-cache.py'};
    const execute = (file, args, options) => {
        if (file === 'wsl.exe' && args[1] === 'wslpath')
            return {status: 0, stdout: args.at(-1) === f.root ? '/mnt/c/prepared checker' : '/mnt/c/source checkout'};
        if (file === 'wsl.exe' && args.includes('pulse-cache'))
            return {status: 0, stdout: JSON.stringify({z3: '/var/tmp/fixture/z3',
                checked: `/var/tmp/fixture/${args.includes('--validation') ? 'fstar-validation' : 'fstar'}`,
                key: 'b'.repeat(64), restored: false})};
        return original(file, args, options);
    };
    const baseline = prepareChecker({...f, env, execute});
    assert.equal(baseline.arguments.CacheDir, '/var/tmp/fixture/fstar');
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let repair = 1\n');
    finalize({...f, outcome: 'success'});
    const validation = prepareChecker({...f, env, execute, validation: true});
    assert.equal(validation.arguments.CacheDir, '/var/tmp/fixture/fstar-validation');
    assert.equal(validation.arguments.RunTests, true);
});

test('candidate validation preserves the baseline and requires fresh caches plus the full test suite', t => {
    const f = preparationFixture(t);
    const execute = preparationExecutor(f, []);
    const baseline = prepareChecker({...f, execute});
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let repair = 1\n');
    fs.writeFileSync(path.join(f.source, 'fstar', 'ExampleTests.fst'), 'module ExampleTests\n');
    finalize({...f, outcome: 'success'});
    const validation = prepareChecker({...f, execute, validation: true});
    assert.equal(validation.ready, true);
    assert.equal(validation.patch_sha256, require('node:crypto').createHash('sha256')
        .update(fs.readFileSync(path.join(f.root, 'output', 'change.patch'))).digest('hex'));
    assert.equal(validation.arguments.RunTests, true);
    assert.equal(baseline.arguments.PriorityModules, undefined);
    assert.equal(validation.arguments.PriorityModules, 'Example.fst,ExampleTests.fst');
    assert.ok(validation.wsl_arguments.includes('-PriorityModules'));
    assert.notEqual(validation.arguments.CacheDir, baseline.arguments.CacheDir);
    assert.notEqual(validation.arguments.ExtractDir, baseline.arguments.ExtractDir);
    assert.notEqual(validation.checker_windows, baseline.checker_windows);
    assert.equal(validation.arguments.Z3WindowsBuildDir, baseline.arguments.Z3WindowsBuildDir);
    assert.equal(validation.arguments.Z3InstallDir, baseline.arguments.Z3InstallDir);
    assert.ok(validation.wsl_arguments.includes('-RunTests'));
    const task = JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8'));
    assert.deepEqual(task.prepared_checker, baseline);
    assert.deepEqual(task.prepared_validation, validation);
    fs.mkdirSync(path.join(f.task.build_directory, 'cache-validation'));
    assert.throws(() => prepareChecker({...f, execute, validation: true}), /fresh cache/);
});

test('candidate verification rejects patch drift before and during the build', t => {
    const f = preparationFixture(t);
    const execute = preparationExecutor(f, []);
    prepareChecker({...f, execute});
    const filename = path.join(f.source, 'fstar', 'Example.fst');
    fs.appendFileSync(filename, 'let repair = 1\n');
    finalize({...f, outcome: 'success'});
    fs.appendFileSync(filename, 'let unverified = 2\n');
    assert.throws(() => prepareChecker({...f, execute, validation: true}), /does not match candidate/);
    finalize({...f, outcome: 'success'});
    assert.throws(() => prepareChecker({...f, validation: true, execute: (file, args, options) => {
        const result = execute(file, args, options);
        if (file === 'pwsh') fs.appendFileSync(filename, 'let changed_during_build = 3\n');
        return result;
    }}), /changed during verification/);
});

for (const [failure, options, expected] of [
    ['native build', {buildStatus: 1}, /Candidate validation failed; see validation-build\.log/],
    ['PARTIAL smoke verdict', {verdict: 'unsat\n; proof-check PARTIAL 1\n'}, /obligation-free interactive smoke test/]
]) {
    test(`failed candidate ${failure} preserves the agent report and identifies validation evidence`, t => {
        const f = preparationFixture(t);
        const baseline = prepareChecker({...f, execute: preparationExecutor(f, [])});
        fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let repair = 1\n');
        finalize({...f, outcome: 'success'});
        const report = path.join(f.root, 'output', 'report.md');
        const agentReport = '# Candidate repair\n\nAgent evidence, not independent certification.\n';
        fs.writeFileSync(report, agentReport);
        assert.throws(() => prepareChecker({...f, validation: true,
            execute: preparationExecutor(f, [], options)}), expected);
        const retained = fs.readFileSync(report, 'utf8');
        assert.ok(retained.startsWith(agentReport));
        assert.match(retained, /Candidate validation failed after inference/);
        assert.match(retained, /validation-preparation\.json and validation-build\.log/);
        assert.doesNotMatch(retained, /BLOCKED before inference/);
        const task = JSON.parse(fs.readFileSync(path.join(f.root, 'task.json'), 'utf8'));
        assert.deepEqual(task.prepared_checker, baseline);
        assert.equal(task.prepared_validation.ready, false);
        assert.equal(task.prepared_validation.arguments.RunTests, true);
        assert.match(task.prepared_validation.error, expected);
    });
}

test('four F* benchmark shards cover the pinned inputs exactly once with original blob hashes', t => {
    const f = fixture(t);
    f.corpus = path.join(f.root, 'pulse-corpus');
    const corpus = path.join(f.corpus, 'regressions', 'fstar-checker', 'fstar-build');
    fs.mkdirSync(corpus, {recursive: true});
    for (let i = 0; i < 9; ++i) fs.writeFileSync(path.join(corpus, `${i}.smt2`), `(assert (= ${i} ${i}))\n`);
    const corpusGit = (...args) => execFileSync('git', ['-c', 'core.autocrlf=false', ...args],
        {cwd: f.corpus, encoding: 'utf8'}).trim();
    corpusGit('init', '--quiet');
    corpusGit('add', '.');
    corpusGit('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'corpus');
    const plan = {...f.plan, corpus_sha: corpusGit('rev-parse', 'HEAD')};
    const selections = Array.from({length: 4}, (_, i) => {
        const task = initialize({...f, plan, lane: `fstar-${i + 1}`});
        const selection = JSON.parse(fs.readFileSync(task.benchmark_selection, 'utf8'));
        assert.equal(selection.source_sha, plan.source_sha);
        assert.equal(selection.corpus_sha, plan.corpus_sha);
        assert.equal(selection.shard, i);
        assert.equal(task.benchmark_input_count, selection.inputs.length);
        const selected = JSON.parse(fs.readFileSync(task.selected_cases, 'utf8'));
        assert.deepEqual(selected, []);
        return selection.inputs;
    });
    assert.deepEqual(selections.map(inputs => inputs.length), [3, 2, 2, 2]);
    const inputs = selections.flat();
    assert.equal(new Set(inputs.map(input => input.git_path)).size, 9);
    for (const input of inputs) {
        assert.equal(input.git_blob, corpusGit('rev-parse', `HEAD:${input.git_path}`));
        assert.equal(input.source_path, path.join(f.corpus, ...input.git_path.split('/')));
        assert.equal(fs.existsSync(path.join(f.source, ...input.git_path.split('/'))), false);
    }
    assert.throws(() => initialize({...f, plan: {...plan, corpus_sha: '0'.repeat(40)}, lane: 'fstar-1'}), /corpus does not match/);
    assert.throws(() => initialize({...f, plan, lane: 'fstar-5'}), /Invalid worker lane/);
    fs.mkdirSync(path.join(f.root, 'previous'));
    fs.writeFileSync(path.join(f.root, 'previous', 'selected-cases.json'), JSON.stringify([selections[0][0]]));
    fs.writeFileSync(path.join(f.root, 'previous', 'handoff.json'), JSON.stringify({
        lane: 'fstar-1', proof_progress: {status: 'no-gap-in-sample'}}));
    const next = initialize({...f, plan, lane: 'fstar-1'});
    assert.deepEqual(JSON.parse(fs.readFileSync(next.selected_cases, 'utf8')), []);
    fs.mkdirSync(path.join(f.source, '.github'));
    fs.writeFileSync(path.join(f.source, '.github', 'workflow.yml'), 'name: unrelated workflow\n');
    f.git('add', '.');
    f.git('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'workflow');
    const workflow = initialize({...f, plan: {...plan, source_sha: f.git('rev-parse', 'HEAD')}, lane: 'fstar-1'});
    assert.equal(workflow.checker_context, next.checker_context);
    fs.appendFileSync(path.join(corpus, '0.smt2'), '; original input changed\n');
    corpusGit('add', '.');
    corpusGit('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'input');
    const currentPlan = {...plan, source_sha: f.git('rev-parse', 'HEAD'), corpus_sha: corpusGit('rev-parse', 'HEAD')};
    const input = initialize({...f, plan: currentPlan, lane: 'fstar-1'});
    assert.equal(input.checker_context, next.checker_context);
    fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let repair = 1\n');
    f.git('add', '.');
    f.git('-c', 'user.name=Swarm Test', '-c', 'user.email=test@example.invalid', 'commit', '--quiet', '-m', 'checker');
    const checker = initialize({...f, plan: {...currentPlan, source_sha: f.git('rev-parse', 'HEAD')}, lane: 'fstar-1'});
    assert.notEqual(checker.checker_context, next.checker_context);
});

test('immutable ACCEPT archives resolve at worker start independently of handoffs and reject untrusted producers', async () => {
    const config = {execution_repository: 'owner/workers', source_repository: 'Z3Prover/z3',
        source_ref: 'feature', credits_per_worker: 30, lanes: [{id: 'fstar-1'}, {id: 'fstar-2'}]};
    const requested = [];
    const item = {id: 3, name: 'pulse-swarm-accepted-fstar-1', expired: false, size_in_bytes: 100,
        workflow_run: {id: 30, head_branch: 'feature', repository_id: 1, head_repository_id: 1}};
    const github = {rest: {actions: {
        listArtifactsForRepo: async args => {
            assert.equal(args.name, item.name);
            return {data: {artifacts: [item, {...item, id: 8, expired: true},
                {...item, id: 7, workflow_run: {...item.workflow_run, head_branch: 'other'}},
                {...item, id: 6, workflow_run: {...item.workflow_run, head_repository_id: 2}},
                {...item, id: 5, workflow_run: {...item.workflow_run, id: 50}}]}};
        },
        getWorkflowRun: async ({run_id}) => {
            requested.push(run_id);
            return {data: {id: run_id, head_branch: 'feature', event: 'workflow_dispatch',
                path: run_id === 50 ? '.github/workflows/other.yml' : '.github/workflows/pulse-swarm-workers.yml'}};
        },
    }}};
    const args = {github, config, lane: 'fstar-1', context: {repo: {owner: 'owner', repo: 'workers'}}};
    assert.deepEqual(await acceptedArchive(args), {run: 30, artifact: 3});
    assert.deepEqual(requested, [50, 30]);
    await assert.rejects(acceptedArchive({...args, lane: 'fstar-5'}), /Invalid ACCEPT archive scope/);
});

test('historical ACCEPT skips are separate from fresh proof verdicts and incomplete scopes cannot pass', t => {
    const f = fixture(t);
    const file = path.join(f.root, 'task.json');
    const task = JSON.parse(fs.readFileSync(file, 'utf8'));
    task.baseline_directory = path.join(f.root, 'output', 'baseline');
    fs.writeFileSync(file, JSON.stringify(task));
    finalize({...f, outcome: 'skipped'});
    const scope = path.join(f.root, 'output', 'scope');
    fs.mkdirSync(scope);
    const summary = {assigned: 2, attempted: 0, skipped_accepted: 2, scope_complete: true,
        fresh: {}, selected_partial: null};
    fs.writeFileSync(path.join(scope, 'summary.json'), JSON.stringify(summary));
    const progress = recordProgress(f).proof_progress;
    assert.equal(progress.status, 'no-partial-in-scope');
    assert.equal(progress.baseline, undefined);
    assert.equal(progress.scope.skipped_accepted, 2);
    fs.writeFileSync(path.join(scope, 'summary.json'), JSON.stringify({...summary,
        scope_complete: false, fresh: {TIMEOUT: 1}}));
    assert.throws(() => recordProgress(f), /scope-incomplete/);
});

function replay(verdicts) {
        return [{path: 'case.smt2', sha256: 'a'.repeat(64), outcome: 'COMPLETED',
            queries: verdicts.map((verdict, index) => ({query: index + 1, solver: 'unsat',
                verdict: verdict === 0 ? 'ACCEPT' : 'PARTIAL', pending: verdict}))}];
    }

    test('proof progress compares identical query ordinals and counts remaining obligations', () => {
        assert.deepEqual(compareReplays(replay([0, 3, 5]), replay([0, 0, 2])), {improved_queries: 2});
        assert.deepEqual(compareReplays(replay([0, 3]), replay([0, 3])), {improved_queries: 0});
        assert.throws(() => compareReplays(replay([0, 3]), replay([1, 0])), /regressed/);
        assert.throws(() => compareReplays(replay([3]), replay([4])), /regressed/);
        const changed = replay([0]);
        changed[0].sha256 = 'b'.repeat(64);
        assert.throws(() => compareReplays(replay([3]), changed), /inputs changed/);
        assert.throws(() => compareReplays(replay([3]), replay([0, 0])), /incomparable/);
        const unknown = replay([0]);
        unknown[0].queries[0].solver = 'unknown';
        assert.throws(() => compareReplays(replay([3]), unknown), /Solver verdict/);
    });

    test('empty handoffs and unvalidated patches cannot be counted as repaired proof gaps', t => {
        const f = fixture(t);
        const taskFile = path.join(f.root, 'task.json');
        const task = JSON.parse(fs.readFileSync(taskFile, 'utf8'));
        task.baseline_directory = path.join(f.root, 'baseline');
        task.validation_directory = path.join(f.root, 'validation');
        fs.writeFileSync(taskFile, JSON.stringify(task));
        for (const directory of [task.baseline_directory, task.validation_directory]) fs.mkdirSync(directory);
        fs.writeFileSync(path.join(task.baseline_directory, 'summary.json'), JSON.stringify({
            proof_partial: 1, proof_verdicts: 1, pending_obligations: 3, sessions_completed: 1}));
        fs.writeFileSync(path.join(task.baseline_directory, 'results.jsonl'), JSON.stringify(replay([3])[0]) + '\n');
        finalize({...f, outcome: 'success'});
        assert.throws(() => recordProgress(f), /no-repair/);
        fs.appendFileSync(path.join(f.source, 'fstar', 'Example.fst'), 'let repair = 1\n');
        finalize({...f, outcome: 'success'});
        assert.throws(() => recordProgress(f), /unvalidated-candidate/);
        fs.writeFileSync(path.join(task.validation_directory, 'summary.json'), JSON.stringify({proof_accept: 1}));
        fs.writeFileSync(path.join(task.validation_directory, 'results.jsonl'), JSON.stringify(replay([0])[0]) + '\n');
        assert.throws(() => recordProgress(f), /unvalidated-candidate/);
        fs.writeFileSync(path.join(task.validation_directory, 'build-passed.json'), '{}');
        const result = recordProgress(f);
        assert.equal(result.status, 'candidate');
        assert.equal(result.proof_progress.status, 'improved-candidate');
        assert.equal(result.proof_progress.improved_queries, 1);
        assert.equal(result.proof_progress.independently_certified, false);
    });

    test('no-gap summaries require actual complete proof replay, not zero checks or timeouts', t => {
        const f = fixture(t);
        const taskFile = path.join(f.root, 'task.json');
        const task = JSON.parse(fs.readFileSync(taskFile, 'utf8'));
        task.baseline_directory = path.join(f.root, 'baseline');
        fs.mkdirSync(task.baseline_directory);
        fs.writeFileSync(taskFile, JSON.stringify(task));
        finalize({...f, outcome: 'skipped'});
        for (const summary of [{}, {proof_verdicts: 1, sessions_timeout: 1},
            {proof_verdicts: 1, proof_unknown: 1}]) {
            fs.writeFileSync(path.join(task.baseline_directory, 'summary.json'), JSON.stringify(summary));
            assert.throws(() => recordProgress(f), /blocked/);
        }
        fs.writeFileSync(path.join(task.baseline_directory, 'summary.json'), JSON.stringify({
            proof_verdicts: 1, proof_accept: 1, sessions_completed: 1}));
        assert.equal(recordProgress(f).proof_progress.status, 'no-gap-in-sample');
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
    const handoffFile = path.join(f.root, 'output', 'handoff.json');
    const handoff = JSON.parse(fs.readFileSync(handoffFile));
    handoff.proof_progress = {status: 'improved-candidate'};
    fs.writeFileSync(handoffFile, JSON.stringify(handoff));
    fs.renameSync(path.join(f.root, 'output'), path.join(f.root, 'previous'));
    const next = initialize(f);
    assert.equal(next.waiting_for_integration, true);
    assert.equal(finalize({...f, outcome: 'success'}).status, 'awaiting-integration');
    const changed = initialize({...f, plan: {...f.plan, evidence: [{...f.plan.evidence[0], attempt: 3}]}});
    assert.equal(changed.waiting_for_integration, false);
});

for (const credits of [30, 600]) test(`repair follow-ons share one ${credits}-credit session and preserve actual usage`, t => {
    const f = fixture(t), taskFile = path.join(f.root, 'task.json');
    const task = JSON.parse(fs.readFileSync(taskFile));
    const checker = path.join(f.root, 'checker'); fs.writeFileSync(checker, 'fixture');
    task.prepared_checker = {ready: true, source_sha: task.source_sha, checker_windows: checker};
    task.credits = credits; fs.writeFileSync(taskFile, JSON.stringify(task));
    const limits = [];
    assert.equal(runWorker({...f, cli: 'mock-copilot', execute(file, args, options) {
        limits.push(Number(args[args.indexOf('--max-ai-credits') + 1]));
        assert.equal(limits.at(-1), credits);
        assert.ok(args.includes('--autopilot'));
        assert.equal(args[args.indexOf('--max-autopilot-continues') + 1], '2');
        assert.match(args[args.indexOf('-p') + 1], /up to two follow-on strategies on the SAME pinned benchmark/);
        assert.ok(args[args.indexOf('-p') + 1].includes(`at most ${credits} AI credits and 40 minutes SHARED`));
        assert.equal(options.timeout, 40 * 60000);
        fs.writeFileSync(args[args.indexOf('--usage-output-file') + 1], JSON.stringify({aiCreditsStatus: 'complete', totalNanoAiu: 9e9}));
        fs.writeFileSync(path.join(f.root, 'output', 'report.md'), 'three strategy investigations');
        return {status: 0};
    }}), 0);
    assert.deepEqual(limits, [credits]);
    const usage = JSON.parse(fs.readFileSync(path.join(f.root, 'output', 'aggregate-usage.json')));
    assert.equal(usage.credits, 9);
    assert.equal(usage.soft_limit, credits);
    assert.equal(usage.attempts.length, 1);
    assert.equal(fs.readFileSync(path.join(f.root, 'output', 'attempts', '1', 'report.md'), 'utf8'), 'three strategy investigations');
    let calls = 0;
    assert.throws(() => runWorker({...f, cli: 'mock-copilot', execute(file, args) {
        calls++; fs.writeFileSync(args[args.indexOf('--usage-output-file') + 1], '{}'); return {status: 0};
    }}), /Missing complete actual AI usage/);
    assert.equal(calls, 1);
});
