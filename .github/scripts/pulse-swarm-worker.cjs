const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const crypto = require('node:crypto');
const {spawnSync} = require('node:child_process');

function trustedGitEnvironment(source, env = process.env) {
    const count = Number(env.GIT_CONFIG_COUNT || 0);
    if (!Number.isSafeInteger(count) || count < 0 || count > 100)
        throw new Error('Invalid inherited Git configuration count');
    return {...env, GIT_CONFIG_COUNT: String(count + 1),
        [`GIT_CONFIG_KEY_${count}`]: 'safe.directory',
        [`GIT_CONFIG_VALUE_${count}`]: path.resolve(source)};
}

function git(cwd, args) {
    const result = spawnSync('git', args, {cwd, env: trustedGitEnvironment(cwd),
        encoding: 'utf8', maxBuffer: 12 * 1024 * 1024});
    if (result.status !== 0) throw new Error(`git ${args[0]} failed: ${result.stderr}`);
    return result.stdout;
}

function fingerprint(task) {
    return crypto.createHash('sha256').update(JSON.stringify({
        source: task.source_sha,
        corpus: task.corpus_sha,
        evidence: task.evidence.map(e => [e.repository, e.run_id, e.attempt, e.artifact_id]),
    })).digest('hex');
}

function readSmall(filename, limit = 1024 * 1024) {
    if (!fs.existsSync(filename)) return '';
    const stat = fs.lstatSync(filename);
    if (!stat.isFile() || stat.size > limit) throw new Error(`Invalid or oversized handoff: ${path.basename(filename)}`);
    return fs.readFileSync(filename, 'utf8');
}

function initialize({root, source, corpus = path.join(process.env.GITHUB_WORKSPACE || path.dirname(source), 'pulse-corpus'), lane, focus, runner, plan, promptFile}) {
    if (!/^(qfbv|qfff|general|fstar-[1-4])$/.test(lane)) throw new Error('Invalid worker lane');
    if (git(source, ['rev-parse', 'HEAD']).trim() !== plan.source_sha)
        throw new Error('Worker source does not match pinned plan');
    const output = path.join(root, 'output');
    fs.mkdirSync(output, {recursive: true});
    const task = {...plan, lane, focus, runner, fingerprint: fingerprint(plan),
        workflow_run_id: process.env.GITHUB_RUN_ID || '',
        build_jobs: Math.max(1, Math.min(24, os.availableParallelism() - 2)),
        source_directory: source, evidence_directory: path.join(root, 'evidence'),
        corpus_directory: corpus,
        previous_directory: path.join(root, 'previous'), output_directory: output,
        build_directory: path.join(root, 'build')};
    const previousText = readSmall(path.join(root, 'previous', 'handoff.json'));
    const previous = previousText ? JSON.parse(previousText) : null;
    if (previous?.source_sha === task.source_sha) task.previous_target = previous.repair_target?.git_path;
    const shard = /^fstar-([1-4])$/.exec(lane);
    if (shard) {
        if (git(corpus, ['rev-parse', 'HEAD']).trim() !== plan.corpus_sha)
            throw new Error('Worker corpus does not match pinned plan');
        const files = git(corpus, ['ls-tree', '-rz', 'HEAD', '--', 'regressions/fstar-checker/fstar-build'])
            .split('\0').filter(line => line.endsWith('.smt2')).map(line => {
                const match = /^100644 blob ([a-f0-9]{40})\t(.+)$/.exec(line);
                if (!match) throw new Error('Invalid benchmark index entry');
                return {git_path: match[2], git_blob: match[1],
                    source_path: path.join(corpus, ...match[2].split('/'))};
            }).sort((a, b) => a.git_path < b.git_path ? -1 : a.git_path > b.git_path ? 1 : 0);
        if (files.length < 4) throw new Error('Missing z3test F* benchmark inputs');
        task.benchmark_shard = Number(shard[1]) - 1;
        task.benchmark_shards = 4;
        const inputs = files.filter((_, index) => index % 4 === task.benchmark_shard);
        task.benchmark_input_count = inputs.length;
        task.benchmark_selection = path.join(output, 'benchmark-selection.json');
        fs.writeFileSync(task.benchmark_selection, JSON.stringify({source_sha: plan.source_sha, corpus_sha: plan.corpus_sha,
            shard: task.benchmark_shard, shards: 4, total_inputs: files.length, inputs}, null, 2));
        const checkerSources = git(source, ['ls-tree', '-rz', 'HEAD', '--',
            'fstar', 'src', 'cmake', 'scripts', 'CMakeLists.txt',
            '.github/scripts/pulse-swarm-prepare-wsl.sh']).split('\0')
            .filter(entry => entry && !entry.slice(entry.indexOf('\t') + 1)
                .startsWith('fstar/benchmarks/fstar-build/')).join('\0');
        task.checker_context = crypto.createHash('sha256').update(checkerSources).digest('hex');
        task.cpp_context = crypto.createHash('sha256').update(git(source, ['ls-tree', '-rz', 'HEAD', '--',
            'src', 'cmake', 'scripts', 'CMakeLists.txt', 'fstar/tools/build_ocaml_checker.ps1'])).digest('hex');
        task.selected_cases = path.join(output, 'selected-cases.json');
        task.benchmark_corpus = path.join(task.build_directory, 'inputs');
        task.baseline_directory = path.join(output, 'baseline');
        task.validation_directory = path.join(output, 'validation');
        fs.writeFileSync(task.selected_cases, '[]\n');
    }
    task.waiting_for_integration = previous?.lane === lane &&
        previous?.fingerprint === task.fingerprint && previous?.has_patch === true &&
        previous?.proof_progress?.status === 'improved-candidate';
    fs.writeFileSync(path.join(root, 'task.json'), JSON.stringify(task, null, 2));
    const prompt = `${fs.readFileSync(promptFile, 'utf8')}\n\n` +
        `Task file: ${path.join(root, 'task.json')}\nLane: ${lane}: ${focus}\n` +
        `Write your handoff to ${path.join(output, 'report.md')}.\n`;
    fs.writeFileSync(path.join(root, 'prompt.txt'), prompt);
    if (task.waiting_for_integration) {
        fs.writeFileSync(path.join(output, 'report.md'),
            'No agent started: the previous candidate awaits integration against the same source and evidence.\n\n' +
            readSmall(path.join(root, 'previous', 'report.md')));
        const patch = readSmall(path.join(root, 'previous', 'change.patch'), 3 * 1024 * 1024);
        if (!patch) throw new Error('Previous candidate is missing its patch');
        fs.writeFileSync(path.join(output, 'change.patch'), patch);
    }
    return task;
}

function compareReplays(before, after) {
    let improvements = 0;
    if (!before.length || before.length !== after.length) throw new Error('Replay input count changed');
    for (let i = 0; i < before.length; i++) {
        const base = before[i], candidate = after[i];
        if (base.path !== candidate.path || base.sha256 !== candidate.sha256)
            throw new Error('Replay inputs changed');
        if (base.outcome !== 'COMPLETED' || candidate.outcome !== 'COMPLETED' ||
            !base.queries?.length || base.queries.length !== candidate.queries?.length)
            throw new Error('Incomplete or incomparable incremental replay');
        for (let j = 0; j < base.queries.length; j++) {
            const left = base.queries[j], right = candidate.queries[j];
            if (left.query !== right.query || left.solver !== right.solver)
                throw new Error('Solver verdict or query ordinal changed');
            if (left.solver !== 'unsat') continue;
            if (!left.verdict || !right.verdict) throw new Error('UNSAT query has no proof verdict');
            for (const proof of [left, right]) {
                if (['ACCEPT', 'PARTIAL'].includes(proof.verdict) &&
                    (!Number.isSafeInteger(proof.pending) || proof.pending < 0 ||
                     (proof.verdict === 'PARTIAL' && proof.pending === 0)))
                    throw new Error('Invalid pending-obligation count');
            }
            if (right.verdict === 'REJECT' && left.verdict !== 'REJECT')
                throw new Error('Newly rejected proof');
            if (left.verdict === 'ACCEPT' && right.verdict !== 'ACCEPT')
                throw new Error('Previously accepted proof regressed');
            if (left.verdict === 'PARTIAL') {
                if (right.verdict !== 'ACCEPT' &&
                    (right.verdict !== 'PARTIAL' || right.pending > left.pending))
                    throw new Error('Partial proof regressed');
                if (right.verdict === 'ACCEPT' || right.pending < left.pending) improvements++;
            } else if (left.verdict !== 'ACCEPT' && right.verdict === 'ACCEPT') improvements++;
        }
    }
    return {improved_queries: improvements};
}

function recordProgress({root}) {
    const task = JSON.parse(readSmall(path.join(root, 'task.json')));
    const filename = path.join(task.output_directory, 'handoff.json');
    const handoff = JSON.parse(readSmall(filename));
    if (task.waiting_for_integration) return handoff;
    const summary = readSmall(path.join(task.baseline_directory, 'summary.json'));
    const progress = {status: 'blocked', independently_certified: false};
    const scope = readSmall(path.join(task.output_directory, 'scope', 'summary.json'));
    if (scope) {
        progress.scope = JSON.parse(scope);
        if (!summary && !progress.scope.selected_partial)
            progress.status = progress.scope.scope_complete && !progress.scope.fresh?.REJECT
                ? 'no-partial-in-scope' : 'scope-incomplete';
    }
    if (summary) {
        progress.baseline = JSON.parse(summary);
        const gaps = (progress.baseline.proof_partial || 0) + (progress.baseline.proof_reject || 0);
        const complete = progress.baseline.proof_verdicts > 0 &&
            !progress.baseline.proof_unknown && !progress.baseline.unsat_without_verdict &&
            !Object.entries(progress.baseline).some(([key, value]) =>
                key.startsWith('sessions_') && key !== 'sessions_completed' && value > 0);
        progress.status = complete ? gaps ? 'no-repair' : 'no-gap-in-sample' : 'blocked';
        if (handoff.has_patch) {
            try {
                const rows = directory => readSmall(path.join(directory, 'results.jsonl'))
                    .trim().split('\n').filter(Boolean).map(line => JSON.parse(line));
                const validation = readSmall(path.join(task.validation_directory, 'summary.json'));
                if (!validation || !fs.existsSync(path.join(task.validation_directory, 'build-passed.json')))
                    throw new Error('Fresh-cache candidate build and tests did not pass');
                progress.validation = JSON.parse(validation);
                Object.assign(progress, compareReplays(rows(task.baseline_directory), rows(task.validation_directory)));
                progress.status = progress.improved_queries ? 'improved-candidate' : 'no-measured-improvement';
            } catch (error) { progress.status = 'unvalidated-candidate'; progress.error = error.message; }
        }
    }
    handoff.proof_progress = progress;
    fs.writeFileSync(filename, JSON.stringify(handoff, null, 2));
    fs.writeFileSync(path.join(task.output_directory, 'progress.json'), JSON.stringify(progress, null, 2));
    if (!['improved-candidate', 'no-gap-in-sample', 'no-partial-in-scope'].includes(progress.status))
        throw new Error(`Proof repair incomplete: ${progress.status}`);
    return handoff;
}

function allowedFile(name) {
    return /^fstar\/(?:[A-Za-z0-9_.-]+\/)*[A-Za-z0-9_.-]+\.(?:fst|fsti|ml|mli|py|ps1|json|smt2|md)$/.test(name) &&
        !name.startsWith('fstar/benchmarks/fstar-build/') &&
        !name.split('/').some(part => part === '..' || part === '.git');
}

function candidateDigest(source, sourceSha) {
    if (!/^[a-f0-9]{40}$/.test(sourceSha)) throw new Error('Invalid candidate base');
    return crypto.createHash('sha256').update(git(source, ['diff', '--binary', sourceSha, '--', 'fstar'])).digest('hex');
}

function wslWorkspace({action = 'check', env = process.env, execute = spawnSync} = {}) {
    if (!['create', 'check', 'cleanup'].includes(action)) throw new Error('Invalid WSL workspace action');
    if (action === 'cleanup' && !env.SWARM_WSL_ROOT) return;
    if (!/^[1-9][0-9]*$/.test(env.GITHUB_RUN_ID) || !/^[1-9][0-9]*$/.test(env.GITHUB_RUN_ATTEMPT) ||
        !/^(qfbv|qfff|general|fstar-[1-4])$/.test(env.SWARM_LANE))
        throw new Error('Invalid WSL workspace identity');
    const prefix = `/var/tmp/pulse-swarm-${env.GITHUB_RUN_ID}-${env.GITHUB_RUN_ATTEMPT}-${env.SWARM_LANE}-`;
    const valid = value => typeof value === 'string' && value.startsWith(prefix) &&
        /^[A-Za-z0-9]{8}$/.test(value.slice(prefix.length));
    const childEnv = {...env};
    for (const name of ['GH_TOKEN', 'GITHUB_TOKEN', 'COPILOT_GITHUB_TOKEN']) delete childEnv[name];
    const options = {env: childEnv, encoding: 'utf8', timeout: 120000, maxBuffer: 1024 * 1024};
    const remove = directory => {
        const result = execute('wsl.exe', ['--exec', 'rm', '-rf', '--', directory], options);
        if (result.status !== 0) throw new Error(`WSL workspace cleanup failed: ${result.error?.message || result.stderr || result.status}`);
    };
    if (action === 'create') {
        if (env.SWARM_WSL_ROOT || !env.GITHUB_ENV) throw new Error('WSL workspace requires a fresh job environment');
        const result = execute('wsl.exe', ['--exec', 'mktemp', '-d', `${prefix}XXXXXXXX`], options);
        const directory = String(result.stdout || '').trim();
        if (result.status !== 0 || !valid(directory))
            throw new Error(`WSL workspace allocation failed: ${result.error?.message || result.stderr || 'invalid native path'}`);
        try { fs.appendFileSync(env.GITHUB_ENV, `SWARM_WSL_ROOT=${directory}\n`); }
        catch (error) { remove(directory); throw error; }
        return directory;
    }
    if (!valid(env.SWARM_WSL_ROOT)) throw new Error('Unexpected WSL workspace path');
    if (action === 'cleanup') remove(env.SWARM_WSL_ROOT);
    return env.SWARM_WSL_ROOT;
}

function prepareChecker({root, source, execute = spawnSync, env = process.env, validation = false}) {
    const taskFile = path.join(root, 'task.json');
    const task = JSON.parse(readSmall(taskFile));
    if (task.waiting_for_integration) return;
    if (validation && !JSON.parse(readSmall(path.join(root, 'output', 'handoff.json'))).has_patch) return;
    const output = path.join(root, 'output');
    if (task.source_directory !== source || task.output_directory !== output ||
        task.build_directory !== path.join(root, 'build')) throw new Error('Unexpected preparation paths');
    const manifest = path.join(output, validation ? 'validation-preparation.json' : 'preparation.json');
    const prepared = {ready: false, mode: task.mode || 'work', source_sha: task.source_sha, control_sha: env.SWARM_CONTROL_SHA,
        build_platform: 'wsl', started_at: new Date().toISOString()};
    try {
        const readiness = JSON.parse(readSmall(path.join(root, 'readiness', 'readiness.json')));
        if (!readiness.ready || readiness.build_platform !== 'wsl')
            throw new Error('Matching build readiness is required before preparation');
        if (!Number.isInteger(task.build_jobs) || task.build_jobs < 1 || task.build_jobs > 24)
            throw new Error('Invalid build parallelism');
        const sourceStatus = git(source, ['status', '--porcelain']);
        if (git(source, ['rev-parse', 'HEAD']).trim() !== task.source_sha || (!validation && sourceStatus.trim()))
            throw new Error('Preparation requires the clean pinned source');
        const nativeRoot = wslWorkspace({env});
        if (validation) {
            if (!task.prepared_checker?.ready) throw new Error('Candidate validation requires the prepared baseline');
            const patch = readSmall(path.join(output, 'change.patch'), 3 * 1024 * 1024);
            prepared.patch_sha256 = crypto.createHash('sha256').update(patch).digest('hex');
            if (!patch || prepared.patch_sha256 !== candidateDigest(source, task.source_sha))
                throw new Error('Exported patch does not match candidate source');
        } else {
            if (fs.existsSync(task.build_directory)) throw new Error('Preparation requires a fresh build directory');
            fs.mkdirSync(task.build_directory);
        }
        const buildEnv = trustedGitEnvironment(source, {...env,
            SWARM_BUILD_PARAMETERS: manifest,
            SWARM_BUILD_LOG: path.join(output, validation ? 'validation-build.log' : 'preparation-build.log'),
            CMAKE_GENERATOR: 'Ninja', CMAKE_BUILD_PARALLEL_LEVEL: String(task.build_jobs)});
        for (const name of ['GH_TOKEN', 'GITHUB_TOKEN', 'COPILOT_GITHUB_TOKEN']) delete buildEnv[name];
        const linuxPath = value => {
            const converted = execute('wsl.exe', ['--exec', 'wslpath', '-a', '-u', value],
                {cwd: source, env: buildEnv, encoding: 'utf8', timeout: 120000, maxBuffer: 1024 * 1024});
            const linux = String(converted.stdout || '').trim();
            if (converted.status !== 0 || !/^\/[^\r\n\0]+$/.test(linux))
                throw new Error(`WSL build-path conversion failed: ${converted.error?.message || converted.stderr || `exit ${converted.status}`}`);
            return linux;
        };
        const linuxRoot = linuxPath(root), linuxSource = linuxPath(source);
        const buildCache = (action, extra = []) => {
            const result = execute('wsl.exe', ['--exec', 'bash', '-c',
                'export PATH="$HOME/bin:$PATH"; exec opam exec --switch=fstar53 -- "$@"', 'pulse-cache',
                'python3', linuxPath(env.SWARM_CACHE_HELPER), action, '--root', linuxRoot, '--source', linuxSource,
                ...(validation ? ['--validation'] : []), ...extra],
                {cwd: source, env: buildEnv, encoding: 'utf8', timeout: 300000, maxBuffer: 1024 * 1024});
            if (result.status !== 0) throw new Error(`Build snapshot ${action} failed: ${result.stderr || result.error?.message}`);
            return JSON.parse(result.stdout);
        };
        const cached = env.SWARM_CACHE_HELPER && task.cpp_context ? buildCache('restore') : null;
        if (cached) prepared.build_cache = cached;
        const cache = validation ? 'cache-validation' : 'cache';
        const extract = validation ? 'extract-validation' : 'extract';
        task.fstar_executable = `${nativeRoot}/tools/fstar/bin/fstar.exe`;
        prepared.arguments = {FstarExe: task.fstar_executable,
            Z3WindowsBuildDir: cached?.z3 || `${nativeRoot}/z3`, Z3InstallDir: `${cached?.z3 || `${nativeRoot}/z3`}/install`,
            CacheDir: cached?.checked || `${linuxRoot}/build/${cache}`, ExtractDir: `${linuxRoot}/build/${extract}`,
            ReportDir: `${linuxRoot}/output/${validation ? 'validation-preparation' : 'preparation'}`,
            WslBuildDir: `${linuxRoot}/build/${validation ? 'native-validation' : 'native'}`,
            BuildJobs: task.build_jobs, RunTests: true};
        if (validation) {
            prepared.arguments.RunTests = true;
            const changedModules = git(source, ['diff', '--name-only', '-z', task.source_sha, '--', 'fstar'])
                .split('\0').filter(name => /^fstar\/[A-Za-z][A-Za-z0-9_.-]*\.fsti?$/.test(name) &&
                    fs.existsSync(path.join(source, name))).map(name => name.slice('fstar/'.length));
            if (changedModules.length) prepared.arguments.PriorityModules = changedModules.join(',');
            if (fs.existsSync(path.join(task.build_directory, cache)) || fs.existsSync(path.join(task.build_directory, extract)))
                throw new Error('Candidate validation requires fresh cache and extraction directories');
        }
        prepared.checker_wsl = `${prepared.arguments.WslBuildDir}/checker`;
        prepared.checker_windows = path.join(task.build_directory, validation ? 'native-validation' : 'native', 'checker');
        // Return before the Actions deadline so a failed build can retain its C++-only receipt.
        prepared.build_timeout_seconds = (task.mode === 'prepare' ? 55 : 85) * 60;
        prepared.wsl_arguments = ['--exec', 'timeout', '--kill-after=30s', `${prepared.build_timeout_seconds}s`,
            'bash', `${linuxRoot}/pulse-swarm-prepare-wsl.sh`, nativeRoot, linuxSource,
            ...Object.entries(prepared.arguments).flatMap(([name, value]) =>
                typeof value === 'boolean' ? value ? [`-${name}`] : [] : [`-${name}`, String(value)])];
        fs.writeFileSync(manifest, JSON.stringify(prepared, null, 2));
        console.log(`Preparing the pinned native checker without inference, using ${task.build_jobs} build threads.`);
        const built = execute('pwsh', ['-NoLogo', '-NoProfile', '-NonInteractive', '-Command', String.raw`
$ErrorActionPreference = 'Stop'
try {
    $command = (Get-Content -LiteralPath $env:SWARM_BUILD_PARAMETERS -Raw | ConvertFrom-Json).wsl_arguments
    & wsl.exe @command *>&1 | Tee-Object -FilePath $env:SWARM_BUILD_LOG
    exit $LASTEXITCODE
} catch { Write-Error $_; exit 1 }
`], {cwd: source, env: buildEnv, stdio: 'inherit'});
        prepared.build_exit_code = built.status;
        if (built.status !== 0) {
            if (cached && !validation && git(source, ['status', '--porcelain']) === sourceStatus) {
                const cppSmoke = execute('wsl.exe', ['--exec', `${prepared.arguments.Z3InstallDir}/bin/z3`, '-in'],
                    {cwd: source, env: buildEnv, encoding: 'utf8', timeout: 30000, maxBuffer: 1024 * 1024,
                        input: '(assert false)\n(check-sat)\n'});
                if (cppSmoke.status === 0 && String(cppSmoke.stdout).trim() === 'unsat') {
                    buildCache('snapshot', ['--cpp-only']);
                    console.log('Preserved smoke-tested C++ build only; full checker verification remains failed.');
                }
            }
            throw new Error(`${validation ? 'Candidate validation' : 'Native build preparation'} failed; see ${path.basename(buildEnv.SWARM_BUILD_LOG)}`);
        }
        if (!fs.lstatSync(prepared.checker_windows).isFile()) throw new Error('Prepared checker is not a regular file');
        const smoke = execute('wsl.exe', ['--exec', prepared.checker_wsl, '--interactive', '--diagnostics'],
            {cwd: source, env: buildEnv, encoding: 'utf8', timeout: 30000, maxBuffer: 1024 * 1024,
                input: '(declare-const x Bool)\n(assert x)\n(assert (not x))\n(check-sat)\n'});
        fs.writeFileSync(path.join(output, validation ? 'validation-smoke.log' : 'preparation-smoke.log'),
            `${smoke.stdout || ''}\n${smoke.stderr || ''}`);
        const verdict = String(smoke.stdout || '').replace(/\r/g, '').trim().split('\n')
            .filter(line => !line.startsWith('; proof-stats ')).join('\n');
        if (smoke.status !== 0 || verdict !== 'unsat\n; proof-check ACCEPT' ||
            /^obligation\t/m.test(smoke.stderr || '')) throw new Error('Prepared checker failed the obligation-free interactive smoke test');
        if (git(source, ['status', '--porcelain']) !== sourceStatus) throw new Error('Build preparation modified the source checkout');
        if (validation && prepared.patch_sha256 !== candidateDigest(source, task.source_sha))
            throw new Error('Candidate changed during verification');
        if (cached) {
            prepared.build_cache = cached;
            console.log(`Native baseline snapshot ${cached.restored ? 'restored from immutable receipt' : 'miss; cold build saved for later rounds'}.`);
            if (!validation) buildCache('snapshot');
        }
        prepared.ready = true;
    } catch (error) {
        prepared.error = error.message;
        if (validation) {
            fs.appendFileSync(path.join(output, 'report.md'),
                `\n\n## Candidate validation failed after inference\n\n${error.message}\n\nSee validation-preparation.json and validation-build.log.\n`);
        } else {
            fs.writeFileSync(path.join(output, 'report.md'),
                `BLOCKED before inference: ${error.message}\n\nSee preparation.json and preparation-build.log.\n`);
        }
        throw error;
    } finally {
        prepared.finished_at = new Date().toISOString();
        if (validation) task.prepared_validation = prepared;
        else task.prepared_checker = prepared;
        fs.writeFileSync(manifest, JSON.stringify(prepared, null, 2));
        fs.writeFileSync(taskFile, JSON.stringify(task, null, 2));
    }
    return prepared;
}

function finalize({root, source, outcome}) {
    const task = JSON.parse(readSmall(path.join(root, 'task.json')));
    const output = path.join(root, 'output');
    let hasPatch = task.waiting_for_integration;
    let error = null;
    try {
        if (!task.waiting_for_integration) {
            const untracked = git(source, ['ls-files', '--others', '--exclude-standard', '-z']).split('\0').filter(Boolean);
            if (untracked.some(name => !allowedFile(name))) throw new Error('Out-of-scope untracked files; no patch exported');
            for (const name of untracked) {
                const stat = fs.lstatSync(path.join(source, name));
                if (!stat.isFile() || stat.size > 1024 * 1024) throw new Error('Nonregular or oversized new source');
            }
            if (untracked.length) git(source, ['add', '--intent-to-add', '--', ...untracked]);
            const changed = git(source, ['diff', '--name-only', '-z', task.source_sha]).split('\0').filter(Boolean);
            if (changed.some(name => !allowedFile(name))) throw new Error('Out-of-scope source edits; no patch exported');
            for (const name of changed) {
                const file = path.join(source, name);
                if (fs.existsSync(file) && !fs.lstatSync(file).isFile()) throw new Error('Nonregular changed source');
            }
            const patch = git(source, ['diff', '--binary', task.source_sha, '--', 'fstar']);
            if (Buffer.byteLength(patch) > 3 * 1024 * 1024) throw new Error('Patch exceeds 3 MiB');
            if (patch) {
                fs.writeFileSync(path.join(output, 'change.patch'), patch);
                hasPatch = true;
            }
        }
    } catch (e) { error = e.message; }
    if (!fs.existsSync(path.join(output, 'report.md')))
        fs.writeFileSync(path.join(output, 'report.md'), `Incomplete: agent step ${outcome}; no handoff was produced.\n`);
    // Agent claims are deliberately not promoted to an independently verified verdict.
    const handoff = {lane: task.lane, runner: task.runner, source_sha: task.source_sha,
        fingerprint: task.fingerprint, has_patch: hasPatch, agent_outcome: outcome, repair_target: task.repair_target,
        status: task.waiting_for_integration ? 'awaiting-integration' : error ? 'rejected' : hasPatch ? 'candidate' : 'no-patch',
        error, finished_at: new Date().toISOString(), evidence: task.evidence,
        prepared_checker: task.prepared_checker};
    fs.writeFileSync(path.join(output, 'handoff.json'), JSON.stringify(handoff, null, 2));
    if (error) throw new Error(error);
    return handoff;
}

function run({root, source, cli, probe = false, execute = spawnSync}) {
    const savedTask = JSON.parse(readSmall(path.join(root, 'task.json')) || 'null');
    if (savedTask?.mode === 'prepare') throw new Error('Preparation-only tasks cannot run inference');
    const task = probe ? null : savedTask;
    if (!probe && !task) throw new Error('Missing worker task; no inference started');
    if (task?.waiting_for_integration) return 0;
    if (task && (!task.prepared_checker?.ready || task.prepared_checker.source_sha !== task.source_sha ||
        !fs.existsSync(task.prepared_checker.checker_windows)))
        throw new Error('Native checker preparation did not pass; no inference started');
    const output = path.join(root, probe ? 'probe' : 'output');
    fs.mkdirSync(output, {recursive: true});
    const flags = ['--disable-builtin-mcps'];
    if (probe) flags.push('--no-custom-instructions');
    else flags.push('--autopilot', '--max-autopilot-continues', '2',
        '--allow-all-tools', '--allow-all-paths', '--allow-all-urls',
        '--deny-tool', 'shell(git push)', '--deny-tool', 'shell(gh)', '--deny-tool', 'task');
    const env = trustedGitEnvironment(source, {...process.env,
        CMAKE_BUILD_PARALLEL_LEVEL: String(task?.build_jobs || 1),
        COPILOT_TASK_WAIT_TIMEOUT_SECONDS: '60'});
    delete env.GH_TOKEN;
    delete env.GITHUB_TOKEN;
    // An empty Actions secret must not mask a runner account's existing Copilot login.
    if (!env.COPILOT_GITHUB_TOKEN) delete env.COPILOT_GITHUB_TOKEN;
    const started = Date.now(), limit = task?.credits || 30;
    const milliseconds = (probe ? 5 : 40) * 60000;
    const directory = probe ? output : path.join(output, 'attempts', '1');
    fs.mkdirSync(directory, {recursive: true});
    const prompt = probe ? 'Reply with READY. Do not use any tools.' : readSmall(path.join(root, 'prompt.txt')) +
        `\nUse one session with at most ${limit} AI credits and 40 minutes SHARED across all repair strategies and autopilot continuations. ` +
        'If the first strategy produces no candidate, try up to two follow-on strategies on the SAME pinned benchmark within the remaining budget. ' +
        'Do not repeat an unsuccessful approach. Preserve each strategy, evidence, and outcome in report.md and investigation.md. ' +
        'Stop when a candidate is ready for independent validation, three strategies are exhausted, or only five minutes remain for the handoff.\n';
    const args = ['-p', prompt, ...flags, '--max-ai-credits', String(limit),
        '--usage-output-file', path.join(directory, 'usage.json')];
    const log = fs.openSync(path.join(directory, 'agent.log'), 'w');
    let result;
    try { result = execute(cli, args, {cwd: source, env, timeout: milliseconds, stdio: ['ignore', log, log]}); }
    finally { fs.closeSync(log); }
    for (const name of ['report.md', 'rule-investigation.json', 'investigation.md']) {
        const text = readSmall(path.join(output, name));
        if (text) fs.writeFileSync(path.join(directory, name), text);
    }
    if (probe) return result.status ?? 1;
    const usage = JSON.parse(readSmall(path.join(directory, 'usage.json')) || 'null');
    if (usage?.aiCreditsStatus !== 'complete' || !Number.isSafeInteger(usage.totalNanoAiu) || usage.totalNanoAiu < 0)
        throw new Error('Missing complete actual AI usage; refusing further attempts');
    const spent = usage.totalNanoAiu / 1e9;
    const attempts = [{number: 1, credits: spent, exit_code: result.status,
        elapsed_seconds: Math.round((Date.now() - started) / 1000)}];
    fs.writeFileSync(path.join(output, 'aggregate-usage.json'), JSON.stringify({credits: spent, soft_limit: limit, attempts}, null, 2));
    fs.copyFileSync(path.join(directory, 'usage.json'), path.join(output, 'usage.json'));
    console.log(`Repair session: exit ${result.status}; aggregate ${spent.toFixed(5)}/${limit} AI credits.`);
    if (result.error) throw result.error;
    return result.status ?? 1;
}

if (require.main === module) {
    try {
        const {SWARM_ROOT: root, SWARM_SOURCE: source} = process.env;
        const command = process.argv[2];
        if (command === 'init') {
            const task = initialize({root, source, lane: process.env.SWARM_LANE,
            focus: process.env.SWARM_FOCUS, runner: process.env.RUNNER_NAME,
            plan: JSON.parse(readSmall(path.join(root, 'plan.json'))), promptFile: process.env.SWARM_PROMPT});
            if (process.env.GITHUB_OUTPUT) fs.appendFileSync(process.env.GITHUB_OUTPUT,
                `waiting-for-integration=${task.waiting_for_integration}\n`);
        }
        else if (command === 'wsl-init' || command === 'wsl-clean')
            wslWorkspace({action: command === 'wsl-init' ? 'create' : 'cleanup'});
        else if (command === 'prepare' || command === 'validate')
            prepareChecker({root, source, validation: command === 'validate'});
        else if (command === 'finish') finalize({root, source, outcome: process.env.AGENT_OUTCOME});
        else if (command === 'progress') recordProgress({root});
        else if (command === 'run' || command === 'probe')
            process.exitCode = run({root, source, cli: process.env.SWARM_CLI, probe: command === 'probe'});
        else throw new Error('Unknown worker command');
    } catch (error) { console.error(error.message); process.exitCode = 1; }
}

module.exports = {allowedFile, candidateDigest, fingerprint, initialize, finalize, prepareChecker, trustedGitEnvironment, compareReplays, recordProgress, wslWorkspace, run};
