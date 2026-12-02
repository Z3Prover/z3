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

function initialize({root, source, lane, focus, runner, plan, promptFile}) {
    if (!/^(qfbv|qfff|general|fstar-[1-4])$/.test(lane)) throw new Error('Invalid worker lane');
    if (git(source, ['rev-parse', 'HEAD']).trim() !== plan.source_sha)
        throw new Error('Worker source does not match pinned plan');
    const output = path.join(root, 'output');
    fs.mkdirSync(output, {recursive: true});
    const task = {...plan, lane, focus, runner, fingerprint: fingerprint(plan),
        build_jobs: Math.max(1, Math.min(24, os.availableParallelism() - 2)),
        source_directory: source, evidence_directory: path.join(root, 'evidence'),
        corpus_directory: path.join(process.env.GITHUB_WORKSPACE || path.dirname(source), 'pulse-corpus'),
        previous_directory: path.join(root, 'previous'), output_directory: output,
        build_directory: path.join(root, 'build')};
    if (process.env.SWARM_FSTAR) task.fstar_executable = process.env.SWARM_FSTAR;
    const shard = /^fstar-([1-4])$/.exec(lane);
    if (shard) {
        const files = git(source, ['ls-files', '--stage', '-z', '--', 'fstar/benchmarks/fstar-build'])
            .split('\0').filter(line => line.endsWith('.smt2')).map(line => {
                const match = /^100644 ([a-f0-9]{40}) 0\t(.+)$/.exec(line);
                if (!match) throw new Error('Invalid benchmark index entry');
                return {git_path: match[2], git_blob: match[1],
                    source_path: path.join(source, ...match[2].split('/'))};
            }).sort((a, b) => a.git_path < b.git_path ? -1 : a.git_path > b.git_path ? 1 : 0);
        if (files.length < 4) throw new Error('Missing vendored F* benchmark inputs');
        task.benchmark_shard = Number(shard[1]) - 1;
        task.benchmark_shards = 4;
        const inputs = files.filter((_, index) => index % 4 === task.benchmark_shard);
        task.benchmark_input_count = inputs.length;
        task.benchmark_selection = path.join(output, 'benchmark-selection.json');
        fs.writeFileSync(task.benchmark_selection, JSON.stringify({source_sha: plan.source_sha,
            shard: task.benchmark_shard, shards: 4, total_inputs: files.length, inputs}, null, 2));
    }
    let previous;
    const previousText = readSmall(path.join(root, 'previous', 'handoff.json'));
    if (previousText) previous = JSON.parse(previousText);
    task.waiting_for_integration = previous?.lane === lane &&
        previous?.fingerprint === task.fingerprint && previous?.has_patch === true;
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

function allowedFile(name) {
    return /^fstar\/(?:[A-Za-z0-9_.-]+\/)*[A-Za-z0-9_.-]+\.(?:fst|fsti|ml|mli|py|ps1|json|smt2|md)$/.test(name) &&
        !name.startsWith('fstar/benchmarks/fstar-build/') &&
        !name.split('/').some(part => part === '..' || part === '.git');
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
        fingerprint: task.fingerprint, has_patch: hasPatch, agent_outcome: outcome,
        status: task.waiting_for_integration ? 'awaiting-integration' : error ? 'rejected' : hasPatch ? 'candidate' : 'no-patch',
        error, finished_at: new Date().toISOString(), evidence: task.evidence};
    fs.writeFileSync(path.join(output, 'handoff.json'), JSON.stringify(handoff, null, 2));
    if (error) throw new Error(error);
    return handoff;
}

function run({root, source, cli, probe = false}) {
    const task = probe ? null : JSON.parse(readSmall(path.join(root, 'task.json')));
    if (task?.waiting_for_integration) return 0;
    const output = path.join(root, probe ? 'probe' : 'output');
    fs.mkdirSync(output, {recursive: true});
    const args = ['-p', probe ? 'Reply with READY. Do not use any tools.' : readSmall(path.join(root, 'prompt.txt')),
        '--disable-builtin-mcps', '--max-ai-credits', String(task?.credits || 30),
        '--usage-output-file', path.join(output, 'usage.json')];
    if (probe) args.push('--no-custom-instructions');
    else args.push('--allow-all-tools', '--allow-all-paths', '--allow-all-urls',
        '--deny-tool', 'shell(git push)', '--deny-tool', 'shell(gh)', '--deny-tool', 'task');
    const env = trustedGitEnvironment(source, {...process.env,
        CMAKE_BUILD_PARALLEL_LEVEL: String(task?.build_jobs || 1),
        COPILOT_TASK_WAIT_TIMEOUT_SECONDS: '60'});
    delete env.GH_TOKEN;
    delete env.GITHUB_TOKEN;
    // An empty Actions secret must not mask a runner account's existing Copilot login.
    if (!env.COPILOT_GITHUB_TOKEN) delete env.COPILOT_GITHUB_TOKEN;
    const log = fs.openSync(path.join(output, 'agent.log'), 'w');
    let result;
    try {
        result = spawnSync(cli, args, {cwd: source, env, stdio: ['ignore', log, log]});
    } finally { fs.closeSync(log); }
    console.log(`Copilot exited ${result.status ?? 'without a status'}; details are in the lane artifact.`);
    if (result.error) throw result.error;
    return result.status ?? 1;
}

if (require.main === module) {
    try {
        const {SWARM_ROOT: root, SWARM_SOURCE: source} = process.env;
        const command = process.argv[2];
        if (command === 'init') initialize({root, source, lane: process.env.SWARM_LANE,
            focus: process.env.SWARM_FOCUS, runner: process.env.RUNNER_NAME,
            plan: JSON.parse(readSmall(path.join(root, 'plan.json'))), promptFile: process.env.SWARM_PROMPT});
        else if (command === 'finish') finalize({root, source, outcome: process.env.AGENT_OUTCOME});
        else if (command === 'run' || command === 'probe')
            process.exitCode = run({root, source, cli: process.env.SWARM_CLI, probe: command === 'probe'});
        else throw new Error('Unknown worker command');
    } catch (error) { console.error(error.message); process.exitCode = 1; }
}

module.exports = {allowedFile, fingerprint, initialize, finalize, trustedGitEnvironment};
