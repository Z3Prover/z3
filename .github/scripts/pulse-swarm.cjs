const fs = require('node:fs');
const path = require('node:path');

const producers = [
    {repository: 'Z3Prover/z3', workflow: 'pulse-checker-regressions.yml', kind: 'regressions'},
    {repository: 'Z3Prover/z3', workflow: 'pulse-checker-build.yml', kind: 'build'},
    {repository: 'Z3Prover/z3', workflow: 'pulse-checker-full.yml', kind: 'full'},
];

function repo(fullName) {
    if (!/^[\w.-]+\/[\w.-]+$/.test(fullName)) throw new Error('Invalid repository');
    const [owner, repo] = fullName.split('/');
    return {owner, repo};
}

function selectReport(run, artifacts, kind) {
    const name = kind === 'regressions' ? `pulse-checker-report-${run.id}-${run.run_attempt}`
        : kind === 'cherry' ? `pulse-checker-cherry-report-${run.id}-${run.run_attempt}`
        : `pulse-checker-${kind}-report`;
    const matches = artifacts.filter(a => a.name === name && !a.expired &&
        a.size_in_bytes <= 100 * 1024 * 1024 &&
        Date.parse(a.created_at) >= Date.parse(run.run_started_at));
    if (matches.length > 1) throw new Error('Ambiguous producer attempt');
    return matches[0];
}

async function prepare({github, context, core, config, directory, mode = 'work', sourceSha}) {
    if (![config.repository, config.execution_repository].includes(`${context.repo.owner}/${context.repo.repo}`))
        throw new Error('Swarm control runs only upstream or on its configured execution backend');
    const source = repo(config.source_repository);
    if (!['work', 'prepare'].includes(mode)) throw new Error('Invalid plan mode');
    if (sourceSha !== undefined && !/^[a-f0-9]{40}$/.test(sourceSha))
        throw new Error('Authorized work source requires an immutable revision');
    const sourceRef = mode === 'prepare' ? context.sha : sourceSha ?? config.source_ref;
    if (mode === 'prepare' && !/^[a-f0-9]{40}$/.test(sourceRef || ''))
        throw new Error('Preparation requires a pinned dispatch revision');
    const {data: commit} = await github.rest.repos.getCommit({...source, ref: sourceRef});
    if (!/^[a-f0-9]{40}$/.test(commit.sha) ||
        ((mode === 'prepare' || sourceSha !== undefined) && commit.sha !== sourceRef))
        throw new Error('Invalid source revision');
    const {data: corpus} = await github.rest.repos.getCommit({owner: 'Z3Prover', repo: 'z3test', ref: 'master'});
    if (!/^[a-f0-9]{40}$/.test(corpus.sha)) throw new Error('Invalid public benchmark corpus revision');
    const evidence = [];
    for (const producer of mode === 'prepare' ? [] : producers) {
        const target = repo(producer.repository);
        const runs = [];
        for (const status of ['success', 'failure']) {
            const {data} = await github.rest.actions.listWorkflowRuns({
                ...target, workflow_id: producer.workflow, status, per_page: 5,
            });
            runs.push(...data.workflow_runs);
        }
        runs.sort((a, b) => Date.parse(b.created_at) - Date.parse(a.created_at));
        for (const run of runs.slice(0, 5)) {
            const artifacts = await github.paginate(github.rest.actions.listWorkflowRunArtifacts,
                {...target, run_id: run.id, per_page: 100});
            const artifact = selectReport(run, artifacts, producer.kind);
            if (!artifact) continue;
            evidence.push({...producer, run_id: run.id, attempt: run.run_attempt,
                head_sha: run.head_sha, url: run.html_url, artifact_id: artifact.id,
                artifact_name: artifact.name});
            if (producer.kind === 'regressions') {
                const cherry = selectReport(run, artifacts, 'cherry');
                if (cherry) evidence.push({...producer, kind: 'cherry', run_id: run.id,
                    attempt: run.run_attempt, head_sha: run.head_sha, url: run.html_url,
                    artifact_id: cherry.id, artifact_name: cherry.name});
            }
            break;
        }
    }
    const task = {mode, source_repository: config.source_repository, source_ref: sourceRef,
        source_sha: commit.sha, evidence, credits: mode === 'prepare' ? 0 : config.credits_per_worker,
        corpus_repository: 'Z3Prover/z3test', corpus_sha: corpus.sha, sample_seed: 'pulse-swarm-v1',
        copilot_version: config.copilot_version, created_at: new Date().toISOString()};
    fs.mkdirSync(directory, {recursive: true});
    fs.writeFileSync(path.join(directory, 'plan.json'), JSON.stringify(task, null, 2));
    await core.summary.addHeading('Pulse checker swarm').addRaw(
        `Pinned source: ${config.source_repository}@${commit.sha}\n\n` +
        evidence.map(e => `- [${e.kind}, attempt ${e.attempt}](${e.url})`).join('\n')
    ).write();
    return task;
}

async function workerMatrix({github, context, core, config, task}) {
    if (`${context.repo.owner}/${context.repo.repo}` !== config.execution_repository)
        throw new Error('Workers run only in the configured execution repository');
    if (!/^[a-f0-9]{40}$/.test(task.source_sha) || !/^[a-f0-9]{40}$/.test(task.corpus_sha) ||
        task.corpus_repository !== 'Z3Prover/z3test' || !Array.isArray(task.evidence) ||
        task.source_repository !== config.source_repository ||
        !['work', 'prepare'].includes(task.mode || 'work') ||
        task.credits !== (task.mode === 'prepare' ? 0 : config.credits_per_worker) ||
        !Number.isFinite(Date.parse(task.created_at)) ||
        Math.abs(Date.now() - Date.parse(task.created_at)) > 2 * 3600000)
        throw new Error('Invalid or stale upstream plan');
    const history = task.mode === 'prepare' ? [] : (await github.rest.actions.listWorkflowRuns({
        ...context.repo, workflow_id: 'pulse-swarm-workers.yml', status: 'completed', per_page: 20,
    })).data.workflow_runs;
    const previous = new Map();
    for (const run of history.filter(r => r.id !== context.runId).slice(0, 5)) {
        const artifacts = await github.paginate(github.rest.actions.listWorkflowRunArtifacts,
            {...context.repo, run_id: run.id, per_page: 100});
        for (const lane of config.lanes) {
            const artifact = artifacts.find(a => a.name === `pulse-swarm-result-${lane.id}` && !a.expired);
            if (artifact && !previous.has(lane.id)) previous.set(lane.id, {run: run.id, id: artifact.id});
        }
        if (previous.size === config.lanes.length) break;
    }
    const matrix = {include: config.lanes.map(lane => ({...lane,
        previous_run: previous.get(lane.id)?.run || '',
        previous_artifact: previous.get(lane.id)?.id || '',
    }))};
    core.setOutput('matrix', JSON.stringify(matrix));
    core.setOutput('source-sha', task.source_sha);
    core.setOutput('corpus-sha', task.corpus_sha);
    core.setOutput('copilot-version', task.copilot_version);
    for (const producer of [...producers, {kind: 'cherry'}]) {
        const item = task.evidence.find(e => e.kind === producer.kind);
        core.setOutput(`${producer.kind}-run`, String(item?.run_id || ''));
        core.setOutput(`${producer.kind}-artifact`, String(item?.artifact_id || ''));
    }
    return matrix;
}

async function acceptedArchive({github, context, config, lane}) {
    if (`${context.repo.owner}/${context.repo.repo}` !== config.execution_repository ||
        !config.lanes.some(item => item.id === lane)) throw new Error('Invalid ACCEPT archive scope');
    const name = `pulse-swarm-accepted-${lane}`;
    const {data} = await github.rest.actions.listArtifactsForRepo({...context.repo, name, per_page: 10});
    const candidates = data.artifacts.filter(a => a.name === name && !a.expired &&
        a.size_in_bytes <= 2 * 1024 * 1024 && Number.isSafeInteger(a.id) && a.id > 0 &&
        a.workflow_run?.head_branch === config.source_ref &&
        Number.isSafeInteger(a.workflow_run.repository_id) && a.workflow_run.repository_id > 0 &&
        a.workflow_run.repository_id === a.workflow_run.head_repository_id &&
        Number.isSafeInteger(a.workflow_run.id)).sort((a, b) => b.id - a.id);
    for (const artifact of candidates) {
        const {data: run} = await github.rest.actions.getWorkflowRun({...context.repo,
            run_id: artifact.workflow_run.id});
        if (run.id === artifact.workflow_run.id && run.path === '.github/workflows/pulse-swarm-workers.yml' &&
            run.head_branch === config.source_ref && ['workflow_dispatch', 'schedule'].includes(run.event))
            return {run: run.id, artifact: artifact.id};
    }
    return {run: '', artifact: ''};
}

module.exports = {prepare, workerMatrix, selectReport, acceptedArchive};
