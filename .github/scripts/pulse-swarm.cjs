const fs = require('node:fs');
const path = require('node:path');

const producers = [
    {repository: 'Z3Prover/bench', workflow: 'pulse-checker-regressions.yml', kind: 'bench'},
    {repository: 'Z3Prover/z3', workflow: 'pulse-checker-build.yml', kind: 'build'},
    {repository: 'Z3Prover/z3', workflow: 'pulse-checker-full.yml', kind: 'full'},
];

function repo(fullName) {
    if (!/^[\w.-]+\/[\w.-]+$/.test(fullName)) throw new Error('Invalid repository');
    const [owner, repo] = fullName.split('/');
    return {owner, repo};
}

function selectReport(run, artifacts, kind) {
    const name = kind === 'bench' ? `pulse-checker-report-${run.id}-${run.run_attempt}`
        : `pulse-checker-${kind}-report`;
    const matches = artifacts.filter(a => a.name === name && !a.expired &&
        a.size_in_bytes <= 100 * 1024 * 1024 &&
        Date.parse(a.created_at) >= Date.parse(run.run_started_at));
    if (matches.length > 1) throw new Error('Ambiguous producer attempt');
    return matches[0];
}

async function prepare({github, context, core, config, directory}) {
    if (![config.repository, config.execution_repository].includes(`${context.repo.owner}/${context.repo.repo}`))
        throw new Error('Swarm control runs only upstream or on its configured execution backend');
    const source = repo(config.source_repository);
    const {data: commit} = await github.rest.repos.getCommit({...source, ref: config.source_ref});
    if (!/^[a-f0-9]{40}$/.test(commit.sha)) throw new Error('Invalid source revision');
    const evidence = [];
    for (const producer of producers) {
        const target = repo(producer.repository);
        const {data} = await github.rest.actions.listWorkflowRuns({
            ...target, workflow_id: producer.workflow, status: 'completed', per_page: 30,
        });
        for (const run of data.workflow_runs.filter(r => ['success', 'failure'].includes(r.conclusion)).slice(0, 5)) {
            const artifacts = await github.paginate(github.rest.actions.listWorkflowRunArtifacts,
                {...target, run_id: run.id, per_page: 100});
            const artifact = selectReport(run, artifacts, producer.kind);
            if (!artifact) continue;
            evidence.push({...producer, run_id: run.id, attempt: run.run_attempt,
                head_sha: run.head_sha, url: run.html_url, artifact_id: artifact.id,
                artifact_name: artifact.name});
            break;
        }
    }
    if (!evidence.some(e => e.kind === 'bench'))
        throw new Error('No retained Pulse benchmark report; refusing evidence-free hourly agents');
    const task = {source_repository: config.source_repository, source_ref: config.source_ref,
        source_sha: commit.sha, evidence, credits: config.credits_per_worker,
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
    if (!/^[a-f0-9]{40}$/.test(task.source_sha) || !Array.isArray(task.evidence) ||
        task.source_repository !== config.source_repository ||
        task.credits !== config.credits_per_worker ||
        !Number.isFinite(Date.parse(task.created_at)) ||
        Math.abs(Date.now() - Date.parse(task.created_at)) > 2 * 3600000)
        throw new Error('Invalid or stale upstream plan');
    const {data: history} = await github.rest.actions.listWorkflowRuns({
        ...context.repo, workflow_id: 'pulse-swarm-workers.yml', status: 'completed', per_page: 20,
    });
    const previous = new Map();
    for (const run of history.workflow_runs.filter(r => r.id !== context.runId).slice(0, 5)) {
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
    core.setOutput('copilot-version', task.copilot_version);
    for (const producer of producers) {
        const item = task.evidence.find(e => e.kind === producer.kind);
        core.setOutput(`${producer.kind}-run`, String(item?.run_id || ''));
        core.setOutput(`${producer.kind}-artifact`, String(item?.artifact_id || ''));
    }
    return matrix;
}

module.exports = {prepare, workerMatrix, selectReport};
