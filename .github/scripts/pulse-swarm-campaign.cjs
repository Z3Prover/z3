const branch = 'feat/fstar-independent-proof-checker';
const workflow = 'pulse-swarm-workers.yml';
const preparation = 'Prepare verified native checker without inference';
const scan = 'Scan the assigned scope and pin one reproducible PARTIAL benchmark';

async function advanceCampaign({github, context, report, jobs, sourceSha, integratedSha = ''}) {
    const repo = {owner: 'Z3Prover', repo: 'z3'};
    if (context.repo.owner !== repo.owner || context.repo.repo !== repo.repo ||
        context.ref !== `refs/heads/${branch}` || !/^[a-f0-9]{40}$/.test(context.sha) ||
        report.run_id !== context.runId || report.attempt !== Number(process.env.GITHUB_RUN_ATTEMPT || 1) ||
        report.control_sha !== context.sha || report.source_sha !== sourceSha ||
        report.generator_sha !== context.sha)
        throw new Error('Campaign evidence does not match this pinned upstream dispatch');
    const pause = reason => ({status: 'paused', reason});
    if (report.lanes.length !== 4 || report.lanes.some(l => !l.baseline || !l.outcome)) return pause('missing-analysis-evidence');
    for (const lane of report.lanes) {
        const job = jobs.find(j => j.name.includes(`${lane.id} on `));
        if (![preparation, scan].every(name => job?.steps?.some(s => s.name === name && s.conclusion === 'success')))
            return pause('preparation-or-reproduction-failed');
        const agent = job.steps.find(s => s.name === 'Improve and test the checker');
        if (!agent || !['success', 'skipped'].includes(agent.conclusion)) return pause('inference-failed-or-missing');
    }
    const candidates = report.lanes.some(l => l.outcome?.validation_passed);
    if (candidates && !/^[a-f0-9]{40}$/.test(integratedSha)) return pause('verified-candidate-awaits-integration');
    if (integratedSha && (!candidates || integratedSha === context.sha))
        throw new Error('Unexpected integration revision');
    const nextControl = integratedSha || context.sha;
    const nextSource = integratedSha || sourceSha;
    const partial = report.lanes.some(l => l.baseline.cases.some(c => c.status === 'PARTIAL'));
    if (!partial) return report.lanes.every(l => l.baseline.scope_complete &&
        l.baseline.cases.every(c => ['ACCEPT', 'NO_UNSAT'].includes(c.status)))
        ? {status: 'complete', reason: 'complete-scopes-without-partial-or-rejected-proofs'}
        : pause('unresolved-traces-without-reproducible-partial');
    const {data: head} = await github.rest.repos.getCommit({...repo, ref: branch});
    if (head.sha !== nextControl) return pause('control-revision-changed');
    for (const status of ['in_progress', 'queued', 'waiting', 'pending', 'requested']) {
        const {data} = await github.rest.actions.listWorkflowRuns({...repo, workflow_id: workflow,
            branch, status, per_page: 10});
        if (data.workflow_runs.length === 10 || data.workflow_runs.some(r => r.id !== context.runId))
            return pause('another-round-is-active-or-queued');
    }
    await github.rest.actions.createWorkflowDispatch({...repo, workflow_id: workflow, ref: branch,
        inputs: {mode: 'work', expected_source_sha: nextSource, expected_control_sha: nextControl,
            repeat_until_complete: 'true'}});
    return {status: 'queued-next-round', source_sha: nextSource, control_sha: nextControl};
}

module.exports = {advanceCampaign};
