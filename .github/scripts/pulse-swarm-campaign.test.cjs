const test = require('node:test');
const assert = require('node:assert/strict');
const {advanceCampaign} = require('./pulse-swarm-campaign.cjs');

function fixture() {
    const sha = 'a'.repeat(40), calls = [];
    const context = {repo: {owner: 'Z3Prover', repo: 'z3'}, ref: 'refs/heads/feat/fstar-independent-proof-checker', sha, runId: 42};
    const report = {run_id: 42, attempt: Number(process.env.GITHUB_RUN_ATTEMPT || 1), control_sha: sha, source_sha: sha, generator_sha: sha,
        lanes: [1,2,3,4].map(i => ({id: `fstar-${i}`, baseline: {scope_complete: true, cases: [{status: 'PARTIAL'}]}, outcome: {validation_passed: false}}))};
    const jobs = report.lanes.map(l => ({name: `swarm / ${l.id} on fixture`, steps: [
        'Prepare verified native checker without inference', 'Scan the assigned scope and pin one reproducible PARTIAL benchmark',
        'Improve and test the checker'].map(name => ({name, conclusion: 'success'}))}));
    const github = {rest: {repos: {getCommit: async () => ({data: {sha}})}, actions: {
        listWorkflowRuns: async () => ({data: {workflow_runs: [{id: 42}]}}),
        createWorkflowDispatch: async args => calls.push(args),
    }}};
    return {github, context, report, jobs, sourceSha: sha, calls};
}

test('campaign repeats pinned upstream work only when real preparation/reproduction gates passed', async () => {
    const f = fixture();
    assert.equal((await advanceCampaign(f)).status, 'queued-next-round');
    assert.equal(f.calls[0].inputs.repeat_until_complete, 'true');
    assert.equal(f.calls[0].inputs.expected_control_sha, f.context.sha);
    assert.equal(f.calls[0].ref, 'feat/fstar-independent-proof-checker');
});

test('campaign pauses for build failures, missing baselines and verified integration candidates', async () => {
    for (const mode of ['build', 'missing', 'missing-outcome', 'missing-agent-step', 'candidate']) {
        const f = fixture();
        if (mode === 'build') f.jobs[0].steps[0].conclusion = 'failure';
        if (mode === 'missing') f.report.lanes[0].baseline = null;
        if (mode === 'missing-outcome') f.report.lanes[0].outcome = null;
        if (mode === 'missing-agent-step') f.jobs[0].steps.pop();
        if (mode === 'candidate') f.report.lanes[0].outcome.validation_passed = true;
        assert.equal((await advanceCampaign(f)).status, 'paused'); assert.equal(f.calls.length, 0);
    }
});

test('no PARTIAL is not completion when traces are unknown, timed out or rejected', async () => {
    for (const status of ['UNKNOWN', 'TIMEOUT', 'REJECT', 'ACCEPT']) {
        const f = fixture();
        for (const lane of f.report.lanes) lane.baseline.cases[0].status = status;
        assert.equal((await advanceCampaign(f)).status, status === 'ACCEPT' ? 'complete' : 'paused');
        assert.equal(f.calls.length, 0);
    }
});

test('campaign refuses ref drift, duplicate rounds and changed control heads', async () => {
    const f = fixture(); f.context.repo.owner = 'other'; await assert.rejects(advanceCampaign(f), /pinned upstream/);
    for (const status of ['in_progress', 'queued', 'waiting', 'pending', 'requested']) {
        const active = fixture();
        active.github.rest.actions.listWorkflowRuns = async args => ({data: {workflow_runs: args.status === status ? [{id: 43}] : []}});
        assert.equal((await advanceCampaign(active)).reason, 'another-round-is-active-or-queued');
        assert.equal(active.calls.length, 0);
    }
    const changed = fixture(); changed.github.rest.repos.getCommit = async () => ({data: {sha: 'b'.repeat(40)}});
    assert.equal((await advanceCampaign(changed)).reason, 'control-revision-changed');
});

test('a successfully integrated candidate advances both pins, but drift or an unrelated integration cannot resume', async () => {
    const f = fixture();
    f.report.lanes[0].outcome.validation_passed = true;
    f.integratedSha = 'b'.repeat(40);
    f.github.rest.repos.getCommit = async () => ({data: {sha: f.integratedSha}});
    assert.equal((await advanceCampaign(f)).status, 'queued-next-round');
    assert.equal(f.calls[0].inputs.expected_source_sha, f.integratedSha);
    assert.equal(f.calls[0].inputs.expected_control_sha, f.integratedSha);
    f.github.rest.repos.getCommit = async () => ({data: {sha: 'c'.repeat(40)}});
    assert.equal((await advanceCampaign(f)).reason, 'control-revision-changed');
    assert.equal(f.calls.length, 1);
    f.report.lanes[0].outcome.validation_passed = false;
    await assert.rejects(advanceCampaign(f), /Unexpected integration/);
});
