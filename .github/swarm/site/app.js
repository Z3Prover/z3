'use strict';

const workflow = 'pulse-swarm-workers.yml';
const refreshInterval = 5 * 60 * 1000;
let lastRefresh = 0;

function node(tag, text, className) {
    const item = document.createElement(tag);
    if (text !== undefined) item.textContent = text;
    if (className) item.className = className;
    return item;
}

function link(text, url) {
    const item = node('a', text);
    const parsed = new URL(url);
    if (parsed.protocol !== 'https:' || parsed.hostname !== 'github.com') throw new Error('Unexpected GitHub link');
    item.href = parsed.href;
    return item;
}

function statusOf(job) {
    return job.status === 'completed' ? job.conclusion || 'completed' : job.status;
}

function laneJob(jobs, lane) {
    return jobs.find(job => job.name.split(' / ').at(-1).startsWith(`${lane.id} on `));
}

function selectRounds(allRuns) {
    const runs = allRuns.filter(run => run.event !== 'push');
    const current = runs.find(run => run.status === 'in_progress') ||
        runs.find(run => run.status !== 'completed') || runs[0];
    const previous = runs.find(run => run.status === 'completed' && run.id !== current?.id);
    return {runs, current, previous};
}

function jobActivity(job) {
    const active = job.steps?.find(step => step.status === 'in_progress');
    if (active) return `Now: ${active.name}`;
    const failed = job.steps?.find(step => step.conclusion === 'failure');
    if (failed) return `Failed at: ${failed.name}`;
    return job.status === 'completed' ? 'No active swarm job; showing the last result.' :
        'Waiting for runner or earlier steps.';
}

async function api(endpoint) {
    const response = await fetch(`https://api.github.com/${endpoint}`, {
        headers: {Accept: 'application/vnd.github+json'}, cache: 'no-store',
    });
    if (!response.ok) {
        if (response.status === 403 || response.status === 429)
            throw new Error('GitHub public API limit reached. Wait before refreshing; the previous view is retained.');
        if (response.status === 404) throw new Error('Worker workflow is not deployed yet.');
        throw new Error(`GitHub returned HTTP ${response.status}`);
    }
    return response.json();
}

async function refresh() {
    if (Date.now() - lastRefresh < 30000) return;
    lastRefresh = Date.now();
    const button = document.getElementById('refresh');
    button.disabled = true;
    try {
        const response = await fetch('config.json', {cache: 'no-store'});
        if (!response.ok) throw new Error('Dashboard configuration unavailable');
        const config = await response.json();
        if (!/^[\w.-]+\/[\w.-]+$/.test(config.execution_repository)) throw new Error('Invalid execution repository');
        const source = `https://github.com/${config.repository}/tree/${config.source_ref}/.github/swarm`;
        document.getElementById('source').href = source;
        document.getElementById('actions').href = `https://github.com/${config.execution_repository}/actions/workflows/${workflow}`;
        const data = await api(`repos/${config.execution_repository}/actions/workflows/${workflow}/runs?per_page=10`);
        const {runs, current, previous} = selectRounds(data.workflow_runs);
        // Two job requests plus one run request per five minutes stay below the
        // public 60-requests/hour allowance for one open dashboard tab.
        const results = await Promise.all([current, previous].filter(Boolean).map(async run => ({
            run, jobs: (await api(`repos/${config.execution_repository}/actions/runs/${run.id}/jobs?per_page=20&filter=latest`)).jobs,
        })));
        const workers = document.getElementById('workers');
        workers.replaceChildren();
        for (const lane of config.lanes) {
            const active = laneJob(results[0]?.jobs || [], lane);
            const fallback = laneJob(results[1]?.jobs || [], lane);
            const job = active || fallback;
            const card = node('article');
            const state = job ? statusOf(job) : 'not started';
            card.append(node('span', state.replaceAll('_', ' '), `badge ${state}`),
                node('h3', lane.id.startsWith('fstar-') ? `F* benchmarks ${lane.id.slice(6)}` :
                    lane.id === 'general' ? 'General proofs & build blockers' : lane.id.toUpperCase()),
                node('p', lane.runner, 'machine'), node('p', lane.focus));
            if (job) {
                card.append(node('p', jobActivity(job)));
                if (!active && fallback) card.append(node('p', 'New round has not assigned this lane yet.'));
                card.append(link('View job, logs & results', job.html_url));
            } else card.append(node('p', 'No job assigned yet. Runner service availability is unknown.'));
            workers.append(card);
        }
        const history = document.getElementById('history');
        history.replaceChildren();
        if (!runs.length) history.append(node('p', 'No worker rounds yet.'));
        for (const run of runs) {
            const row = node('div', undefined, 'round');
            const state = statusOf(run);
            const time = node('time', new Date(run.created_at).toLocaleString());
            time.dateTime = run.created_at;
            row.append(link(`${run.display_title || 'Round'} #${run.run_number}, attempt ${run.run_attempt}`, run.html_url),
                node('span', state.replaceAll('_', ' '), `badge ${state}`),
                link('Reports, patches & usage', `${run.html_url}#artifacts`), time);
            history.append(row);
        }
        document.getElementById('status').textContent = `Control: ${config.repository}:${config.source_ref}. Execution backend: ${config.execution_repository}.`;
        document.getElementById('updated').textContent = `Updated ${new Date().toLocaleTimeString()}.`;
    } catch (error) {
        document.getElementById('status').textContent = `${error.message} Last successful data may be stale.`;
    } finally { button.disabled = false; }
}

if (typeof document !== 'undefined') {
    document.getElementById('refresh').addEventListener('click', refresh);
    refresh();
    setInterval(() => { if (!document.hidden) refresh(); }, refreshInterval);
}
if (typeof module !== 'undefined') module.exports = {statusOf, laneJob, selectRounds, jobActivity};
