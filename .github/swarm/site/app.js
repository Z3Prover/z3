'use strict';

const workflow = 'pulse-swarm-workers.yml';
const refreshInterval = 5 * 60 * 1000;
let lastRefresh = 0;
let liveRunId;
let analysisReport;
let progressSnapshot;
let analysisUnavailable = false;
const reportRoot = 'https://raw.githubusercontent.com/Z3Prover/z3/pulse-swarm-reports';
const {roundProgress} = typeof module !== 'undefined' ? require('./progress.js') : globalThis.PulseProgress;
const rulePages = {'nnf-pos': 'nnf-pos.html', 'nnf-neg': 'nnf-neg.html', 'quant-intro': 'quant-intro.html',
    'sk': 'sk.html', 'th-lemma': 'th-lemma.html', 'assumed:nlsat': 'assumed-nlsat.html',
    'arith/bound': 'arith-bound.html', 'rewrite': 'rewrite.html', 'arith/lp-gomory': 'arith-lp-gomory.html',
    'arith/lp-monomial-interval': 'arith-lp-monomial-interval.html'};
const ruleGuidance = {
    'quant-intro': {files: ['theories/quantifier/Z3.Quantifier.Semantics.fst', 'theories/quantifier/Z3.Quantifier.NnfReplay.fst', 'glue/proof/Z3.Proof.BinderScope.fst'],
        note: 'Inspect binder scopes, nested replay and cumulative work limits. A quantifier rule can already exist but reject this certificate shape or exhaust its work budget.'},
    'th-lemma': {files: ['glue/proof/Z3.Proof.Checker.fst', 'theories/arith/real/Z3.Arith.Real.Semantics.fst', 'theories/arith/real/Z3.Arith.Real.DivisionClause.fst'],
        note: 'This is a broad theory dispatcher, not a single missing rule. Identify the arithmetic or other theory condition from the judgement, then determine whether translation, side conditions or a semantic lemma is missing.'},
    'assumed:nlsat': {files: ['theories/arith/nonlinear/Z3.Arith.Nonlinear.Lemma.fst', 'glue/proof/Z3.Proof.Checker.fst', 'theories/arith/linear/Z3.Arith.Linear.ReplaySyntax.fst'],
        note: 'Determine which nonlinear certificate the native translation retained and whether an existing semantic checker can replay it. The external solver result itself is not a justification.'},
    'nnf-neg': {files: ['theories/quantifier/Z3.Quantifier.NnfReplay.fst', 'theories/quantifier/Z3.Quantifier.Skolem.fst'],
        note: 'Inspect the nested obligation before adding another wrapper rule. Skolem or binder conditions can leave the enclosing NNF obligation pending too.'},
    'sk': {files: ['theories/quantifier/Z3.Quantifier.SkolemSoundness.fst', 'theories/quantifier/Z3.Quantifier.DependentSkolem.fst', 'theories/quantifier/Z3.Quantifier.Skolem.fst'],
        note: 'Check witness semantics, freshness, substitution, binder scope and sorts. The diagnostic family alone does not establish which condition failed.'},
    'arith/lp-monomial-interval': {files: ['theories/arith/real/Z3.Arith.Real.Product.fst', 'theories/arith/linear/Z3.Arith.Linear.ReplaySyntax.fst'],
        note: 'Inspect nested product structure and interval/sign side conditions. Any extension needs a semantic argument and malformed/negative certificate tests.'},
};

function aggregateRules(report, filter = '') {
    const families = new Map(), needle = filter.toLowerCase();
    for (const lane of report.lanes) for (const benchmark of lane.baseline?.cases || []) {
        for (const group of benchmark.groups) {
            if (needle && !`${group.family} ${benchmark.path} ${group.shape}`.toLowerCase().includes(needle)) continue;
            if (!families.has(group.family)) families.set(group.family, {family: group.family, count: 0, examples: [], queries: new Set(), inputs: new Set()});
            const family = families.get(group.family);
            family.count += group.count;
            family.queries.add(`${benchmark.path}:${group.query}`);
            family.inputs.add(benchmark.path);
            family.examples.push({...group, path: benchmark.path, sha256: benchmark.sha256, lane: lane.id});
        }
    }
    return [...families.values()].sort((a, b) => b.count - a.count || a.family.localeCompare(b.family));
}

function sourceLink(report, filename, line) {
    const corpus = /^regressions\/fstar-checker\/[\w./-]+$/.test(filename);
    const commit = corpus ? report.corpus_sha : report.source_sha;
    if (!/^[a-f0-9]{40}$/.test(commit) || (!corpus && !/^fstar\/[\w./-]+$/.test(filename)) || filename.split('/').includes('..'))
        throw new Error('Invalid source reference');
    return `https://github.com/Z3Prover/${corpus ? 'z3test' : 'z3'}/blob/${commit}/${filename.split('/').map(encodeURIComponent).join('/')}${line ? `#L${Number(line)}` : ''}`;
}

function markAnalysis() {
    if (!analysisReport || analysisUnavailable) return;
    document.getElementById('analysis-status').textContent =
        `Analysis of run ${analysisReport.run_id}, attempt ${analysisReport.attempt}. ` +
        (liveRunId && liveRunId !== analysisReport.run_id ? 'Historical snapshot: the displayed activity is a different round. ' : '') +
        `Checker source ${analysisReport.source_sha.slice(0, 12)}; generated ${new Date(analysisReport.generated_at).toLocaleString()}. ` +
        (analysisReport.lanes.some(l => l.baseline?.origin === 'historical-backfill')
            ? 'Backfilled from retained artifacts; this round predates immutable pre-agent analysis capture.'
            : 'Baseline analysis was archived before inference.');
}

function renderRules() {
    if (!analysisReport) return;
    const root = document.getElementById('rule-analysis');
    root.replaceChildren();
    const families = aggregateRules(analysisReport, document.getElementById('rule-filter').value);
    if (!families.length) root.append(node('p', 'No matching attributed obligations. Missing diagnostics do not imply full rule coverage.'));
    for (const family of families) {
        const detail = node('details');
        detail.append(node('summary', `${family.family}: ${family.count} pending occurrences; ${family.queries.size} queries; ${family.inputs.size} inputs`));
        const guidance = ruleGuidance[family.family];
        detail.append(node('p', guidance?.note || 'No specific cause has been established. Inspect the judgement, native translation, semantic checker guards and resource limits.'));
        const files = node('p', undefined, 'evidence-links');
        if (rulePages[family.family]) {
            const report = node('a', 'Detailed rule analysis and next experiments');
            report.href = `investigations/${rulePages[family.family]}`;
            files.append(report);
        }
        for (const file of guidance?.files || ['glue/proof/Z3.Proof.Checker.fst']) files.append(link(file, sourceLink(analysisReport, `fstar/${file}`)));
        detail.append(files);
        const cases = node('div', undefined, 'rule-cases');
        for (const example of family.examples) {
            const item = node('details');
            item.append(node('summary', `${example.path.split('/').at(-1)} / query ${example.query} / node ${example.first_node} / ${example.count} pending (${example.lane})`),
                link('Pinned benchmark source', sourceLink(analysisReport, example.path)),
                node('p', `SHA-256: ${example.sha256}`, 'machine'), node('pre', example.shape));
            if (example.shape_truncated) item.append(node('p', 'Excerpt truncated; full diagnostic remains in the retained run artifact.'));
            cases.append(item);
        }
        detail.append(cases);
        root.append(detail);
    }
}

function renderProgress(report) {
    const progress = roundProgress(report, progressSnapshot);
    const ticker = document.getElementById('proof-ticker');
    ticker.replaceChildren();
    const measured = progress.measurements;
    for (const [value, label] of [
        [progress.discharged, 'pending rule obligations discharged'],
        [progress.partial_to_accept, 'complete proofs: PARTIAL to ACCEPT'],
        [measured?.accepted_queries ?? 'Not published', 'fresh ACCEPT proof queries in complete baseline inputs'],
        [progress.accepted_inputs, 'known fully ACCEPT inputs (fresh + validated reuse)'],
    ]) {
        const card = node('div');
        card.append(node('strong', String(value)), node('span', label));
        ticker.append(card);
    }
    const timing = document.getElementById('proof-timing');
    timing.replaceChildren(node('p', `${progress.rule_groups_cleared} rule-family/query groups have no remaining pending occurrences in validated candidates. ` +
        'Counts apply to this round; separate candidates are not a combined checker.'));
    if (!measured) {
        timing.append(node('p', 'Proof timing/timeout phase measurements are unavailable for this snapshot; missing data is not zero.'));
        return;
    }
    const seconds = ms => (ms / 1000).toFixed(3);
    timing.append(node('p', `${measured.phase_reported_proofs} completed proof callbacks reported phase timings: ` +
        `solve ${seconds(measured.solve_ms)} s; marshal ${seconds(measured.marshal_ms)} s; check ${seconds(measured.check_ms)} s. ` +
        `Check time includes diagnosed semantic replay, not separately emitted readable diagnostics. ` +
        `${progress.measurements_backfilled ? 'Backfilled from retained result artifacts. ' : ''}` +
        'These are summed recorded durations, not parallel campaign wall time.'),
    node('p', `${measured.timeout_total} input-session deadlines: ${measured.timeout_check} attributed to proof checking, ` +
        `${measured.timeout_solve} during solving, ${measured.timeout_marshal} during marshaling, ` +
        `${measured.timeout_diagnostics} during diagnostic output, ${measured.timeout_unattributed} unattributed. ` +
        `Observed wall-clock time in interrupted check phases: ${measured.timeout_check ? measured.timeout_check_seconds.toFixed(3) + ' s' : measured.timeout_unattributed ? 'not measured' : 'no attributed check interruption'}. ` +
        'Phase attribution requires new flushed markers; historical deadlines cannot be called proof-check timeouts.'));
}

function renderAnalysis(report) {
    if (report.schema_version !== 1 || report.repository !== 'Z3Prover/z3' || !Number.isSafeInteger(report.run_id) ||
        !Number.isSafeInteger(report.attempt) || !/^[a-f0-9]{40}$/.test(report.source_sha) || report.lanes?.length !== 4)
        throw new Error('Unsupported proof analysis');
    analysisReport = report;
    renderProgress(report);
    const summary = document.getElementById('analysis-summary');
    summary.replaceChildren();
    const counts = report.totals;
    summary.append(node('p', `Known scope: ${counts.attempted} attempted of ${counts.assigned} assigned; ${counts.skipped_accepted} historical ACCEPT skips. ` +
        ['ACCEPT', 'PARTIAL', 'TIMEOUT', 'UNKNOWN', 'REJECT', 'INCOMPLETE', 'ERROR', 'CRASH', 'PROTOCOL_ERROR', 'NOT_RUN', 'NO_UNSAT']
            .filter(k => counts[k]).map(k => `${counts[k]} ${k}`).join(' / ')),
        node('p', `${report.lanes.filter(l => l.outcome?.validation_passed).length} measured improved candidates; none automatically integrated or independently certified.`));
    const missing = report.lanes.reduce((n, l) => n + (l.baseline?.cases.filter(c => c.status === 'PARTIAL' && !c.diagnostics_complete).length || 0), 0);
    if (missing) summary.append(node('p', `${missing} complete PARTIAL inputs have missing or inconsistent diagnostic blocks and are not attributed to rules.`));
    const unavailable = report.lanes.filter(l => !l.baseline).length;
    if (unavailable) summary.append(node('p', `${unavailable} lanes have no baseline evidence; their coverage is not included in the counts.`));
    const incomplete = report.lanes.flatMap(l => l.baseline?.cases || []).filter(c => !['ACCEPT', 'PARTIAL', 'REJECT', 'NO_UNSAT'].includes(c.status));
    if (incomplete.length) {
        const detail = node('details');
        detail.append(node('summary', `${incomplete.length} incomplete or unknown inputs: attribution is unavailable`));
        const list = node('div', undefined, 'rule-cases');
        for (const c of incomplete) {
            const p = node('p', `${c.status}, ${c.observed_queries}/${c.expected_queries ?? '?'} queries: `);
            p.append(link(c.path.split('/').at(-1), sourceLink(report, c.path)));
            list.append(p);
        }
        detail.append(list);
        summary.append(detail);
    }
    const runUrl = `https://github.com/Z3Prover/z3/actions/runs/${report.run_id}/attempts/${report.attempt}`;
    const links = node('p', undefined, 'evidence-links');
    links.append(link('Exact run attempt & full retained artifacts', runUrl),
        link('Machine evidence JSON', `https://github.com/Z3Prover/z3/blob/pulse-swarm-reports/runs/${report.run_id}-${report.attempt}.json`),
        link('Analysis archive', 'https://github.com/Z3Prover/z3/blob/pulse-swarm-reports/index.json'));
    summary.append(links);
    const outcomes = document.getElementById('outcomes');
    outcomes.replaceChildren();
    for (const lane of report.lanes) {
        const card = node('article'), result = lane.outcome;
        card.append(node('h3', lane.id));
        if (!result) card.append(node('p', 'Outcome evidence unavailable. No improvement can be claimed.'));
        else {
            card.append(node('p', result.status.replaceAll('-', ' ')),
                node('p', result.has_patch ? 'Candidate patch retained. See the combined integration job and feature history for current integration status.' : 'No source patch delivered.'));
            if (result.failure) {
                const reason = {
                    'fstar-resource-timeout': 'F* verification exhausted its SMT resource budget. The candidate is not validated.',
                    'fstar-verification-failed': 'F* verification failed. The candidate is not validated.',
                    'build-or-smoke-failed': 'Build or native proof smoke gate failed; inspect retained build diagnostics.',
                    'no-source-patch': 'Investigation ended without a checker repair.',
                }[result.failure.code] || result.failure.code.replaceAll('-', ' ');
                card.append(node('p', `${result.failure.phase.replaceAll('-', ' ')}: ${reason}`));
                if (result.failure.module) card.append(link(`Base source ${result.failure.module}:${result.failure.line}`,
                    sourceLink(report, result.failure.module, result.failure.line)));
            }
            for (const rule of result.improved_rules) card.append(node('p', `Measured rule improvement: ${rule.family}, query ${rule.query}: ${rule.before} to ${rule.after} pending.`));
            if (result.validation_passed && !result.improved_rules.length)
                card.append(node('p', 'Query improvement measured, but diagnostic evidence cannot attribute it to a rule family.'));
            for (const note of result.investigations) card.append(node('p', `${note.family}: ${note.obstacle.replaceAll('-', ' ')}; next: ${note.next_step.replaceAll('-', ' ')}. Agent-reported hypothesis, not a verified cause.`));
        }
        if (lane.baseline?.target) card.append(link(`Repair target: ${lane.baseline.target.path.split('/').at(-1)}`, sourceLink(report, lane.baseline.target.path)));
        if (!lane.baseline) card.append(node('p', 'Baseline evidence unavailable; scope coverage is unknown.'));
        else if (!lane.baseline.scope_complete) card.append(node('p', 'Scope remains incomplete; timeouts, unknowns or unattempted inputs require further analysis.'));
        outcomes.append(card);
    }
    markAnalysis();
    renderRules();
}

async function refreshAnalysis() {
    try {
        const response = await fetch(`${reportRoot}/latest.json`, {cache: 'no-store'});
        if (!response.ok) throw new Error(`Analysis HTTP ${response.status}`);
        const text = await response.text();
        if (text.length > 8 * 1024 * 1024) throw new Error('Oversized proof analysis');
        progressSnapshot = await fetch('progress-snapshot.json', {cache: 'no-store'}).then(async response => {
            if (!response.ok) return null;
            const text = await response.text();
            if (text.length > 65536) throw new Error('Oversized progress snapshot');
            return JSON.parse(text);
        }).catch(() => null);
        analysisUnavailable = false;
        renderAnalysis(JSON.parse(text));
    } catch (error) {
        analysisUnavailable = true;
        document.getElementById('analysis-status').textContent = `${error.message}. Analysis unavailable or stale; live activity is fetched independently.`;
    }
}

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
    const analysis = refreshAnalysis();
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
        liveRunId = current?.id;
        markAnalysis();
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
    } finally { await analysis; button.disabled = false; }
}

if (typeof document !== 'undefined') {
    document.getElementById('refresh').addEventListener('click', refresh);
    document.getElementById('rule-filter').addEventListener('input', renderRules);
    refresh();
    setInterval(() => { if (!document.hidden) refresh(); }, refreshInterval);
}
if (typeof module !== 'undefined') module.exports = {statusOf, laneJob, selectRounds, jobActivity, aggregateRules, sourceLink};
