const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const {compareReplays, candidateDigest} = require('./pulse-swarm-worker.cjs');
const {measureRows, normalizeMeasurements} = require('../swarm/site/progress.js');
const modules = new Set(require('../../fstar/tools/checker_modules.json').modules);

const repository = 'Z3Prover/z3';
const reportBranch = 'pulse-swarm-reports';
const maxBytes = 8 * 1024 * 1024;
const obstacles = ['unresolved', 'missing-semantic-lemma', 'unsupported-shape', 'binder-scope',
    'sort-side-condition', 'resource-budget', 'certificate-translation', 'external-verification'];
const nextSteps = ['investigate', 'derive-semantic-lemma', 'extend-certificate', 'check-binder-scope',
    'check-sort-conditions', 'reduce-repeated-work', 'repair-full-verification', 'add-negative-tests'];
const statuses = ['blocked', 'scope-incomplete', 'no-partial-in-scope', 'no-gap-in-sample',
    'no-repair', 'unvalidated-candidate', 'no-measured-improvement', 'improved-candidate'];
const caseStatuses = ['ACCEPT', 'PARTIAL', 'REJECT', 'NO_UNSAT', 'UNKNOWN', 'INCOMPLETE', 'CRASH',
    'TIMEOUT', 'ERROR', 'NOT_RUN', 'PROTOCOL_ERROR'];

function read(filename, optional = false) {
    if (optional && !fs.existsSync(filename)) return '';
    const stat = fs.lstatSync(filename);
    if (!stat.isFile() || stat.size > maxBytes) throw new Error('Invalid report evidence file');
    return fs.readFileSync(filename, 'utf8');
}
function json(filename, optional = false) {
    const text = read(filename, optional);
    return text ? JSON.parse(text) : null;
}
function integer(value) { return Number.isSafeInteger(value) && value >= 0; }
function hash(value) { return typeof value === 'string' && /^[a-f0-9]{64}$/.test(value); }
function inputPath(value) {
    return typeof value === 'string' && /^(?:fstar\/benchmarks|regressions\/fstar-checker)\/fstar-build\/[\w./-]+\.smt2$/.test(value) &&
        !value.split('/').includes('..');
}
function metadata(meta) {
    if ('schema_version' in meta && meta.schema_version !== 1) throw new Error('Unsupported analysis schema');
    if (!Number.isSafeInteger(meta.run_id) || meta.run_id < 1 || !Number.isSafeInteger(meta.attempt) || meta.attempt < 1 ||
        !/^fstar-[1-4]$/.test(meta.lane) || !/^[a-f0-9]{40}$/.test(meta.source_sha) ||
        !/^[a-f0-9]{40}$/.test(meta.control_sha)) throw new Error('Invalid report provenance');
    return {schema_version: 1, run_id: meta.run_id, attempt: meta.attempt, lane: meta.lane,
        source_sha: meta.source_sha, control_sha: meta.control_sha};
}
function complete(row) {
    return row.outcome === 'COMPLETED' && integer(row.expected_queries) && row.expected_queries > 0 &&
        row.queries?.length === row.expected_queries && row.queries.every((q, i) =>
            q.query === i + 1 && ['sat', 'unsat'].includes(q.solver) && (q.solver === 'sat' ||
                (['ACCEPT', 'PARTIAL'].includes(q.verdict) && integer(q.pending) &&
                    (q.verdict === 'ACCEPT') === (q.pending === 0)) || q.verdict === 'REJECT'));
}
function classification(row) {
    if (!complete(row)) return row.queries?.some(q => q.solver === 'unknown' || q.verdict === 'UNKNOWN')
        ? 'UNKNOWN' : row.outcome === 'COMPLETED' ? 'INCOMPLETE' : row.outcome;
    const proofs = row.queries.filter(q => q.solver === 'unsat');
    if (proofs.some(q => q.verdict === 'PARTIAL')) return 'PARTIAL';
    if (proofs.some(q => q.verdict === 'REJECT')) return 'REJECT';
    return proofs.length ? 'ACCEPT' : 'NO_UNSAT';
}

function diagnostics(row, text) {
    const blocks = [];
    for (const line of text.split(/\r?\n/)) {
        const header = /^diagnostic\tchecked\tpending=(\d+)\tfamilies=(\d+)$/.exec(line);
        if (header) blocks.push({pending: Number(header[1]), families: Number(header[2]), groups: []});
        else if (/^diagnostic\trejected\t/.test(line)) blocks.push({rejected: true, groups: []});
        else {
            const group = /^obligation\t([a-zA-Z][\w:/-]{0,95})\t(\d+)\t(\d+)\t([^\x00-\x1f\x7f]+)$/.exec(line);
            if (group && blocks.length) {
                const count = Number(group[2]), first = Number(group[3]);
                if (!integer(count) || count === 0 || !integer(first)) throw new Error('Invalid obligation count');
                blocks.at(-1).groups.push({family: group[1], count, first_node: first,
                    shape: group[4].slice(0, 1800), shape_truncated: group[4].length > 1800});
            }
        }
    }
    const queries = row.queries.filter(q => q.solver === 'unsat');
    if (blocks.length !== queries.length || blocks.some((b, i) => b.rejected
        ? queries[i].verdict !== 'REJECT'
        : b.pending !== queries[i].pending || b.families !== b.groups.length ||
            b.groups.reduce((n, g) => n + g.count, 0) !== b.pending))
        return {complete: false, groups: []};
    return {complete: true, groups: blocks.flatMap((b, i) => b.groups.map(g => ({query: queries[i].query, ...g})))};
}

function replay(directory) {
    const text = read(path.join(directory, 'results.jsonl'), true);
    const rows = text.trim().split('\n').filter(Boolean).map(line => JSON.parse(line));
    if (rows.length > 2000) throw new Error('Oversized replay index');
    return rows;
}

function baselineReport({output, meta, origin = 'immutable-pre-agent'}) {
    const provenance = metadata(meta);
    const manifest = json(path.join(output, 'benchmark-selection.json'));
    if (manifest.source_sha !== meta.source_sha) throw new Error('Benchmark source mismatch');
    const inputs = new Map(manifest.inputs.map(entry => [entry.git_path, entry.git_blob]));
    const scope = json(path.join(output, 'scope', 'summary.json'), true);
    const directory = path.join(output, 'scope', 'replay');
    const rows = replay(directory), seen = new Set(), fresh = {};
    const describe = (row, directory) => {
        if (!inputPath(row.path) || !hash(row.sha256) || !/^[a-f0-9]{40}$/.test(inputs.get(row.path)) || seen.has(row.path))
            throw new Error('Replay input is not a unique pinned benchmark');
        seen.add(row.path);
        const status = classification(row);
        if (!caseStatuses.includes(status))
            throw new Error('Unknown replay status');
        const item = {path: row.path, sha256: row.sha256, git_blob: inputs.get(row.path), status,
            expected_queries: integer(row.expected_queries) ? row.expected_queries : null,
            observed_queries: row.queries?.length || 0, groups: [], diagnostics_complete: status === 'ACCEPT'};
        if (complete(row) && row.queries.some(q => q.verdict === 'PARTIAL')) {
            if (!/^logs\/\d{6}\.stderr$/.test(row.stderr)) throw new Error('Unexpected diagnostic log path');
            const parsed = diagnostics(row, read(path.join(directory, ...row.stderr.split('/'))));
            item.groups = parsed.groups;
            item.diagnostics_complete = parsed.complete;
        }
        return item;
    };
    const cases = rows.map(row => describe(row, directory));
    for (const item of cases) fresh[item.status] = (fresh[item.status] || 0) + 1;
    const skipped = scope?.skipped_accepted || 0;
    if (!integer(skipped) || (scope && (scope.assigned !== inputs.size || cases.length + skipped !== inputs.size)))
        throw new Error('Incomplete benchmark accounting');
    seen.clear();
    const targetRows = scope?.selected_partial ? replay(path.join(output, 'baseline')) : [];
    const target = targetRows.length === 1 && targetRows[0].path === scope?.selected_partial
        ? describe(targetRows[0], path.join(output, 'baseline', 'replay')) : null;
    return {...provenance, ...(manifest.corpus_sha ? {corpus_sha: manifest.corpus_sha} : {}), origin, assigned: inputs.size,
        attempted: rows.filter(r => r.outcome !== 'NOT_RUN').length, skipped_accepted: skipped,
        fresh, scope_complete: Boolean(scope?.scope_complete), measurements: measureRows(rows), cases, target: target || null};
}

function failure(output, validation) {
    const log = read(path.join(output, validation ? 'validation-build.log' : 'preparation-build.log'), true);
    const moduleError = /\* Error (\d+) at ((?:[\w.-]+\/)*Z3[\w.]+\.fsti?)\((\d+),/.exec(log);
    const candidates = moduleError ? [...modules].filter(module =>
        module === moduleError[2] || path.posix.basename(module) === moduleError[2]) : [];
    if (candidates.length === 1) return {phase: validation ? 'candidate-verification' : 'preparation',
        code: /The SMT query timed out/.test(log) ? 'fstar-resource-timeout' : 'fstar-verification-failed',
        module: `fstar/${candidates[0]}`, line: Number(moduleError[3]), error_number: Number(moduleError[1])};
    return {phase: validation ? 'candidate-verification' : 'preparation', code: 'build-or-smoke-failed'};
}

function outcomeReport({output, meta, validationDirectory = path.join(output, 'validation')}) {
    const provenance = metadata(meta);
    const progress = json(path.join(output, 'progress.json'), true);
    const handoff = json(path.join(output, 'handoff.json'), true);
    const prepared = json(path.join(output, 'preparation.json'), true);
    const validation = json(path.join(output, 'validation-preparation.json'), true);
    const result = {...provenance, status: statuses.includes(progress?.status) ? progress.status : 'blocked',
        independently_certified: false, has_patch: handoff?.has_patch === true,
        validation_passed: false, query_changes: [], improved_rules: [], investigations: []};
    if (prepared?.ready === false) result.failure = failure(output, false);
    else if (validation?.ready === false) result.failure = failure(output, true);
    else if (!result.has_patch && !['no-gap-in-sample', 'no-partial-in-scope'].includes(result.status))
        result.failure = {phase: result.status === 'scope-incomplete' ? 'scope-replay' : 'investigation',
            code: result.status === 'scope-incomplete' ? 'scope-incomplete' : 'no-source-patch'};
    else if (result.has_patch && result.status !== 'improved-candidate') result.failure = {phase: 'candidate-replay', code: result.status};
    if (result.status === 'improved-candidate') {
        const before = replay(path.join(output, 'baseline')), after = replay(validationDirectory);
        const passed = json(path.join(validationDirectory, 'build-passed.json'), true);
        if (prepared?.ready !== true || validation?.ready !== true || validation.source_sha !== meta.source_sha ||
            passed?.source_sha !== meta.source_sha || passed?.phase !== 'validation' || passed?.tests !== true ||
            !before.every(complete) || !after.every(complete) || !compareReplays(before, after).improved_queries)
            throw new Error('Improvement lacks complete fresh-cache validation');
        const patch = read(path.join(output, 'change.patch'));
        if (!patch || Buffer.byteLength(patch) > 3 * 1024 * 1024 || !hash(validation.patch_sha256) ||
            crypto.createHash('sha256').update(patch).digest('hex') !== validation.patch_sha256)
            throw new Error('Improvement lacks the exact verified patch');
        result.patch_sha256 = validation.patch_sha256;
        result.validation_passed = true;
        delete result.failure;
        for (let i = 0; i < before.length; i++) {
            const left = before[i], right = after[i];
            if (!/^logs\/\d{6}\.stderr$/.test(left.stderr) || !/^logs\/\d{6}\.stderr$/.test(right.stderr))
                throw new Error('Unexpected comparison diagnostic path');
            const a = diagnostics(left, read(path.join(output, 'baseline', 'replay', ...left.stderr.split('/'))));
            const b = diagnostics(right, read(path.join(validationDirectory, 'replay', ...right.stderr.split('/'))));
            for (let j = 0; j < left.queries.length; j++) {
                const x = left.queries[j], y = right.queries[j];
                if (x.verdict !== 'PARTIAL' || !(y.pending < x.pending)) continue;
                result.query_changes.push({path: left.path, sha256: left.sha256, query: x.query,
                    before_pending: x.pending, after_pending: y.pending});
                if (!a.complete || !b.complete) continue;
                for (const family of new Set(a.groups.filter(g => g.query === x.query).map(g => g.family))) {
                    const count = data => data.groups.filter(g => g.query === x.query && g.family === family).reduce((n, g) => n + g.count, 0);
                    if (count(b) < count(a)) result.improved_rules.push({family, path: left.path, query: x.query,
                        before: count(a), after: count(b)});
                }
            }
        }
    }
    let notes;
    try { notes = json(path.join(output, 'rule-investigation.json'), true); }
    catch { notes = null; }
    if (Array.isArray(notes?.rules)) result.investigations = notes.rules.slice(0, 20)
        .filter(n => typeof n.family === 'string' && /^[a-zA-Z][\w:/-]{0,95}$/.test(n.family) &&
            obstacles.includes(n.obstacle) && nextSteps.includes(n.next_step))
        .map(n => ({family: n.family, obstacle: n.obstacle, next_step: n.next_step,
            attribution: 'agent-reported hypothesis; not a verified cause'}));
    return result;
}

function roundReport({runId, attempt, sourceSha, controlSha, baselines, outcomes,
    generatorSha = controlSha, generatedAt = new Date().toISOString()}) {
    metadata({run_id: runId, attempt, source_sha: sourceSha, control_sha: controlSha, lane: 'fstar-1'});
    requireCondition(/^[a-f0-9]{40}$/.test(generatorSha) && new Date(generatedAt).toISOString() === generatedAt);
    baselines = baselines.map(normalizeBaseline);
    outcomes = outcomes.map(normalizeOutcome);
    const corpusShas = [...new Set(baselines.map(b => b.corpus_sha).filter(Boolean))];
    requireCondition(corpusShas.length <= 1 && baselines.every(b =>
        b.cases.every(c => !c.path.startsWith('regressions/fstar-checker/') ||
            (b.corpus_sha !== undefined && b.corpus_sha === corpusShas[0]))),
    'Corpus provenance mismatch');
    if (new Set(baselines.map(b => b.lane)).size !== baselines.length ||
        new Set(outcomes.map(o => o.lane)).size !== outcomes.length) throw new Error('Duplicate lane report');
    const lanes = [], totals = {assigned: 0, attempted: 0, skipped_accepted: 0};
    const seen = new Set();
    for (let i = 1; i <= 4; i++) {
        const lane = `fstar-${i}`, baseline = baselines.find(b => b.lane === lane), outcome = outcomes.find(o => o.lane === lane);
        for (const item of [baseline, outcome].filter(Boolean)) {
            metadata(item);
            if (item.run_id !== runId || item.attempt !== attempt || item.source_sha !== sourceSha || item.control_sha !== controlSha)
                throw new Error('Report provenance mismatch');
        }
        if (baseline) {
            for (const c of baseline.cases) {
                if (!inputPath(c.path) || seen.has(c.path)) throw new Error('Overlapping or invalid benchmark evidence');
                seen.add(c.path);
            }
            for (const key of ['assigned', 'attempted', 'skipped_accepted']) totals[key] += baseline[key];
            for (const [key, count] of Object.entries(baseline.fresh)) totals[key] = (totals[key] || 0) + count;
        }
        const observedFamilies = new Set(baseline?.cases.flatMap(c => c.groups.map(g => g.family)) || []);
        if (outcome) outcome.investigations = outcome.investigations.filter(n => observedFamilies.has(n.family));
        if (outcome?.validation_passed) {
            if (!baseline?.target?.diagnostics_complete || outcome.query_changes.some(change =>
                change.path !== baseline.target.path || change.sha256 !== baseline.target.sha256 ||
                baseline.target.groups.filter(g => g.query === change.query).reduce((n, g) => n + g.count, 0) !== change.before_pending))
                throw new Error('Improvement does not match immutable selected-target evidence');
            if (outcome.improved_rules.some(rule => !outcome.query_changes.some(q => q.path === rule.path && q.query === rule.query) ||
                baseline.target.groups.filter(g => g.query === rule.query && g.family === rule.family).reduce((n, g) => n + g.count, 0) !== rule.before))
                throw new Error('Improved rule does not match baseline diagnostics');
        }
        lanes.push({id: lane, baseline: baseline || null, outcome: outcome || null});
    }
    return {schema_version: 1, repository, run_id: runId, attempt, source_sha: sourceSha, control_sha: controlSha,
        ...(corpusShas.length ? {corpus_sha: corpusShas[0]} : {}),
        generator_sha: generatorSha, generated_at: generatedAt, totals, lanes};
}

function requireCondition(condition) { if (!condition) throw new Error('Invalid public analysis schema'); }
function family(value) { return typeof value === 'string' && /^[a-zA-Z][\w:/-]{0,95}$/.test(value); }
function normalizeCase(c) {
    requireCondition(c && inputPath(c.path) && hash(c.sha256) && /^[a-f0-9]{40}$/.test(c.git_blob) &&
        caseStatuses.includes(c.status) && (c.expected_queries === null || integer(c.expected_queries)) &&
        integer(c.observed_queries) && typeof c.diagnostics_complete === 'boolean' && Array.isArray(c.groups) && c.groups.length <= 5000);
    const groups = c.groups.map(g => {
        requireCondition(family(g.family) && integer(g.count) && g.count > 0 && integer(g.first_node) &&
            integer(g.query) && g.query > 0 && g.query <= c.observed_queries && typeof g.shape === 'string' &&
            g.shape.length <= 1800 && !/[\x00-\x1f\x7f]/.test(g.shape) && typeof g.shape_truncated === 'boolean');
        return {family: g.family, count: g.count, first_node: g.first_node, query: g.query,
            shape: g.shape, shape_truncated: g.shape_truncated};
    });
    requireCondition(!groups.length || (c.status === 'PARTIAL' && c.diagnostics_complete));
    return {path: c.path, sha256: c.sha256, git_blob: c.git_blob, status: c.status,
        expected_queries: c.expected_queries, observed_queries: c.observed_queries,
        diagnostics_complete: c.diagnostics_complete, groups};
}
function normalizeBaseline(b) {
    const meta = metadata(b);
    if (b.corpus_sha !== undefined) requireCondition(/^[a-f0-9]{40}$/.test(b.corpus_sha));
    requireCondition(['immutable-pre-agent', 'historical-backfill'].includes(b.origin) &&
        integer(b.assigned) && b.assigned <= 2000 && integer(b.attempted) && integer(b.skipped_accepted) &&
        typeof b.scope_complete === 'boolean' && Array.isArray(b.cases) && b.cases.length <= b.assigned &&
        b.cases.length + b.skipped_accepted <= b.assigned && b.attempted <= b.cases.length);
    const cases = b.cases.map(normalizeCase), fresh = {};
    requireCondition(new Set(cases.map(c => c.path)).size === cases.length);
    for (const c of cases) fresh[c.status] = (fresh[c.status] || 0) + 1;
    requireCondition(!b.scope_complete || (b.cases.length + b.skipped_accepted === b.assigned &&
        cases.every(c => ['ACCEPT', 'PARTIAL', 'REJECT', 'NO_UNSAT'].includes(c.status))));
    const target = b.target ? normalizeCase(b.target) : null;
    requireCondition(!target || cases.some(c => c.path === target.path && c.sha256 === target.sha256 && target.status === 'PARTIAL'));
    return {...meta, ...(b.corpus_sha ? {corpus_sha: b.corpus_sha} : {}), origin: b.origin, assigned: b.assigned, attempted: b.attempted,
        skipped_accepted: b.skipped_accepted, scope_complete: b.scope_complete, fresh, cases, target,
        ...(b.measurements ? {measurements: normalizeMeasurements(b.measurements)} : {})};
}
function normalizeOutcome(o) {
    const meta = metadata(o);
    requireCondition(statuses.includes(o.status) && typeof o.has_patch === 'boolean' &&
        typeof o.validation_passed === 'boolean' && o.independently_certified === false &&
        Array.isArray(o.query_changes) && o.query_changes.length <= 10000 &&
        Array.isArray(o.improved_rules) && o.improved_rules.length <= 10000 && Array.isArray(o.investigations));
    requireCondition(!o.validation_passed || (o.status === 'improved-candidate' && o.has_patch && o.query_changes.length > 0 && !o.failure));
    requireCondition(o.validation_passed || (!o.query_changes.length && !o.improved_rules.length && o.status !== 'improved-candidate'));
    const query_changes = o.query_changes.map(q => {
        requireCondition(inputPath(q.path) && hash(q.sha256) && integer(q.query) && q.query > 0 &&
            integer(q.before_pending) && integer(q.after_pending) && q.before_pending > q.after_pending);
        return {path: q.path, sha256: q.sha256, query: q.query, before_pending: q.before_pending, after_pending: q.after_pending};
    });
    const improved_rules = o.improved_rules.map(r => {
        requireCondition(family(r.family) && inputPath(r.path) && integer(r.query) && r.query > 0 &&
            integer(r.before) && integer(r.after) && r.before > r.after);
        return {family: r.family, path: r.path, query: r.query, before: r.before, after: r.after};
    });
    const result = {...meta, status: o.status, has_patch: o.has_patch, validation_passed: o.validation_passed,
        independently_certified: false, query_changes, improved_rules,
        investigations: o.investigations.slice(0, 20).filter(n => family(n.family) && obstacles.includes(n.obstacle) && nextSteps.includes(n.next_step))
            .map(n => ({family: n.family, obstacle: n.obstacle, next_step: n.next_step,
                attribution: 'agent-reported hypothesis; not a verified cause'}))};
    if (o.patch_sha256 !== undefined) {
        requireCondition(o.validation_passed && hash(o.patch_sha256));
        result.patch_sha256 = o.patch_sha256;
    }
    if (o.failure) {
        requireCondition(['preparation', 'scope-replay', 'investigation', 'candidate-verification', 'candidate-replay'].includes(o.failure.phase) &&
            ['fstar-resource-timeout', 'fstar-verification-failed', 'build-or-smoke-failed', 'no-source-patch', ...statuses].includes(o.failure.code));
        result.failure = {phase: o.failure.phase, code: o.failure.code};
        if (o.failure.module) {
            requireCondition(o.failure.module.startsWith('fstar/') && modules.has(o.failure.module.slice(6)) && integer(o.failure.line));
            Object.assign(result.failure, {module: o.failure.module, line: o.failure.line});
        }
    }
    return result;
}

function readArtifacts(directory, kind, expected) {
    const result = [];
    if (!fs.existsSync(directory)) return result;
    for (const entry of fs.readdirSync(directory, {withFileTypes: true})) {
        const match = new RegExp(`^pulse-swarm-${kind === 'baseline' ? 'accepted' : 'analysis'}-(fstar-[1-4])$`).exec(entry.name);
        requireCondition(entry.isDirectory() && match);
        const files = fs.readdirSync(path.join(directory, entry.name));
        const wanted = kind === 'baseline' ? 'baseline-analysis.json' : 'outcome.json';
        requireCondition(files.every(f => [wanted, ...(kind === 'baseline' ? ['accepted-benchmarks.json', 'cache-receipt.json'] : [])].includes(f)));
        for (const file of files) read(path.join(directory, entry.name, file));
        if (kind === 'baseline' && files.includes('cache-receipt.json')) {
            const receipt = json(path.join(directory, entry.name, 'cache-receipt.json'));
            requireCondition(receipt.schema_version === 1 && hash(receipt.key) && hash(receipt.sha256) &&
                hash(receipt.checker_context) && hash(receipt.cpp_context) && typeof receipt.cpp_only === 'boolean' &&
                Object.keys(receipt).every(key => ['schema_version', 'key', 'sha256', 'checker_context', 'cpp_context', 'cpp_only'].includes(key)));
        }
        if (!files.includes(wanted)) continue;
        const item = json(path.join(directory, entry.name, wanted));
        requireCondition(item.lane === match[1] && item.run_id === expected.runId && item.attempt === expected.attempt &&
            item.source_sha === expected.sourceSha && item.control_sha === expected.controlSha &&
            (kind !== 'baseline' || item.origin === 'immutable-pre-agent'));
        result.push(item);
    }
    return result;
}

async function publishReport({github, report}) {
    requireCondition(report.repository === repository && report.schema_version === 1);
    report = roundReport({runId: report.run_id, attempt: report.attempt, sourceSha: report.source_sha,
        controlSha: report.control_sha, baselines: report.lanes.map(l => l.baseline).filter(Boolean),
        outcomes: report.lanes.map(l => l.outcome).filter(Boolean), generatorSha: report.generator_sha,
        generatedAt: report.generated_at});
    const repo = {owner: 'Z3Prover', repo: 'z3'};
    const api = github.rest.git;
    let parent = null, baseTree;
    try { parent = (await api.getRef({...repo, ref: `heads/${reportBranch}`})).data.object.sha; }
    catch (error) { if (error.status !== 404) throw error; }
    let index = {schema_version: 1, rounds: []};
    if (parent) {
        baseTree = (await api.getCommit({...repo, commit_sha: parent})).data.tree.sha;
        const existing = (await api.getTree({...repo, tree_sha: baseTree})).data.tree;
        requireCondition(existing.every(e => ['latest.json', 'index.json', 'runs'].includes(e.path) &&
            e.type === (e.path === 'runs' ? 'tree' : 'blob')));
        const previous = await github.rest.repos.getContent({...repo, path: 'index.json', ref: parent});
        requireCondition(previous.data.size <= maxBytes && previous.data.encoding === 'base64');
        index = JSON.parse(Buffer.from(previous.data.content, 'base64').toString('utf8'));
        requireCondition(index.schema_version === 1 && Array.isArray(index.rounds) && index.rounds.length <= 20);
        index.rounds = index.rounds.map(r => {
            requireCondition(integer(r.run_id) && r.run_id > 0 && integer(r.attempt) && r.attempt > 0 &&
                /^[a-f0-9]{40}$/.test(r.source_sha) && r.path === `runs/${r.run_id}-${r.attempt}.json`);
            return {run_id: r.run_id, attempt: r.attempt, source_sha: r.source_sha, path: r.path};
        });
    }

    const key = `${report.run_id}-${report.attempt}`;
    const entry = {run_id: report.run_id, attempt: report.attempt, source_sha: report.source_sha,
        path: `runs/${key}.json`};
    index.rounds = [entry, ...index.rounds.filter(r => r.run_id !== entry.run_id || r.attempt !== entry.attempt)]
        .sort((a, b) => b.run_id - a.run_id || b.attempt - a.attempt).slice(0, 20);
    const content = JSON.stringify(report);
    if (Buffer.byteLength(content) > maxBytes) throw new Error('Public report exceeds size limit');
    const files = [[entry.path, content], ['index.json', JSON.stringify(index)]];
    if (index.rounds[0].path === entry.path) files.push(['latest.json', content]);
    const tree = (await api.createTree({...repo, ...(baseTree ? {base_tree: baseTree} : {}),
        tree: files.map(([path, content]) => ({path, content, mode: '100644', type: 'blob'}))})).data;
    if (tree.sha === baseTree) return parent;
    const commit = (await api.createCommit({...repo, tree: tree.sha, parents: parent ? [parent] : [],
        message: `Publish swarm analysis ${key}\n\nCo-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>`})).data;
    if (parent) await api.updateRef({...repo, ref: `heads/${reportBranch}`, sha: commit.sha, force: false});
    else await api.createRef({...repo, ref: `refs/heads/${reportBranch}`, sha: commit.sha});
    return commit.sha;
}

function verifyJobEvidence(outcomes, jobs) {
    requireCondition(Array.isArray(jobs) && jobs.length < 100);
    for (const outcome of outcomes.filter(o => o.validation_passed)) {
        const matches = jobs.filter(j => j.name.split(' / ').at(-1).startsWith(`${outcome.lane} on `));
        requireCondition(matches.length === 1);
        for (const name of ['Fresh-cache verification and same-query candidate replay',
            'Record measured proof-gap progress rather than agent completion',
            'Summarize failure phase and measured rule improvements without transcripts',
            'Retain sanitized outcome separately from agent reports'])
            requireCondition(matches[0].steps.some(s => s.name === name && s.conclusion === 'success'));
    }
}

if (require.main === module) {
    try {
        const root = process.env.SWARM_ROOT;
        const task = json(path.join(root, 'task.json'));
        const meta = {run_id: Number(process.env.GITHUB_RUN_ID), attempt: Number(process.env.GITHUB_RUN_ATTEMPT),
            lane: task.lane, source_sha: task.source_sha, control_sha: process.env.SWARM_CONTROL_SHA};
        const baseline = process.argv[2] === 'baseline';
        if (!baseline && process.argv[2] !== 'outcome') throw new Error('Unknown report command');
        const data = baseline ? baselineReport({output: task.output_directory, meta}) :
            outcomeReport({output: task.output_directory, validationDirectory: task.validation_directory, meta});
        if (data.validation_passed) {
            if (candidateDigest(process.env.SWARM_SOURCE, meta.source_sha) !== data.patch_sha256)
                throw new Error('Candidate changed after verification or replay');
            const candidate = path.join(root, 'pull-request-candidate', 'change.patch');
            fs.mkdirSync(path.dirname(candidate), {recursive: true});
            fs.writeFileSync(candidate, read(path.join(task.output_directory, 'change.patch')));
        }
        const filename = path.join(root, baseline ? 'accepted' : 'public-analysis', baseline ? 'baseline-analysis.json' : 'outcome.json');
        fs.mkdirSync(path.dirname(filename), {recursive: true});
        fs.writeFileSync(filename, JSON.stringify(data));
        if (baseline) {
            const counts = new Map();
            for (const item of data.cases) for (const group of item.groups)
                counts.set(group.family, (counts.get(group.family) || 0) + group.count);
            for (const [family, pending] of counts)
                console.log(JSON.stringify({kind: 'partial-rule', family, pending}));
        }
    } catch (error) { console.error(error.message); process.exitCode = 1; }
}

module.exports = {baselineReport, outcomeReport, roundReport, publishReport, readArtifacts, verifyJobEvidence,
    diagnostics, complete, obstacles, nextSteps};
