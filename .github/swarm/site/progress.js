'use strict';

const countFields = ['accepted_queries', 'partial_queries', 'rejected_queries', 'unknown_queries',
    'completed_inputs', 'phase_reported_proofs', 'timeout_total', 'timeout_solve', 'timeout_marshal',
    'timeout_check', 'timeout_diagnostics', 'timeout_unattributed'];
const timeFields = ['solve_ms', 'marshal_ms', 'check_ms', 'wall_seconds', 'timeout_check_seconds'];
const measuredFields = [...countFields, ...timeFields];
const nonnegative = n => typeof n === 'number' && Number.isFinite(n) && n >= 0 && n <= Number.MAX_SAFE_INTEGER;

function normalizeMeasurements(value) {
    if (!value || countFields.some(k => !Number.isSafeInteger(value[k]) || value[k] < 0) ||
        timeFields.some(k => !nonnegative(value[k])) ||
        ['solve', 'marshal', 'check', 'diagnostics', 'unattributed'].reduce((n, k) => n + value[`timeout_${k}`], 0) !== value.timeout_total)
        throw new Error('Invalid proof measurements');
    return Object.fromEntries(measuredFields.map(k => [k, value[k]]));
}

function sumMeasurements(values) {
    const total = Object.fromEntries(measuredFields.map(k => [k, 0]));
    for (const value of values) {
        const valid = normalizeMeasurements(value);
        for (const field of measuredFields) total[field] += valid[field];
    }
    return normalizeMeasurements(total);
}

function measureRows(rows) {
    const total = sumMeasurements([]);
    for (const row of rows) {
        const queries = row.queries || [];
        const complete = row.outcome === 'COMPLETED' && Number.isSafeInteger(row.expected_queries) &&
            row.expected_queries > 0 && queries.length === row.expected_queries &&
            queries.every((q, i) => q.query === i + 1 && ['sat', 'unsat'].includes(q.solver) &&
                (q.solver === 'sat' || (['ACCEPT', 'PARTIAL', 'REJECT'].includes(q.verdict) &&
                (q.verdict === 'REJECT' || (Number.isSafeInteger(q.pending) && q.pending >= 0 &&
                ((q.verdict === 'ACCEPT') === (q.pending === 0)))))));
        if (complete) {
            total.completed_inputs++;
            for (const query of queries.filter(q => q.solver === 'unsat'))
                total[{ACCEPT: 'accepted_queries', PARTIAL: 'partial_queries', REJECT: 'rejected_queries'}[query.verdict]]++;
        }
        total.unknown_queries += queries.filter(q => q.solver === 'unknown').length;
        const counts = row.counts || {};
        if (Number.isSafeInteger(counts.phase_reported_proofs) && counts.phase_reported_proofs > 0 &&
            ['solve', 'marshal', 'check'].every(k => nonnegative(counts[`phase_${k}_ms`]))) {
            total.phase_reported_proofs += counts.phase_reported_proofs;
            for (const phase of ['solve', 'marshal', 'check']) total[`${phase}_ms`] += counts[`phase_${phase}_ms`];
        }
        if (nonnegative(row.wall_seconds)) total.wall_seconds += row.wall_seconds;
        if (row.outcome === 'TIMEOUT') {
            total.timeout_total++;
            const phase = ['solve', 'marshal', 'check', 'diagnostics'].includes(row.timeout?.phase) &&
                Number.isSafeInteger(row.timeout.query) && row.timeout.query > 0 && nonnegative(row.timeout.phase_seconds)
                ? row.timeout.phase : 'unattributed';
            total[`timeout_${phase}`]++;
            if (phase === 'check') total.timeout_check_seconds += row.timeout.phase_seconds;
        }
    }
    return normalizeMeasurements(total);
}

function roundProgress(report, snapshot = null) {
    const changes = new Map(), cleared = new Set();
    for (const lane of report.lanes) if (lane.outcome?.validation_passed) {
        for (const change of lane.outcome.query_changes) {
            if (!Number.isSafeInteger(change.before_pending) || !Number.isSafeInteger(change.after_pending) ||
                change.after_pending < 0 || change.before_pending <= change.after_pending)
                throw new Error('Invalid measured proof progress');
            const key = `${change.path}:${change.sha256}:${change.query}`;
            if (changes.has(key)) throw new Error('Duplicate proof progress');
            changes.set(key, change);
        }
        for (const rule of lane.outcome.improved_rules) if (rule.after === 0)
            cleared.add(`${rule.path}:${rule.query}:${rule.family}`);
    }
    const lanes = report.lanes.filter(l => l.baseline?.measurements);
    const fromSnapshot = snapshot?.schema_version === 1 && snapshot.run_id === report.run_id &&
        snapshot.attempt === report.attempt && snapshot.source_sha === report.source_sha;
    const measurements = lanes.length === 4 ? sumMeasurements(lanes.map(l => l.baseline.measurements)) :
        fromSnapshot ? normalizeMeasurements(snapshot.measurements) : null;
    return {measurements, measurements_backfilled: lanes.length !== 4 && Boolean(fromSnapshot),
        accepted_inputs: (report.totals.ACCEPT || 0) + (report.totals.skipped_accepted || 0),
        partial_to_accept: [...changes.values()].filter(q => q.after_pending === 0).length,
        discharged: [...changes.values()].reduce((n, q) => n + q.before_pending - q.after_pending, 0),
        rule_groups_cleared: cleared.size};
}

const progressExports = {normalizeMeasurements, sumMeasurements, measureRows, roundProgress};
if (typeof module !== 'undefined') module.exports = progressExports;
else globalThis.PulseProgress = progressExports;
