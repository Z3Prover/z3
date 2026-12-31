const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {baselineReport, outcomeReport, roundReport, publishReport, readArtifacts, verifyJobEvidence, diagnostics} = require('./pulse-swarm-report.cjs');
const {aggregateRules, sourceLink} = require('../swarm/site/app.js');
const {measureRows, roundProgress, normalizeMeasurements} = require('../swarm/site/progress.js');

function fixture(t) {
    const output = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-report-test-'));
    t.after(() => fs.rmSync(output, {recursive: true, force: true}));
    const meta = {run_id: 1, attempt: 1, lane: 'fstar-1', source_sha: 'a'.repeat(40), control_sha: 'b'.repeat(40)};
    const benchmark = 'fstar/benchmarks/fstar-build/pulse/example.smt2';
    const row = {path: benchmark, sha256: 'c'.repeat(64), outcome: 'COMPLETED', expected_queries: 3,
        stderr: 'logs/000000.stderr', queries: [{query: 1, solver: 'sat'},
            {query: 2, solver: 'unsat', verdict: 'PARTIAL', pending: 3},
            {query: 3, solver: 'unsat', verdict: 'ACCEPT', pending: 0}]};
    const log = 'diagnostic\tchecked\tpending=3\tfamilies=1\nobligation\tquant-intro\t3\t17\teq(forall(x) -> forall(y))\n' +
        'diagnostic\tchecked\tpending=0\tfamilies=0\n';
    const write = (filename, data) => {
        const file = path.join(output, ...filename.split('/'));
        fs.mkdirSync(path.dirname(file), {recursive: true});
        fs.writeFileSync(file, typeof data === 'string' ? data : JSON.stringify(data));
    };
    write('benchmark-selection.json', {source_sha: meta.source_sha, inputs: [{git_path: benchmark, git_blob: 'd'.repeat(40)}]});
    write('scope/summary.json', {assigned: 1, skipped_accepted: 0, scope_complete: true, selected_partial: benchmark});
    for (const dir of ['scope/replay', 'baseline']) write(`${dir}/results.jsonl`, JSON.stringify(row) + '\n');
    for (const dir of ['scope/replay', 'baseline/replay']) write(`${dir}/logs/000000.stderr`, log);
    write('preparation.json', {ready: true, source_sha: meta.source_sha});
    write('handoff.json', {has_patch: false});
    write('progress.json', {status: 'no-repair'});
    const baseline = () => baselineReport({output, meta});
    const outcome = () => outcomeReport({output, meta});
    const round = (b = baseline(), o = outcome()) => roundReport({runId: 1, attempt: 1,
        sourceSha: meta.source_sha, controlSha: meta.control_sha, baselines: [b], outcomes: [o]});
    return {output, meta, row, log, write, baseline, outcome, round};
}

test('diagnostic counts are weighted occurrences, mapped past SAT to exact UNSAT query ordinals', t => {
    const f = fixture(t), b = f.baseline(), groups = b.cases[0].groups;
    assert.deepEqual(groups.map(g => [g.count, g.query, g.first_node]), [[3, 2, 17]]);
    const rules = aggregateRules(f.round());
    assert.equal(rules[0].count, 3);
    assert.equal(rules[0].queries.size, 1);
    assert.equal(aggregateRules(f.round(), 'no-match').length, 0);
    assert.equal(b.target.groups[0].query, 2);
    assert.equal(f.outcome().failure.code, 'no-source-patch');
    f.write('rule-investigation.json', '{malformed');
    assert.equal(f.outcome().failure.code, 'no-source-patch');
    f.write('progress.json', {status: 'no-partial-in-scope'});
    assert.equal(f.outcome().failure, undefined);
});

test('unknown/incomplete replays and mismatched diagnostic blocks do not acquire rule attribution', t => {
    const f = fixture(t);
    assert.equal(diagnostics(f.row, f.log.replace('pending=3', 'pending=4')).complete, false);
    assert.equal(diagnostics(f.row, f.log.split('\n').slice(0, 2).join('\n')).complete, false);
    f.write('scope/replay/results.jsonl', JSON.stringify({...f.row, outcome: 'TIMEOUT',
        queries: [{query: 1, solver: 'unknown'}]}) + '\n');
    f.write('scope/summary.json', {assigned: 1, skipped_accepted: 0, scope_complete: false});
    const baseline = f.baseline();
    assert.equal(baseline.fresh.UNKNOWN, 1);
    assert.deepEqual(baseline.cases[0].groups, []);
    assert.equal(baseline.target, null);
});

test('all ACCEPT and all cached scopes report completion without a selected replay', t => {
    const f = fixture(t);
    fs.rmSync(path.join(f.output, 'baseline'), {recursive: true});
    const accepted = structuredClone(f.row);
    accepted.queries[1] = {query: 2, solver: 'unsat', verdict: 'ACCEPT', pending: 0};
    f.write('scope/replay/results.jsonl', JSON.stringify(accepted) + '\n');
    for (const cached of [false, true]) {
        f.write('scope/summary.json', {assigned: 1, skipped_accepted: cached ? 1 : 0,
            scope_complete: true, selected_partial: null});
        if (cached) f.write('scope/replay/results.jsonl', '');
        const baseline = f.baseline();
        assert.equal(baseline.target, null);
        assert.equal(baseline.scope_complete, true);
        assert.equal(baseline.skipped_accepted, cached ? 1 : 0);
        assert.equal(baseline.cases.length, cached ? 0 : 1);
        if (!cached) assert.equal(baseline.fresh.ACCEPT, 1);
        assert.equal(f.round(baseline).lanes[0].baseline.scope_complete, true);
    }
});

test('proof ticker distinguishes discharged obligations, complete proof acceptance and exact snapshot provenance', t => {
    const f = fixture(t), report = f.round();
    const outcome = report.lanes[0].outcome;
    Object.assign(outcome, {validation_passed: true,
        query_changes: [{path: f.row.path, sha256: f.row.sha256, query: 2, before_pending: 3, after_pending: 0}],
        improved_rules: [{family: 'quant-intro', path: f.row.path, query: 2, before: 3, after: 0}]});
    const snapshot = {schema_version: 1, run_id: report.run_id, attempt: report.attempt,
        source_sha: report.source_sha, measurements: measureRows([f.row])};
    const progress = roundProgress(report, snapshot);
    assert.equal(progress.partial_to_accept, 1);
    assert.equal(progress.discharged, 3);
    assert.equal(progress.rule_groups_cleared, 1);
    assert.equal(progress.measurements.accepted_queries, 1);
    assert.equal(progress.measurements.partial_queries, 1);
    report.totals.skipped_accepted = 3;
    assert.equal(roundProgress(report, snapshot).accepted_inputs, 3);
    snapshot.source_sha = 'f'.repeat(40);
    assert.equal(roundProgress(report, snapshot).measurements, null);
    report.lanes[1].outcome = structuredClone(outcome);
    assert.throws(() => roundProgress(report), /Duplicate proof progress/);
});

test('proof measurements exclude incomplete ACCEPT prefixes and distinguish timeouts from unknown results', t => {
    const f = fixture(t);
    const row = {...f.row, outcome: 'TIMEOUT', wall_seconds: 10,
        queries: [{query: 1, solver: 'unsat', verdict: 'ACCEPT', pending: 0}],
        counts: {phase_reported_proofs: 1, phase_solve_ms: 2, phase_marshal_ms: 3, phase_check_ms: 4},
        timeout: {phase: 'check', query: 2, phase_seconds: 7, budget_seconds: 10}};
    const measured = measureRows([row, {...row, timeout: undefined},
        {outcome: 'COMPLETED', queries: [{query: 1, solver: 'unknown'}]}]);
    assert.equal(measured.accepted_queries, 0);
    assert.equal(measured.timeout_total, 2);
    assert.equal(measured.timeout_check, 1);
    assert.equal(measured.timeout_unattributed, 1);
    assert.equal(measured.timeout_check_seconds, 7);
    assert.equal(measured.unknown_queries, 1);
    assert.equal(measured.phase_reported_proofs, 2);
    assert.equal(measured.check_ms, 8);
    assert.throws(() => normalizeMeasurements({...measured, timeout_total: 1}), /Invalid proof measurements/);
    assert.throws(() => normalizeMeasurements({...measured, check_ms: NaN}), /Invalid proof measurements/);
    const baseline = f.baseline();
    baseline.measurements.secret = 'DO-NOT-PUBLISH';
    assert.equal(JSON.stringify(f.round(baseline)).includes('DO-NOT-PUBLISH'), false);
    assert.equal(f.round(baseline).lanes[0].baseline.measurements.accepted_queries, 1);
});

test('browser renders the ticker, timing and rule links with or without incomplete inputs', t => {
    const vm = require('node:vm'), f = fixture(t);
    class Element {
        children = [];
        value = '';
        textContent = '';
        append(...items) { this.children.push(...items); }
        replaceChildren(...items) { this.children = items; }
    }
    const site = path.resolve(__dirname, '../swarm/site');
    const ids = [...fs.readFileSync(path.join(site, 'index.html'), 'utf8').matchAll(/\bid="([^"]+)"/g)];
    const elements = new Map(ids.map(m => [m[1], new Element()]));
    const context = vm.createContext({URL, PulseProgress: require('../swarm/site/progress.js')});
    vm.runInContext(fs.readFileSync(path.join(site, 'app.js'), 'utf8'), context);
    context.document = {createElement: () => new Element(), getElementById: id => {
        assert.ok(elements.has(id), `Missing dashboard element ${id}`);
        return elements.get(id);
    }};
    context.report = f.round();
    context.snapshot = {schema_version: 1, run_id: context.report.run_id, attempt: context.report.attempt,
        source_sha: context.report.source_sha, measurements: measureRows([f.row])};
    for (const incomplete of [false, true]) {
        if (incomplete) context.report.lanes[0].baseline.cases.push({...f.row,
            status: 'UNKNOWN', groups: [], observed_queries: 1});
        vm.runInContext('progressSnapshot = snapshot; renderAnalysis(report);', context);
        assert.equal(elements.get('proof-ticker').children.length, 4);
        assert.equal(elements.get('proof-ticker').children[2].children[0].textContent, '1');
        assert.equal(elements.get('proof-timing').children.length, 3);
        assert.equal(elements.get('outcomes').children.length, 4);
        const text = el => [el.textContent || '', ...el.children.map(text)].join(' ');
        assert.match(text(elements.get('proof-timing')), /completed proof callbacks/);
        const hrefs = el => [el.href || '', ...el.children.flatMap(hrefs)];
        assert.ok(hrefs(elements.get('rule-analysis')).includes('investigations/quant-intro.html'));
    }
});

test('full F* resource failure preserves module/line but never credits prototype success', t => {
    const f = fixture(t);
    f.write('handoff.json', {has_patch: true});
    f.write('progress.json', {status: 'unvalidated-candidate'});
    f.write('validation-preparation.json', {ready: false});
    f.write('validation-build.log', '* Error 19 at theories/bv/Z3.Bv.Soundness.fst(456,2-456,8):\nThe SMT query timed out');
    const outcome = f.outcome();
    assert.equal(outcome.failure.module, 'fstar/theories/bv/Z3.Bv.Soundness.fst');
    assert.equal(outcome.failure.line, 456);
    assert.equal(outcome.failure.code, 'fstar-resource-timeout');
    assert.equal(outcome.validation_passed, false);
    assert.deepEqual(outcome.improved_rules, []);
    f.write('validation-build.log', '* Error 19 at Z3.Bv.Soundness.fsti(123,2-123,8):\nThe SMT query timed out');
    assert.equal(f.outcome().failure.module, 'fstar/theories/bv/Z3.Bv.Soundness.fsti');
    assert.equal(f.outcome().failure.line, 123);
    f.write('progress.json', {status: 'improved-candidate'});
    assert.throws(f.outcome, /fresh-cache validation/);
});

test('successful attribution needs full tests, identical replay inputs and immutable pre-agent rule counts', t => {
    const f = fixture(t);
    f.write('handoff.json', {has_patch: true});
    f.write('progress.json', {status: 'improved-candidate'});
    f.write('validation-preparation.json', {ready: true, source_sha: f.meta.source_sha});
    f.write('validation/build-passed.json', {source_sha: f.meta.source_sha, phase: 'validation', tests: true});
    const candidate = structuredClone(f.row);
    candidate.queries[1].pending = 1;
    f.write('validation/results.jsonl', JSON.stringify(candidate) + '\n');
    f.write('validation/replay/logs/000000.stderr', f.log.replace('pending=3', 'pending=1').replace('intro\t3', 'intro\t1'));
    assert.throws(f.outcome, /ENOENT/);
    f.write('change.patch', 'verified patch\n');
    const patchHash = require('node:crypto').createHash('sha256').update('verified patch\n').digest('hex');
    f.write('validation-preparation.json', {ready: true, source_sha: f.meta.source_sha, patch_sha256: patchHash});
    const outcome = f.outcome();
    assert.equal(f.round(f.baseline(), outcome).lanes[0].outcome.patch_sha256, patchHash);
    f.write('change.patch', 'different patch\n');
    assert.throws(f.outcome, /exact verified patch/);
    f.write('change.patch', 'verified patch\n');
    assert.equal(outcome.validation_passed, true);
    assert.deepEqual(outcome.improved_rules.map(r => [r.family, r.query, r.before, r.after]), [['quant-intro', 2, 3, 1]]);
    assert.equal(f.round(f.baseline(), outcome).lanes[0].outcome.validation_passed, true);
    const steps = ['Fresh-cache verification and same-query candidate replay',
        'Record measured proof-gap progress rather than agent completion',
        'Summarize failure phase and measured rule improvements without transcripts',
        'Retain sanitized outcome separately from agent reports'].map(name => ({name, conclusion: 'success'}));
    verifyJobEvidence([outcome], [{name: 'swarm / fstar-1 on worker', steps}]);
    steps[0].conclusion = 'failure';
    assert.throws(() => verifyJobEvidence([outcome], [{name: 'swarm / fstar-1 on worker', steps}]), /schema/);
    outcome.improved_rules[0].before = 4;
    assert.throws(() => f.round(f.baseline(), outcome), /baseline diagnostics/);
    candidate.sha256 = 'f'.repeat(64);
    f.write('validation/results.jsonl', JSON.stringify(candidate) + '\n');
    assert.throws(f.outcome, /Replay inputs changed/);
    f.write('validation/build-passed.json', {source_sha: f.meta.source_sha, phase: 'validation', tests: false});
    assert.throws(f.outcome, /fresh-cache validation/);
});

test('publisher schema drops raw agent text and accepts only known investigation categories', t => {
    const f = fixture(t), baseline = f.baseline(), outcome = f.outcome();
    baseline.raw_report = 'DO-NOT-PUBLISH';
    outcome.raw_report = 'DO-NOT-PUBLISH';
    outcome.investigations = [{family: 'quant-intro', obstacle: 'binder-scope', next_step: 'check-binder-scope', text: 'DO-NOT-PUBLISH'},
        {family: 'not-observed', obstacle: 'unresolved', next_step: 'investigate'},
        {family: 'quant-intro', obstacle: 'DO-NOT-PUBLISH', next_step: 'investigate'}];
    const report = f.round(baseline, outcome);
    assert.equal(JSON.stringify(report).includes('DO-NOT-PUBLISH'), false);
    assert.equal(report.lanes[0].outcome.investigations.length, 1);
    assert.match(report.lanes[0].outcome.investigations[0].attribution, /not a verified cause/);
    assert.equal(report.lanes[1].baseline, null);
    assert.throws(() => f.round({...baseline, source_sha: 'e'.repeat(40)}, outcome), /provenance mismatch/);
});

test('external benchmark reports preserve the corpus revision and link to z3test', t => {
    const f = fixture(t), corpusSha = 'e'.repeat(40);
    f.row.path = 'regressions/fstar-checker/fstar-build/pulse/example.smt2';
    f.write('benchmark-selection.json', {source_sha: f.meta.source_sha, corpus_sha: corpusSha,
        inputs: [{git_path: f.row.path, git_blob: 'd'.repeat(40)}]});
    f.write('scope/summary.json', {assigned: 1, skipped_accepted: 0, scope_complete: true, selected_partial: f.row.path});
    for (const dir of ['scope/replay', 'baseline']) f.write(`${dir}/results.jsonl`, JSON.stringify(f.row) + '\n');
    const report = f.round();
    assert.equal(report.corpus_sha, corpusSha);
    assert.equal(report.lanes[0].baseline.corpus_sha, corpusSha);
    assert.equal(sourceLink(report, f.row.path), `https://github.com/Z3Prover/z3test/blob/${corpusSha}/${f.row.path}`);
    assert.throws(() => sourceLink({source_sha: f.meta.source_sha}, f.row.path), /Invalid source/);
    const missingCorpus = f.baseline();
    delete missingCorpus.corpus_sha;
    assert.throws(() => f.round(missingCorpus), /Invalid public analysis schema/);
});

test('malformed paths, oversized logs, unexpected artifact files and attempts fail closed', t => {
    const f = fixture(t);
    assert.throws(() => sourceLink({source_sha: f.meta.source_sha}, 'fstar/../../private'), /Invalid source/);
    f.write('scope/replay/results.jsonl', JSON.stringify({...f.row, stderr: '../private'}));
    assert.throws(f.baseline, /diagnostic log path/);
    f.write('scope/replay/results.jsonl', JSON.stringify(f.row));
    fs.truncateSync(path.join(f.output, 'scope', 'replay', 'logs', '000000.stderr'), 8 * 1024 * 1024 + 1);
    assert.throws(f.baseline, /evidence file/);
    const base = path.join(f.output, 'artifacts');
    f.write('artifacts/pulse-swarm-analysis-fstar-1/outcome.json', f.outcome());
    const expected = {runId: 1, attempt: 2, sourceSha: f.meta.source_sha, controlSha: f.meta.control_sha};
    assert.throws(() => readArtifacts(base, 'outcome', expected), /schema/);
    f.write('artifacts/pulse-swarm-analysis-fstar-1/agent.log', 'DO-NOT-PUBLISH');
    assert.throws(() => readArtifacts(base, 'outcome', {...expected, attempt: 1}), /schema/);
});

test('combined immutable ACCEPT artifacts discard validated private build receipts', t => {
    const f = fixture(t), folder = 'artifacts/pulse-swarm-accepted-fstar-1';
    f.write(`${folder}/baseline-analysis.json`, f.baseline());
    const receipt = {schema_version: 1, key: 'a'.repeat(64), sha256: 'b'.repeat(64),
        checker_context: 'c'.repeat(64), cpp_context: 'd'.repeat(64), cpp_only: false};
    f.write(`${folder}/cache-receipt.json`, receipt);
    const expected = {runId: 1, attempt: 1, sourceSha: f.meta.source_sha, controlSha: f.meta.control_sha};
    const baselines = readArtifacts(path.join(f.output, 'artifacts'), 'baseline', expected);
    assert.equal(baselines.length, 1);
    assert.equal(JSON.stringify(baselines).includes(receipt.sha256), false);
    f.write(`${folder}/cache-receipt.json`, {...receipt, raw_text: 'must-not-publish'});
    assert.throws(() => readArtifacts(path.join(f.output, 'artifacts'), 'baseline', expected), /schema/);
});

test('data publisher never writes source/default refs or lets older completion replace latest', async t => {
    const f = fixture(t), writes = [], trees = [];
    let existing = false;
    const github = {rest: {git: {
        getRef: async args => { assert.equal(args.ref, 'heads/pulse-swarm-reports');
            if (!existing) throw Object.assign(new Error('missing'), {status: 404}); return {data: {object: {sha: 'parent'}}}; },
        getCommit: async () => ({data: {tree: {sha: 'old-tree'}}}),
        getTree: async () => ({data: {tree: [{path: 'index.json', type: 'blob'}, {path: 'runs', type: 'tree'}]}}),
        createTree: async args => { trees.push(args.tree); return {data: {sha: 'new-tree'}}; },
        createCommit: async args => { assert.match(args.message, /Co-authored-by: Copilot/); return {data: {sha: 'commit'}}; },
        createRef: async args => writes.push(args), updateRef: async args => writes.push(args),
    }, repos: {getContent: async () => ({data: {size: 200, encoding: 'base64', content: Buffer.from(JSON.stringify({schema_version: 1,
        rounds: [{run_id: 9, attempt: 1, source_sha: 'a'.repeat(40), path: 'runs/9-1.json'}]})).toString('base64')}})}}};
    await publishReport({github, report: f.round()});
    assert.equal(writes[0].ref, 'refs/heads/pulse-swarm-reports');
    assert.equal(trees[0].some(e => e.path === 'latest.json'), true);
    existing = true;
    await publishReport({github, report: f.round()});
    assert.equal(writes[1].ref, 'heads/pulse-swarm-reports');
    assert.equal(writes[1].force, false);
    assert.equal(trees[1].some(e => e.path === 'latest.json'), false);
    assert.equal(trees.flat().every(e => e.path.endsWith('.json')), true);
});
