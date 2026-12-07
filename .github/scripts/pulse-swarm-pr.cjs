const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const {execFileSync} = require('node:child_process');
const {allowedFile} = require('./pulse-swarm-worker.cjs');
const {roundReport, verifyJobEvidence} = require('./pulse-swarm-report.cjs');
const config = require('../swarm/config.json');

const repo = {owner: 'Z3Prover', repo: 'z3'};
function requireCondition(condition, message) { if (!condition) throw new Error(message); }
function safePath(name) {
    return name.length <= 240 && allowedFile(name) &&
        !name.split('/').some(part => part === '.' || part.toLowerCase() === '.git');
}

async function candidateTree({github, sourceSha, patch}) {
    const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'pulse-candidate-'));
    const git = (args, input) => execFileSync('git', ['-c', 'core.autocrlf=false', ...args], {
        cwd: directory, input, encoding: 'utf8', timeout: 30000, maxBuffer: 4 * 1024 * 1024,
        env: {PATH: process.env.PATH, SystemRoot: process.env.SystemRoot, HOME: directory,
            GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: path.join(directory, 'empty-config'),
            GIT_TERMINAL_PROMPT: '0'}, stdio: ['pipe', 'pipe', 'pipe']});
    try {
        git(['init', '--quiet']);
        const stats = git(['apply', '--numstat', '-z', '-'], patch).split('\0').filter(Boolean);
        const names = stats.map(row => /^(?:\d+)\t(?:\d+)\t(.+)$/.exec(row)?.[1]);
        requireCondition(names.length > 0 && names.length <= 32 && new Set(names).size === names.length &&
            names.every(name => name && safePath(name)), 'Patch contains unsupported or out-of-scope paths');
        const summary = git(['apply', '--summary', '-'], patch).trim();
        requireCondition(!summary || summary.split('\n').every(line =>
            /^(?:create|delete) mode 100644 /.test(line.trim())), 'Only regular, non-executable text files can be published');
        const api = github.rest.git;
        const baseTree = (await api.getCommit({...repo, commit_sha: sourceSha})).data.tree.sha;
        const trees = new Map();
        const entryAt = async name => {
            let tree = baseTree;
            const parts = name.split('/');
            for (let i = 0; i < parts.length; i++) {
                if (!trees.has(tree)) {
                    const {data} = await api.getTree({...repo, tree_sha: tree});
                    requireCondition(!data.truncated, 'Truncated source tree');
                    trees.set(tree, data.tree);
                }
                const entry = trees.get(tree).find(e => e.path === parts[i]);
                if (!entry || i === parts.length - 1) return entry;
                requireCondition(entry.type === 'tree' && entry.mode === '040000', 'Non-directory source ancestor');
                tree = entry.sha;
            }
        };
        let originals = 0;
        for (const name of names) {
            const entry = await entryAt(name);
            if (!entry) continue;
            requireCondition(entry.type === 'blob' && entry.mode === '100644', 'Nonregular original source');
            const {data} = await api.getBlob({...repo, file_sha: entry.sha});
            requireCondition(data.encoding === 'base64' && data.size <= 1024 * 1024, 'Oversized original source');
            const filename = path.join(directory, ...name.split('/'));
            fs.mkdirSync(path.dirname(filename), {recursive: true});
            fs.writeFileSync(filename, Buffer.from(data.content, 'base64'));
            originals++;
        }
        if (originals) git(['add', '--all', '--', 'fstar']);
        const originalTree = git(['write-tree']).trim();
        git(['apply', '--index', '--whitespace=nowarn', '-'], patch);
        const staged = git(['ls-files', '--stage', '-z']).split('\0').filter(Boolean);
        requireCondition(staged.every(line => /^100644 [a-f0-9]{40} 0\t/.test(line)), 'Nonregular candidate source');
        const changes = git(['-c', 'diff.renames=false', 'diff', '--cached', '--name-status', '-z', originalTree])
            .split('\0').filter(Boolean);
        requireCondition(changes.length === names.length * 2, 'Patch file accounting mismatch');
        const entries = [];
        for (let i = 0; i < changes.length; i += 2) {
            const status = changes[i], name = changes[i + 1];
            requireCondition(['A', 'M', 'D'].includes(status) && names.includes(name), 'Unexpected candidate change');
            if (status === 'D') entries.push({path: name, mode: '100644', type: 'blob', sha: null});
            else {
                const bytes = fs.readFileSync(path.join(directory, ...name.split('/')));
                const content = bytes.toString('utf8');
                requireCondition(bytes.length <= 1024 * 1024 && Buffer.from(content).equals(bytes), 'Oversized or non-UTF8 candidate');
                entries.push({path: name, mode: '100644', type: 'blob', content});
            }
        }
        const {data} = await api.createTree({...repo, base_tree: baseTree, tree: entries});
        requireCondition(data.sha !== baseTree, 'Empty candidate tree');
        return data.sha;
    } finally { fs.rmSync(directory, {recursive: true, force: true}); }
}

async function publishCandidates({github, report, jobs, directory}) {
    requireCondition(report.repository === 'Z3Prover/z3' && config.source_repository === report.repository &&
        config.source_ref === 'feat/fstar-independent-proof-checker', 'Unexpected candidate repository or target branch');
    report = roundReport({runId: report.run_id, attempt: report.attempt, sourceSha: report.source_sha,
        controlSha: report.control_sha, generatorSha: report.generator_sha,
        baselines: report.lanes.map(l => l.baseline).filter(Boolean), outcomes: report.lanes.map(l => l.outcome).filter(Boolean)});
    const outcomes = report.lanes.map(l => l.outcome).filter(o => o?.validation_passed);
    verifyJobEvidence(outcomes, jobs);
    const entries = fs.existsSync(directory) ? fs.readdirSync(directory, {withFileTypes: true}) : [];
    const singleArtifact = outcomes.length === 1 && entries.length === 1 &&
        entries[0].name === 'change.patch' && entries[0].isFile();
    if (fs.existsSync(directory)) requireCondition(fs.lstatSync(directory).isDirectory() &&
        !fs.lstatSync(directory).isSymbolicLink(), 'Unexpected candidate artifact directory');
    if (!singleArtifact) for (const entry of entries) {
        requireCondition(entry.isDirectory() && /^pulse-swarm-candidate-fstar-[1-4]$/.test(entry.name) &&
            outcomes.some(o => entry.name === `pulse-swarm-candidate-${o.lane}`), 'Unexpected candidate artifact');
    }
    const results = [];
    for (const outcome of outcomes) {
        try {
            const job = jobs.find(j => j.name.split(' / ').at(-1).startsWith(`${outcome.lane} on `));
            requireCondition(job.steps.some(s => s.name === 'Retain verified candidate patch for pull request' &&
                s.conclusion === 'success'), 'Verified candidate artifact was not retained');
            const folder = singleArtifact ? directory : path.join(directory, `pulse-swarm-candidate-${outcome.lane}`);
            requireCondition(fs.lstatSync(folder).isDirectory() && !fs.lstatSync(folder).isSymbolicLink() &&
                fs.readdirSync(folder).join() === 'change.patch', 'Unexpected candidate artifact files');
            const filename = path.join(folder, 'change.patch'), stat = fs.lstatSync(filename);
            requireCondition(stat.isFile() && stat.size > 0 && stat.size <= 3 * 1024 * 1024, 'Invalid candidate patch');
            const patch = fs.readFileSync(filename);
            requireCondition(/^[a-f0-9]{64}$/.test(outcome.patch_sha256 || '') &&
                crypto.createHash('sha256').update(patch).digest('hex') === outcome.patch_sha256, 'Verified patch digest mismatch');
            const tree = await candidateTree({github, sourceSha: report.source_sha, patch});
            const api = github.rest.git;
            const head = `pulse-swarm/${report.run_id}-${report.attempt}/${outcome.lane}`;
            let existing;
            try { existing = (await api.getRef({...repo, ref: `heads/${head}`})).data.object.sha; }
            catch (error) { if (error.status !== 404) throw error; }
            if (existing) {
                const {data} = await api.getCommit({...repo, commit_sha: existing});
                requireCondition(data.tree.sha === tree && data.parents.length === 1 &&
                    data.parents[0].sha === report.source_sha, 'Existing candidate branch changed; refusing to overwrite it');
            } else {
                const {data} = await api.createCommit({...repo, tree, parents: [report.source_sha],
                    message: `Pulse checker candidate ${outcome.lane} from run ${report.run_id}\n\nCo-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>`});
                await api.createRef({...repo, ref: `refs/heads/${head}`, sha: data.sha});
            }
            const pulls = (await github.rest.pulls.list({...repo, state: 'all', base: config.source_ref,
                head: `${repo.owner}:${head}`, per_page: 2})).data;
            requireCondition(pulls.length <= 1, 'Multiple candidate pull requests');
            if (pulls.length) {
                results.push({lane: outcome.lane, status: 'existing', url: pulls[0].html_url});
                continue;
            }
            const base = (await api.getRef({...repo, ref: `heads/${config.source_ref}`})).data.object.sha;
            const draft = base !== report.source_sha;
            const rules = outcome.improved_rules.map(r => `- ${r.family}, query ${r.query}: ${r.before} -> ${r.after} pending (${r.path})`).join('\n');
            const queries = outcome.query_changes.map(q => `- Query ${q.query}: ${q.before_pending} -> ${q.after_pending} pending (${q.path}, SHA256 ${q.sha256})`).join('\n');
            const body = `## Validated checker improvement\n\n` +
                `Run: https://github.com/Z3Prover/z3/actions/runs/${report.run_id}/attempts/${report.attempt}\n\n` +
                `Lane: ${outcome.lane}\nSource: ${report.source_sha}\nControl: ${report.control_sha}\nPatch SHA256: ${outcome.patch_sha256}\n\n` +
                `Fresh-cache checker verification/tests and identical-input, per-query replay passed with fewer pending obligations and no per-query regressions.\n\n` +
                `### Measured rules\n${rules || 'No complete rule-family attribution; see exact query measurements.'}\n\n### Queries\n${queries}\n\n` +
                `Not independently certified. Requires semantic integration review; no automatic merge. ` +
                (draft ? `The target branch advanced to ${base}; this draft requires revalidation on the updated base.\n` : 'Validation applies to the pinned source above.\n');
            const {data} = await github.rest.pulls.create({...repo, base: config.source_ref, head, draft,
                title: `Pulse checker: validated ${outcome.lane} improvement (run ${report.run_id})`, body});
            results.push({lane: outcome.lane, status: draft ? 'draft' : 'created', url: data.html_url});
        } catch (error) { results.push({lane: outcome.lane, status: 'failed', error: error.message}); }
    }
    return results;
}

module.exports = {publishCandidates, candidateTree};
