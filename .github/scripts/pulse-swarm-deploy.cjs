// Run with an authenticated gh CLI after pushing the upstream feature branch.
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const config = require('../swarm/config.json');

function api(endpoint, method = 'GET', body, allowMissing = false) {
    const args = ['api', endpoint, '--method', method];
    if (body !== undefined) args.push('--input', '-');
    const result = spawnSync('gh', args, {encoding: 'utf8', input: body === undefined ? undefined : JSON.stringify(body)});
    if (result.status !== 0) {
        if (allowMissing && /HTTP 404/.test(result.stderr)) return null;
        throw new Error(`${method} ${endpoint}: ${result.stderr || 'GitHub API request failed'}`);
    }
    return result.stdout.trim() ? JSON.parse(result.stdout) : null;
}

function publish(branch, files, parent, message) {
    const base = `repos/${config.execution_repository}`;
    const baseTree = parent ? api(`${base}/git/commits/${parent}`).tree.sha : undefined;
    const tree = api(`${base}/git/trees`, 'POST', {
        ...(baseTree ? {base_tree: baseTree} : {}),
        tree: files.map(([name, content]) => ({path: name, mode: '100644', type: 'blob', content})),
    });
    if (tree.sha === baseTree) return parent;
    const commit = api(`${base}/git/commits`, 'POST', {tree: tree.sha, parents: parent ? [parent] : [],
        message: `${message}\n\nCo-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>`});
    const existing = api(`${base}/git/ref/heads/${branch}`, 'GET', undefined, true);
    if (existing) api(`${base}/git/refs/heads/${branch}`, 'PATCH', {sha: commit.sha, force: false});
    else api(`${base}/git/refs`, 'POST', {ref: `refs/heads/${branch}`, sha: commit.sha});
    return commit.sha;
}

function main() {
    const upstream = api(`repos/${config.repository}/commits/${config.source_ref}`);
    const cwd = path.resolve(__dirname, '..', '..');
    const local = spawnSync('git', ['rev-parse', 'HEAD'], {cwd, encoding: 'utf8'});
    if (local.status !== 0 || local.stdout.trim() !== upstream.sha)
        throw new Error('Push the tested upstream feature-branch commit before deploying');
    const base = `repos/${config.execution_repository}`;
    const repository = api(base);
    const branch = repository.default_branch;
    const parent = api(`${base}/git/ref/heads/${branch}`).object.sha;
    const launcher = fs.readFileSync(path.join(__dirname, '..', 'swarm', 'pulse-swarm-workers.yml'), 'utf8');
    const workerCommit = publish(branch, [['.github/workflows/pulse-swarm-workers.yml', launcher]], parent,
        'Configure thin Pulse swarm launcher for upstream feature-branch control');
    let workflow;
    for (let attempt = 0; attempt < 10 && !workflow; ++attempt) {
        workflow = api(`${base}/actions/workflows/pulse-swarm-workers.yml`, 'GET', undefined, true);
        if (!workflow) Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2000);
    }
    if (!workflow) throw new Error('GitHub has not indexed the worker workflow yet; rerun deployment');
    if (workflow.state !== 'active') api(`${base}/actions/workflows/pulse-swarm-workers.yml/enable`, 'PUT');
    const siteBranch = 'pulse-swarm-pages';
    const existing = api(`${base}/git/ref/heads/${siteBranch}`, 'GET', undefined, true);
    const siteRoot = path.join(__dirname, '..', 'swarm', 'site');
    const files = ['index.html', 'style.css', 'app.js', '.nojekyll'].map(name =>
        [name, fs.readFileSync(path.join(siteRoot, name), 'utf8')]);
    files.push(['config.json', JSON.stringify(config, null, 2)]);
    const siteCommit = publish(siteBranch, files, existing?.object.sha,
        `Publish Pulse swarm dashboard from ${config.repository}@${upstream.sha}`);
    let pages = api(`${base}/pages`, 'GET', undefined, true);
    if (pages && (pages.source?.branch !== siteBranch || pages.source?.path !== '/'))
        throw new Error('Existing Pages site has a different source; refusing to replace it');
    if (!pages) pages = api(`${base}/pages`, 'POST', {source: {branch: siteBranch, path: '/'}, build_type: 'legacy'});
    console.log(JSON.stringify({upstream: upstream.sha, worker_commit: workerCommit,
        site_commit: siteCommit, dashboard: pages.html_url}, null, 2));
}

if (require.main === module) {
    try { main(); } catch (error) { console.error(error.message); process.exitCode = 1; }
}
