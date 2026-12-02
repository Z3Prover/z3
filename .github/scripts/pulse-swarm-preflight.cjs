const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');

function checkReadiness({execute = (file, args) => spawnSync(file, args,
    {encoding: 'utf8', timeout: file === 'wsl.exe' ? 120000 : 15000,
        maxBuffer: 256 * 1024, windowsHide: true}),
    exists = fs.existsSync, env = process.env} = {}) {
    const checks = [];
    const paths = [];
    const text = result => `${result.stdout || ''}\n${result.stderr || ''}`.replace(/\0/g, '').trim();
    const identity = execute('whoami.exe', ['/user', '/fo', 'csv', '/nh']);
    const sid = /,"(S-[0-9-]+)"\s*$/.exec(text(identity))?.[1];
    const accountReady = identity.status === 0 && sid && sid !== 'S-1-5-18';
    checks.push({name: 'Windows account', ok: !!accountReady, detail: !sid ?
        'Cannot determine the Windows account SID; readiness is unconfirmed.' : accountReady ?
        'Not LocalSystem; WSL execution is checked separately.' :
        'WSL cannot run as LocalSystem. Run the runner under a regular Windows account with its WSL distribution configured; no account changes were attempted.'});
    if (!accountReady) return {ready: false, checks, paths};

    function probe(name, file, args, accept = () => true) {
        const result = execute(file, args);
        const detail = text(result);
        checks.push({name, ok: result.status === 0 && !result.error && accept(detail),
            detail: (detail || result.error?.message || `Exit code ${result.status}`).slice(0, 4096)});
    }
    function locate(file, fallback) {
        const result = execute('where.exe', [file]);
        const found = result.status === 0 ? text(result).split(/\r?\n/)[0] : fallback;
        return found && exists(found) ? found : file;
    }
    const vswhere = path.win32.join(env['ProgramFiles(x86)'] || 'C:\\Program Files (x86)',
        'Microsoft Visual Studio', 'Installer', 'vswhere.exe');
    if (exists(vswhere)) paths.push(path.win32.dirname(vswhere));
    const vs = execute(vswhere, ['-latest', '-products', '*', '-requires',
        'Microsoft.VisualStudio.Component.VC.Tools.x86.x64', '-property', 'installationPath']);
    const installation = vs.status === 0 ? text(vs).split(/\r?\n/)[0] : '';
    checks.push({name: 'Visual Studio C++', ok: !!installation, detail: installation || 'C++ tools not found by vswhere.'});
    const bundled = installation ? path.win32.join(installation, 'Common7', 'IDE', 'CommonExtensions', 'Microsoft', 'CMake') : '';
    for (const [file, subdir] of [['cmake.exe', 'CMake\\bin'], ['ninja.exe', 'Ninja']]) {
        const executable = locate(file, bundled && path.win32.join(bundled, subdir, file));
        probe(file, executable, ['--version']);
        if (executable !== file) paths.push(path.win32.dirname(executable));
    }
    probe('Python', 'python.exe', ['--version'], output => /Python 3\./.test(output));
    const fstar = locate('fstar.exe', env.SWARM_FSTAR || 'C:\\fstar\\fstar\\bin\\fstar.exe');
    probe('F* 2026.10.25', fstar, ['--version'], output => output.includes('2026.10.25'));
    probe('WSL OCaml build tools', 'wsl.exe', ['--exec', 'sh', '-lc',
        'set -eu; command -v cmake; command -v python3; ' +
        'printf "#include <concepts>\\nstatic_assert(std::integral<int>);\\n" | c++ -std=c++20 -x c++ -fsyntax-only -; ' +
        'test "$(opam exec --switch=fstar53 -- ocamlc -version)" = "5.3.0"; ' +
        'opam exec --switch=fstar53 -- ocamlfind query zarith']);
    return {ready: checks.every(check => check.ok), checks, paths: [...new Set(paths)], fstar,
        visual_studio: installation};
}

if (require.main === module) {
    try {
        const result = checkReadiness();
        const directory = path.join(process.env.SWARM_ROOT, 'readiness');
        fs.mkdirSync(directory, {recursive: true});
        const report = `# Runner build readiness: ${result.ready ? 'READY' : 'BLOCKED'}\n\n` +
            result.checks.map(check => `## ${check.name}: ${check.ok ? 'OK' : 'BLOCKED'}\n\n${check.detail}\n`).join('\n') +
            '\nNo inference or system-wide installation was performed by this check.\n';
        fs.writeFileSync(path.join(directory, 'readiness.json'), JSON.stringify(result, null, 2));
        fs.writeFileSync(path.join(directory, 'report.md'), report);
        if (process.env.GITHUB_STEP_SUMMARY) fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY, report);
        if (result.ready) {
            if (process.env.GITHUB_PATH) fs.appendFileSync(process.env.GITHUB_PATH, result.paths.join('\n') + '\n');
            if (process.env.GITHUB_ENV) fs.appendFileSync(process.env.GITHUB_ENV, `SWARM_FSTAR=${result.fstar}\n`);
        } else {
            console.error('Runner build prerequisites failed. See the readiness report. No inference was started.');
            process.exitCode = 1;
        }
    } catch (error) { console.error(error.message); process.exitCode = 1; }
}

module.exports = {checkReadiness};
