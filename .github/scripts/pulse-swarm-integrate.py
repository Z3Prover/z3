"""Host-side integration controller; candidate execution has no writable attestation mounts."""

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'fstar' / 'tools'))
from run_swarm_scope import complete, measure, read_json


def container_command(image, name, work, command, *, source=None, writable=False):
    if not re.fullmatch(r'sha256:[a-f0-9]{64}', image):
        raise ValueError('An immutable local image ID is required')
    if not re.fullmatch(r'pulse-integration-[a-f0-9]{32}', name):
        raise ValueError('Invalid isolated container identity')
    work = work.resolve(strict=True)
    args = ['docker', 'run', '--rm', '--init', '--interactive', '--name', name,
            '--network=none', '--read-only', '--cap-drop=ALL',
            '--security-opt=no-new-privileges', '--pids-limit=512',
            '--memory=6g' if writable else '--memory=4g', '--cpus=4', '--user', f'{os.getuid()}:{os.getgid()}',
            '--tmpfs', '/tmp:rw,nosuid,nodev,size=2g',
            '--env', 'LD_LIBRARY_PATH=/work/cpp/install/lib:/opt/opam/fstar53/lib/stublibs',
            '--mount', f'type=bind,src={work},dst=/work' + ('' if writable else ',readonly')]
    if not writable:
        command = ['sh', '-c', 'ulimit -v 4194304 && exec "$@"', 'pulse-replay', *command]
    if source is not None:
        args += ['--mount', f'type=bind,src={source.resolve(strict=True)},dst=/source,readonly',
                 '--mount', f'type=bind,src={(source.parent / "pulse-corpus").resolve(strict=True)},dst=/corpus,readonly',
                 '--env', 'Z3TEST_DIR=/corpus',
                 '--workdir', '/source']
    return args + [image, *command]


def remove_container(name):
    subprocess.run(['docker', 'rm', '--force', name], stdout=subprocess.DEVNULL,
                   stderr=subprocess.DEVNULL, check=False)


def execute(image, work, command, log, *, source=None):
    name = 'pulse-integration-' + uuid.uuid4().hex
    monitored = ['bash', '-c', '''"$@"
status=$?
for metric in memory.events memory.peak; do
    printf '\\npulse-integration-resource %s\\n' "$metric"
    cat "/sys/fs/cgroup/$metric"
done
exit "$status"
''', 'pulse-build', *command]
    try:
        with log.open('wb') as stream:
            subprocess.run(container_command(image, name, work, monitored, source=source, writable=True),
                           stdout=stream, stderr=subprocess.STDOUT, check=True)
    finally:
        remove_container(name)


def build_cpp(image, root, source):
    work = root / 'trusted-cpp'
    work.mkdir()
    script = '''set -euo pipefail
cmake -S /source -B /work/cpp -G Ninja -DCMAKE_BUILD_TYPE=Release \\
  -DCMAKE_INSTALL_PREFIX=/work/cpp/install -DBUILD_SHARED_LIBS=OFF \\
  -DZ3_BUILD_OCAML_BINDINGS=ON -DZ3_INSTALL_OCAML_BINDINGS=ON \\
  -DZ3_BUILD_EXECUTABLE=ON -DZ3_BUILD_TEST_EXECUTABLES=OFF -DZ3_ENABLE_EXAMPLE_TARGETS=OFF \\
  -DCMAKE_INSTALL_LIBDIR=lib -DZ3_OCAML_PACKAGE_INSTALLDIR=lib/ocaml/z3 \\
  -DZ3_OCAML_STUB_INSTALLDIR=lib/ocaml/stublibs
cmake --build /work/cpp --parallel 4
cmake --install /work/cpp
'''
    execute(image, work, ['bash', '-c', script], root / 'output' / 'integration-cpp.log', source=source)


def fresh_build(image, root, source, phase, *, tests):
    name = f'{phase}-' + ('full' if tests else 'production')
    work = root / name
    work.mkdir()
    # This snapshot was built before any candidate F*/native/Python execution.
    shutil.copytree(root / 'trusted-cpp' / 'cpp', work / 'cpp', symlinks=True)
    fstar = '/opt/fstar/bin/fstar.exe'
    if phase == 'validation' and tests:
        # Keep single-source dependency tasks without overlapping memory-heavy F* processes.
        wrapper = work / 'serial-fstar'
        wrapper.write_text('''#!/usr/bin/python3
import fcntl
import subprocess
import sys

with open('/work/fstar.lock', 'w') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    result = subprocess.run(['/opt/fstar/bin/fstar.exe', *sys.argv[1:]])
sys.exit(result.returncode if result.returncode >= 0 else 128 - result.returncode)
''', encoding='utf-8')
        wrapper.chmod(0o700)
        fstar = '/work/serial-fstar'
    command = ['pwsh', '-NoLogo', '-NoProfile', '-NonInteractive', '-File',
               '/source/fstar/tools/build_ocaml_checker.ps1', '-FstarExe', fstar,
               '-Z3WindowsBuildDir', '/work/cpp', '-Z3InstallDir', '/work/cpp/install',
               '-CacheDir', '/work/checked', '-ExtractDir', '/work/extract',
               '-WslBuildDir', '/work/native', '-ReportDir', '/work/reports', '-BuildJobs', '4',
               '-VerificationJobs', '2']
    if tests:
        command.append('-RunTests')
    execute(image, work, command, root / 'output' / f'integration-{name}.log', source=source)
    report = work / 'reports' / 'scope-ocaml.json'
    if (not report.resolve().is_relative_to(work.resolve()) or report.is_symlink() or
            not report.is_file() or report.stat().st_size > 4 * 1024 * 1024):
        raise ValueError('Unsafe or missing build scope report')
    (root / 'output' / f'integration-{name}-scope.json').write_bytes(report.read_bytes())
    return work


def replay_targets(image, work, root, source, plan, phase):
    rows = []
    corpus = source.parent / 'pulse-corpus'
    if subprocess.check_output(['git', '-C', str(corpus), 'rev-parse', 'HEAD'], text=True).strip() != plan['corpus_sha']:
        raise ValueError('Integration corpus HEAD changed')
    for index, target in enumerate(plan['targets']):
        name = target['path']
        if (not name.startswith('regressions/fstar-checker/fstar-build/') or
                not name.endswith('.smt2') or '\\' in name or
                any(part in ('', '.', '..') for part in name.split('/'))):
            raise ValueError('Invalid immutable replay target')
        identity = 'pulse-integration-' + uuid.uuid4().hex
        wrapper = root / 'output' / f'{phase}-{index}-checker'
        command = container_command(image, identity, work, ['/work/native/checker'])
        wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n', encoding='utf-8')
        wrapper.chmod(0o700)
        try:
            measured, _ = measure(wrapper, corpus, [corpus.joinpath(*name.split('/'))],
                                  root / 'output' / f'integration-{phase}-{index}', plan['corpus_sha'])
            if (len(measured) != 1 or not complete(measured[0]) or
                    measured[0]['sha256'] != target['sha256'] or
                    measured[0]['expected_queries'] != target['expected_queries'] or
                    any(q.get('verdict') == 'REJECT' for q in measured[0]['queries'])):
                raise ValueError('Incomplete, rejected or mismatched integration replay')
            rows.extend(measured)
        finally:
            # A killed Docker client must not leave the timed-out checker running.
            remove_container(identity)
    return rows


def run(root, source, phase):
    plan = read_json(root / 'integration' / 'integration.json')
    task = read_json(root / 'task.json')
    if subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() != plan['base_sha']:
        raise ValueError('Integration source HEAD changed')
    image = (root / 'image-id').read_text().strip()
    if phase == 'baseline':
        build_cpp(image, root, source)
    elif not task.get('prepared_checker', {}).get('ready'):
        raise ValueError('The pinned baseline has not passed verification')
    full = fresh_build(image, root, source, phase, tests=True)
    shutil.rmtree(full)
    production = fresh_build(image, root, source, phase, tests=False)
    rows = replay_targets(image, production, root, source, plan, phase)
    (root / 'output' / f'integration-{phase}.json').write_text(
        json.dumps(rows, indent=2) + '\n', encoding='utf-8')
    prepared = {'ready': True, 'source_sha': plan['base_sha'], 'control_sha': plan['control_sha'],
                'patch_sha256': plan['patch_sha256'], 'isolated': True, 'fresh_production_rebuild': True,
                'image_id': image}
    task['prepared_checker' if phase == 'baseline' else 'prepared_validation'] = prepared
    (root / 'task.json').write_text(json.dumps(task), encoding='utf-8')
    if phase == 'validation':
        (root / 'output' / 'validation-preparation.json').write_text(json.dumps(prepared), encoding='utf-8')
    shutil.rmtree(production)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--phase', choices=('baseline', 'validation'), required=True)
    args = parser.parse_args()
    run(args.root, args.source, args.phase)
