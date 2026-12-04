"""Reuse a pre-agent native build only against an immutable Actions receipt."""

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import tempfile


BASE = Path('/var/tmp/pulse-swarm-cache-v1')


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(data)
    return h.hexdigest()


def members(archive):
    entries = archive.getmembers()
    for entry in entries:
        p = PurePosixPath(entry.name)
        if (p.is_absolute() or '..' in p.parts or not p.parts or
                p.parts[0] not in ('z3', 'checked') or
                not (entry.isfile() or entry.isdir())):
            raise ValueError('Unsafe native build snapshot')
        timestamp = entry.pax_headers.get('pulse.mtime_ns')
        if timestamp is not None and (not re.fullmatch(r'[0-9]{1,19}', timestamp) or
                                      int(timestamp) >= 1 << 63):
            raise ValueError('Invalid native build timestamp')
    return entries


def location(task, source):
    if not re.fullmatch(r'fstar-[1-4]', task['lane']):
        raise ValueError('Invalid build-cache lane')
    if not re.fullmatch(r'[a-f0-9]{64}', task['cpp_context']):
        raise ValueError('Invalid build-cache source context')
    identity = [task['cpp_context'], str(source), digest(Path(__file__))]
    for name in ('c++', 'cmake', 'ocamlopt', 'ocamlfind'):
        executable = shutil.which(name)
        if not executable:
            raise ValueError(f'Native build-cache tool missing: {name}')
        identity += [str(Path(executable).resolve()), digest(Path(executable).resolve())]
    for name in ('zarith.cmxa', 'libzarith.a'):
        zarith = subprocess.check_output(['ocamlfind', 'query', 'zarith'], text=True).strip()
        identity.append(digest(Path(zarith) / name))
    key = hashlib.sha256(json.dumps(identity).encode()).hexdigest()
    directory = BASE / task['lane'] / key
    for p in (BASE, directory.parent, directory):
        if p.is_symlink():
            raise ValueError('Build-cache directories must not be symlinks')
        p.mkdir(mode=0o700, exist_ok=True)
    return directory, key


def restore(directory, key, task, job, receipt, validation=False):
    snapshot = directory / 'baseline.tar'
    trusted = None
    if receipt.is_file() and not receipt.is_symlink() and receipt.stat().st_size <= 65536:
        document = json.loads(receipt.read_text(encoding='utf-8-sig'))
        if (document.get('key') == key and snapshot.is_file() and not snapshot.is_symlink()
                and digest(snapshot) == document.get('sha256')):
            trusted = document
    for name in ('z3', 'checked', 'fstar', 'fstar-validation'):
        target = directory / name
        if target.is_symlink():
            raise ValueError('Active cache directory must not be a symlink')
        if target.exists():
            shutil.rmtree(target)
    active = directory / ('fstar-validation' if validation else 'fstar')
    if trusted:
        with tarfile.open(snapshot) as archive:
            entries = members(archive)
            archive.extractall(directory, members=entries)
            for entry in reversed(entries):
                if 'pulse.mtime_ns' in entry.pax_headers:
                    timestamp = int(entry.pax_headers['pulse.mtime_ns'])
                    os.utime(directory / entry.name, ns=(timestamp, timestamp))
        checked = directory / 'checked'
        if not validation and trusted.get('checker_context') == task['checker_context'] and checked.is_dir():
            shutil.copytree(checked, active)
    active.mkdir(exist_ok=True)
    return {'z3': str(directory / 'z3'), 'checked': str(active), 'key': key, 'restored': bool(trusted)}


def snapshot(directory, key, task, job, cpp_only=False):
    checked = directory / 'checked'
    active = directory / 'fstar'
    if active.is_symlink():
        raise ValueError('Active checked cache must not be a symlink')
    if not active.exists():
        active = job / 'build/cache'
    if checked.is_symlink():
        raise ValueError('Checked cache must not be a symlink')
    if checked.exists():
        shutil.rmtree(checked)
    checked.mkdir()
    for p in ([] if cpp_only else active.glob('*.checked')):
        if p.is_file() and not p.is_symlink():
            shutil.copy2(p, checked / p.name)
    fd, filename = tempfile.mkstemp(prefix='baseline-', suffix='.tar', dir=directory)
    os.close(fd)

    def preserve_timestamp(entry):
        if entry.isfile() or entry.isdir():
            # Float tar mtimes can invalidate Ninja's nanosecond dependency records.
            entry.pax_headers['pulse.mtime_ns'] = str((directory / entry.name).stat().st_mtime_ns)
        return entry

    try:
        with tarfile.open(filename, 'w') as archive:
            archive.add(directory / 'z3', arcname='z3', recursive=True, filter=preserve_timestamp)
            archive.add(checked, arcname='checked', recursive=True, filter=preserve_timestamp)
        with tarfile.open(filename) as archive:
            members(archive)
        os.replace(filename, directory / 'baseline.tar')
    finally:
        if Path(filename).exists():
            Path(filename).unlink()
    receipt = {'schema_version': 1, 'key': key, 'sha256': digest(directory / 'baseline.tar'),
               'checker_context': task['checker_context'], 'cpp_context': task['cpp_context'], 'cpp_only': cpp_only}
    (job / 'accepted').mkdir(exist_ok=True)
    (job / 'accepted/cache-receipt.json').write_text(json.dumps(receipt), encoding='utf-8')
    previous = sorted((p for p in directory.parent.iterdir() if p != directory and
                       re.fullmatch(r'[a-f0-9]{64}', p.name) and p.is_dir() and not p.is_symlink()),
                      key=lambda p: p.stat().st_mtime, reverse=True)
    for old in previous[1:]:
        shutil.rmtree(old)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('restore', 'snapshot'))
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--validation', action='store_true')
    parser.add_argument('--cpp-only', action='store_true')
    args = parser.parse_args()
    task = json.loads((args.root / 'task.json').read_text(encoding='utf-8-sig'))
    directory, key = location(task, args.source)
    result = (snapshot(directory, key, task, args.root, args.cpp_only) if args.action == 'snapshot' else
              restore(directory, key, task, args.root,
                      args.root / ('accepted-trusted' if args.validation else 'accepted-previous') / 'cache-receipt.json',
                      args.validation))
    print(json.dumps(result))


if __name__ == '__main__':
    main()
