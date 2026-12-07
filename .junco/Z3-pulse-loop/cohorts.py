"""Host-owned Pulse discovery inputs. Only `provision` has a network path."""

import argparse
import contextlib
import ctypes
import errno
import hashlib
import importlib
import json
import os
from pathlib import Path
import pwd
import re
import stat
import subprocess
import sys
import tempfile

BENCH = '273e4d2e88084cc49b736da0538fe1164406ca46'
BENCH_TREE = '0d0f86befc656f85a861fc10167ab3c71a963c80'
BENCH_URL = 'https://github.com/Z3Prover/bench.git'
SOURCE = 'a5da979aad0bdd976d5c08952ba73de3c17dc95f'
Z3TEST = '91c60596fd6a43de189a1ccba8080a3b48797537'
ADAPTER = 'scripts/run_pulse_checker_parallel.py'
ADAPTER_SHA = '5e78183bfecf02bf4e7c6da40ed539b6998bbb1b33d28b428b8ca3406455c163'
EXTENDED = 'smtlib-extended.json'
TOOLS = {
    'run_checker_regressions.py': ('fstar/tools/run_checker_regressions.py', '4856282b9643a034b8fedc5bc7cb56441aa747102ed2f4efb9607efd2031d937'),
    'sample_checker_benchmarks.py': ('fstar/tools/sample_checker_benchmarks.py', 'd55894822b4c72cf5973b8c9385ec6cf1f3d03cfb0a2964e8860d20fbe7d5c38'),
    'prepare_checker_qfff.py': ('fstar/tools/prepare_checker_qfff.py', '9e45c6d457f14567a58131d7c5cdfbb28f007bef73509a770aa96e4bff17ddb9'),
    EXTENDED: ('fstar/benchmarks/smtlib-sample/manifest.json', 'f1a38531f1db019b01b72cf9789f9a8948532e2010fc0fadc25b09da85ff12f9'),
}
BASE = 'regressions/smtlib-sample/manifest.json'
BV = 'regressions/smtlib-qfbv/manifest.json'
GENERATOR = 'regressions/finite_field/test_qfff.py'
Z_FILES = {
    BASE: 'ea0349ec8af0fe55353ade9258e82c6c0ef8198b9d487c0cf306de4556c7483e',
    BV: 'fb2dd9158abaf21c2e460ecf9ec72128ed0550143253200b4ef1682edf9ed415',
    GENERATOR: '589370938165791ef388087639e6030d728ff7174272f7fcf662b481a1f7469a',
}
COUNT = {'qfff': 25, 'smtlib-sample': 225, 'smtlib-extended': 285,
         'qfbv': 300, 'fstar-build': 583, 'proofs': 17}
FIXED = {'qfbv': 'regressions/smtlib-qfbv', 'proofs': 'regressions/proofs', 'fstar-build': 'inputs/fstar-build'}
# CPython 3.12 Linux x86_64 zstandard 0.25.0 wheel: sorted sha256sum of package files.
ZSTD = '5adc9024b682d535d7e8c3f0c0af8ca6ca5e14e8f3831e38f12894b20a1dc520'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def absolute(text):
    p = Path(text)
    need(p.is_absolute() and str(p) == text and p.resolve(strict=True) == p, f'noncanonical path: {text}')
    return p


def owned(path, *, directory=False, private=False, wheel=False):
    st = path.lstat()
    need(path.resolve(strict=True) == path and st.st_uid == os.getuid() and not st.st_mode & 0o022,
         f'noncanonical, foreign or writable by others: {path}')
    if directory:
        need(stat.S_ISDIR(st.st_mode) and (not private or stat.S_IMODE(st.st_mode) == 0o700),
             f'expected {"private " if private else ""}directory: {path}')
    else:
        need(stat.S_ISREG(st.st_mode) and (wheel or st.st_nlink == 1), f'not an owned, unaliased regular file: {path}')
    return st


def digest(path, *, wheel=False):
    owned(path, wheel=wheel)
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def checked(path, expected):
    need(digest(path) == expected, f'SHA-256 mismatch: {path}')


def exclusive(path, data):
    with path.open('xb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())


def install(src, dst):
    # rename() may overwrite another reservation, even when installing directories.
    rename = ctypes.CDLL(None, use_errno=True).renameat2
    if rename(-100, os.fsencode(src), -100, os.fsencode(dst), 1):  # RENAME_NOREPLACE
        e = ctypes.get_errno()
        raise OSError(e, os.strerror(e), str(dst))
    fd = os.open(dst.parent, os.O_DIRECTORY | os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def git(repo, *args, fetch=False):
    env = {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C', 'HOME': '/nonexistent', 'GIT_TERMINAL_PROMPT': '0',
           'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': '/dev/null', 'GIT_OPTIONAL_LOCKS': '0',
           'GIT_NO_REPLACE_OBJECTS': '1', 'GIT_ALLOW_PROTOCOL': 'https' if fetch else ''}
    opts = ['-c', 'core.hooksPath=/dev/null', '-c', 'core.fsmonitor=false', '-c', 'core.untrackedCache=false']
    if fetch:
        # Host-only fetch from the fixed bench origin; helper credentials never enter a runner's environment.
        env['HOME'] = pwd.getpwuid(os.getuid()).pw_dir
        opts += ['-c', 'credential.https://github.com.helper=!/usr/bin/gh auth git-credential',
                 '-c', 'http.followRedirects=false']
    return subprocess.check_output(['/usr/bin/git', *opts, '-C', str(repo), *args], env=env)


def checkout(repo):
    owned(repo, directory=True)
    owned(repo / '.git', directory=True)
    need(git(repo, 'rev-parse', '--show-toplevel', '--absolute-git-dir').decode().splitlines() ==
         [str(repo), str(repo / '.git')], f'not a standalone checkout: {repo}')


def clean(repo, pin):
    checkout(repo)
    need(git(repo, 'rev-parse', 'HEAD').decode().strip() == pin, f'wrong pinned revision: {repo}')
    need(not git(repo, 'status', '--porcelain=v1', '-z', '--untracked-files=all', '--ignored', '--ignore-submodules=none'),
         f'dirty, ignored or untracked inputs: {repo}')


def tree_entries(repo, *args):
    for row in git(repo, 'ls-tree', '-z', *args).split(b'\0'):
        if row:
            header, name = row.decode().split('\t', 1)
            mode, kind, oid = header.split()
            yield name, (mode, kind, oid)


def tree_files(root, *, skip_git=False):
    owned(root, directory=True)
    for child in root.iterdir():
        if skip_git and child.name == '.git':
            continue
        if stat.S_ISDIR(child.lstat().st_mode):
            yield from tree_files(child)
        else:
            owned(child)
            yield child


def verify_tracked(repo, paths, entries):
    seen = set()
    for path in paths:
        name = path.relative_to(repo).as_posix()
        need(name in entries, f'untracked input: {name}')
        mode, kind, oid = entries[name]
        st = owned(path)
        need(kind == 'blob' and mode == ('100755' if st.st_mode & 0o100 else '100644'), f'wrong git mode: {name}')
        blob = hashlib.sha1(f'blob {st.st_size}\0'.encode())
        with path.open('rb') as f:
            hashlib.file_digest(f, lambda: blob)
        need(blob.hexdigest() == oid, f'tracked bytes differ: {name}')
        seen.add(name)
    need(seen == entries.keys(), f'missing tracked files under {repo}')


def verify_bench(bench):
    clean(bench, BENCH)
    need(git(bench, 'config', '--get', 'remote.origin.url').decode().strip() == BENCH_URL and
         sorted(git(bench, 'sparse-checkout', 'list').decode().splitlines()) == ['inputs/fstar-build', 'scripts'],
         'wrong bench origin or sparse selection')
    need(git(bench, 'rev-parse', BENCH + ':inputs/fstar-build').decode().strip() == BENCH_TREE, 'wrong bench input tree')
    entries = dict(tree_entries(bench, '-r', BENCH, '--', 'scripts', 'inputs/fstar-build'))
    # Cone mode also checks out non-directories in the ancestors of both cones.
    for prefix in ('', 'inputs/'):
        tree = BENCH + (':inputs' if prefix else '')
        entries.update((prefix + n, e) for n, e in tree_entries(bench, tree) if e[1] != 'tree')
    verify_tracked(bench, tree_files(bench, skip_git=True), entries)
    checked(bench / ADAPTER, ADAPTER_SHA)


def verify_z3test(z):
    clean(z, Z3TEST)
    need(all(row.startswith(b'H ') for row in git(z, 'ls-files', '-vz').split(b'\0') if row), 'z3test has hidden index entries')
    for name, sha in Z_FILES.items():
        checked(z / name, sha)


def stage_bench(a):
    dest = a / 'bench'
    if not os.path.lexists(dest):
        with tempfile.TemporaryDirectory(dir=a, prefix='.checkout-') as tmp:
            b = Path(tmp) / 'bench'
            b.mkdir(mode=0o700)
            git(b, 'init', '--quiet', '--template=')
            git(b, 'remote', 'add', 'origin', BENCH_URL)
            git(b, 'config', 'remote.origin.promisor', 'true')
            git(b, 'config', 'remote.origin.partialclonefilter', 'blob:none')
            git(b, 'fetch', '--depth=1', '--filter=blob:none', '--no-tags', 'origin', BENCH, fetch=True)
            git(b, 'sparse-checkout', 'set', '--cone', 'scripts', 'inputs/fstar-build')
            git(b, 'checkout', '--quiet', '--detach', BENCH, fetch=True)
            verify_bench(b)
            install(b, dest)
        return
    verify_bench(dest)


def tools(a, repo, provision):
    dest = a / 'tools'
    blobs = {}
    for name, (source, sha) in TOOLS.items():
        data = git(repo, 'cat-file', 'blob', SOURCE + ':' + source)
        need(hashlib.sha256(data).hexdigest() == sha, f'publisher helper object mismatch: {source}')
        blobs[name] = data
    if provision and not os.path.lexists(dest):
        with tempfile.TemporaryDirectory(dir=a, prefix='.helpers-') as tmp:
            staged = Path(tmp) / 'tools'
            staged.mkdir(mode=0o700)
            for name, data in blobs.items():
                exclusive(staged / name, data)
            install(staged, dest)
    owned(dest, directory=True, private=True)
    need({p.name for p in dest.iterdir()} == set(TOOLS), 'unexpected or missing files in tools')
    for name, (_, sha) in TOOLS.items():
        checked(dest / name, sha)


def runtime(a):
    v = a / 'venv'
    owned(v, directory=True, private=True)
    need((sys.flags.no_site or Path(sys.prefix) == v) and sys.version_info[:2] == (3, 12) and
         Path(sys.executable).parent == v / 'bin' and Path(sys.executable).resolve() == Path('/usr/bin/python3.12'),
         'must run using the private /usr/bin/python3.12 venv')
    site = v / 'lib/python3.12/site-packages'
    owned(site, directory=True)
    need({p.name for p in site.iterdir()} == {'zstandard', 'zstandard-0.25.0.dist-info'}, 'unexpected venv package or import hook')
    pkg = site / 'zstandard'
    owned(pkg, directory=True)
    # uv can hard-link wheel contents from its download cache; bind the actual bytes, not its RECORD claims.
    lines = ''.join(f'{digest(p, wheel=True)}  zstandard/{p.name}\n' for p in sorted(pkg.iterdir()))
    need(hashlib.sha256(lines.encode()).hexdigest() == ZSTD, 'wrong zstandard wheel contents')
    if sys.flags.no_site:
        sys.path.append(str(site))
    zstd = importlib.import_module('zstandard')
    need(Path(zstd.__file__) == pkg / '__init__.py' and zstd.__version__ == '0.25.0', 'wrong zstandard import')


def layout(a, repo, z):
    owned(a, directory=True, private=True)
    owned(a.parent, directory=True)
    checkout(repo)
    need(a == repo.parent / 'pulse-discovery-assets' and not any((p / '.git').exists() for p in (a, *a.parents)) and
         not a.is_relative_to(z) and not z.is_relative_to(a), 'assets must be a private sibling outside all checkouts')


def identity(a, repo, z, provision=False):
    layout(a, repo, z)
    runtime(a)
    verify_z3test(z)
    if provision:
        stage_bench(a)
    else:
        verify_bench(a / 'bench')
    tools(a, repo, provision)
    return {'benchCommit': BENCH, 'benchTree': BENCH_TREE, 'adapterSha256': ADAPTER_SHA,
            'sourceCommit': SOURCE, 'tools': {n: v[1] for n, v in TOOLS.items()},
            'z3testCommit': Z3TEST, 'z3testFiles': Z_FILES, 'cohortsSha256': digest(Path(__file__).resolve()),
            'python': sys.version, 'zstandard': '0.25.0', 'zstandardWheelContentsSha256': ZSTD}


def helpers(a):
    dest = a / 'tools'
    sys.path.insert(0, str(dest))
    try:
        mods = [importlib.import_module(n) for n in ('run_checker_regressions', 'sample_checker_benchmarks', 'prepare_checker_qfff')]
        for mod in mods:
            need(Path(mod.__file__) == dest / (mod.__name__ + '.py'), 'helper import did not resolve to pinned bytes')
        return mods
    finally:
        sys.path.pop(0)


def sample_specs(sampler, source, skip):
    doc = json.loads(source.read_bytes())
    specs = sampler.archive_specs(doc)
    need(not skip or any(e['logic'] == skip for e, _ in specs), 'skip not present in source')
    return doc, [(e, n) for e, n in specs if e['logic'] != skip]


def cached(sampler, cache, entry, provision):
    owned(cache, directory=True, private=True)
    dest = cache / entry['sha256']
    if provision and not os.path.lexists(dest):
        with tempfile.TemporaryDirectory(dir=cache, prefix='.download-') as tmp:
            staged = Path(tmp) / 'download'
            sampler.download_archive(staged, entry, 600)
            owned(staged)
            sampler.verify_archive(staged, entry)
            install(staged, dest)
        return dest
    if not provision and not os.path.lexists(dest):
        raise BlockingIOError(errno.EAGAIN, f'missing provisioned archive: {entry["sha256"]}')
    owned(dest)
    if provision:
        sampler.verify_archive(dest, entry)
    # sample_archive verifies every cache hit before decompressing it.
    return dest


def sampled(sampler, source, output, cache, seed, skip):
    doc, specs = sample_specs(sampler, source, skip)
    output.mkdir(mode=0o700)
    cases, archives = [], []
    for entry, count in specs:
        selected, eligible = sampler.sample_archive(cached(sampler, cache, entry, False), entry, count, seed)
        archives.append({**entry, 'eligible_unsat': eligible})
        for relative, member, content in selected:
            dest = output / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            exclusive(dest, content)
            cases.append({'path': relative, 'logic': entry['logic'], 'archive_member': member,
                          'sha256': hashlib.sha256(content).hexdigest()})
    result = {'schema_version': 1, 'source': doc['source'], 'seed': seed,
              'source_manifest_sha256': digest(source), 'per_logic': {e['logic']: n for e, n in specs},
              'selection': 'Lowest SHA-256(seed NUL logic NUL relative POSIX path) priorities '
                           'among regular UNSAT-annotated .smt2 files, independently per logic',
              'max_input_bytes': sampler.MAX_INPUT_BYTES, 'archives': archives,
              'cases': sorted(cases, key=lambda c: c['path'])}
    if 'license' in doc:
        result['license'] = doc['license']
    exclusive(output / 'manifest.json', (json.dumps(result, indent=2) + '\n').encode())


def sample_sources(a, z):
    return {'smtlib-sample': (z / BASE, None), 'smtlib-extended': (a / 'tools' / EXTENDED, 'QF_BV')}


def provision_cache(a, z, sampler):
    cache = a / 'archives'
    cache.mkdir(mode=0o700, exist_ok=True)
    for source, skip in sample_sources(a, z).values():
        for entry, _ in sample_specs(sampler, source, skip)[1]:
            cached(sampler, cache, entry, True)


def selection(a, z, rd, cohort, seed, ids, mods, old=None):
    runner, sampler, qfff = mods
    need(isinstance(seed, str) and 0 < len(seed) <= 1024 and '\0' not in seed, 'invalid discovery seed')
    path = FIXED.get(cohort, '.')
    if cohort in FIXED:
        root = a / 'bench' if cohort == 'fstar-build' else z
        manifest = z / BV if cohort == 'qfbv' else None
        if root == z:
            verify_tracked(z, tree_files(z / path), dict(tree_entries(z, '-r', Z3TEST, '--', path)))
    else:
        if old is None:
            # Never reactivate an interrupted preparation directory.
            root = Path(tempfile.mkdtemp(dir=rd, prefix='prep-')) / 'inputs'
            if cohort == 'qfff':
                with contextlib.redirect_stdout(sys.stderr):
                    qfff.prepare(z, root, seed)
            else:
                source, skip = sample_sources(a, z)[cohort]
                sampled(sampler, source, root, a / 'archives', seed, skip)
        else:
            root = absolute(old['root'])
        need(root.parent.parent == rd and root.name == 'inputs' and re.fullmatch(r'prep-[a-z0-9_]{8}', root.parent.name),
             'unbound preparation root')
        owned(root.parent, directory=True, private=True)
        owned(root, directory=True, private=True)
        manifest = root / 'manifest.json'
    paths, count = runner.discover(root, path, 0)
    need(count == COUNT[cohort], f'{cohort}: expected {COUNT[cohort]}, found {count}')
    if manifest:
        owned(manifest)
        for p in paths:
            owned(p)
        metadata = runner.verify_manifest(root, path, manifest, paths)
        hashes = metadata['input_sha256']
        if cohort not in FIXED:
            need(set(tree_files(root)) == {*paths, manifest}, 'unexpected files in prepared inputs')
            need(metadata['manifest']['seed'] == seed, 'prepared manifest seed mismatch')
            if cohort != 'qfff':
                need(metadata['manifest']['source_manifest_sha256'] == digest(sample_sources(a, z)[cohort][0]),
                     'sample source manifest mismatch')
    else:
        hashes = {p.relative_to(root).as_posix(): digest(p) for p in paths}
    return {'cohort': cohort, 'seed': seed, 'root': str(root), 'corpusPath': path,
            'corpusCommit': BENCH if cohort == 'fstar-build' else SOURCE if cohort == 'smtlib-extended' else Z3TEST,
            'manifest': str(manifest) if manifest else None, 'manifestSha256': digest(manifest) if manifest else None,
            'identity': ids, 'cases': [{'path': n, 'sha256': hashes[n]} for n in (p.relative_to(root).as_posix() for p in paths)]}


def canonical(obj):
    return (json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def freeze(a, z, rd, cohort, seed, ids, mods, verify):
    owned(rd, directory=True, private=True)
    seal = rd / 'selection.json'
    if verify:
        owned(seal)
        raw = seal.read_bytes()
        old = json.loads(raw)
        result = selection(a, z, rd, cohort, seed, ids, mods, old)
        need(raw == canonical(result), 'frozen selection changed or not bound to this cohort/seed')
    else:
        need(not os.path.lexists(seal), 'selection already frozen')
        result = selection(a, z, rd, cohort, seed, ids, mods)
        with tempfile.TemporaryDirectory(dir=rd, prefix='.freeze-') as tmp:
            staged = Path(tmp) / 'selection.json'
            exclusive(staged, canonical(result))
            install(staged, seal)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='operation', required=True)
    for op in ('provision', 'identity', 'prepare', 'verify-selection'):
        cmd = subs.add_parser(op)
        for name in ('assets', 'repo', 'z3test'):
            cmd.add_argument('--' + name, required=True, type=absolute)
        if op in ('prepare', 'verify-selection'):
            cmd.add_argument('--round', type=absolute, required=True)
            cmd.add_argument('--cohort', choices=COUNT, required=True)
            cmd.add_argument('--seed', required=True)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    os.umask(0o077)
    os.environ.clear()
    os.environ.update(PATH='/usr/bin:/bin', HOME='/nonexistent', LC_ALL='C', GIT_CONFIG_GLOBAL='/dev/null',
                      GIT_CONFIG_NOSYSTEM='1', GIT_NO_REPLACE_OBJECTS='1', GIT_ALLOW_PROTOCOL='', GIT_TERMINAL_PROMPT='0')
    a, repo, z = args.assets, args.repo, args.z3test
    provision = args.operation == 'provision'
    ids = identity(a, repo, z, provision)
    mods = helpers(a)
    if provision:
        provision_cache(a, z, mods[1])
    result = ids
    if args.operation in ('prepare', 'verify-selection'):
        rd = args.round
        need(not any(rd.is_relative_to(p) or p.is_relative_to(rd) for p in (a, repo, z)) and
             not any((p / '.git').exists() for p in (rd, *rd.parents)), 'round overlaps assets or checkout')
        result = freeze(a, z, rd, args.cohort, args.seed, ids, mods, args.operation == 'verify-selection')
    sys.stdout.buffer.write(canonical(result))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        print(f'cohorts: {exc}', file=sys.stderr)
        sys.exit(75 if isinstance(exc, OSError) and exc.errno in (errno.ENOSPC, errno.EDQUOT, errno.EAGAIN) else 1)
