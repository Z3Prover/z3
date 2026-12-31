"""Local-only fixtures for immutable native build snapshot reuse."""

import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('swarm_cache', Path(__file__).with_name('pulse-swarm-cache.py'))
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='pulse-cache-test-')
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.directory = self.root / 'native'
        (self.directory / 'z3').mkdir(parents=True)
        (self.directory / 'z3/libz3.a').write_text('trusted baseline fixture')
        self.job = self.root / 'job'
        (self.job / 'build/cache').mkdir(parents=True)
        (self.job / 'build/cache/Z3Example.checked').write_text('checked fixture')
        self.task = {'checker_context': 'a' * 64, 'cpp_context': 'b' * 64}
        self.key = 'c' * 64
        cache.snapshot(self.directory, self.key, self.task, self.job)
        self.receipt = self.job / 'accepted/cache-receipt.json'
        self.next = self.root / 'next'
        (self.next / 'build').mkdir(parents=True)

    def test_restores_only_pre_agent_cpp_and_matching_checked_files(self):
        (self.directory / 'z3/libz3.a').write_text('untrusted post-agent change')
        result = cache.restore(self.directory, self.key, self.task, self.next, self.receipt)
        self.assertTrue(result['restored'])
        self.assertEqual((self.directory / 'z3/libz3.a').read_text(), 'trusted baseline fixture')
        self.assertEqual((Path(result['checked']) / 'Z3Example.checked').read_text(), 'checked fixture')
        self.assertFalse((self.next / 'build/cache').exists())

    def test_validation_never_restores_fstar_checked_cache(self):
        result = cache.restore(self.directory, self.key, self.task, self.next, self.receipt, True)
        self.assertTrue(result['restored'])
        self.assertEqual(list(Path(result['checked']).iterdir()), [])
        self.assertFalse((self.next / 'build/cache').exists())

    def test_native_checked_cache_is_receipt_gated_and_snapshotted(self):
        result = cache.restore(self.directory, self.key, self.task, self.next, self.receipt)
        active = Path(result['checked'])
        (active / 'Z3Later.checked').write_text('later verified fixture')
        cache.snapshot(self.directory, self.key, self.task, self.job)
        (active / 'Z3Later.checked').write_text('untrusted change')
        (active / 'Untrusted.checked').write_text('must not survive restore')
        cache.restore(self.directory, self.key, self.task, self.next, self.receipt)
        self.assertEqual((active / 'Z3Later.checked').read_text(), 'later verified fixture')
        self.assertFalse((active / 'Untrusted.checked').exists())

    def test_validation_clears_preexisting_native_cache_without_reusing_it(self):
        active = self.directory / 'fstar-validation'
        active.mkdir()
        (active / 'Untrusted.checked').write_text('candidate cache')
        result = cache.restore(self.directory, self.key, self.task, self.next, self.receipt, True)
        self.assertEqual(Path(result['checked']), active)
        self.assertEqual(list(active.iterdir()), [])

    def test_snapshot_preserves_cpp_dependency_timestamps_exactly(self):
        target = self.directory / 'z3/libz3.a'
        for timestamp in (1690000000123456789, 1690000000123456800):
            with self.subTest(timestamp=timestamp):
                os.utime(target, ns=(timestamp, timestamp))
                expected = target.stat().st_mtime_ns
                cache.snapshot(self.directory, self.key, self.task, self.job)
                cache.restore(self.directory, self.key, self.task, self.next, self.receipt, True)
                self.assertEqual(target.stat().st_mtime_ns, expected)

    @unittest.skipUnless(shutil.which('ninja'), 'needs Ninja')
    def test_restored_ninja_dependency_outputs_do_not_rebuild(self):
        build = self.directory / 'z3'
        source = build / 'input'
        source.write_text('source')
        os.utime(source, ns=(1680000000000000000, 1680000000000000000))
        command = (
            "from pathlib import Path; import os; "
            "Path('output').write_text('object'); "
            "Path('output.d').write_text('output: input\\n'); "
            "Path('executions').open('a').write('compile\\n'); "
            "os.utime('output', ns=(1690000000123456600, 1690000000123456600))"
        )
        python = sys.executable.replace('$', '$$')
        (build / 'build.ninja').write_text(
            f'rule compile\n  command = "{python}" -c "{command}"\n'
            '  depfile = output.d\n  deps = gcc\nbuild output: compile input\n'
        )
        subprocess.run(['ninja'], cwd=build, check=True, capture_output=True, text=True)
        cache.snapshot(self.directory, self.key, self.task, self.job)
        cache.restore(self.directory, self.key, self.task, self.next, self.receipt, True)
        subprocess.run(['ninja'], cwd=build, check=True, capture_output=True, text=True)
        self.assertEqual((build / 'executions').read_text().splitlines(), ['compile'])

    def test_cpp_only_snapshot_does_not_promote_failed_formal_verification(self):
        receipt = cache.snapshot(self.directory, self.key, self.task, self.job, cpp_only=True)
        self.assertTrue(receipt['cpp_only'])
        result = cache.restore(self.directory, self.key, self.task, self.next, self.receipt)
        self.assertTrue(result['restored'])
        self.assertEqual(list(Path(result['checked']).iterdir()), [])

    def test_checker_changes_keep_cpp_but_not_old_fstar_cache(self):
        result = cache.restore(self.directory, self.key, {**self.task, 'checker_context': 'd' * 64}, self.next, self.receipt)
        self.assertTrue(result['restored'])
        self.assertEqual(list(Path(result['checked']).iterdir()), [])
        self.assertFalse((self.next / 'build/cache').exists())

    def test_modified_snapshot_or_missing_receipt_forces_cold_rebuild(self):
        with (self.directory / 'baseline.tar').open('ab') as stream:
            stream.write(b'untrusted agent modification')
        self.assertFalse(cache.restore(self.directory, self.key, self.task, self.next, self.receipt)['restored'])
        self.assertFalse((self.directory / 'z3').exists())

    def test_snapshot_rejects_traversal_and_links(self):
        for name, kind in [('z3/../escape', tarfile.REGTYPE), ('z3/link', tarfile.SYMTYPE)]:
            with self.subTest(name=name):
                stream = io.BytesIO()
                with tarfile.open(fileobj=stream, mode='w') as archive:
                    member = tarfile.TarInfo(name); member.type = kind; member.linkname = '/outside'
                    archive.addfile(member)
                stream.seek(0)
                with tarfile.open(fileobj=stream) as archive, self.assertRaises(ValueError):
                    cache.members(archive)

    def test_snapshot_rejects_invalid_exact_timestamps(self):
        for timestamp in ('-1', 'not-a-timestamp', str(1 << 63)):
            with self.subTest(timestamp=timestamp):
                stream = io.BytesIO()
                with tarfile.open(fileobj=stream, mode='w') as archive:
                    member = tarfile.TarInfo('z3/file')
                    member.pax_headers['pulse.mtime_ns'] = timestamp
                    archive.addfile(member)
                stream.seek(0)
                with tarfile.open(fileobj=stream) as archive, self.assertRaises(ValueError):
                    cache.members(archive)

    def test_pruning_keeps_newest_sibling_and_unrelated_paths(self):
        siblings = []
        for i in range(3):
            p = self.root / (str(i) * 64); p.mkdir()
            os.utime(p, (100 + i, 100 + i)); siblings.append(p)
        unrelated = self.root / 'not-a-cache'; unrelated.mkdir()
        cache.snapshot(self.directory, self.key, self.task, self.job)
        self.assertTrue(siblings[2].is_dir())
        self.assertFalse(siblings[0].exists())
        self.assertFalse(siblings[1].exists())
        self.assertTrue(unrelated.is_dir())
        self.assertTrue(self.directory.is_dir())


if __name__ == '__main__':
    unittest.main()
