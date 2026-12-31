"""Exercise the candidate/controller boundary, including real hostile containers on Linux."""

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('integration', Path(__file__).with_name('pulse-swarm-integrate.py'))
integration = importlib.util.module_from_spec(spec)
spec.loader.exec_module(integration)


class IntegrationIsolationTests(unittest.TestCase):
    @unittest.skipUnless(os.name == 'posix', 'requires unprivileged symlinks')
    def test_candidate_scope_symlink_cannot_export_host_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ('output', 'source', 'trusted-cpp/cpp', 'authority'):
                (root / name).mkdir(parents=True, exist_ok=True)
            (root / 'authority/scope-ocaml.json').write_text('controller-only-canary')

            def execute(image, work, *args, **kwargs):
                (work / 'reports').symlink_to(root / 'authority', target_is_directory=True)

            with patch.object(integration, 'execute', side_effect=execute):
                with self.assertRaisesRegex(ValueError, 'Unsafe'):
                    integration.fresh_build('sha256:' + 'a' * 64, root, root / 'source', 'validation', tests=True)
            self.assertFalse((root / 'output/integration-validation-full-scope.json').exists())

    def test_test_mutated_artifacts_are_not_used_for_production_or_attestation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ('output', 'integration', 'source', 'trusted-cpp/cpp'):
                (root / name).mkdir(parents=True, exist_ok=True)
            (root / 'trusted-cpp/cpp/canary').write_text('trusted')
            (root / 'image-id').write_text('sha256:' + 'a' * 64)
            plan = {'base_sha': 'b' * 40, 'control_sha': 'b' * 40, 'patch_sha256': 'c' * 64}
            (root / 'integration/integration.json').write_text(json.dumps(plan))
            (root / 'task.json').write_text(json.dumps({'prepared_checker': {'ready': True}}))

            def execute(image, work, command, log, **kwargs):
                self.assertEqual((work / 'cpp/canary').read_text(), 'trusted')
                (work / 'reports').mkdir()
                (work / 'reports/scope-ocaml.json').write_text('{}')
                if '-RunTests' in command:
                    (work / 'cpp/canary').write_text('test-forged-library')
                    (work / 'checked').mkdir()
                    (work / 'checked/forged.checked').write_text('test-forged-cache')
                else:
                    self.assertFalse((work / 'checked').exists())

            def replay(image, work, *args):
                self.assertEqual((work / 'cpp/canary').read_text(), 'trusted')
                self.assertFalse((root / 'validation-full').exists())
                return []

            with patch.object(integration, 'execute', side_effect=execute), \
                    patch.object(integration, 'replay_targets', side_effect=replay), \
                    patch.object(subprocess, 'check_output', return_value=plan['base_sha']):
                integration.run(root, root / 'source', 'validation')
            receipt = json.loads((root / 'output/validation-preparation.json').read_text())
            self.assertTrue(receipt['isolated'] and receipt['fresh_production_rebuild'])
            self.assertEqual((root / 'trusted-cpp/cpp/canary').read_text(), 'trusted')

    @unittest.skipUnless(sys.platform == 'linux' and shutil.which('docker'), 'requires an existing Linux Docker daemon')
    def test_hostile_test_cannot_change_controller_and_replay_cannot_change_artifacts(self):
        subprocess.run(['docker', 'info'], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        image = subprocess.run(['docker', 'image', 'inspect', 'ubuntu:24.04', '--format', '{{.Id}}'],
                               capture_output=True, text=True)
        if image.returncode:
            subprocess.run(['docker', 'pull', 'ubuntu:24.04'], check=True)
            image = subprocess.run(['docker', 'image', 'inspect', 'ubuntu:24.04', '--format', '{{.Id}}'],
                                   check=True, capture_output=True, text=True)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source, work, authority = [root / name for name in ('source', 'work', 'authority')]
            for item in (source, work / 'native', authority):
                item.mkdir(parents=True)
            (source / 'helper').write_text('trusted helper')
            (authority / 'receipt').write_text('trusted receipt')
            (work / 'native/checker').write_text('compiled artifact')
            identity = 'pulse-integration-' + 'd' * 32
            script = f'''set -eu
test ! -e /var/run/docker.sock
test -z "${{GH_TOKEN+x}}"
test ! -e {authority}/receipt
if printf forged > /source/helper; then exit 10; fi
printf test-forged > /work/native/checker
ln -s {authority}/receipt /work/escape
mkdir -p {authority}
printf forged > /work/escape
test "$(wc -l </proc/net/route)" -eq 1
'''
            with patch.dict(os.environ, {'GH_TOKEN': 'controller-only-canary'}):
                try:
                    integration.execute(image.stdout.strip(), work, ['sh', '-c', script],
                                        authority / 'hostile.log', source=source)
                    with self.assertRaises(subprocess.CalledProcessError) as failure:
                        integration.execute(image.stdout.strip(), work, ['sh', '-c', 'exit 7'],
                                            authority / 'failure.log', source=source)
                    self.assertEqual(failure.exception.returncode, 7)
                    self.assertRegex((authority / 'failure.log').read_text(), r'oom_kill \d+')
                    self.assertEqual((authority / 'receipt').read_text(), 'trusted receipt')
                    self.assertEqual((source / 'helper').read_text(), 'trusted helper')
                    self.assertEqual((work / 'native/checker').read_text(), 'test-forged')
                    command = ['sh', '-c', 'if printf forged >/work/native/checker; then exit 11; fi; test ! -e /source']
                    subprocess.run(integration.container_command(image.stdout.strip(), identity, work, command), check=True)
                finally:
                    integration.remove_container(identity)


if __name__ == '__main__':
    unittest.main()
