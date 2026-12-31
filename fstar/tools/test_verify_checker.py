"""Dependency scheduling, failure propagation, and strict cache-completeness regressions."""

from contextlib import redirect_stdout
from graphlib import CycleError
import io
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import unittest
from unittest import mock

import verify_checker


def rules(graph):
    return '\n'.join(name + '.checked: ' + name + ' ' +
                     ' '.join(dependency + '.checked' for dependency in dependencies)
                     for name, dependencies in graph.items())


class DependencyGraphTests(unittest.TestCase):
    def test_nested_namespace_dependencies_preserve_relative_paths(self):
        graph = {'ast/Z3.Ast.Syntax.fsti': set(),
                 'ast/Z3.Ast.Syntax.fst': {'ast/Z3.Ast.Syntax.fsti'},
                 'glue/proof/Z3.Proof.Checker.fst': {'ast/Z3.Ast.Syntax.fsti'}}
        self.assertEqual(verify_checker.dependency_graph(rules(graph), list(graph)), graph)

    def test_interfaces_and_implementations_have_distinct_dependency_edges(self):
        graph = {'Api.fsti': set(), 'Api.fst': {'Api.fsti'}, 'Client.fst': {'Api.fsti'}}
        output = rules(graph).replace(': ', ': \\\r\n\t')
        output += '\nexternal.fst.checked: /opt/fstar/Prims.fst.checked\n'
        self.assertEqual(verify_checker.dependency_graph(output, list(graph)), graph)

    def test_missing_rules_and_unselected_dependencies_are_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'missing for: Client.fst'):
            verify_checker.dependency_graph('', ['Client.fst'])
        with self.assertRaisesRegex(RuntimeError, 'Unselected.*Api.fsti'):
            verify_checker.dependency_graph(rules({'Client.fst': {'Api.fsti'}}), ['Client.fst'])

    def test_dependency_cycles_are_rejected_before_verification(self):
        graph = {'A.fst': {'B.fst'}, 'B.fst': {'A.fst'}}
        with self.assertRaises(CycleError):
            verify_checker.dependency_graph(rules(graph), list(graph))


class VerificationTests(unittest.TestCase):
    def verify(self, graph, jobs=2, behavior=None):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            cache = directory / 'cache'
            commands = []
            lock = threading.Lock()
            for name in graph:
                (directory / name).parent.mkdir(parents=True, exist_ok=True)
                (directory / name).touch()

            def run(command, **kwargs):
                if '--dep' in command:
                    return subprocess.CompletedProcess(command, 0, rules(graph), '')
                names = [name for arg in command
                         if (name := verify_checker.checker_scope.relative_source(arg, directory)) in graph]
                with lock:
                    commands.append(names)
                self.assertEqual(command[command.index('--warn_error') + 1], '@1..999')
                self.assertNotIn('--expose_interfaces', command)
                for name in names:
                    for dependency in graph[name]:
                        self.assertTrue((cache / (Path(dependency).name + '.checked')).is_file(), (name, dependency))
                    status = behavior(name) if behavior else 0
                    if status:
                        return subprocess.CompletedProcess(command, status, 'failed\n')
                    (cache / (Path(name).name + '.checked')).touch()
                return subprocess.CompletedProcess(command, 0, 'verified\n')

            with mock.patch.object(verify_checker.subprocess, 'run', side_effect=run), redirect_stdout(io.StringIO()):
                verify_checker.verify(list(graph), 'fstar', cache, 'z3', '5.4.2', jobs, directory)
            return commands

    def test_client_and_implementation_run_concurrently_after_the_interface(self):
        implementation = threading.Event()
        client = threading.Event()

        def behavior(name):
            if name == 'Api.fst':
                implementation.set()
                self.assertTrue(client.wait(5), 'Client waited for the implementation')
            if name == 'Client.fst':
                self.assertTrue(implementation.wait(5), 'Implementation was not scheduled')
                client.set()
            return 0

        graph = {'Api.fsti': set(), 'Api.fst': {'Api.fsti'}, 'Client.fst': {'Api.fsti'},
                 'After.fst': {'Client.fst'}}
        commands = self.verify(graph, behavior=behavior)
        self.assertEqual(commands[0], ['Api.fsti'])
        self.assertCountEqual([name for batch in commands for name in batch], graph)

    def test_nested_sources_use_flat_checked_file_names(self):
        graph = {'ast/Z3.Ast.Syntax.fsti': set(),
                 'glue/proof/Z3.Proof.Checker.fst': {'ast/Z3.Ast.Syntax.fsti'}}
        self.assertEqual(self.verify(graph), [[name] for name in graph])

    def test_serial_mode_preserves_interface_safe_batching(self):
        graph = {'Api.fsti': set(), 'Api.fst': {'Api.fsti'}, 'Client.fst': {'Api.fsti'},
                 'After.fst': {'Client.fst'}}
        self.assertEqual(self.verify(graph, jobs=1),
                         [['Api.fsti'], ['Api.fst'], ['Client.fst', 'After.fst']])

    def test_failure_does_not_schedule_a_dependent(self):
        visited = []

        def behavior(name):
            visited.append(name)
            return 1 if name == 'Bad.fst' else 0

        with self.assertRaisesRegex(RuntimeError, 'verification failed: Bad.fst'):
            self.verify({'Bad.fst': set(), 'Dependent.fst': {'Bad.fst'}}, behavior=behavior)
        self.assertEqual(visited, ['Bad.fst'])

    def test_success_without_a_checked_file_fails(self):
        graph = {'A.fst': set()}
        with tempfile.TemporaryDirectory() as directory, \
             mock.patch.object(verify_checker.subprocess, 'run', side_effect=[
                 subprocess.CompletedProcess([], 0, rules(graph), ''),
                 subprocess.CompletedProcess([], 0, '', '')]), redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(RuntimeError, 'missing checked files: A.fst'):
                verify_checker.verify(list(graph), 'fstar', directory, 'z3', '5.4.2', directory=directory)

    def test_failure_waits_for_running_verification_without_releasing_dependents(self):
        independent_started = threading.Event()
        bad_returned = threading.Event()
        independent_finished = threading.Event()

        def behavior(name):
            if name == 'Bad.fst':
                self.assertTrue(independent_started.wait(5))
                bad_returned.set()
                return 1
            self.assertEqual(name, 'Independent.fst')
            independent_started.set()
            self.assertTrue(bad_returned.wait(5))
            independent_finished.set()
            return 0

        graph = {'Bad.fst': set(), 'Independent.fst': set(), 'Dependent.fst': {'Bad.fst'}}
        with self.assertRaisesRegex(RuntimeError, 'verification failed: Bad.fst'):
            self.verify(graph, behavior=behavior)
        self.assertTrue(independent_finished.is_set())


@unittest.skipUnless(os.environ.get('FSTAR_EXE') and os.environ.get('Z3_EXE'),
                     'needs FSTAR_EXE and Z3_EXE')
class CompilerIntegrationTests(unittest.TestCase):
    def fixture(self, directory, expected=42):
        files = {
            'FixtureApi.fsti': 'module FixtureApi\nlet value : int = 42\n'
                               f'val lemma_value : unit -> Lemma (value == {expected})\n',
            'FixtureApi.fst': 'module FixtureApi\n'
                              f'let lemma_value () : Lemma (value == {expected}) = ()\n',
            'FixtureClient.fst': 'module FixtureClient\n'
                                 'let checked () : Lemma (FixtureApi.value == 42) =\n'
                                 '  assert_norm (FixtureApi.value == 42)\n',
            'FixtureTail.fst': 'module FixtureTail\n'
                               'let checked () : Lemma (FixtureApi.value == 42) = FixtureClient.checked ()\n',
        }
        for name, content in files.items():
            (directory / name).write_text(content, encoding='utf-8')
        version = subprocess.check_output([os.environ['Z3_EXE'], '-version'], text=True).split()[2]
        return list(files), version

    def test_transparent_interfaces_normalize_in_serial_and_parallel_builds(self):
        for jobs in (1, 2):
            with self.subTest(jobs=jobs), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                sources, version = self.fixture(directory)
                closure = verify_checker.checker_scope.verification_closure(
                    verify_checker.checker_scope.dependency_command(
                        os.environ['FSTAR_EXE'], ['FixtureClient.fst'], directory), directory)
                self.assertEqual(closure, set(sources) - {'FixtureTail.fst'})
                verify_checker.verify(sources, os.environ['FSTAR_EXE'], directory / 'cache',
                                      os.environ['Z3_EXE'], version, jobs, directory)
                self.assertEqual(len(list((directory / 'cache').glob('*.checked'))), len(sources))

    def test_cli_verifies_the_requested_source_directory(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            sources, version = self.fixture(directory)
            result = subprocess.run(
                [os.sys.executable, str(Path(verify_checker.__file__).resolve()),
                 '--directory', str(directory), '--fstar', os.environ['FSTAR_EXE'],
                 '--cache-dir', str(directory / 'cache'), '--smt', os.environ['Z3_EXE'],
                 '--z3version', version, '--jobs', '2', *sources],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(len(list((directory / 'cache').glob('*.checked'))), len(sources))

    def test_a_checked_interface_cannot_hide_a_failing_implementation(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            sources, version = self.fixture(directory, expected=43)
            with self.assertRaisesRegex(RuntimeError, 'verification failed: FixtureApi.fst'):
                verify_checker.verify(sources, os.environ['FSTAR_EXE'], directory / 'cache',
                                      os.environ['Z3_EXE'], version, 2, directory)
            self.assertFalse((directory / 'cache' / 'FixtureApi.fst.checked').exists())

    def test_proof_implementation_edits_reuse_checked_interfaces_and_clients(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            sources, version = self.fixture(directory)
            cache = directory / 'cache'
            verify_checker.verify(sources, os.environ['FSTAR_EXE'], cache,
                                  os.environ['Z3_EXE'], version, 2, directory)
            unchanged = ['FixtureApi.fsti', 'FixtureClient.fst', 'FixtureTail.fst']
            stamps = {name: (cache / (name + '.checked')).stat().st_mtime_ns for name in unchanged}
            implementation = directory / 'FixtureApi.fst'
            implementation.write_text(implementation.read_text(encoding='utf-8').replace(
                '= ()', '= assert_norm (value == 42)'), encoding='utf-8')
            verify_checker.verify(sources, os.environ['FSTAR_EXE'], cache,
                                  os.environ['Z3_EXE'], version, 2, directory)
            self.assertEqual(stamps, {name: (cache / (name + '.checked')).stat().st_mtime_ns
                                      for name in unchanged})


if __name__ == '__main__':
    unittest.main()
