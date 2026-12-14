"""Verify checker sources in bounded parallel workers using F*'s checked dependency graph."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import time

import checker_scope


DEFAULT_JOBS = 4


def dependency_graph(output, sources, directory=checker_scope.ROOT):
    directory = Path(directory).resolve()
    graph = {}

    def local_source(token):
        path = Path(token.replace('\\ ', ' ').replace('\\', '/'))
        if not str(path).endswith('.checked'):
            return None
        path = Path(str(path)[:-len('.checked')])
        return checker_scope.relative_source(path, directory)

    for line in output.replace('\r\n', '\n').replace('\\\n', ' ').splitlines():
        target, separator, dependencies = line.partition('.checked:')
        if not separator:
            continue
        name = local_source(target.strip() + '.checked')
        if name in sources:
            graph[name] = {source for token in re.findall(r'(?:\\.|[^\s])+', dependencies)
                           if (source := local_source(token)) is not None}
    missing = set(sources) - graph.keys()
    if missing:
        raise RuntimeError('F* dependency rules missing for: ' + ', '.join(sorted(missing)))
    outside = set().union(*graph.values()) - graph.keys() if graph else set()
    if outside:
        raise RuntimeError('Unselected verification dependencies: ' + ', '.join(sorted(outside)))
    list(TopologicalSorter(graph).static_order())
    return graph


def verify(sources, fstar, cache, smt, z3version, jobs=DEFAULT_JOBS,
           directory=checker_scope.ROOT):
    if jobs < 1:
        raise ValueError('Verification jobs must be positive')
    sources = list(dict.fromkeys(sources))
    if not sources:
        return
    directory = Path(directory).resolve()
    cache = Path(cache).resolve()
    cache.mkdir(parents=True, exist_ok=True)
    dependency = subprocess.run(checker_scope.dependency_command(fstar, sources, directory), cwd=directory,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                encoding='utf-8', errors='replace', check=True)
    graph = dependency_graph(dependency.stdout.replace('\r\n', '\n'), sources, directory)
    common = [str(fstar), '--timing', '--message_format', 'human', '--warn_error', '@1..999',
              '--cache_checked_modules', '--cache_dir', str(cache), '--include', str(cache),
              *checker_scope.include_arguments(directory),
              '--smt', str(smt), '--z3version', z3version]

    def run(batch):
        options = ['--ext', 'fly_deps=0'] if len(batch) > 1 else []
        result = subprocess.run(common + options + [str(Path(name)) for name in batch], cwd=directory,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding='utf-8', errors='replace')
        return result, [name for name in batch if not (cache / (Path(name).name + '.checked')).is_file()]

    # Serial builds retain startup-saving batches; parallel builds release each dependency promptly.
    batches = (list(checker_scope.verification_batches(sources, directory))
               if jobs == 1 else [[source] for source in sources])
    owners = {name: index for index, batch in enumerate(batches) for name in batch}
    dependencies = {index: {owners[d] for name in batch for d in graph[name]} - {index}
                    for index, batch in enumerate(batches)}
    sorter = TopologicalSorter(dependencies)
    sorter.prepare()
    ready = []
    running = {}
    failure = None
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        while sorter.is_active() or running:
            ready.extend(sorter.get_ready())
            ready.sort()
            while ready and len(running) < jobs and failure is None:
                index = ready.pop(0)
                print('Verifying ' + ', '.join(batches[index]), flush=True)
                running[workers.submit(run, batches[index])] = index
            if not running:
                break
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                index = running.pop(future)
                try:
                    result, missing = future.result()
                    print(result.stdout or '', end='', flush=True)
                    if result.returncode or missing:
                        detail = (f' (exit {result.returncode})' if result.returncode else
                                  ' (missing checked files: ' + ', '.join(missing) + ')')
                        raise RuntimeError('F* verification failed: ' + ', '.join(batches[index]) + detail)
                except Exception as error:
                    failure = failure or error
                else:
                    sorter.done(index)
            if failure is not None and not running:
                break
    if failure is not None:
        raise failure
    print(f'Verified {len(sources)} sources with {jobs} worker(s) in {time.monotonic() - start:.2f}s', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fstar', required=True)
    parser.add_argument('--cache-dir', type=Path, required=True)
    parser.add_argument('--smt', required=True)
    parser.add_argument('--z3version', required=True)
    parser.add_argument('--jobs', type=int, default=DEFAULT_JOBS)
    parser.add_argument('--directory', type=Path, default=checker_scope.ROOT)
    parser.add_argument('sources', nargs='+')
    args = parser.parse_args()
    try:
        verify(args.sources, args.fstar, args.cache_dir, args.smt, args.z3version, args.jobs,
               directory=args.directory)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        if isinstance(error, subprocess.CalledProcessError):
            print(error.stdout or '', flush=True)
            print(error.stderr or '', flush=True)
        parser.exit(1, f'ERROR: {error}\n')


if __name__ == '__main__':
    main()
