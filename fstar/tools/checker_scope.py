"""Select the F* modules verified by the checker-only and full native checker builds."""

import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOTS = ("ast", "semantics", "util", "theories", "glue")


def source_directories(directory=ROOT):
    directory = Path(directory).resolve()
    paths = {directory}
    for name in SOURCE_ROOTS:
        root = directory / name
        paths.update(path.parent for path in root.rglob("*") if path.suffix in (".fst", ".fsti"))
    return sorted(paths)


def include_arguments(directory=ROOT):
    return [arg for path in source_directories(directory) for arg in ("--include", str(path))]


def relative_source(path, directory=ROOT):
    directory = Path(directory).resolve()
    path = (directory / path).resolve()
    if not path.is_relative_to(directory):
        return None
    relative = path.relative_to(directory)
    if len(relative.parts) > 1 and relative.parts[0] not in SOURCE_ROOTS:
        return None
    return relative.as_posix()


def dependency_files(output, directory):
    """Names of the sources in `directory` listed by F*'s `--dep full` output."""
    output = output.replace("\r\n", "\n")
    directory = Path(directory).resolve()
    names = set()
    for variable in ("ALL_FST_FILES", "ALL_FSTI_FILES"):
        match = re.search(rf"^{variable}=((?:.*\\\n)*.*)$", output, re.MULTILINE)
        if not match:
            raise RuntimeError(f"F* dependency output lacks {variable}")
        for entry in match.group(1).replace("\\\n", " ").split():
            name = relative_source(entry, directory)
            if name is not None:
                names.add(name)
    return names


def dependency_command(fstar, roots, directory=ROOT):
    """Discover dependencies with source search paths but no verification flags."""
    return [fstar, *include_arguments(directory), "--dep", "full", *(str(Path(root)) for root in roots)]


def dependency_closure(command, directory=ROOT):
    command = [str(arg) for arg in command]
    print("+", shlex.join(command), file=sys.stderr, flush=True)
    result = subprocess.run(command, cwd=directory, capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"F* dependency analysis failed:\n{result.stdout}{result.stderr}")
    return dependency_files(result.stdout, directory)


def verification_closure(command, directory=ROOT):
    """Verify local implementations too, even when clients only import their interfaces."""
    command = list(command)
    while True:
        closure = dependency_closure(command, directory)
        implementations = sorted(module[:-1] for module in closure
                                 if module.endswith('.fsti') and module[:-1] not in closure
                                 and (Path(directory) / module[:-1]).is_file())
        if not implementations:
            return closure
        requested = {str(Path(str(arg))) for arg in command}
        additions = [source for source in implementations if str(Path(source)) not in requested]
        if not additions:
            raise RuntimeError('Dependency analysis omitted requested implementations: '
                               + ', '.join(implementations))
        command.extend(additions)


def backend_lists(manifest, backend):
    if backend == "cherry":
        return (manifest["modules"] + manifest["cherry_modules"]
                + ["glue/native/Z3.Native.Cherry.fsti", "glue/native/Z3.Native.Cherry.fst"],
                manifest["tests"] + ["glue/native/Z3.Native.CherryTests.fst"])
    return manifest["modules"], manifest["tests"]


def select(manifest, backend, full, closure, roots):
    """Production modules and tests to verify, in manifest order."""
    production, tests = backend_lists(manifest, backend)
    registered = set(production + manifest["cherry_modules"])
    unregistered = sorted(closure - registered)
    if unregistered:
        raise RuntimeError("Checker dependencies are not registered production modules: "
                           + ", ".join(unregistered))
    outside = [root for root in roots if root not in closure]
    if outside:
        raise RuntimeError("Checker roots are outside their F* dependency closure: "
                           + ", ".join(outside))
    if full:
        return production, tests
    return [module for module in production if module in closure], []


def extraction_entries(manifest, closure, full):
    return [module for module in manifest["modules"]
            if (full or module in closure) and not module.endswith(".fsti")]


def verification_batches(modules, directory=ROOT):
    """Batch adjacent files without exposing interfaces or combining alternate implementations."""
    batch = []
    for module in modules:
        path = Path(directory) / module
        if path.suffix == ".fsti" or path.with_suffix(".fsti").is_file() or module.endswith(".cherry.fst"):
            if batch:
                yield batch
                batch = []
            yield [module]
        else:
            batch.append(module)
    if batch:
        yield batch


def verification_plan(modules, tests, priority_closure, directory=ROOT):
    priority = [test for test in tests if test in priority_closure]
    remaining = [test for test in tests if test not in priority_closure]
    groups = (modules, priority, remaining) if priority else (modules + tests,)
    batches = [batch for group in groups for batch in verification_batches(group, directory)]
    return priority + remaining, batches


def write_report(path, manifest, backend, full, fstar_version, roots, modules, tests):
    production, all_tests = backend_lists(manifest, backend)
    selected = modules + tests
    report = {
        "source_sha": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "backend": backend,
        "mode": "full" if full else "checker",
        "verification_scope": ("all registered production modules and tests" if full else
                               "F* dependency closure of the checker roots; no F* tests"),
        "native_tests": full,
        "fstar": fstar_version.strip(),
        "roots": roots,
        "selected_modules": selected,
        "selected_count": len(selected),
        "registered_not_selected": [m for m in production + all_tests if m not in selected],
    }
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fstar", type=Path, required=True)
    parser.add_argument("--backend", choices=("ocaml", "cherry"), required=True)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--prioritize", action="append", default=[])
    parser.add_argument("--report", type=Path)
    parser.add_argument("roots", nargs="+")
    args = parser.parse_args()
    try:
        manifest = json.loads((ROOT / "tools/checker_modules.json").read_text(encoding="utf-8"))
        closure = verification_closure(dependency_command(args.fstar, args.roots))
        modules, tests = select(manifest, args.backend, args.full, closure, args.roots)
        priority_roots = [test for test in tests if test in args.prioritize]
        priority_closure = (dependency_closure(dependency_command(args.fstar, priority_roots))
                            if priority_roots else set())
        if not set(priority_roots) <= priority_closure:
            raise RuntimeError("Prioritized tests are outside their F* dependency closure")
        unknown = priority_closure - set(modules + tests + manifest["cherry_modules"])
        if unknown:
            raise RuntimeError("Prioritized test dependencies are outside the verification scope: "
                               + ", ".join(sorted(unknown)))
        tests, batches = verification_plan(modules, tests, priority_closure)
        if args.report:
            version = subprocess.check_output([str(args.fstar), "--version"], text=True)
            write_report(args.report, manifest, args.backend, args.full, version,
                         args.roots, modules, tests)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"ERROR {error}\n")
    print(json.dumps({"modules": modules, "tests": tests,
                      "batches": batches, "priority_tests": priority_roots,
                      "entries": extraction_entries(manifest, closure, args.full),
                      "include_dirs": [str(path) for path in source_directories()]}))


if __name__ == "__main__":
    main()
