"""Lean Arena in the reconstruction suite: the tests of lean_arena_tests.py under a module name
that `python3 -m unittest discover -s lean/python -p 'test_proof_*.py'` finds.

lean_arena_tests.py holds the tests: one unittest per unit test directory rules/SLUG/TEST of
lean_arena.DATA_DIR (here data/arena/, unless Z3_LEAN_ARENA_DIR names another directory). CI runs
that module once, by name; this one makes the same tests part of the local suite, with the test
ids test_proof_to_lean_arena.TestLeanArena.test_SLUG__TEST, and checks the inputs in parallel
unless Z3_LEAN_ARENA_JOBS says otherwise.

A gap is pinned with data alone: a new directory SLUG/TEST with its input.smt2 and a test.json
that expects ACCEPT for the class to close, or ACCEPT for a class added to an existing test.json.
After an intended change, `python3 lean_arena.py run --round <name> --note <what changed>`
regenerates the report and `python3 lean_arena.py record` raises the expectations it reached.

Run as a module (or by discovery), every test is checked in one parallel campaign; run by id
(`python3 -m unittest test_proof_to_lean_arena.TestLeanArena.test_log_euf_cc__unary_congruence`),
only that test's input is checked.
"""

import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest import mock

import lean_arena
import lean_arena_tests

os.environ.setdefault("Z3_LEAN_ARENA_JOBS", str(max(1, (os.cpu_count() or 2) // 2)))

# A stand-in for `elan run TOOLCHAIN lake build TARGET`, run in the project directory: it holds
# the directory `building` for a moment, notes in `overlap` any build that finds it already held,
# and leaves the checker's binary.
_FAKE_ELAN = """#!/bin/sh
mkdir building 2>/dev/null || echo "$5" >> overlap
sleep 0.5
rmdir building 2>/dev/null
mkdir -p .lake/build/bin && touch .lake/build/bin/z3check
"""


class BuildZ3checkTests(unittest.TestCase):
    def test_processes_that_build_the_checker_at_once_build_one_at_a_time(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, bin_dir = Path(tmp) / "root", Path(tmp) / "bin"
            lean_dir = root / "lean"
            lean_dir.mkdir(parents=True)
            (lean_dir / "lean-toolchain").write_text("leanprover/lean4:test\n", encoding="utf-8")
            bin_dir.mkdir()
            elan = bin_dir / "elan"
            elan.write_text(_FAKE_ELAN, encoding="utf-8")
            elan.chmod(0o755)
            errors = []

            def build(target):
                try:
                    lean_arena.build_z3check(target)
                except Exception as error:  # reported below, from the main thread
                    errors.append(error)

            path = str(bin_dir) + os.pathsep + os.environ.get("PATH", "")
            with mock.patch.object(lean_arena, "ROOT", root), \
                    mock.patch.object(lean_arena, "Z3CHECK", lean_dir / ".lake" / "build" / "bin" / "z3check"), \
                    mock.patch.dict(os.environ, {"PATH": path}):
                threads = [threading.Thread(target=build, args=(target,))
                           for target in ("z3check", "Z3Checker.Proof", "z3check")]
                for thread in threads:
                    thread.start()
                for thread in threads:
                    thread.join()
            self.assertEqual(errors, [])
            self.assertFalse((lean_dir / "overlap").exists(),
                             "builds overlapped: %s" % ((lean_dir / "overlap").read_text()
                                                         if (lean_dir / "overlap").exists() else ""))


class TestLeanArena(lean_arena_tests.TestLeanArena):
    """lean_arena_tests.TestLeanArena, with its test per directory, under this module's name."""


def load_tests(loader, standard_tests, pattern):
    """Called when the module or a discovery runs (not for a single test id): check every test
    in one parallel campaign instead of one input at a time."""
    TestLeanArena.whole = True
    return standard_tests


if __name__ == "__main__":
    unittest.main()
