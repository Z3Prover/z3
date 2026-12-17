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
import unittest

import lean_arena_tests

os.environ.setdefault("Z3_LEAN_ARENA_JOBS", str(max(1, (os.cpu_count() or 2) // 2)))


class TestLeanArena(lean_arena_tests.TestLeanArena):
    """lean_arena_tests.TestLeanArena, with its test per directory, under this module's name."""


def load_tests(loader, standard_tests, pattern):
    """Called when the module or a discovery runs (not for a single test id): check every test
    in one parallel campaign instead of one input at a time."""
    TestLeanArena.whole = True
    return standard_tests


if __name__ == "__main__":
    unittest.main()
