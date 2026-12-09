#!/usr/bin/env python3
"""Run one shard of a unittest discovery, verbose, as `python -m unittest discover -v` would.

The discovered tests are ordered by id and dealt round-robin: shard I of N runs the tests at
positions I-1, I-1+N, I-1+2N, ... Neighbouring tests of one class tend to cost alike, so dealing
them out balances the shards better than splitting by module. A test class whose tests land in
several shards runs its setUpClass in each. A module that fails to import is a test of its own
and fails in the one shard it lands in.

Used by scripts/ci_lean_proofs.sh to spread the Lean reconstruction tests over CI jobs and over
the processes of one job.
"""
import argparse
import sys
import unittest


def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item


def shard(text):
    index, _, count = text.partition("/")
    index, count = int(index), int(count)
    if not 1 <= index <= count:
        raise argparse.ArgumentTypeError("expected I/N with 1 <= I <= N: %s" % text)
    return index, count


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-s", "--start", default=".", help="directory to start discovery (default: .)")
    parser.add_argument("-p", "--pattern", default="test*.py", help="test file pattern (default: test*.py)")
    parser.add_argument("--shard", type=shard, default=(1, 1), metavar="I/N",
                        help="run shard I of N (default: 1/1, every test)")
    args = parser.parse_args()
    index, count = args.shard
    # As `unittest discover -s DIR`: the start directory is the top level, first on sys.path.
    tests = sorted(flatten(unittest.defaultTestLoader.discover(args.start, args.pattern)), key=lambda t: t.id())
    chosen = tests[index - 1::count]
    print("shard %d/%d: %d of %d tests" % (index, count, len(chosen), len(tests)), flush=True)
    result = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(chosen))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
