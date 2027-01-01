"""Scale regression for tokenizing clause logs on the compiled checker route."""

import re
import sys
import unittest
from unittest import mock

import lean_proof_checker
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check
from test_proof_to_lean_checker_rup_cost import chain_with_dependencies


def long_symbol_chain(width):
    source, log = chain_with_dependencies(128)

    def rename(match):
        symbol = "p" + "x" * width + match[1]
        return f"|{symbol} start|" if match[1] == "0" else symbol

    return (re.sub(r"\bp(\d+)\b", rename, source),
            "; Parentheses and bars are not tokens here: ) |\n"
            + re.sub(r"\bp(\d+)\b", rename, log))


def normalize_counting_tokenizer(z3cert, source, log):
    tokenize = z3cert.iter_sexpressions
    lines = 0

    def trace(frame, event, arg):
        nonlocal lines
        if event == "line":
            lines += 1
        return trace

    def counted(text):
        commands = tokenize(text)
        while True:
            previous = sys.gettrace()
            sys.settrace(trace)
            try:
                command = next(commands)
            except StopIteration:
                return
            finally:
                sys.settrace(previous)
            yield command

    with mock.patch.object(z3cert, "iter_sexpressions", counted):
        certificate, stats, done = z3cert.certificate(source, log)
    return certificate, stats, done, lines


class LogTokenizationCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_long_symbols_do_not_multiply_python_lexer_work(self):
        z3cert, _ = checker_modules()
        costs = []
        for width in (8, 128):
            source, log = long_symbol_chain(width)
            certificate, stats, done, lines = normalize_counting_tokenizer(z3cert, source, log)
            self.assertTrue(done, stats)
            derived, failed, obligations, summary = z3check(certificate)
            self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
            self.assertGreater(lines, 0, "the normalizer must read the clause log")
            costs.append(lines)

        # Both logs have the same token count. Allow twice the Python work
        # for longer tokens; character scanning inside native code is fine.
        short, long = costs
        self.assertLessEqual(long, 2 * short,
                             f"same token count: {short:,} vs {long:,} Python lexer lines")
