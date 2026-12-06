############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the cost of the clause-log replay (proof_clause_log
# build_certificate) in calls to z3's C API.
#
# The replay is Python over z3 expressions, and every expression it reads
# or builds goes through z3's API: an argument, a kind, a reference count.
# On the boundary probe the clause log's most frequent outcome is "native
# certificate production timed out" (115 records), and on inputs z3 refutes
# in a fraction of a second the replay is most of it: z3test's QF_IDL
# BubbleSort_safe_bgmc007 (z3 0.05 s, probe timeout) replays a 277 kB
# trimmed log in 13 s of CPU, QF_AX swap_t2_np_sf_ai_00009_002 (z3 0.04 s)
# in 11 s. Per node of the certificate it builds, the BubbleSort replay
# reads 22.9 arguments (Z3_get_app_arg) and 102 kinds (Z3_get_ast_kind) and
# creates 19,700 disjunctions (Z3_mk_or): every Tseitin clause of a gate
# (ensure_gates) and every clause formula is built as a z3 Or
# (clause_formula) and walked again by proof_certificate's expression()
# to become a DAG node. Building the clause node from the DAG nodes of its
# literals instead (a scratch prototype of ensure_gates) takes the replay to
# 9.1 s with no Or; caching what the replay reads per AST (its strips,
# complements, keys, children) takes it further. As round 2 bounded the
# legacy export's reads of declaration parameters, this module bounds the
# replay's API calls per certificate node: linear, with small constants.
############################################
from collections import Counter
from contextlib import contextmanager
import os
from pathlib import Path
import sys
import unittest
import warnings

import z3
import z3.z3
import z3.z3core

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
from test_proof_to_lean_uf import _z3_available

_COUNTED = ("Z3_get_app_arg", "Z3_get_ast_kind", "Z3_mk_or")
# SMT-LIB inputs of z3test's smtlib-sample, unsat, refuted by z3 in a tenth
# of a second, exported in more than ten.
REPLAY_INPUTS = {
    "QF_IDL BubbleSort_safe_bgmc007": _EXAMPLES / "data" / "BubbleSort_safe_bgmc007.smt2",
    "QF_AX swap_t2_np_sf_ai_00009_002": _EXAMPLES / "data" / "QF_AX_swap_t2_np_sf_ai_00009_002.smt2",
}
# Calls per node of the certificate (today, BubbleSort: 22.9 arguments,
# 102.3 kinds, 1.34 disjunctions; swap_t2: 12.0, 73.3, 0.18).
_ARGUMENTS_PER_NODE = 10
_KINDS_PER_NODE = 60
_DISJUNCTIONS_PER_NODE = 0.05


@contextmanager
def counted_calls(names=_COUNTED):
    """Count the calls to z3 API functions, wherever the replay calls them from."""
    counts = Counter()
    saved = []
    for module in (z3, z3.z3, z3.z3core):
        for name in names:
            original = getattr(module, name, None)
            if original is None:
                continue

            def counting(*arguments, _original=original, _name=name):
                counts[_name] += 1
                return _original(*arguments)

            saved.append((module, name, original))
            setattr(module, name, counting)
    try:
        yield counts
    finally:
        for module, name, original in saved:
            setattr(module, name, original)


def _trimmed_log(source):
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    executable = proof_certificate.default_z3_executable()
    log = proof_clause_log.run_clause_log(executable, commands, 120, None, ())
    return proof_clause_log.trim_clause_log(executable, log, 120, None)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestReplayCost(unittest.TestCase):
    def test_the_replay_reads_each_node_a_bounded_number_of_times(self):
        for name, path in REPLAY_INPUTS.items():
            with self.subTest(name=name):
                source = path.read_text()
                text = _trimmed_log(source)
                context = z3.Context()
                assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True)
                with warnings.catch_warnings():
                    warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log",
                                            RuntimeWarning)
                    with counted_calls() as counts:
                        certificate = proof_clause_log.build_certificate(source, fragment, assertions, text,
                                                                         context, 600)
                nodes = len(certificate["nodes"])
                self.assertEqual(certificate["result"], "unsat")
                per_node = {key: counts[key] / nodes for key in _COUNTED}
                self.assertLess(per_node["Z3_get_app_arg"], _ARGUMENTS_PER_NODE, per_node)
                self.assertLess(per_node["Z3_get_ast_kind"], _KINDS_PER_NODE, per_node)
                self.assertLess(per_node["Z3_mk_or"], _DISJUNCTIONS_PER_NODE, per_node)


if __name__ == "__main__":
    unittest.main()
