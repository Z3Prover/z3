"""Scale regression for disconnected arithmetic premises in CDCL theory search."""

import unittest
from unittest import mock

import lean_proof_checker
from test_proof_to_lean_checker_case_search_cost import clause_search_certificate
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check


def framed_conflict(z3cert, frame):
    graph = z3cert.Graph()
    zero, one, two = [graph.node("k", [str(i)], "Real") for i in range(3)]
    choice = graph.constant("p", "Bool") + 1
    x, y = [graph.constant(name, "Real") for name in ("x", "y")]

    def bound(op, left, right):
        return graph.node(op, [left, right], "Bool") + 1

    # With p false, x and y are at least 1 yet x + 2*y is at most 0.
    # The coefficient 2 makes this a general linear conflict, not a cycle
    # of difference bounds.
    twice_y = graph.node("*", [two, y], "Real")
    total = graph.node("+", [x, twice_y], "Real")
    clauses = [[choice, bound(">=", x, one)], [choice, bound(">=", y, one)],
               [choice, bound(">=", zero, total)], [-choice]]
    # The full assignment also has hundreds of independent arithmetic
    # facts, as in startup and current_frame. None shares a term with x/y.
    for i in range(frame):
        a, b = [graph.constant(f"{name}{i}", "Real") for name in ("a", "b")]
        clauses.append([bound(">=", a, b)])
    return clause_search_certificate(z3cert, graph, clauses, theory_limit=1)


class TheoryLPWidthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_disconnected_arithmetic_does_not_widen_conflict_lp(self):
        z3cert, _ = checker_modules()
        with mock.patch.object(z3cert, "lp_solver", wraps=z3cert.lp_solver) as lp_solver:
            result, _, certificate = framed_conflict(z3cert, frame=512)

        self.assertIsNotNone(result, "CDCL did not finish the refutation")
        derived, failed, obligations, summary = z3check(certificate)
        self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
        # The base builds a 515-column LP for a three-premise conflict.
        # Allow batching and alternative proof discovery, but not feeding
        # the whole disconnected frame to one LP.
        width = max((call.args[0] for call in lp_solver.call_args_list), default=0)
        self.assertLessEqual(width, 64, f"theory search built an LP with {width} multiplier columns")

    def test_disequality_split_can_join_plain_components(self):
        z3cert, _ = checker_modules()
        for forced in (True, False):
            with self.subTest(forced=forced):
                graph = z3cert.Graph()
                one, two, five = [graph.node("k", [str(i)], "Real") for i in (1, 2, 5)]
                x, y = [graph.constant(name, "Real") for name in ("x", "y")]
                total = graph.node("+", [x, graph.node("*", ["2", y], "Real")], "Real")
                eq = graph.node("=", [total, five], "Bool") + 1
                clauses = [[-eq], [graph.node("=", [y, two], "Bool") + 1],
                           [graph.node(">=", [x, one], "Bool") + 1],
                           [graph.node(">=", [one if forced else two, x], "Bool") + 1]]
                result, _, certificate = clause_search_certificate(z3cert, graph, clauses, theory_limit=1)
                if forced:
                    self.assertIsNotNone(result)
                    derived, failed, obligations, summary = z3check(certificate)
                    self.assertEqual((derived, failed, obligations), (True, 0, 0), summary)
                else:
                    # The other split branch still has a model (x = y = 2).
                    keys = z3cert.Normalizer(graph, [], z3cert.Log(graph, "")).k
                    literals = [l for [l] in clauses]
                    premises = [(l, keys.kn[keys.lit_key(l)]) for l in literals]
                    self.assertIsNone(z3cert.arithmetic_conflict(premises[1:], premises[:1]))
                    self.assertIsNone(result)
