"""Scale regression for extracting sparse Farkas multipliers on the verified route."""

import sys
import unittest
from fractions import Fraction

import lean_proof_checker
import z3
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check


def sparse_farkas_fixture(width):
    declarations = ["(declare-fun %s () Real)" % v
                    for v in ["x", "y", *("z%d" % i for i in range(width))]]
    # The three linked premises contradict one another. The independent bounds
    # have zero multipliers; the LP can use fractional weights on the rest.
    premises = ["(<= z%d 0)" % i for i in range(width)]
    premises[width // 2:width // 2] = [
        "(= (+ x (* 2 y)) 0)", "(<= x 0)", "(<= y (- 2))",
    ]
    source = ["(set-logic QF_LRA)", *declarations,
              *("(assert %s)" % p for p in premises), "(check-sat)"]
    # Keep the wide conflict in the log rather than rely on the solver to
    # retain irrelevant literals in its native arithmetic lemma.
    log = [*declarations, "(define-const conflict Proof (arith))",
           *("(assume %s)" % p for p in premises),
           "(infer %s conflict)" % " ".join("(not %s)" % p for p in premises),
           "(infer rup)"]
    return "\n".join(source) + "\n", "\n".join(log) + "\n"


class LPModelCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_lp_values_preserve_exact_values_and_subset_order(self):
        z3cert, _ = checker_modules()
        solver = z3cert.lp_solver(5, [
            "(= y0 (/ (- 2.0) 3.0))", "(= y2 0.0)", "(= y3 (/ 4.0 7.0))", "(= y4 (- 5.0))",
        ])
        self.assertEqual(solver.check(), z3.sat)
        self.addCleanup(z3.set_param, "pp.decimal", z3.get_param("pp.decimal"))
        for decimal in ("false", "true"):
            with self.subTest(decimal=decimal):
                z3.set_param("pp.decimal", decimal)
                values = z3cert.lp_values(solver.model(), [3, 1, 4, 0, 2])
                self.assertEqual(values, [Fraction(4, 7), Fraction(0), Fraction(-5), Fraction(-2, 3), Fraction(0)])
                self.assertTrue(all(isinstance(v, Fraction) for v in values))
                self.assertEqual(z3.get_param("pp.decimal"), decimal)

    def test_sparse_farkas_model_does_not_use_one_query_per_multiplier(self):
        z3cert, _ = checker_modules()
        source, log = sparse_farkas_fixture(512)
        requests = 0
        reads = {"Z3_model_eval", "Z3_model_get_const_interp",
                 "Z3_model_get_const_decl", "Z3_model_to_string"}

        def count(frame, event, _):
            nonlocal requests
            if event == "call" and frame.f_code.co_name in reads:
                requests += 1

        previous = sys.getprofile()
        sys.setprofile(count)
        try:
            certificate, stats, done = z3cert.certificate(source, log)
        finally:
            sys.setprofile(previous)
        self.assertTrue(done and stats.get("f"), stats)
        derived, failed, obligations, summary = z3check(certificate)
        self.assertTrue(derived and failed == 0 and obligations == 0, summary)
        # The base does 515 scalar evaluations. Allow 32 requests for a bulk
        # read or for extracting only the small support of the conflict.
        self.assertLessEqual(requests, 32, f"read the Farkas model in {requests} API requests")
