############################################
# Copyright (c) 2026 Microsoft Corporation
############################################
import unittest

import z3


class TestSolverCube(unittest.TestCase):
    def test_pending_assertions_produce_complete_split(self):
        p, q, r = z3.Bools("p q r")
        assertions = [z3.Or(p, q), z3.Or(z3.Not(p), r),
                      z3.Or(z3.Not(q), z3.Not(r))]
        for use_push_pop in (False, True):
            with self.subTest(use_push_pop=use_push_pop):
                solver = z3.SolverFor("QF_FD")
                solver.add(*assertions)
                if use_push_pop:
                    solver.push()
                    solver.pop()
                cubes = [z3.And(*cube) for cube in solver.cube()]
                self.assertGreater(len(cubes), 1)
                checker = z3.Solver()
                checker.add(*assertions)
                for cube in cubes:
                    self.assertEqual(checker.check(cube), z3.sat)
                self.assertEqual(checker.check(z3.Not(z3.Or(*cubes))), z3.unsat)

    def test_pending_unsatisfiable_assertions(self):
        p = z3.Bool("p")
        solver = z3.SolverFor("QF_FD")
        solver.add(p, z3.Not(p))
        self.assertEqual(list(solver.cube()), [])

    def test_pending_assertions_in_scope(self):
        p, q, r = z3.Bools("p q r")
        solver = z3.SolverFor("QF_FD")
        solver.push()
        solver.add(z3.Or(p, q), z3.Or(z3.Not(p), r),
                   z3.Or(z3.Not(q), z3.Not(r)))
        self.assertGreater(len(list(solver.cube())), 1)
        solver.pop()
        self.assertTrue(z3.is_true(z3.simplify(z3.And(*next(solver.cube())))))


if __name__ == "__main__":
    unittest.main()
