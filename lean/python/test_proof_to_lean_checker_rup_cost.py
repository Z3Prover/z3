"""Scale regression for normalizing RUP steps with native dependency pools."""

import unittest
from unittest import mock

import lean_proof_checker
from test_proof_to_lean_checker_case_search_cost import normalized
from test_proof_to_lean_checker_farkas_cost import checker_modules, z3check


def chain_with_dependencies(length):
    """An implication chain whose dependency order is not a propagation order."""
    declarations = ["(declare-fun p%d () Bool)" % i for i in range(length + 1)]
    clauses = ["p0"]
    clauses.extend("(not p%d) p%d" % (i, i + 1) for i in range(length))
    clauses.append("(not p%d)" % length)
    source = declarations + ["(assert %s)" % clauses[0]]
    source += ["(assert (or %s))" % clause for clause in clauses[1:-1]]
    source.append("(assert %s)" % clauses[-1])
    log = declarations + ["(declare-fun rup () Proof)"]
    for cid, clause in enumerate(clauses, 1):
        log.extend(["(define-const d%d Proof (deps %d))" % (cid, cid),
                    "(assume %s d%d)" % (clause, cid)])
    # Alternating links are in different blocks, so sweeping in either direction
    # can traverse only a constant number of consecutive links per pass.
    links = list(range(2, length + 2))
    deps = [1, *links[::2], *links[1::2], length + 2]
    log.extend(["(define-const end Proof (deps %d %s))" %
                (length + 3, " ".join(map(str, deps))), "(infer rup end)"])
    return "\n".join(source + ["(check-sat)"]) + "\n", "\n".join(log) + "\n"


class RupDependencyCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_dependency_pool_propagation_scales_with_chain_length(self):
        z3cert, _ = checker_modules()
        propagate = z3cert.propagate
        restricted_conflict = False

        def restricted_only(clauses, lits, pool, occurrences, values=None):
            nonlocal restricted_conflict
            self.assertTrue(pool, "the chain must use its logged dependency pool")
            hint = propagate(clauses, lits, pool, occurrences, values)
            if not lits and hint is not None:
                restricted_conflict = True
            return hint

        small, large = 96, 768
        growth = 16  # Eight times the links; allow twice the growth of linear work.
        baseline = None
        for length in (small, large):
            source, log = chain_with_dependencies(length)
            limit = None if baseline is None else growth * baseline
            restricted_conflict = False
            with mock.patch.object(z3cert, "propagate", restricted_only):
                result = normalized(source, log, limit)
            if result["over"]:
                self.fail(f"{small} links took {baseline:,} checker Python lines; "
                          f"{large} links exceeded {limit:,} "
                          f"({growth}x the work for {large // small}x the links)")
            self.assertTrue(result["done"], result["stats"])
            self.assertTrue(restricted_conflict, "the restricted pool must derive a conflict")
            derived, failed, obligations, summary = z3check(result["certificate"])
            self.assertTrue(derived and failed == 0 and obligations == 0, summary)
            baseline = result["lines"]


class RupDependencyPropagationTests(unittest.TestCase):
    def test_replaced_watches_propagate_without_using_clauses_outside_the_pool(self):
        z3cert, _ = checker_modules()
        clauses = {1: [1, 2, 3, 4], 2: [1, -2], 3: [2, -3], 4: [-1], 5: [-4]}
        values = {}
        self.assertIsNone(z3cert.propagate(clauses, [], [1, 2, 3, 4], {}, values))
        self.assertEqual(values, {-1: True, -2: True, -3: True, 4: True})
        hint = z3cert.propagate(clauses, [], [1, 2, 3, 4, 5], {})
        self.assertCountEqual(hint or [], list(clauses))

    def test_true_replacement_blocks_the_other_pending_watch(self):
        z3cert, _ = checker_modules()
        clauses = {1: [1, 2, 3], 2: [3], 3: [-1], 4: [-2]}
        values = {}
        self.assertIsNone(z3cert.propagate(clauses, [], clauses, {}, values))
        self.assertEqual(values, {3: True, -1: True, -2: True})
