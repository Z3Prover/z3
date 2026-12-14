############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Lean's cost on a long negative cycle of difference bounds. Over QF_IDL,
# Z3's arithmetic solver refutes a set of bounds x - y <= c whose weights sum
# to a negative number around a cycle by one farkas th-lemma: its clause is
# the negation of every bound of the cycle, every coefficient is 1, and
# every bound spans two atoms. proof_to_lean._farkas_combination leaves such
# a lemma (coefficients under _FARKAS_COMBINATION_COEFFICIENT, bounds under
# _FARKAS_COMBINATION_ATOMS atoms) to `unfold ...; first | omega | grind`,
# and omega's cost grows with about the square of the cycle or faster.
#
# negative_difference_cycle_source(n) below, measured on 2026-12-11 on the
# build of c65196413 (state/iter-162/scratch: cycle.py exports, hb.py
# bisects the budget of the lemma's declaration_closure):
#
#   n      Lean text   whole certificate        the lemma's heartbeats
#   128    0.20 MB     1.9 s (the lemma)        12,500 to 18,750
#   256    0.44 MB     5.7 s (the lemma)        50,000 to 62,500
#   512    0.91 MB     36.9 s, 6.01 GB          250,000 to 300,000
#   2048   3.73 MB     not run (export 2.9 s)   not run
#
# (thousands, as `maxHeartbeats` counts them). Two quadratic parts: the
# `unfold` of the statement's definitions alone (the lemma's tactic replaced
# by `sorry`) needs 7,031 to 7,812 / 28,125 to 29,687 / 106,250 to 112,500
# at 128 / 256 / 512 bounds, four times per doubling, and omega the rest,
# five to six times per doubling. The plain cycle (every bound x(i) - x(i+1)
# <= 0, the last <= -1) behaves alike: 2.4 / 6.9 / 34.2 s of Lean at 128 /
# 256 / 512 bounds, 0.80 / 1.51 / 4.09 GB; a cut of its lemma at 512 spends
# 19 s in tactics and 10.7 s in kernel type checking, against 2.0 and 2.3 s
# at 256. Forcing the Farkas combination on (the gate's coefficient lowered
# to 1) is no better: 112,500 to 125,000 at 256 and 250,000 to 300,000 at
# 512 bounds, at 2.4 times the text.
#
# Scratch prototypes (state/iter-162/scratch, synthetic Lean files in the
# shape of the exporter's definitions) prove the lemma along the cycle, one
# helper application a bound (x - y <= k -> y - z <= l -> k + l <= m, the
# partial sums as numerals): in the clause's order (dl_proto.py) 5,000 to
# 10,000 at 512 bounds, 1.1 s at 0.54 GB, and with a small omega for each
# bound instead of the helper's unification (dl_proto_omega.py) 20,000 to
# 30,000, 2.3 s. With the literals in a shuffled order (dl_proto4.py: each
# bound named through chunked classical_not_intro pieces of 32, as
# _classical_pieces does, then the cycle's chain over the names) 2.2 s at
# 1024 and 4.3 s at 0.94 GB at 2048 bounds. Two shapes were quadratic
# although within the heartbeat budget: one unchunked chain of 2048
# classical_not_intro (51.6 s, 4.07 GB) and the partial sums proved by
# `(by decide)`, which Lean postpones to the end (36.8 s, 2.92 GB, against
# `Int.le_of_eq rfl`).
############################################
from pathlib import Path
import random
import sys
import tempfile
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
import test_proof_to_lean_lia as lia

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Heartbeats (thousands) the farkas lemma of a cycle of n bounds may cost:
# its declaration_closure is checked under this budget times n. Today's
# proof needs about 200 a bound at 256 bounds and 500 to 590 at 512, its
# `unfold` alone 110 and 210 (see above); the prototypes 10 to 20 (helper
# chain) and 40 to 60 (an omega a bound) at 512.
_HEARTBEATS_PER_BOUND = 100


def _numeral(value):
    return str(value) if value >= 0 else "(- %d)" % -value


def negative_difference_cycle_source(count, seed=1):
    """QF_IDL: one negative cycle through `count` integer variables in a shuffled order. The bounds
    weigh between -3 and 3 and sum to -1; they are written in turn as x - y <= c, y - x >= -c, and
    x - y < c + 1 (three normal forms of Z3's), and asserted in a shuffled order. No proper subset of
    them is contradictory, so Z3 refutes them by one farkas lemma over all `count` bounds."""
    generator = random.Random(seed)
    order = list(range(count))
    generator.shuffle(order)
    weights = [generator.randint(-3, 3) for _ in range(count - 1)]
    weights.append(-1 - sum(weights))
    bounds = []
    for position in range(count):
        x, y, weight = order[position], order[(position + 1) % count], weights[position]
        if position % 3 == 0:
            bounds.append("(assert (<= (- x%d x%d) %s))" % (x, y, _numeral(weight)))
        elif position % 3 == 1:
            bounds.append("(assert (>= (- x%d x%d) %s))" % (y, x, _numeral(-weight)))
        else:
            bounds.append("(assert (< (- x%d x%d) %s))" % (x, y, _numeral(weight + 1)))
    generator.shuffle(bounds)
    lines = ["(set-logic QF_IDL)"] + ["(declare-const x%d Int)" % index for index in range(count)] + bounds
    return "\n".join(lines) + "\n(check-sat)\n"


def mixed_cycle_source(count):
    """QF_IDL: one negative cycle x0, x1, ..., x0 of `count` bounds in turn x - y = 2, y >= x, x = y, and
    x - y <= -4, closed by x < x0. Z3's farkas lemma states them as equalities with a numeral, equalities
    and comparisons of two variables, and bounds of x + -1 * y against a negated numeral."""
    lines = ["(set-logic QF_IDL)"] + ["(declare-const x%d Int)" % index for index in range(count)]
    shapes = ["(assert (= (- x%d x%d) 2))", "(assert (>= x{1} x{0}))", "(assert (= x%d x%d))",
              "(assert (<= (- x%d x%d) (- 4)))"]
    for index in range(count - 1):
        shape = shapes[index % 4]
        lines.append(shape.format(index, index + 1) if "{" in shape else shape % (index, index + 1))
    lines.append("(assert (< x%d x0))" % (count - 1))
    return "\n".join(lines) + "\n(check-sat)\n"


# QF_UFLIA: a cycle of four bounds through (* 2 x), y, (f x), and (g y). Z3's
# farkas lemma states 2 * x + -1 * y <= -1 (a difference of a product and a
# variable) and comparisons of an application with a variable and with
# another application.
APPLICATIONS_CYCLE_SOURCE = """(set-logic QF_UFLIA)
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(declare-fun g (Int) Int)
(assert (<= (- (* 2 x) y) (- 1)))
(assert (<= y (f x)))
(assert (<= (f x) (g y)))
(assert (<= (g y) (* 2 x)))
(check-sat)
"""


def lemma_proof(text, root):
    """The proof of the lemma `root` in a text: the lines after its statement up to the next blank one."""
    lines = text.split("\n")
    start = next(index for index, line in enumerate(lines) if line.startswith("private theorem %s " % root))
    return "\n".join(lines[start + 2:lines.index("", start)])


def farkas_lemmas(graph):
    """The farkas th-lemmas of a certificate as (width of the clause, node), widest first."""
    lemmas = [(len(graph.clause(graph.conclusion(node))), node) for node in range(len(graph.nodes))
              if graph.decl(node).name == "th-lemma" and tuple(graph.decl(node).parameters[:1]) == ("farkas",)]
    return sorted(lemmas, reverse=True)


class TestNegativeDifferenceCycles(unittest.TestCase):
    """A farkas lemma over a cycle of hundreds of difference bounds: Lean's cost must grow with the cycle."""

    @classmethod
    def setUpClass(cls):
        if not lia._z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def assert_standard_axioms(self, report, theorem):
        if "%s' does not depend on any axioms" % theorem in report:
            return
        axioms = report.split("%s' depends on axioms: [" % theorem, 1)[1].split("]", 1)[0]
        self.assertLessEqual({axiom.strip() for axiom in axioms.split(",")}, _STANDARD_AXIOMS, report)

    def check_cycle(self, count):
        """Export the cycle of `count` bounds, check its farkas lemma's declaration_closure under
        _HEARTBEATS_PER_BOUND times its width (first, so that a superlinear proof fails fast), then
        the whole certificate."""
        source = negative_difference_cycle_source(count)
        certificate = proof_certificate.export_clause_log_certificate(source)
        graph = proof_to_lean._validate_graph(source, certificate)
        lemmas = farkas_lemmas(graph)
        self.assertTrue(lemmas, "no farkas lemma in the certificate")
        width, node = lemmas[0]
        self.assertEqual(width, count, "the cycle is not refuted by one lemma over all its bounds")
        text = proof_to_lean.reconstruct(source, certificate)
        root = "th_lemma_%d" % node
        cut = lia.declaration_closure(text, root, _HEARTBEATS_PER_BOUND * width)
        _, report = lean_test_support.check(self, source, text=cut, theorems=(root,), timeout=600)
        self.assert_standard_axioms(report, root)
        _, report = lean_test_support.check(self, source, text=text, timeout=600)
        self.assert_standard_axioms(report, "unsat")

    def test_a_negative_cycle_of_256_bounds_stays_within_a_linear_heartbeat_budget(self):
        # One farkas lemma of 256 literals. Today: `unfold` of its
        # definitions and omega, which needs 50,000 to 62,500 thousand
        # heartbeats, so the budget of 100 a bound (25,600) stops it after
        # about 3 s of Lean (2026-12-11). The whole certificate (0.44 MB)
        # verifies today in about 6 s; the prototypes prove a cycle of 512
        # bounds within 10,000 and 30,000.
        self.check_cycle(256)

    @lean_test_support.slow("a cycle of 2048 bounds: export 4 s, 3.7 MB of Lean; today omega exhausts the lemma's "
                            "budget (204,800) first, linear proofs of the cycle check in seconds")
    def test_a_negative_cycle_of_2048_bounds_verifies(self):
        # One farkas lemma of 2048 literals (chunked ors of 32). Today's
        # proof needs about 4.5 times the heartbeats per doubling of the
        # cycle (above): about 6,000,000 thousand here, far beyond the
        # lemma's own 1,000,000; the budget of 100 a bound (204,800) is
        # checked first, so that the test fails within a minute today
        # (2026-12-11: at `transform`, the unfold, after 30.4 s at 3.18 GB)
        # rather than after minutes of omega at many gigabytes (512 bounds
        # alone peak at 6 GB). The rest of the certificate (its lemma's
        # proof replaced by `sorry`) takes 15.7 s at 2.80 GB.
        self.check_cycle(2048)

    def test_a_cycle_through_equalities_and_comparisons_of_terms_is_proved_along_it(self):
        # Every shape _difference_bound reads: c = x + -1 * y either way
        # round, x = y either way round, x < y, a refuted y >= x, and
        # x + -1 * y >= -c; a product as a term of a difference and
        # applications compared with each other; and a cycle wider than a
        # piece of 32 literals, whose pieces are also checked split over a
        # chain of small modules. The chain is the lemma's only proof (no
        # unfolded fallback).
        for count, source in ((8, mixed_cycle_source(8)), (4, APPLICATIONS_CYCLE_SOURCE),
                              (40, negative_difference_cycle_source(40))):
            with self.subTest(count=count):
                certificate = proof_certificate.export_clause_log_certificate(source)
                graph = proof_to_lean._validate_graph(source, certificate)
                width, node = farkas_lemmas(graph)[0]
                self.assertEqual(width, count)
                text = proof_to_lean.reconstruct(source, certificate)
                proof = lemma_proof(text, "th_lemma_%d" % node)
                self.assertIn("dl_close", proof)
                self.assertNotIn("unfold", proof)
                # The layout check that lean_test_support.check makes on texts it reconstructs.
                proof_to_lean.modules(text, 0, proof_to_lean._MODULE_SIZE)
                _, report = lean_test_support.check(self, source, text=text, timeout=600)
                self.assert_standard_axioms(report, "unsat")
                if count > proof_to_lean._AND_ELIM_STRIDE:
                    with tempfile.TemporaryDirectory() as directory:
                        paths = proof_to_lean.write_modules(text, Path(directory) / "checked.lean", 0, 4000)
                        self.assertGreater(len(paths), 2)
                        result = lean_test_support.run_check_lean(paths, timeout=600)
                    self.assertIn("Lean checks passed.", result.stdout, result.stdout[-3000:] + result.stderr[-3000:])


if __name__ == "__main__":
    unittest.main()
