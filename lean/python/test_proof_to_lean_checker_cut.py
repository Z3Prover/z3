"""The verified checker z3check on integer atoms whose coefficients have a common divisor.

Over the integers `3x - 3y <= 2` is `x - y <= 0`, `4x > 5` is `x >= 2`, and `2x + 6y = 5` is
false: dividing an atom by the gcd of its coefficients rounds its constant. Z3 uses this in two
places of its sat.smt clause log, and the verified route (lean/checker/z3cert.py, which is not
trusted, then the executable z3check built from lean/Z3Checker) has to follow both:

- a `cut` lemma, `(cut 1 (<= 1 (+ (* 3 x) (* (- 3) y))) 1 (<= (+ (* 3 x) (* (- 3) y)) 2))`: the
  premises contradict each other only after the rounding. In the inputs of CUT_LEMMAS every
  premise of every cut is rounded by itself (no sum of premises is rounded);
- the atoms themselves: Z3 logs the input clause of the assertion `(> (* 4 x) 5)` as
  `(not (<= x 1))`, and of `(= (* 2 x) 3)` as false (DIVIDED_ATOMS; on this Z3 these logs have no
  cut lemma).

Until iteration 170 the checker's keys (Z3Checker.normLe, normLt, normEq; refcheck.norm_le, ...)
divided a linear form by the gcd of its coefficients and its constant only, so `3x - 3y <= 2` and
`x - y <= 0` were unrelated atoms: the cut was "not justified", and the divided input clauses
were not implied by their assertions.

What the tests assert:
- on each whole input, and on one file of the SMT-LIB sample (BENCHMARK), the normalizer justifies
  every step without an obligation, z3check derives the empty clause from its certificate, and the
  reference checker refcheck.py agrees;
- the rounding is only for integers and only as far as the integers allow: the accepted
  certificates of three inputs, changed into certificates of satisfiable problems (Real instead of
  Int variables, one Real variable, a bound moved by one), are refused by z3check and by
  refcheck.py. A changed certificate keeps its steps, so it is what a checker that rounded a real
  atom, or rounded too far, would accept.

The Lean Proof Checker's unit tests of the rule are data/proof_checker/rules/log-cut/ (test_proof_to_lean_proof_checker).
"""

import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified

DECLARATIONS = "(declare-const p Bool) (declare-const x Int) (declare-const y Int) (declare-const z Int)" \
               " (declare-const w Int)\n"

# Refuted by a `cut` lemma of the clause log.
CUT_LEMMAS = {
    "3x - 3y strictly between two multiples of 3":
        "(assert (<= 1 (- (* 3 x) (* 3 y)))) (assert (<= (- (* 3 x) (* 3 y)) 2))",
    "strict bounds: 5y < 5x < 5y + 5":
        "(assert (< (* 5 x) (+ (* 5 y) 5))) (assert (> (* 5 x) (* 5 y)))",
    "a cycle of four doubled differences (a wide cut)":
        "(assert (>= (- (* 2 x) (* 2 y)) 1)) (assert (>= (- (* 2 y) (* 2 z)) 1))"
        " (assert (>= (- (* 2 z) (* 2 w)) 1)) (assert (>= (- (* 2 w) (* 2 x)) (- 5)))",
    "a cut in each case of a split":
        "(assert (or (<= (* 2 x) (- (* 2 y) 1)) (>= (* 2 x) (+ (* 2 y) 1))))"
        " (assert (<= (- (* 4 x) (* 4 y)) 3)) (assert (>= (- (* 4 x) (* 4 y)) (- 3)))",
    "an equality as both premises: 2x + 6y = 5":
        "(assert (= (+ (* 2 x) (* 6 y)) 5))",
}

# Z3 divides these atoms before it logs them: the log's input clauses are over x <= 1, x >= 2,
# x >= 1, x <= 0, y >= 2, y <= 1 and false (and, on this Z3, it has no cut lemma).
DIVIDED_ATOMS = {
    "5 < 4x < 8":
        "(assert (> (* 4 x) 5)) (assert (< (* 4 x) 8))",
    "1 <= 2x <= 1":
        "(assert (<= 1 (* 2 x))) (assert (<= (* 2 x) 1))",
    "2x = 1 or 2y = 3, as bounds under a Boolean":
        "(assert (or p (>= (* 2 x) 1))) (assert (or p (<= (* 2 x) 1)))"
        " (assert (or (not p) (>= (* 2 y) 3))) (assert (or (not p) (<= (* 2 y) 3)))",
    "2x = 3":
        "(assert (= (* 2 x) 3))",
}

# A file of the SMT-LIB sample (z3test regressions/smtlib-sample, QF_LIA/tightrhombus): four bounds
# on 28300x - 24501y and 28301x - 24500y with no integer point between them. Checked as
# lean/checker/z3log.py prepares it, on the trimmed clause log, whose eight cut lemmas and one
# bound lemma are over atoms such as 2x - 2y <= 1; three of these lemmas were not justified.
BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_LIA_tightrhombus-283-245-1.smt2"

# Certificates of satisfiable problems, made from the certificate of an input: (input, what to
# change in the certificate's nodes, a model of the changed problem). `reals` turns every Int
# variable into a Real one; a pair (pattern, replacement) rewrites one node line.
REALS = "reals"
SATISFIABLE = [
    (CUT_LEMMAS["3x - 3y strictly between two multiples of 3"], REALS, "x = 1/2, y = 0"),
    (CUT_LEMMAS["3x - 3y strictly between two multiples of 3"], (r"iv y$", "rv y"), "x = 1, y = 1/2"),
    (CUT_LEMMAS["3x - 3y strictly between two multiples of 3"], (r"k 2$", "k 3"), "1 <= 3x - 3y <= 3: x = 1, y = 0"),
    (CUT_LEMMAS["3x - 3y strictly between two multiples of 3"], (r"k 1$", "k 0"), "0 <= 3x - 3y <= 2: x = y = 0"),
    # the cycle's lemma is a sum of its four premises, not a pair of complementary atoms
    (CUT_LEMMAS["a cycle of four doubled differences (a wide cut)"], REALS, "x = 3/2, y = 1, z = 1/2, w = 0"),
    (CUT_LEMMAS["a cycle of four doubled differences (a wide cut)"], (r"iv y$", "rv y"),
     "x = 2, y = 3/2, z = 1, w = 0"),
    (CUT_LEMMAS["a cycle of four doubled differences (a wide cut)"], (r"iv w$", "rv w"),
     "x = 2, y = 1, z = 0, w = -1/2"),
    (CUT_LEMMAS["an equality as both premises: 2x + 6y = 5"], REALS, "x = 5/2, y = 0"),
    (CUT_LEMMAS["an equality as both premises: 2x + 6y = 5"], (r"iv y$", "rv y"), "x = 1, y = 1/2"),
    (CUT_LEMMAS["an equality as both premises: 2x + 6y = 5"], (r"k 5$", "k 4"), "2x + 6y = 4: x = 2, y = 0"),
    (DIVIDED_ATOMS["5 < 4x < 8"], REALS, "x = 3/2"),
    (DIVIDED_ATOMS["5 < 4x < 8"], (r"k 8$", "k 9"), "5 < 4x < 9: x = 2"),
    (DIVIDED_ATOMS["5 < 4x < 8"], (r"k 5$", "k 3"), "3 < 4x < 8: x = 1"),
]


def source_of(assertions):
    return DECLARATIONS + assertions + "\n(check-sat)\n"


def z3check(certificate):
    """z3check on a certificate text: (the empty clause derived with no obligation left, its
    summary line). That is the hypothesis of the checker's theorem check_unsat; a failed step
    is not in the clause database, so it does not matter here."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "changed.cert"
        path.write_text(certificate, encoding="utf-8")
        result = subprocess.run([str(lean_proof_checker.Z3CHECK), str(path)], capture_output=True, text=True, timeout=120)
    lines = result.stdout.strip().splitlines()
    summary = lines[0] if lines else result.stderr.strip()[:300]
    return result.returncode == 0 and summary.startswith("empty clause derived") \
        and summary.endswith("obligations 0"), summary


def reference(certificate):
    """refcheck.py on a certificate text: the empty clause derived with no obligation left."""
    import refcheck
    empty, steps = refcheck.check(certificate)
    return bool(empty) and not steps.get(("o", True))


def changed(certificate, change):
    """The certificate with its nodes changed: every Int variable Real, or one node line rewritten."""
    if change == REALS:
        text, count = re.subn(r"(?m)^(n \d+) iv ", r"\1 rv ", certificate)
        assert count, "no Int variable in the certificate:\n" + certificate
        return text
    pattern, replacement = change
    text, count = re.subn(r"(?m)^(n \d+) " + pattern, r"\1 " + replacement, certificate)
    assert count == 1, "%d node lines match %r:\n%s" % (count, pattern, certificate)
    return text


class CheckerIntegerDivisorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source, with_cut, trim=False):
        """The certificate of an input the verified route accepts (on the trimmed clause log if trim)."""
        log = clause_log(source)
        if trim:
            log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log, 60, 4096))
        if with_cut:
            self.assertIn("(declare-fun cut ", log, "the clause log has no cut lemma:\n" + log)
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        self.assertTrue(reference(result["certificate"]),
                        "refcheck.py does not accept the certificate z3check accepts:\n" + result["certificate"])
        return result["certificate"]

    def test_inputs_over_atoms_with_a_common_divisor_certify(self):
        for inputs, with_cut in ((CUT_LEMMAS, True), (DIVIDED_ATOMS, False)):
            for name, assertions in inputs.items():
                with self.subTest(name):
                    self.certified(source_of(assertions), with_cut)
        with self.subTest(BENCHMARK.name):
            self.certified(BENCHMARK.read_text(encoding="utf-8"), True, trim=True)

    def test_only_integer_atoms_are_rounded_and_no_further_than_the_integers_allow(self):
        certificates = {}
        for assertions, change, model in SATISFIABLE:
            with self.subTest(assertions=assertions, change=change, model=model):
                if assertions not in certificates:
                    certificates[assertions] = None  # asked for once: a refused input fails every change of it
                    certificates[assertions] = self.certified(source_of(assertions),
                                                              assertions in CUT_LEMMAS.values())
                certificate = certificates[assertions]
                self.assertIsNotNone(certificate, "the verified route does not check the unchanged input")
                forged = changed(certificate, change)
                accepted, summary = z3check(forged)
                self.assertFalse(accepted, "z3check refuted a satisfiable problem (%s): %s\n%s"
                                 % (model, summary, forged))
                self.assertFalse(reference(forged), "refcheck.py refuted a satisfiable problem (%s):\n%s"
                                 % (model, forged))


MORE_DECLARATIONS = DECLARATIONS + "(declare-fun f (Int) Int)\n"

# Further forms of the atoms: (assertions, whether this Z3's log has a cut lemma; noted only, not
# asserted: the route has to certify the input whichever lemmas Z3 logs for it).
MORE_ATOMS = {
    "a negative constant: 3x - 3y = -2":
        ("(assert (<= (- (* 3 x) (* 3 y)) (- 2))) (assert (>= (- (* 3 x) (* 3 y)) (- 2)))", True),
    "negative coefficients: -5 <= -6x - 9y <= -4":
        ("(assert (<= (+ (* (- 6) x) (* (- 9) y)) (- 4))) (assert (>= (+ (* (- 6) x) (* (- 9) y)) (- 5)))", True),
    "a divisor above 2^31":
        ("(assert (< (* 1000000007 x) (* 1000000007 y)))"
         " (assert (> (+ (* 1000000007 x) 1000000006) (* 1000000007 y)))", True),
    "three variables: 4x + 6y + 10z = 3":
        ("(assert (>= (+ (* 4 x) (* 6 y) (* 10 z)) 3)) (assert (<= (+ (* 4 x) (* 6 y) (* 10 z)) 3))", True),
    "Int-valued applications: 1 <= 3 f(x) - 3 f(y) <= 2":
        ("(assert (<= 1 (- (* 3 (f x)) (* 3 (f y))))) (assert (<= (- (* 3 (f x)) (* 3 (f y))) 2))", True),
    "an integer ite: 1 <= 2 (ite p x y) <= 1":
        ("(assert (<= 1 (* 2 (ite p x y)))) (assert (<= (* 2 (ite p x y)) 1))", False),
    "two divisors: 6x >= 7, 4x <= 7":
        ("(assert (>= (* 6 x) 7)) (assert (<= (* 4 x) 7))", False),
    "negative strict bounds: -8 < 4x < -5":
        ("(assert (< (* 4 x) (- 5))) (assert (> (* 4 x) (- 8)))", False),
    "an equality the divisor divides: 2x + 6y = 4, x + 3y != 2":
        ("(assert (= (+ (* 2 x) (* 6 y)) 4)) (assert (not (= (+ x (* 3 y)) 2)))", False),
}

# Z3 logs the three disequalities of the `distinct` as input clauses; two of them hold at every
# integer point, so their keys are the constant true and no assertion implies them.
DISTINCT_BY_PARITY = "(assert (distinct (* 2 x) (+ (* 2 y) 1) (* 2 z))) (assert (= x z))"


def key_holds(key, point):
    """The value of a linear key tuple of refcheck.py at a point (variable -> number)."""
    if key[0] == "const":
        return key[1]
    value = sum(c * point[v] for v, c in key[1][0]) + key[1][1]
    return {"le": value <= 0, "lt": value < 0}[key[0]] if key[0] != "eq" else (value == 0) == key[2]


def asserted_nodes(certificate):
    """The nodes of a certificate that an assertion (an `A` line) reaches."""
    import refcheck
    nodes, pending = {}, []
    for line in certificate.splitlines():
        parts = line.split(" ; ")[0].split()
        if parts[:1] == ["n"]:
            nodes[int(parts[1])] = [int(child) for child in refcheck.children(parts[2], parts[3:])]
        elif parts[:1] == ["A"]:
            pending.append(int(parts[1]))
    reached = set()
    while pending:
        node = pending.pop()
        if node not in reached:
            reached.add(node)
            pending.extend(nodes[node])
    return reached


class CheckerIntegerDivisorVariantTests(unittest.TestCase):
    """Beyond the inputs of CheckerIntegerDivisorTests: other signs, sizes and terms; the input
    clauses the rounding makes true; and the keys of refcheck.py against the atoms they stand for."""

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, assertions):
        log = clause_log(MORE_DECLARATIONS + assertions + "\n(check-sat)\n")
        result = verified(MORE_DECLARATIONS + assertions + "\n(check-sat)\n", log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        self.assertTrue(reference(result["certificate"]),
                        "refcheck.py does not accept the certificate z3check accepts:\n" + result["certificate"])
        return result["certificate"]

    def test_more_atoms_with_a_common_divisor_certify(self):
        for name, (assertions, _) in MORE_ATOMS.items():
            with self.subTest(name):
                self.certified(assertions)

    def test_an_input_clause_the_integers_make_true_is_a_tautology_step(self):
        certificate = self.certified(DISTINCT_BY_PARITY)
        # 2x != 2y + 1 and 2y + 1 != 2z: unit clauses that are tautologies (this Z3 logs both;
        # 2x != 2z, the one conjunct left of the distinct, is an input clause as before)
        self.assertGreaterEqual(len(re.findall(r"(?m)^t \d+ -?\d+$", certificate)), 1, certificate)

    def test_changed_variants_are_refused(self):
        """Certificates of satisfiable problems made from accepted ones, the steps kept."""
        for name, change, model in (
                ("Int-valued applications: 1 <= 3 f(x) - 3 f(y) <= 2", (r"(?m)^(n \d+) fi ", r"\1 fr "),
                 "a Real-valued f: f(0) = 1/2, f(1) = 0, x = 0, y = 1"),
                # the assertions write -2 as the negation of the numeral 2; the numeral -2 is the log's
                ("a negative constant: 3x - 3y = -2", (r"(?m)^(n \d+) k 2$", r"\1 k 3"), "3x - 3y = -3: x = 0, y = 1"),
                ("two divisors: 6x >= 7, 4x <= 7", (r"(?m)^(n \d+) k 7$", r"\1 k 8"), "6x >= 8, 4x <= 8: x = 2"),
                ("three variables: 4x + 6y + 10z = 3", (r"(?m)^(n \d+) k 3$", r"\1 k 2"), "4x + 6y + 10z = 2: x = -1, y = 1")):
            with self.subTest(name=name, model=model):
                certificate = self.certified(MORE_ATOMS[name][0])
                forged, count = re.subn(change[0], change[1], certificate)
                self.assertTrue(count, "nothing to change in:\n" + certificate)
                # a node that only the clause log mentions is no part of the problem: changing it
                # would leave the unsatisfiable assertions as they were
                rewritten = {int(match.group(1).split()[1]) for match in re.finditer(change[0], certificate)}
                self.assertLessEqual(rewritten, asserted_nodes(certificate),
                                     "a changed node is under no assertion:\n" + certificate)
                accepted, summary = z3check(forged)
                self.assertFalse(accepted, "z3check refuted a satisfiable problem (%s): %s\n%s"
                                 % (model, summary, forged))
                self.assertFalse(reference(forged), "refcheck.py refuted a satisfiable problem (%s):\n%s"
                                 % (model, forged))

    def test_reference_keys_have_the_value_of_their_atoms(self):
        """norm_le, norm_lt and norm_eq of refcheck.py (the Lean checker's normLe, normLt, normEq
        are proved: normLe_eval, normLt_eval, normEq_eval) on every form a*u + b*v + c with small
        coefficients: over two integer variables the key has the atom's value at every integer
        point of a box, and the key of g*(u - v) + c <= 0 is the one of u - v + ceil(c / g) <= 0;
        with v real the key has the atom's value at quarter points too (it is not rounded)."""
        import refcheck
        from fractions import Fraction
        span = range(-4, 5)
        quarters = [Fraction(n, 4) for n in range(-8, 9)]
        for v, v_values in ((2, span), (3, quarters)):  # variable 0 is an integer one; 2 is, 3 is not
            for a in span:
                for b in span:
                    for c in range(-7, 8):
                        form = (tuple((x, k) for x, k in ((0, a), (v, b)) if k), c)
                        for u_value in span:
                            for v_value in v_values:
                                point = {0: u_value, v: v_value}
                                value = a * u_value + b * v_value + c
                                context = (form, point)
                                self.assertEqual(key_holds(refcheck.norm_le(form), point), value <= 0, context)
                                self.assertEqual(key_holds(refcheck.norm_lt(form), point), value < 0, context)
                                self.assertEqual(key_holds(refcheck.norm_eq(form, True), point), value == 0, context)
                                self.assertEqual(key_holds(refcheck.norm_eq(form, False), point), value != 0, context)
        for g in range(1, 7):
            for c in range(-13, 14):
                self.assertEqual(refcheck.norm_le((((0, g), (2, -g)), c)),
                                 ("le", (((0, 1), (2, -1)), -((-c) // g))), (g, c))
                self.assertEqual(refcheck.norm_eq((((0, g), (2, -g)), c), True),
                                 ("eq", (((0, 1), (2, -1)), c // g), True) if c % g == 0 else ("const", False), (g, c))


if __name__ == "__main__":
    unittest.main()
