"""The verified checker z3check on lemmas that hold only after a sum of their premises is rounded.

`x + y = 3` and `x - y = 2` have the rational solution x = 5/2, y = 1/2 and no integer one: their
sum is `2x = 5`. Each premise alone has integer points, so the divided keys of the checker
(Z3Checker.normLe, normEq: `2x + 6y = 5` is false, `3x - 3y <= 2` is `x - y <= 0`) say nothing
about them, and no Farkas sum of the premises is a contradiction, since a Farkas sum is a
rational argument. Z3's sat.smt clause log has such lemmas under two hints:

- `cut`: `(cut 1 (= 2 (+ x (* (- 1) y))) 1 (= 2 (+ x (* (- 1) y))) 1 (= (+ x y) 3) 1 (= (+ x y) 3))`,
  with coefficients that are all 1 and tell nothing (ROUNDED_SUMS);
- `euf` (and `implied-eq`): a lemma that concludes an equality without an integer root,
  `(not (= x (+ 1 (* 2 z)))) (not (= x (* 2 y))) (= (* 2 y) (+ 1 (* 2 z)))`. The conclusion's key is
  the constant false, so what is left to justify is that `x = 2z + 1` and `x = 2y` have no common
  integer solution (NO_INTEGER_ROOT).

Until iteration 171 the normalizer (lean/checker/z3cert.py, not trusted) wrote these lemmas as
`x` steps ("cut lemma not justified", "euf lemma not justified") and the route rejected the input.

The checker needs no new rule for them. Over the integers the premises leave no point on either
side of one more atom: with `x <= 2`, the premises and `x >= 3` sum to a contradiction, and so do
the premises and `x <= 2`. The atom can be a node of the certificate's graph that no assertion
mentions; two Farkas steps (`f`) and a unit propagation (`r`) then give the lemma, and the
rounding is done where it is proved, in the key of the atom (`2x <= 5` is `x <= 2`).

What the tests assert:
- on each whole input the normalizer justifies every step without an obligation, z3check derives
  the empty clause from its certificate, and the reference checker refcheck.py agrees;
- the argument is for integers only and goes no further than they allow: the accepted
  certificates, changed into certificates of satisfiable problems (Z3 confirms that each changed
  problem is satisfiable), are refused by z3check and by refcheck.py. A changed certificate keeps
  its steps. With Real instead of Int variables it is what a checker that rounded a real sum
  would accept; with a constant of the assertions moved by one the sum has an integer root
  (`2x = 6`), and the steps that excluded both sides of the atom must not check any more.

The Lean Proof Checker's unit tests of these steps are data/proof_checker/rules/log-cut/sum-of-equalities,
sum-of-strict-bounds, even-term-equals-odd-application, equality-and-loose-bounds and
data/proof_checker/rules/log-euf/equality-without-integer-root (test_proof_to_lean_proof_checker).
"""

import contextlib
import math
import re
import sys
import unittest
from pathlib import Path

import lean_proof_checker
import proof_certificate
import proof_clause_log
from test_proof_to_lean_checker_applications import clause_log, verified
from test_proof_to_lean_checker_cut import REALS, asserted_nodes, changed, reference, z3check

DECLARATIONS = "(declare-const p Bool) (declare-const x Int) (declare-const y Int) (declare-const z Int)" \
               " (declare-const w Int) (declare-fun f (Int) Int)\n"

# Refuted by a `cut` lemma that rounds a sum of its premises (on the Z3 of 2026-12-17 every one of
# these logs has such a lemma, and the base normalizer stops at it: "cut lemma not justified").
ROUNDED_SUMS = {
    "two equalities: x + y = 3, x - y = 2 (2x = 5)":
        "(assert (= (+ x y) 3)) (assert (= (- x y) 2))",
    "four variables: x + y = z + w, x - y = z - w + 1 (2x = 2z + 1)":
        "(assert (= (+ x y) (+ z w))) (assert (= (- x y) (+ (- z w) 1)))",
    "three equalities: x + y + z = 4, x - y = 1, x - z = 2 (3x = 7)":
        "(assert (= (+ x y z) 4)) (assert (= (- x y) 1)) (assert (= (- x z) 2))",
    "bounds, not equalities: 3 <= x + y <= 3, 2 <= x - y <= 2, 0 <= x <= 10":
        "(assert (<= 3 (+ x y))) (assert (<= (+ x y) 3)) (assert (<= 2 (- x y))) (assert (<= (- x y) 2))"
        " (assert (<= 0 x)) (assert (<= x 10))",
    "over an application: f(x) + y = 3, f(x) - y = 2":
        "(assert (= (+ (f x) y) 3)) (assert (= (- (f x) y) 2))",
    "an application between an even term and 3: 2x = f(y), f(y) = 3":
        "(assert (= (* 2 x) (f y))) (assert (= (f y) 3))",
    "a rounded sum in each case of a split":
        "(assert (or p (= (+ x y) 3))) (assert (or p (= (- x y) 2)))"
        " (assert (or (not p) (= (+ x z) 5))) (assert (or (not p) (= (- x z) 2)))",
    "through an integer ite: 2x = (ite p y 3), y = 5":
        "(assert (= (* 2 x) (ite p y 3))) (assert (= y 5))",
    "4x = (ite p 1 3)":
        "(assert (= (* 4 x) (ite p 1 3)))",
}

# Refuted through an `euf` lemma that concludes an equality without an integer root (the base
# normalizer: "euf lemma not justified"). The first three certified before iteration 170, when
# the conclusion was an ordinary atom and the lemma a split step.
NO_INTEGER_ROOT = {
    "3y = 12x under an ite, y = 1":
        "(assert (ite p (= (* 3 y) (* 12 x)) (> x z))) (assert (<= y 1)) (assert (>= y 1))"
        " (assert (<= (ite p x y) 2)) (assert (>= (ite p x y) 2)) (assert (>= x z))",
    "the same with atoms Z3 divides":
        "(assert (ite p (= (* 3 y) (* 12 x)) (> (* 12 x) (* 12 z)))) (assert (= (* 2 y) 2))"
        " (assert (= (+ (* (- 2) (ite p x y)) (* 2 y)) (- 2))) (assert (>= x z))",
    "the same under a conjunction":
        "(assert (and (ite p (= (* 3 y) (+ (* 3 x) (* 9 x))) (> (+ (* 12 x) (* (- 12) z)) 0)) (= (* 2 y) 2)))"
        " (assert (= (+ (* (- 2) (ite p x y)) (* 2 y)) (- 2)))",
    "x is even and odd: x = 2y, x = 2z + 1":
        "(assert (= x (* 2 y))) (assert (= x (+ (* 2 z) 1)))",
    "f(x) is even and odd: f(x) = 2y, f(x) = 2z + 1":
        "(assert (= (f x) (* 2 y))) (assert (= (f x) (+ (* 2 z) 1)))",
    "f(x) is even and odd, in one case of a split":
        "(assert (or p (= (f x) (* 2 y)))) (assert (or p (= (f x) (+ (* 2 z) 1)))) (assert (not p))",
}

# Certificates of satisfiable problems, made from the certificate of an input: (input, what to
# change in the certificate's nodes, the same change made to the input, a model of it). REALS turns
# every Int variable into a Real one; a pair (pattern, replacement) rewrites one node line, here a
# numeral that the assertions use.
REAL_DECLARATIONS = "(declare-const p Bool) (declare-const x Real) (declare-const y Real) (declare-const z Real)" \
                    " (declare-const w Real) (declare-fun f (Real) Int)\n"
SATISFIABLE = [
    ("two equalities: x + y = 3, x - y = 2 (2x = 5)", REALS, None, "x = 5/2, y = 1/2"),
    ("two equalities: x + y = 3, x - y = 2 (2x = 5)", (r"k 3$", "k 4"),
     "(assert (= (+ x y) 4)) (assert (= (- x y) 2))", "x = 3, y = 1"),
    ("three equalities: x + y + z = 4, x - y = 1, x - z = 2 (3x = 7)", REALS, None, "x = 7/3, y = 4/3, z = 1/3"),
    ("three equalities: x + y + z = 4, x - y = 1, x - z = 2 (3x = 7)", (r"k 4$", "k 3"),
     "(assert (= (+ x y z) 3)) (assert (= (- x y) 1)) (assert (= (- x z) 2))", "x = 2, y = 1, z = 0"),
    ("bounds, not equalities: 3 <= x + y <= 3, 2 <= x - y <= 2, 0 <= x <= 10", REALS, None, "x = 5/2, y = 1/2"),
    ("bounds, not equalities: 3 <= x + y <= 3, 2 <= x - y <= 2, 0 <= x <= 10", (r"k 3$", "k 4"),
     "(assert (<= 4 (+ x y))) (assert (<= (+ x y) 4)) (assert (<= 2 (- x y))) (assert (<= (- x y) 2))"
     " (assert (<= 0 x)) (assert (<= x 10))", "x = 3, y = 1"),
    ("an application between an even term and 3: 2x = f(y), f(y) = 3", REALS, None, "x = 3/2, f(y) = 3"),
    ("an application between an even term and 3: 2x = f(y), f(y) = 3", (r"k 3$", "k 4"),
     "(assert (= (* 2 x) (f y))) (assert (= (f y) 4))", "x = 2, f(y) = 4"),
    ("x is even and odd: x = 2y, x = 2z + 1", REALS, None, "x = 1, y = 1/2, z = 0"),
    ("x is even and odd: x = 2y, x = 2z + 1", (r"k 1$", "k 2"),
     "(assert (= x (* 2 y))) (assert (= x (+ (* 2 z) 2)))", "x = 2, y = 1, z = 0"),
]


def source_of(assertions, declarations=DECLARATIONS):
    return declarations + assertions + "\n(check-sat)\n"


def satisfiable(source):
    """Z3's answer on an SMT-LIB script is sat."""
    import z3
    solver = z3.Solver()
    solver.add(z3.parse_smt2_string(source))
    return solver.check() == z3.sat


class CheckerRoundedSumTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def certified(self, source):
        """The certificate of an input the verified route accepts."""
        log = clause_log(source)
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        self.assertTrue(reference(result["certificate"]),
                        "refcheck.py does not accept the certificate z3check accepts:\n" + result["certificate"])
        return result["certificate"]

    def test_inputs_refuted_by_a_rounded_sum_of_premises_certify(self):
        for inputs in (ROUNDED_SUMS, NO_INTEGER_ROOT):
            for name, assertions in inputs.items():
                with self.subTest(name):
                    self.certified(source_of(assertions))

    def test_a_sum_is_rounded_for_integers_only_and_no_further_than_they_allow(self):
        inputs = dict(ROUNDED_SUMS)
        inputs.update(NO_INTEGER_ROOT)
        certificates = {}
        for name, change, changed_assertions, model in SATISFIABLE:
            with self.subTest(input=name, change=change, model=model):
                changed_source = source_of(inputs[name], REAL_DECLARATIONS) if change == REALS \
                    else source_of(changed_assertions)
                self.assertTrue(satisfiable(changed_source),
                                "the changed problem was meant to be satisfiable:\n" + changed_source)
                if name not in certificates:
                    certificates[name] = None  # asked for once: a refused input fails every change of it
                    certificates[name] = self.certified(source_of(inputs[name]))
                certificate = certificates[name]
                self.assertIsNotNone(certificate, "the verified route does not check the unchanged input")
                forged = changed(certificate, change)
                if change != REALS:  # the rewritten numeral is one the assertions use
                    node = int(re.search(r"(?m)^n (\d+) " + change[0], certificate).group(1))
                    self.assertIn(node, asserted_nodes(certificate),
                                  "the changed node is not part of an assertion:\n" + certificate)
                accepted, summary = z3check(forged)
                self.assertFalse(accepted, "z3check refuted a satisfiable problem (%s): %s\n%s"
                                 % (model, summary, forged))
                self.assertFalse(reference(forged), "refcheck.py refuted a satisfiable problem (%s):\n%s"
                                 % (model, forged))


# More whole inputs for the normalizer's search (Normalizer.rounded, rounded_sum and
# implicit_equalities in lean/checker/z3cert.py), each rejected before it.
MORE_DECLARATIONS = DECLARATIONS + "(declare-const q Bool) (declare-const u Int)\n"
MORE_ROUNDED_SUMS = {
    # every row has coefficients with gcd 1, and so has every row of the echelon form in the
    # order x, y, z: the sum shows only once y is eliminated (2x - 2z = 1)
    "an elimination order that hides the sum: 2x + y = 1, y + 2z = 0":
        "(assert (= (+ (* 2 x) y) 1)) (assert (= (+ y (* 2 z)) 0))",
    "no coefficient 1: 3x + 2y = 1, 3x - 2y + 4z = 2":
        "(assert (= (+ (* 3 x) (* 2 y)) 1)) (assert (= (+ (* 3 x) (* (- 2) y) (* 4 z)) 2))",
    "coprime coefficients: 6x + 10y + 15z = 1, 6x + 10y - 15z = 2":
        "(assert (= (+ (* 6 x) (* 10 y) (* 15 z)) 1)) (assert (= (+ (* 6 x) (* 10 y) (* (- 15) z)) 2))",
    "12x + 18y + 5z = 1, 12x + 18y + 11z = 4":
        "(assert (= (+ (* 12 x) (* 18 y) (* 5 z)) 1)) (assert (= (+ (* 12 x) (* 18 y) (* 11 z)) 4))",
    "large coefficients: 1000001x + 999999y = 7, 1000001x - 999999y = 4":
        "(assert (= (+ (* 1000001 x) (* 999999 y)) 7)) (assert (= (- (* 1000001 x) (* 999999 y)) 4))",
    "four equalities over four variables":
        "(assert (= (+ x y z w) 10)) (assert (= (- x y) 1)) (assert (= (- z w) 1)) (assert (= (- x z) 1))",
    "a sum that is 1 modulo 3: x + y = 3z + 1, x - y = 3w, 2x = 3u + 2":
        "(assert (= (+ x y) (+ 1 (* 3 z)))) (assert (= (- x y) (* 3 w))) (assert (= (+ x x) (+ 2 (* 3 u))))",
    "pairs of bounds over three variables":
        "(assert (<= 5 (+ x y z))) (assert (<= (+ x y z) 5)) (assert (<= 2 (- x y))) (assert (<= (- x y) 2))"
        " (assert (<= 0 (- x z))) (assert (<= (- x z) 0))",
    "an equality and two strict bounds: x + y = 3, 1 < x - y < 3":
        "(assert (= (+ x y) 3)) (assert (< 1 (- x y))) (assert (< (- x y) 3))",
    "a bound left after a disequality: x + y = 3, 2 <= x - y <= 3, x - y != 3":
        "(assert (= (+ x y) 3)) (assert (>= (- x y) 2)) (assert (<= (- x y) 3)) (assert (distinct (- x y) 3))",
    "a rounded sum in each of three cases":
        "(assert (or p q (= (+ x y) 3))) (assert (or p q (= (- x y) 2))) (assert (or (not p) (= (+ x z) 5)))"
        " (assert (or (not p) (= (- x z) 2))) (assert (or (not q) p (= (+ y z) 1)))"
        " (assert (or (not q) p (= (- y z) 4)))",
    "an integer ite in the sum: (ite p x y) + z = 3, (ite p x y) - z = 2":
        "(assert (= (+ (ite p x y) z) 3)) (assert (= (- (ite p x y) z) 2))",
}


# QF_LIA cut_lemmas/20-vars/cut_lemma_03_012 (2,801 bytes, 20 Int variables), as
# lean/checker/z3log.py prepares it, on the trimmed clause log (273 kB, 21 cut lemmas). Two of the
# cuts, of 26 bounds over 15 variables each, are Gomory cuts with no sum of equalities to round.
GOMORY_BENCHMARK = Path(__file__).resolve().parent / "data" / "QF_LIA_cut_lemma_03_012.smt2"


# Refuted by a `cut` lemma that rounds a bound through an equality: the equalities have integer
# roots, no bound holds with equality (so there is no sum of equalities to round), and the
# rational solutions are unbounded (so atoms x <= k go down one branch without end). Without the
# atom for it each is "cut lemma not justified" after ROUNDED_DEPTH atoms. The cut lemmas of
# QF_LIA rings_preprocessed/ring_2exp4_5vars_3ite_unsat (arithmetic modulo 16) are of this kind.
BOUNDS_THROUGH_EQUALITIES = {
    "x = 4y, 1 <= x + 4z <= 3 (1 <= 4(y + z) <= 3)":
        "(assert (= x (* 4 y))) (assert (<= 1 (+ x (* 4 z)))) (assert (<= (+ x (* 4 z)) 3))",
    "x + y = 4z, 1 <= x + y + 4w <= 3":
        "(assert (= (+ x y) (* 4 z))) (assert (<= 1 (+ x y (* 4 w)))) (assert (<= (+ x y (* 4 w)) 3))",
    "a remainder: x = 3y + 1, 2 <= x - 3z <= 3":
        "(assert (= x (+ (* 3 y) 1))) (assert (<= (* 3 z) (- x 2))) (assert (<= x (+ (* 3 z) 3)))",
    "modulo 16: x - y = 16z, 1 <= x - y + 16w <= 15":
        "(assert (= (- x y) (* 16 z))) (assert (<= 1 (+ (- x y) (* 16 w)))) (assert (<= (+ (- x y) (* 16 w)) 15))",
    "two equalities: x = 2y, y = 2z, 1 <= x + 4w <= 3":
        "(assert (= x (* 2 y))) (assert (= y (* 2 z))) (assert (<= 1 (+ x (* 4 w)))) (assert (<= (+ x (* 4 w)) 3))",
    "one side a sum of two bounds: x = 4y, x + 4z <= w + 3, w <= 0, 1 <= x + 4z":
        "(assert (= x (* 4 y))) (assert (<= (+ x (* 4 z)) (+ w 3))) (assert (<= w 0)) (assert (<= 1 (+ x (* 4 z))))",
    "strict bounds: x = 6y, 0 < x + 6z < 6":
        "(assert (= x (* 6 y))) (assert (< 0 (+ x (* 6 z)))) (assert (< (+ x (* 6 z)) 6))",
    "over an application: f(x) = 4y, 1 <= f(x) + 4z <= 3":
        "(assert (= (f x) (* 4 y))) (assert (<= 1 (+ (f x) (* 4 z)))) (assert (<= (+ (f x) (* 4 z)) 3))",
    "an equality that fixes a variable: x = 5y, u = 5, 5z + 1 <= x + u <= 5z + 4":
        "(assert (= x (* 5 y))) (assert (= u 5)) (assert (<= (+ (* 5 z) 1) (+ x u))) (assert (<= (+ x u) (+ (* 5 z) 4)))",
}


def gcd_of(numbers):
    result = 0
    for number in numbers:
        result = math.gcd(result, number)
    return result


@contextlib.contextmanager
def recorded_searches():
    """The searches of the normalizer while the block runs: for each top-level call of
    z3cert.split_tree its premises, its tree (None: nothing found) and the atoms it used."""
    import z3cert
    original, searches = z3cert.split_tree, []

    def recorded(premises, budget, depth=0):  # the search recurses through the module's name
        before = budget[0]
        tree = original(premises, budget, depth)
        if depth == 0:
            searches.append((list(premises), tree, before - budget[0]))
        return tree

    z3cert.split_tree = recorded
    try:
        yield searches
    finally:
        z3cert.split_tree = original


def atoms_of(tree):
    """The atoms of a tree of z3cert.split_tree, without the multipliers of its Farkas leaves."""
    return None if tree is None or tree[0] == "f" else (tree[1], tree[2], atoms_of(tree[3]), atoms_of(tree[4]))


def size_of(tree):
    """(atoms, atoms on the longest branch) of a tree of z3cert.split_tree."""
    if tree is None or tree[0] == "f":
        return 0, 0
    below, above = size_of(tree[3]), size_of(tree[4])
    return 1 + below[0] + above[0], 1 + max(below[1], above[1])


class RoundedSumSearchTests(unittest.TestCase):
    """The normalizer's search for a sum to round. The search is not trusted (z3check checks the
    steps it writes), so these tests are about what it finds, and that it stops."""

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def test_more_inputs_that_round_a_sum_certify(self):
        for name, assertions in MORE_ROUNDED_SUMS.items():
            with self.subTest(name):
                source = source_of(assertions, MORE_DECLARATIONS)
                log = clause_log(source)
                result = verified(source, log)
                self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                                % (result["detail"], log))
                self.assertTrue(reference(result["certificate"]), "refcheck.py refuses:\n" + result["certificate"])

    def test_a_benchmark_with_gomory_cuts_certifies(self):
        """The two Gomory cuts of the file are refuted by trees of atoms x <= k (measured on
        2026-12-17: 3 and 45 atoms, 4 and 46 Farkas leaves, 3 and 15 atoms deep; the certificate
        has 427 `f` and 261 `r` steps where it had 377 and 213, and two `x` steps). The trees
        depend on the rational solutions Z3 returns, so another Z3 can give larger ones: a
        failure here names the searches and their sizes against the limits. They do not depend
        on what the process did with Z3 before: each search, repeated, finds the same atoms."""
        import z3cert
        source = GOMORY_BENCHMARK.read_text(encoding="utf-8")
        log = str(proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(),
                                                   clause_log(source), 60, 4096))
        self.assertIn("(declare-fun cut ", log)
        with recorded_searches() as searches:
            result = verified(source, log)
        sizes = "; ".join("%d premises: %s, %d atoms used" % (
            len(premises), "no tree" if tree is None else "a tree of %d atoms, %d on a branch" % size_of(tree), used)
            for premises, tree, used in searches)
        self.assertTrue(result["accepted"], "the verified route does not check the file: %s\nsearches (limits: %d "
                        "atoms for a lemma, %d on a branch): %s"
                        % (result["detail"], z3cert.ROUNDED_SPLITS, z3cert.ROUNDED_DEPTH, sizes))
        self.assertTrue(reference(result["certificate"]), "refcheck.py refuses the certificate z3check accepts")
        self.assertTrue(any(tree is not None and size_of(tree)[0] > 1 for _, tree, _ in searches),
                        "no lemma of the file needed a tree of several atoms: " + sizes)
        for premises, tree, _ in searches:
            again = z3cert.split_tree(premises, [z3cert.ROUNDED_SPLITS])
            self.assertEqual(atoms_of(again), atoms_of(tree),
                             "the same premises gave other atoms the second time (%s, then %s)"
                             % (size_of(tree), size_of(again)))
        saved = z3cert.ROUNDED_SPLITS
        z3cert.ROUNDED_SPLITS = 0
        try:
            without = verified(source, log)
        finally:
            z3cert.ROUNDED_SPLITS = saved
        self.assertFalse(without["accepted"], "the file no longer needs the search: pin another")
        self.assertIn("cut lemma not justified", without["detail"])

    def test_the_sum_is_rounded_in_an_atom_the_input_does_not_have(self):
        """x + y = 3, x - y = 2: the lemma is a unit propagation from two Farkas steps over one
        more atom, x <= 2, and nothing is left as an obligation."""
        source = source_of(ROUNDED_SUMS["two equalities: x + y = 3, x - y = 2 (2x = 5)"])
        result = verified(source, clause_log(source))
        self.assertTrue(result["accepted"], result["detail"])
        certificate = result["certificate"]
        nodes = dict(re.findall(r"(?m)^n (\d+) (.*)$", certificate))
        farkas = re.findall(r"(?m)^f \d+ (.*) ;", certificate)
        self.assertEqual(len(farkas), 2, certificate)
        atoms = [set(abs(int(literal)) - 1 for literal in step.split()) for step in farkas]
        self.assertEqual(atoms[0], atoms[1], "the two Farkas steps are not over the same atoms:\n" + certificate)
        bounds = [node for node in atoms[0] if nodes[str(node)].startswith("<= ")]
        self.assertEqual(len(bounds), 1, certificate)
        self.assertNotIn(bounds[0], asserted_nodes(certificate), certificate)
        kind, left, right = nodes[str(bounds[0])].split()
        self.assertEqual((kind, nodes[left], nodes[right]), ("<=", "iv x", "k 2"), certificate)
        self.assertNotRegex(certificate, r"(?m)^[ox] ")

    def test_rounded_sum_finds_a_sum_exactly_when_the_equalities_have_no_integer_root(self):
        """Seeded random systems of one to three equalities over two to four variables, against
        Z3: `rounded_sum` answers None exactly when the system has an integer solution (or no
        rational one), and its answer (d, k) is a direction with gcd 1 that the equalities put
        strictly between k and k + 1."""
        import random
        import z3
        import z3cert
        rng = random.Random(171)
        found = solvable = 0
        for _ in range(300):
            variables = [2 * i for i in range(rng.randint(2, 4))]
            system = []
            for _ in range(rng.randint(1, 3)):
                coefs = tuple((v, c) for v, c in ((v, rng.randint(-4, 4)) for v in variables) if c)
                if coefs:
                    system.append((coefs, rng.randint(-6, 6)))
            answer = z3cert.rounded_sum(system)

            def holds(sort, extra=None):
                names = {v: sort("v%d" % v) for v in variables}
                solver = z3.Solver()
                for coefs, const in system:
                    solver.add(z3.Sum([c * names[v] for v, c in coefs]) + const == 0)
                if extra is not None:
                    solver.add(extra(names))
                return solver.check() == z3.sat

            with self.subTest(system=system, answer=answer):
                if answer is None:
                    solvable += 1
                    self.assertTrue(holds(z3.Int) or not holds(z3.Real),
                                    "no sum found, and the equalities have rational roots and no integer one")
                else:
                    found += 1
                    direction, bound = answer
                    self.assertTrue(all(isinstance(c, int) for _, c in direction) and isinstance(bound, int))
                    self.assertEqual(gcd_of(c for _, c in direction), 1)
                    value = lambda names: z3.Sum([c * names[v] for v, c in direction])
                    self.assertFalse(holds(z3.Real, lambda names: z3.Or(value(names) <= bound,
                                                                        value(names) >= bound + 1)),
                                     "the equalities do not put the direction strictly between the bounds")
                    self.assertFalse(holds(z3.Int))
        self.assertGreater(found, 30, "the sample has too few systems without an integer root")
        self.assertGreater(solvable, 30, "the sample has too few systems with an integer root")

    def test_implicit_equalities_are_the_bounds_every_rational_solution_meets(self):
        import z3cert
        x, y, z = 0, 2, 4
        le = lambda coefs, const: ("le", (tuple(sorted(coefs.items())), const))
        eq = lambda coefs, const: ("eq", (tuple(sorted(coefs.items())), const), True)
        upper, lower = le({x: 1, y: 1}, -3), le({x: -1, y: -1}, 3)  # x + y <= 3, x + y >= 3
        self.assertEqual(z3cert.implicit_equalities([upper, lower, le({x: 1}, -10)]), {0, 1})
        self.assertEqual(z3cert.implicit_equalities([upper, le({x: -1, y: -1}, 2), le({x: 1}, -10)]), set())
        # x - y = 2 with x <= 3 and y >= 1: both bounds are met, through the equality
        self.assertEqual(z3cert.implicit_equalities([eq({x: 1, y: -1}, -2), le({x: 1}, -3), le({y: -1}, 1)]), {1, 2})
        # x <= y, y <= z, z <= x hold with equality only together; z <= 7 does not
        cycle = [le({x: 1, y: -1}, 0), le({y: 1, z: -1}, 0), le({z: 1, x: -1}, 0), le({z: 1}, -7)]
        self.assertEqual(z3cert.implicit_equalities(cycle), {0, 1, 2})

    def test_a_search_over_its_limit_leaves_the_lemma_unjustified(self):
        """The search counts its atoms and the elimination its operations, and both give up at a
        limit; the lemma is then an `x` step, which the route rejects (it is not an obligation,
        and not accepted). 2x + y = 1, y + 2z = 0 has rational solutions without end, so without
        the elimination the atoms x <= k go down one branch until ROUNDED_DEPTH."""
        import z3cert
        source = source_of(MORE_ROUNDED_SUMS["an elimination order that hides the sum: 2x + y = 1, y + 2z = 0"],
                           MORE_DECLARATIONS)
        log = clause_log(source)
        self.assertTrue(verified(source, log)["accepted"])
        x, y, z = 0, 2, 4
        premises = [("eq", (((x, 2), (y, 1)), -1), True), ("eq", (((y, 1), (z, 2)), 0), True)]
        self.assertEqual(z3cert.rounded_sum([p[1] for p in premises]), (((x, -1), (z, 1)), -1))  # -1 < z - x < 0
        for limits in ({"ROUNDED_SPLITS": 0}, {"ROUNDED_DEPTH": 0}, {"ROUNDED_SUM_OPERATIONS": 1},
                       {"ROUNDED_SUM_BITS": 0}, {"ROUNDED_SUM_OPERATIONS": 1, "ROUNDED_SPLITS": 8}):
            with self.subTest(limits=limits):
                saved = {name: getattr(z3cert, name) for name in limits}
                for name, value in limits.items():
                    setattr(z3cert, name, value)
                try:
                    if any(name.startswith("ROUNDED_SUM") for name in limits):
                        self.assertIsNone(z3cert.rounded_sum([p[1] for p in premises]))
                    budget = [z3cert.ROUNDED_SPLITS]
                    self.assertIsNone(z3cert.split_tree(premises, budget))
                    self.assertGreaterEqual(budget[0], 0)
                    self.assertGreaterEqual(budget[0], z3cert.ROUNDED_SPLITS - z3cert.ROUNDED_DEPTH)
                    result = verified(source, log)
                finally:
                    for name, value in saved.items():
                        setattr(z3cert, name, value)
                self.assertFalse(result["accepted"])
                self.assertRegex(result["detail"], r"normalizer: .*'x': 1, .*'cut lemma not justified': 1")
                self.assertRegex(result["certificate"], r"(?m)^x \d+ .*; cut lemma not justified$")

    def test_inputs_that_round_a_bound_through_an_equality_certify(self):
        for name, assertions in BOUNDS_THROUGH_EQUALITIES.items():
            with self.subTest(name):
                source = source_of(assertions, MORE_DECLARATIONS)
                log = clause_log(source)
                with recorded_searches() as searches:
                    result = verified(source, log)
                self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                                % (result["detail"], log))
                self.assertTrue(reference(result["certificate"]), "refcheck.py refuses:\n" + result["certificate"])
                self.assertTrue(any(tree is not None and tree[0] == "split" for _, tree, _ in searches),
                                "the input no longer needs an atom: pin another\n" + log)

    def test_a_bound_is_rounded_through_an_equality_by_one_atom(self):
        """x = 4y, 1 <= x + 4z <= 3: the atom is y + z <= 0, and both sides of it are Farkas
        sums. The certificate is one of integers: with Real variables (x = 2, y = 1/2, z = 0),
        or with the upper bound moved to 4 (x = 4, y = 1, z = 0), it is refused."""
        import z3cert
        x, y, z = 0, 2, 4
        le = lambda coefs, const: ("le", (tuple(sorted(coefs.items())), const))
        premises = [("eq", (((x, 1), (y, -4)), 0), True), le({x: -1, z: -4}, 1), le({x: 1, z: 4}, -3)]
        self.assertIsNone(z3cert.farkas(premises))
        self.assertEqual(z3cert.implicit_equalities(premises), set())
        self.assertIsNone(z3cert.rounded_sum([premises[0][1]]), "x = 4y has integer roots")
        budget = [z3cert.ROUNDED_SPLITS]
        tree = z3cert.split_tree(premises, budget)
        self.assertIsNotNone(tree)
        self.assertEqual(budget[0], z3cert.ROUNDED_SPLITS - 1, "one atom: %r" % (tree,))
        kind, direction, bound, below, above = tree
        self.assertEqual((kind, below[0], above[0]), ("split", "f", "f"), tree)
        self.assertIn((direction, bound), ((((y, 1), (z, 1)), 0), (((y, -1), (z, -1)), -1)), tree)
        # a wider strip has an integer point (x + 4z = 4), and no atom of this kind
        self.assertIsNone(z3cert.split_tree(premises[:2] + [le({x: 1, z: 4}, -4)], [z3cert.ROUNDED_SPLITS]))

        name = "x = 4y, 1 <= x + 4z <= 3 (1 <= 4(y + z) <= 3)"
        source = source_of(BOUNDS_THROUGH_EQUALITIES[name], MORE_DECLARATIONS)
        result = verified(source, clause_log(source))
        self.assertTrue(result["accepted"], result["detail"])
        certificate = result["certificate"]
        self.assertNotRegex(certificate, r"(?m)^[ox] ")
        moved = BOUNDS_THROUGH_EQUALITIES[name].replace("(* 4 z)) 3)", "(* 4 z)) 4)")
        for change, changed_source in ((REALS, source_of(BOUNDS_THROUGH_EQUALITIES[name], REAL_DECLARATIONS)),
                                       ((r"k 3$", "k 4"), source_of(moved, MORE_DECLARATIONS))):
            with self.subTest(change=change):
                self.assertTrue(satisfiable(changed_source), "meant to be satisfiable:\n" + changed_source)
                forged = changed(certificate, change)
                if change != REALS:
                    node = int(re.search(r"(?m)^n (\d+) " + change[0], certificate).group(1))
                    self.assertIn(node, asserted_nodes(certificate), certificate)
                self.assertFalse(z3check(forged)[0], forged)
                self.assertFalse(reference(forged), forged)

    def test_a_rejected_run_stops_searching(self):
        """Twenty hand-written `cut` lemmas that hold and that the search does not refute:
        1 + 4i - u <= 4x - 4y <= 3 + 4i + w with u <= 0 and w <= 0 rounds a sum of two bounds,
        the rational solutions are unbounded, and each search goes down one branch to its
        limit. The first lemma loses the certificate; the searches after it stop once a
        lemma's worth of atoms (256) is spent, so the run costs at most two of them, not
        twenty, and every lemma is an `x` step."""
        import z3cert
        shared = ["(<= u 0)", "(<= w 0)"]
        families = [["(<= (- %d u) (- (* 4 x) (* 4 y)))" % (1 + 4 * i), "(<= (- (* 4 x) (* 4 y)) (+ %d w))" % (3 + 4 * i)]
                    + shared for i in range(20)]
        source = "(declare-const x Int) (declare-const y Int) (declare-const u Int) (declare-const w Int)\n%s\n" \
                 "(check-sat)\n" % " ".join("(assert %s)" % bound for bound in families[0])
        self.assertFalse(satisfiable(source))
        log = "(declare-fun x () Int) (declare-fun y () Int) (declare-fun u () Int) (declare-fun w () Int)\n%s\n" \
              "(declare-fun cut (Int Bool Int Bool Int Bool Int Bool) Proof)\n" \
              % " ".join("(assume %s)" % bound for bound in families[0])
        for number, bounds in enumerate(families):
            log += "(define-const $%d Proof (cut %s))\n(infer %s $%d)\n" % (
                number, " ".join("1 " + bound for bound in bounds), " ".join("(not %s)" % bound for bound in bounds),
                number)
        log += "(infer rup)\n"
        with recorded_searches() as searches:
            result = verified(source, log)
        self.assertFalse(result["accepted"])
        self.assertRegex(result["detail"], r"normalizer: .*'x': 20, .*'cut lemma not justified': 20")
        self.assertTrue(searches and all(tree is None for _, tree, _ in searches), searches)
        self.assertGreater(searches[0][2], 8, "the first search was meant to run to a limit")
        self.assertLess(len(searches), 20, "a search for every lemma of a run that is lost")
        self.assertLessEqual(sum(used for _, _, used in searches), 512)

    def test_bounds_without_an_integer_point_are_refuted_by_a_tree_of_atoms(self):
        """Branch and bound where no sum of equalities is rounded: the triangle x + 2y <= 0,
        3x - y >= 1, x - 3y <= 1 has rational points (x = 2/5, y = -1/5) and no integer one, every
        bound has coefficients with gcd 1, and none holds with equality throughout. As the
        premises of a hand-written `cut` lemma, the tree's steps are checked by z3check and
        refcheck.py; with one bound moved (x + 2y <= 1 has the point x = 1, y = 0) there is no
        tree and the lemma stays unjustified."""
        import z3cert
        x, y = 0, 2
        le = lambda coefs, const: ("le", (tuple(sorted(coefs.items())), const))
        triangle = [le({x: 1, y: 2}, 0), le({x: -3, y: 1}, 1), le({x: 1, y: -3}, -1)]
        self.assertIsNone(z3cert.farkas(triangle))
        self.assertEqual(z3cert.implicit_equalities(triangle), set())
        tree = z3cert.split_tree(triangle, [z3cert.ROUNDED_SPLITS])
        self.assertIsNotNone(tree)
        self.assertEqual(tree[0], "split")
        self.assertEqual(len(tree[1]), 1, "the atom is a bound of one variable: %r" % (tree,))
        self.assertIsNone(z3cert.split_tree([le({x: 1, y: 2}, -1)] + triangle[1:], [z3cert.ROUNDED_SPLITS]))
        bounds = ["(<= (+ x (* 2 y)) %d)", "(>= (- (* 3 x) y) 1)", "(<= (- x (* 3 y)) 1)"]
        source = "(declare-const x Int) (declare-const y Int)\n%s\n(check-sat)\n" \
                 % " ".join("(assert %s)" % bound for bound in bounds)
        log = "(declare-fun x () Int) (declare-fun y () Int)\n%s\n" \
              "(declare-fun cut (Int Bool Int Bool Int Bool) Proof)\n" \
              "(define-const $1 Proof (cut %s))\n(infer %s $1)\n(infer rup)\n" \
              % (" ".join("(assume %s)" % bound for bound in bounds), " ".join("1 " + bound for bound in bounds),
                 " ".join("(not %s)" % bound for bound in bounds))
        result = verified(source % 0, log % (0, 0, 0))
        self.assertTrue(result["accepted"], "%s\n%s" % (result["detail"], result["certificate"]))
        self.assertTrue(reference(result["certificate"]), result["certificate"])
        self.assertGreaterEqual(len(re.findall(r"(?m)^f ", result["certificate"])), 2, result["certificate"])
        self.assertNotRegex(result["certificate"], r"(?m)^[ox] ")
        forged = changed(result["certificate"], REALS)  # the same steps for Real x, y: x = 2/5, y = -1/5
        self.assertFalse(z3check(forged)[0], forged)
        self.assertFalse(reference(forged), forged)
        moved = verified(source % 1, log % (1, 1, 1))
        self.assertFalse(moved["accepted"])
        self.assertIn("cut lemma not justified", moved["detail"])


if __name__ == "__main__":
    unittest.main()
