"""The verified checker z3check on inputs with uninterpreted function applications.

Direct tests of the verified route (lean/checker/z3cert.py, which is not trusted, then the
executable z3check built from lean/Z3Checker) on whole small inputs, next to the per-step tests
of the Lean Proof Checker (test_proof_to_lean_proof_checker.py).

The inputs are chosen so that their refutations need nothing about the functions: Z3's clause
logs hold input clauses, unit propagation and linear-arithmetic lemmas (farkas, bound,
implied-eq) over the terms (f x), (g x y), (f (g x 1)), and no congruence lemma (hint euf). An
application is then an opaque term of the linear forms, as an arithmetic ite already is. Until
iteration 168 z3cert.py stopped on the first application with "unsupported operator: f", and
on its declaration in the log with "uninterpreted function in the log: f".

What each test asserts:
- the normalizer writes a certificate with every step justified and no obligation, and z3check
  derives the empty clause from it;
- an application is a node of the certificate's graph, not a variable: the variables of the
  certificate (node kinds iv, rv, bv) are the constants the input declares. Renaming (f x) to a
  fresh variable in the normalizer would put the application outside what z3check's theorem is
  about, and leave nothing for a congruence rule to read;
- a wrong variant of the same input is not accepted (an assertion removed; two applications of
  one function to different arguments taken for the same term).
"""

import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import z3

import lean_proof_checker
import proof_certificate
import proof_clause_log

DECLARATIONS = """
(declare-const p Bool) (declare-const x Int) (declare-const y Int)
(declare-fun f (Int) Int) (declare-fun g (Int Int) Int)
"""
CONSTANTS = {"p", "x", "y"}

# Input clauses, unit propagation and one Farkas lemma over (f (g x 1)) and (g y (f x)).
NESTED = [
    "(assert (or p (> (f (g x 1)) (g y (f x)))))",
    "(assert (or (not p) (> (f (g x 1)) (+ (g y (f x)) 2))))",
    "(assert (<= (f (g x 1)) (g y (f x))))",
]

# (f x) and (g x y) bound each other from both sides and differ: farkas, bound and implied-eq
# lemmas over the two terms.
SQUEEZED = [
    "(assert (not (= (f x) (g x y))))",
    "(assert (<= (f x) (g x y)))",
    "(assert (>= (f x) (g x y)))",
]

# Satisfiable: f may map x below y. The log claims a contradiction from (f x) < (f y) alone,
# which only holds when the two applications are the same term.
APART = ["(assert (< (f x) (f y)))"]
APART_FORGED_LOG = """
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun f (Int) Int)
(define-const $1 Int (f x))
(define-const $2 Int (f y))
(define-const $3 Bool (< $1 $2))
(assume $3)
(declare-fun farkas (Int Bool) Proof)
(define-const $4 Proof (farkas 1 $3))
(infer $4)
"""


def source_of(assertions):
    return DECLARATIONS + "\n".join(assertions) + "\n(check-sat)\n"


def clause_log(source):
    """Z3's sat.smt clause log of an input, as the Lean Proof Checker takes it."""
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    return proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), commands, 60, 4096)


def verified(source, log):
    """The verified route on an input and a clause log: dict(accepted, detail, certificate).
    Accepted means that the normalizer justified every step without an obligation and that
    z3check derived the empty clause from its certificate."""
    if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
        sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))
    import z3cert
    try:
        text, stats, done = z3cert.certificate(source, log)
    except Exception as error:  # noqa: BLE001 -- whatever the normalizer raises, the input is not checked
        return dict(accepted=False, detail="normalizer: %s: %s" % (type(error).__name__, error), certificate=None)
    if not done or stats.get("x") or stats.get("o"):
        return dict(accepted=False, detail="normalizer: empty clause %s, steps %s" % (
            "derived" if done else "not derived", stats), certificate=text)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.cert"
        path.write_text(text, encoding="utf-8")
        result = subprocess.run([str(lean_proof_checker.Z3CHECK), str(path)], capture_output=True, text=True, timeout=120)
    lines = result.stdout.strip().splitlines()
    summary = lines[0] if lines else result.stderr.strip()[:300]
    accepted = result.returncode == 0 and summary.startswith("empty clause derived") \
        and " failed 0," in summary and summary.endswith("obligations 0")
    return dict(accepted=accepted, detail="z3check: " + summary, certificate=text)


def variables(certificate):
    """The names of the variable nodes of a certificate (`n ID iv|rv|bv NAME`)."""
    return {match.group(1).strip() for match in re.finditer(r"(?m)^n \d+ (?:iv|rv|bv) (.*)$", certificate)}


class CheckerApplicationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()

    def test_tseitin_equivalence_over_a_predicate(self):
        declarations = "(declare-fun R (Int) Bool)\n(declare-fun x () Int)\n(declare-fun a () Bool)\n"
        header = declarations + """\
(define-const $1 Bool (R x))
(define-const $2 Bool (= $1 a))
(declare-fun tseitin (Bool Bool Bool) Proof)
(define-const $3 Proof (tseitin (not $2) a (not $1)))
"""
        # Assume only the negation of the claimed clause, not the hint's literals.
        for valid, gate, claim in ((False, "(not $2)", "$2"), (True, "$2", "(not $2)")):
            with self.subTest(valid=valid):
                equality = gate.replace("$2", "(= (R x) a)")
                source = declarations + f"(assert (R x))\n(assert (not a))\n(assert {equality})\n(check-sat)\n"
                log = header + f"(assume $1)\n(assume (not a))\n(assume {gate})\n" \
                    f"(infer (not $1) a {claim} $3)\n(infer rup)\n"
                if not valid:
                    solver = z3.Solver(ctx=z3.Context())
                    solver.from_string(source)
                    self.assertEqual(solver.check(), z3.sat)
                result = lean_proof_checker.check(("log-verified", source, log, not valid))
                if valid:
                    self.assertEqual((result["outcome"], result["by"]), ("ACCEPTED", "z3check"), result)
                else:
                    self.assertEqual(result["outcome"], "REJECTED", result)

    def test_predicate_applications_keep_their_arguments(self):
        declarations = """\
(declare-fun R (Int) Bool)
(declare-fun x () Int)
(declare-fun y () Int)
"""
        for same_argument in (True, False):
            with self.subTest(same_argument=same_argument):
                other = "x" if same_argument else "y"
                assumptions = f"(R x)", f"(not (R {other}))"
                source = declarations + "".join(f"(assert {t})\n" for t in assumptions) + "(check-sat)\n"
                log = declarations + "".join(f"(assume {t})\n" for t in assumptions) + "(infer rup)\n"
                result = verified(source, log)
                self.assertEqual(result["accepted"], same_argument, result["detail"])
                self.assertIsNotNone(result["certificate"], result["detail"])
                self.assertEqual(len(re.findall(r"(?m)^n \d+ fb \d+ \d+ ; R$", result["certificate"])),
                                 1 if same_argument else 2)

    def certifies(self, assertions):
        source = source_of(assertions)
        log = clause_log(source)
        self.assertRegex(log, r"\(declare-fun [fg] \(Int", "the clause log mentions no application:\n" + log)
        self.assertNotIn("(declare-fun euf", log,
                         "the input was chosen so that its refutation has no congruence lemma:\n" + log)
        result = verified(source, log)
        self.assertTrue(result["accepted"], "the verified route does not check the input: %s\nclause log:\n%s"
                        % (result["detail"], log))
        self.assertLessEqual(variables(result["certificate"]), CONSTANTS,
                             "an application must be a node of the graph over its arguments, not a variable")
        return source, log

    def test_nested_applications_in_clauses_and_a_farkas_lemma(self):
        _, log = self.certifies(NESTED)
        # Without the third assertion nothing justifies the log's input clause for it.
        weaker = verified(source_of(NESTED[:2]), log)
        self.assertFalse(weaker["accepted"], "accepted without the assertion the refutation rests on: %s"
                         % weaker["detail"])

    def test_applications_squeezed_to_an_equality(self):
        self.certifies(SQUEEZED)
        # (f x) and (f y) are different terms: (f x) < (f y) alone is satisfiable.
        forged = verified(source_of(APART), APART_FORGED_LOG)
        self.assertFalse(forged["accepted"], "(f x) < (f y) was refuted, as if (f x) and (f y) were one term: %s"
                         % forged["detail"])


# Other signatures: Real-valued and Real arguments, a Bool argument, mixed sorts; each refuted
# by linear arithmetic over its applications alone.
SIGNATURES = {
    "real": "(declare-fun h (Real) Real) (declare-const a Real)"
            "(assert (> (h a) 1.0)) (assert (< (* 2.0 (h a)) 1.0))",
    "Bool argument": "(declare-fun k (Bool Int) Int) (declare-const p Bool) (declare-const x Int)"
                     "(assert (< (k (not p) x) (k p x))) (assert (< (k p x) (k (not p) x)))",
    "mixed": "(declare-fun h (Int) Real) (declare-const a Real) (declare-const x Int)"
             "(assert (> (h x) (+ a 0.5))) (assert (< (h x) a))",
    # only over the integers: nothing lies strictly between 0 and 1
    "integer-valued": "(declare-fun f (Int) Int) (declare-const x Int) (assert (> (f x) 0)) (assert (< (f x) 1))",
}

# Satisfiable: a Real-valued function may take the value 1/2. The log refutes it as it would
# an Int-valued one, where 0 < (h x) < 1 is impossible.
BETWEEN = "(declare-fun h (Int) Real) (declare-const x Int) (assert (> (h x) 0.0)) (assert (< (h x) 1.0))"
BETWEEN_FORGED_LOG = """
(declare-fun x () Int)
(declare-fun h (Int) Real)
(define-const $1 Real (h x))
(define-const $2 Bool (> $1 0.0))
(define-const $3 Bool (< $1 1.0))
(assume $2)
(assume $3)
(declare-fun farkas (Int Bool Int Bool) Proof)
(define-const $4 Proof (farkas 1 $2 1 $3))
(infer (not $2) (not $3) $4)
(infer rup)
"""

# Two functions of one name and one arity. The clause log declares each before its first use and
# writes an application by the name alone, so the normalizer tells them apart by the sort of the
# argument or, for equal parameters, by the sort the log gives the application.
OVERLOADS = {
    # the log uses the Int one again, in (f y), after it declared the Real one
    "argument sort": "(declare-const x Int) (declare-const y Int) (declare-const a Real)"
                     "(declare-fun f (Int) Int) (declare-fun f (Real) Int)"
                     "(assert (> (f x) 7)) (assert (> (f a) 5)) (assert (> (f y) 0)) (assert (< (f y) 1))",
    # 1 and 1.0 are one node of the graph (a rational): the sort is in the log's spelling only
    "numeral argument": "(declare-fun f (Int) Int) (declare-fun f (Real) Int)"
                        "(assert (> (f 1) 7)) (assert (> (f 1.0) 0)) (assert (< (f 1.0) 1))",
    "value sort": "(declare-const x Int) (declare-fun f (Int) Int) (declare-fun f (Int) Real)"
                  "(assert (> ((as f Int) x) 0)) (assert (< ((as f Int) x) 1)) (assert (> ((as f Real) x) 0.5))",
}

# A variable whose name holds the ` ; ` that separates an application from its function's name.
SEPARATOR_NAMES = ["; x", "a ; b"]

# Boolean-valued uninterpreted functions are supported, but Boolean array reads still are not.
REFUSED = {
    "(declare-const A (Array Int Bool)) (assert (select A 0)) (assert (not (select A 0)))": "unsupported sort",
}

# What the soundness theorem says about applications, checked by Lean against Z3Checker.Proof:
# it quantifies over every interpretation of the function symbols; an application's value is a
# function of its symbol and of its arguments' values (so congruence holds in the semantics);
# an integer-valued application is an integer; every function is the value of some
# interpretation. The proof uses no axiom beyond Lean's three.
SEMANTICS = """import Z3Checker.Proof
open Z3Checker

example (c : Cert) (h : (check c).empty = true) (hO : (check c).obligations = #[]) :
    ¬ ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Nat → List (Rat × Bool) → Rat),
      ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true :=
  check_unsat c h hO

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool)
    (φ : Nat → List (Rat × Bool) → Rat) (m n f : Nat) (i : Bool) (xs ys : Array Nat)
    (hm : g[m]? = some (.app f i xs)) (hn : g[n]? = some (.app f i ys))
    (h : xs.toList.map (fun a => if a < m then value g ρ σ β φ a else (0, false)) =
      ys.toList.map (fun a => if a < n then value g ρ σ β φ a else (0, false))) :
    value g ρ σ β φ m = value g ρ σ β φ n := by
  rw [value_app hm, value_app hn, h]

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool)
    (φ : Nat → List (Rat × Bool) → Rat) (n f : Nat) (xs : Array Nat)
    (h : g[n]? = some (.app f true xs)) : ∃ z : Int, (value g ρ σ β φ n).1 = z := by
  rw [value_app h]; exact ⟨_, rfl⟩

example (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (F : List (Rat × Bool) → Rat)
    (n f : Nat) (xs : Array Nat) (h : g[n]? = some (.app f false xs)) :
    (value g ρ σ β (fun _ => F) n).1 =
      F (xs.toList.map fun a => if a < n then value g ρ σ β (fun _ => F) a else (0, false)) := by
  rw [value_app h]; rfl

#print axioms check_sound
#print axioms check_unsat
"""


class CheckerApplicationSemanticsTests(unittest.TestCase):
    """Beyond the pinned inputs: other signatures, refused inputs, and the theorem's statement."""

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if str(lean_proof_checker.CHECKER_DIR) not in sys.path:
            sys.path.insert(0, str(lean_proof_checker.CHECKER_DIR))

    def run_verified(self, declarations_and_assertions, log=None):
        source = declarations_and_assertions + "\n(check-sat)\n"
        return verified(source, clause_log(source) if log is None else log)

    def test_signatures_and_integer_values(self):
        import refcheck
        for name, body in SIGNATURES.items():
            with self.subTest(name):
                result = self.run_verified(body)
                self.assertTrue(result["accepted"], result["detail"])
                self.assertRegex(result["certificate"], r"(?m)^n \d+ f[ir] \d+ [\d ]*; [fhk]$")
                # the reference checker reads the same certificate the same way
                self.assertTrue(refcheck.check(result["certificate"])[0])
        forged = self.run_verified(BETWEEN, BETWEEN_FORGED_LOG)
        self.assertFalse(forged["accepted"], "a Real-valued application was taken for an integer: %s"
                         % forged["detail"])

    def test_overloads_of_one_name_are_two_functions(self):
        import refcheck
        certificates = {}
        for name, body in OVERLOADS.items():
            with self.subTest(name):
                result = self.run_verified(body)
                self.assertTrue(result["accepted"], result["detail"])
                certificate = certificates[name] = result["certificate"]
                self.assertEqual(set(re.findall(r"(?m)^n \d+ f[ir] (\d+) \d+ ; f$", certificate)), {"0", "1"},
                                 "two function numbers for the two functions named f:\n" + certificate)
                self.assertTrue(refcheck.check(certificate)[0])
        certificate = certificates["argument sort"]
        variable = {name: node for node, name in re.findall(r"(?m)^n (\d+) [ir]v (\w)$", certificate)}
        # the function number of the application of f to each argument node
        function = {argument: number for number, argument in
                    re.findall(r"(?m)^n \d+ fi (\d+) (\d+) ; f$", certificate)}
        self.assertEqual(function[variable["x"]], function[variable["y"]],
                         "(f x) and (f y) are applications of one function:\n" + certificate)
        self.assertNotEqual(function[variable["x"]], function[variable["a"]],
                            "f (Int) Int and f (Real) Int are two functions:\n" + certificate)
        self.assertTrue(refcheck.check(certificate)[0])

    def test_reference_checker_reads_variable_names_with_the_separator(self):
        import refcheck
        for name in SEPARATOR_NAMES:
            with self.subTest(name):
                result = self.run_verified("(declare-const |%s| Int) (assert (> |%s| 0)) (assert (< |%s| 1))"
                                           % (name, name, name))
                self.assertTrue(result["accepted"], result["detail"])
                self.assertIn("\nn 1 iv %s\n" % name, result["certificate"])
                self.assertTrue(refcheck.check(result["certificate"])[0])

    def test_checker_rejects_forged_certificates(self):
        """z3check itself, on certificates no normalizer wrote."""
        import refcheck

        def checks(certificate):
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "forged.cert"
                path.write_text(certificate, encoding="utf-8")
                result = subprocess.run([str(lean_proof_checker.Z3CHECK), str(path)], capture_output=True, text=True,
                                        timeout=120)
            accepted = result.returncode == 0 and result.stdout.startswith("empty clause derived")
            self.assertEqual(accepted, refcheck.check(certificate)[0], result.stdout + result.stderr)
            return accepted

        # (f x) < (f TERM), refuted by itself with coefficient 1: right for TERM x, wrong for y
        apart = "z3cert 1\nn 0 iv x\nn 1 iv y\nn 2 fi 0 0 ; f\nn 3 fi 0 %d ; f\nn 4 < 2 %d\nA 4\n" \
                "a 0 0 5\nf 1 -5 ; 1\nr 2 ; 0 1\n"
        self.assertTrue(checks(apart % (0, 2)))
        self.assertFalse(checks(apart % (1, 3)), "(f x) and (f y) were taken for one term")
        self.assertFalse(checks((apart % (0, 2)).replace("n 4 < 2 2", "n 4 < 2 3")),
                         "two nodes for (f x) were identified without a congruence step")
        # 0 < (f x) < 1 is a contradiction for an Int-valued f only
        between = self.run_verified(SIGNATURES["integer-valued"])["certificate"]
        self.assertTrue(checks(between))
        self.assertFalse(checks(re.sub(r"(?m)^(n \d+) fi ", r"\1 fr ", between)),
                         "a Real-valued application was taken for an integer")

    def test_refused_inputs(self):
        for body, reason in REFUSED.items():
            with self.subTest(body):
                result = self.run_verified(body)
                self.assertFalse(result["accepted"], result["detail"])
                self.assertIn(reason, result["detail"])

    def test_soundness_theorem_covers_function_interpretations(self):
        import lean_test_support
        lean_proof_checker.build_z3check("Z3Checker.Proof")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Semantics.lean"
            path.write_text(SEMANTICS, encoding="utf-8")
            result = lean_test_support.run_check_lean(path, timeout=300)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output[-3000:])
        for theorem in ("check_sound", "check_unsat"):
            self.assertIn("'Z3Checker.%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % theorem,
                          " ".join(output.split()))


if __name__ == "__main__":
    unittest.main()
