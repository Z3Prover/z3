############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for integer div and mod by a term (a variable, an application, a
# product) in the Lean reconstruction, through the sat.smt clause log. By a
# nonzero numeral both are certified (test_proof_to_lean_lia.py); by a term
# the frontend rejects them ("integer div is supported only by a nonzero
# constant") although Z3 refutes these inputs at once. Its clause log states
# the arithmetic solver's axioms of the division as arith lemmas over
# (div x y), (mod x y), and Z3's div0 and mod0, the division by zero, which
# SMT-LIB leaves unspecified (some function of the dividend):
#   (= (div x y) (div0 x y)), (or (= y 0) (= (+ (* y (div x y)) (mod x y)) x)),
#   (or (= y 0) (>= (mod x y) 0)), (or (= y 0) (<= (- (mod x y) |y|) -1)),
#   (or (= y 0) (<= (* y (div x y)) x))
# with |y| an ite, and the products to the nonlinear solver. z3test's
# regressions/smt2/nl41.smt2, nl43.smt2, and issue-1683.smt2 are such
# inputs, and so is the boundary probe's QF_NIA
# LCTES/digital-stopwatch.locals.smt2 (six (mod x d) by variables).
# Lean's Int division is total (x / 0 = 0, x % 0 = x), so an encoding by
# Lean's operators alone would prove what SMT-LIB does not: the hand-built
# certificates below refute satisfiable inputs that way, and must never be
# published. Away from a zero divisor SMT-LIB's div and mod are Euclidean,
# as Lean's Int / and % are. A division by a zero numeral in an assertion
# and Z3's rem by a term stay outside (test_proof_certificate.py).
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
import copy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_lia import _hints, _z3_available

_XY = "(declare-const x Int)\n(declare-const y Int)\n"
_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# z3test regressions/smt2/nl41.smt2, nl43.smt2, and issue-1683.smt2,
# verbatim (MIT license, Copyright (c) Microsoft Corporation); each query
# certified here is unsat.
Z3TEST_NL41 = """
; Copyright (c) 2015 Microsoft Corporation
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (not (= y 0))
   (not (= (mod x y) (- x (* (div x y) y))))
   ))
(check-sat)

(reset)

(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (not (= y 0))
   (not (= (mod x y) (- x (* (div x y) y))))
   ))
(check-sat)


"""
Z3TEST_NL43 = """
; Copyright (c) 2015 Microsoft Corporation
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (<= x 0)
   (< 0 y)
   (not 
    (and
     (<= 0 (mod x y))
     (< (mod x y) y)))))
(check-sat)


(reset)

(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (<= x 0)
   (< 0 y)
   (not 
    (and
     (<= 0 (mod x y))
     (< (mod x y) y)))))
(check-sat)

"""
Z3TEST_ISSUE_1683 = """; Copyright (c) 2018 Microsoft Corporation
; GitHub issue

(declare-fun x () Int)
(declare-fun y () Int)

(assert (> x 0))
(assert (> y 0))

; (x * y) / y == x 
(assert (not (= (div (* x y) y) x))) 

(check-sat)

(reset)
(set-option :smt.arith.solver 2)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (> x 0))
(assert (> y 0))
(assert (not (= (/   (* x y) y) x)))
(check-sat)

(reset)
(set-option :smt.arith.solver 6)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (> x 0))
(assert (> y 0))
(assert (not (= (/   (* x y) y) x)))
(check-sat)
"""

# Documented inputs, all unsat: (source, query).
DIVISION_INPUTS = {
    "z3test_nl41_q0": (Z3TEST_NL41, 0),
    "z3test_nl41_q1": (Z3TEST_NL41, 1),
    "z3test_nl43_q0": (Z3TEST_NL43, 0),
    "z3test_nl43_q1": (Z3TEST_NL43, 1),
    "z3test_issue_1683_q0": (Z3TEST_ISSUE_1683, 0),
    # The modulus is in [0, |y|) for every nonzero divisor.
    "mod_is_nonnegative": (_XY + "(assert (not (= y 0)))\n(assert (< (mod x y) 0))\n(check-sat)\n", None),
    "mod_below_a_positive_divisor": (_XY + "(assert (> y 0))\n(assert (>= (mod x y) y))\n(check-sat)\n", None),
    "mod_below_a_negative_divisor": (_XY + "(assert (< y 0))\n(assert (>= (mod x y) (- y)))\n(check-sat)\n",
                                     None),
    # The quotient times the divisor (a product) is at most x, and the two
    # recombine to x.
    "quotient_times_divisor": (_XY + "(assert (> y 0))\n(assert (> (* y (div x y)) x))\n(check-sat)\n", None),
    "quotient_and_modulus_recombine": (_XY + "(assert (not (= y 0)))\n"
                                             "(assert (not (= (+ (* y (div x y)) (mod x y)) x)))\n(check-sat)\n",
                                       None),
    # Division by zero is unspecified but a function of the dividend:
    # Z3's refutation is congruence over (= (div x y) (div0 x y)).
    "division_by_zero_is_a_function": (_XY + "(declare-const z Int)\n(assert (= y 0))\n(assert (= x z))\n"
                                             "(assert (not (= (div x y) (div z y))))\n(check-sat)\n", None),
    "modulus_by_zero_is_a_function": (_XY + "(declare-const z Int)\n(assert (= y 0))\n(assert (= x z))\n"
                                            "(assert (not (= (mod x y) (mod z y))))\n(check-sat)\n", None),
    "division_of_zero": (_XY + "(assert (not (= y 0)))\n(assert (not (= (div 0 y) 0)))\n(check-sat)\n", None),
    # A divisor that is an application of an uninterpreted function.
    "divisor_from_a_function": ("(declare-fun f (Int) Int)\n" + _XY + "(assert (> (f x) 1))\n"
                                "(assert (> (mod y (f x)) (f x)))\n(check-sat)\n", None),
    # A divisor that is a product (formerly test_proof_to_lean_nonlinear.py's
    # REJECTED_INPUTS modulus_by_a_product, satisfiable; made unsat). The
    # refutation uses an nla lemma (m, n >= 0 -> m n >= 0).
    "modulus_by_a_product": ("(declare-const m Int)\n(declare-const n Int)\n(declare-const k Int)\n"
                             "(assert (not (= (* m n) 0)))\n(assert (< (mod k (* m n)) 0))\n(check-sat)\n", None),
}

# Formerly rejected by test_proof_certificate.py's
# test_nonlinear_integer_and_other_inputs_are_rejected (satisfiable): the
# frontend accepts them, in the integer fragments.
FORMERLY_REJECTED = [
    "(declare-const x Int)(declare-const y Int)(assert (> (div x y) 1))",
    "(declare-fun f (Int) Int)(declare-const x Int)(assert (> (mod x (f 2)) 1))",
    "(declare-const x Int)(declare-const y Int)(assert (> (mod x (* y y)) 1))",
    "(declare-const m Int)(declare-const n Int)(declare-const k Int)(assert (> (mod k (* m n)) 1))(assert (< k 0))",
]

# The boundary probe's QF_NIA benchmark (the F* checker's SMT-LIB sample in z3test,
# status unsat): six (mod x d) by variables, rejected by the frontend today.
# z3 refutes it in about 2 s; its clause log has arith, farkas, bound,
# implied-eq, euf, and cc hints, none of the nonlinear solver.
DIGITAL_STOPWATCH = lean_test_support.fstar_checker_sample("QF_NIA", "LCTES", "digital-stopwatch.locals.smt2")


def _check_in_lean(test, source, certificate):
    """Reconstruct and kernel-check a certificate: one hypothesis per assertion, no sorry, and no axiom but
    the standard ones."""
    text, report = lean_test_support.check(test, source, certificate)
    statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
    test.assertEqual(statement.count("    (_h"), len(certificate["assertions"]))
    test.assertNotIn("sorry", text)
    axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", report)
    for found in axioms:
        test.assertLessEqual({axiom.strip() for axiom in found.split(",")}, _STANDARD_AXIOMS, report)
    test.assertTrue(axioms or "does not depend on any axioms" in report, report)
    return text


def _export(source, query=None):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source, query=query)


def _fragment(source):
    try:
        return proof_certificate.parse_assertions(source, z3.Context(), integer=True)[1]
    except proof_certificate.ProofExportError:
        return "qf_lia"


def _declaration(kind, name, domain, sort, parameters=()):
    return {"kind": kind, "name": name, "domain": list(domain), "range": sort, "parameters": list(parameters)}


def _node(declaration, arguments=()):
    return {"declaration": declaration, "arguments": list(arguments)}


def _metadata():
    """The header of a genuine clause-log certificate (format, versions, query) to build on."""
    certificate = proof_certificate.export_clause_log_certificate(
        "(declare-const x Int)\n(assert (> x 0))\n(assert (< x 0))\n(check-sat)\n")
    return {key: value for key, value in certificate.items()
            if key not in ("declarations", "nodes", "assertions", "proof", "rule_counts", "source_smt2", "fragment")}


# Satisfiable inputs: SMT-LIB leaves division by zero unspecified, so
# (div x 0) may be 1, (mod x 0) may differ from x, and the two need not
# recombine to x. Lean's x / 0 = 0 and x % 0 = x refute them.
DIV_BY_ZERO = _XY + "(assert (= y 0))\n(assert (= (div x y) 1))\n(check-sat)\n"
MOD_BY_ZERO = _XY + "(assert (= y 0))\n(assert (not (= (mod x y) x)))\n(check-sat)\n"
# The positive control: unsat, a true arith lemma of the same shape.
MOD_NONNEGATIVE = _XY + "(assert (not (<= y 0)))\n(assert (not (>= (mod x y) 0)))\n(check-sat)\n"


def _two_assertion_refutation(source, declarations, nodes, assertions, clause):
    """A certificate of source refuting its two assertions (nodes) by one arith th-lemma whose clause is the
    or node `clause` of their negations, and a unit resolution."""
    D, N = _declaration, _node
    count = len(declarations)
    declarations = declarations + [
        D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["arith"]),
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof", "Proof", "Proof", "Bool"], "Proof"),
        D(z3.Z3_OP_FALSE, "false", [], "Bool")]
    first = len(nodes)
    nodes = nodes + [N(count + 1, [clause]), N(count, [assertions[0]]), N(count, [assertions[1]]), N(count + 3),
                     N(count + 2, [first, first + 1, first + 2, first + 3])]
    return dict(_metadata(), fragment=_fragment(source), declarations=declarations, nodes=nodes,
                assertions=list(assertions), proof=first + 4, source_smt2=source,
                rule_counts={"asserted": 2, "th-lemma": 1, "unit-resolution": 1})


def div_by_zero_certificate():
    """(or (not (= y 0)) (not (= (div x y) 1))) as an arith lemma: false when (div x 0) is 1."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "Int"), D(U, "y", [], "Int"), D(z3.Z3_OP_ANUM, "0", [], "Int"),
                    D(z3.Z3_OP_ANUM, "1", [], "Int"), D(z3.Z3_OP_IDIV, "div", ["Int", "Int"], "Int"),
                    D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),
                    D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
    nodes = [N(0), N(1), N(2), N(3), N(4, [0, 1]),  # 4: (div x y)
             N(5, [1, 2]), N(5, [4, 3]),  # 5: (= y 0), 6: (= (div x y) 1), the assertions
             N(6, [5]), N(6, [6]), N(7, [7, 8])]  # 9: the clause
    return _two_assertion_refutation(DIV_BY_ZERO, declarations, nodes, (5, 6), 9)


def mod_by_zero_certificate():
    """(or (not (= y 0)) (= (mod x y) x)) as an arith lemma: false when (mod x 0) is not x."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "Int"), D(U, "y", [], "Int"), D(z3.Z3_OP_ANUM, "0", [], "Int"),
                    D(z3.Z3_OP_MOD, "mod", ["Int", "Int"], "Int"), D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"),
                    D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"), D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
    nodes = [N(0), N(1), N(2), N(3, [0, 1]),  # 3: (mod x y)
             N(4, [1, 2]), N(4, [3, 0]), N(5, [5]),  # 4: (= y 0), 6: (not (= (mod x y) x)), the assertions
             N(5, [4]), N(6, [7, 5])]  # 8: the clause
    return _two_assertion_refutation(MOD_BY_ZERO, declarations, nodes, (4, 6), 8)


def mod_nonnegative_certificate():
    """(or (<= y 0) (>= (mod x y) 0)) as an arith lemma: true."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "Int"), D(U, "y", [], "Int"), D(z3.Z3_OP_ANUM, "0", [], "Int"),
                    D(z3.Z3_OP_MOD, "mod", ["Int", "Int"], "Int"), D(z3.Z3_OP_LE, "<=", ["Int", "Int"], "Bool"),
                    D(z3.Z3_OP_GE, ">=", ["Int", "Int"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),
                    D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")]
    nodes = [N(0), N(1), N(2), N(3, [0, 1]),  # 3: (mod x y)
             N(4, [1, 2]), N(5, [3, 2]),  # 4: (<= y 0), 5: (>= (mod x y) 0)
             N(6, [4]), N(6, [5]),  # 6, 7: the assertions
             N(7, [4, 5])]  # 8: the clause
    return _two_assertion_refutation(MOD_NONNEGATIVE, declarations, nodes, (6, 7), 8)


class TestDivisionExport(unittest.TestCase):
    """The frontend, without Lean."""

    def test_division_by_a_term_is_accepted(self):
        for name, (source, query) in DIVISION_INPUTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True, query=query)
                self.assertIn(found, ("qf_lia", "qf_uflia"))
        for source in FORMERLY_REJECTED:
            with self.subTest(source=source):
                _, found = proof_certificate.parse_assertions(source + "(check-sat)", z3.Context(), integer=True)
                self.assertIn(found, ("qf_lia", "qf_uflia"))

    def test_division_by_a_zero_numeral_stays_rejected(self):
        # rem by a term is accepted like div and mod (test_proof_to_lean_rem.py); by zero it is not.
        for source, message in [
                ("(declare-const x Int)(assert (> (div x 0) 1))", "integer div is supported only by a nonzero"),
                ("(declare-const x Int)(assert (> (mod x (- 1 1)) 1))", "integer mod is supported only by a nonzero"),
                ("(declare-const x Int)(assert (> (rem x 0) 1))", "integer rem is supported only by a nonzero")]:
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.parse_assertions(source + "(check-sat)", z3.Context(), integer=True)


class TestDivisionValidation(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_division_axioms_are_arith_lemmas(self):
        for name in ("mod_is_nonnegative", "quotient_times_divisor", "division_by_zero_is_a_function"):
            source, query = DIVISION_INPUTS[name]
            with self.subTest(name=name):
                certificate = _export(source, query)
                self.assertIn(certificate["fragment"], ("qf_lia", "qf_uflia"))
                self.assertIn("arith", _hints(certificate))
                self.assertFalse(_hints(certificate) & {"nla-unsupported", "unsupported", "smt"})

    def test_the_probe_benchmark_digital_stopwatch_exports(self):
        # The boundary probe reports it "unsupported: integer mod is
        # supported only by a nonzero constant" on both proof sources.
        source = DIGITAL_STOPWATCH.read_text()
        certificate = _export(source)
        self.assertEqual(certificate["result"], "unsat")
        self.assertIn(certificate["fragment"], ("qf_lia", "qf_uflia"))
        self.assertFalse(_hints(certificate) & {"nla-unsupported", "unsupported", "smt"})
        mods = {node["arguments"][1] for node in certificate["nodes"]
                if certificate["declarations"][node["declaration"]]["kind"] == z3.Z3_OP_MOD}
        divisors = {certificate["declarations"][certificate["nodes"][index]["declaration"]]["kind"]
                    for index in mods}
        self.assertIn(z3.Z3_OP_UNINTERPRETED, divisors)


def _assert_never_published(test, source, certificate):
    """z3 finds source satisfiable; the reconstruction rejects the certificate explicitly or Lean rejects its
    text, and the command line exits nonzero without a traceback and writes nothing."""
    solver = z3.Solver()
    solver.from_string(source)
    test.assertEqual(solver.check(), z3.sat)
    try:
        text = proof_to_lean.reconstruct(source, copy.deepcopy(certificate))
    except (proof_to_lean.ReconstructionError, proof_certificate.ProofExportError):
        text = None
    if text is not None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "tampered.lean"
            output.write_text(text)
            result = lean_test_support.run_check_lean(output)
        test.assertNotEqual(result.returncode, 0, "Lean accepted a refutation of a satisfiable input")
    with tempfile.TemporaryDirectory() as directory:
        smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
        smt2.write_text(source)
        bundle.write_text(json.dumps(certificate))
        run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                              "-o", str(lean)], capture_output=True, text=True)
        test.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
        test.assertNotIn("Traceback", run.stderr)
        test.assertFalse(lean.exists())


class TestDivisionSoundness(unittest.TestCase):
    """Hand-built certificates: division by zero is SMT-LIB's, unspecified, not Lean's."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_div_by_zero_is_not_zero(self):
        _assert_never_published(self, DIV_BY_ZERO, div_by_zero_certificate())

    def test_mod_by_zero_is_not_the_dividend(self):
        _assert_never_published(self, MOD_BY_ZERO, mod_by_zero_certificate())

    def test_the_same_shape_certifies_a_true_division_lemma(self):
        # Positive control: built the same way, with the true lemma that a
        # modulus by a positive divisor is nonnegative, the certificate
        # verifies; so the two above are rejected for their lemma, not
        # their shape.
        _check_in_lean(self, MOD_NONNEGATIVE, mod_nonnegative_certificate())


class TestDivisionLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_documented_inputs_verify(self):
        certificates = {}
        for name, (source, query) in DIVISION_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export(source, query))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate)
        self.assertEqual(set(certificates), set(DIVISION_INPUTS))


if __name__ == "__main__":
    unittest.main()
