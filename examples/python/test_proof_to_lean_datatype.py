############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for algebraic datatypes with fields (constructors that take
# arguments, recursive and mutually recursive ones included) in the Lean
# reconstruction, through the sat.smt clause log. Enumerations (nullary
# constructors only) are certified (test_proof_to_lean_enum.py); every other
# declare-datatype(s) is rejected by the frontend with "only enumeration
# datatypes (nullary constructors) are supported". The boundary probe
# reports nine SMT-LIB QF_DT inputs of the Barrett jsat family (1 to 6 kB,
# refuted by z3 in 0.02 s, by its rewriter alone: the clause log assumes
# the empty clause) and two blocksworld inputs that way.
#
# A datatype value is a finite constructor term (SMT-LIB's term algebra):
# constructors are injective and pairwise distinct, every value of the sort
# is built by one of its constructors (whose recognizer then holds), a
# selector returns the field of its constructor, and no value is a proper
# subterm of itself. A selector applied to a value of another constructor
# is unspecified in SMT-LIB: the Lean encoding must leave it to the
# interpretation. The clause log's `datatype` hints carry the lemmas of
# Z3's datatype solver over these facts, as they do for enumerations.
#
# The term-algebra facts are part of what the theorem assumes: whatever
# fields of the Interpretation carry them are hypotheses of `unsat`. A set
# of such fields that no interpretation satisfies makes `unsat` hold of any
# assertions at all (round 10 of this loop shipped one: a cases field over
# the shared carrier, refuted by instantiating it at a constructor applied
# to a value of another sort, made 10 of these 18 certificates vacuous).
# So every certificate over a datatype must also prove, in its own text,
# `theorem interpretation_nonempty : Nonempty Interpretation`: Lean then
# checks that its hypotheses have a model, for example the term algebra
# itself (one inductive type per datatype makes the facts theorems rather
# than fields).
############################################
from pathlib import Path
import sys
import unittest

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

_NAT_LIST = ("(declare-datatypes ((Nat 0) (Lst 0)) (((zero) (succ (pred Nat))) "
             "((nil) (cons (head Nat) (tail Lst)))))\n")

# Each input is unsatisfiable by one property of term algebras, refuted by
# Z3's datatype solver (the `datatype` hints) or its rewriter.
DATATYPE_INPUTS = {
    # Constructors are injective.
    "injective": _NAT_LIST + "(declare-const a Nat)\n(declare-const b Nat)\n"
                             "(assert (= (succ a) (succ b)))\n(assert (not (= a b)))\n",
    # Distinct constructors build distinct values.
    "distinct_constructors": _NAT_LIST + "(declare-const a Nat)\n(assert (= (succ a) zero))\n",
    # A value satisfies the recognizer of one constructor only.
    "recognizers": _NAT_LIST + "(declare-const a Nat)\n(assert ((_ is succ) a))\n(assert ((_ is zero) a))\n",
    # A selector returns the field of its constructor.
    "selector": _NAT_LIST + "(declare-const a Nat)\n(declare-const b Nat)\n"
                            "(assert (= a (succ b)))\n(assert (not (= (pred a) b)))\n",
    # Every value is built by one of the constructors.
    "exhaustive": _NAT_LIST + "(declare-const a Nat)\n(assert (not ((_ is succ) a)))\n(assert (not ((_ is zero) a)))\n",
    # No value is a proper subterm of itself.
    "acyclic": _NAT_LIST + "(declare-const a Nat)\n(assert (= a (succ (succ a))))\n",
    # A second datatype whose field is the first.
    "list": _NAT_LIST + "(declare-const l Lst)\n(declare-const n Nat)\n"
                        "(assert (= l (cons n nil)))\n(assert (= (tail l) l))\n",
    # A field of sort Int.
    "int_field": "(declare-datatypes ((Tower 0)) (((empty) (stack (top Int) (rest Tower)))))\n"
                 "(declare-const t Tower)\n(assert (= (top t) 3))\n(assert (= t (stack 4 empty)))\n",
    # A record (one constructor) over an enumeration, as rejected before.
    "record_over_enumeration": "(declare-datatypes ((Color 0)) (((red) (green))))\n"
                               "(declare-datatypes ((P 0)) (((mk (fst Color)))))\n(declare-const p P)\n"
                               "(assert (= (fst p) red))\n(assert (= p (mk green)))\n",
}

# SMT-LIB QF_DT 20172804-Barrett/barrett-jsat (the boundary probe's
# "only enumeration datatypes" rejections), copied unchanged.
BARRETT = sorted((_EXAMPLES / "data").glob("QF_DT_barrett_*.smt2"))


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDatatypesWithFields(unittest.TestCase):
    def check(self, source):
        certificate = proof_certificate.export_clause_log_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        # The model of the hypotheses, in the certificate's own namespace
        # (not private, so that #print axioms reaches it).
        self.assertIn("\ntheorem interpretation_nonempty : Nonempty Interpretation", text)
        _, report = lean_test_support.check(self, source, certificate, text=text,
                                            theorems=("unsat", "interpretation_nonempty"))
        self.assertIn(_STANDARD_AXIOMS, report)
        self.assertIn(".interpretation_nonempty'", report)
        return certificate

    def test_documented_inputs_verify(self):
        for name, source in DATATYPE_INPUTS.items():
            with self.subTest(name=name):
                self.check(source + "(check-sat)\n")

    def test_barrett_inputs_verify(self):
        self.assertEqual(len(BARRETT), 9)
        for path in BARRETT:
            with self.subTest(name=path.name):
                self.check(path.read_text())

    def test_the_legacy_core_rejects_them_explicitly(self):
        # As for enumerations, the legacy proof object's datatype steps are
        # not encoded.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
            proof_certificate.export_certificate(DATATYPE_INPUTS["selector"] + "(check-sat)\n")


if __name__ == "__main__":
    unittest.main()
