############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for datatype fields of sort Bool, and for Int and Real fields in one
# certificate, in the Lean reconstruction through the sat.smt clause log.
#
# Datatypes with fields are Lean inductive types since round 11
# (test_proof_to_lean_datatype.py): a field may be Int, Real, an
# uninterpreted sort, an enumeration, or another datatype. Two kinds of
# input that Z3 refutes at once are still not certified:
#   - a field of sort Bool: the frontend rejects the selector, "datatype
#     fields of sort Bool are not supported: <selector>";
#   - a datatype with an Int and a Real field (or Int and Real fields of
#     equal records) read in one step: the selectors are entered as if
#     their arguments were the step's atoms, so a lemma over (i p) reaches
#     (r p) through (i (mix (i p) (r p))) or through the constructor, and the
#     reconstruction rejects it, "arithmetic step over both Int and Real
#     atoms at node N" (proof_to_lean._lemma_numeric and
#     _reachable_outside_applications, which treat an uninterpreted
#     application, an array read, or an ite's condition as opaque, but
#     not a selector or constructor). Round 11's random datatype inputs lost
#     13 of 97 unsat inputs this way.
# A Bool field is a proposition (as a Bool argument of an uninterpreted
# function is injected by _m.bool): SMT-LIB's term algebra makes
# constructors injective in it like in any other field, and a selector
# returns it. Every certificate must also prove its interpretation_nonempty
# theorem (round 16), with a closed value of each field.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

_FLAGGED = "(declare-datatypes ((B 0)) (((mk (flag Bool) (n Int)))))\n"
_BITS = "(declare-datatypes ((Bits 0)) (((bnil) (bcons (bhd Bool) (btl Bits)))))\n"
_MIXED = "(declare-datatypes ((M 0)) (((mix (i Int) (r Real)))))\n"
_INT_LIST = "(declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))\n"

# Unsat inputs, each rejected today.
BOOL_FIELD_INPUTS = {
    # The selector of a constructor application returns its Bool argument.
    "bool_field_of_a_constructor": _FLAGGED + "(declare-const p B)\n(assert (flag p))\n(assert (= p (mk false 1)))\n",
    # Equal values have equal Bool fields.
    "bool_field_of_equal_values": _FLAGGED + "(declare-const p B)\n(declare-const q B)\n(assert (= p q))\n"
                                             "(assert (flag p))\n(assert (not (flag q)))\n",
    # A Boolean variable as the field.
    "bool_variable_as_a_field": _FLAGGED + "(declare-const p B)\n(declare-const b Bool)\n(assert (= p (mk b 2)))\n"
                                           "(assert (not b))\n(assert (flag p))\n",
    # Constructors are injective in a Bool field.
    "constructors_injective_in_a_bool_field": _FLAGGED + "(declare-const b Bool)\n(declare-const c Bool)\n"
                                                         "(assert (= (mk b 1) (mk c 1)))\n(assert b)\n(assert (not c))\n",
    # A recursive datatype of Bool fields.
    "list_of_bools": _BITS + "(declare-const l Bits)\n(assert (= l (bcons true (bcons false bnil))))\n"
                             "(assert (bhd (btl l)))\n",
}
MIXED_FIELD_INPUTS = {
    # A record with an Int and a Real field.
    "int_and_real_fields": _MIXED + "(declare-const p M)\n(assert (> (i p) 2))\n(assert (< (r p) 1.0))\n"
                                    "(assert (= p (mix 1 0.5)))\n",
    # Equal records have equal Real fields, next to an Int field.
    "real_fields_of_equal_records": _MIXED + "(declare-const p M)\n(declare-const q M)\n(assert (= p q))\n"
                                             "(assert (> (r p) (r q)))\n(assert (> (i p) 0))\n",
    # An Int field and a Real field of a constructor application.
    "fields_of_a_mixed_constructor": _MIXED + "(declare-const p M)\n(declare-const x Real)\n"
                                              "(assert (= p (mix 3 x)))\n(assert (> (i p) 3))\n(assert (> x 0.0))\n",
}
# Mixed inputs that verify today, kept as the controls of the module.
CONTROL_INPUTS = {
    "int_list_next_to_real_record": _INT_LIST + "(declare-datatypes ((Q 0)) (((q (w Real)))))\n(declare-const l Lst)\n"
                                                "(declare-const x Q)\n(assert (= l (cons 3 nil)))\n"
                                                "(assert (= x (q 2.5)))\n(assert (> (+ (to_real (hd l)) (w x)) 6.0))\n",
    "real_field_compared_to_int_field": _MIXED + "(declare-const p M)\n(assert (= p (mix 2 2.5)))\n"
                                                 "(assert (< (r p) (to_real (i p))))\n",
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDatatypeFieldSorts(unittest.TestCase):
    """Bool fields, and Int next to Real fields, certified through the clause log."""

    def check(self, source):
        certificate = _export(source)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("\ntheorem interpretation_nonempty : Nonempty Interpretation", text)
        _, report = lean_test_support.check(self, source, certificate,
                                            theorems=("unsat", "interpretation_nonempty"))
        self.assertIn(_STANDARD_AXIOMS, report)
        self.assertIn(".interpretation_nonempty'", report)

    def verify(self, inputs):
        for name, source in inputs.items():
            with self.subTest(name=name):
                self.check(source + "(check-sat)\n")

    def test_bool_fields_verify(self):
        self.verify(BOOL_FIELD_INPUTS)

    def test_int_and_real_fields_verify(self):
        self.verify(MIXED_FIELD_INPUTS)

    def test_controls_verify(self):
        self.verify(CONTROL_INPUTS)

    def test_the_legacy_core_rejects_them_explicitly(self):
        for name, source in (("bool", BOOL_FIELD_INPUTS["bool_field_of_a_constructor"]),
                             ("mixed", MIXED_FIELD_INPUTS["int_and_real_fields"])):
            with self.subTest(name=name):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
                    proof_certificate.export_certificate(source + "(check-sat)\n")


if __name__ == "__main__":
    unittest.main()
