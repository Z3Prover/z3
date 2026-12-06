############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests that every certificate over uninterpreted symbols proves, in its
# own text, that the hypotheses its theorem assumes have a model.
#
# The theorem `unsat` of a certificate with uninterpreted sorts, functions,
# enumerations, arrays, or sorts with a type of their own quantifies over
# one `Interpretation` (proof_to_lean._interpretation_structure). Besides
# types and families, its fields state facts the encoding needs, and those
# facts are hypotheses of `unsat`:
#   nonempty, s<k>_nonempty        the carrier and each index sort inhabited;
#   enum_distinct                   the constructors of the enumerations are
#                                   pairwise distinct;
#   enum_cases_k, enum_fcases_k,    every constant, function application,
#   enum_acases_k, enum_afcases_k   array read, and read of an array
#                                   function's value of an enumeration sort
#                                   is one of its constructors.
# A set of such fields that no structure satisfies makes `unsat` hold of any
# assertions at all. Round 10 of this loop shipped such fields for datatypes,
# and Lean accepted all of its vacuous certificates. Since round 11 a
# certificate with datatypes with fields proves
# `theorem interpretation_nonempty : Nonempty Interpretation` by an explicit
# instance (proof_to_lean._interpretation_witness), so Lean checks that its
# hypotheses are consistent. Every other certificate states its fields
# unchecked. This module requires the same theorem of every certificate that
# declares an Interpretation, on both proof sources, and requires that a
# contradictory field is caught: with one more field
# Not (ctors 0 = ctors 0), which no structure satisfies, the certificate must
# not be accepted. Today Lean accepts it.
############################################
import copy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import UF_INPUTS, _z3_available
import test_proof_to_lean_array as array_tests
import test_proof_to_lean_const_sort as const_sort_tests
import test_proof_to_lean_enum as enum_tests
import test_proof_to_lean_index_sort as index_sort_tests
import test_proof_to_lean_subset as subset_tests
import test_proof_to_lean_uflia as uflia_tests
import test_proof_to_lean_uflira as uflira_tests
import test_proof_to_lean_uflra as uflra_tests

_STANDARD = {"propext", "Classical.choice", "Quot.sound"}
_WITNESS = "\ntheorem interpretation_nonempty : Nonempty Interpretation"


def _source(value):
    source = value if isinstance(value, str) else next(item for item in value if isinstance(item, str) and "(" in item)
    return source if "(check-sat)" in source else source + "(check-sat)\n"


# Inputs of the other modules, chosen to cover every kind of constrained
# field (the comment of each lists the Prop fields of its Interpretation).
CLAUSE_LOG_INPUTS = {
    # No constrained field: the carrier and its families only.
    "uf_congruence": UF_INPUTS["uf_congruence"],
    "uflia": _source(next(iter(uflia_tests.UFLIA_INPUTS.values()))),
    "uflra": _source(next(iter(uflra_tests.UFLRA_INPUTS.values()))),
    "uflira": _source(next(iter(uflira_tests.UFLIRA_INPUTS.values()))),
    # enum_distinct.
    "enumeration_constructor_clash": _source(enum_tests.ENUM_INPUTS["constructor_clash"]),
    # enum_cases (one constructor: no distinctness).
    "enumeration_single_constructor": _source(enum_tests.ENUM_INPUTS["single_constructor"]),
    # enum_distinct, enum_fcases.
    "enumeration_function": _source(enum_tests.ENUM_INPUTS["function_into_enumeration"]),
    # enum_distinct, enum_cases, enum_acases.
    "enumeration_array_store": _source(enum_tests.ENUM_ARRAY_INPUTS["read_of_a_store"]),
    # enum_distinct, enum_afcases, an array injection.
    "enumeration_array_function": _source(enum_tests.ENUM_ARRAY_INPUTS["function_into_arrays"]),
    # enum_distinct, enum_acases over arrays indexed by arrays.
    "enumeration_array_indices": _source(enum_tests.ENUM_ARRAY_INPUTS["array_indices"]),
    # enum_distinct, enum_cases, Real-indexed arrays.
    "enumeration_real_indices": _source(enum_tests.ENUM_CONSTANT_INPUTS["real_indices"]),
    # nonempty (an extensionality witness from the carrier).
    "array_store_commutes": _source(array_tests.ARRAY_INPUTS["store_commutes"]),
    "array_index_extensionality": _source(array_tests.ARRAY_INPUTS["uninterpreted_array_index_extensionality"]),
    # Arrays of Bool and of Real, nested arrays.
    "array_function_into_sets": _source(array_tests.ARRAY_INPUTS["function_into_sets"]),
    "array_real_nested": _source(array_tests.ARRAY_INPUTS["real_nested"]),
    # s0_nonempty, s1_nonempty (two sorts with a type of their own).
    "two_index_sorts": _source(const_sort_tests.CONSTANT_SORT_INPUTS["two_index_sorts"]),
    # s0_nonempty, enum_distinct, enum_cases.
    "constant_array_of_an_enumeration": _source(const_sort_tests.CONSTANT_SORT_INPUTS[
        "constant_array_of_an_enumeration"]),
    # s0_nonempty, enum_distinct, enum_acases.
    "enumeration_next_to_sets": _source(index_sort_tests.INDEX_SORT_INPUTS["enumeration_next_to_sets"]),
    "subset": _source(next(iter(subset_tests.SUBSET_INPUTS.values()))),
}
LEGACY_INPUTS = {"uf_congruence": UF_INPUTS["uf_congruence"]}


def _export(source, legacy=False):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        if legacy:
            return proof_certificate.export_certificate(source)
        return proof_certificate.export_clause_log_certificate(source)


def _axioms(report, theorem):
    start = report.find(".%s'" % theorem)
    assert start >= 0, report
    statement = report[start:].split("'", 2)[1]  # what Lean says of the theorem, up to the next name
    if "does not depend on any axioms" in statement:
        return set()
    listed = statement.split("depends on axioms: [", 1)[1].split("]", 1)[0]
    return {axiom.strip() for axiom in listed.split(",")}


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestInterpretationModels(unittest.TestCase):
    """Every Interpretation a certificate quantifies over has a model that Lean checks."""

    def check(self, source, certificate):
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("\nstructure Interpretation where", text)
        self.assertIn(_WITNESS, text)
        _, report = lean_test_support.check(self, source, certificate,
                                            theorems=("unsat", "interpretation_nonempty"))
        self.assertLessEqual(_axioms(report, "unsat"), _STANDARD, report)
        self.assertLessEqual(_axioms(report, "interpretation_nonempty"), _STANDARD, report)

    def test_clause_log_certificates_prove_their_interpretation_has_a_model(self):
        certificates = {}
        for name, source in CLAUSE_LOG_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export(source))
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                self.check(source, certificate)
        self.assertEqual(set(certificates), set(CLAUSE_LOG_INPUTS))

    def test_legacy_certificates_prove_their_interpretation_has_a_model(self):
        for name, source in LEGACY_INPUTS.items():
            with self.subTest(name=name):
                self.check(source, _export(source, legacy=True))

    def test_a_contradictory_field_is_not_accepted(self):
        # One more enumeration field that no structure satisfies,
        # Not (ctors 0 = ctors 0), next to the reconstructor's own (a field
        # the proof does not use, so only a model of the Interpretation can
        # catch it). Without one, `unsat` holds vacuously and Lean accepts
        # the certificate; with one, the reconstruction must reject the field
        # it has no model of, or Lean the model's proof.
        source = CLAUSE_LOG_INPUTS["enumeration_constructor_clash"]
        certificate = _export(source)
        original = proof_to_lean._enumeration_fields

        def contradictory(*arguments, **keywords):
            fields = original(*arguments, **keywords)
            return type(fields)(list(fields) + [("enum_contradiction", "Not (ctors 0 = ctors 0)")])

        with mock.patch.object(proof_to_lean, "_enumeration_fields", contradictory):
            try:
                text = proof_to_lean.reconstruct(source, copy.deepcopy(certificate))
            except proof_to_lean.ReconstructionError:
                return
        self.assertIn("  enum_contradiction : Not (ctors 0 = ctors 0)", text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "contradictory.lean"
            path.write_text(text)
            result = lean_test_support.run_check_lean(path)
        output = result.stdout + result.stderr
        self.assertNotEqual(result.returncode, 0, "Lean accepted a certificate whose Interpretation has no model")
        self.assertIn("error", output)
        self.assertNotIn("No such file or directory", output)


if __name__ == "__main__":
    unittest.main()
