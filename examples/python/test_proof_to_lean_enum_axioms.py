############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the datatype solver's lemmas over enumerations (hint datatype)
# in the Lean reconstruction, through the sat.smt clause log.
#
# An enumeration's constructors are _m.ctors 0 to n-1 of the carrier, and
# the Interpretation states what the theorem assumes of them: enum_distinct,
# and that every constant (enum_cases_k), function application
# (enum_fcases_k), array read (enum_acases_k), and array function read
# (enum_afcases_k) of the sort is one of them; a recognizer is the equality
# with its constructor. Every lemma of Z3's datatype solver over an
# enumeration instantiates one of these: the disjunction of a term's
# possible values (the term's cases field, its disjuncts reordered and
# oriented), a recognizer read as its equality, one value of a
# single-constructor sort. Round 21 proves the datatype lemmas over sorts
# with fields by the fact they instantiate (_datatype_axiom_lemma); over
# enumerations each still goes to grind with enum_distinct and the cases
# fields of every enumeration term it reaches (_enumeration_helpers): 38
# lemmas over the documented inputs of test_proof_to_lean_enum, all of
# them. Each should be the fact it instantiates, without grind.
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
from test_proof_to_lean_congruence import _lemma_text
from test_proof_to_lean_enum import ENUM_ARRAY_INPUTS, ENUM_CONSTANT_INPUTS, ENUM_INPUTS
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"


def _source(value):
    source = value if isinstance(value, str) else next(item for item in value if isinstance(item, str) and "(" in item)
    return source if "(check-sat)" in source else source + "(check-sat)\n"


# Inputs whose refutations use enumeration lemmas of every shape: a
# constant's, a function's, an array read's, an array function's cases,
# recognizers, and a single-constructor sort.
AXIOM_INPUTS = {
    "pigeonhole": _source(ENUM_INPUTS["pigeonhole"]),
    "recognizers": _source(ENUM_INPUTS["recognizers"]),
    "recognizer_split": _source(ENUM_INPUTS["recognizer_split"]),
    "function_into_enumeration": _source(ENUM_INPUTS["function_into_enumeration"]),
    "two_enumerations": _source(ENUM_INPUTS["two_enumerations"]),
    "single_constructor": _source(ENUM_INPUTS["single_constructor"]),
    "read_of_a_constant": _source(ENUM_ARRAY_INPUTS["read_of_a_constant"]),
    "read_of_a_store": _source(ENUM_ARRAY_INPUTS["read_of_a_store"]),
    "function_into_arrays": _source(ENUM_ARRAY_INPUTS["function_into_arrays"]),
    "default_of_constant_arrays": _source(ENUM_CONSTANT_INPUTS["default_of_constant_arrays"]),
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _datatype_lemmas(certificate):
    return [index for index, node in enumerate(certificate["nodes"])
            if certificate["declarations"][node["declaration"]]["name"] == "th-lemma"
            and certificate["declarations"][node["declaration"]]["parameters"][:1] == ["datatype"]]


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestEnumerationAxiomsApplied(unittest.TestCase):
    """Every datatype lemma over an enumeration is the fact it instantiates, without grind."""

    def test_enumeration_lemmas_apply_their_facts(self):
        certificates = {name: (source, _export(source)) for name, source in AXIOM_INPUTS.items()}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                lemmas = _datatype_lemmas(certificate)
                self.assertTrue(lemmas, "the refutation uses no datatype lemma")
                text = proof_to_lean.reconstruct(source, certificate)
                with_grind = [node for node in lemmas if "grind" in _lemma_text(text, node)]
                self.assertEqual(with_grind, [], "%d of %d enumeration lemmas call grind"
                                 % (len(with_grind), len(lemmas)))
                _, report = lean_test_support.check(self, source, certificate)
                # A lemma by its facts may leave the theorem with no axiom at
                # all (read_of_a_constant): no more than the standard ones.
                self.assertTrue(_STANDARD_AXIOMS in report or "does not depend on any axioms" in report, report)


if __name__ == "__main__":
    unittest.main()
