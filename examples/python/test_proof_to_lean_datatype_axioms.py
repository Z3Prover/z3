############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the datatype solver's lemmas (hint `datatype`) in the Lean
# reconstruction, through the sat.smt clause log.
#
# Datatypes with fields are Lean inductive types (rounds 11 and 14), with
# recognizers, selectors (their field on their own constructor, an
# interpretation default otherwise), and the theorems `exhaust`, `split_k`,
# and `rank_k_j` stating that every value is built by one of the
# constructors, is the constructor applied to its selectors when its
# recognizer holds, and is larger than its fields. Every lemma of Z3's
# datatype solver is an instance of one of these facts, or of the
# constructors' distinctness or a selector's definition:
#   (= a (s (c .. a ..)))                  a selector of a constructor: rfl
#   (= (s x) (s (c (s1 x) .. (sn x))))     the same over selector terms: rfl
#   (not (= c1 (c2 ..)))                   distinct constructors: noConfusion
#   (or (not (is_c x)) (= x (c (s1 x) ..))), (= x (c (s1 x) ..)) for a
#                                          record, (= x c0) for a nullary
#                                          constructor: split_k
#   (or (is_c1 x) (is_c2 x))               exhaust
#   (or (is_c t) (not (= (c ..) t)))       a recognizer of a constructor
#   (not (= x (c .. x ..)))                acyclicity: rank, sizeOf
# Today each goes to grind (_grind_lemma) with _folded_datatype_facts:
# exhaust and every split for every datatype term the lemma reaches,
# recognizers, selectors and ranks for every constructor application. On
# SMT-LIB QF_DT blocksworld bmc_4 its 55 datatype lemmas take 120 to 156
# such facts each (round 15, which derived the euf lemmas). As round 6
# applied the array axioms, each lemma should be the fact it instantiates,
# with no grind and no facts, and Lean must check it.
############################################
import copy
from pathlib import Path
import re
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
from test_proof_to_lean_congruence import _lemma_text
from test_proof_to_lean_datatype import DATATYPE_INPUTS
from test_proof_to_lean_datatype_clash import BLOCKSWORLD
from test_proof_to_lean_datatype_fields import BOOL_FIELD_INPUTS, MIXED_FIELD_INPUTS
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _assert_standard_axioms(test, report):
    """Every theorem the report lists depends on the standard axioms at most (a direct proof may need fewer)."""
    found = re.findall(r"depends on axioms: \[([^\]]*)\]", report)
    test.assertTrue(found or "does not depend on any axioms" in report, report)
    for axioms in found:
        test.assertLessEqual({axiom.strip() for axiom in axioms.split(",")}, _STANDARD_AXIOMS, report)
_PAIR = "(declare-datatypes ((P 0)) (((mk (fst Int) (snd Int)))))\n"

# Unsat inputs whose refutations use datatype lemmas of every shape above.
AXIOM_INPUTS = {
    # Selectors of constructor applications, distinct constructors, a
    # nullary split, a split under a recognizer.
    "recognizers": DATATYPE_INPUTS["recognizers"],
    "selector": DATATYPE_INPUTS["selector"],
    # exhaust.
    "exhaustive": DATATYPE_INPUTS["exhaustive"],
    # Acyclicity, with a selector of a nested constructor.
    "acyclic": DATATYPE_INPUTS["acyclic"],
    # A datatype over another; distinct constructors of the second.
    "list": DATATYPE_INPUTS["list"],
    # A record's split over an enumeration field.
    "record_over_enumeration": DATATYPE_INPUTS["record_over_enumeration"],
    # A Bool field, a list of Bools, Int and Real fields.
    "bool_field_of_a_constructor": BOOL_FIELD_INPUTS["bool_field_of_a_constructor"],
    "list_of_bools": BOOL_FIELD_INPUTS["list_of_bools"],
    "int_and_real_fields": MIXED_FIELD_INPUTS["int_and_real_fields"],
    # A record of two Int fields.
    "pair_fields": _PAIR + "(declare-const p P)\n(declare-const a Int)\n(declare-const b Int)\n"
                           "(assert (= p (mk a b)))\n(assert (not (= (snd p) b)))\n",
}
AXIOM_INPUTS = {name: source + "(check-sat)\n" for name, source in AXIOM_INPUTS.items()}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _datatype_lemmas(source, certificate):
    """The th-lemma nodes of hint datatype."""
    return [index for index, node in enumerate(certificate["nodes"])
            if certificate["declarations"][node["declaration"]]["name"] == "th-lemma"
            and certificate["declarations"][node["declaration"]]["parameters"][:1] == ["datatype"]]


def _with_grind(text, lemmas):
    """The lemmas whose proof calls grind or states the folded datatype facts."""
    return [node for node in lemmas
            if "grind" in _lemma_text(text, node) or "have _dte" in _lemma_text(text, node)]


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDatatypeAxiomsApplied(unittest.TestCase):
    """Every datatype lemma is the fact it instantiates, without grind."""

    def test_documented_inputs_apply_their_datatype_axioms(self):
        certificates = {}
        for name, source in AXIOM_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export(source))
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                lemmas = _datatype_lemmas(source, certificate)
                self.assertTrue(lemmas, "the refutation uses no datatype lemma")
                text = proof_to_lean.reconstruct(source, certificate)
                with_grind = _with_grind(text, lemmas)
                self.assertEqual(with_grind, [], "%d of %d datatype lemmas call grind"
                                 % (len(with_grind), len(lemmas)))
                _, report = lean_test_support.check(self, source, certificate)
                _assert_standard_axioms(self, report)

    def test_blocksworld_datatype_lemmas_apply_their_axioms(self):
        source = BLOCKSWORLD.read_text()
        certificate = _export(source)
        lemmas = _datatype_lemmas(source, certificate)
        self.assertGreater(len(lemmas), 40)
        text = proof_to_lean.reconstruct(source, certificate)
        with_grind = _with_grind(text, lemmas)
        self.assertEqual(len(with_grind), 0, "%d of %d datatype lemmas call grind" % (len(with_grind), len(lemmas)))
        _, report = lean_test_support.check(self, source, certificate, text=text)
        _assert_standard_axioms(self, report)

    def test_a_selector_of_the_wrong_field_is_never_published(self):
        # pair_fields refutes (not (= (snd p) b)) with p = (mk a b), by
        # datatype lemmas such as (= b (snd (mk a b))). A lemma stating the
        # other field, (= a (snd (mk a b))), is false for a != b: the
        # reconstruction must reject it or Lean must.
        source = AXIOM_INPUTS["pair_fields"]
        certificate = _export(source)
        declarations, nodes = certificate["declarations"], certificate["nodes"]
        tampered = None
        for lemma in _datatype_lemmas(source, certificate):
            clause = nodes[lemma]["arguments"][-1]
            if declarations[nodes[clause]["declaration"]]["kind"] != z3.Z3_OP_EQ:
                continue
            left, right = nodes[clause]["arguments"]
            application = nodes[right]
            if declarations[application["declaration"]]["kind"] != z3.Z3_OP_DT_ACCESSOR:
                continue
            constructor = nodes[application["arguments"][0]]
            if declarations[constructor["declaration"]]["kind"] != z3.Z3_OP_DT_CONSTRUCTOR:
                continue
            others = [argument for argument in constructor["arguments"] if argument != left]
            if not others:
                continue
            tampered = copy.deepcopy(certificate)
            tampered["nodes"].append({"declaration": nodes[clause]["declaration"], "arguments": [others[0], right]})
            tampered["nodes"][lemma]["arguments"][-1] = len(tampered["nodes"]) - 1
            break
        self.assertIsNotNone(tampered, "no selector-of-constructor lemma to tamper with")
        try:
            text = proof_to_lean.reconstruct(source, tampered)
        except (proof_to_lean.ReconstructionError, proof_certificate.ProofExportError):
            return
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.lean"
            path.write_text(text)
            result = lean_test_support.run_check_lean(path)
        self.assertNotEqual(result.returncode, 0, "Lean accepted a selector of the wrong field")
        self.assertIn("error", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
