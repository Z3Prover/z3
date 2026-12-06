############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for the arithmetic fragment of certificates over datatypes with
# numeric fields, in the Lean reconstruction through the sat.smt clause log.
#
# The frontend labels a certificate with the fragment of its input
# (proof_certificate.parse_assertions): a datatype the input uses brings
# the sorts of its fields, so a list of Int next to a Real variable is
# qf_uflira, a record with a Real field qf_uflra. The reconstruction
# derives the fragment again from the certificate (proof_to_lean's
# _validate_graph, from the sorts of its declarations) and rejects a
# certificate whose label differs: "qf_uflira certificates contain both
# Int and Real arithmetic", or "qf_uf<l>a certificates must contain
# arithmetic". The two rules disagree on datatype fields: when the
# refutation (and what the certificate keeps of the assertions) never
# reads a numeric field, the certificate has fewer numeric sorts than its
# label, and an input Z3 refutes at once is lost. Round 11's random
# datatype inputs (iter-017/scratch/rnd.py, reproduced below) lose 10 of 96
# unsat inputs this way, the main reason left (round 17's review, nit 2).
# The label is part of what the theorem means (the valuation binders), so
# the fix must make the two rules agree, not drop the check: a relabelled
# certificate stays rejected (test_proof_to_lean_uflira.py).
############################################
from pathlib import Path
import random
import sys
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_uf import _z3_available

_STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"

_INT_LIST = "(declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))\n"
_REAL_RECORD = "(declare-datatypes ((Q 0)) (((q (w Real)))))\n"
_MIXED = "(declare-datatypes ((M 0)) (((mix (i Int) (r Real)))))\n"
_PEANO = "(declare-datatypes ((N 0)) (((z) (s (pr N)))))\n"

# Unsat inputs, each rejected today, with the fragment of its label today.
LABEL_INPUTS = {
    # qf_uflira: Int from the list's field, Real from the variable; the
    # refutation is about the list alone.
    "real_bound_next_to_an_int_list": ("qf_uflira", _INT_LIST + "(declare-const l Lst)\n(declare-const r Real)\n"
                                       "(assert (= l nil))\n(assert (not (= l nil)))\n(assert (> r 0.0))\n"),
    # qf_uflira: the refutation is about the Real variable alone.
    "real_refutation_next_to_an_int_list": ("qf_uflira", _INT_LIST + "(declare-const l Lst)\n(declare-const r Real)\n"
                                            "(assert (= l nil))\n(assert (> r 1.0))\n(assert (< r 0.0))\n"),
    # qf_uflira: a record with an Int and a Real field next to a cycle.
    "mixed_record_next_to_a_cycle": ("qf_uflira", _MIXED + _PEANO + "(declare-const p M)\n(declare-const a N)\n"
                                     "(assert (= a (s a)))\n(assert (= p p))\n"),
    # qf_uflra: a record with a Real field next to a cycle.
    "real_record_next_to_a_cycle": ("qf_uflra", _REAL_RECORD + _PEANO + "(declare-const x Q)\n(declare-const a N)\n"
                                    "(assert (= x x))\n(assert (= a (s a)))\n"),
    # qf_uflia: a list of Int in a clause the refutation does not need.
    "int_list_next_to_a_cycle": ("qf_uflia", _INT_LIST + _PEANO + "(declare-const l Lst)\n(declare-const a N)\n"
                                 "(assert (or (= l nil) (= a (s a))))\n(assert (= a (s a)))\n"),
}
# The same shapes that verify today, the controls.
CONTROL_INPUTS = {
    "int_refutation_next_to_a_real_record": ("qf_uflira", _REAL_RECORD + "(declare-const x Q)\n(declare-const n Int)\n"
                                             "(assert (= x (q 1.5)))\n(assert (> n 1))\n(assert (< n 0))\n"),
    "real_record_variables_next_to_a_cycle": ("qf_uflra", _REAL_RECORD + _PEANO + "(declare-const x Q)\n"
                                              "(declare-const y Q)\n(declare-const a N)\n"
                                              "(assert (or (= x y) (= a (s a))))\n(assert (= a (s a)))\n"),
    "mixed_record_without_arithmetic": ("qf_uflira", _MIXED + "(declare-const p M)\n(declare-const q M)\n"
                                        "(declare-const b Bool)\n(assert (= p q))\n(assert (not (= p q)))\n"
                                        "(assert b)\n"),
}

# Round 11's random datatype inputs (iter-011 and iter-017 scratch rnd.py):
# a datatype with an Int field (Lst), one with a Real and a Bool field (Pr),
# recursive and mutually recursive ones, an enumeration, an uninterpreted
# sort, and functions between them.
_RANDOM_DECLARATIONS = """(declare-sort S 0)
(declare-datatypes ((Color 0)) (((red) (green) (blue))))
(declare-datatypes ((Nat 0) (Lst 0) (Tree 0) (Pr 0)) (((zero) (succ (pred Nat)))
 ((nil) (cons (hd Int) (tl Lst)))
 ((leaf (val S)) (node (left Tree) (right Tree) (tag Color)))
 ((mk (fst Nat) (snd Real) (flg Bool)))))
(declare-fun f (Nat) Nat)
(declare-fun g (Tree) S)
(declare-fun h (S) Lst)
"""
_RANDOM_VARIABLES = {"Nat": ["a", "b"], "Lst": ["l", "m"], "Tree": ["t", "u"], "Pr": ["p"], "S": ["s", "r"],
                     "Int": ["i", "j"], "Real": ["x"], "Color": ["c"]}


def _random_term(rng, sort, depth):
    options = list(_RANDOM_VARIABLES[sort])
    if depth > 0:
        d = depth - 1
        if sort == "Nat":
            options += ["zero", "(succ %s)" % _random_term(rng, "Nat", d), "(pred %s)" % _random_term(rng, "Nat", d),
                        "(f %s)" % _random_term(rng, "Nat", d), "(fst %s)" % _random_term(rng, "Pr", d)]
        if sort == "Lst":
            options += ["nil", "(cons %s %s)" % (_random_term(rng, "Int", d), _random_term(rng, "Lst", d)),
                        "(tl %s)" % _random_term(rng, "Lst", d), "(h %s)" % _random_term(rng, "S", d)]
        if sort == "Tree":
            options += ["(leaf %s)" % _random_term(rng, "S", d),
                        "(node %s %s %s)" % (_random_term(rng, "Tree", d), _random_term(rng, "Tree", d),
                                             _random_term(rng, "Color", d)),
                        "(left %s)" % _random_term(rng, "Tree", d)]
        if sort == "Pr":
            options += ["(mk %s %s %s)" % (_random_term(rng, "Nat", d), _random_term(rng, "Real", d),
                                           rng.choice(["true", "false", "q", "(flg %s)" % _random_term(rng, "Pr", d)]))]
        if sort == "S":
            options += ["(val %s)" % _random_term(rng, "Tree", d), "(g %s)" % _random_term(rng, "Tree", d)]
        if sort == "Int":
            options += ["(hd %s)" % _random_term(rng, "Lst", d), "0", "1"]
        if sort == "Real":
            options += ["(snd %s)" % _random_term(rng, "Pr", d)]
        if sort == "Color":
            options += ["red", "green", "(tag %s)" % _random_term(rng, "Tree", d)]
    return rng.choice(options)


def _random_literal(rng):
    sort = rng.choice(["Nat", "Lst", "Tree", "Pr", "S", "Int", "Color"])
    if rng.random() < 0.2 and sort in ("Nat", "Lst", "Tree"):
        recognizers = {"Nat": ["zero", "succ"], "Lst": ["nil", "cons"], "Tree": ["leaf", "node"]}[sort]
        atom = "((_ is %s) %s)" % (rng.choice(recognizers), _random_term(rng, sort, 2))
    else:
        atom = "(= %s %s)" % (_random_term(rng, sort, 2), _random_term(rng, sort, 2))
    if rng.random() < 0.2:
        atom = rng.choice(["(flg %s)" % _random_term(rng, "Pr", 2), "(= q (flg %s))" % _random_term(rng, "Pr", 2)])
    return atom if rng.random() < 0.6 else "(not %s)" % atom


def random_datatype_instance(seed):
    """The random datatype input of the seed (round 11's generator), whatever z3 says of it."""
    rng = random.Random(seed)
    declarations = "".join("(declare-const %s %s)\n" % (variable, sort)
                           for sort, variables in _RANDOM_VARIABLES.items() for variable in variables)
    assertions = []
    for _ in range(rng.randint(3, 7)):
        clause = [_random_literal(rng) for _ in range(rng.randint(1, 2))]
        assertions.append(clause[0] if len(clause) == 1 else "(or %s)" % " ".join(clause))
    return ("(set-logic ALL)\n" + _RANDOM_DECLARATIONS + declarations + "(declare-const q Bool)\n"
            + "".join("(assert %s)\n" % assertion for assertion in assertions) + "(check-sat)\n")


# Unsat seeds among 0 to 500 that are rejected today: "qf_uflira
# certificates contain both Int and Real arithmetic" (56 to 419), "qf_uflira
# certificates must contain arithmetic" (462), "qf_uflra certificates must
# contain arithmetic" (474).
RANDOM_SEEDS = (56, 137, 183, 235, 337, 339, 368, 401, 416, 419, 462, 474)


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


@unittest.skipUnless(_z3_available(), "the z3 executable is required for the clause log")
class TestDatatypeFieldFragments(unittest.TestCase):
    """Certificates over datatypes with numeric fields keep their input's fragment and verify."""

    def verify(self, certificates):
        lean_test_support.prefetch(certificates.values(), theorems=("unsat", "interpretation_nonempty"))
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertIn("\ntheorem interpretation_nonempty : Nonempty Interpretation", text)
                _, report = lean_test_support.check(self, source, certificate,
                                                    theorems=("unsat", "interpretation_nonempty"))
                self.assertIn(_STANDARD_AXIOMS, report)

    def export(self, inputs):
        certificates = {}
        for name, (fragment, source) in inputs.items():
            source += "(check-sat)\n"
            with self.subTest(name=name, stage="export"):
                certificate = _export(source)
                # The label of today's frontend; a fix may label such an
                # input by the sorts its theorem states instead, but the
                # label stays one of the uninterpreted fragments.
                self.assertIn(certificate["fragment"], (fragment, "qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))
                certificates[name] = (source, certificate)
        return certificates

    def test_documented_inputs_verify(self):
        certificates = self.export(LABEL_INPUTS)
        self.verify(certificates)
        self.assertEqual(set(certificates), set(LABEL_INPUTS))

    def test_controls_verify(self):
        self.verify(self.export(CONTROL_INPUTS))

    def test_random_inputs_verify(self):
        certificates = {}
        for seed in RANDOM_SEEDS:
            source = random_datatype_instance(seed)
            with self.subTest(seed=seed, stage="export"):
                solver = z3.Solver()
                solver.from_string(source)
                self.assertEqual(solver.check(), z3.unsat)
                certificates[seed] = (source, _export(source))
        self.verify(certificates)
        self.assertEqual(set(certificates), set(RANDOM_SEEDS))

    def test_relabelled_certificates_stay_rejected(self):
        # The sorts a datatype certificate's label adds to its own are taken
        # from its label only if they are the input's: another label is
        # rejected against the input (proof_to_lean._bind_input).
        for name, fragment in (("real_record_next_to_a_cycle", "qf_uflira"),
                               ("real_record_next_to_a_cycle", "qf_uflia"),
                               ("int_list_next_to_a_cycle", "qf_uflira")):
            source = LABEL_INPUTS[name][1] + "(check-sat)\n"
            certificate = _export(source)
            self.assertNotEqual(certificate["fragment"], fragment)
            certificate["fragment"] = fragment
            with self.subTest(name=name, fragment=fragment):
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "fragment|cannot mix|arithmetic"):
                    proof_to_lean.reconstruct(source, certificate)


if __name__ == "__main__":
    unittest.main()
