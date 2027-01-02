"""Lean Proof Checker: one unittest per rules/SLUG/TEST directory from the Bench checkout.

The tests are data: a directory holds the input, input.smt2 (a standalone unsatisfiable SMT-LIB
script written to make Z3 use the rule SLUG), and test.json (the rule, what the input exercises,
and "expect": {route: {class: status}}, the status each class of the rule's steps must reach at
least). This module only runs them: test_SLUG__TEST solves the input, cuts the rule's steps out
of its proof and clause log, checks them on both routes (the scripts, proof_to_lean.py and Lean's
kernel; and for clause-log steps and selected legacy steps the verified checker z3check, built
here by `lake build z3check`), and fails when the input does not make Z3 use its rule, a mutant is
accepted, or a class falls below its expectation. Optional `required_classes` names classes that
must occur even when Lean does not support them. Optional `verified_instances` names conclusions
whose individual verified checks must accept the original and reject the mutant.
Small fixtures can set `sample_all` to check every distinct step instead of the shortest ones.

Run as a module (or by explicit discovery), every test is checked in one campaign; run by id
(`python3 -m unittest lean_proof_checker_tests.TestLeanProofChecker.test_log_euf_cc__unary_congruence`),
only that test's input is checked. CI caps the workers with Z3_LEAN_PROOF_CHECKER_JOBS and writes the
full campaign's per-rule JSON lines to Z3_LEAN_PROOF_CHECKER_RESULTS.
"""

from collections import Counter
import json
import os
import re
import unittest

import z3

import lean_proof_checker

_SPEC_KEYS = {"rule", "description", "expect"}
_OPTIONAL_SPEC_LISTS = {"verified_instances", "required_classes"}
_OPTIONAL_SPEC_KEYS = _OPTIONAL_SPEC_LISTS | {"sample_all"}


def _name(slug, test):
    return "test_%s__%s" % tuple(re.sub(r"[^0-9a-zA-Z]+", "_", part).strip("_") for part in (slug, test))


def _all_tests():
    return [(row, name) for row in lean_proof_checker.ROWS for name in lean_proof_checker.tests(row)]


def _bound_abstractions(steps):
    for step in steps:
        for premise in lean_proof_checker._premises(step):
            if premise.decl().kind() == z3.Z3_OP_PR_BIND:
                yield premise.arg(0)


def _bound_proofs(steps):
    for binder in _bound_abstractions(steps):
        yield binder.body()


def _witness_uses(term, *indices):
    return z3.is_app_of(term, z3.Z3_OP_UNINTERPRETED) and term.num_args() == len(indices) and all(
        z3.is_var(arg) and z3.get_var_index(arg) == index for arg, index in zip(term.children(), indices))


def _bool_binder(steps):
    for body in _bound_proofs(steps["nnf-pos"]):
        if body.decl().kind() == z3.Z3_OP_PR_NNF_POS and lean_proof_checker.classify(body) == "ite over Bool":
            yield [p.decl().kind() for p in lean_proof_checker._premises(body)] == [
                z3.Z3_OP_PR_REFLEXIVITY, z3.Z3_OP_PR_REFLEXIVITY, z3.Z3_OP_PR_SKOLEMIZE, z3.Z3_OP_PR_SKOLEMIZE]


def _mixed_dependencies(steps):
    for body in _bound_proofs(steps["nnf-pos"]):
        if body.decl().kind() == z3.Z3_OP_PR_SKOLEMIZE:
            result = lean_proof_checker._conclusion(body).arg(1)
            yield result.num_args() == 3 and _witness_uses(result.arg(2), 0, 1)


def _negative_filtered_trigger(steps):
    for step in steps["nnf-neg"]:
        left, right = lean_proof_checker._conclusion(step).children()
        if z3.is_not(left) and z3.is_quantifier(q := left.arg(0)) and q.is_exists() \
                and z3.is_quantifier(right) and right.is_forall():
            yield q.num_patterns() == 1 and str(q.pattern(0).arg(0).decl().name()) == "sk_hack" \
                and right.num_patterns() == 0


def _sparse_dependency(steps):
    for step in steps.get("nnf-pos", []):
        if lean_proof_checker.classify(step) != "ite over Bool":
            continue
        positive_condition = lean_proof_checker._premises(step)[0]
        for body in _bound_proofs([positive_condition]):
            for premise in lean_proof_checker._premises(body):
                if premise.decl().kind() == z3.Z3_OP_PR_SKOLEMIZE:
                    result = lean_proof_checker._conclusion(premise).arg(1)
                    yield result.num_args() == 2 and _witness_uses(result.arg(1), 1)


def _positive_transitive_equality(steps):
    for lemma in steps["lemma"]:
        equality = lean_proof_checker._conclusion(lemma)
        if not z3.is_eq(equality):
            continue
        refutation, = lean_proof_checker._premises(lemma)
        if refutation.decl().kind() != z3.Z3_OP_PR_UNIT_RESOLUTION:
            continue
        premises = lean_proof_checker._premises(refutation)
        disequality = z3.Not(equality)
        assumed = any(p.decl().kind() == z3.Z3_OP_PR_HYPOTHESIS
                      and lean_proof_checker._conclusion(p).eq(disequality) for p in premises)
        derived = any(p.decl().kind() in (z3.Z3_OP_PR_TRANSITIVITY, z3.Z3_OP_PR_TRANSITIVITY_STAR)
                      and lean_proof_checker._conclusion(p).eq(equality) for p in premises)
        yield assumed and derived


def _reflexive_binders(steps, *sorts):
    return all(any(binder.body().decl().kind() == z3.Z3_OP_PR_REFLEXIVITY
                   and tuple(binder.var_sort(i).kind() for i in range(binder.num_vars())) == sorts
                   for binder in _bound_abstractions(steps.get(parent, ())))
               for parent in ("quant-intro", "nnf-pos"))


def _array_binder(steps):
    yield _reflexive_binders(steps, z3.Z3_ARRAY_SORT)


def _mixed_sort_binder(steps):
    yield _reflexive_binders(steps, z3.Z3_UNINTERPRETED_SORT, z3.Z3_BOOL_SORT)


def _commutativity_congruence(steps, changed):
    for step in steps.get("trans", ()):
        premises = lean_proof_checker._premises(step)
        if [p.decl().kind() for p in premises] != [z3.Z3_OP_PR_MONOTONICITY, z3.Z3_OP_PR_COMMUTATIVITY]:
            continue
        congruence, swap = premises
        before, aligned = lean_proof_checker._conclusion(congruence).children()
        if before.num_args() != 2 or aligned.num_args() != 2:
            continue
        pairs = tuple(i for i in range(2) if not before.arg(i).eq(aligned.arg(i)))
        yield (pairs == changed and len(lean_proof_checker._premises(congruence)) == len(changed)
               and aligned.eq(lean_proof_checker._conclusion(swap).arg(0)))


def _der_cycle(steps):
    for step in steps.get("der", ()):
        result = lean_proof_checker._conclusion(step).arg(1)
        if z3.is_quantifier(result) and z3.is_or(result.body()):
            yield any(z3.is_not(guard) and z3.is_eq(guard.arg(0)) for guard in result.body().children())


def _der_retry(steps):
    sides = [lean_proof_checker._conclusion(step).children() for step in steps.get("der", ())]
    for i, (_, middle) in enumerate(sides):
        yield any(i != j and middle.eq(source) and not middle.eq(result)
                  for j, (source, result) in enumerate(sides))


def _lp_row_with_derived_bound(steps, rule):
    for step in steps.get("th-lemma arith lp-linear", ()):
        if z3.is_false(lean_proof_checker._conclusion(step)):
            yield sorted(lean_proof_checker.row_of(p) for p in lean_proof_checker._premises(step)) == sorted(
                ["th-lemma arith lp-input", "th-lemma arith lp-input", rule])


def _lp_inputs_from(steps, premise, *antecedents):
    for step in steps.get("th-lemma arith lp-input", ()):
        for proof in lean_proof_checker._premises(step):
            if lean_proof_checker.row_of(proof) == premise:
                yield set(antecedents) <= {
                    lean_proof_checker.row_of(p) for p in lean_proof_checker._premises(proof)
                }


def _term_ite_inputs(steps):
    yield (any(_lp_inputs_from(steps, "hypothesis"))
           and any(_lp_inputs_from(steps, "unit-resolution", "th-lemma arith triangle-eq", "unit-resolution")))


def _monomial_substitute_inputs(steps):
    for step in steps.get("th-lemma arith lp-monomial-substitute", ()):
        yield (sum(lean_proof_checker.row_of(p) == "th-lemma arith lp-input"
                   for p in lean_proof_checker._premises(step)) == 2
               and any(_lp_inputs_from(steps, "hypothesis")))


def _nonconstant_product_equality(steps):
    for step in steps.get("th-lemma arith implied-eq", ()):
        left, right = lean_proof_checker._conclusion(step).children()
        yield ((z3.is_mul(left) or z3.is_mul(right))
               and not (z3.is_int_value(left) or z3.is_int_value(right))
               and len(lean_proof_checker._premises(step)) == 3)


def _trans_star_evidence(steps, first, unit_source=None):
    for step in steps.get("trans*", ()):
        premises = lean_proof_checker._premises(step)
        if [lean_proof_checker.row_of(p) for p in premises] == [first, "asserted"]:
            yield (unit_source is None or
                   [lean_proof_checker.row_of(p) for p in lean_proof_checker._premises(premises[0])]
                   == [unit_source, "asserted"])


def _finite_store_diagonal(steps):
    for step in steps.get("th-lemma array", ()):
        conclusion = lean_proof_checker._conclusion(step)
        if not z3.is_eq(conclusion):
            continue
        left, right = conclusion.children()
        if not (z3.is_select(left) and z3.is_select(right) and z3.is_store(left.arg(0))):
            continue
        store, index = left.children()
        yield (store.arg(0).eq(right.arg(0)) and index.eq(right.arg(1))
               and z3.is_app_of(index, z3.Z3_OP_UNINTERPRETED) and index.num_args() == 1
               and index.arg(0).eq(store.arg(1)) and z3.is_bool(index))


def _true_theory_resolution(steps, theory, false_literals):
    for step in steps.get("unit-resolution", ()):
        clause, *units = lean_proof_checker._premises(step)
        if (lean_proof_checker.row_of(clause) != theory
                or not any(lean_proof_checker.row_of(p) == "true-axiom" for p in units)):
            continue
        body = lean_proof_checker._conclusion(clause)
        if not z3.is_or(body) or sum(z3.is_false(term) for term in body.children()) != false_literals:
            continue
        if theory == "th-lemma arith":
            result = lean_proof_checker._conclusion(step)
            yield z3.is_not(result) and z3.is_ge(result.arg(0)) and z3.is_real(result.arg(0).arg(0))
        else:
            yield len(units) > 1


# These branches share Lean Proof Checker classes with other steps, or are nested below proof-bind and
# not routed to either checker. Check their native shape without using printed witness names.
_BRANCH_CHECKS = {
    "nnf-pos/forall-bool-binder": _bool_binder,
    "nnf-pos/forall-mixed-binders": _mixed_dependencies,
    "nnf-neg/exists-mixed-binders": _negative_filtered_trigger,
    "sk/exists-in-ite-condition": _sparse_dependency,
    "lemma/positive-transitive-equality": _positive_transitive_equality,
    "proof-bind/forall-array-binder": _array_binder,
    "proof-bind/forall-mixed-sort-pattern": _mixed_sort_binder,
    "commutativity/swap-with-one-argument-proof": lambda steps: _commutativity_congruence(steps, (0,)),
    "commutativity/swap-with-second-argument-proof": lambda steps: _commutativity_congruence(steps, (1,)),
    "commutativity/swap-with-two-argument-proofs": lambda steps: _commutativity_congruence(steps, (0, 1)),
    "der/cyclic-definitions": _der_cycle,
    "der/retry-after-duplicate-definition": _der_retry,
    "th-lemma-arith-lp-linear/row-with-integer-tightening":
        lambda steps: _lp_row_with_derived_bound(steps, "th-lemma arith lp-integer-tighten"),
    "th-lemma-arith-lp-linear/row-with-monomial-upper-bound":
        lambda steps: _lp_row_with_derived_bound(steps, "th-lemma arith lp-monomial-interval"),
    "th-lemma-arith-implied-eq/int-unit-factor": _nonconstant_product_equality,
    "th-lemma-arith-lp-input/int-resolved-bound-bridge":
        lambda steps: _lp_inputs_from(steps, "th-lemma arith farkas", "unit-resolution"),
    "th-lemma-arith-lp-input/monomial-substitute-inputs": _monomial_substitute_inputs,
    "th-lemma-arith-lp-input/real-equality-side":
        lambda steps: _lp_inputs_from(steps, "unit-resolution", "th-lemma arith triangle-eq", "asserted"),
    "th-lemma-arith-lp-input/real-propagated-disjunct":
        lambda steps: _lp_inputs_from(steps, "unit-resolution", "th-lemma arith bound"),
    "th-lemma-arith-lp-input/term-ite-hypothesis": _term_ite_inputs,
    "th-lemma-array/store-default-small": _finite_store_diagonal,
    "trans-star/arith-implied-link": lambda steps: _trans_star_evidence(steps, "th-lemma arith implied-eq"),
    "trans-star/asserted-clause-link": lambda steps: _trans_star_evidence(steps, "unit-resolution", "asserted"),
    "trans-star/ite-link": lambda steps: _trans_star_evidence(steps, "unit-resolution", "def-axiom"),
    "true-axiom/bitvector-wide-clause": lambda steps: _true_theory_resolution(steps, "th-lemma bv", 2),
    "true-axiom/real-floor-upper": lambda steps: _true_theory_resolution(steps, "th-lemma arith", 1),
}


class TestLeanProofChecker(unittest.TestCase):
    whole = False   # set by load_tests: the module runs, so check every test in one campaign
    results = {}    # SLUG/TEST: (row result, test result)

    @classmethod
    def setUpClass(cls):
        lean_proof_checker.build_z3check()
        if cls.whole:
            cls._run(None)

    @classmethod
    def _run(cls, selected):
        jobs = int(os.environ.get("Z3_LEAN_PROOF_CHECKER_JOBS", "1"))
        rows, _ = lean_proof_checker.campaign(jobs, selected=selected)
        if selected is None and (output := os.environ.get("Z3_LEAN_PROOF_CHECKER_RESULTS")):
            with open(output, "w", encoding="utf-8") as file:
                file.writelines(json.dumps(row) + "\n" for row in rows)
        for row in rows:
            for test in row["tests"]:
                cls.results["%s/%s" % (row["slug"], test["name"])] = (row, test)

    def check_test(self, slug, name):
        key = "%s/%s" % (slug, name)
        if key not in self.results:
            self._run({key})
        row, test = self.results[key]
        self.assertEqual(test["problems"], [], "%s does not meet its test.json" % key)
        path = lean_proof_checker.TEST_DIR / key
        sample_all = lean_proof_checker.spec(path).get("sample_all")
        check = _BRANCH_CHECKS.get(key)
        if not (check or sample_all):
            return
        source = (path / lean_proof_checker.INPUT).read_text(encoding="utf-8")
        if sample_all and row["group"] == lean_proof_checker.CLAUSE_GROUP:
            entries, _, by_rule, _ = lean_proof_checker._log_steps(source)
            expected = Counter(lean_proof_checker._sexpr_text(entries[index])
                               for _, index in by_rule[row["key"]])
        else:
            _, steps = lean_proof_checker.solve(source)
            if sample_all:
                catalog_row = next(item for item in lean_proof_checker.ROWS if item["key"] == row["key"])
                distinct = {step.sexpr(): lean_proof_checker._conclusion(step).sexpr()
                            for step in lean_proof_checker._legacy_steps(catalog_row, steps)}
                expected = Counter(distinct.values())
        if sample_all:
            self.assertEqual(Counter(item["conclusion"] for item in row["instances"] if item["test"] == name),
                             expected, "%s did not check all its rule steps" % key)
        if check:
            self.assertTrue(any(check(steps)), "%s does not exercise its expected native proof branch" % key)

    def test_every_test_directory_is_complete_and_names_its_rule(self):
        rules = {row["slug"]: row["key"] for row in lean_proof_checker.ROWS}
        wrong = []
        for directory in sorted(lean_proof_checker.TEST_DIR.iterdir()):
            if directory.name not in rules:
                wrong.append("%s: names no rule of catalog.json" % directory.name)
                continue
            for test in sorted(path for path in directory.iterdir() if path.is_dir()):
                where = "%s/%s" % (directory.name, test.name)
                if not (test / lean_proof_checker.INPUT).is_file() or not (test / lean_proof_checker.SPEC).is_file():
                    wrong.append("%s: needs %s and %s" % (where, lean_proof_checker.INPUT, lean_proof_checker.SPEC))
                    continue
                spec = lean_proof_checker.spec(test)
                if set(spec) - _OPTIONAL_SPEC_KEYS != _SPEC_KEYS or spec["rule"] != rules[directory.name]:
                    wrong.append("%s: test.json needs %s, with rule %r and optional %s"
                                 % (where, sorted(_SPEC_KEYS), rules[directory.name], sorted(_OPTIONAL_SPEC_KEYS)))
                if "sample_all" in spec and not isinstance(spec["sample_all"], bool):
                    wrong.append("%s: sample_all must be a boolean" % where)
                for field in sorted(_OPTIONAL_SPEC_LISTS & spec.keys()):
                    values = spec[field]
                    if not isinstance(values, list) or not values or \
                            any(not isinstance(item, str) or not item for item in values):
                        wrong.append("%s: %s must be a nonempty list of strings" % (where, field))
                for route, by_kind in (spec.get("expect") or {}).items():
                    if route not in lean_proof_checker.ROUTES or not isinstance(by_kind, dict) \
                            or set(by_kind.values()) - {"ACCEPT", "PARTIAL"}:
                        wrong.append("%s: expect must map a route of %s to {class: ACCEPT or PARTIAL}"
                                     % (where, list(lean_proof_checker.ROUTES)))
            strays = sorted(path.name for path in directory.iterdir() if not path.is_dir())
            if strays:
                wrong.append("%s: files outside a test directory: %s" % (directory.name, strays))
        self.assertEqual(wrong, [])
        self.assertTrue(_all_tests(), "the Lean Proof Checker fixture directory contains no cases")

    def test_test_names_are_distinct(self):
        names = [_name(row["slug"], name) for row, name in _all_tests()]
        self.assertEqual(len(names), len(set(names)))


def _add_tests():
    for row, name in _all_tests():
        setattr(TestLeanProofChecker, _name(row["slug"], name),
                lambda self, slug=row["slug"], name=name: self.check_test(slug, name))


_add_tests()


def load_tests(loader, standard_tests, pattern):
    """Called when the module or a discovery runs (not for a single test id): check every test
    in one parallel campaign instead of one input at a time."""
    TestLeanProofChecker.whole = True
    return standard_tests


if __name__ == "__main__":
    unittest.main()
