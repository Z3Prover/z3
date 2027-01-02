# Lean Proof Checker: Z3 inference rules checked one step at a time

This report tracks which inference rules of Z3's proofs can be checked in Lean,
one proof step at a time, each rule with unit tests of its own. This report
has one row per proof rule and checks it on two routes:

- **Scripts**: `lean/python/proof_to_lean.py` turns a certificate into a Lean
  proof with tactics, and Lean's kernel checks it. It reads both of Z3's proof
  formats: the legacy proof object of the smt core and the `sat.smt` clause log.
- **Verified checker**: `z3check` (`lean/Z3Checker`) is a checker proved sound
  in Lean and compiled; `lean/checker/z3cert.py` (not trusted) turns clause
  logs and selected legacy proof cut-outs into its certificate. On the legacy
  route it checks propositional `asserted` steps in the `atom over Bool`,
  `or`, `=>`, `and`, `iff`, `ite`, and `xor` classes, as well as `asserted`
  steps in the `atom over Int` and `atom over Real` classes for supported
  arithmetic inputs. It also checks propositional `unit-resolution` steps
  with one or two units, whether they conclude a nonempty clause or `false`.
  The resolution steps, including the closing refutation, are checked by RUP.

## How a rule is tested

The report is organized by inference rule, not by benchmark: a benchmark
certifies only the rules its proof happens to use, so counting benchmarks hides
the rules no benchmark reaches. The rows are a catalog of Z3's inference rules
(`lean/python/data/proof_checker/catalog.json`): every rule kind of the legacy proof
object, a `th-lemma` per theory and hint, and every justification of the
`sat.smt` clause log that Z3's own proof checker knows (`src/sat/smt/*checker*`),
down to its sub-rule: a Tseitin clause per gate, an equality lemma by whether it
uses congruence (`cc`) or congruence up to commutativity (`comm`), an arithmetic
lemma per hint (`farkas`, `bound`, `implied-eq`, `cut`, `nla`), a bit-vector
lemma per hint, and so on.

The tests are data, kept apart from the code that runs them
(`lean/python/lean_proof_checker.py`, `lean/python/test_proof_to_lean_proof_checker.py`). Each
rule has its own unit tests, and each unit test is a directory of its own,
`lean/python/data/proof_checker/rules/SLUG/TEST/`, where `SLUG` is the rule's directory
(for example `log-tseitin-and` or `trans-star`):

- `input.smt2`: a standalone SMT-LIB script, declarations, assertions and
  `(check-sat)`, written for the rule: Z3 answers unsat with a small proof that
  uses it (`python3 lean_proof_checker.py probe input.smt2` lists the rules and
  classes an input makes Z3 use); `z3 input.smt2` runs it;
- `test.json`: the rule, what the input exercises, and what the test expects,
  `"expect": {route: {class: status}}`: the status each class of the rule's
  steps in this input must reach at least on the route `scripts` or
  `verified`, `ACCEPT` or `PARTIAL`.

An input is aimed at one rule; the report counts as shared a test whose input
another rule's test also uses (a few rules always come together, such as
`hypothesis` and `lemma`, or the steps of one quantifier instantiation). A
test fails when its input does not make Z3 use its rule, when a mutant is
accepted, or when a class it expects is missing or below its status. A gap is
pinned by data alone: a new test directory, or a class added with `ACCEPT` to a
`test.json`. A rule without a test is **NO CASE**: a gap of the catalog, listed
below, to be closed by adding a test. Some rules may have no test because Z3's
rewriter removes what would trigger them (an implication or an exclusive or
is rewritten before the search, so its Tseitin gate does not appear).

A Z3 proof is a graph of steps, and every step is an instance of one rule. A
unit test takes the steps of its rule out of its input's proof, each on its own:

- the conclusions of its premises become the assertions of a new SMT input;
- the input also asserts the negation of the step's conclusion;
- the certificate is the step followed by one unit resolution with that
  negation, so Lean checks this step only, not the steps that derived its
  premises.

A `lemma` keeps its whole subproof, because its hypotheses only have a meaning
inside it; the `hypothesis` row is checked through those subproofs. Each unit
test also has a mutant: the same step claiming the negation of its conclusion
(or, for a step that concludes false, missing its last premise), kept only when
Z3 confirms that the mutated claim does not follow. The checker must reject
every mutant.

A step of the clause log is cut out the same way, as a small clause log: the
input asserts the complements of the step's literals, the log assumes them,
keeps the step with its own justification, and ends with the empty clause. A
`tseitin` hint lists clause disjuncts, not premises: its cut-out keeps earlier
live units that refute the omitted disjuncts, and assumes the complements of
the target literals only after the inference. The original and mutant use the
same earlier units. For other theory lemmas, the cut-out also assumes the
literals of the hint that the log leaves out of the clause (they are true
before the search starts). A `rup` step assumes the fewest earlier clauses
from which it still follows by unit propagation; an
input clause (`assume`) keeps the one assertion that implies it, or, where Z3
left out the literals that its units refute and no single assertion implies
what is left, assertions that imply it together, none of which can be left
out, and which have a model (a contradiction among the assertions would
imply any clause). Both routes read the same small input and clause log.

Within a rule, steps are split into classes by their shape. Each test checks
up to two steps per class of its own input by default, so that it stands alone.
Small fixtures can set `sample_all` in `test.json` to check every distinct step
of the aimed rule. The steps
are real output of Z3, not hand-written proofs. A rule is only as well tested
as its tests: one ACCEPT does not mean that every instance of the rule checks.
For legacy classes, the Steps column counts all sampled instances, but
the verified status counts only routed instances. For example, the
`asserted / distinct` class is not limited to the positive binary Int
assertions eligible for this verified route.
For a specific conclusion, `verified_instances` in `test.json` can require
acceptance by `z3check` and rejection of its mutant on the verified route.

## Reproduce

From `lean/python`, with the Python bindings of a Z3 build on `PYTHONPATH`
and the z3 executable on `PATH` or in `Z3_EXE`. `run` and the test suite
build `z3check` before checking:

```text
python3 lean_proof_checker.py run --round "<name>" --note "<what changed>"
python3 lean_proof_checker.py record            # raise test.json expectations to what the run reached
python3 lean_proof_checker.py probe FILE.smt2   # the rules and classes an input makes Z3 use (no Lean)
python3 -m unittest test_proof_to_lean_proof_checker
python3 -m unittest test_proof_to_lean_proof_checker.TestLeanProofChecker.test_log_euf_cc__unary_congruence
```

`run` checks every test, writes `lean/proof_checker/results.json` (generated: the
report's data), appends the round to
`lean/proof_checker/rounds.json`, and regenerates the part of this file between the
`lean-rules` markers, `doc/lean-proof-checker/progress.svg`, and
`doc/lean-proof-checker/progress.html`. `python3 lean_proof_checker.py
report` regenerates them from the checked-in results. `record` writes the
ACCEPT and PARTIAL statuses of the last run into the tests' `test.json`, only
raising them unless `--lower` is given. The test module has one test per test
directory, `test_SLUG__TEST`; run as a module it checks every test in one
parallel campaign, run by id it checks only that test's input.

## Rules

<!-- lean-rules:start -->

Measured 2027-01-02 06:33 UTC on revision `a1be81125` with Z3 5.5.0 and Lean 4.34.0.

[![Z3 proof rules checked in Lean](doc/lean-proof-checker/progress.svg)](https://z3prover.github.io/coz3/lean-proof-checker.html)

Click the figure for the public page, where each rule and each dot leads to its unit tests.

Each rule's unit tests are directories of their own, `lean/python/data/proof_checker/rules/SLUG/TEST/` (an input, `input.smt2`, and what the test expects, `test.json`); within a rule, steps are split into classes by their shape: a rewrite by operator and theory, a theory lemma by arithmetic and size, a congruence by function, and so on. One core per class, clustered by group. The left half of a core is the scripts route, the right half the verified checker (dark gray where it does not apply); the small satellites on each side are the class's unit tests on that route; a dashed circle is a rule no test exercises yet. [`doc/lean-proof-checker/progress.html`](doc/lean-proof-checker/progress.html) is the same figure with hover details: a class's unit tests, their inputs and outcomes on both routes, and the reason a step does not check. GitHub shows HTML files as source and SVG files as plain images, so download the HTML file and open it in a browser. It is self-contained and makes no network requests.

| Status | Scripts | Verified checker |
|---|---:|---:|
| ACCEPT | 23 | 19 |
| PARTIAL | 16 | 3 |
| FAIL | 2 | 0 |
| UNSUPPORTED | 16 | 4 |
| NO CASE | 21 | 10 |
| UNSOUND | 0 | 0 |
| not applicable | 0 | 42 |

Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. **PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the route does not handle the formulas or the rule yet (for example quantifiers, or bit-vectors and constant arrays in the verified checker). **NO CASE**: no test makes Z3 use the rule yet, a gap of the catalog. **UNSOUND**: a mutant was accepted. The verified checker reads clause logs and selected legacy proof steps. Verified statuses count only the instances sent to that route.

Coverage of the catalog: 57 of 78 inference rules have a unit test (519 tests: 483 aimed at their rule, 36 with an input shared by several rules); the scripts accept 23 of the rules, the verified checker 19 of the 36 applicable rules.

Rules without a unit test (add one to `lean/python/data/proof_checker/rules/SLUG/TEST/`): `goal` (`goal`), `iff-true` (`iff-true`), `iff-false` (`iff-false`), `distributivity` (`distributivity`), `intro-def` (`intro-def`), `apply-def` (`apply-def`), `hyper-res` (`hyper-res`), `rewrite*` (`rewrite-star`), `iff~` (`iff-oeq`), `pull-quant` (`pull-quant`), `push-quant` (`push-quant`), `log tseitin =>` (`log-tseitin-implies`), `log tseitin xor` (`log-tseitin-xor`), `log alldiff` (`log-alldiff`), `log bit2ne` (`log-bit2ne`), `log ne2bit` (`log-ne2bit`), `log bv2int` (`log-bv2int`), `log ff-pac` (`log-ff-pac`), `log smt` (`log-smt`), `log res` (`log-res`), `log cnf` (`log-cnf`).

Unit tests that do not meet their `test.json`: none.

### Assertions and lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `asserted` | an assertion of the input | 10/12 | PARTIAL | ACCEPT | 40/42 (mutants rejected 40/40) | 40/40 (mutants rejected 40/40) | bool-iff, bool-ite, bool-or, bool-xor, distinct-pair, exists-forall, implication, int-equality, negated-and, negated-iff, negated-implication, negated-ite, negated-xor, or-against-negated-prefix, positive-and, real-equality |
| `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 0/3 | PARTIAL | N/A | 10/24 (mutants rejected 11/11) | - | binary-clauses, bit-vector-comparator-gates, bit-vector-integer-conversion, congruence-equality-and-disequality, datatype-negative-testers, integer-parity-assumptions, negated-integer-bound, predicate-truth-under-equality, quantifier-and-negated-instance, read-at-equal-index, ternary-clauses, transitive-equality-decision |
| `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 2/3 | PARTIAL | N/A | 8/15 (mutants rejected 9/9) | - | array-extensionality-finite-index, array-read-at-other-index, binary-clauses, datatype-disjoint-constructors, datatype-injective-constructor, datatype-recursive-cycle, integer-tightening-discharge, negated-existential-guard, nonlinear-product-discharge, positive-transitive-equality, real-bounds-force-equality, ternary-clauses |
| `true-axiom` | proves true | 1/1 | ACCEPT | N/A | 5/5 (mutants rejected 5/5) | - | bitvector-wide-clause, boolean-array-read, boolean-array-read-negative, div-pinned, real-floor-upper |
| `goal` | a goal of a tactic | - | NO CASE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Assertions and lemmas</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `asserted` | => | ACCEPT | ACCEPT | 2 | implication, negated-implication |
| `asserted` | and | ACCEPT | ACCEPT | 2 | negated-and, positive-and |
| `asserted` | atom over Bool | ACCEPT | ACCEPT | 20 | bool-iff, bool-ite, bool-or, bool-xor, implication, negated-and, negated-iff, negated-ite, negated-xor, or-against-negated-prefix, positive-and |
| `asserted` | atom over Int | ACCEPT | ACCEPT | 3 | distinct-pair, int-equality |
| `asserted` | atom over Real | ACCEPT | ACCEPT | 2 | real-equality |
| `asserted` | distinct | ACCEPT | ACCEPT | 1 | distinct-pair |
| `asserted` | exists | UNSUPPORTED | N/A | 1 | exists-forall |
| `asserted` | forall | UNSUPPORTED | N/A | 1 | exists-forall |
| `asserted` | iff | ACCEPT | ACCEPT | 2 | bool-iff, negated-iff |
| `asserted` | ite | ACCEPT | ACCEPT | 2 | bool-ite, negated-ite |
| `asserted` | or | ACCEPT | ACCEPT | 4 | bool-or, negated-implication, or-against-negated-prefix |
| `asserted` | xor | ACCEPT | ACCEPT | 2 | bool-xor, negated-xor |
| `hypothesis` | 1 hypothesis | PARTIAL | N/A | 10 | binary-clauses, bit-vector-comparator-gates, congruence-equality-and-disequality, datatype-negative-testers, integer-parity-assumptions, negated-integer-bound, predicate-truth-under-equality, quantifier-and-negated-instance, read-at-equal-index, transitive-equality-decision |
| `hypothesis` | 2 hypotheses | PARTIAL | N/A | 7 | bit-vector-integer-conversion, congruence-equality-and-disequality, datatype-negative-testers, quantifier-and-negated-instance, ternary-clauses |
| `hypothesis` | 3+ hypotheses | PARTIAL | N/A | 7 | bit-vector-comparator-gates, bit-vector-integer-conversion, datatype-negative-testers, ternary-clauses |
| `lemma` | 1 hypothesis | PARTIAL | N/A | 11 | array-extensionality-finite-index, array-read-at-other-index, binary-clauses, datatype-disjoint-constructors, datatype-injective-constructor, datatype-recursive-cycle, integer-tightening-discharge, negated-existential-guard, nonlinear-product-discharge, positive-transitive-equality, real-bounds-force-equality |
| `lemma` | 2 hypotheses | ACCEPT | N/A | 3 | integer-tightening-discharge, ternary-clauses |
| `lemma` | 3+ hypotheses | ACCEPT | N/A | 1 | ternary-clauses |
| `true-axiom` | all | ACCEPT | N/A | 5 | bitvector-wide-clause, boolean-array-read, boolean-array-read-negative, div-pinned, real-floor-upper |

</details>

### Propositional reasoning

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `mp` | from p and p = q (or p => q), q | 4/6 | PARTIAL | N/A | 5/8 (mutants rejected 5/5) | - | bool-implication, elim-unused-forall, predicate-product, quantified-conjunction, scaled-equality, shifted-equality |
| `unit-resolution` | resolves a clause with unit literals | 4/5 | PARTIAL | ACCEPT | 10/11 (mutants rejected 10/10) | 8/8 (mutants rejected 8/8) | bool-iff, clause-chain, implication-to-unit, int-equality, mixed-polarity-propagation, quantified-instances, ternary-clause |
| `and-elim` | a conjunct of a proved conjunction | 0/2 | PARTIAL | N/A | 2/4 (mutants rejected 0/0) | - | forall-conjunct, int-conjunct |
| `not-or-elim` | a negated disjunct of a denied disjunction | 3/5 | PARTIAL | N/A | 8/10 (mutants rejected 8/8) | - | array-equality, bool-disjunct, conjunctive-child, exists-child, forall-child, last-of-four, negated-child, nested-or, real-bound, under-and |
| `def-axiom` | a Tseitin clause of a Boolean connective | 7/7 | ACCEPT | N/A | 8/8 (mutants rejected 8/8) | - | bool-iff, bool-ite, bool-xor, distinct-triple, ite-term-argument, or-of-and |
| `iff-true` | from p, p = true | - | NO CASE | N/A | - | - | - |
| `iff-false` | from not p, p = false | - | NO CASE | N/A | - | - | - |
| `commutativity` | swaps the arguments of a commutative operator | 2/5 | PARTIAL | N/A | 6/13 (mutants rejected 8/8) | - | swap-with-one-argument-proof, swap-with-second-argument-proof, swap-with-two-argument-proofs, swapped-array-equality, swapped-array-extensionality-index, swapped-bitvector-equality, swapped-datatype-equality, swapped-equality, swapped-fp-comparison, swapped-real-equality, swapped-set-intersection, swapped-set-union |
| `distributivity` | distributes one operator over another | - | NO CASE | N/A | - | - | - |
| `intro-def` | introduces a name for a term | - | NO CASE | N/A | - | - | - |
| `apply-def` | replaces a term by its introduced name | - | NO CASE | N/A | - | - | - |
| `hyper-res` | hyper-resolution (Horn clause solving) | - | NO CASE | N/A | - | - | - |

<details>
<summary>30 classes of steps in Propositional reasoning</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `mp` | via elim-unused | UNSUPPORTED | N/A | 1 | elim-unused-forall |
| `mp` | via monotonicity | ACCEPT | N/A | 1 | predicate-product |
| `mp` | via quant-intro | UNSUPPORTED | N/A | 2 | quantified-conjunction |
| `mp` | via rewrite | ACCEPT | N/A | 2 | bool-implication, scaled-equality |
| `mp` | via symm | ACCEPT | N/A | 1 | scaled-equality |
| `mp` | via trans | ACCEPT | N/A | 1 | shifted-equality |
| `unit-resolution` | 1 unit, to a clause | ACCEPT | ACCEPT | 2 | bool-iff, mixed-polarity-propagation |
| `unit-resolution` | 1 unit, to false | ACCEPT | ACCEPT | 2 | implication-to-unit, int-equality |
| `unit-resolution` | 2 units, to a clause | ACCEPT | ACCEPT | 2 | clause-chain, mixed-polarity-propagation |
| `unit-resolution` | 2 units, to false | ACCEPT | ACCEPT | 3 | bool-iff, clause-chain, mixed-polarity-propagation |
| `unit-resolution` | 3 units, to false | PARTIAL | N/A | 2 | quantified-instances, ternary-clause |
| `and-elim` | atom over Int | PARTIAL | N/A | 3 | forall-conjunct, int-conjunct |
| `and-elim` | forall | UNSUPPORTED | N/A | 1 | forall-conjunct |
| `not-or-elim` | and | ACCEPT | N/A | 1 | conjunctive-child |
| `not-or-elim` | atom over Bool | ACCEPT | N/A | 6 | array-equality, bool-disjunct, last-of-four, negated-child, nested-or, under-and |
| `not-or-elim` | atom over Real | ACCEPT | N/A | 1 | real-bound |
| `not-or-elim` | exists | UNSUPPORTED | N/A | 1 | exists-child |
| `not-or-elim` | forall | UNSUPPORTED | N/A | 1 | forall-child |
| `def-axiom` | and gate, negative | ACCEPT | N/A | 1 | distinct-triple |
| `def-axiom` | distinct gate, negative | ACCEPT | N/A | 1 | distinct-triple |
| `def-axiom` | iff gate, negative | ACCEPT | N/A | 1 | bool-iff |
| `def-axiom` | iff gate, positive | ACCEPT | N/A | 1 | bool-xor |
| `def-axiom` | ite gate, negative | ACCEPT | N/A | 2 | bool-ite |
| `def-axiom` | or gate, positive | ACCEPT | N/A | 1 | or-of-and |
| `def-axiom` | other | ACCEPT | N/A | 1 | ite-term-argument |
| `commutativity` | = over Bool | PARTIAL | N/A | 8 | swap-with-one-argument-proof, swap-with-second-argument-proof, swap-with-two-argument-proofs, swapped-array-equality, swapped-bitvector-equality, swapped-datatype-equality, swapped-fp-comparison |
| `commutativity` | = over Int | ACCEPT | N/A | 1 | swapped-equality |
| `commutativity` | = over Real | ACCEPT | N/A | 1 | swapped-real-equality |
| `commutativity` | array-ext | UNSUPPORTED | N/A | 1 | swapped-array-extensionality-index |
| `commutativity` | map | FAIL | N/A | 2 | swapped-set-intersection, swapped-set-union |

</details>

### Equality

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `refl` | t = t | 0/1 | UNSUPPORTED | N/A | 0/19 (mutants rejected 0/0) | - | negative-and, negative-ite-branches, negative-nested-or, or-exists, or-with-term-ite-equality, positive-bool-equality, positive-ite-ground-guard, positive-ite-quantified-guard, positive-nested-and, ternary-or, xor-via-negative-equality |
| `symm` | from s = t, t = s | 2/2 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | int-function-congruence, predicate-congruence |
| `trans` | from s = t and t = u, s = u | 1/2 | PARTIAL | N/A | 3/4 (mutants rejected 4/4) | - | iff-double-negation, nested-plus-zero, unit-times-sum |
| `trans*` | transitivity along a chain of equalities | 3/5 | PARTIAL | N/A | 11/14 (mutants rejected 10/10) | - | arith-implied-link, array-read-argument, asserted-clause-link, bitvector-value-conflict, bool-argument, congruence-link, datatype-link, int-chain, ite-link, nested-value-conflict, real-three-links, uf-fork |
| `monotonicity` | congruence: equal arguments give equal applications | 10/14 | PARTIAL | N/A | 26/33 (mutants rejected 30/30) | - | eq-plus-zero, ge-plus-zero, iff-double-negation, implies-double-negation, int-function-congruence, ite-branch, le-plus-one, nested-plus-zero, nested-quantifiers, or-double-negation, predicate-and, quantified-disjunct, real-function-congruence, select-congruence, sum-unit-product |

<details>
<summary>24 classes of steps in Equality</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `refl` | equivalence | UNSUPPORTED | N/A | 19 | negative-and, negative-ite-branches, negative-nested-or, or-exists, or-with-term-ite-equality, positive-bool-equality, positive-ite-ground-guard, positive-ite-quantified-guard, positive-nested-and, ternary-or, xor-via-negative-equality |
| `symm` | equality over Int | ACCEPT | N/A | 1 | int-function-congruence |
| `symm` | equivalence | ACCEPT | N/A | 1 | predicate-congruence |
| `trans` | equality over Int | PARTIAL | N/A | 2 | nested-plus-zero, unit-times-sum |
| `trans` | equivalence | ACCEPT | N/A | 2 | iff-double-negation |
| `trans*` | equality over Array | ACCEPT | N/A | 1 | array-read-argument |
| `trans*` | equality over Int | PARTIAL | N/A | 5 | arith-implied-link, datatype-link, int-chain, nested-value-conflict |
| `trans*` | equality over Real | ACCEPT | N/A | 1 | real-three-links |
| `trans*` | equality over uninterpreted | PARTIAL | N/A | 6 | asserted-clause-link, bitvector-value-conflict, congruence-link, datatype-link, ite-link, uf-fork |
| `trans*` | equivalence | ACCEPT | N/A | 1 | bool-argument |
| `monotonicity` | + over Int | PARTIAL | N/A | 4 | nested-plus-zero, nested-quantifiers, sum-unit-product |
| `monotonicity` | <= over Int | ACCEPT | N/A | 2 | le-plus-one, nested-quantifiers |
| `monotonicity` | = over Int | ACCEPT | N/A | 1 | eq-plus-zero |
| `monotonicity` | => | ACCEPT | N/A | 1 | implies-double-negation |
| `monotonicity` | >= over Int | ACCEPT | N/A | 2 | ge-plus-zero, nested-quantifiers |
| `monotonicity` | and | ACCEPT | N/A | 1 | predicate-and |
| `monotonicity` | function over Bool | ACCEPT | N/A | 5 | ite-branch, nested-plus-zero, predicate-and, sum-unit-product |
| `monotonicity` | function over Int | ACCEPT | N/A | 2 | int-function-congruence, nested-quantifiers |
| `monotonicity` | function over Real | ACCEPT | N/A | 1 | real-function-congruence |
| `monotonicity` | iff | ACCEPT | N/A | 1 | iff-double-negation |
| `monotonicity` | ite over Int | ACCEPT | N/A | 1 | ite-branch |
| `monotonicity` | not | PARTIAL | N/A | 6 | ge-plus-zero, iff-double-negation, le-plus-one, nested-quantifiers, predicate-and |
| `monotonicity` | or | PARTIAL | N/A | 5 | nested-quantifiers, or-double-negation, quantified-disjunct |
| `monotonicity` | select | UNSUPPORTED | N/A | 1 | select-congruence |

</details>

### Rewriting

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `rewrite` | one rewriter step, by any of the rewriter's 1,145 rewrites | 18/19 | PARTIAL | N/A | 25/26 (mutants rejected 25/25) | - | bool-implication, double-negation, iff-true, int-equation, int-negation, int-product, int-reversed-ge, int-reversed-le, int-strict-bounds, int-sum, nested-and, or-false, quantified-or, real-reversed-ge, real-reversed-le, real-strict-bounds, select-store, xor-self |
| `rewrite*` | several rewriter steps at once | - | NO CASE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Rewriting</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `rewrite` | * over Int | ACCEPT | N/A | 1 | int-product |
| `rewrite` | + over Int | ACCEPT | N/A | 2 | int-equation, int-sum |
| `rewrite` | - over Int | ACCEPT | N/A | 2 | int-negation |
| `rewrite` | < over Int | ACCEPT | N/A | 1 | int-strict-bounds |
| `rewrite` | < over Real | ACCEPT | N/A | 1 | real-strict-bounds |
| `rewrite` | <= over Int | ACCEPT | N/A | 2 | int-reversed-le, int-strict-bounds |
| `rewrite` | <= over Real | ACCEPT | N/A | 2 | real-reversed-le, real-strict-bounds |
| `rewrite` | = over Int | ACCEPT | N/A | 2 | int-equation, select-store |
| `rewrite` | => | ACCEPT | N/A | 1 | bool-implication |
| `rewrite` | > over Int | ACCEPT | N/A | 1 | int-strict-bounds |
| `rewrite` | > over Real | ACCEPT | N/A | 1 | real-strict-bounds |
| `rewrite` | >= over Int | ACCEPT | N/A | 1 | int-reversed-ge |
| `rewrite` | >= over Real | ACCEPT | N/A | 1 | real-reversed-ge |
| `rewrite` | and | ACCEPT | N/A | 1 | nested-and |
| `rewrite` | iff | ACCEPT | N/A | 1 | iff-true |
| `rewrite` | not | ACCEPT | N/A | 2 | double-negation, select-store |
| `rewrite` | or | PARTIAL | N/A | 2 | or-false, quantified-or |
| `rewrite` | select | ACCEPT | N/A | 1 | select-store |
| `rewrite` | xor | ACCEPT | N/A | 1 | xor-self |

</details>

### Theory lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 4/4 | ACCEPT | N/A | 5/5 (mutants rejected 5/5) | - | int-opposite-bounds, int-sum-bounds, real-strict-cycle, real-sum-bounds |
| `th-lemma arith bound` | a bound implied by other bounds | 2/2 | ACCEPT | N/A | 11/11 (mutants rejected 11/11) | - | int-fixed-distinct, int-upper-refutes-lower, real-lower-positive, real-lower-refutes-upper, real-strict-lower-positive, real-strict-lower-refutes-upper, real-strict-upper-positive, real-strict-upper-refutes-lower, real-upper-positive, real-upper-refutes-lower |
| `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 3/3 | ACCEPT | N/A | 3/3 (mutants rejected 3/3) | - | int-bounds-disequal, int-uf-equal, real-uf-equal |
| `th-lemma arith implied-eq` | an equality implied by arithmetic, for congruence | 2/2 | ACCEPT | N/A | 11/11 (mutants rejected 11/11) | - | int-bounds-congruence, int-fix-one-upper, int-fix-registered-upper, int-fix-zero-lower, int-offset-quotient, int-unit-factor, int-zero-factor, real-fix-fraction-lower, real-fix-one-lower, real-fix-zero-upper, real-offset |
| `th-lemma arith` | an arithmetic lemma without a hint | 0/2 | PARTIAL | N/A | 4/11 (mutants rejected 4/4) | - | floor-lower, floor-upper, int-div-bound, real-div-nonzero, rem-negative-divisor, rem-nonnegative-divisor, symbolic-div-product-bound, symbolic-mod-lower, symbolic-mod-negative-upper, symbolic-mod-positive-upper |
| `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 2/2 | ACCEPT | N/A | 32/32 (mutants rejected 32/32) | - | division-axiom-inputs, int-resolved-bound-bridge, int-split-inputs, int-sum-bounds, int-tightening-inputs, mixed-coercion, monomial-interval-inputs, monomial-substitute-inputs, real-equality-side, real-propagated-disjunct, real-sum-bounds, term-ite-hypothesis |
| `th-lemma arith lp-linear` | a linear combination of the LP solver's explanation | 2/3 | PARTIAL | N/A | 14/16 (mutants rejected 14/14) | - | affine-monomial-bound, euf-equality-in-row, four-bound-row, fractional-row-weight, int-sum-bounds, integer-row-parity, mixed-int-real-row, monomial-interval-premise, opposite-row-coefficients, proportional-row-bounds, row-with-integer-tightening, row-with-monomial-upper-bound, strict-weighted-real |
| `th-lemma array` | an array axiom: read over write, extensionality | 0/3 | UNSUPPORTED | N/A | 0/17 (mutants rejected 9/9) | - | as-array-select, const-default, const-select, extensionality-pair, extensionality-witness, lambda-congruence, map-default, map-select-binary, store-default-infinite, store-default-singleton, store-default-small, store-default-unknown, store-read, store-read-other-coordinate, store-read-other-numeral, store-read-other-symbolic, store-read-pair |

<details>
<summary>21 classes of steps in Theory lemmas</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `th-lemma arith farkas` | Bool, empty | ACCEPT | N/A | 1 | real-sum-bounds |
| `th-lemma arith farkas` | Int, binary | ACCEPT | N/A | 1 | int-opposite-bounds |
| `th-lemma arith farkas` | Int, unit | ACCEPT | N/A | 2 | int-sum-bounds |
| `th-lemma arith farkas` | Real, binary | ACCEPT | N/A | 1 | real-strict-cycle |
| `th-lemma arith bound` | Int, unit | ACCEPT | N/A | 3 | int-fixed-distinct, int-upper-refutes-lower |
| `th-lemma arith bound` | Real, unit | ACCEPT | N/A | 8 | real-lower-positive, real-lower-refutes-upper, real-strict-lower-positive, real-strict-lower-refutes-upper, real-strict-upper-positive, real-strict-upper-refutes-lower, real-upper-positive, real-upper-refutes-lower |
| `th-lemma arith triangle-eq` | Int, binary | ACCEPT | N/A | 1 | int-uf-equal |
| `th-lemma arith triangle-eq` | Int, ternary | ACCEPT | N/A | 1 | int-bounds-disequal |
| `th-lemma arith triangle-eq` | Real, binary | ACCEPT | N/A | 1 | real-uf-equal |
| `th-lemma arith implied-eq` | Int, unit | ACCEPT | N/A | 7 | int-bounds-congruence, int-fix-one-upper, int-fix-registered-upper, int-fix-zero-lower, int-offset-quotient, int-unit-factor, int-zero-factor |
| `th-lemma arith implied-eq` | Real, unit | ACCEPT | N/A | 4 | real-fix-fraction-lower, real-fix-one-lower, real-fix-zero-upper, real-offset |
| `th-lemma arith` | Int, binary | PARTIAL | N/A | 8 | int-div-bound, rem-negative-divisor, rem-nonnegative-divisor, symbolic-div-product-bound, symbolic-mod-lower, symbolic-mod-negative-upper, symbolic-mod-positive-upper |
| `th-lemma arith` | Real, binary | PARTIAL | N/A | 3 | floor-lower, floor-upper, real-div-nonzero |
| `th-lemma arith lp-input` | Int, unit | ACCEPT | N/A | 18 | division-axiom-inputs, int-resolved-bound-bridge, int-split-inputs, int-sum-bounds, int-tightening-inputs, mixed-coercion, term-ite-hypothesis |
| `th-lemma arith lp-input` | Real, unit | ACCEPT | N/A | 14 | mixed-coercion, monomial-interval-inputs, monomial-substitute-inputs, real-equality-side, real-propagated-disjunct, real-sum-bounds |
| `th-lemma arith lp-linear` | Bool, empty | PARTIAL | N/A | 13 | affine-monomial-bound, euf-equality-in-row, four-bound-row, fractional-row-weight, int-sum-bounds, integer-row-parity, mixed-int-real-row, monomial-interval-premise, opposite-row-coefficients, proportional-row-bounds, row-with-integer-tightening, row-with-monomial-upper-bound, strict-weighted-real |
| `th-lemma arith lp-linear` | Int, unit | ACCEPT | N/A | 2 | integer-row-parity |
| `th-lemma arith lp-linear` | Real, unit | ACCEPT | N/A | 1 | affine-monomial-bound |
| `th-lemma array` | Bool, binary | UNSUPPORTED | N/A | 1 | lambda-congruence |
| `th-lemma array` | Int, binary | UNSUPPORTED | N/A | 4 | extensionality-pair, extensionality-witness, store-read-other-coordinate, store-read-other-symbolic |
| `th-lemma array` | Int, unit | UNSUPPORTED | N/A | 12 | as-array-select, const-default, const-select, map-default, map-select-binary, store-default-infinite, store-default-singleton, store-default-small, store-default-unknown, store-read, store-read-other-numeral, store-read-pair |

</details>

### Quantifiers

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `nnf-pos` | negation normal form of a formula | 0/4 | UNSUPPORTED | N/A | 0/18 (mutants rejected 0/0) | - | drop-negative-label, forall-after-outer-witness, forall-binds-dependent-witness, forall-bool-binder, forall-explicit-pattern, forall-filtered-pattern, forall-instance, forall-mixed-binders, forall-with-inner-universal, iff-quantified-operands, ite-quantified-condition |
| `nnf-neg` | negation normal form of a negated formula | 0/8 | UNSUPPORTED | N/A | 0/24 (mutants rejected 0/0) | - | binary-and, binary-or-in-ite, double-negation-in-iff, drop-positive-label, exists-binds-dependent-witness, exists-explicit-pattern, exists-mixed-binders, flip-negative-label, iff-quantified-operands, ite-quantified-branch, negated-exists, ternary-and, ternary-or-with-ground-child |
| `sk` | Skolemization: an existential becomes a fresh function | 0/4 | UNSUPPORTED | N/A | 0/13 (mutants rejected 0/0) | - | exists-bool-witness, exists-conjunct, exists-in-boolean-equality, exists-in-ite-condition, exists-mixed-witnesses, exists-patterned, forall-leaves-negative-exists, forall-two-counterexamples, negated-forall, successive-negative-witnesses, successive-positive-witnesses |
| `mp~` | modus ponens over equisatisfiability (~) | 0/4 | UNSUPPORTED | N/A | 0/4 (mutants rejected 0/0) | - | exists-conjunct, exists-nested-forall, forall-instance, quantified-disjunct |
| `iff~` | an equivalence is an equisatisfiability | - | NO CASE | N/A | - | - | - |
| `quant-intro` | rewrites under a binder | 0/2 | UNSUPPORTED | N/A | 0/17 (mutants rejected 0/0) | - | exists-double-negation, exists-real-inequalities, forall-array-read-over-write, forall-bv-mask, forall-explicit-pattern-rewrite, forall-instance, forall-mixed-sort-ite, forall-multi-pattern, forall-nested-exists, forall-no-pattern-removal, negated-forall-constant-body |
| `proof-bind` | a proof abstracted over bound variables | 0/1 | UNSUPPORTED | N/A | 0/20 (mutants rejected 0/0) | - | exists-transitive-rewrite, forall-arithmetic-congruence, forall-array-binder, forall-boolean-ite-rewrite, forall-dependent-skolem-disjunct, forall-implication-rewrite, forall-instance, forall-mixed-sort-pattern, forall-nested-trigger, lambda-body-congruence, negative-exists-disjunction |
| `quant-inst` | if a formula holds for every x, it holds for one chosen value of x | 0/3 | UNSUPPORTED | N/A | 0/11 (mutants rejected 0/0) | - | boolean-binder, drop-false-disjunct, existential-array-witness, flatten-instance, forall-instance, forall-two-variables, multi-pattern, negative-existential, nested-function-equality, rewrite-ground-product, three-mixed-binders |
| `pull-quant` | pulls a quantifier out of a connective | - | NO CASE | N/A | - | - | - |
| `push-quant` | pushes a quantifier into a conjunction | - | NO CASE | N/A | - | - | - |
| `elim-unused` | drops unused bound variables | 0/5 | UNSUPPORTED | N/A | 0/11 (mutants rejected 0/0) | - | bool-body, bool-body-two-variables, der-drops-all-binders, der-retains-live-binder, exists-body-rewrites-to-false, exists-der-boolean-guard, exists-under-bool-argument, exists-vacuous-bool, forall-drop-outer-binder, forall-pull-then-drop-middle, negated-exists-drop-inner-binder |
| `der` | destructive equality resolution | 0/3 | UNSUPPORTED | N/A | 0/14 (mutants rejected 0/0) | - | cyclic-definitions, dependent-definition-chain, equality-guard, exists-conjunctive-equality, exists-negative-bool-guard, exists-positive-bool-guard, exists-unit-equality, forall-iff-guard, forall-negative-bool-guard, forall-positive-bool-guard, forall-unit-disequality, retain-live-binder, retry-after-duplicate-definition |

<details>
<summary>34 classes of steps in Quantifiers</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `nnf-pos` | forall | UNSUPPORTED | N/A | 15 | forall-after-outer-witness, forall-binds-dependent-witness, forall-bool-binder, forall-explicit-pattern, forall-filtered-pattern, forall-instance, forall-mixed-binders, forall-with-inner-universal, iff-quantified-operands, ite-quantified-condition |
| `nnf-pos` | iff | UNSUPPORTED | N/A | 1 | iff-quantified-operands |
| `nnf-pos` | ite over Bool | UNSUPPORTED | N/A | 1 | ite-quantified-condition |
| `nnf-pos` | lblneg | UNSUPPORTED | N/A | 1 | drop-negative-label |
| `nnf-neg` | and | UNSUPPORTED | N/A | 3 | binary-and, ternary-and, ternary-or-with-ground-child |
| `nnf-neg` | exists | UNSUPPORTED | N/A | 12 | binary-or-in-ite, double-negation-in-iff, drop-positive-label, exists-binds-dependent-witness, exists-explicit-pattern, exists-mixed-binders, flip-negative-label, negated-exists, ternary-and, ternary-or-with-ground-child |
| `nnf-neg` | iff | UNSUPPORTED | N/A | 1 | iff-quantified-operands |
| `nnf-neg` | ite over Bool | UNSUPPORTED | N/A | 2 | binary-or-in-ite, ite-quantified-branch |
| `nnf-neg` | lblneg | UNSUPPORTED | N/A | 1 | flip-negative-label |
| `nnf-neg` | lblpos | UNSUPPORTED | N/A | 1 | drop-positive-label |
| `nnf-neg` | not | UNSUPPORTED | N/A | 1 | double-negation-in-iff |
| `nnf-neg` | or | UNSUPPORTED | N/A | 3 | binary-or-in-ite, double-negation-in-iff, ternary-or-with-ground-child |
| `sk` | exists, 1 variable | UNSUPPORTED | N/A | 6 | exists-bool-witness, exists-conjunct, exists-in-boolean-equality, exists-patterned, successive-positive-witnesses |
| `sk` | exists, 2 variables | UNSUPPORTED | N/A | 1 | exists-mixed-witnesses |
| `sk` | forall, 1 variable | UNSUPPORTED | N/A | 4 | forall-leaves-negative-exists, negated-forall, successive-negative-witnesses |
| `sk` | forall, 2 variables | UNSUPPORTED | N/A | 2 | exists-in-ite-condition, forall-two-counterexamples |
| `mp~` | via monotonicity | UNSUPPORTED | N/A | 1 | quantified-disjunct |
| `mp~` | via nnf-pos | UNSUPPORTED | N/A | 1 | forall-instance |
| `mp~` | via sk | UNSUPPORTED | N/A | 1 | exists-conjunct |
| `mp~` | via trans | UNSUPPORTED | N/A | 1 | exists-nested-forall |
| `quant-intro` | exists | UNSUPPORTED | N/A | 2 | exists-double-negation, exists-real-inequalities |
| `quant-intro` | forall | UNSUPPORTED | N/A | 15 | exists-double-negation, forall-array-read-over-write, forall-bv-mask, forall-explicit-pattern-rewrite, forall-instance, forall-mixed-sort-ite, forall-multi-pattern, forall-nested-exists, forall-no-pattern-removal, negated-forall-constant-body |
| `proof-bind` | all | UNSUPPORTED | N/A | 20 | exists-transitive-rewrite, forall-arithmetic-congruence, forall-array-binder, forall-boolean-ite-rewrite, forall-dependent-skolem-disjunct, forall-implication-rewrite, forall-instance, forall-mixed-sort-pattern, forall-nested-trigger, lambda-body-congruence, negative-exists-disjunction |
| `quant-inst` | forall, 1 variable | UNSUPPORTED | N/A | 8 | boolean-binder, drop-false-disjunct, existential-array-witness, flatten-instance, forall-instance, negative-existential, nested-function-equality, rewrite-ground-product |
| `quant-inst` | forall, 2 variables | UNSUPPORTED | N/A | 2 | forall-two-variables, multi-pattern |
| `quant-inst` | forall, 3 variables | UNSUPPORTED | N/A | 1 | three-mixed-binders |
| `elim-unused` | exists, 1 variable | UNSUPPORTED | N/A | 2 | exists-body-rewrites-to-false, exists-vacuous-bool |
| `elim-unused` | exists, 2 variables | UNSUPPORTED | N/A | 3 | exists-der-boolean-guard, exists-under-bool-argument, negated-exists-drop-inner-binder |
| `elim-unused` | forall, 1 variable | UNSUPPORTED | N/A | 1 | bool-body |
| `elim-unused` | forall, 2 variables | UNSUPPORTED | N/A | 4 | bool-body-two-variables, der-drops-all-binders, der-retains-live-binder, forall-drop-outer-binder |
| `elim-unused` | forall, 3 variables | UNSUPPORTED | N/A | 1 | forall-pull-then-drop-middle |
| `der` | exists, 1 variable | UNSUPPORTED | N/A | 4 | exists-conjunctive-equality, exists-negative-bool-guard, exists-positive-bool-guard, exists-unit-equality |
| `der` | forall, 1 variable | UNSUPPORTED | N/A | 5 | equality-guard, forall-iff-guard, forall-negative-bool-guard, forall-positive-bool-guard, forall-unit-disequality |
| `der` | forall, 2 variables | UNSUPPORTED | N/A | 5 | cyclic-definitions, dependent-definition-chain, retain-live-binder, retry-after-duplicate-definition |

</details>

### Clause log (sat.smt)

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `log assume` | an input clause, implied by an assertion | 11/11 | ACCEPT | ACCEPT | 36/36 (mutants rejected 36/36) | 36/36 (mutants rejected 36/36) | application-unit-resolved-disjunct, argument-spelled-two-ways, bool-or, double-negated-ite-branch, int-application, int-or, negated-ite-argument, or-of-and, read-at-unwritten-index, read-at-written-index, real-application, real-or, respelled-argument, respelled-real-argument, unit-resolved-disjunct |
| `log rup` | a clause that follows by unit propagation from earlier clauses | 5/5 | ACCEPT | ACCEPT | 12/12 (mutants rejected 12/12) | 12/12 (mutants rejected 12/12) | application-cases, bool-cases, int-cases, int-cube, real-cases |
| `log tseitin and` | a Tseitin clause of a conjunction | 3/3 | ACCEPT | ACCEPT | 31/31 (mutants rejected 31/31) | 31/31 (mutants rejected 31/31) | boolean-ite-branch, disjunctive-child, iff-operand, mixed-sort-operands, negated-gate, negative-child, paired-congruence, term-ite-condition, three-way-reverse, under-predicate |
| `log tseitin or` | a Tseitin clause of a disjunction | 5/5 | ACCEPT | ACCEPT | 29/29 (mutants rejected 29/29) | 29/29 (mutants rejected 29/29) | all-operands-false-first, array-index, boolean-ite-then, conjunct, constructor-field, iff-operand, negated-gate, negative-child, operand-unit-first, term-ite-selector, under-predicate |
| `log tseitin not` | a Tseitin clause of a negation used as a term | 3/3 | ACCEPT | ACCEPT | 21/21 (mutants rejected 21/21) | 21/21 (mutants rejected 21/21) | array-index, array-store-value, constructor-field, false-predicate-operand, integer-bound, negated-conjunction, negated-disjunction, negated-ite, operand-unit-first, uf-disequality, under-predicate |
| `log tseitin =>` | a Tseitin clause of an implication | - | NO CASE | NO CASE | - | - | - |
| `log tseitin xor` | a Tseitin clause of an exclusive or | - | NO CASE | NO CASE | - | - | - |
| `log tseitin iff` | a Tseitin clause of an equivalence (= over Bool) | 2/2 | ACCEPT | ACCEPT | 40/40 (mutants rejected 40/40) | 40/40 (mutants rejected 40/40) | boolean-ite-else, chained-equality, conjunct, implication-antecedent, negated-equivalence, nested-equivalence, predicate-operand, term-ite-condition, under-disjunction, unequal-predicate-argument |
| `log tseitin ite` | a Tseitin clause of a Boolean if-then-else | 3/3 | ACCEPT | ACCEPT | 41/41 (mutants rejected 41/41) | 41/41 (mutants rejected 41/41) | both-branches-false, both-branches-true, else-false, else-true, iff-operand, nested-condition, nested-else, term-selector, then-false, under-predicate, units-first |
| `log tseitin ite-term` | a Tseitin clause of a term if-then-else: (= (ite c a b) t) | 1/2 | PARTIAL | PARTIAL | 17/21 (mutants rejected 19/19) | 17/21 (mutants rejected 19/19) | array-index, array-receiver, bitvector-extract, datatype-selector, equality-selector, guard-unit-first, ite-equals-constant, negated-guard, nested-then, real-affine-bound, uf-argument |
| `log farkas` | a linear arithmetic lemma with Farkas coefficients | 9/9 | ACCEPT | ACCEPT | 16/16 (mutants rejected 16/16) | 16/16 (mutants rejected 16/16) | int-bound-split, int-division, int-equal-opposite-bounds, int-excluded-bound, int-pairwise-sum, int-uf-bound-split, real-bound-split, real-equal-opposite-bounds, real-excluded-bound, real-uf-bound-split |
| `log bound` | a bound implied by other bounds | 4/4 | ACCEPT | ACCEPT | 22/22 (mutants rejected 22/22) | 22/22 (mutants rejected 22/22) | equality-row-refutes-lower, int-difference-refutes-upper, int-implies-upper, int-nonunit-pivot, mixed-row-real-target, real-implies-lower, real-open-lower-refutes-upper, real-open-upper-refutes-lower, real-three-summand-bound, sum-with-disjunctive-bounds |
| `log implied-eq` | an equality implied by arithmetic | 2/2 | ACCEPT | ACCEPT | 4/4 (mutants rejected 4/4) | 4/4 (mutants rejected 4/4) | antisymmetric-bounds, uf-antisymmetric-bounds |
| `log cut` | an integer cut | 4/4 | ACCEPT | ACCEPT | 8/8 (mutants rejected 5/5) | 8/8 (mutants rejected 5/5) | doubled-difference-cycle, equality-and-loose-bounds, even-term-equals-odd-application, multiple-of-three, odd-equals-even, odd-even-sum, sum-of-equalities, sum-of-strict-bounds |
| `log nla` | a nonlinear arithmetic lemma | 0/2 | FAIL | ACCEPT | 0/6 (mutants rejected 6/6) | 6/6 (mutants rejected 6/6) | application-factor, prime-product, square-seven |
| `log arith` | an arithmetic lemma without a named hint | 1/1 | ACCEPT | ACCEPT | 4/4 (mutants rejected 4/4) | 4/4 (mutants rejected 4/4) | mod-above-divisor, negative-divisor |
| `log euf` | an equality lemma by transitivity, without congruence | 1/1 | ACCEPT | ACCEPT | 6/6 (mutants rejected 5/5) | 6/6 (mutants rejected 5/5) | array-equality-chain, division-equality, equality-without-integer-root, int-transitive-chain |
| `log euf cc` | an equality lemma that uses congruence (cc) | 2/2 | ACCEPT | ACCEPT | 15/15 (mutants rejected 15/15) | 15/15 (mutants rejected 15/15) | argument-chain, binary-congruence, boolean-arguments, equality-atoms, equality-atoms-over-int, equality-atoms-without-premise, nested-congruence, select-equal-arrays, select-index, sort-congruence, sort-ite-branches |
| `log euf comm` | an equality lemma that uses congruence up to commutativity (comm) | 2/2 | ACCEPT | ACCEPT | 4/4 (mutants rejected 4/4) | 4/4 (mutants rejected 4/4) | equality-argument, equality-argument-beside-a-premise, swapped-equalities |
| `log alldiff` | a lemma of distinct: two of its arguments are equal | - | NO CASE | NO CASE | - | - | - |
| `log array` | an array axiom: read over write, extensionality | 1/4 | PARTIAL | ACCEPT | 5/9 (mutants rejected 9/9) | 9/9 (mutants rejected 9/9) | extensionality-after-write, extensionality-over-a-sort, select-at-either-index, select-of-stored-array |
| `log datatype` | a datatype axiom: constructors, accessors, acyclicity | 0/2 | UNSUPPORTED | UNSUPPORTED | 0/5 (mutants rejected 0/0) | 0/5 (mutants rejected 0/0) | cyclic-list, tester-and-constructor |
| `log inst` | an instance of a universal formula | 0/2 | FAIL | UNSUPPORTED | 0/11 (mutants rejected 2/2) | 0/11 (mutants rejected 2/2) | array-binding, boolean-witness, equality-trigger, mbqi-false-instance, mbqi-then-ematch, mixed-binders, negative-exists, nested-uf-equality, one-instance, real-bound |
| `log bv` | a bit-vector lemma without a named hint | 0/4 | UNSUPPORTED | PARTIAL | 0/21 (mutants rejected 20/20) | 2/21 (mutants rejected 20/20) | addition-carry-output, complement-bit-alias, int-to-bv-parity, one-bit-slices, signed-order, three-summand-parity, unsigned-multiply-overflow, unsigned-order, unsigned-remainder-bound, unsigned-vector-to-int |
| `log bit2eq` | equal bits give equal bit-vectors | 0/1 | UNSUPPORTED | PARTIAL | 0/22 (mutants rejected 0/0) | 4/22 (mutants rejected 0/0) | addition-carry-bit, bitwise-equal-pair, complement-polarity, concat-shared-literals, direct-disequality, disjunctive-output-bits, fixed-and-slice-premises, multi-bit-slice-premises, sign-extension-repeated-literals, symbolic-shift-output-bits, xor-output-bits |
| `log bit2ne` | a differing bit gives different bit-vectors | - | NO CASE | NO CASE | - | - | - |
| `log eq2bit` | equal bit-vectors have equal bits | 0/2 | UNSUPPORTED | UNSUPPORTED | 0/16 (mutants rejected 0/0) | 0/16 (mutants rejected 0/0) | and-output-bit, complemented-operand, increment-carry, negated-summand, or-output-bit, overlapping-slices, read-over-write, repeated-sign-bit, shifted-bit-index, xor-output-bit |
| `log ne2bit` | different bit-vectors differ in a bit | - | NO CASE | NO CASE | - | - | - |
| `log bv2int` | the integer value of a bit-vector | - | NO CASE | NO CASE | - | - | - |
| `log fpa` | a floating-point lemma | 0/3 | UNSUPPORTED | UNSUPPORTED | 0/27 (mutants rejected 1/1) | 0/27 (mutants rejected 1/1) | core-equality-non-nan, from-ieee-bits, infinity-numeral, predicate-under-application, rounding-mode-range, symmetric-eq, to-ieee-bits, to-real-zero, to-signed-bv-negative, to-unsigned-bv-zero |
| `log ff-pac` | a finite-field lemma | - | NO CASE | NO CASE | - | - | - |
| `log smt` | a lemma justified by Z3's smt core | - | NO CASE | NO CASE | - | - | - |
| `log res` | a resolution step | - | NO CASE | NO CASE | - | - | - |
| `log cnf` | a clause of the input's CNF conversion | - | NO CASE | NO CASE | - | - | - |

<details>
<summary>79 classes of steps in Clause log (sat.smt)</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `log assume` | Bool, binary | ACCEPT | ACCEPT | 3 | bool-or, unit-resolved-disjunct |
| `log assume` | Bool, binary, with applications | ACCEPT | ACCEPT | 2 | application-unit-resolved-disjunct |
| `log assume` | Bool, unit | ACCEPT | ACCEPT | 6 | bool-or, or-of-and, unit-resolved-disjunct |
| `log assume` | Bool, unit, with applications | ACCEPT | ACCEPT | 3 | application-unit-resolved-disjunct, negated-ite-argument |
| `log assume` | Int, binary | ACCEPT | ACCEPT | 1 | int-or |
| `log assume` | Int, unit | ACCEPT | ACCEPT | 3 | int-or, respelled-argument |
| `log assume` | Int, unit, with applications | ACCEPT | ACCEPT | 11 | argument-spelled-two-ways, double-negated-ite-branch, int-application, read-at-unwritten-index, read-at-written-index, respelled-argument |
| `log assume` | Real, binary | ACCEPT | ACCEPT | 1 | real-or |
| `log assume` | Real, binary, with applications | ACCEPT | ACCEPT | 1 | respelled-real-argument |
| `log assume` | Real, unit | ACCEPT | ACCEPT | 2 | real-or |
| `log assume` | Real, unit, with applications | ACCEPT | ACCEPT | 3 | real-application, respelled-real-argument |
| `log rup` | Bool, unit | ACCEPT | ACCEPT | 2 | bool-cases |
| `log rup` | Int, binary | ACCEPT | ACCEPT | 2 | int-cube |
| `log rup` | Int, unit | ACCEPT | ACCEPT | 4 | int-cases, int-cube |
| `log rup` | Int, unit, with applications | ACCEPT | ACCEPT | 2 | application-cases |
| `log rup` | Real, unit | ACCEPT | ACCEPT | 2 | real-cases |
| `log tseitin and` | negative, binary | ACCEPT | ACCEPT | 20 | boolean-ite-branch, disjunctive-child, iff-operand, mixed-sort-operands, negated-gate, negative-child, paired-congruence, term-ite-condition, three-way-reverse, under-predicate |
| `log tseitin and` | positive, ternary | ACCEPT | ACCEPT | 9 | boolean-ite-branch, disjunctive-child, iff-operand, negated-gate, negative-child, paired-congruence, term-ite-condition, under-predicate |
| `log tseitin and` | positive, wide | ACCEPT | ACCEPT | 2 | mixed-sort-operands, three-way-reverse |
| `log tseitin or` | negative, ternary | ACCEPT | ACCEPT | 7 | array-index, boolean-ite-then, conjunct, negated-gate, negative-child, term-ite-selector, under-predicate |
| `log tseitin or` | negative, unit | ACCEPT | ACCEPT | 1 | all-operands-false-first |
| `log tseitin or` | negative, wide | ACCEPT | ACCEPT | 2 | constructor-field, iff-operand |
| `log tseitin or` | positive, binary | ACCEPT | ACCEPT | 18 | array-index, boolean-ite-then, conjunct, constructor-field, iff-operand, negated-gate, negative-child, term-ite-selector, under-predicate |
| `log tseitin or` | positive, unit | ACCEPT | ACCEPT | 1 | operand-unit-first |
| `log tseitin not` | negative, binary | ACCEPT | ACCEPT | 10 | array-index, array-store-value, constructor-field, false-predicate-operand, integer-bound, negated-conjunction, negated-disjunction, negated-ite, uf-disequality, under-predicate |
| `log tseitin not` | negative, unit | ACCEPT | ACCEPT | 1 | operand-unit-first |
| `log tseitin not` | positive, binary | ACCEPT | ACCEPT | 10 | array-index, array-store-value, constructor-field, false-predicate-operand, integer-bound, negated-conjunction, negated-disjunction, negated-ite, uf-disequality, under-predicate |
| `log tseitin iff` | negative, ternary | ACCEPT | ACCEPT | 20 | boolean-ite-else, chained-equality, conjunct, implication-antecedent, negated-equivalence, nested-equivalence, predicate-operand, term-ite-condition, under-disjunction, unequal-predicate-argument |
| `log tseitin iff` | positive, ternary | ACCEPT | ACCEPT | 20 | boolean-ite-else, chained-equality, conjunct, implication-antecedent, negated-equivalence, nested-equivalence, predicate-operand, term-ite-condition, under-disjunction, unequal-predicate-argument |
| `log tseitin ite` | negative, ternary | ACCEPT | ACCEPT | 20 | both-branches-false, both-branches-true, else-false, else-true, iff-operand, nested-condition, nested-else, term-selector, then-false, under-predicate |
| `log tseitin ite` | negative, unit | ACCEPT | ACCEPT | 1 | units-first |
| `log tseitin ite` | positive, ternary | ACCEPT | ACCEPT | 20 | both-branches-false, both-branches-true, else-false, else-true, iff-operand, nested-condition, nested-else, term-selector, then-false, under-predicate |
| `log tseitin ite-term` | positive, binary | PARTIAL | PARTIAL | 20 | array-index, array-receiver, bitvector-extract, datatype-selector, equality-selector, ite-equals-constant, negated-guard, nested-then, real-affine-bound, uf-argument |
| `log tseitin ite-term` | positive, unit | ACCEPT | ACCEPT | 1 | guard-unit-first |
| `log farkas` | Int, binary | ACCEPT | ACCEPT | 2 | int-bound-split |
| `log farkas` | Int, binary, with applications | ACCEPT | ACCEPT | 2 | int-uf-bound-split |
| `log farkas` | Int, ternary | ACCEPT | ACCEPT | 1 | int-equal-opposite-bounds |
| `log farkas` | Int, unit | ACCEPT | ACCEPT | 3 | int-bound-split, int-excluded-bound, int-uf-bound-split |
| `log farkas` | Int, wide | ACCEPT | ACCEPT | 2 | int-division, int-pairwise-sum |
| `log farkas` | Real, binary | ACCEPT | ACCEPT | 1 | real-bound-split |
| `log farkas` | Real, binary, with applications | ACCEPT | ACCEPT | 1 | real-uf-bound-split |
| `log farkas` | Real, ternary | ACCEPT | ACCEPT | 1 | real-equal-opposite-bounds |
| `log farkas` | Real, unit | ACCEPT | ACCEPT | 3 | real-bound-split, real-excluded-bound, real-uf-bound-split |
| `log bound` | Int, binary | ACCEPT | ACCEPT | 2 | sum-with-disjunctive-bounds |
| `log bound` | Int, ternary | ACCEPT | ACCEPT | 2 | equality-row-refutes-lower |
| `log bound` | Int, unit | ACCEPT | ACCEPT | 8 | int-difference-refutes-upper, int-implies-upper, int-nonunit-pivot, sum-with-disjunctive-bounds |
| `log bound` | Real, unit | ACCEPT | ACCEPT | 10 | mixed-row-real-target, real-implies-lower, real-open-lower-refutes-upper, real-open-upper-refutes-lower, real-three-summand-bound |
| `log implied-eq` | Int, binary | ACCEPT | ACCEPT | 2 | antisymmetric-bounds |
| `log implied-eq` | Int, binary, with applications | ACCEPT | ACCEPT | 2 | uf-antisymmetric-bounds |
| `log cut` | Int, binary | ACCEPT | ACCEPT | 3 | multiple-of-three, odd-equals-even, odd-even-sum |
| `log cut` | Int, ternary | ACCEPT | ACCEPT | 1 | doubled-difference-cycle |
| `log cut` | Int, wide | ACCEPT | ACCEPT | 3 | equality-and-loose-bounds, sum-of-equalities, sum-of-strict-bounds |
| `log cut` | Int, wide, with applications | ACCEPT | ACCEPT | 1 | even-term-equals-odd-application |
| `log nla` | Int, binary | FAIL | ACCEPT | 4 | prime-product, square-seven |
| `log nla` | Int, binary, with applications | FAIL | ACCEPT | 2 | application-factor |
| `log arith` | Int, unit | ACCEPT | ACCEPT | 4 | mod-above-divisor, negative-divisor |
| `log euf` | equalities | ACCEPT | ACCEPT | 6 | array-equality-chain, division-equality, equality-without-integer-root, int-transitive-chain |
| `log euf cc` | equalities | ACCEPT | ACCEPT | 5 | equality-atoms, select-equal-arrays, select-index, sort-ite-branches |
| `log euf cc` | with applications | ACCEPT | ACCEPT | 10 | argument-chain, binary-congruence, boolean-arguments, equality-atoms-over-int, equality-atoms-without-premise, nested-congruence, sort-congruence |
| `log euf comm` | equalities | ACCEPT | ACCEPT | 2 | swapped-equalities |
| `log euf comm` | with applications | ACCEPT | ACCEPT | 2 | equality-argument, equality-argument-beside-a-premise |
| `log array` | Bool, binary | UNSUPPORTED | ACCEPT | 1 | extensionality-over-a-sort |
| `log array` | Bool, unit | PARTIAL | ACCEPT | 3 | extensionality-after-write, extensionality-over-a-sort |
| `log array` | Int, binary | PARTIAL | ACCEPT | 2 | extensionality-after-write, select-at-either-index |
| `log array` | Int, unit | ACCEPT | ACCEPT | 3 | extensionality-after-write, select-at-either-index, select-of-stored-array |
| `log datatype` | Bool, binary | UNSUPPORTED | UNSUPPORTED | 1 | tester-and-constructor |
| `log datatype` | Bool, unit | UNSUPPORTED | UNSUPPORTED | 4 | cyclic-list, tester-and-constructor |
| `log inst` | Bool, unit, with applications | FAIL | UNSUPPORTED | 2 | equality-trigger, mbqi-then-ematch |
| `log inst` | Bool, wide | UNSUPPORTED | UNSUPPORTED | 9 | array-binding, boolean-witness, mbqi-false-instance, mbqi-then-ematch, mixed-binders, negative-exists, nested-uf-equality, one-instance, real-bound |
| `log bv` | Bool, binary | UNSUPPORTED | UNSUPPORTED | 12 | addition-carry-output, complement-bit-alias, signed-order, unsigned-multiply-overflow, unsigned-order, unsigned-remainder-bound |
| `log bv` | Bool, ternary | UNSUPPORTED | PARTIAL | 4 | addition-carry-output, one-bit-slices |
| `log bv` | Bool, unit | UNSUPPORTED | UNSUPPORTED | 3 | three-summand-parity, unsigned-remainder-bound, unsigned-vector-to-int |
| `log bv` | Int, unit | UNSUPPORTED | UNSUPPORTED | 2 | int-to-bv-parity |
| `log bit2eq` | Bool, wide | UNSUPPORTED | PARTIAL | 22 | addition-carry-bit, bitwise-equal-pair, complement-polarity, concat-shared-literals, direct-disequality, disjunctive-output-bits, fixed-and-slice-premises, multi-bit-slice-premises, sign-extension-repeated-literals, symbolic-shift-output-bits, xor-output-bits |
| `log eq2bit` | Bool, ternary | UNSUPPORTED | UNSUPPORTED | 15 | and-output-bit, complemented-operand, increment-carry, negated-summand, or-output-bit, overlapping-slices, repeated-sign-bit, shifted-bit-index, xor-output-bit |
| `log eq2bit` | Int, ternary | UNSUPPORTED | UNSUPPORTED | 1 | read-over-write |
| `log fpa` | Bool, binary | UNSUPPORTED | UNSUPPORTED | 2 | predicate-under-application |
| `log fpa` | Bool, unit | UNSUPPORTED | UNSUPPORTED | 20 | core-equality-non-nan, from-ieee-bits, infinity-numeral, predicate-under-application, rounding-mode-range, symmetric-eq, to-ieee-bits, to-real-zero, to-signed-bv-negative, to-unsigned-bv-zero |
| `log fpa` | Bool, unit, with applications | UNSUPPORTED | UNSUPPORTED | 5 | to-ieee-bits, to-real-zero, to-signed-bv-negative, to-unsigned-bv-zero |

</details>

<details>
<summary>519 unit tests</summary>

One row per test directory `SLUG/TEST`. Scripts and verified checker: classes of the rule's steps in the test's input that reach ACCEPT, of those observed. `test.json`: the classes it expects, and whether the test meets them.

| Test | Rule | What it exercises | Input | Scripts | Verified checker | `test.json` |
|---|---|---|---|---|---|---|
| `asserted/bool-iff` | `asserted` | a Boolean equivalence asserted with one side true and the other false | shared with 2 | 2/2 | 2/2 | 4 classes, meets |
| `asserted/bool-ite` | `asserted` | a Boolean ite asserted with both branches false | shared with 1 | 2/2 | 2/2 | 4 classes, meets |
| `asserted/bool-or` | `asserted` | a binary disjunction asserted with both disjuncts false | shared with 1 | 2/2 | 2/2 | 4 classes, meets |
| `asserted/bool-xor` | `asserted` | an exclusive or asserted with both sides true | shared with 1 | 2/2 | 2/2 | 4 classes, meets |
| `asserted/distinct-pair` | `asserted` | a distinct of two Int constants asserted with their equality | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/exists-forall` | `asserted` | an existential witness contradicting a universal negation | aimed | 0/2 | - | meets |
| `asserted/implication` | `asserted` | an implication asserted with its premise and the negated conclusion | shared with 2 | 2/2 | 2/2 | 4 classes, meets |
| `asserted/int-equality` | `asserted` | an equality and its negation over Int | shared with 1 | 1/1 | 1/1 | 2 classes, meets |
| `asserted/negated-and` | `asserted` | a negated conjunction refuted by both conjuncts | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/negated-iff` | `asserted` | a negated Boolean equivalence refuted by both sides being true | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/negated-implication` | `asserted` | a negated implication refuted by its equivalent positive disjunction | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/negated-ite` | `asserted` | a negated Boolean conditional refuted by both branches being true | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/negated-xor` | `asserted` | a negated exclusive or refuted by opposite truth values | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/or-against-negated-prefix` | `asserted` | a ternary disjunction refuted by a negated binary prefix and a negative Boolean unit | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/positive-and` | `asserted` | a conjunction refuted by the negation of one conjunct | aimed | 2/2 | 2/2 | 4 classes, meets |
| `asserted/real-equality` | `asserted` | an equality and its negation over Real | aimed | 1/1 | 1/1 | 2 classes, meets |
| `hypothesis/binary-clauses` | `hypothesis` | all four binary clauses over two atoms | shared with 1 | 1/1 | - | 1 classes, meets |
| `hypothesis/bit-vector-comparator-gates` | `hypothesis` | Assume internal bit-blasted comparator gates alongside an unsigned comparison literal. | aimed | 0/2 | - | meets |
| `hypothesis/bit-vector-integer-conversion` | `hypothesis` | Assume arithmetic bounds on integer-valued bit weights after unsigned bit-vector conversion. | aimed | 0/2 | - | meets |
| `hypothesis/congruence-equality-and-disequality` | `hypothesis` | A unary congruence conflict assumes the argument equality and the application disequality together. | aimed | 2/2 | - | 2 classes, meets |
| `hypothesis/datatype-negative-testers` | `hypothesis` | Assume negative constructor recognizers in a datatype exhaustiveness proof, with a constructor equality also learned. | aimed | 0/3 | - | meets |
| `hypothesis/integer-parity-assumptions` | `hypothesis` | Assume an odd-value equality in a conflict whose integer arithmetic evidence tightens an even linear form. | aimed | 1/1 | - | 1 classes, meets |
| `hypothesis/negated-integer-bound` | `hypothesis` | An integer difference-cycle conflict assumes a negated normalized bound used by the linear arithmetic proof. | aimed | 1/1 | - | 1 classes, meets |
| `hypothesis/predicate-truth-under-equality` | `hypothesis` | A negated Boolean guard activates opposite predicate truth values on equal arguments. | aimed | 1/1 | - | 1 classes, meets |
| `hypothesis/quantifier-and-negated-instance` | `hypothesis` | An instantiation conflict assumes a universal formula and a negative ground predicate. | aimed | 0/2 | - | meets |
| `hypothesis/read-at-equal-index` | `hypothesis` | A local guard activates a read-over-write contradiction after the read index merges with the write index. | aimed | 0/1 | - | meets |
| `hypothesis/ternary-clauses` | `hypothesis` | all eight ternary clauses over three atoms | shared with 1 | 2/2 | - | 2 classes, meets |
| `hypothesis/transitive-equality-decision` | `hypothesis` | A positive equality decision is assumed opposite an asserted disequality between its congruent images. | aimed | 1/1 | - | 1 classes, meets |
| `lemma/array-extensionality-finite-index` | `lemma` | Discharge a negated Boolean extensionality witness after equality of the reads at false. | aimed | 0/1 | - | meets |
| `lemma/array-read-at-other-index` | `lemma` | Discharge a branch after an index disequality propagates equality of reads outside a store. | aimed | 0/1 | - | meets |
| `lemma/binary-clauses` | `lemma` | all four binary clauses over two atoms | shared with 1 | 1/1 | - | 1 classes, meets |
| `lemma/datatype-disjoint-constructors` | `lemma` | Discharge a guard over a direct datatype conflict between nullary and binary constructors. | aimed | 0/1 | - | meets |
| `lemma/datatype-injective-constructor` | `lemma` | Discharge a guard after constructor injectivity propagates the equality of recursive fields. | aimed | 0/1 | - | meets |
| `lemma/datatype-recursive-cycle` | `lemma` | Discharge a guard over a two-edge recursive datatype cycle, without a constructor clash. | aimed | 0/1 | - | meets |
| `lemma/integer-tightening-discharge` | `lemma` | Discharge a branch after integer tightening makes its open interval inconsistent. | aimed | 2/2 | - | 2 classes, meets |
| `lemma/negated-existential-guard` | `lemma` | Discharge a guard after a positive ground fact contradicts a dualized existential in its branch. | aimed | 0/1 | - | meets |
| `lemma/nonlinear-product-discharge` | `lemma` | Discharge a branch after nonlinear interval propagation makes its product bound inconsistent. | aimed | 0/1 | - | meets |
| `lemma/positive-transitive-equality` | `lemma` | Discharge a disequality hypothesis to conclude a positive equality after a transitivity conflict. | aimed | 1/1 | - | 1 classes, meets |
| `lemma/real-bounds-force-equality` | `lemma` | Discharge a guard after two opposing real bounds propagate the equality denied by that branch. | aimed | 1/1 | - | 1 classes, meets |
| `lemma/ternary-clauses` | `lemma` | all eight ternary clauses over three atoms | shared with 1 | 2/2 | - | 2 classes, meets |
| `true-axiom/bitvector-wide-clause` | `true-axiom` | The true unit discharges multiple false literals from a wide BitVec theory clause. | aimed | 1/1 | - | 1 classes, meets |
| `true-axiom/boolean-array-read` | `true-axiom` | The true unit discharges a false literal in the IFF clause that produces a positive Boolean select. | aimed | 1/1 | - | 1 classes, meets |
| `true-axiom/boolean-array-read-negative` | `true-axiom` | The true unit discharges a false literal in the other IFF clause to produce a negated Boolean select. | aimed | 1/1 | - | 1 classes, meets |
| `true-axiom/div-pinned` | `true-axiom` | an integer division pinned to 1 with a zero dividend | aimed | 1/1 | - | 1 classes, meets |
| `true-axiom/real-floor-upper` | `true-axiom` | The true unit removes the false literal from the floor bound yielding a negated Real inequality. | aimed | 1/1 | - | 1 classes, meets |
| `mp/bool-implication` | `mp` | an asserted implication is rewritten to a disjunction | shared with 2 | 1/1 | - | 1 classes, meets |
| `mp/elim-unused-forall` | `mp` | a universal whose bound variable is unused is replaced by its body | shared with 1 | 0/1 | - | meets |
| `mp/predicate-product` | `mp` | a predicate argument (* 2 3 x) is simplified by congruence | shared with 1 | 1/1 | - | 1 classes, meets |
| `mp/quantified-conjunction` | `mp` | a quantified body (and (f x) true) is simplified under the binder | aimed | 0/1 | - | meets |
| `mp/scaled-equality` | `mp` | the equality (= (* 2 x) (* 2 y)) is oriented by symmetry before use | aimed | 2/2 | - | 2 classes, meets |
| `mp/shifted-equality` | `mp` | the equation (= (+ x 1) 2) is simplified through a transitivity chain | shared with 1 | 1/1 | - | 1 classes, meets |
| `unit-resolution/bool-iff` | `unit-resolution` | a Boolean equivalence asserted with one side true and the other false | shared with 2 | 2/2 | 2/2 | 4 classes, meets |
| `unit-resolution/clause-chain` | `unit-resolution` | a ternary clause and a binary clause resolved with unit literals | aimed | 2/2 | 2/2 | 4 classes, meets |
| `unit-resolution/implication-to-unit` | `unit-resolution` | an implication simplified to a positive unit refutes its asserted negation | aimed | 1/1 | 1/1 | 2 classes, meets |
| `unit-resolution/int-equality` | `unit-resolution` | an equality and its negation over Int | shared with 1 | 1/1 | - | 1 classes, meets |
| `unit-resolution/mixed-polarity-propagation` | `unit-resolution` | a shared negative unit yields not p from a binary clause and, with a positive unit, not q from a ternary clause | aimed | 3/3 | 3/3 | 6 classes, meets |
| `unit-resolution/quantified-instances` | `unit-resolution` | unit resolution over instances of a two-variable universal formula | aimed | 0/1 | - | meets |
| `unit-resolution/ternary-clause` | `unit-resolution` | a ternary clause with all three literals false | aimed | 1/1 | - | 1 classes, meets |
| `and-elim/forall-conjunct` | `and-elim` | a conjunction of a universal and a negated instance of it | aimed | 0/2 | - | meets |
| `and-elim/int-conjunct` | `and-elim` | a conjunction of two contradictory Int equalities | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/array-equality` | `not-or-elim` | An array equality disjunct is eliminated negatively and conflicts with a store of the current value. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/bool-disjunct` | `not-or-elim` | a negated disjunction asserted with one disjunct true | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/conjunctive-child` | `not-or-elim` | Selecting a conjunction in a negated disjunction produces a negated compound formula. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/exists-child` | `not-or-elim` | Selecting a two-variable existential produces a negated existential for NNF. | aimed | 0/1 | - | meets |
| `not-or-elim/forall-child` | `not-or-elim` | Selecting a universal disjunct produces a negated universal with a Skolem counterexample. | aimed | 0/1 | - | meets |
| `not-or-elim/last-of-four` | `not-or-elim` | The last child of a four-way negated disjunction supplies the contradictory literal. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/negated-child` | `not-or-elim` | Selecting an already negated child produces a positive conclusion. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/nested-or` | `not-or-elim` | An associativity rewrite flattens a nested OR before the proof selects an inner child. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/real-bound` | `not-or-elim` | Preprocessing rewrites a strict Real comparison to a negated child; elimination gives the nonstrict bound. | aimed | 1/1 | - | 1 classes, meets |
| `not-or-elim/under-and` | `not-or-elim` | The negated disjunction used as the premise comes from and-elim rather than a direct assertion. | aimed | 1/1 | - | 1 classes, meets |
| `def-axiom/bool-iff` | `def-axiom` | a Boolean equivalence asserted with one side true and the other false | shared with 2 | 1/1 | - | 1 classes, meets |
| `def-axiom/bool-ite` | `def-axiom` | a Boolean ite asserted with both branches false | shared with 1 | 1/1 | - | 1 classes, meets |
| `def-axiom/bool-xor` | `def-axiom` | an exclusive or asserted with both sides true | shared with 1 | 1/1 | - | 1 classes, meets |
| `def-axiom/distinct-triple` | `def-axiom` | a distinct of three Int constants asserted with two of them equal | aimed | 2/2 | - | 2 classes, meets |
| `def-axiom/ite-term-argument` | `def-axiom` | an Int ite term under an uninterpreted function with its condition true | aimed | 1/1 | - | 1 classes, meets |
| `def-axiom/or-of-and` | `def-axiom` | a disjunction with a conjunct falsified and the other disjunct false | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swap-with-one-argument-proof` | `commutativity` | One changed argument requires unary-premise congruence before the swap. | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swap-with-second-argument-proof` | `commutativity` | Only the second crossed argument requires a congruence premise before the swap. | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swap-with-two-argument-proofs` | `commutativity` | Two changed arguments require binary-premise congruence before the swap. | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swapped-array-equality` | `commutativity` | Swap equality of entire arrays without using a pointwise select. | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swapped-array-extensionality-index` | `commutativity` | Swapping the arrays preserves their indexed extensionality witness, a non-Boolean result. | aimed | 0/1 | - | meets |
| `commutativity/swapped-bitvector-equality` | `commutativity` | Swap equality between whole bit-vector operands. | aimed | 0/1 | - | meets |
| `commutativity/swapped-datatype-equality` | `commutativity` | Swap equality on an algebraic datatype before choosing any constructor. | aimed | 0/1 | - | meets |
| `commutativity/swapped-equality` | `commutativity` | an uninterpreted predicate applied to an Int equality and to its swap | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swapped-fp-comparison` | `commutativity` | Bit-vector equality swap variant: fp.eq lowering supplies the slice equalities; the swaps are not floating-point steps. | aimed | 0/1 | - | meets |
| `commutativity/swapped-real-equality` | `commutativity` | Swap a binary Real equality used as a predicate argument. | aimed | 1/1 | - | 1 classes, meets |
| `commutativity/swapped-set-intersection` | `commutativity` | Swap the arrays of a set intersection lowered to a binary map of Boolean and. | aimed | 0/1 | - | meets |
| `commutativity/swapped-set-union` | `commutativity` | Swap the arrays of a set union lowered to a binary map of Boolean or. | aimed | 0/1 | - | meets |
| `refl/negative-and` | `refl` | Negative NNF of a conjunction uses reflexivity on the complemented ground conjunct. | aimed | 0/1 | - | meets |
| `refl/negative-ite-branches` | `refl` | Negative ite NNF uses reflexivity on both complemented branches of a quantified guard. | aimed | 0/1 | - | meets |
| `refl/negative-nested-or` | `refl` | A disjunction in a negated ite branch uses reflexivity on the complemented ground disjunct. | aimed | 0/1 | - | meets |
| `refl/or-exists` | `refl` | A disjunction with an existential whose untouched disjunct is kept by refl during NNF. | aimed | 0/1 | - | meets |
| `refl/or-with-term-ite-equality` | `refl` | NNF skips an entire ground Int equality containing a term ite while skolemizing its sibling. | aimed | 0/1 | - | meets |
| `refl/positive-bool-equality` | `refl` | Positive Boolean equality with an existential uses reflexivity on both polarities of its ground operand. | aimed | 0/1 | - | meets |
| `refl/positive-ite-ground-guard` | `refl` | NNF skips the ground guard in both polarities and the ground else branch while skolemizing the then branch. | aimed | 0/1 | - | meets |
| `refl/positive-ite-quantified-guard` | `refl` | Positive ite NNF expands a quantified guard in both polarities and keeps both branches by reflexivity. | aimed | 0/1 | - | meets |
| `refl/positive-nested-and` | `refl` | A conjunction nested under a disjunction keeps its positive ground conjunct during Skolemization. | aimed | 0/1 | - | meets |
| `refl/ternary-or` | `refl` | Ternary disjunction congruence keeps two disjuncts by reflexivity while skolemizing the third. | aimed | 0/1 | - | meets |
| `refl/xor-via-negative-equality` | `refl` | XOR normalizes to negative Boolean equality, whose NNF uses reflexivity in both polarities. | aimed | 0/1 | - | meets |
| `symm/int-function-congruence` | `symm` | Congruence of a unary Int function with the equality used in reverse. | aimed | 1/1 | - | 1 classes, meets |
| `symm/predicate-congruence` | `symm` | Congruence of a unary predicate, flipping the resulting equivalence. | aimed | 1/1 | - | 1 classes, meets |
| `trans/iff-double-negation` | `trans` | Simplification of a negated equivalence with a double negation, chaining rewrites. | shared with 1 | 1/1 | - | 1 classes, meets |
| `trans/nested-plus-zero` | `trans` | Two rewrite steps of a nested Int sum chained under a predicate. | aimed | 0/1 | - | meets |
| `trans/unit-times-sum` | `trans` | Rewriting a product of one and a sum under a predicate in two chained steps. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/arith-implied-link` | `trans*` | An equality implied by opposite arithmetic bounds joins an asserted equality in the path. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/array-read-argument` | `trans*` | Two reversed array equalities feed a select congruence rather than directly contradicting a disequality. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/asserted-clause-link` | `trans*` | An asserted disjunction resolved against a negative guard supplies an equality link. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/bitvector-value-conflict` | `trans*` | Incompatible bit-vector values are joined through two one-link root paths. | aimed | 0/1 | - | meets |
| `trans-star/bool-argument` | `trans*` | The two Boolean arguments are identified through their proofs of equality to true. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/congruence-link` | `trans*` | A congruence-derived equality is a link of the chain, followed by an asserted equality. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/datatype-link` | `trans*` | Datatype accessor propagation supplies a theory-lemma link in the chain equating the payloads. | aimed | 0/2 | - | meets |
| `trans-star/int-chain` | `trans*` | A chain of two Int equalities contradicting a disequality. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/ite-link` | `trans*` | An ITE definitional axiom resolved against the positive guard supplies the first equality link. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/nested-value-conflict` | `trans*` | An incompatible-value conflict joins two nontrivial paths whose equalities themselves use condensed transitivity. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/real-three-links` | `trans*` | Three asserted Real equalities form a forward chain. | aimed | 1/1 | - | 1 classes, meets |
| `trans-star/uf-fork` | `trans*` | Two uninterpreted constants point to a common term, so one equality premise is reversed. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/eq-plus-zero` | `monotonicity` | Rewriting the left side of an Int equality. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/ge-plus-zero` | `monotonicity` | Rewriting the left side of an Int >=. | aimed | 2/2 | - | 2 classes, meets |
| `monotonicity/iff-double-negation` | `monotonicity` | Rewriting a double negation inside a negated equivalence. | shared with 1 | 2/2 | - | 2 classes, meets |
| `monotonicity/implies-double-negation` | `monotonicity` | Rewriting a double negation in the consequent of an implication. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/int-function-congruence` | `monotonicity` | Congruence of a unary Int function. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/ite-branch` | `monotonicity` | Rewriting a branch of an Int ite under a predicate. | aimed | 2/2 | - | 2 classes, meets |
| `monotonicity/le-plus-one` | `monotonicity` | Rewriting both sides of an Int <= with offsets. | aimed | 2/2 | - | 2 classes, meets |
| `monotonicity/nested-plus-zero` | `monotonicity` | Rewriting the inner sum of an Int sum under a predicate. | aimed | 1/2 | - | 1 classes, meets |
| `monotonicity/nested-quantifiers` | `monotonicity` | congruence steps of the Skolemization of a negated forall-exists with uninterpreted functions | aimed | 3/6 | - | 6 classes, meets |
| `monotonicity/or-double-negation` | `monotonicity` | Rewriting a double negation in a disjunct. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/predicate-and` | `monotonicity` | Rewriting a conjunction with a double negation under a Bool-argument predicate. | aimed | 3/3 | - | 3 classes, meets |
| `monotonicity/quantified-disjunct` | `monotonicity` | congruence over a disjunction with a universally quantified disjunct | aimed | 0/1 | - | meets |
| `monotonicity/real-function-congruence` | `monotonicity` | Congruence of a unary Real function. | aimed | 1/1 | - | 1 classes, meets |
| `monotonicity/select-congruence` | `monotonicity` | Congruence of select on equal indices. | aimed | 0/1 | - | meets |
| `monotonicity/sum-unit-product` | `monotonicity` | Rewriting a unit product inside an Int sum under a predicate. | aimed | 2/2 | - | 2 classes, meets |
| `rewrite/bool-implication` | `rewrite` | an implication between Boolean atoms is rewritten to a disjunction | shared with 2 | 1/1 | - | 1 classes, meets |
| `rewrite/double-negation` | `rewrite` | a double negation (not (not p)) is rewritten to p | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/iff-true` | `rewrite` | the equivalence (= p true) is rewritten to p | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/int-equation` | `rewrite` | the integer equation (= (+ x 1) 2) is solved to (= x 1) | shared with 1 | 2/2 | - | 2 classes, meets |
| `rewrite/int-negation` | `rewrite` | integer negation (- x) is rewritten to (* (- 1) x) | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/int-product` | `rewrite` | a product of integer constants and a variable is normalized | shared with 1 | 1/1 | - | 1 classes, meets |
| `rewrite/int-reversed-ge` | `rewrite` | the integer bound (>= 0 x) is rewritten with the variable on the left | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/int-reversed-le` | `rewrite` | the integer bound (<= 1 x) is rewritten with the variable on the left | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/int-strict-bounds` | `rewrite` | strict integer bounds (< x 0) and (> x 0) are rewritten to non-strict ones | aimed | 3/3 | - | 3 classes, meets |
| `rewrite/int-sum` | `rewrite` | a sum of integer constants and a variable is normalized | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/nested-and` | `rewrite` | a nested conjunction with a true conjunct is flattened | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/or-false` | `rewrite` | a disjunction with a false disjunct is simplified | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/quantified-or` | `rewrite` | rewriting a disjunction with a universally quantified disjunct | aimed | 0/1 | - | meets |
| `rewrite/real-reversed-ge` | `rewrite` | the real bound (>= 0.0 x) is rewritten with the variable on the left | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/real-reversed-le` | `rewrite` | the real bound (<= 1.0 x) is rewritten with the variable on the left | aimed | 1/1 | - | 1 classes, meets |
| `rewrite/real-strict-bounds` | `rewrite` | strict real bounds (< x 0.0) and (> x 0.0) are rewritten to non-strict ones | aimed | 3/3 | - | 3 classes, meets |
| `rewrite/select-store` | `rewrite` | a select over a store at the same index is rewritten to the stored value | aimed | 3/3 | - | 3 classes, meets |
| `rewrite/xor-self` | `rewrite` | the exclusive or (xor p p) is rewritten to false | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/int-opposite-bounds` | `th-lemma arith farkas` | Two contradictory strict bounds on one Int constant. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/int-sum-bounds` | `th-lemma arith farkas` | A lower bound on an Int sum contradicts upper bounds on its summands. | shared with 2 | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/real-strict-cycle` | `th-lemma arith farkas` | Two Real constants each strictly less than the other. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/real-sum-bounds` | `th-lemma arith farkas` | A lower bound on a Real sum contradicts upper bounds on its summands. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/int-fixed-distinct` | `th-lemma arith bound` | Two Int constants pinned to 1 by bounds are asserted different. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/int-upper-refutes-lower` | `th-lemma arith bound` | An Int upper LP bound refutes an existing lower-bound atom at the next integer. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-lower-positive` | `th-lemma arith bound` | A non-strict Real lower LP bound makes an existing lower-bound atom true at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-lower-refutes-upper` | `th-lemma arith bound` | A non-strict Real lower LP bound makes an upper-bound atom false across a strict gap. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-strict-lower-positive` | `th-lemma arith bound` | A strict Real lower LP bound makes the non-strict lower-bound atom true at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-strict-lower-refutes-upper` | `th-lemma arith bound` | A strict Real lower LP bound makes an upper-bound atom false even at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-strict-upper-positive` | `th-lemma arith bound` | A strict Real upper LP bound makes the non-strict upper-bound atom true at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-strict-upper-refutes-lower` | `th-lemma arith bound` | A strict Real upper LP bound makes a lower-bound atom false even at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-upper-positive` | `th-lemma arith bound` | A non-strict Real upper LP bound makes an existing upper-bound atom true at the same threshold. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/real-upper-refutes-lower` | `th-lemma arith bound` | A non-strict Real upper LP bound makes a lower-bound atom false across a strict gap. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/int-bounds-disequal` | `th-lemma arith triangle-eq` | Two Int constants bounded both ways by each other are asserted different. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/int-uf-equal` | `th-lemma arith triangle-eq` | Equal Int arguments give an uninterpreted function ordered results. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/real-uf-equal` | `th-lemma arith triangle-eq` | Equal Real arguments give an uninterpreted function ordered results. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-bounds-congruence` | `th-lemma arith implied-eq` | Opposite Int bounds imply an equality that congruence needs. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-fix-one-upper` | `th-lemma arith implied-eq` | The incoming Int upper bound fixes a column to the distinguished Int one. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-fix-registered-upper` | `th-lemma arith implied-eq` | The incoming upper bound fixes an Int column to a registered numeral other than zero or one. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-fix-zero-lower` | `th-lemma arith implied-eq` | The incoming Int lower bound meets the upper bound at zero and equates the column to Int zero. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-offset-quotient` | `th-lemma arith implied-eq` | The ordinary Int zero-offset equality path also works with an internalized quotient operand. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-unit-factor` | `th-lemma arith implied-eq` | Fixing an Int factor to one lets NLA equate the product and the other, nonconstant factor. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/int-zero-factor` | `th-lemma arith implied-eq` | Nonlinear propagation equates an Int product to zero using bounds fixing one factor. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/real-fix-fraction-lower` | `th-lemma arith implied-eq` | The incoming lower bound fixes a Real column to a registered fractional numeral. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/real-fix-one-lower` | `th-lemma arith implied-eq` | The incoming Real lower bound fixes a column to the distinguished Real one. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/real-fix-zero-upper` | `th-lemma arith implied-eq` | The incoming Real upper bound meets the lower bound at zero and equates the column to Real zero. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/real-offset` | `th-lemma arith implied-eq` | A Real difference fixed to zero propagates equality to a predicate application. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith/floor-lower` | `th-lemma arith` | The floor's real coercion cannot exceed the original real. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith/floor-upper` | `th-lemma arith` | The gap from the floor's real coercion to the original real is strictly below one. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith/int-div-bound` | `th-lemma arith` | An Int division by 2 is at least 1 while its dividend is at most 1. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith/real-div-nonzero` | `th-lemma arith` | Multiplying real division by its nonzero symbolic divisor recovers the dividend. | aimed | 0/1 | - | meets |
| `th-lemma-arith/rem-negative-divisor` | `th-lemma arith` | The negative-divisor branch of the rem axiom equates rem with negated mod. | aimed | 0/1 | - | meets |
| `th-lemma-arith/rem-nonnegative-divisor` | `th-lemma arith` | The nonnegative-divisor branch of the rem axiom equates rem with mod. | aimed | 0/1 | - | meets |
| `th-lemma-arith/symbolic-div-product-bound` | `th-lemma arith` | The quotient times a nonzero symbolic divisor cannot exceed the dividend. | aimed | 0/1 | - | meets |
| `th-lemma-arith/symbolic-mod-lower` | `th-lemma arith` | The remainder has a nonnegative lower bound guarded by a symbolic divisor's nonzeroness. | aimed | 0/1 | - | meets |
| `th-lemma-arith/symbolic-mod-negative-upper` | `th-lemma arith` | For a negative symbolic divisor, the remainder is strictly below the negated divisor. | aimed | 0/1 | - | meets |
| `th-lemma-arith/symbolic-mod-positive-upper` | `th-lemma arith` | For a positive symbolic divisor, the remainder is strictly below the divisor. | aimed | 0/1 | - | meets |
| `th-lemma-arith-lp-input/division-axiom-inputs` | `th-lemma arith lp-input` | LP inputs bind to theory-derived bounds from the quotient/remainder identity and nonnegative remainder. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/int-resolved-bound-bridge` | `th-lemma arith lp-input` | An LP input binds a unit-resolved negated Int bound through the integer-bound bridge. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/int-split-inputs` | `th-lemma arith lp-input` | LP conflict inputs bind to a learned Int split bound and to theory-propagated integral bounds. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/int-sum-bounds` | `th-lemma arith lp-input` | A lower bound on an Int sum contradicts upper bounds on its summands. | shared with 2 | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/int-tightening-inputs` | `th-lemma arith lp-input` | Asserted integral bounds feed LP linear steps whose results are consumed by integer tightenings. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/mixed-coercion` | `th-lemma arith lp-input` | A mixed LP evidence context binds both a Real row containing to_real and a separate Int bound. | aimed | 2/2 | - | 2 classes, meets |
| `th-lemma-arith-lp-input/monomial-interval-inputs` | `th-lemma arith lp-input` | The two Real factor bounds are LP inputs for monomial interval propagation. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/monomial-substitute-inputs` | `th-lemma arith lp-input` | Lean checks the fixed-factor inputs to monomial substitution; the separate strict Real product hypothesis is unsupported by the exporter. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/real-equality-side` | `th-lemma arith lp-input` | An LP input binds to a Real inequality obtained by unit resolution on an equality triangle. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/real-propagated-disjunct` | `th-lemma arith lp-input` | An LP input binds to the surviving Real bound in a Boolean disjunction after arithmetic refutes the other arm. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/real-sum-bounds` | `th-lemma arith lp-input` | An upper bound on a Real sum contradicts lower bounds on its summands. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/term-ite-hypothesis` | `th-lemma arith lp-input` | A term-ite arm inequality is an LP input backed by a local hypothesis in one branch and a resolved axiom in the other. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/affine-monomial-bound` | `th-lemma arith lp-linear` | An LP-derived Real bound combines with monomial interval evidence in the final conflict. | aimed | 2/2 | - | 2 classes, meets |
| `th-lemma-arith-lp-linear/euf-equality-in-row` | `th-lemma arith lp-linear` | Real row variant: triangle-eq first orients the EUF equality into an ordinary lp-input inequality. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/four-bound-row` | `th-lemma arith lp-linear` | A three-column sum and three individual lower bounds produce a four-premise conflict. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/fractional-row-weight` | `th-lemma arith lp-linear` | Real row variant: a nonintegral multiplier on an lp-input bound uses the same row-conflict path. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/int-sum-bounds` | `th-lemma arith lp-linear` | A lower bound on an Int sum contradicts upper bounds on its summands. | shared with 2 | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/integer-row-parity` | `th-lemma arith lp-linear` | Two Int equations give a row identity, opposite derived bounds, and a conflict between their integer tightenings. | aimed | 2/2 | - | 2 classes, meets |
| `th-lemma-arith-lp-linear/mixed-int-real-row` | `th-lemma arith lp-linear` | A Real tableau row combines an Int lower bound through to_real with a Real lower bound. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/monomial-interval-premise` | `th-lemma arith lp-linear` | A linear contradiction combines the asserted product lower bound with a derived monomial interval upper bound. | aimed | 0/1 | - | meets |
| `th-lemma-arith-lp-linear/opposite-row-coefficients` | `th-lemma arith lp-linear` | A signed tableau row needs an upper witness for x and a lower witness for y. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/proportional-row-bounds` | `th-lemma arith lp-linear` | Two proportional but differently scaled affine rows alone suffice for a weighted contradiction. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/row-with-integer-tightening` | `th-lemma arith lp-linear` | A three-premise Int row conflict combines input bounds with an integer tightening. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/row-with-monomial-upper-bound` | `th-lemma arith lp-linear` | A three-premise Real tableau row combines a derived monomial interval with two input bounds. | aimed | 0/1 | - | meets |
| `th-lemma-arith-lp-linear/strict-weighted-real` | `th-lemma arith lp-linear` | A strict Real lower bound supplies the infinitesimal in a weighted row conflict at equality. | aimed | 1/1 | - | 1 classes, meets |
| `th-lemma-array/as-array-select` | `th-lemma array` | Reading an alias of as-array yields the function application at that index. | aimed | 0/1 | - | meets |
| `th-lemma-array/const-default` | `th-lemma array` | The default of a constant array equals its value without a read index. | aimed | 0/1 | - | meets |
| `th-lemma-array/const-select` | `th-lemma array` | A read from an alias of a constant array must equal its value. | aimed | 0/1 | - | meets |
| `th-lemma-array/extensionality-pair` | `th-lemma array` | Two extensionality witness coordinates instantiate a universal pointwise equality. | aimed | 0/1 | - | meets |
| `th-lemma-array/extensionality-witness` | `th-lemma array` | Explicit agreement at the extensionality witness contradicts array disequality. | aimed | 0/1 | - | meets |
| `th-lemma-array/lambda-congruence` | `th-lemma array` | An array equal to a lambda agrees with its body at every index. | aimed | 0/1 | - | meets |
| `th-lemma-array/map-default` | `th-lemma array` | The map default axiom uses the source default instead of a select. | aimed | 0/1 | - | meets |
| `th-lemma-array/map-select-binary` | `th-lemma array` | A binary map read applies its function to the two source reads. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-default-infinite` | `th-lemma array` | A store over an infinite Int index preserves the original default. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-default-singleton` | `th-lemma array` | For a singleton index domain the store replaces the default with the stored value. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-default-small` | `th-lemma array` | For a two-element domain the store preserves the read at the diagonal index. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-default-unknown` | `th-lemma array` | With unknown index cardinality the generated default read is available without assuming an off-store index. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-read` | `th-lemma array` | Reading a stored index of an array equal to the store gives another value. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-read-other-coordinate` | `th-lemma array` | Read-over-store skips the equal first coordinate and uses the disequal Boolean coordinate. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-read-other-numeral` | `th-lemma array` | Distinct numeral indices make the off-index read-over-store axiom a unit. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-read-other-symbolic` | `th-lemma array` | A symbolic index disequality resolves the guard of a read-over-store clause. | aimed | 0/1 | - | meets |
| `th-lemma-array/store-read-pair` | `th-lemma array` | The same-index unit includes both coordinates of an Int/Bool index. | aimed | 0/1 | - | meets |
| `nnf-pos/drop-negative-label` | `nnf-pos` | Positive traversal drops a negative label from a ground disjunction using one premise. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-after-outer-witness` | `nnf-pos` | The inner universal is normalized after its outer existential variable becomes a fresh constant. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-binds-dependent-witness` | `nnf-pos` | The universal's proof-bind premise rewrites its existential body to a witness function of the retained variable. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-bool-binder` | `nnf-pos` | Under a Boolean proof binder, the ITE emitter visits both polarities of the bound selector and Skolemizes both branches. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-explicit-pattern` | `nnf-pos` | A positive universal with a disjunctive body retains its explicit trigger. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-filtered-pattern` | `nnf-pos` | The preserved universal loses its special sk_hack trigger even though its body stays unchanged. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-instance` | `nnf-pos` | A universal predicate contradicted by one ground instance. | shared with 4 | 0/1 | - | meets |
| `nnf-pos/forall-mixed-binders` | `nnf-pos` | The proof binder captures both an Int and an uninterpreted argument of the inner Skolem function. | aimed | 0/1 | - | meets |
| `nnf-pos/forall-with-inner-universal` | `nnf-pos` | An inner positive universal survives inside a disjunct of a preserved universal body. | aimed | 0/1 | - | meets |
| `nnf-pos/iff-quantified-operands` | `nnf-pos` | A positive Boolean equality uses four premises for both polarities of both quantified operands. | aimed | 0/2 | - | meets |
| `nnf-pos/ite-quantified-condition` | `nnf-pos` | A positive Boolean ITE visits its quantified condition in both polarities and keeps both branch premises positive. | aimed | 0/2 | - | meets |
| `nnf-neg/binary-and` | `nnf-neg` | Negating a binary conjunction produces a disjunction with two Skolemized negative premises. | aimed | 0/1 | - | meets |
| `nnf-neg/binary-or-in-ite` | `nnf-neg` | A negative ITE branch visits a binary disjunction and builds a conjunction of two dualized existentials. | aimed | 0/3 | - | meets |
| `nnf-neg/double-negation-in-iff` | `nnf-neg` | The negative traversal of the rewritten implication visits its negated antecedent and removes the resulting double negation. | aimed | 0/3 | - | meets |
| `nnf-neg/drop-positive-label` | `nnf-neg` | A negative visit to a mismatched positive label drops it and uses the dualized quantifier as its premise. | aimed | 0/2 | - | meets |
| `nnf-neg/exists-binds-dependent-witness` | `nnf-neg` | The dualized existential binds the argument of a witness function for the inner negative universal. | aimed | 0/1 | - | meets |
| `nnf-neg/exists-explicit-pattern` | `nnf-neg` | Dualizing a patterned existential preserves the trigger and negates its conjunctive body. | aimed | 0/1 | - | meets |
| `nnf-neg/exists-mixed-binders` | `nnf-neg` | Negative existential dualization discards a sk_hack trigger that mentions both mixed-sort binders. | aimed | 0/1 | - | meets |
| `nnf-neg/flip-negative-label` | `nnf-neg` | A negative visit to a matching negative label converts it to a positive label before the label-literal rewrite. | aimed | 0/2 | - | meets |
| `nnf-neg/iff-quantified-operands` | `nnf-neg` | A negative Boolean equality uses four premises to build the exclusive-or clauses for two universals. | aimed | 0/1 | - | meets |
| `nnf-neg/ite-quantified-branch` | `nnf-neg` | A negative Boolean ITE visits its ground condition in both polarities and both universal branches negatively. | aimed | 0/1 | - | meets |
| `nnf-neg/negated-exists` | `nnf-neg` | A negated existential contradicted by one ground instance. | aimed | 0/1 | - | meets |
| `nnf-neg/ternary-and` | `nnf-neg` | Negating a ternary conjunction uses three premises, mixing Skolemized universals with a dualized existential. | aimed | 0/2 | - | meets |
| `nnf-neg/ternary-or-with-ground-child` | `nnf-neg` | A nested negative disjunction has three premises, including a ground child that does not need normalization. | aimed | 0/3 | - | meets |
| `sk/exists-bool-witness` | `sk` | The same fresh Boolean witness replaces both uses of the bound ITE selector. | aimed | 0/1 | - | meets |
| `sk/exists-conjunct` | `sk` | An existential whose conjunction contains a refuted ground conjunct. | shared with 1 | 0/1 | - | meets |
| `sk/exists-in-boolean-equality` | `sk` | An existential operand of Boolean equality supplies a Skolemized positive premise to the four-premise iff expansion. | aimed | 0/1 | - | meets |
| `sk/exists-in-ite-condition` | `sk` | The positive visit of the ITE condition gives the inner existential a witness depending on x but not u, under the retained binder. The negative visit Skolemizes the outer universal. | aimed | 0/1 | - | meets |
| `sk/exists-mixed-witnesses` | `sk` | A positive existential introduces two fresh constants of different sorts in their respective argument positions. | aimed | 0/1 | - | meets |
| `sk/exists-patterned` | `sk` | Skolemization substitutes in the body of a patterned existential without carrying its trigger into the ground result. | aimed | 0/1 | - | meets |
| `sk/forall-leaves-negative-exists` | `sk` | Substituting the outer universal's counterexample leaves a negative existential for subsequent dualization, not a second witness. | aimed | 0/1 | - | meets |
| `sk/forall-two-counterexamples` | `sk` | A negative universal substitutes two distinct fresh constants simultaneously beneath the outer negation. | aimed | 0/1 | - | meets |
| `sk/negated-forall` | `sk` | A negated universal asserted together with the universal itself. | aimed | 0/1 | - | meets |
| `sk/successive-negative-witnesses` | `sk` | After an outer negative universal is Skolemized, the negative traversal of its conjunction substitutes a second counterexample. | aimed | 0/1 | - | meets |
| `sk/successive-positive-witnesses` | `sk` | The inner existential in a disjunct introduces a second constant after the outer witness has already replaced its free variable. | aimed | 0/1 | - | meets |
| `mp-oeq/exists-conjunct` | `mp~` | An existential whose conjunction contains a refuted ground conjunct. | shared with 1 | 0/1 | - | meets |
| `mp-oeq/exists-nested-forall` | `mp~` | An existential conjunction with a nested universal refuted by a ground instance. | aimed | 0/1 | - | meets |
| `mp-oeq/forall-instance` | `mp~` | A universal predicate contradicted by one ground instance. | shared with 4 | 0/1 | - | meets |
| `mp-oeq/quantified-disjunct` | `mp~` | A universal under a disjunction is used after the other disjunct is refuted. | aimed | 0/1 | - | meets |
| `quant-intro/exists-double-negation` | `quant-intro` | An existential with a doubly negated body contradicted by a universal. | aimed | 0/2 | - | meets |
| `quant-intro/exists-real-inequalities` | `quant-intro` | An existential over Real lifts conjunct congruence after its two strict inequalities normalize. | aimed | 0/1 | - | meets |
| `quant-intro/forall-array-read-over-write` | `quant-intro` | An array binder lifts the read-over-write rewrite at the same symbolic index. | aimed | 0/1 | - | meets |
| `quant-intro/forall-bv-mask` | `quant-intro` | Under a bit-vector binder, an all-ones mask simplifies inside a predicate argument. | aimed | 0/1 | - | meets |
| `quant-intro/forall-explicit-pattern-rewrite` | `quant-intro` | Rewriting addition by zero changes both the universal body and its explicit trigger. | aimed | 0/1 | - | meets |
| `quant-intro/forall-instance` | `quant-intro` | A universal predicate contradicted by one ground instance. | shared with 4 | 0/1 | - | meets |
| `quant-intro/forall-mixed-sort-ite` | `quant-intro` | An equal-branch ite rewrite is lifted under mixed Int and Bool binders before the Bool binder is dropped. | aimed | 0/1 | - | meets |
| `quant-intro/forall-multi-pattern` | `quant-intro` | Pattern inference adds a two-term trigger covering two independent universally bound variables. | aimed | 0/1 | - | meets |
| `quant-intro/forall-nested-exists` | `quant-intro` | An outer universal lifts the inner existential's quant-intro proof of double-negation elimination. | aimed | 0/1 | - | meets |
| `quant-intro/forall-no-pattern-removal` | `quant-intro` | Removing a no-pattern annotation leaves the universal body unchanged and binds an identity rewrite. | aimed | 0/1 | - | meets |
| `quant-intro/negated-forall-constant-body` | `quant-intro` | A universal in negative position gets a constant true body before its binder is eliminated. | aimed | 0/1 | - | meets |
| `proof-bind/exists-transitive-rewrite` | `proof-bind` | Bind a transitivity proof that rewrites an existential body to false before Skolemization. | aimed | 0/1 | - | meets |
| `proof-bind/forall-arithmetic-congruence` | `proof-bind` | Bind the predicate congruence proof after folding constants in an integer argument. | aimed | 0/1 | - | meets |
| `proof-bind/forall-array-binder` | `proof-bind` | Bind a positive NNF body over an array sort rather than a scalar sort. | aimed | 0/1 | - | meets |
| `proof-bind/forall-boolean-ite-rewrite` | `proof-bind` | Bind the congruence proof that reduces a Boolean ITE argument to its bound selector. | aimed | 0/1 | - | meets |
| `proof-bind/forall-dependent-skolem-disjunct` | `proof-bind` | Bind an NNF congruence proof whose second disjunct introduces a Skolem function of the outer variable. | aimed | 0/1 | - | meets |
| `proof-bind/forall-implication-rewrite` | `proof-bind` | Bind the direct rewrite from implication to disjunction under a universal. | aimed | 0/1 | - | meets |
| `proof-bind/forall-instance` | `proof-bind` | A universal predicate contradicted by one ground instance. | shared with 4 | 0/1 | - | meets |
| `proof-bind/forall-mixed-sort-pattern` | `proof-bind` | Bind the reflexive pattern-inference proof over a mixed uninterpreted and Boolean binder list. | aimed | 0/1 | - | meets |
| `proof-bind/forall-nested-trigger` | `proof-bind` | Bind a pull-quant body proof and the reflexive two-variable proof when pattern inference retries after pulling a nested universal. | aimed | 0/1 | - | meets |
| `proof-bind/lambda-body-congruence` | `proof-bind` | Bind a rewrite inside an array-valued lambda used as an uninterpreted function argument. | aimed | 0/1 | - | meets |
| `proof-bind/negative-exists-disjunction` | `proof-bind` | Bind the negative NNF child proof when dualizing an existential disjunction. | aimed | 0/1 | - | meets |
| `quant-inst/boolean-binder` | `quant-inst` | The Boolean binding false is substituted into a function under an integer bound. | aimed | 0/1 | - | meets |
| `quant-inst/drop-false-disjunct` | `quant-inst` | A negative integer binding makes one disjunct false, leaving an equality in the simplified instance. | aimed | 0/1 | - | meets |
| `quant-inst/existential-array-witness` | `quant-inst` | An array Skolem witness supplies the binding for a universal implication over an array read. | aimed | 0/1 | - | meets |
| `quant-inst/flatten-instance` | `quant-inst` | An explicit trigger yields a disjunctive instance whose unchanged body is flattened into the lemma. | aimed | 0/1 | - | meets |
| `quant-inst/forall-instance` | `quant-inst` | A universal predicate contradicted by one ground instance. | shared with 4 | 0/1 | - | meets |
| `quant-inst/forall-two-variables` | `quant-inst` | A binary universal predicate contradicted by one ground instance. | aimed | 0/1 | - | meets |
| `quant-inst/multi-pattern` | `quant-inst` | Two ground applications jointly match an explicit multipattern and bind distinct variables. | aimed | 0/1 | - | meets |
| `quant-inst/negative-existential` | `quant-inst` | Negating an existential gives the universal disequality instantiated at a ground fixed point. | aimed | 0/1 | - | meets |
| `quant-inst/nested-function-equality` | `quant-inst` | A nested uninterpreted application yields a ground equality with the bound value on its right. | aimed | 0/1 | - | meets |
| `quant-inst/rewrite-ground-product` | `quant-inst` | Substituting zero into a product makes the arithmetic instance false after rewriting. | aimed | 0/1 | - | meets |
| `quant-inst/three-mixed-binders` | `quant-inst` | A negative predicate has three ordered bindings of uninterpreted, Real, and Int sorts. | aimed | 0/1 | - | meets |
| `elim-unused/bool-body` | `elim-unused` | A universal over one variable with a body not mentioning it. | shared with 1 | 0/1 | - | meets |
| `elim-unused/bool-body-two-variables` | `elim-unused` | A universal over two variables with a body mentioning neither. | aimed | 0/1 | - | meets |
| `elim-unused/der-drops-all-binders` | `elim-unused` | Destructive equality resolution consumes the only guard and eliminates both binders from the result. | aimed | 0/1 | - | meets |
| `elim-unused/der-retains-live-binder` | `elim-unused` | Destructive equality resolution substitutes y for x, then removes only the newly unused x. | aimed | 0/1 | - | meets |
| `elim-unused/exists-body-rewrites-to-false` | `elim-unused` | Body simplification first makes a used binder vacuous, so the existential reduces to false. | aimed | 0/1 | - | meets |
| `elim-unused/exists-der-boolean-guard` | `elim-unused` | Existential DER substitutes through a positive Boolean equality guard, then drops the Boolean binder and shifts the surviving integer binder. | aimed | 0/1 | - | meets |
| `elim-unused/exists-under-bool-argument` | `elim-unused` | Removing an outer binder from an existential changes a Boolean term argument, with the equality lifted by congruence. | aimed | 0/1 | - | meets |
| `elim-unused/exists-vacuous-bool` | `elim-unused` | A positive existential drops its only binder, of Boolean sort. | aimed | 0/1 | - | meets |
| `elim-unused/forall-drop-outer-binder` | `elim-unused` | A universal drops its outer binder while the remaining variable keeps de Bruijn index zero. | aimed | 0/1 | - | meets |
| `elim-unused/forall-pull-then-drop-middle` | `elim-unused` | Nested universals merge before dropping the middle binder; only one of the two live indices moves. | aimed | 0/1 | - | meets |
| `elim-unused/negated-exists-drop-inner-binder` | `elim-unused` | Under negation, existential binder removal shifts the surviving variable to index zero. | aimed | 0/1 | - | meets |
| `der/cyclic-definitions` | `der` | Break a cycle by dropping one definition from the elimination order and leaving its rewritten guard. | aimed | 0/1 | - | meets |
| `der/dependent-definition-chain` | `der` | Topologically order two dependent definitions and compose their substitutions in one pass. | aimed | 0/1 | - | meets |
| `der/equality-guard` | `der` | A universal guarded by an equality with a constant is refuted at that constant. | aimed | 0/1 | - | meets |
| `der/exists-conjunctive-equality` | `der` | An existential conjunction substitutes a function application for the bound variable. | aimed | 0/1 | - | meets |
| `der/exists-negative-bool-guard` | `der` | A negated existential Boolean conjunct substitutes false into the remaining predicate. | aimed | 0/1 | - | meets |
| `der/exists-positive-bool-guard` | `der` | A positive existential Boolean conjunct substitutes true into the remaining predicate. | aimed | 0/1 | - | meets |
| `der/exists-unit-equality` | `der` | A unit existential equality reduces directly to true under an outer negation. | aimed | 0/1 | - | meets |
| `der/forall-iff-guard` | `der` | A positive Boolean equivalence in a universal disjunction substitutes the complement of its other side. | aimed | 0/1 | - | meets |
| `der/forall-negative-bool-guard` | `der` | A negated universal Boolean disjunct substitutes true into the remaining predicate. | aimed | 0/1 | - | meets |
| `der/forall-positive-bool-guard` | `der` | A positive universal Boolean disjunct substitutes false into the remaining predicate. | aimed | 0/1 | - | meets |
| `der/forall-unit-disequality` | `der` | A unit universal disequality reduces directly to false. | aimed | 0/1 | - | meets |
| `der/retain-live-binder` | `der` | Eliminate the defined variable while retaining the live variable used in its replacement. | aimed | 0/1 | - | meets |
| `der/retry-after-duplicate-definition` | `der` | The first pass rewrites a duplicate definition into a guard on the other variable; the next pass eliminates it. | aimed | 0/1 | - | meets |
| `log-assume/application-unit-resolved-disjunct` | `log assume` | the asserted op(a, a) != a removes the diagonal from a column of a quasigroup table: Z3 logs the input clause over the other two elements | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/argument-spelled-two-ways` | `log assume` | the input says f(x - y) in one assertion and f(-y + x) in the other, and Z3's input clauses spell the two arguments in two more ways | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/bool-or` | `log assume` | a Boolean disjunction refuted by the negations of its disjuncts | shared with 1 | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/double-negated-ite-branch` | `log assume` | Z3 removes a double negation from an ite branch inside a function argument | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/int-application` | `log assume` | contradictory Int bounds on an application f(x) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/int-or` | `log assume` | a disjunction of Int bounds refuted by opposite Int bounds | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/negated-ite-argument` | `log assume` | an input clause whose Boolean ite argument loses its negated guard by swapping branches | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/or-of-and` | `log assume` | an input clause of (or p (and q r)) that no single assertion implies after CNF | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/read-at-unwritten-index` | `log assume` | Z3 removes a store under a function argument that reads a provably different index | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/read-at-written-index` | `log assume` | Z3 replaces a function argument that reads the written index with the stored value | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/real-application` | `log assume` | contradictory Real bounds on an application f(x) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/real-or` | `log assume` | a disjunction of Real bounds refuted by opposite Real bounds | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/respelled-argument` | `log assume` | the input says f(y + 1) and Z3's input clause says f(1 + y): the argument of an application spelled another way | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/respelled-real-argument` | `log assume` | the input says h(x - y) over the reals and Z3's input clauses say h(x + -1 * y), in a clause of two equalities and in a bound | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/unit-resolved-disjunct` | `log assume` | the asserted unit p removes (not p) from (or (not p) q r): Z3 logs the input clause (or q r), which no single assertion implies | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/application-cases` | `log rup` | all four sign combinations of two equalities on applications of f are excluded | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/bool-cases` | `log rup` | all four sign combinations of two Boolean atoms are excluded | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/int-cases` | `log rup` | all four sign combinations of two Int equalities are excluded | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/int-cube` | `log rup` | all eight sign combinations of three Int equalities are excluded, so binary clauses are learned | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/real-cases` | `log rup` | all four sign combinations of two Real equalities are excluded | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-and/boolean-ite-branch` | `log tseitin and` | a false operand forces the gate false in a selected Boolean ite branch | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/disjunctive-child` | `log tseitin and` | the forward and reverse clauses refer to a nested disjunction gate as an operand | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/iff-operand` | `log tseitin and` | a top-level Boolean equality internalizes its conjunction operand as a gate | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/mixed-sort-operands` | `log tseitin and` | a false Real comparison forces a wide conjunction false alongside an Int comparison and a propositional atom | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/negated-gate` | `log tseitin and` | a Boolean argument uses the negative polarity of a conjunction gate | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/negative-child` | `log tseitin and` | the forward clause for the second operand retains a negative child literal | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/paired-congruence` | `log tseitin and` | two binary conjunction gates with a shared false operand make separate applications congruent | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/term-ite-condition` | `log tseitin and` | the conjunction gate controls the branch of an integer-valued ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/three-way-reverse` | `log tseitin and` | three true operands force the gate using the four-literal reverse clause | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/under-predicate` | `log tseitin and` | the conjunction is an argument of P, so it is a term with its own Tseitin clauses | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/all-operands-false-first` | `log tseitin or` | Three earlier false operands reduce the negative wide OR clause to a unit. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-or/array-index` | `log tseitin or` | A binary OR is internalized as a Boolean array index forced true by an integer sum. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/boolean-ite-then` | `log tseitin or` | A true OR gate supplies the selected then branch of a Boolean ITE. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/conjunct` | `log tseitin or` | An OR gate supplies a conjunct of a first-class AND gate. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/constructor-field` | `log tseitin or` | A three-input OR is reified in a Boolean datatype constructor field. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/iff-operand` | `log tseitin or` | A root equivalence forces a three-input OR true despite all its operands being false. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/negated-gate` | `log tseitin or` | A negated OR of false Real comparisons is used as a predicate argument. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/negative-child` | `log tseitin or` | A disequality is the signed operand that forces a binary OR true. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/operand-unit-first` | `log tseitin or` | An earlier true operand reduces the positive binary OR clause to a unit. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-or/term-ite-selector` | `log tseitin or` | An OR of integer bounds selects the Real-valued then branch of a term ITE. | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/under-predicate` | `log tseitin or` | the disjunction is an argument of P, so it is a term with its own Tseitin clauses | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/array-index` | `log tseitin not` | a signed Boolean term must be attached as an array index | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/array-store-value` | `log tseitin not` | a signed Boolean term is attached as the value of an array write | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/constructor-field` | `log tseitin not` | a signed Boolean term is attached inside a datatype constructor field | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/false-predicate-operand` | `log tseitin not` | a false predicate application forces its first-class negation true | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/integer-bound` | `log tseitin not` | integer arithmetic falsifies the bound used by a first-class negation | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/negated-conjunction` | `log tseitin not` | one false conjunct forces the sign alias of a three-operand conjunction true | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/negated-disjunction` | `log tseitin not` | the sign alias consumes a disjunction gate | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/negated-ite` | `log tseitin not` | a sign alias consumes the result of a Boolean ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/operand-unit-first` | `log tseitin not` | a prior operand unit reduces the first-class negation alias clause to a unit | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-not/uf-disequality` | `log tseitin not` | a first-class disequality negates an equality established by congruence | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/under-predicate` | `log tseitin not` | the negation is an argument of P, so it is a term with its own Tseitin clauses | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/boolean-ite-else` | `log tseitin iff` | two true operands force the equivalence in the selected else branch of a Boolean ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/chained-equality` | `log tseitin iff` | a root Boolean equality constrains a non-root equivalence gate | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/conjunct` | `log tseitin iff` | an equivalence gate supplies a true operand of a nested conjunction | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/implication-antecedent` | `log tseitin iff` | two false operands make the equivalence true, falsifying its negation in a root disjunction | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/negated-equivalence` | `log tseitin iff` | a predicate argument takes the negated gate with false and true operands | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/nested-equivalence` | `log tseitin iff` | one equivalence gate serves as an operand of another equivalence | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/predicate-operand` | `log tseitin iff` | the gate compares a predicate application over Int with a propositional operand | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/term-ite-condition` | `log tseitin iff` | the false equivalence gate controls a non-Boolean ite and rules out its then value | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/under-disjunction` | `log tseitin iff` | an equivalence of two arithmetic atoms under a disjunction | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/unequal-predicate-argument` | `log tseitin iff` | true and false operands force a first-class equivalence argument false | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/both-branches-false` | `log tseitin ite` | an inner ite in the then branch and the outer else branch are both false without fixing either guard | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/both-branches-true` | `log tseitin ite` | two negated operands are both true and force the gate true without the selector | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/else-false` | `log tseitin ite` | an ite in a root disjunction is false because its selected else branch is false | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/else-true` | `log tseitin ite` | a false conjunct selects the true else branch of an ite with a compound guard | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/iff-operand` | `log tseitin ite` | a Boolean ite is internalized below an asserted equivalence | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/nested-condition` | `log tseitin ite` | an inner Boolean ite supplies the selector of another Boolean ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/nested-else` | `log tseitin ite` | the selected else operand is another Boolean ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/term-selector` | `log tseitin ite` | a Boolean ite is internalized as the selector of an Int-valued ite | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/then-false` | `log tseitin ite` | a first-class ite under a predicate, refuted by selecting its false then branch in the full input | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/under-predicate` | `log tseitin ite` | the Boolean if-then-else is an argument of P | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/units-first` | `log tseitin ite` | prior guard and then-branch units reduce the negative ite clause to a unit | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/array-index` | `log tseitin ite-term` | the term ite supplies the index of a read over a write | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/array-receiver` | `log tseitin ite-term` | array-valued branches determine which array a select reads | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/bitvector-extract` | `log tseitin ite-term` | extract distributes across a bit-vector ite, leaving a gate over the sliced branches | aimed | 0/1 | 0/1 | meets |
| `log-tseitin-ite-term/datatype-selector` | `log tseitin ite-term` | a datatype-valued ite is the argument of a constructor selector | aimed | 0/1 | 0/1 | meets |
| `log-tseitin-ite-term/equality-selector` | `log tseitin ite-term` | an equality over the term ite supplies the selector of a Boolean ite | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/guard-unit-first` | `log tseitin ite-term` | a prior guard unit reduces the selected then-branch equality clause to a unit | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/ite-equals-constant` | `log tseitin ite-term` | an Int if-then-else equals 5 while neither branch does | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/negated-guard` | `log tseitin ite-term` | rewriting a negated conjunction selector swaps the branches before term-ite emission | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/nested-then` | `log tseitin ite-term` | sample the inner and outer else-branch equalities when the outer then operand is itself an ite | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/real-affine-bound` | `log tseitin ite-term` | a Real-valued ite is an operand in a linear inequality | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-tseitin-ite-term/uf-argument` | `log tseitin ite-term` | an ite over an uninterpreted sort feeds predicate congruence in both branches | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-bound-split` | `log farkas` | a case split on opposite Int bounds of x | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-farkas/int-division` | `log farkas` | a Farkas lemma over integer division (div/mod terms) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-equal-opposite-bounds` | `log farkas` | equal Int variables with contradictory bounds | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-excluded-bound` | `log farkas` | an Int lower bound excludes the disjunct x <= 1 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-pairwise-sum` | `log farkas` | two of three nonnegative Ints are at least 1 but their sum is at most 1 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-uf-bound-split` | `log farkas` | a case split on opposite Int bounds of an uninterpreted term f(x) | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-farkas/real-bound-split` | `log farkas` | a case split on opposite Real bounds of x | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-farkas/real-equal-opposite-bounds` | `log farkas` | equal Real variables with contradictory bounds | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/real-excluded-bound` | `log farkas` | a Real lower bound excludes the disjunct x <= 1 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/real-uf-bound-split` | `log farkas` | a case split on opposite Real bounds of an uninterpreted term f(x) | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-bound/equality-row-refutes-lower` | `log bound` | The row explanation uses an equality premise as well as an inequality to refute lower bounds. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/int-difference-refutes-upper` | `log bound` | A lower bound on a difference uses a lower bound on the subtracted variable to refute upper bounds on x. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/int-implies-upper` | `log bound` | An integer row's upper bound propagates positive weaker upper-bound atoms. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/int-nonunit-pivot` | `log bound` | Solving a row for an integer variable with coefficient two gives a nonunit explanation multiplier. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/mixed-row-real-target` | `log bound` | A mixed row propagates a real bound from a fractional threshold and an integer premise through to_real. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/real-implies-lower` | `log bound` | A non-strict real lower bound propagates positive weaker lower-bound atoms. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/real-open-lower-refutes-upper` | `log bound` | An open bound on a row summand yields a strict real lower bound that refutes a closed upper bound at its endpoint. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/real-open-upper-refutes-lower` | `log bound` | A strict real upper bound refutes a closed lower bound at the same endpoint. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/real-three-summand-bound` | `log bound` | Three separate upper-bound premises propagate a bound on the whole real sum. | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/sum-with-disjunctive-bounds` | `log bound` | a lower bound on x + y rules out disjunctive upper bounds on x and y | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-implied-eq/antisymmetric-bounds` | `log implied-eq` | x <= y and y <= x imply x = y | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-implied-eq/uf-antisymmetric-bounds` | `log implied-eq` | f(x) <= x and x <= f(x) imply f(x) = x | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/doubled-difference-cycle` | `log cut` | a cycle of three doubled differences: each is at least 1 once divided by 2, and they sum to 0 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/equality-and-loose-bounds` | `log cut` | x = 4y and 1 <= x + 4z <= 3 leave 1 <= 4(y + z) <= 3: the cut rounds bounds that are not tight, through an equality with integer roots | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/even-term-equals-odd-application` | `log cut` | 2x = f(y) and f(y) = 3 sum to 2x = 3: the cut rounds a sum of two equalities over an application | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/multiple-of-three` | `log cut` | 3x - 3y lies strictly between two multiples of 3 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/odd-equals-even` | `log cut` | one equality atom as both premises of the cut: 2x + 2y = 2z + 1 has no integer solution | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/odd-even-sum` | `log cut` | 2x + 4y is even, so it is not 3 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/sum-of-equalities` | `log cut` | x + y = 3 and x - y = 2 sum to 2x = 5: the cut rounds a sum of premises, not one premise | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-cut/sum-of-strict-bounds` | `log cut` | 2 < x + y < 4 and 1 < x - y < 3 leave 2x = 5: the cut rounds a sum of bounds, and each bound alone has integer points | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-nla/application-factor` | `log nla` | 7 is not a product of an integer and a function value, both between 1 and 7 | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-nla/prime-product` | `log nla` | 7 is not a product of two integers between 1 and 7 | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-nla/square-seven` | `log nla` | 7 is not the square of an integer between 1 and 7 | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-arith/mod-above-divisor` | `log arith` | the remainder of x modulo 2 is asserted to exceed 1 | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-arith/negative-divisor` | `log arith` | the quotient by -3 times -3 is asserted to exceed x: the defining lemmas of div and mod by a negative numeral | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf/array-equality-chain` | `log euf` | A = B and B = C contradict A != C over arrays from Int to Int | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf/division-equality` | `log euf` | an equality lemma by transitivity through an integer division term | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf/equality-without-integer-root` | `log euf` | 3y = 12x and 3 = 3y give 3 = 12x, an equality no integer satisfies: the lemma concludes an atom the verified checker reads as false | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf/int-transitive-chain` | `log euf` | x = y and y = z contradict x != z over Int | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/argument-chain` | `log euf cc` | x = y and y = z give f(x) = f(z): the arguments are equal by transitivity, through no literal of the lemma | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/binary-congruence` | `log euf cc` | x = y gives g(x, z) = g(y, z) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/boolean-arguments` | `log euf cc` | p = q gives f(p) = f(q) for a Bool argument: one lemma from p and q both true, one from both false | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/equality-atoms` | `log euf cc` | a congruence of = over two equality atoms: x = e0 gives (x = e1) = (e0 = e1), Z3's Ackermann lemma (six cells cannot take seven distinct values) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/equality-atoms-over-int` | `log euf cc` | a congruence of = over two equality atoms of Int terms: f(x) = e0 gives (f(x) = e1) = (e0 = e1), Z3's Ackermann lemma (six applications cannot take seven distinct values) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/equality-atoms-without-premise` | `log euf cc` | a congruence of = over two equality atoms logged without its premise: f(x0) = f(x1) is asserted, so Z3 leaves (not (= (f x0) (f x1))) out of the clause and keeps it in the hint (eight applications, two asserted equal to a third, cannot take seven distinct values) | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/nested-congruence` | `log euf cc` | x = y gives f(f(x)) = f(f(y)): two congruences in one lemma, the second through the first | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/select-equal-arrays` | `log euf cc` | A = B gives (select A x) = (select B x) by congruence in the array argument | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/select-index` | `log euf cc` | i = j gives (select A i) = (select A j) by congruence | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/sort-congruence` | `log euf cc` | a = b gives f(a) = f(b) for a function from an uninterpreted sort to itself | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/sort-ite-branches` | `log euf cc` | a = b over an uninterpreted sort gives ((ite p a b) = b) = ((ite p a b) = a): a congruence of the equality itself, no function applied | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-comm/equality-argument` | `log euf comm` | (= x y) and (= y x) are congruent only up to commutativity | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-comm/equality-argument-beside-a-premise` | `log euf comm` | z = x gives g(x = y, z) = g(y = x, x): the Bool arguments are equal up to commutativity, the Int arguments by the premise | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-comm/swapped-equalities` | `log euf comm` | equalities over an uninterpreted sort with swapped sides | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-array/extensionality-after-write` | `log array` | extensionality: an array with the value it holds written again is the same array | aimed | 1/3 | 3/3 | 4 classes, meets |
| `log-array/extensionality-over-a-sort` | `log array` | extensionality over declared sorts: an array with the element it holds written again is the same array | aimed | 0/2 | 2/2 | 3 classes, meets |
| `log-array/select-at-either-index` | `log array` | a read of a store is the value written or the element below it, by a case split on the index | aimed | 2/2 | 2/2 | 4 classes, meets |
| `log-array/select-of-stored-array` | `log array` | reading back the index just written by a store gives another value | aimed | 1/1 | 1/1 | 2 classes, meets |
| `log-datatype/cyclic-list` | `log datatype` | a list is not its own tail (acyclicity) | aimed | 0/1 | 0/1 | meets |
| `log-datatype/tester-and-constructor` | `log datatype` | a cons is not nil | aimed | 0/2 | 0/2 | meets |
| `log-inst/array-binding` | `log inst` | an array binding is substituted beneath store in the instantiated predicate argument | aimed | 0/1 | 0/1 | meets |
| `log-inst/boolean-witness` | `log inst` | a two-term E-matching pattern supplies one binding from each trigger | aimed | 0/1 | 0/1 | meets |
| `log-inst/equality-trigger` | `log inst` | the trigger occurs in a ground equality and the conflict uses an equivalent predicate argument | aimed | 0/1 | 0/1 | meets |
| `log-inst/mbqi-false-instance` | `log inst` | MBQI binds the bound itself and the substituted arithmetic body simplifies to false | aimed | 0/1 | 0/1 | meets |
| `log-inst/mbqi-then-ematch` | `log inst` | a positive-value MBQI instance creates a ground application reused by a generation-one E-match for the nonpositive bound | aimed | 0/2 | 0/2 | meets |
| `log-inst/mixed-binders` | `log inst` | an inferred trigger supplies two bindings of different sorts in binder order | aimed | 0/1 | 0/1 | meets |
| `log-inst/negative-exists` | `log inst` | a negated existential becomes a universal with a negative predicate body | aimed | 0/1 | 0/1 | meets |
| `log-inst/nested-uf-equality` | `log inst` | a nested function trigger instantiates an equality over an uninterpreted sort | aimed | 0/1 | 0/1 | meets |
| `log-inst/one-instance` | `log inst` | the instance P(3) of a universal formula | aimed | 0/1 | 0/1 | meets |
| `log-inst/real-bound` | `log inst` | E-matching binds a Real term and instantiates a negated arithmetic bound | aimed | 0/1 | 0/1 | meets |
| `log-bv/addition-carry-output` | `log bv` | the high sum-bit alias contains a carry forced by the low two bits | aimed | 0/2 | 0/2 | meets |
| `log-bv/complement-bit-alias` | `log bv` | bit2bool of a complemented vector aliases the negated bit already installed by bit blasting | aimed | 0/1 | 0/1 | meets |
| `log-bv/int-to-bv-parity` | `log bv` | a parity contradiction triggers the integer-to-vector bridge; the sampled units give its weighted sum and modular reduction, not its per-bit definitions | aimed | 0/1 | 0/1 | meets |
| `log-bv/one-bit-slices` | `log bv` | equal 1-bit slices of two 1-bit vectors that an uninterpreted function separates | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-bv/signed-order` | `log bv` | signed comparator definitions relate the sign bits to a reversed strict bound | aimed | 0/1 | 0/1 | meets |
| `log-bv/three-summand-parity` | `log bv` | an explicit low bit of a three-summand addition is linked to the nested parity circuit | aimed | 0/1 | 0/1 | meets |
| `log-bv/unsigned-multiply-overflow` | `log bv` | the primitive unsigned multiply no-overflow predicate is defined by its bit circuit | aimed | 0/1 | 0/1 | meets |
| `log-bv/unsigned-order` | `log bv` | unsigned comparator definitions for a non-strict bound and a reversed strict bound | aimed | 0/1 | 0/1 | meets |
| `log-bv/unsigned-remainder-bound` | `log bv` | the unsigned remainder magnitude axiom rules out reaching a nonzero symbolic divisor | aimed | 0/2 | 0/2 | meets |
| `log-bv/unsigned-vector-to-int` | `log bv` | the unsigned vector-to-integer axiom sums the three weighted input bits | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/addition-carry-bit` | `log bit2eq` | Fixed sum equality cites a high-bit gate that depends on a carry from the low bit. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/bitwise-equal-pair` | `log bit2eq` | two 2-bit vectors agree bit by bit but an uninterpreted function separates them | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-bit2eq/complement-polarity` | `log bit2eq` | Negated literals from bvnot match the opposite underlying bit assignments on the other vector. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/concat-shared-literals` | `log bit2eq` | Equal concatenations omit the identical SAT literals for their shared symbolic prefix from the hint. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/direct-disequality` | `log bit2eq` | The fixed equality conflicts with a direct vector disequality instead of an EUF application equality. | aimed | 0/1 | 1/1 | 1 classes, meets |
| `log-bit2eq/disjunctive-output-bits` | `log bit2eq` | The equality hint cites Boolean disjunction gates for output bits of bvor. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/fixed-and-slice-premises` | `log bit2eq` | Unit assignments fix the high bits before the agreeing low slices finish fixing both vectors. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/multi-bit-slice-premises` | `log bit2eq` | Multi-bit slice equalities provide bit agreement through eq2bit instead of single-bit slice equalities. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/sign-extension-repeated-literals` | `log bit2eq` | The sign-extension equality hint repeats the distinct sign-bit pair for two positions. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/symbolic-shift-output-bits` | `log bit2eq` | A shared symbolic shift amount yields nested AND and ITE gates in the output-bit equality explanation. | aimed | 0/1 | 0/1 | meets |
| `log-bit2eq/xor-output-bits` | `log bit2eq` | The equality hint cites Boolean equivalence gates with the polarity of bvxor outputs. | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/and-output-bit` | `log eq2bit` | a false conjunction output, lowered through De Morgan, conflicts with a true bit of the equal vector | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/complemented-operand` | `log eq2bit` | a vector equality transfers a complemented bit literal to the other operand | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/increment-carry` | `log eq2bit` | the bit transferred across an increment equality depends on the carry from the low bit | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/negated-summand` | `log eq2bit` | zero sum induces equality to a negated summand, transferring fixed bits through a two-bit carry into the high bit | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/or-output-bit` | `log eq2bit` | a true disjunction output transfers to a false bit of the equal vector | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/overlapping-slices` | `log eq2bit` | an equality of 2-bit slices contradicts a disequality of one of their bits | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/read-over-write` | `log eq2bit` | the array solver supplies an equality between the stored vector and the read, from which BV propagates a bit | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/repeated-sign-bit` | `log eq2bit` | the same sign bit propagates into two different positions of the equal sign-extended vector | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/shifted-bit-index` | `log eq2bit` | a zero-filled left-shift result relates input bit zero to output bit one | aimed | 0/1 | 0/1 | meets |
| `log-eq2bit/xor-output-bit` | `log eq2bit` | the propagated agreement relates an XOR gate output to one of its input bits | aimed | 0/1 | 0/1 | meets |
| `log-fpa/core-equality-non-nan` | `log fpa` | core equality of a symbolic float and a constructor is linked to their encoding and contradicts IEEE disequality outside NaN | aimed | 0/1 | 0/1 | meets |
| `log-fpa/from-ieee-bits` | `log fpa` | the raw bit-vector to_fp conversion builds a sign, exponent and significand with a non-normal exponent | aimed | 0/1 | 0/1 | meets |
| `log-fpa/infinity-numeral` | `log fpa` | activation ties a floating-point infinity numeral to its wrapper bits and reconstructed fp term | aimed | 0/1 | 0/1 | meets |
| `log-fpa/predicate-under-application` | `log fpa` | a non-root classification predicate retains binary clauses linking it to its encoding | aimed | 0/2 | 0/2 | meets |
| `log-fpa/rounding-mode-range` | `log fpa` | the rounding-mode sort constraint bounds the encoding of a symbolic mode excluded from all five constants | aimed | 0/1 | 0/1 | meets |
| `log-fpa/symmetric-eq` | `log fpa` | fp.eq is symmetric on non-NaN values | aimed | 0/1 | 0/1 | meets |
| `log-fpa/to-ieee-bits` | `log fpa` | the IEEE bit-vector conversion emits its result equation and NaN encoding side conditions | aimed | 0/2 | 0/2 | meets |
| `log-fpa/to-real-zero` | `log fpa` | the floating-point to Real conversion links either signed zero to rational zero | aimed | 0/2 | 0/2 | meets |
| `log-fpa/to-signed-bv-negative` | `log fpa` | the rounded signed conversion of negative one uses signed range checks and returns its two's-complement bits | aimed | 0/2 | 0/2 | meets |
| `log-fpa/to-unsigned-bv-zero` | `log fpa` | the rounded unsigned conversion introduces a bounded bit-vector result and an underspecified exceptional branch | aimed | 0/2 | 0/2 | meets |

</details>

<details>
<summary>First reason per rule and route that does not check</summary>

| Rule | Route | Reason |
|---|---|---|
| `asserted` | scripts | unsupported (exists-forall): quantified formulas: the Lean checker states quantifier-free formulas only |
| `hypothesis` | scripts | unsupported (bit-vector-comparator-gates): unsupported propositional operator: bvule |
| `lemma` | scripts | unsupported (array-extensionality-finite-index): unsupported propositional operator: array-ext |
| `mp` | scripts | unsupported (elim-unused-forall): quantified formulas: the Lean checker states quantifier-free formulas only |
| `unit-resolution` | scripts | unsupported (quantified-instances): quantified formulas: the Lean checker states quantifier-free formulas only |
| `and-elim` | scripts | unsupported (forall-conjunct): quantified formulas: the Lean checker states quantifier-free formulas only |
| `not-or-elim` | scripts | unsupported (exists-child): quantified formulas: the Lean checker states quantifier-free formulas only |
| `commutativity` | scripts | unsupported (swapped-array-extensionality-index): unsupported arithmetic operator: array-ext |
| `refl` | scripts | unsupported (negative-and): equisatisfiability (~): the Lean checker states equivalences only |
| `trans` | scripts | rejected (nested-plus-zero): incorrect trans premises or conclusion at node 11 |
| `trans*` | scripts | unsupported (bitvector-value-conflict): unsupported sort: BitVec(4) |
| `monotonicity` | scripts | rejected (nested-plus-zero): monotonicity requires matching heads and arities at node 10 |
| `rewrite` | scripts | unsupported (quantified-or): quantified formulas: the Lean checker states quantifier-free formulas only |
| `th-lemma arith` | scripts | unsupported (real-div-nonzero): nonlinear multiplication is supported over Int only: a product of Real terms is not certified |
| `th-lemma arith lp-linear` | scripts | unsupported (monomial-interval-premise): nonlinear multiplication is supported over Int only: a product of Real terms is not certified |
| `th-lemma array` | scripts | unsupported (as-array-select): unsupported array operator: as-array |
| `nnf-pos` | scripts | unsupported (drop-negative-label): equisatisfiability (~): the Lean checker states equivalences only |
| `nnf-neg` | scripts | unsupported (binary-and): equisatisfiability (~): the Lean checker states equivalences only |
| `sk` | scripts | unsupported (exists-bool-witness): equisatisfiability (~): the Lean checker states equivalences only |
| `mp~` | scripts | unsupported (exists-conjunct): equisatisfiability (~): the Lean checker states equivalences only |
| `quant-intro` | scripts | unsupported (exists-double-negation): quantified formulas: the Lean checker states quantifier-free formulas only |
| `proof-bind` | scripts | unsupported (exists-transitive-rewrite): quantified formulas: the Lean checker states quantifier-free formulas only |
| `quant-inst` | scripts | unsupported (boolean-binder): quantified formulas: the Lean checker states quantifier-free formulas only |
| `elim-unused` | scripts | unsupported (bool-body): quantified formulas: the Lean checker states quantifier-free formulas only |
| `der` | scripts | unsupported (cyclic-definitions): quantified formulas: the Lean checker states quantifier-free formulas only |
| `log tseitin ite-term` | scripts | unsupported (bitvector-extract): unsupported sort: BitVec(2) |
| `log tseitin ite-term` | verified | unsupported (bitvector-extract): unsupported sort: BitVec(4) |
| `log nla` | scripts | rejected (application-factor): the refutation uses a lemma of the nonlinear solver, which is not certified: nla |
| `log array` | scripts | unsupported (extensionality-after-write): unsupported arithmetic operator: array-ext |
| `log datatype` | scripts | unsupported (cyclic-list): the cut-out step is not valid SMT-LIB: b'(error "line 1 column 19: Invalid function declaration: unknown sort \'L\'")\n(error "line 2 column 30: unknown constant l")\n' |
| `log datatype` | verified | unsupported (cyclic-list): the cut-out step is not valid SMT-LIB: b'(error "line 1 column 19: Invalid function declaration: unknown sort \'L\'")\n(error "line 2 column 30: unknown constant l")\n' |
| `log inst` | scripts | unsupported (array-binding): the entry lists no literals: Z3 writes the clause of log inst inside its hint |
| `log inst` | verified | unsupported (array-binding): the entry lists no literals: Z3 writes the clause of log inst inside its hint |
| `log bv` | scripts | unsupported (addition-carry-output): unsupported sort: BitVec(1) |
| `log bv` | verified | unsupported (addition-carry-output): unsupported sort: BitVec(3) |
| `log bit2eq` | scripts | unsupported (addition-carry-bit): unsupported sort: BitVec(2) |
| `log bit2eq` | verified | unsupported (addition-carry-bit): unsupported operator: + |
| `log eq2bit` | scripts | unsupported (and-output-bit): unsupported sort: BitVec(3) |
| `log eq2bit` | verified | unsupported (and-output-bit): unsupported sort: BitVec(3) |
| `log fpa` | scripts | unsupported (core-equality-non-nan): the cut-out step is not valid SMT-LIB: b'(error "line 2 column 47: unknown constant bv_wrap ((_ FloatingPoint 3 3)) ")\n' |
| `log fpa` | verified | unsupported (core-equality-non-nan): the cut-out step is not valid SMT-LIB: b'(error "line 2 column 47: unknown constant bv_wrap ((_ FloatingPoint 3 3)) ")\n' |

</details>

Rules Z3 used that no row lists: `th-lemma arith lp-integer-lattice` (2), `th-lemma arith lp-integer-tighten` (9), `th-lemma arith lp-monomial-interval` (7), `th-lemma arith lp-monomial-substitute` (1), `th-lemma arith nla` (1), `th-lemma arith unsupported` (2), `th-lemma bv` (8), `th-lemma datatype` (16), `th-lemma fpa` (2).

### Rounds

| Round | Date | Revision | Scripts: ACCEPT | PARTIAL | FAIL | UNSUPPORTED | NO CASE | Verified: ACCEPT | UNSOUND | Note |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2026-12-14 | `7d7806360` | 28 | 1 | 0 | 10 | 14 | 4 | 0 | first measurement: 53 rules on two routes, 29 fixtures |
| 2 | 2026-12-14 | `5654d12e0` | 24 | 7 | 0 | 11 | 13 | 2 | 0 | rules split into classes of steps; 44 fixtures; array rows |
| 168 | 2026-12-15 | `6acb9c759` | 24 | 7 | 0 | 11 | 13 | 4 | 0 | verified checker: applications of uninterpreted functions are terms of the graph (five more classes check) |
| rule catalog | 2026-12-17 | `ac231ab3b` | 32 | 7 | 1 | 17 | 21 | 9 | 0 | one case directory per inference rule; clause-log rules split to sub-rules (Tseitin gates, euf cc/comm, cut, nla, datatype, inst, bv, fpa) |
| unit test directories | 2026-12-17 | `2d3be71c2` | 32 | 7 | 1 | 17 | 21 | 9 | 0 | one directory per unit test (input.smt2, test.json); catalog in data/proof_checker/catalog.json; steps chosen per test |
| targeted unit tests | 2026-12-17 | `8604daaaa` | 31 | 8 | 1 | 17 | 21 | 9 | 0 | every test's input is written for its rule; the 203 copies of 41 shared fixtures removed once targeted tests held their coverage and failure reasons |
| 169 | 2026-12-17 | `259f4460b` | 31 | 8 | 1 | 17 | 21 | 9 | 0 | z3check finds the conjunct of an input clause in an index of the conjuncts of its assertion, each answer checked, a key entered once per assertion and the index bounded by the key table; no certificate and no outcome changed |
| 170 | 2026-12-17 | `d3931a009` | 31 | 8 | 1 | 17 | 21 | 9 | 0 | z3check divides an integer atom by the gcd of its coefficients: log cut lemmas that round each premise, and the atoms Z3 divides; a new log euf test shows what the keys lose, a lemma that concludes an equality without an integer root |
| 171 | 2026-12-18 | `024fe3de6` | 31 | 8 | 1 | 17 | 21 | 10 | 0 | verified route: z3cert.py refutes a lemma that rounds a sum of its premises by splitting on atoms the input does not have (integer elimination over the equalities, a bound rounded through them, then branch and bound); no checker change |
| 172 | 2026-12-19 | `f2208b03b` | 31 | 8 | 1 | 17 | 21 | 10 | 0 | verified route: z3cert.py writes each LP of a Farkas query once as SMT-LIB text from the nonzero coefficients (scale: QF_LRA mode_cntrl normalizer 61.0 -> 1.2 s); no checker change, no outcome changed |
| 173 | 2026-12-19 | `2de011ea2` | 31 | 8 | 1 | 17 | 21 | 10 | 0 | the verified checker has a congruence step (c): log euf cc with applications checks on the verified route; the normalizer case search no longer ends in an exception |
| 174 | 2026-12-19 | `4b28c5b6b` | 31 | 8 | 1 | 17 | 21 | 13 | 0 | verified checker: integer div and mod by a numeral (graph nodes idiv and imod valued by Euclidean division; the quotient defined by its two bounds, the remainder a linear form) |
| 175 | 2026-12-19 | `689233cc7` | 31 | 8 | 1 | 17 | 21 | 13 | 0 | verified route: the normalizer's case search takes its decision from a heap of the unassigned variables instead of a pass over all of them (same decisions and certificates; scale) |
| 176 | 2026-12-19 | `13e339870` | 31 | 8 | 1 | 17 | 21 | 13 | 0 | z3check: the congruence step reads Bool arguments (one key, or both true or both false under the premises) |
| 177 | 2026-12-21 | `628677393` | 31 | 8 | 1 | 17 | 21 | 14 | 0 | z3cert.py reads uninterpreted sorts: a constant of a sort is an integer variable of its own, a function to a sort an integer-valued application |
| 178 | 2026-12-22 | `2d842a8cb` | 31 | 8 | 1 | 17 | 21 | 14 | 0 | z3cert.py: farkas eliminates over equalities (and at most one bound) instead of asking a z3 solver; no change to the checker or the certificate format |
| 179 | 2026-12-22 | `53acdbbd1` | 31 | 8 | 1 | 17 | 21 | 15 | 0 | verified route: array variables and select read as a sort of its own and an uninterpreted function (z3cert.py) |
| 180 | 2026-12-22 | `8f96e6af6` | 31 | 8 | 1 | 17 | 21 | 16 | 0 | z3check checks the read-over-write axioms of arrays (store read on the verified route) |
| 181 | 2026-12-22 | `a1faf0388` | 31 | 8 | 1 | 17 | 21 | 16 | 0 | the normalizer reads the input by raw z3 handles (from_z3 over z3core); every outcome is that of round 180 |
| 182 | 2026-12-23 | `bbf0171ee` | 32 | 7 | 1 | 17 | 21 | 17 | 0 | verified route: an input clause that Z3 simplified with a unit is the clause with the left-out literals put back, resolved against the units; the Lean Proof Checker cuts such a clause out with assertions that imply it together and have a model |
| 183 | 2026-12-23 | `205af137c` | 32 | 7 | 1 | 17 | 21 | 18 | 0 | products of Int terms are nodes of the verified checker (prod), with a step for an equality multiplied by a term (m): log nla / Int, binary |
| 184 | 2026-12-23 | `9321da5ec` | 32 | 7 | 1 | 17 | 21 | 18 | 0 | The normalizer finds the assertion of an input clause by marking keys upward from the clause's own instead of walking every candidate assertion (scale: sokoban.3.prop1 normalizer 3.35 -> 0.73 s; no outcome of a step or mutant changed) |
| 185 | 2026-12-23 | `eec8fd6ce` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | The verified route reads array extensionality: ((_ array-ext I) a b) is a builtin function of the array sort, and the normalizer asserts the instance of the lemma for two array terms of the input (log array: Bool unit and Bool binary are new classes) |
| 186 | 2026-12-23 | `f1e831b88` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | The verified route derives Z3's congruence of two equality atoms, (not (= a b)) or (= (= c a) (= c b)), from two linear lemmas, two tautologies and unit propagation, also when Z3 logged it without a premise that is true at level 0 (log euf cc: three new tests) |
| 187 | 2026-12-27 | `942e6d77b` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | Lemmas of difference logic are justified by a negative cycle of their bounds, without a z3 solver each (the normalizer of the verified route; no change to z3check) |
| 188 | 2026-12-27 | `cea27935b` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | The verified route reads an application that Z3's log spells another way ((f (+ 1 y)) for (f (+ y 1))) as the input's, and makes two spellings of one application in the input equal by a congruence step (log assume, the classes with applications: three new tests) |
| 189 | 2026-12-28 | `a03ef3a65` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | Recover logged assumptions simplified by read-over-write with checked array and congruence steps |
| 191 | 2026-12-28 | `5b35967a8` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | Verify assumptions with swapped Boolean ite arguments |
| 192 | 2026-12-28 | `ce27fb28a` | 31 | 8 | 1 | 17 | 21 | 18 | 0 | Verify double-negated formula branches in logged ite arguments |
| 194 | 2026-12-29 | `5ba718b6d` | 31 | 8 | 1 | 17 | 21 | 19 | 0 | Verify one-bit equality by lowering to Boolean equivalence |
| 195 | 2026-12-29 | `991e01c92` | 31 | 8 | 1 | 17 | 21 | 20 | 0 | Verify native two-bit bit2eq clauses |
| 197 | 2026-12-29 | `e18258c7f` | 31 | 8 | 1 | 17 | 21 | 21 | 0 | Verify propositional legacy asserted cut-outs from the proof DAG |
| 198 | 2026-12-29 | `f3b4c5536` | 31 | 8 | 1 | 17 | 21 | 21 | 0 | Expand legacy nnf-pos, nnf-neg, and sk fixtures; pin native proof shapes without changing checker coverage |
| 200 | 2026-12-30 | `25db19e48` | 31 | 8 | 1 | 17 | 21 | 22 | 0 | Verify propositional legacy unit resolution to a nonempty clause with one or two units. |
| 201 | 2026-12-30 | `35219d2ae` | 29 | 10 | 1 | 17 | 21 | 22 | 0 | Expand legacy hypothesis, lemma, and proof-bind Lean Proof Checker suites by ten aimed fixtures each; checker support is unchanged. |
| 203 | 2026-12-31 | `fc4632348` | 29 | 10 | 1 | 17 | 21 | 22 | 0 | Verify both polarities of legacy Boolean implication and conjunction assertions. |
| 204 | 2026-12-31 | `260995bfc` | 27 | 12 | 1 | 17 | 21 | 22 | 0 | Expand legacy LP linear, commutativity, and DER fixtures; check native branch shapes without checker changes. |
| 206 | 2026-12-31 | `a246e7862` | 27 | 12 | 1 | 17 | 21 | 22 | 0 | Verify both polarities of legacy Boolean equivalence and conditional assertions |
| 207 | 2026-12-31 | `630be731b` | 27 | 12 | 1 | 17 | 21 | 20 | 0 | Expand binder elimination, bit equality, and arithmetic bound suites |
| 209 | 2026-12-31 | `de3738232` | 27 | 12 | 1 | 17 | 21 | 21 | 0 | Verify mixed Int/Real bound propagation by lowering to_real to the same numeric value |
| 210 | 2026-12-31 | `861f3907d` | 27 | 12 | 1 | 17 | 21 | 20 | 0 | Expand the log bv, log eq2bit, and log fpa emitter suites without checker changes |
| 212 | 2027-01-01 | `7e034da04` | 27 | 12 | 1 | 17 | 21 | 20 | 0 | Verify propositional legacy unit resolution to false with one or two units. |
| 213 | 2027-01-01 | `74ee3fb17` | 27 | 12 | 2 | 16 | 21 | 19 | 0 | Expand the log inst, log tseitin and, and log tseitin iff emitter suites without checker changes |
| 215 | 2027-01-01 | `9add0d8d9` | 27 | 12 | 2 | 16 | 21 | 20 | 0 | Verify ternary Tseitin equivalence over Boolean-valued predicates |
| 216 | 2027-01-01 | `7246cdf6a` | 26 | 13 | 2 | 16 | 21 | 18 | 0 | Expand ITE and NOT Tseitin suites and record unit-reduction gaps |
| 218 | 2027-01-01 | `d9683c5b1` | 26 | 13 | 2 | 16 | 21 | 19 | 0 | Verify unit-reduced Tseitin clauses from checked hints and prior units |
| 219 | 2027-01-01 | `72353d8e4` | 25 | 14 | 2 | 16 | 21 | 19 | 0 | Expand OR Tseitin, negated-OR elimination, and quantifier-instantiation fixture suites; no checker changes |
| 221 | 2027-01-01 | `aad9652b8` | 25 | 14 | 2 | 16 | 21 | 19 | 0 | Verify positive and negated legacy Boolean XOR assertions |
| 222 | 2027-01-01 | `34e31c3a9` | 24 | 15 | 2 | 16 | 21 | 19 | 0 | Expand quant-intro, refl, and unhinted arithmetic emitter suites |
| 224 | 2027-01-01 | `2920dfa41` | 24 | 15 | 2 | 16 | 21 | 19 | 0 | Verify legacy Int and Real equality assertions using checked assumptions and RUP |
| 225 | 2027-01-02 | `e485e38cc` | 24 | 15 | 2 | 16 | 21 | 19 | 0 | Expand and check distinct legacy arithmetic proof paths |
| 226 | 2027-01-02 | `de0a445e1` | 24 | 15 | 2 | 16 | 21 | 19 | 0 | Partition CDCL arithmetic conflicts by shared linear variables; try small components first |
| 227 | 2027-01-02 | `61de1a590` | 24 | 15 | 2 | 16 | 21 | 19 | 0 | Verify native binary Int distinct assertions using checked assumptions and RUP |
| 228 | 2027-01-02 | `a1be81125` | 23 | 16 | 2 | 16 | 21 | 19 | 0 | Expand legacy array, transitivity, and true-axiom emitter suites; no checker changes |

<!-- lean-rules:end -->
