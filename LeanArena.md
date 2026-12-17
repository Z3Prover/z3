# Lean Arena: Z3 inference rules checked one step at a time

This report tracks which inference rules of Z3's proofs can be checked in Lean,
one proof step at a time, each rule with unit tests of its own. It complements
[`ArenaCertified.md`](https://github.com/Z3Prover/z3/blob/arena/ArenaCertified.md)
on the `arena` branch, which has one row per rewrite of Z3's rewriter (the
`rewrite` rule below, in detail). Three checkers appear in that report:

- **F\*** (Pulse): the checker of the arena work, written and proved in F\*.
- **Carcara**: an independent proof checker for the Alethe proof format, the
  format of the SMT solvers cvc5 and veriT; it is written in Rust at the
  Federal University of Minas Gerais (UFMG), <https://github.com/ufmg-smite/carcara>.
  The arena adapter translates Z3's rewrite proofs into Alethe and lets Carcara
  check them.
- **sea-arena-lean**: a Lean checker for arena proofs from the SeaHorn project,
  <https://github.com/seahorn/sea-arena-lean>.

The `ArenaCertified.md` column "Z3 Lean" is the Lean checker of this
repository. This report has one row per proof rule and checks it on two routes:

- **Scripts**: `lean/python/proof_to_lean.py` turns a certificate into a Lean
  proof with tactics, and Lean's kernel checks it. It reads both of Z3's proof
  formats: the legacy proof object of the smt core and the `sat.smt` clause log.
- **Verified checker**: `z3check` (`lean/Z3Checker`) is a checker proved sound
  in Lean and compiled; `lean/checker/z3cert.py` (not trusted) turns a clause
  log into its certificate. It reads clause logs only, over Booleans, integer
  difference logic, and linear real arithmetic, so it does not apply to the
  rules of the legacy proof object.

## How a rule is tested

The report is organized by inference rule, not by benchmark: a benchmark
certifies only the rules its proof happens to use, so counting benchmarks hides
the rules no benchmark reaches. The rows are a catalog of Z3's inference rules
(`lean/python/data/arena/catalog.json`): every rule kind of the legacy proof
object, a `th-lemma` per theory and hint, and every justification of the
`sat.smt` clause log that Z3's own proof checker knows (`src/sat/smt/*checker*`),
down to its sub-rule: a Tseitin clause per gate, an equality lemma by whether it
uses congruence (`cc`) or congruence up to commutativity (`comm`), an arithmetic
lemma per hint (`farkas`, `bound`, `implied-eq`, `cut`, `nla`), a bit-vector
lemma per hint, and so on.

The tests are data, kept apart from the code that runs them
(`lean/python/lean_arena.py`, `lean/python/test_proof_to_lean_arena.py`). Each
rule has its own unit tests, as each row of `ArenaCertified.md` has its own
rewrite fixture, and each unit test is a directory of its own,
`lean/python/data/arena/rules/SLUG/TEST/`, where `SLUG` is the rule's directory
(for example `log-tseitin-and` or `trans-star`):

- `input.smt2`: a standalone SMT-LIB script, declarations, assertions and
  `(check-sat)`, that Z3 answers unsat with a proof that uses the rule;
  `z3 input.smt2` runs it;
- `test.json`: the rule, what the input exercises, and what the test expects,
  `"expect": {route: {class: status}}`: the status each class of the rule's
  steps in this input must reach at least on the route `scripts` or
  `verified`, `ACCEPT` or `PARTIAL`.

A test fails when its input does not make Z3 use its rule, when a mutant is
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
theory lemma also assumes the literals of its hint that the log leaves out of
the clause (they are true before the search starts); a `rup` step assumes the
fewest earlier clauses from which it still follows by unit propagation; an
input clause (`assume`) keeps the one assertion that implies it. Both routes
read the same small input and clause log.

Within a rule, steps are split into classes by their shape. Each test checks
up to two steps per class of its own input, so that it stands alone. The steps
are real output of Z3, not hand-written proofs. A rule is only as well tested
as its tests: one ACCEPT does not mean that every instance of the rule checks.

## Reproduce

From `lean/python`, with the Python bindings of a Z3 build on `PYTHONPATH`, the
z3 executable on `PATH` or in `Z3_EXE`, and `z3check` built (`lake build
z3check` in `lean/`):

```text
python3 lean_arena.py run --round "<name>" --note "<what changed>"
python3 lean_arena.py record            # raise test.json expectations to what the run reached
python3 -m unittest test_proof_to_lean_arena
python3 -m unittest test_proof_to_lean_arena.TestLeanArena.test_log_euf_cc__unary_congruence
```

`run` checks every test, writes `lean/arena/results.json` (generated: the
report's data), appends the round to
`lean/arena/rounds.json`, and regenerates the part of this file between the
`lean-rules` markers, `doc/lean-arena/progress.svg`, and
`doc/lean-arena/progress.html`. `python3 lean_arena.py
report` regenerates them from the checked-in results. `record` writes the
ACCEPT and PARTIAL statuses of the last run into the tests' `test.json`, only
raising them unless `--lower` is given. The test module has one test per test
directory, `test_SLUG__TEST`; run as a module it checks every test in one
parallel campaign, run by id it checks only that test's input.

## Rules

<!-- lean-rules:start -->

Measured 2026-12-17 02:39 UTC on revision `2d3be71c2` with Z3 5.5.0 and Lean 4.34.0.

[![Z3 proof rules checked in Lean](doc/lean-arena/progress.svg)](doc/lean-arena/progress.html)

Each rule's unit tests are directories of their own, `lean/python/data/arena/rules/SLUG/TEST/` (an input, `input.smt2`, and what the test expects, `test.json`); within a rule, steps are split into classes by their shape: a rewrite by operator and theory, a theory lemma by arithmetic and size, a congruence by function, and so on. One core per class, clustered by group. The left half of a core is the scripts route, the right half the verified checker (dark gray where it does not apply); the small satellites on each side are the class's unit tests on that route; a dashed circle is a rule no test exercises yet. [`doc/lean-arena/progress.html`](doc/lean-arena/progress.html) is the same figure with hover details: a class's unit tests, their inputs and outcomes on both routes, and the reason a step does not check. GitHub shows HTML files as source and SVG files as plain images, so download the HTML file and open it in a browser. It is self-contained and makes no network requests.

| Status | Scripts | Verified checker |
|---|---:|---:|
| ACCEPT | 32 | 9 |
| PARTIAL | 7 | 3 |
| FAIL | 1 | 4 |
| UNSUPPORTED | 17 | 8 |
| NO CASE | 21 | 10 |
| UNSOUND | 0 | 0 |
| not applicable | 0 | 44 |

Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. **PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the route does not handle the formulas or the rule yet (for example quantifiers, or integer division in the verified checker). **NO CASE**: no test makes Z3 use the rule yet, a gap of the catalog. **UNSOUND**: a mutant was accepted. The verified checker reads clause logs only, so it does not apply to the rules of the legacy proof object.

Coverage of the catalog: 57 of 78 inference rules have a unit test (219 tests); the scripts accept 32 of them, the verified checker 9 of the 34 clause-log rules.

Rules without a unit test (add one to `lean/python/data/arena/rules/SLUG/TEST/`): `goal` (`goal`), `iff-true` (`iff-true`), `iff-false` (`iff-false`), `distributivity` (`distributivity`), `intro-def` (`intro-def`), `apply-def` (`apply-def`), `hyper-res` (`hyper-res`), `rewrite*` (`rewrite-star`), `iff~` (`iff-oeq`), `pull-quant` (`pull-quant`), `push-quant` (`push-quant`), `log tseitin =>` (`log-tseitin-implies`), `log tseitin xor` (`log-tseitin-xor`), `log alldiff` (`log-alldiff`), `log bit2ne` (`log-bit2ne`), `log ne2bit` (`log-ne2bit`), `log bv2int` (`log-bv2int`), `log ff-pac` (`log-ff-pac`), `log smt` (`log-smt`), `log res` (`log-res`), `log cnf` (`log-cnf`).

Unit tests that do not meet their `test.json`: none.

### Assertions and lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `asserted` | an assertion of the input | 10/12 | PARTIAL | N/A | 40/46 (mutants rejected 39/39) | - | boolean-ite, clauses, contradiction, denied-or, distinct, equivalence, existential, iff-chain, implications, instance, ite-formula, negated-and, reals, skolem, two-instances, uf-reals, xor, xor-chain |
| `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 3/3 | ACCEPT | N/A | 9/9 (mutants rejected 5/5) | - | int-distinct, ite-term, real-ite, xor, xor-chain |
| `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 3/3 | ACCEPT | N/A | 9/9 (mutants rejected 5/5) | - | int-distinct, ite-term, real-ite, xor, xor-chain |
| `true-axiom` | proves true | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | division |
| `goal` | a goal of a tactic | - | NO CASE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Assertions and lemmas</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `asserted` | => | ACCEPT | N/A | 3 | clauses, implications |
| `asserted` | and | ACCEPT | N/A | 2 | contradiction, negated-and |
| `asserted` | atom over Bool | ACCEPT | N/A | 10 | boolean-ite, clauses, equivalence, iff-chain, implications, negated-and |
| `asserted` | atom over Int | ACCEPT | N/A | 8 | clauses, distinct, equivalence, instance, ite-formula, two-instances |
| `asserted` | atom over Real | ACCEPT | N/A | 4 | reals, uf-reals |
| `asserted` | distinct | ACCEPT | N/A | 1 | distinct |
| `asserted` | exists | UNSUPPORTED | N/A | 1 | existential |
| `asserted` | forall | UNSUPPORTED | N/A | 5 | existential, instance, skolem, two-instances |
| `asserted` | iff | ACCEPT | N/A | 4 | equivalence, iff-chain, xor |
| `asserted` | ite | ACCEPT | N/A | 2 | boolean-ite, ite-formula |
| `asserted` | or | ACCEPT | N/A | 3 | clauses, denied-or |
| `asserted` | xor | ACCEPT | N/A | 3 | xor, xor-chain |
| `hypothesis` | 1 hypothesis | ACCEPT | N/A | 4 | ite-term, real-ite, xor, xor-chain |
| `hypothesis` | 2 hypotheses | ACCEPT | N/A | 3 | int-distinct, ite-term, real-ite |
| `hypothesis` | 3+ hypotheses | ACCEPT | N/A | 2 | int-distinct |
| `lemma` | 1 hypothesis | ACCEPT | N/A | 4 | ite-term, real-ite, xor, xor-chain |
| `lemma` | 2 hypotheses | ACCEPT | N/A | 3 | int-distinct, ite-term, real-ite |
| `lemma` | 3+ hypotheses | ACCEPT | N/A | 2 | int-distinct |
| `true-axiom` | all | ACCEPT | N/A | 1 | division |

</details>

### Propositional reasoning

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `mp` | from p and p = q (or p => q), q | 1/6 | PARTIAL | N/A | 10/20 (mutants rejected 7/7) | - | array, contradiction, destructive-equality, difference-cycle, doubled, existential, int-distinct, parity, skolem, unused-variable |
| `unit-resolution` | resolves a clause with unit literals | 4/5 | PARTIAL | N/A | 12/13 (mutants rejected 12/12) | - | bounds, chain, clauses, congruence, denied-or, doubled, equivalence, two-instances |
| `and-elim` | a conjunct of a proved conjunction | 0/2 | PARTIAL | N/A | 4/6 (mutants rejected 4/4) | - | existential, int-distinct, quantified-and |
| `not-or-elim` | a negated disjunct of a denied disjunction | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | denied-or |
| `def-axiom` | a Tseitin clause of a Boolean connective | 7/7 | ACCEPT | N/A | 23/23 (mutants rejected 23/23) | - | boolean-ite, distinct, distributivity, iff-chain, int-distinct, ite-formula, ite-term, real-ite, skolem, xor, xor-chain |
| `iff-true` | from p, p = true | - | NO CASE | N/A | - | - | - |
| `iff-false` | from not p, p = false | - | NO CASE | N/A | - | - | - |
| `commutativity` | swaps the arguments of a commutative operator | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | doubled |
| `distributivity` | distributes one operator over another | - | NO CASE | N/A | - | - | - |
| `intro-def` | introduces a name for a term | - | NO CASE | N/A | - | - | - |
| `apply-def` | replaces a term by its introduced name | - | NO CASE | N/A | - | - | - |
| `hyper-res` | hyper-resolution (Horn clause solving) | - | NO CASE | N/A | - | - | - |

<details>
<summary>22 classes of steps in Propositional reasoning</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `mp` | via elim-unused | UNSUPPORTED | N/A | 1 | unused-variable |
| `mp` | via monotonicity | PARTIAL | N/A | 5 | difference-cycle, int-distinct, skolem |
| `mp` | via quant-intro | UNSUPPORTED | N/A | 5 | existential, skolem, unused-variable |
| `mp` | via rewrite | PARTIAL | N/A | 3 | contradiction, existential, parity |
| `mp` | via symm | ACCEPT | N/A | 1 | doubled |
| `mp` | via trans | PARTIAL | N/A | 5 | array, destructive-equality, difference-cycle, doubled, skolem |
| `unit-resolution` | 1 unit, to a clause | ACCEPT | N/A | 5 | clauses, denied-or, doubled |
| `unit-resolution` | 1 unit, to false | ACCEPT | N/A | 2 | chain, congruence |
| `unit-resolution` | 2 units, to a clause | ACCEPT | N/A | 1 | equivalence |
| `unit-resolution` | 2 units, to false | ACCEPT | N/A | 3 | bounds, denied-or, equivalence |
| `unit-resolution` | 3 units, to false | PARTIAL | N/A | 2 | doubled, two-instances |
| `and-elim` | atom over Int | PARTIAL | N/A | 5 | existential, int-distinct, quantified-and |
| `and-elim` | forall | UNSUPPORTED | N/A | 1 | quantified-and |
| `not-or-elim` | atom over Bool | ACCEPT | N/A | 2 | denied-or |
| `def-axiom` | and gate, negative | ACCEPT | N/A | 3 | distinct, int-distinct |
| `def-axiom` | distinct gate, negative | ACCEPT | N/A | 2 | distinct, int-distinct |
| `def-axiom` | iff gate, negative | ACCEPT | N/A | 4 | iff-chain, xor |
| `def-axiom` | iff gate, positive | ACCEPT | N/A | 4 | xor, xor-chain |
| `def-axiom` | ite gate, negative | ACCEPT | N/A | 4 | boolean-ite, ite-formula |
| `def-axiom` | or gate, positive | ACCEPT | N/A | 2 | distributivity, skolem |
| `def-axiom` | other | ACCEPT | N/A | 4 | ite-term, real-ite |
| `commutativity` | = over Int | ACCEPT | N/A | 1 | doubled |

</details>

### Equality

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `refl` | t = t | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | quantified-or |
| `symm` | from s = t, t = s | 2/2 | ACCEPT | N/A | 5/5 (mutants rejected 5/5) | - | chain, doubled, opposite-bounds |
| `trans` | from s = t and t = u, s = u | 2/2 | ACCEPT | N/A | 10/10 (mutants rejected 10/10) | - | clauses, difference-cycle, ite-term, skolem |
| `trans*` | transitivity along a chain of equalities | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | chain, store-select |
| `monotonicity` | congruence: equal arguments give equal applications | 10/14 | PARTIAL | N/A | 27/34 (mutants rejected 30/30) | - | array, array-extensionality, chain, clauses, congruence, difference-cycle, doubled, equivalence, int-distinct, ite-formula, ite-term, quantified-or, skolem, two-instances, uf-reals |

<details>
<summary>20 classes of steps in Equality</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `refl` | equivalence | UNSUPPORTED | N/A | 1 | quantified-or |
| `symm` | equality over Int | ACCEPT | N/A | 4 | chain, opposite-bounds |
| `symm` | equivalence | ACCEPT | N/A | 1 | doubled |
| `trans` | equality over Int | ACCEPT | N/A | 3 | difference-cycle, skolem |
| `trans` | equivalence | ACCEPT | N/A | 7 | clauses, difference-cycle, ite-term, skolem |
| `trans*` | equality over Int | ACCEPT | N/A | 2 | chain, store-select |
| `monotonicity` | + over Int | PARTIAL | N/A | 2 | skolem |
| `monotonicity` | <= over Int | ACCEPT | N/A | 3 | difference-cycle, skolem |
| `monotonicity` | = over Int | ACCEPT | N/A | 2 | array, doubled |
| `monotonicity` | => | ACCEPT | N/A | 1 | clauses |
| `monotonicity` | >= over Int | ACCEPT | N/A | 1 | skolem |
| `monotonicity` | and | ACCEPT | N/A | 2 | int-distinct |
| `monotonicity` | function over Bool | ACCEPT | N/A | 1 | two-instances |
| `monotonicity` | function over Int | ACCEPT | N/A | 3 | chain, congruence, skolem |
| `monotonicity` | function over Real | ACCEPT | N/A | 1 | uf-reals |
| `monotonicity` | iff | ACCEPT | N/A | 1 | equivalence |
| `monotonicity` | ite over Int | ACCEPT | N/A | 1 | ite-formula |
| `monotonicity` | not | PARTIAL | N/A | 9 | clauses, equivalence, ite-formula, ite-term, skolem, uf-reals |
| `monotonicity` | or | PARTIAL | N/A | 6 | quantified-or, skolem, two-instances |
| `monotonicity` | select | UNSUPPORTED | N/A | 1 | array-extensionality |

</details>

### Rewriting

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 18/19 | PARTIAL | N/A | 68/71 (mutants rejected 68/68) | - | array, clauses, contradiction, denied-or, difference-cycle, distributivity, doubled, equivalence, implications, instance, ite-formula, ite-term, parity, quantified-or, real-combination, real-disjunction, real-ite, reals, skolem, store-select, tautology, two-instances, xor, xor-chain |
| `rewrite*` | several rewriter steps at once | - | NO CASE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Rewriting</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `rewrite` | * over Int | ACCEPT | N/A | 2 | skolem |
| `rewrite` | + over Int | ACCEPT | N/A | 5 | difference-cycle, doubled, skolem, two-instances |
| `rewrite` | - over Int | ACCEPT | N/A | 2 | difference-cycle |
| `rewrite` | < over Int | ACCEPT | N/A | 6 | clauses, equivalence, instance, ite-formula, ite-term |
| `rewrite` | < over Real | ACCEPT | N/A | 3 | real-disjunction, real-ite |
| `rewrite` | <= over Int | ACCEPT | N/A | 8 | clauses, difference-cycle, equivalence, instance, ite-formula, ite-term |
| `rewrite` | <= over Real | ACCEPT | N/A | 5 | real-disjunction, real-ite, reals |
| `rewrite` | = over Int | ACCEPT | N/A | 3 | array, doubled, parity |
| `rewrite` | => | ACCEPT | N/A | 3 | clauses, implications |
| `rewrite` | > over Int | ACCEPT | N/A | 6 | clauses, equivalence, ite-formula, ite-term |
| `rewrite` | > over Real | ACCEPT | N/A | 5 | real-combination, real-disjunction, real-ite, reals |
| `rewrite` | >= over Int | ACCEPT | N/A | 2 | instance, skolem |
| `rewrite` | >= over Real | ACCEPT | N/A | 1 | real-combination |
| `rewrite` | and | ACCEPT | N/A | 2 | contradiction, distributivity |
| `rewrite` | iff | ACCEPT | N/A | 1 | equivalence |
| `rewrite` | not | ACCEPT | N/A | 5 | equivalence, tautology, xor, xor-chain |
| `rewrite` | or | PARTIAL | N/A | 7 | denied-or, instance, quantified-or, real-disjunction, skolem, two-instances |
| `rewrite` | select | ACCEPT | N/A | 2 | array, store-select |
| `rewrite` | xor | ACCEPT | N/A | 3 | xor, xor-chain |

</details>

### Theory lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 4/4 | ACCEPT | N/A | 11/11 (mutants rejected 11/11) | - | clauses, division, equivalence, ite-formula, real-disjunction, real-ite, reals |
| `th-lemma arith bound` | a bound implied by other bounds | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | int-distinct |
| `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 3/3 | ACCEPT | N/A | 10/10 (mutants rejected 10/10) | - | division, doubled, int-distinct, real-ite, uf-reals |
| `th-lemma arith implied-eq` | an equality implied by arithmetic, for congruence | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | opposite-bounds |
| `th-lemma arith` | an arithmetic lemma without a hint | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | division |
| `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 2/2 | ACCEPT | N/A | 8/8 (mutants rejected 8/8) | - | clauses, division, real-bounds, real-combination |
| `th-lemma arith lp-linear` | a linear combination of the LP solver's explanation | 1/1 | ACCEPT | N/A | 3/3 (mutants rejected 3/3) | - | clauses, ite-term |
| `th-lemma array` | an array axiom: read over write, extensionality | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 1/1) | - | array-extensionality |

<details>
<summary>14 classes of steps in Theory lemmas</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `th-lemma arith farkas` | Bool, empty | ACCEPT | N/A | 2 | real-ite |
| `th-lemma arith farkas` | Int, binary | ACCEPT | N/A | 3 | equivalence, ite-formula |
| `th-lemma arith farkas` | Int, unit | ACCEPT | N/A | 3 | clauses, division |
| `th-lemma arith farkas` | Real, binary | ACCEPT | N/A | 3 | real-disjunction, reals |
| `th-lemma arith bound` | Int, unit | ACCEPT | N/A | 2 | int-distinct |
| `th-lemma arith triangle-eq` | Int, binary | ACCEPT | N/A | 4 | division, doubled |
| `th-lemma arith triangle-eq` | Int, ternary | ACCEPT | N/A | 3 | doubled, int-distinct |
| `th-lemma arith triangle-eq` | Real, binary | ACCEPT | N/A | 3 | real-ite, uf-reals |
| `th-lemma arith implied-eq` | Int, unit | ACCEPT | N/A | 1 | opposite-bounds |
| `th-lemma arith` | Int, binary | ACCEPT | N/A | 2 | division |
| `th-lemma arith lp-input` | Int, unit | ACCEPT | N/A | 4 | clauses, division |
| `th-lemma arith lp-input` | Real, unit | ACCEPT | N/A | 4 | real-bounds, real-combination |
| `th-lemma arith lp-linear` | Bool, empty | ACCEPT | N/A | 3 | clauses, ite-term |
| `th-lemma array` | Int, unit | UNSUPPORTED | N/A | 1 | array-extensionality |

</details>

### Quantifiers

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `nnf-pos` | negation normal form of a formula | 0/1 | UNSUPPORTED | N/A | 0/2 (mutants rejected 0/0) | - | skolem, unused-variable |
| `nnf-neg` | negation normal form of a negated formula | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | skolem |
| `sk` | Skolemization: an existential becomes a fresh function | 0/2 | UNSUPPORTED | N/A | 0/2 (mutants rejected 0/0) | - | existential, skolem |
| `mp~` | modus ponens over equisatisfiability (~) | 0/4 | UNSUPPORTED | N/A | 0/7 (mutants rejected 0/0) | - | existential, quantified-and, quantified-or, skolem, unused-variable |
| `iff~` | an equivalence is an equisatisfiability | - | NO CASE | N/A | - | - | - |
| `quant-intro` | rewrites under a binder | 0/2 | UNSUPPORTED | N/A | 0/5 (mutants rejected 0/0) | - | existential, tautology, unused-variable |
| `proof-bind` | a proof abstracted over bound variables | 0/1 | UNSUPPORTED | N/A | 0/4 (mutants rejected 0/0) | - | quantified-and, unused-variable |
| `quant-inst` | instantiates a universal formula | 0/2 | UNSUPPORTED | N/A | 0/3 (mutants rejected 0/0) | - | quantified-and, two-instances, unused-variable |
| `pull-quant` | pulls a quantifier out of a connective | - | NO CASE | N/A | - | - | - |
| `push-quant` | pushes a quantifier into a conjunction | - | NO CASE | N/A | - | - | - |
| `elim-unused` | drops unused bound variables | 0/2 | UNSUPPORTED | N/A | 0/3 (mutants rejected 0/0) | - | destructive-equality, tautology, unused-variable |
| `der` | destructive equality resolution | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | destructive-equality |

<details>
<summary>16 classes of steps in Quantifiers</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `nnf-pos` | forall | UNSUPPORTED | N/A | 2 | skolem, unused-variable |
| `nnf-neg` | exists | UNSUPPORTED | N/A | 1 | skolem |
| `sk` | exists, 1 variable | UNSUPPORTED | N/A | 1 | existential |
| `sk` | forall, 1 variable | UNSUPPORTED | N/A | 1 | skolem |
| `mp~` | via monotonicity | UNSUPPORTED | N/A | 1 | quantified-or |
| `mp~` | via nnf-pos | UNSUPPORTED | N/A | 4 | existential, quantified-and, skolem, unused-variable |
| `mp~` | via sk | UNSUPPORTED | N/A | 1 | existential |
| `mp~` | via trans | UNSUPPORTED | N/A | 1 | skolem |
| `quant-intro` | exists | UNSUPPORTED | N/A | 1 | existential |
| `quant-intro` | forall | UNSUPPORTED | N/A | 4 | existential, tautology, unused-variable |
| `proof-bind` | all | UNSUPPORTED | N/A | 4 | quantified-and, unused-variable |
| `quant-inst` | forall, 1 variable | UNSUPPORTED | N/A | 2 | quantified-and, unused-variable |
| `quant-inst` | forall, 2 variables | UNSUPPORTED | N/A | 1 | two-instances |
| `elim-unused` | forall, 1 variable | UNSUPPORTED | N/A | 2 | destructive-equality, tautology |
| `elim-unused` | forall, 2 variables | UNSUPPORTED | N/A | 1 | unused-variable |
| `der` | forall, 1 variable | UNSUPPORTED | N/A | 1 | destructive-equality |

</details>

### Clause log (sat.smt)

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Tests |
|---|---|---:|---|---|---|---|---|
| `log assume` | an input clause, implied by an assertion | 7/8 | PARTIAL | PARTIAL | 31/32 (mutants rejected 30/30) | 31/32 (mutants rejected 30/30) | bounds, chain, clauses, congruence, denied-or, distributivity, equivalence, ite-formula, real-bounds, real-disjunction, uf-reals |
| `log rup` | a clause that follows by unit propagation from earlier clauses | 5/5 | ACCEPT | ACCEPT | 17/17 (mutants rejected 17/17) | 17/17 (mutants rejected 17/17) | chain, clauses, congruence, denied-or, int-distinct, ite-term, opposite-bounds, real-ite |
| `log tseitin and` | a Tseitin clause of a conjunction | 2/2 | ACCEPT | ACCEPT | 3/3 (mutants rejected 0/0) | 3/3 (mutants rejected 0/0) | under-predicate |
| `log tseitin or` | a Tseitin clause of a disjunction | 2/2 | ACCEPT | ACCEPT | 3/3 (mutants rejected 0/0) | 3/3 (mutants rejected 0/0) | under-predicate |
| `log tseitin not` | a Tseitin clause of a negation used as a term | 2/2 | ACCEPT | ACCEPT | 2/2 (mutants rejected 2/2) | 2/2 (mutants rejected 2/2) | under-predicate |
| `log tseitin =>` | a Tseitin clause of an implication | - | NO CASE | NO CASE | - | - | - |
| `log tseitin xor` | a Tseitin clause of an exclusive or | - | NO CASE | NO CASE | - | - | - |
| `log tseitin iff` | a Tseitin clause of an equivalence (= over Bool) | 2/2 | ACCEPT | ACCEPT | 4/4 (mutants rejected 0/0) | 4/4 (mutants rejected 0/0) | under-disjunction |
| `log tseitin ite` | a Tseitin clause of a Boolean if-then-else | 2/2 | ACCEPT | ACCEPT | 4/4 (mutants rejected 0/0) | 4/4 (mutants rejected 0/0) | under-predicate |
| `log tseitin ite-term` | a Tseitin clause of a term if-then-else: (= (ite c a b) t) | 1/1 | ACCEPT | ACCEPT | 2/2 (mutants rejected 0/0) | 2/2 (mutants rejected 0/0) | ite-term |
| `log farkas` | a linear arithmetic lemma with Farkas coefficients | 9/9 | ACCEPT | PARTIAL | 24/24 (mutants rejected 24/24) | 23/24 (mutants rejected 24/24) | clauses, division, doubled, equivalence, int-distinct, ite-formula, ite-term, opposite-bounds, real-bounds, real-disjunction, real-ite, reals, uf-reals |
| `log bound` | a bound implied by other bounds | 2/2 | ACCEPT | ACCEPT | 2/2 (mutants rejected 2/2) | 2/2 (mutants rejected 2/2) | doubled, int-distinct |
| `log implied-eq` | an equality implied by arithmetic | 2/2 | ACCEPT | ACCEPT | 6/6 (mutants rejected 6/6) | 6/6 (mutants rejected 6/6) | doubled, opposite-bounds |
| `log cut` | an integer cut | 1/1 | ACCEPT | FAIL | 2/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | multiple-of-three, odd-even-sum |
| `log nla` | a nonlinear arithmetic lemma | 0/1 | FAIL | FAIL | 0/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | prime-product |
| `log arith` | an arithmetic lemma without a named hint | 1/1 | ACCEPT | UNSUPPORTED | 2/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | division |
| `log euf` | an equality lemma by transitivity, without congruence | 1/1 | ACCEPT | PARTIAL | 4/4 (mutants rejected 3/3) | 2/4 (mutants rejected 3/3) | division, ite-term |
| `log euf cc` | an equality lemma that uses congruence (cc) | 2/2 | ACCEPT | FAIL | 4/4 (mutants rejected 3/3) | 0/4 (mutants rejected 3/3) | array-extensionality, binary-congruence, uf-reals, unary-congruence |
| `log euf comm` | an equality lemma that uses congruence up to commutativity (comm) | 2/2 | ACCEPT | FAIL | 3/3 (mutants rejected 3/3) | 0/3 (mutants rejected 3/3) | equality-argument, swapped-equalities |
| `log alldiff` | a lemma of distinct: two of its arguments are equal | - | NO CASE | NO CASE | - | - | - |
| `log array` | an array axiom: read over write, extensionality | 1/1 | ACCEPT | UNSUPPORTED | 2/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | array-extensionality, store-select |
| `log datatype` | a datatype axiom: constructors, accessors, acyclicity | 0/2 | UNSUPPORTED | UNSUPPORTED | 0/5 (mutants rejected 0/0) | 0/5 (mutants rejected 0/0) | cyclic-list, tester-and-constructor |
| `log inst` | an instance of a universal formula | 0/1 | UNSUPPORTED | UNSUPPORTED | 0/1 (mutants rejected 0/0) | 0/1 (mutants rejected 0/0) | one-instance |
| `log bv` | a bit-vector lemma without a named hint | 0/1 | UNSUPPORTED | UNSUPPORTED | 0/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | equal-slices |
| `log bit2eq` | equal bits give equal bit-vectors | 0/1 | UNSUPPORTED | UNSUPPORTED | 0/2 (mutants rejected 0/0) | 0/2 (mutants rejected 0/0) | equal-slices |
| `log bit2ne` | a differing bit gives different bit-vectors | - | NO CASE | NO CASE | - | - | - |
| `log eq2bit` | equal bit-vectors have equal bits | 0/1 | UNSUPPORTED | UNSUPPORTED | 0/2 (mutants rejected 0/0) | 0/2 (mutants rejected 0/0) | equal-slices |
| `log ne2bit` | different bit-vectors differ in a bit | - | NO CASE | NO CASE | - | - | - |
| `log bv2int` | the integer value of a bit-vector | - | NO CASE | NO CASE | - | - | - |
| `log fpa` | a floating-point lemma | 0/1 | UNSUPPORTED | UNSUPPORTED | 0/2 (mutants rejected 0/0) | 0/2 (mutants rejected 0/0) | symmetric-eq |
| `log ff-pac` | a finite-field lemma | - | NO CASE | NO CASE | - | - | - |
| `log smt` | a lemma justified by Z3's smt core | - | NO CASE | NO CASE | - | - | - |
| `log res` | a resolution step | - | NO CASE | NO CASE | - | - | - |
| `log cnf` | a clause of the input's CNF conversion | - | NO CASE | NO CASE | - | - | - |

<details>
<summary>53 classes of steps in Clause log (sat.smt)</summary>

| Rule | Class | Scripts | Verified checker | Steps | Tests |
|---|---|---|---|---:|---|
| `log assume` | Bool, binary | ACCEPT | ACCEPT | 3 | clauses, denied-or |
| `log assume` | Bool, unit | PARTIAL | PARTIAL | 6 | clauses, denied-or, distributivity, equivalence |
| `log assume` | Int, binary | ACCEPT | ACCEPT | 5 | clauses, equivalence, ite-formula |
| `log assume` | Int, unit | ACCEPT | ACCEPT | 9 | bounds, chain, clauses, congruence, equivalence, ite-formula |
| `log assume` | Int, unit, with applications | ACCEPT | ACCEPT | 2 | chain, congruence |
| `log assume` | Real, binary | ACCEPT | ACCEPT | 1 | real-disjunction |
| `log assume` | Real, unit | ACCEPT | ACCEPT | 5 | real-bounds, real-disjunction, uf-reals |
| `log assume` | Real, unit, with applications | ACCEPT | ACCEPT | 1 | uf-reals |
| `log rup` | Bool, unit | ACCEPT | ACCEPT | 4 | clauses, denied-or, ite-term, real-ite |
| `log rup` | Int, binary | ACCEPT | ACCEPT | 2 | int-distinct |
| `log rup` | Int, unit | ACCEPT | ACCEPT | 7 | clauses, int-distinct, ite-term, opposite-bounds |
| `log rup` | Int, unit, with applications | ACCEPT | ACCEPT | 2 | chain, congruence |
| `log rup` | Real, unit | ACCEPT | ACCEPT | 2 | real-ite |
| `log tseitin and` | negative, binary | ACCEPT | ACCEPT | 2 | under-predicate |
| `log tseitin and` | positive, ternary | ACCEPT | ACCEPT | 1 | under-predicate |
| `log tseitin or` | negative, ternary | ACCEPT | ACCEPT | 1 | under-predicate |
| `log tseitin or` | positive, binary | ACCEPT | ACCEPT | 2 | under-predicate |
| `log tseitin not` | negative, binary | ACCEPT | ACCEPT | 1 | under-predicate |
| `log tseitin not` | positive, binary | ACCEPT | ACCEPT | 1 | under-predicate |
| `log tseitin iff` | negative, ternary | ACCEPT | ACCEPT | 2 | under-disjunction |
| `log tseitin iff` | positive, ternary | ACCEPT | ACCEPT | 2 | under-disjunction |
| `log tseitin ite` | negative, ternary | ACCEPT | ACCEPT | 2 | under-predicate |
| `log tseitin ite` | positive, ternary | ACCEPT | ACCEPT | 2 | under-predicate |
| `log tseitin ite-term` | positive, binary | ACCEPT | ACCEPT | 2 | ite-term |
| `log farkas` | Int, binary | ACCEPT | ACCEPT | 6 | doubled, int-distinct, opposite-bounds |
| `log farkas` | Int, binary, with applications | ACCEPT | ACCEPT | 2 | opposite-bounds |
| `log farkas` | Int, ternary | ACCEPT | ACCEPT | 3 | clauses, ite-term |
| `log farkas` | Int, unit | ACCEPT | ACCEPT | 3 | equivalence, ite-formula |
| `log farkas` | Int, wide | ACCEPT | PARTIAL | 3 | division, int-distinct |
| `log farkas` | Real, binary | ACCEPT | ACCEPT | 1 | reals |
| `log farkas` | Real, binary, with applications | ACCEPT | ACCEPT | 1 | uf-reals |
| `log farkas` | Real, ternary | ACCEPT | ACCEPT | 3 | real-bounds, real-ite |
| `log farkas` | Real, unit | ACCEPT | ACCEPT | 2 | real-disjunction |
| `log bound` | Int, binary | ACCEPT | ACCEPT | 1 | doubled |
| `log bound` | Int, unit | ACCEPT | ACCEPT | 1 | int-distinct |
| `log implied-eq` | Int, binary | ACCEPT | ACCEPT | 4 | doubled, opposite-bounds |
| `log implied-eq` | Int, binary, with applications | ACCEPT | ACCEPT | 2 | opposite-bounds |
| `log cut` | Int, binary | ACCEPT | FAIL | 2 | multiple-of-three, odd-even-sum |
| `log nla` | Int, binary | FAIL | FAIL | 2 | prime-product |
| `log arith` | Int, unit | ACCEPT | UNSUPPORTED | 2 | division |
| `log euf` | equalities | ACCEPT | PARTIAL | 4 | division, ite-term |
| `log euf cc` | equalities | ACCEPT | UNSUPPORTED | 1 | array-extensionality |
| `log euf cc` | with applications | ACCEPT | FAIL | 3 | binary-congruence, uf-reals, unary-congruence |
| `log euf comm` | equalities | ACCEPT | UNSUPPORTED | 2 | swapped-equalities |
| `log euf comm` | with applications | ACCEPT | FAIL | 1 | equality-argument |
| `log array` | Int, unit | ACCEPT | UNSUPPORTED | 2 | array-extensionality, store-select |
| `log datatype` | Bool, binary | UNSUPPORTED | UNSUPPORTED | 1 | tester-and-constructor |
| `log datatype` | Bool, unit | UNSUPPORTED | UNSUPPORTED | 4 | cyclic-list, tester-and-constructor |
| `log inst` | Bool, wide | UNSUPPORTED | UNSUPPORTED | 1 | one-instance |
| `log bv` | Bool, ternary | UNSUPPORTED | UNSUPPORTED | 2 | equal-slices |
| `log bit2eq` | Bool, wide | UNSUPPORTED | UNSUPPORTED | 2 | equal-slices |
| `log eq2bit` | Bool, ternary | UNSUPPORTED | UNSUPPORTED | 2 | equal-slices |
| `log fpa` | Bool, unit | UNSUPPORTED | UNSUPPORTED | 2 | symmetric-eq |

</details>

<details>
<summary>219 unit tests</summary>

One row per test directory `SLUG/TEST`. Scripts and verified checker: classes of the rule's steps in the test's input that reach ACCEPT, of those observed. `test.json`: the classes it expects, and whether the test meets them.

| Test | Rule | What it exercises | Scripts | Verified checker | `test.json` |
|---|---|---|---|---|---|
| `asserted/boolean-ite` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/clauses` | `asserted` | an assertion of the input | 4/4 | - | 4 classes, meets |
| `asserted/contradiction` | `asserted` | an assertion of the input | 1/1 | - | 1 classes, meets |
| `asserted/denied-or` | `asserted` | an assertion of the input | 1/1 | - | 1 classes, meets |
| `asserted/distinct` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/equivalence` | `asserted` | an assertion of the input | 3/3 | - | 3 classes, meets |
| `asserted/existential` | `asserted` | an assertion of the input | 0/2 | - | meets |
| `asserted/iff-chain` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/implications` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/instance` | `asserted` | an assertion of the input | 1/2 | - | 1 classes, meets |
| `asserted/ite-formula` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/negated-and` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/reals` | `asserted` | an assertion of the input | 1/1 | - | 1 classes, meets |
| `asserted/skolem` | `asserted` | an assertion of the input | 0/1 | - | meets |
| `asserted/two-instances` | `asserted` | an assertion of the input | 1/2 | - | 1 classes, meets |
| `asserted/uf-reals` | `asserted` | an assertion of the input | 1/1 | - | 1 classes, meets |
| `asserted/xor` | `asserted` | an assertion of the input | 2/2 | - | 2 classes, meets |
| `asserted/xor-chain` | `asserted` | an assertion of the input | 1/1 | - | 1 classes, meets |
| `hypothesis/int-distinct` | `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 2/2 | - | 2 classes, meets |
| `hypothesis/ite-term` | `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 2/2 | - | 2 classes, meets |
| `hypothesis/real-ite` | `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 2/2 | - | 2 classes, meets |
| `hypothesis/xor` | `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 1/1 | - | 1 classes, meets |
| `hypothesis/xor-chain` | `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 1/1 | - | 1 classes, meets |
| `lemma/int-distinct` | `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 2/2 | - | 2 classes, meets |
| `lemma/ite-term` | `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 2/2 | - | 2 classes, meets |
| `lemma/real-ite` | `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 2/2 | - | 2 classes, meets |
| `lemma/xor` | `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 1/1 | - | 1 classes, meets |
| `lemma/xor-chain` | `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 1/1 | - | 1 classes, meets |
| `true-axiom/division` | `true-axiom` | proves true | 1/1 | - | 1 classes, meets |
| `mp/array` | `mp` | from p and p = q (or p => q), q | 1/1 | - | 1 classes, meets |
| `mp/contradiction` | `mp` | from p and p = q (or p => q), q | 1/1 | - | 1 classes, meets |
| `mp/destructive-equality` | `mp` | from p and p = q (or p => q), q | 0/1 | - | meets |
| `mp/difference-cycle` | `mp` | from p and p = q (or p => q), q | 2/2 | - | 2 classes, meets |
| `mp/doubled` | `mp` | from p and p = q (or p => q), q | 2/2 | - | 2 classes, meets |
| `mp/existential` | `mp` | from p and p = q (or p => q), q | 0/2 | - | meets |
| `mp/int-distinct` | `mp` | from p and p = q (or p => q), q | 1/1 | - | 1 classes, meets |
| `mp/parity` | `mp` | from p and p = q (or p => q), q | 1/1 | - | 1 classes, meets |
| `mp/skolem` | `mp` | from p and p = q (or p => q), q | 0/3 | - | meets |
| `mp/unused-variable` | `mp` | from p and p = q (or p => q), q | 0/2 | - | meets |
| `unit-resolution/bounds` | `unit-resolution` | resolves a clause with unit literals | 1/1 | - | 1 classes, meets |
| `unit-resolution/chain` | `unit-resolution` | resolves a clause with unit literals | 1/1 | - | 1 classes, meets |
| `unit-resolution/clauses` | `unit-resolution` | resolves a clause with unit literals | 1/1 | - | 1 classes, meets |
| `unit-resolution/congruence` | `unit-resolution` | resolves a clause with unit literals | 1/1 | - | 1 classes, meets |
| `unit-resolution/denied-or` | `unit-resolution` | resolves a clause with unit literals | 2/2 | - | 2 classes, meets |
| `unit-resolution/doubled` | `unit-resolution` | resolves a clause with unit literals | 2/2 | - | 2 classes, meets |
| `unit-resolution/equivalence` | `unit-resolution` | resolves a clause with unit literals | 2/2 | - | 2 classes, meets |
| `unit-resolution/two-instances` | `unit-resolution` | resolves a clause with unit literals | 0/1 | - | meets |
| `and-elim/existential` | `and-elim` | a conjunct of a proved conjunction | 1/1 | - | 1 classes, meets |
| `and-elim/int-distinct` | `and-elim` | a conjunct of a proved conjunction | 1/1 | - | 1 classes, meets |
| `and-elim/quantified-and` | `and-elim` | a conjunct of a proved conjunction | 0/2 | - | meets |
| `not-or-elim/denied-or` | `not-or-elim` | a negated disjunct of a denied disjunction | 1/1 | - | 1 classes, meets |
| `def-axiom/boolean-ite` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/distinct` | `def-axiom` | a Tseitin clause of a Boolean connective | 2/2 | - | 2 classes, meets |
| `def-axiom/distributivity` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/iff-chain` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/int-distinct` | `def-axiom` | a Tseitin clause of a Boolean connective | 2/2 | - | 2 classes, meets |
| `def-axiom/ite-formula` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/ite-term` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/real-ite` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/skolem` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `def-axiom/xor` | `def-axiom` | a Tseitin clause of a Boolean connective | 2/2 | - | 2 classes, meets |
| `def-axiom/xor-chain` | `def-axiom` | a Tseitin clause of a Boolean connective | 1/1 | - | 1 classes, meets |
| `commutativity/doubled` | `commutativity` | swaps the arguments of a commutative operator | 1/1 | - | 1 classes, meets |
| `refl/quantified-or` | `refl` | t = t | 0/1 | - | meets |
| `symm/chain` | `symm` | from s = t, t = s | 1/1 | - | 1 classes, meets |
| `symm/doubled` | `symm` | from s = t, t = s | 1/1 | - | 1 classes, meets |
| `symm/opposite-bounds` | `symm` | from s = t, t = s | 1/1 | - | 1 classes, meets |
| `trans/clauses` | `trans` | from s = t and t = u, s = u | 1/1 | - | 1 classes, meets |
| `trans/difference-cycle` | `trans` | from s = t and t = u, s = u | 2/2 | - | 2 classes, meets |
| `trans/ite-term` | `trans` | from s = t and t = u, s = u | 1/1 | - | 1 classes, meets |
| `trans/skolem` | `trans` | from s = t and t = u, s = u | 2/2 | - | 2 classes, meets |
| `trans-star/chain` | `trans*` | transitivity along a chain of equalities | 1/1 | - | 1 classes, meets |
| `trans-star/store-select` | `trans*` | transitivity along a chain of equalities | 1/1 | - | 1 classes, meets |
| `monotonicity/array` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/array-extensionality` | `monotonicity` | congruence: equal arguments give equal applications | 0/1 | - | meets |
| `monotonicity/chain` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/clauses` | `monotonicity` | congruence: equal arguments give equal applications | 2/2 | - | 2 classes, meets |
| `monotonicity/congruence` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/difference-cycle` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/doubled` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/equivalence` | `monotonicity` | congruence: equal arguments give equal applications | 2/2 | - | 2 classes, meets |
| `monotonicity/int-distinct` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/ite-formula` | `monotonicity` | congruence: equal arguments give equal applications | 2/2 | - | 2 classes, meets |
| `monotonicity/ite-term` | `monotonicity` | congruence: equal arguments give equal applications | 1/1 | - | 1 classes, meets |
| `monotonicity/quantified-or` | `monotonicity` | congruence: equal arguments give equal applications | 0/1 | - | meets |
| `monotonicity/skolem` | `monotonicity` | congruence: equal arguments give equal applications | 3/6 | - | 6 classes, meets |
| `monotonicity/two-instances` | `monotonicity` | congruence: equal arguments give equal applications | 1/2 | - | 2 classes, meets |
| `monotonicity/uf-reals` | `monotonicity` | congruence: equal arguments give equal applications | 2/2 | - | 2 classes, meets |
| `rewrite/array` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `rewrite/clauses` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 4/4 | - | 4 classes, meets |
| `rewrite/contradiction` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/denied-or` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/difference-cycle` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 3/3 | - | 3 classes, meets |
| `rewrite/distributivity` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/doubled` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `rewrite/equivalence` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 5/5 | - | 5 classes, meets |
| `rewrite/implications` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/instance` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 3/4 | - | 3 classes, meets |
| `rewrite/ite-formula` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 3/3 | - | 3 classes, meets |
| `rewrite/ite-term` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 3/3 | - | 3 classes, meets |
| `rewrite/parity` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/quantified-or` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 0/1 | - | meets |
| `rewrite/real-combination` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `rewrite/real-disjunction` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 4/4 | - | 4 classes, meets |
| `rewrite/real-ite` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 3/3 | - | 3 classes, meets |
| `rewrite/reals` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `rewrite/skolem` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 4/4 | - | 4 classes, meets |
| `rewrite/store-select` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/tautology` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/1 | - | 1 classes, meets |
| `rewrite/two-instances` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 1/2 | - | 1 classes, meets |
| `rewrite/xor` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `rewrite/xor-chain` | `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 2/2 | - | 2 classes, meets |
| `th-lemma-arith-farkas/clauses` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/division` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/equivalence` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/ite-formula` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/real-disjunction` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/real-ite` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-farkas/reals` | `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-bound/int-distinct` | `th-lemma arith bound` | a bound implied by other bounds | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/division` | `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/doubled` | `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 2/2 | - | 2 classes, meets |
| `th-lemma-arith-triangle-eq/int-distinct` | `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/real-ite` | `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-triangle-eq/uf-reals` | `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-implied-eq/opposite-bounds` | `th-lemma arith implied-eq` | an equality implied by arithmetic, for congruence | 1/1 | - | 1 classes, meets |
| `th-lemma-arith/division` | `th-lemma arith` | an arithmetic lemma without a hint | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/clauses` | `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/division` | `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/real-bounds` | `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-input/real-combination` | `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/clauses` | `th-lemma arith lp-linear` | a linear combination of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-arith-lp-linear/ite-term` | `th-lemma arith lp-linear` | a linear combination of the LP solver's explanation | 1/1 | - | 1 classes, meets |
| `th-lemma-array/array-extensionality` | `th-lemma array` | an array axiom: read over write, extensionality | 0/1 | - | meets |
| `nnf-pos/skolem` | `nnf-pos` | negation normal form of a formula | 0/1 | - | meets |
| `nnf-pos/unused-variable` | `nnf-pos` | negation normal form of a formula | 0/1 | - | meets |
| `nnf-neg/skolem` | `nnf-neg` | negation normal form of a negated formula | 0/1 | - | meets |
| `sk/existential` | `sk` | Skolemization: an existential becomes a fresh function | 0/1 | - | meets |
| `sk/skolem` | `sk` | Skolemization: an existential becomes a fresh function | 0/1 | - | meets |
| `mp-oeq/existential` | `mp~` | modus ponens over equisatisfiability (~) | 0/2 | - | meets |
| `mp-oeq/quantified-and` | `mp~` | modus ponens over equisatisfiability (~) | 0/1 | - | meets |
| `mp-oeq/quantified-or` | `mp~` | modus ponens over equisatisfiability (~) | 0/1 | - | meets |
| `mp-oeq/skolem` | `mp~` | modus ponens over equisatisfiability (~) | 0/2 | - | meets |
| `mp-oeq/unused-variable` | `mp~` | modus ponens over equisatisfiability (~) | 0/1 | - | meets |
| `quant-intro/existential` | `quant-intro` | rewrites under a binder | 0/2 | - | meets |
| `quant-intro/tautology` | `quant-intro` | rewrites under a binder | 0/1 | - | meets |
| `quant-intro/unused-variable` | `quant-intro` | rewrites under a binder | 0/1 | - | meets |
| `proof-bind/quantified-and` | `proof-bind` | a proof abstracted over bound variables | 0/1 | - | meets |
| `proof-bind/unused-variable` | `proof-bind` | a proof abstracted over bound variables | 0/1 | - | meets |
| `quant-inst/quantified-and` | `quant-inst` | instantiates a universal formula | 0/1 | - | meets |
| `quant-inst/two-instances` | `quant-inst` | instantiates a universal formula | 0/1 | - | meets |
| `quant-inst/unused-variable` | `quant-inst` | instantiates a universal formula | 0/1 | - | meets |
| `elim-unused/destructive-equality` | `elim-unused` | drops unused bound variables | 0/1 | - | meets |
| `elim-unused/tautology` | `elim-unused` | drops unused bound variables | 0/1 | - | meets |
| `elim-unused/unused-variable` | `elim-unused` | drops unused bound variables | 0/1 | - | meets |
| `der/destructive-equality` | `der` | destructive equality resolution | 0/1 | - | meets |
| `log-assume/bounds` | `log assume` | an input clause, implied by an assertion | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/chain` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/clauses` | `log assume` | an input clause, implied by an assertion | 4/4 | 4/4 | 8 classes, meets |
| `log-assume/congruence` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/denied-or` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/distributivity` | `log assume` | an input clause, implied by an assertion | 0/1 | 0/1 | 2 classes, meets |
| `log-assume/equivalence` | `log assume` | an input clause, implied by an assertion | 3/3 | 3/3 | 6 classes, meets |
| `log-assume/ite-formula` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/real-bounds` | `log assume` | an input clause, implied by an assertion | 1/1 | 1/1 | 2 classes, meets |
| `log-assume/real-disjunction` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-assume/uf-reals` | `log assume` | an input clause, implied by an assertion | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/chain` | `log rup` | a clause that follows by unit propagation from earlier clauses | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/clauses` | `log rup` | a clause that follows by unit propagation from earlier clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/congruence` | `log rup` | a clause that follows by unit propagation from earlier clauses | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/denied-or` | `log rup` | a clause that follows by unit propagation from earlier clauses | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/int-distinct` | `log rup` | a clause that follows by unit propagation from earlier clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/ite-term` | `log rup` | a clause that follows by unit propagation from earlier clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-rup/opposite-bounds` | `log rup` | a clause that follows by unit propagation from earlier clauses | 1/1 | 1/1 | 2 classes, meets |
| `log-rup/real-ite` | `log rup` | a clause that follows by unit propagation from earlier clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-and/under-predicate` | `log tseitin and` | the conjunction is an argument of P, so it is a term with its own Tseitin clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-or/under-predicate` | `log tseitin or` | the disjunction is an argument of P, so it is a term with its own Tseitin clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-not/under-predicate` | `log tseitin not` | the negation is an argument of P, so it is a term with its own Tseitin clauses | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-iff/under-disjunction` | `log tseitin iff` | an equivalence of two arithmetic atoms under a disjunction | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite/under-predicate` | `log tseitin ite` | the Boolean if-then-else is an argument of P | 2/2 | 2/2 | 4 classes, meets |
| `log-tseitin-ite-term/ite-term` | `log tseitin ite-term` | a Tseitin clause of a term if-then-else: (= (ite c a b) t) | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/clauses` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/division` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 0/1 | 1 classes, meets |
| `log-farkas/doubled` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/equivalence` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/int-distinct` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 2/2 | 2/2 | 4 classes, meets |
| `log-farkas/ite-formula` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/ite-term` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/opposite-bounds` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 2/2 | 2/2 | 4 classes, meets |
| `log-farkas/real-bounds` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/real-disjunction` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/real-ite` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/reals` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-farkas/uf-reals` | `log farkas` | a linear arithmetic lemma with Farkas coefficients | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/doubled` | `log bound` | a bound implied by other bounds | 1/1 | 1/1 | 2 classes, meets |
| `log-bound/int-distinct` | `log bound` | a bound implied by other bounds | 1/1 | 1/1 | 2 classes, meets |
| `log-implied-eq/doubled` | `log implied-eq` | an equality implied by arithmetic | 1/1 | 1/1 | 2 classes, meets |
| `log-implied-eq/opposite-bounds` | `log implied-eq` | an equality implied by arithmetic | 2/2 | 2/2 | 4 classes, meets |
| `log-cut/multiple-of-three` | `log cut` | 3x - 3y lies strictly between two multiples of 3 | 1/1 | 0/1 | 1 classes, meets |
| `log-cut/odd-even-sum` | `log cut` | 2x + 4y is even, so it is not 3 | 1/1 | 0/1 | 1 classes, meets |
| `log-nla/prime-product` | `log nla` | 7 is not a product of two integers between 1 and 7 | 0/1 | 0/1 | meets |
| `log-arith/division` | `log arith` | an arithmetic lemma without a named hint | 1/1 | 0/1 | 1 classes, meets |
| `log-euf/division` | `log euf` | an equality lemma by transitivity, without congruence | 1/1 | 0/1 | 1 classes, meets |
| `log-euf/ite-term` | `log euf` | an equality lemma by transitivity, without congruence | 1/1 | 1/1 | 2 classes, meets |
| `log-euf-cc/array-extensionality` | `log euf cc` | an equality lemma that uses congruence (cc) | 1/1 | 0/1 | 1 classes, meets |
| `log-euf-cc/binary-congruence` | `log euf cc` | x = y gives g(x, z) = g(y, z) | 1/1 | 0/1 | 1 classes, meets |
| `log-euf-cc/uf-reals` | `log euf cc` | an equality lemma that uses congruence (cc) | 1/1 | 0/1 | 1 classes, meets |
| `log-euf-cc/unary-congruence` | `log euf cc` | x = y gives f(x) = f(y) | 1/1 | 0/1 | 1 classes, meets |
| `log-euf-comm/equality-argument` | `log euf comm` | (= x y) and (= y x) are congruent only up to commutativity | 1/1 | 0/1 | 1 classes, meets |
| `log-euf-comm/swapped-equalities` | `log euf comm` | equalities over an uninterpreted sort with swapped sides | 1/1 | 0/1 | 1 classes, meets |
| `log-array/array-extensionality` | `log array` | an array axiom: read over write, extensionality | 1/1 | 0/1 | 1 classes, meets |
| `log-array/store-select` | `log array` | an array axiom: read over write, extensionality | 1/1 | 0/1 | 1 classes, meets |
| `log-datatype/cyclic-list` | `log datatype` | a list is not its own tail (acyclicity) | 0/1 | 0/1 | meets |
| `log-datatype/tester-and-constructor` | `log datatype` | a cons is not nil | 0/2 | 0/2 | meets |
| `log-inst/one-instance` | `log inst` | the instance P(3) of a universal formula | 0/1 | 0/1 | meets |
| `log-bv/equal-slices` | `log bv` | bit-vector lemmas of slices | 0/1 | 0/1 | meets |
| `log-bit2eq/equal-slices` | `log bit2eq` | a and b agree on all bits, so h(a) = h(b) | 0/1 | 0/1 | meets |
| `log-eq2bit/equal-slices` | `log eq2bit` | equal slices have equal bits | 0/1 | 0/1 | meets |
| `log-fpa/symmetric-eq` | `log fpa` | fp.eq is symmetric on non-NaN values | 0/1 | 0/1 | meets |

</details>

<details>
<summary>First reason per rule and route that does not check</summary>

| Rule | Route | Reason |
|---|---|---|
| `asserted` | scripts | unsupported (existential): quantified formulas: the Lean checker states quantifier-free formulas only |
| `mp` | scripts | unsupported (destructive-equality): quantified formulas: the Lean checker states quantifier-free formulas only |
| `unit-resolution` | scripts | unsupported (two-instances): quantified formulas: the Lean checker states quantifier-free formulas only |
| `and-elim` | scripts | unsupported (quantified-and): quantified formulas: the Lean checker states quantifier-free formulas only |
| `refl` | scripts | unsupported (quantified-or): equisatisfiability (~): the Lean checker states equivalences only |
| `monotonicity` | scripts | unsupported (array-extensionality): unsupported term congruence at node 10 |
| `rewrite` | scripts | unsupported (instance): quantified formulas: the Lean checker states quantifier-free formulas only |
| `th-lemma array` | scripts | unsupported (array-extensionality): th-lemma without a replayable theory hint: array |
| `nnf-pos` | scripts | unsupported (skolem): equisatisfiability (~): the Lean checker states equivalences only |
| `nnf-neg` | scripts | unsupported (skolem): equisatisfiability (~): the Lean checker states equivalences only |
| `sk` | scripts | unsupported (existential): equisatisfiability (~): the Lean checker states equivalences only |
| `mp~` | scripts | unsupported (existential): quantified formulas: the Lean checker states quantifier-free formulas only |
| `quant-intro` | scripts | unsupported (existential): quantified formulas: the Lean checker states quantifier-free formulas only |
| `proof-bind` | scripts | unsupported (quantified-and): quantified formulas: the Lean checker states quantifier-free formulas only |
| `quant-inst` | scripts | unsupported (quantified-and): quantified formulas: the Lean checker states quantifier-free formulas only |
| `elim-unused` | scripts | unsupported (destructive-equality): quantified formulas: the Lean checker states quantifier-free formulas only |
| `der` | scripts | unsupported (destructive-equality): quantified formulas: the Lean checker states quantifier-free formulas only |
| `log assume` | scripts | unsupported (distributivity): no single assertion implies the input clause |
| `log assume` | verified | unsupported (distributivity): no single assertion implies the input clause |
| `log farkas` | verified | unsupported (division): unsupported operator: % |
| `log cut` | verified | rejected (multiple-of-three): the normalizer could not justify every step ({'a': 2, 'x': 1, 'r': 1, 'fail_reasons': {'cut lemma not justified': 1}}) |
| `log nla` | scripts | rejected (prime-product): the refutation uses a lemma of the nonlinear solver, which is not certified: nla |
| `log nla` | verified | rejected (prime-product): nonlinear product |
| `log arith` | verified | unsupported (division): unsupported operator: % |
| `log euf` | verified | unsupported (division): unsupported operator: / |
| `log euf cc` | verified | unsupported (array-extensionality): unsupported sort: Array(Int, Int) |
| `log euf comm` | verified | rejected (equality-argument): the normalizer could not justify every step ({'a': 1, 'x': 1, 'r': 1, 'fail_reasons': {'euf lemma not justified': 1}}) |
| `log array` | verified | unsupported (array-extensionality): unsupported sort: Array(Int, Int) |
| `log datatype` | scripts | unsupported (cyclic-list): the cut-out step is not valid SMT-LIB: b'(error "line 1 column 19: Invalid function declaration: unknown sort \'L\'")\n(error "line 2 column 30: unknown constant l")\n' |
| `log datatype` | verified | unsupported (cyclic-list): the cut-out step is not valid SMT-LIB: b'(error "line 1 column 19: Invalid function declaration: unknown sort \'L\'")\n(error "line 2 column 30: unknown constant l")\n' |
| `log inst` | scripts | unsupported (one-instance): the entry lists no literals: Z3 writes the clause of log inst inside its hint |
| `log inst` | verified | unsupported (one-instance): the entry lists no literals: Z3 writes the clause of log inst inside its hint |
| `log bv` | scripts | unsupported (equal-slices): unsupported sort: BitVec(1) |
| `log bv` | verified | unsupported (equal-slices): unsupported sort: BitVec(4) |
| `log bit2eq` | scripts | unsupported (equal-slices): unsupported sort: BitVec(4) |
| `log bit2eq` | verified | unsupported (equal-slices): unsupported sort: BitVec(4) |
| `log eq2bit` | scripts | unsupported (equal-slices): unsupported sort: BitVec(3) |
| `log eq2bit` | verified | unsupported (equal-slices): unsupported sort: BitVec(4) |
| `log fpa` | scripts | unsupported (symmetric-eq): the cut-out step is not valid SMT-LIB: b'(error "line 2 column 47: unknown constant bv_wrap ((_ FloatingPoint 3 3)) ")\n' |
| `log fpa` | verified | unsupported (symmetric-eq): the cut-out step is not valid SMT-LIB: b'(error "line 2 column 47: unknown constant bv_wrap ((_ FloatingPoint 3 3)) ")\n' |

</details>

### Rounds

| Round | Date | Revision | Scripts: ACCEPT | PARTIAL | FAIL | UNSUPPORTED | NO CASE | Verified: ACCEPT | UNSOUND | Note |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2026-12-14 | `7d7806360` | 28 | 1 | 0 | 10 | 14 | 4 | 0 | first measurement: 53 rules on two routes, 29 fixtures |
| 2 | 2026-12-14 | `5654d12e0` | 24 | 7 | 0 | 11 | 13 | 2 | 0 | rules split into classes of steps; 44 fixtures; array rows |
| 168 | 2026-12-15 | `6acb9c759` | 24 | 7 | 0 | 11 | 13 | 4 | 0 | verified checker: applications of uninterpreted functions are terms of the graph (five more classes check) |
| rule catalog | 2026-12-17 | `ac231ab3b` | 32 | 7 | 1 | 17 | 21 | 9 | 0 | one case directory per inference rule; clause-log rules split to sub-rules (Tseitin gates, euf cc/comm, cut, nla, datatype, inst, bv, fpa) |
| unit test directories | 2026-12-17 | `2d3be71c2` | 32 | 7 | 1 | 17 | 21 | 9 | 0 | one directory per unit test (input.smt2, test.json); catalog in data/arena/catalog.json; steps chosen per test |

<!-- lean-rules:end -->
