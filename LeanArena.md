# Lean Arena: Z3 proof rules checked one step at a time

This report tracks which rules of Z3's proofs can be checked in Lean, one proof
step at a time. It complements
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

A Z3 proof is a graph of steps, and every step is an instance of one rule.
For each rule, small SMT inputs (the fixtures in `lean/python/lean_arena.py`)
make Z3 write proofs that use it. A unit test takes one step out of such a
proof:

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

Up to three steps per rule are tested, from different fixtures where
possible. The steps are real output of Z3, not hand-written proofs. A rule is
only as well tested as its fixtures: one ACCEPT does not mean that every
instance of the rule checks.

## Reproduce

From `lean/python`, with the Python bindings of a Z3 build on `PYTHONPATH`, the
z3 executable on `PATH` or in `Z3_EXE`, and `z3check` built (`lake build
z3check` in `lean/`):

```text
python3 lean_arena.py run --round "<name>" --note "<what changed>"
python3 -m unittest test_proof_to_lean_arena
```

`run` checks every row, writes `lean/arena/results.json`, appends the round to
`lean/arena/rounds.json`, and regenerates the part of this file between the
`lean-rules` markers, `doc/lean-arena/progress.svg`, and
`doc/lean-arena/progress.html`. `python3 lean_arena.py
report` regenerates them from the checked-in results. The unit test fails when
a rule checks worse than in `results.json` on either route, or when any mutant
is accepted.

## Rules

<!-- lean-rules:start -->

Measured 2026-12-14 22:32 UTC on revision `8cef24df6` with Z3 5.5.0 and Lean 4.34.0.

[![Z3 proof rules checked in Lean](doc/lean-arena/progress.svg)](doc/lean-arena/progress.html)

Each rule is split into classes by the shape of the steps Z3 writes: a rewrite by operator and theory, a Tseitin axiom by gate, a theory lemma by hint, arithmetic and size, a congruence by function, and so on. One core per class, clustered by group. The left half of a core is the scripts route, the right half the verified checker (dark gray where it does not apply); the small satellites on each side are the class's unit tests on that route; a dashed circle is a rule no fixture exercises yet. [`doc/lean-arena/progress.html`](doc/lean-arena/progress.html) is the same figure with hover details: a class's unit tests, their fixtures and outcomes on both routes, and the reason a step does not check. GitHub shows HTML files as source and SVG files as plain images, so download the HTML file and open it in a browser. It is self-contained and makes no network requests.

| Status | Scripts | Verified checker |
|---|---:|---:|
| ACCEPT | 24 | 2 |
| PARTIAL | 7 | 5 |
| FAIL | 0 | 0 |
| UNSUPPORTED | 11 | 2 |
| NO FIXTURE | 13 | 2 |
| UNSOUND | 0 | 0 |
| not applicable | 0 | 44 |

Status: **ACCEPT**: every unit test of the rule checks and every mutant is rejected. **PARTIAL**: some unit tests check. **FAIL**: the route rejects them. **UNSUPPORTED**: the route does not handle the formulas or the rule yet (for example quantifiers, or uninterpreted functions in the verified checker). **NO FIXTURE**: no fixture makes Z3 use the rule yet. **UNSOUND**: a mutant was accepted. The verified checker reads clause logs only, so it does not apply to the rules of the legacy proof object.

### Assertions and lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `asserted` | an assertion of the input | 10/12 | PARTIAL | N/A | 19/22 (mutants rejected 18/18) | - | boolean-ite, clauses, contradiction, denied-or, distinct, equivalence, existential, iff-chain, implications, instance, ite-formula, negated-and, reals, skolem, two-instances, uf-reals, xor, xor-chain |
| `hypothesis` | a local hypothesis; checked inside the subproofs of the lemma row | 3/3 | ACCEPT | N/A | 6/6 (mutants rejected 2/2) | - | int-distinct, ite-term, real-ite, xor, xor-chain |
| `lemma` | discharges the hypotheses of a refutation; the unit test keeps its subproof | 3/3 | ACCEPT | N/A | 6/6 (mutants rejected 2/2) | - | int-distinct, ite-term, real-ite, xor, xor-chain |
| `true-axiom` | proves true | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | division |
| `goal` | a goal of a tactic | - | NO FIXTURE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Assertions and lemmas</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `asserted` | => | ACCEPT | N/A | 2 | clauses, implications |
| `asserted` | and | ACCEPT | N/A | 2 | contradiction, negated-and |
| `asserted` | atom over Bool | ACCEPT | N/A | 2 | equivalence, negated-and |
| `asserted` | atom over Int | ACCEPT | N/A | 2 | clauses, two-instances |
| `asserted` | atom over Real | ACCEPT | N/A | 2 | reals, uf-reals |
| `asserted` | distinct | ACCEPT | N/A | 1 | distinct |
| `asserted` | exists | UNSUPPORTED | N/A | 1 | existential |
| `asserted` | forall | UNSUPPORTED | N/A | 2 | instance, skolem |
| `asserted` | iff | ACCEPT | N/A | 2 | iff-chain, xor |
| `asserted` | ite | ACCEPT | N/A | 2 | boolean-ite, ite-formula |
| `asserted` | or | ACCEPT | N/A | 2 | clauses, denied-or |
| `asserted` | xor | ACCEPT | N/A | 2 | xor, xor-chain |
| `hypothesis` | 1 hypothesis | ACCEPT | N/A | 2 | xor, xor-chain |
| `hypothesis` | 2 hypotheses | ACCEPT | N/A | 2 | ite-term, real-ite |
| `hypothesis` | 3+ hypotheses | ACCEPT | N/A | 2 | int-distinct |
| `lemma` | 1 hypothesis | ACCEPT | N/A | 2 | xor, xor-chain |
| `lemma` | 2 hypotheses | ACCEPT | N/A | 2 | ite-term, real-ite |
| `lemma` | 3+ hypotheses | ACCEPT | N/A | 2 | int-distinct |
| `true-axiom` | all | ACCEPT | N/A | 1 | division |

</details>

### Propositional reasoning

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `mp` | from p and p = q (or p => q), q | 3/6 | PARTIAL | N/A | 6/10 (mutants rejected 3/3) | - | array, contradiction, destructive-equality, difference-cycle, doubled, existential, int-distinct, parity, skolem, unused-variable |
| `unit-resolution` | resolves a clause with unit literals | 4/5 | PARTIAL | N/A | 8/9 (mutants rejected 8/8) | - | bounds, chain, clauses, congruence, denied-or, doubled, equivalence, two-instances |
| `and-elim` | a conjunct of a proved conjunction | 1/2 | PARTIAL | N/A | 2/3 (mutants rejected 2/2) | - | existential, int-distinct, quantified-and |
| `not-or-elim` | a negated disjunct of a denied disjunction | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | denied-or |
| `def-axiom` | a Tseitin clause of a Boolean connective | 7/7 | ACCEPT | N/A | 13/13 (mutants rejected 13/13) | - | boolean-ite, distinct, distributivity, iff-chain, int-distinct, ite-formula, ite-term, real-ite, skolem, xor, xor-chain |
| `iff-true` | from p, p = true | - | NO FIXTURE | N/A | - | - | - |
| `iff-false` | from not p, p = false | - | NO FIXTURE | N/A | - | - | - |
| `commutativity` | swaps the arguments of a commutative operator | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | doubled |
| `distributivity` | distributes one operator over another | - | NO FIXTURE | N/A | - | - | - |
| `intro-def` | introduces a name for a term | - | NO FIXTURE | N/A | - | - | - |
| `apply-def` | replaces a term by its introduced name | - | NO FIXTURE | N/A | - | - | - |
| `hyper-res` | hyper-resolution (Horn clause solving) | - | NO FIXTURE | N/A | - | - | - |

<details>
<summary>22 classes of steps in Propositional reasoning</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `mp` | via elim-unused | UNSUPPORTED | N/A | 1 | unused-variable |
| `mp` | via monotonicity | ACCEPT | N/A | 2 | difference-cycle, int-distinct |
| `mp` | via quant-intro | UNSUPPORTED | N/A | 2 | existential, skolem |
| `mp` | via rewrite | ACCEPT | N/A | 2 | contradiction, parity |
| `mp` | via symm | ACCEPT | N/A | 1 | doubled |
| `mp` | via trans | PARTIAL | N/A | 2 | array, destructive-equality |
| `unit-resolution` | 1 unit, to a clause | ACCEPT | N/A | 2 | clauses, denied-or |
| `unit-resolution` | 1 unit, to false | ACCEPT | N/A | 2 | chain, congruence |
| `unit-resolution` | 2 units, to a clause | ACCEPT | N/A | 1 | equivalence |
| `unit-resolution` | 2 units, to false | ACCEPT | N/A | 2 | bounds, denied-or |
| `unit-resolution` | 3 units, to false | PARTIAL | N/A | 2 | doubled, two-instances |
| `and-elim` | atom over Int | ACCEPT | N/A | 2 | existential, int-distinct |
| `and-elim` | forall | UNSUPPORTED | N/A | 1 | quantified-and |
| `not-or-elim` | atom over Bool | ACCEPT | N/A | 2 | denied-or |
| `def-axiom` | and gate, negative | ACCEPT | N/A | 2 | distinct, int-distinct |
| `def-axiom` | distinct gate, negative | ACCEPT | N/A | 1 | distinct |
| `def-axiom` | iff gate, negative | ACCEPT | N/A | 2 | iff-chain, xor |
| `def-axiom` | iff gate, positive | ACCEPT | N/A | 2 | xor, xor-chain |
| `def-axiom` | ite gate, negative | ACCEPT | N/A | 2 | boolean-ite, ite-formula |
| `def-axiom` | or gate, positive | ACCEPT | N/A | 2 | distributivity, skolem |
| `def-axiom` | other | ACCEPT | N/A | 2 | ite-term, real-ite |
| `commutativity` | = over Int | ACCEPT | N/A | 1 | doubled |

</details>

### Equality

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `refl` | t = t | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | quantified-or |
| `symm` | from s = t, t = s | 2/2 | ACCEPT | N/A | 3/3 (mutants rejected 3/3) | - | chain, doubled, opposite-bounds |
| `trans` | from s = t and t = u, s = u | 2/2 | ACCEPT | N/A | 4/4 (mutants rejected 4/4) | - | clauses, difference-cycle, ite-term, skolem |
| `trans*` | transitivity along a chain of equalities | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | chain, store-select |
| `monotonicity` | congruence: equal arguments give equal applications | 11/14 | PARTIAL | N/A | 18/21 (mutants rejected 20/20) | - | array, array-extensionality, chain, clauses, congruence, difference-cycle, doubled, equivalence, int-distinct, ite-formula, ite-term, quantified-or, skolem, two-instances, uf-reals |

<details>
<summary>20 classes of steps in Equality</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `refl` | equivalence | UNSUPPORTED | N/A | 1 | quantified-or |
| `symm` | equality over Int | ACCEPT | N/A | 2 | chain, opposite-bounds |
| `symm` | equivalence | ACCEPT | N/A | 1 | doubled |
| `trans` | equality over Int | ACCEPT | N/A | 2 | difference-cycle, skolem |
| `trans` | equivalence | ACCEPT | N/A | 2 | clauses, ite-term |
| `trans*` | equality over Int | ACCEPT | N/A | 2 | chain, store-select |
| `monotonicity` | + over Int | PARTIAL | N/A | 2 | skolem |
| `monotonicity` | <= over Int | ACCEPT | N/A | 2 | difference-cycle, skolem |
| `monotonicity` | = over Int | ACCEPT | N/A | 2 | array, doubled |
| `monotonicity` | => | ACCEPT | N/A | 1 | clauses |
| `monotonicity` | >= over Int | ACCEPT | N/A | 1 | skolem |
| `monotonicity` | and | ACCEPT | N/A | 2 | int-distinct |
| `monotonicity` | function over Bool | ACCEPT | N/A | 1 | two-instances |
| `monotonicity` | function over Int | ACCEPT | N/A | 2 | chain, congruence |
| `monotonicity` | function over Real | ACCEPT | N/A | 1 | uf-reals |
| `monotonicity` | iff | ACCEPT | N/A | 1 | equivalence |
| `monotonicity` | ite over Int | ACCEPT | N/A | 1 | ite-formula |
| `monotonicity` | not | ACCEPT | N/A | 2 | clauses, ite-term |
| `monotonicity` | or | PARTIAL | N/A | 2 | quantified-or, two-instances |
| `monotonicity` | select | UNSUPPORTED | N/A | 1 | array-extensionality |

</details>

### Rewriting

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `rewrite` | one rewriter step; ArenaCertified.md breaks it down by rewrite (1,145 rows) | 18/19 | PARTIAL | N/A | 35/36 (mutants rejected 35/35) | - | array, clauses, contradiction, denied-or, difference-cycle, distributivity, doubled, equivalence, implications, instance, ite-formula, ite-term, parity, quantified-or, real-combination, real-disjunction, real-ite, reals, skolem, store-select, tautology, two-instances, xor, xor-chain |
| `rewrite*` | several rewriter steps at once | - | NO FIXTURE | N/A | - | - | - |

<details>
<summary>19 classes of steps in Rewriting</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `rewrite` | * over Int | ACCEPT | N/A | 2 | skolem |
| `rewrite` | + over Int | ACCEPT | N/A | 2 | doubled, two-instances |
| `rewrite` | - over Int | ACCEPT | N/A | 2 | difference-cycle |
| `rewrite` | < over Int | ACCEPT | N/A | 2 | clauses, ite-term |
| `rewrite` | < over Real | ACCEPT | N/A | 2 | real-disjunction, real-ite |
| `rewrite` | <= over Int | ACCEPT | N/A | 2 | clauses, ite-term |
| `rewrite` | <= over Real | ACCEPT | N/A | 2 | real-disjunction, real-ite |
| `rewrite` | = over Int | ACCEPT | N/A | 2 | array, parity |
| `rewrite` | => | ACCEPT | N/A | 2 | clauses, implications |
| `rewrite` | > over Int | ACCEPT | N/A | 2 | clauses, ite-formula |
| `rewrite` | > over Real | ACCEPT | N/A | 2 | real-combination, reals |
| `rewrite` | >= over Int | ACCEPT | N/A | 2 | instance, skolem |
| `rewrite` | >= over Real | ACCEPT | N/A | 1 | real-combination |
| `rewrite` | and | ACCEPT | N/A | 2 | contradiction, distributivity |
| `rewrite` | iff | ACCEPT | N/A | 1 | equivalence |
| `rewrite` | not | ACCEPT | N/A | 2 | tautology, xor |
| `rewrite` | or | PARTIAL | N/A | 2 | denied-or, quantified-or |
| `rewrite` | select | ACCEPT | N/A | 2 | array, store-select |
| `rewrite` | xor | ACCEPT | N/A | 2 | xor, xor-chain |

</details>

### Theory lemmas

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `th-lemma arith farkas` | linear arithmetic conflict with Farkas coefficients | 4/4 | ACCEPT | N/A | 8/8 (mutants rejected 8/8) | - | clauses, division, equivalence, ite-formula, real-disjunction, real-ite, reals |
| `th-lemma arith bound` | a bound implied by other bounds | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | int-distinct |
| `th-lemma arith triangle-eq` | x = y from x <= y and x >= y | 3/3 | ACCEPT | N/A | 6/6 (mutants rejected 6/6) | - | division, doubled, int-distinct, real-ite, uf-reals |
| `th-lemma arith implied-eq` | an equality implied by arithmetic, for congruence | 1/1 | ACCEPT | N/A | 1/1 (mutants rejected 1/1) | - | opposite-bounds |
| `th-lemma arith` | an arithmetic lemma without a hint | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | division |
| `th-lemma arith lp-input` | an input bound of the LP solver's explanation | 2/2 | ACCEPT | N/A | 4/4 (mutants rejected 4/4) | - | clauses, division, real-bounds, real-combination |
| `th-lemma arith lp-linear` | a linear combination of the LP solver's explanation | 1/1 | ACCEPT | N/A | 2/2 (mutants rejected 2/2) | - | clauses, ite-term |
| `th-lemma array` | an array axiom: read over write, extensionality | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 1/1) | - | array-extensionality |

<details>
<summary>14 classes of steps in Theory lemmas</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `th-lemma arith farkas` | Bool, empty | ACCEPT | N/A | 2 | real-ite |
| `th-lemma arith farkas` | Int, binary | ACCEPT | N/A | 2 | equivalence, ite-formula |
| `th-lemma arith farkas` | Int, unit | ACCEPT | N/A | 2 | clauses, division |
| `th-lemma arith farkas` | Real, binary | ACCEPT | N/A | 2 | real-disjunction, reals |
| `th-lemma arith bound` | Int, unit | ACCEPT | N/A | 2 | int-distinct |
| `th-lemma arith triangle-eq` | Int, binary | ACCEPT | N/A | 2 | division, doubled |
| `th-lemma arith triangle-eq` | Int, ternary | ACCEPT | N/A | 2 | doubled, int-distinct |
| `th-lemma arith triangle-eq` | Real, binary | ACCEPT | N/A | 2 | real-ite, uf-reals |
| `th-lemma arith implied-eq` | Int, unit | ACCEPT | N/A | 1 | opposite-bounds |
| `th-lemma arith` | Int, binary | ACCEPT | N/A | 2 | division |
| `th-lemma arith lp-input` | Int, unit | ACCEPT | N/A | 2 | clauses, division |
| `th-lemma arith lp-input` | Real, unit | ACCEPT | N/A | 2 | real-bounds, real-combination |
| `th-lemma arith lp-linear` | Bool, empty | ACCEPT | N/A | 2 | clauses, ite-term |
| `th-lemma array` | Int, unit | UNSUPPORTED | N/A | 1 | array-extensionality |

</details>

### Quantifiers

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `nnf-pos` | negation normal form of a formula | 0/1 | UNSUPPORTED | N/A | 0/2 (mutants rejected 0/0) | - | skolem, unused-variable |
| `nnf-neg` | negation normal form of a negated formula | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | skolem |
| `sk` | Skolemization: an existential becomes a fresh function | 0/2 | UNSUPPORTED | N/A | 0/2 (mutants rejected 0/0) | - | existential, skolem |
| `mp~` | modus ponens over equisatisfiability (~) | 0/4 | UNSUPPORTED | N/A | 0/5 (mutants rejected 0/0) | - | existential, quantified-and, quantified-or, skolem, unused-variable |
| `iff~` | an equivalence is an equisatisfiability | - | NO FIXTURE | N/A | - | - | - |
| `quant-intro` | rewrites under a binder | 0/2 | UNSUPPORTED | N/A | 0/3 (mutants rejected 0/0) | - | existential, tautology, unused-variable |
| `proof-bind` | a proof abstracted over bound variables | 0/1 | UNSUPPORTED | N/A | 0/2 (mutants rejected 0/0) | - | quantified-and, unused-variable |
| `quant-inst` | instantiates a universal formula | 0/2 | UNSUPPORTED | N/A | 0/3 (mutants rejected 0/0) | - | quantified-and, two-instances, unused-variable |
| `pull-quant` | pulls a quantifier out of a connective | - | NO FIXTURE | N/A | - | - | - |
| `push-quant` | pushes a quantifier into a conjunction | - | NO FIXTURE | N/A | - | - | - |
| `elim-unused` | drops unused bound variables | 0/2 | UNSUPPORTED | N/A | 0/3 (mutants rejected 0/0) | - | destructive-equality, tautology, unused-variable |
| `der` | destructive equality resolution | 0/1 | UNSUPPORTED | N/A | 0/1 (mutants rejected 0/0) | - | destructive-equality |

<details>
<summary>16 classes of steps in Quantifiers</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `nnf-pos` | forall | UNSUPPORTED | N/A | 2 | skolem, unused-variable |
| `nnf-neg` | exists | UNSUPPORTED | N/A | 1 | skolem |
| `sk` | exists, 1 variable | UNSUPPORTED | N/A | 1 | existential |
| `sk` | forall, 1 variable | UNSUPPORTED | N/A | 1 | skolem |
| `mp~` | via monotonicity | UNSUPPORTED | N/A | 1 | quantified-or |
| `mp~` | via nnf-pos | UNSUPPORTED | N/A | 2 | quantified-and, unused-variable |
| `mp~` | via sk | UNSUPPORTED | N/A | 1 | existential |
| `mp~` | via trans | UNSUPPORTED | N/A | 1 | skolem |
| `quant-intro` | exists | UNSUPPORTED | N/A | 1 | existential |
| `quant-intro` | forall | UNSUPPORTED | N/A | 2 | tautology, unused-variable |
| `proof-bind` | all | UNSUPPORTED | N/A | 2 | quantified-and, unused-variable |
| `quant-inst` | forall, 1 variable | UNSUPPORTED | N/A | 2 | quantified-and, unused-variable |
| `quant-inst` | forall, 2 variables | UNSUPPORTED | N/A | 1 | two-instances |
| `elim-unused` | forall, 1 variable | UNSUPPORTED | N/A | 2 | destructive-equality, tautology |
| `elim-unused` | forall, 2 variables | UNSUPPORTED | N/A | 1 | unused-variable |
| `der` | forall, 1 variable | UNSUPPORTED | N/A | 1 | destructive-equality |

</details>

### Clause log (sat.smt)

| Rule | What it proves | Classes accepted | Scripts | Verified checker | Unit tests, scripts | Unit tests, verified | Fixtures |
|---|---|---:|---|---|---|---|---|
| `log assume` | an input clause, implied by an assertion | 6/8 | PARTIAL | PARTIAL | 12/14 (mutants rejected 12/12) | 10/14 (mutants rejected 12/12) | bounds, chain, clauses, congruence, denied-or, distributivity, equivalence, ite-formula, real-bounds, real-disjunction, uf-reals |
| `log rup` | a clause that follows by unit propagation from earlier clauses | 5/5 | ACCEPT | PARTIAL | 10/10 (mutants rejected 10/10) | 8/10 (mutants rejected 10/10) | chain, clauses, congruence, denied-or, int-distinct, ite-term, opposite-bounds, real-ite |
| `log farkas` | a linear arithmetic lemma with Farkas coefficients | 9/9 | ACCEPT | PARTIAL | 16/16 (mutants rejected 16/16) | 12/16 (mutants rejected 16/16) | clauses, division, doubled, equivalence, int-distinct, ite-formula, ite-term, opposite-bounds, real-bounds, real-disjunction, real-ite, reals, uf-reals |
| `log bound` | a bound implied by other bounds | 2/2 | ACCEPT | ACCEPT | 2/2 (mutants rejected 2/2) | 2/2 (mutants rejected 2/2) | doubled, int-distinct |
| `log implied-eq` | an equality implied by arithmetic | 2/2 | ACCEPT | PARTIAL | 4/4 (mutants rejected 4/4) | 2/4 (mutants rejected 4/4) | doubled, opposite-bounds |
| `log cut` | an integer cut | - | NO FIXTURE | NO FIXTURE | - | - | - |
| `log arith` | an arithmetic lemma without a named hint | 1/1 | ACCEPT | UNSUPPORTED | 2/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | division |
| `log euf` | an equality (congruence) lemma | 2/2 | ACCEPT | PARTIAL | 4/4 (mutants rejected 4/4) | 1/4 (mutants rejected 4/4) | binary-congruence, congruence, division, ite-term |
| `log tseitin` | a Tseitin clause of a Boolean connective or ite | 1/1 | ACCEPT | ACCEPT | 2/2 (mutants rejected 0/0) | 2/2 (mutants rejected 0/0) | ite-term, real-ite |
| `log cnf` | a clause of the input's CNF conversion | - | NO FIXTURE | NO FIXTURE | - | - | - |
| `log array` | an array axiom: read over write, extensionality | 1/1 | ACCEPT | UNSUPPORTED | 2/2 (mutants rejected 2/2) | 0/2 (mutants rejected 2/2) | array-extensionality, store-select |

<details>
<summary>31 classes of steps in Clause log (sat.smt)</summary>

| Rule | Class | Scripts | Verified checker | Unit tests | Fixtures |
|---|---|---|---|---:|---|
| `log assume` | Bool, binary | ACCEPT | ACCEPT | 2 | clauses, denied-or |
| `log assume` | Bool, unit | PARTIAL | PARTIAL | 2 | distributivity, equivalence |
| `log assume` | Int, binary | ACCEPT | ACCEPT | 2 | equivalence, ite-formula |
| `log assume` | Int, unit | ACCEPT | ACCEPT | 2 | bounds, congruence |
| `log assume` | Int, unit, with applications | ACCEPT | UNSUPPORTED | 2 | chain, congruence |
| `log assume` | Real, binary | ACCEPT | ACCEPT | 1 | real-disjunction |
| `log assume` | Real, unit | ACCEPT | ACCEPT | 2 | real-bounds, uf-reals |
| `log assume` | Real, unit, with applications | UNSUPPORTED | UNSUPPORTED | 1 | uf-reals |
| `log rup` | Bool, unit | ACCEPT | ACCEPT | 2 | clauses, denied-or |
| `log rup` | Int, binary | ACCEPT | ACCEPT | 2 | int-distinct |
| `log rup` | Int, unit | ACCEPT | ACCEPT | 2 | ite-term, opposite-bounds |
| `log rup` | Int, unit, with applications | ACCEPT | UNSUPPORTED | 2 | chain, congruence |
| `log rup` | Real, unit | ACCEPT | ACCEPT | 2 | real-ite |
| `log farkas` | Int, binary | ACCEPT | ACCEPT | 2 | doubled, opposite-bounds |
| `log farkas` | Int, binary, with applications | ACCEPT | UNSUPPORTED | 2 | opposite-bounds |
| `log farkas` | Int, ternary | ACCEPT | ACCEPT | 2 | clauses, ite-term |
| `log farkas` | Int, unit | ACCEPT | ACCEPT | 2 | equivalence, ite-formula |
| `log farkas` | Int, wide | ACCEPT | PARTIAL | 2 | division, int-distinct |
| `log farkas` | Real, binary | ACCEPT | ACCEPT | 1 | reals |
| `log farkas` | Real, binary, with applications | ACCEPT | UNSUPPORTED | 1 | uf-reals |
| `log farkas` | Real, ternary | ACCEPT | ACCEPT | 2 | real-bounds, real-ite |
| `log farkas` | Real, unit | ACCEPT | ACCEPT | 2 | real-disjunction |
| `log bound` | Int, binary | ACCEPT | ACCEPT | 1 | doubled |
| `log bound` | Int, unit | ACCEPT | ACCEPT | 1 | int-distinct |
| `log implied-eq` | Int, binary | ACCEPT | ACCEPT | 2 | doubled, opposite-bounds |
| `log implied-eq` | Int, binary, with applications | ACCEPT | UNSUPPORTED | 2 | opposite-bounds |
| `log arith` | Int, unit | ACCEPT | UNSUPPORTED | 2 | division |
| `log euf` | equalities | ACCEPT | PARTIAL | 2 | division, ite-term |
| `log euf` | with applications | ACCEPT | UNSUPPORTED | 2 | binary-congruence, congruence |
| `log tseitin` | = gate | ACCEPT | ACCEPT | 2 | ite-term, real-ite |
| `log array` | Int, unit | ACCEPT | UNSUPPORTED | 2 | array-extensionality, store-select |

</details>

<details>
<summary>First reason per rule and route that does not check</summary>

| Rule | Route | Reason |
|---|---|---|
| `asserted` | scripts | unsupported (existential): quantified formulas: the Lean checker states quantifier-free formulas only |
| `mp` | scripts | unsupported (unused-variable): quantified formulas: the Lean checker states quantifier-free formulas only |
| `unit-resolution` | scripts | unsupported (two-instances): quantified formulas: the Lean checker states quantifier-free formulas only |
| `and-elim` | scripts | unsupported (quantified-and): quantified formulas: the Lean checker states quantifier-free formulas only |
| `refl` | scripts | unsupported (quantified-or): equisatisfiability (~): the Lean checker states equivalences only |
| `monotonicity` | scripts | rejected (skolem): monotonicity requires matching heads and arities at node 16 |
| `rewrite` | scripts | unsupported (quantified-or): quantified formulas: the Lean checker states quantifier-free formulas only |
| `th-lemma array` | scripts | unsupported (array-extensionality): th-lemma without a replayable theory hint: array |
| `nnf-pos` | scripts | unsupported (unused-variable): equisatisfiability (~): the Lean checker states equivalences only |
| `nnf-neg` | scripts | unsupported (skolem): equisatisfiability (~): the Lean checker states equivalences only |
| `sk` | scripts | unsupported (existential): equisatisfiability (~): the Lean checker states equivalences only |
| `mp~` | scripts | unsupported (quantified-or): quantified formulas: the Lean checker states quantifier-free formulas only |
| `quant-intro` | scripts | unsupported (existential): quantified formulas: the Lean checker states quantifier-free formulas only |
| `proof-bind` | scripts | unsupported (unused-variable): quantified formulas: the Lean checker states quantifier-free formulas only |
| `quant-inst` | scripts | unsupported (unused-variable): quantified formulas: the Lean checker states quantifier-free formulas only |
| `elim-unused` | scripts | unsupported (tautology): quantified formulas: the Lean checker states quantifier-free formulas only |
| `der` | scripts | unsupported (destructive-equality): quantified formulas: the Lean checker states quantifier-free formulas only |
| `log assume` | scripts | unsupported (distributivity): no single assertion implies the input clause |
| `log assume` | verified | unsupported (distributivity): no single assertion implies the input clause |
| `log rup` | verified | unsupported (congruence): unsupported operator: f |
| `log farkas` | verified | unsupported (opposite-bounds): unsupported operator: f |
| `log implied-eq` | verified | unsupported (opposite-bounds): unsupported operator: f |
| `log arith` | verified | unsupported (division): unsupported operator: % |
| `log euf` | verified | unsupported (division): unsupported operator: / |
| `log array` | verified | unsupported (store-select): unsupported sort: Array(Int, Int) |

</details>

### Rounds

| Round | Date | Revision | Scripts: ACCEPT | PARTIAL | FAIL | UNSUPPORTED | NO FIXTURE | Verified: ACCEPT | UNSOUND | Note |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2026-12-14 | `7d7806360` | 28 | 1 | 0 | 10 | 14 | 4 | 0 | first measurement: 53 rules on two routes, 29 fixtures |
| 2 | 2026-12-14 | `5654d12e0` | 24 | 7 | 0 | 11 | 13 | 2 | 0 | rules split into classes of steps; 44 fixtures; array rows |

<!-- lean-rules:end -->
