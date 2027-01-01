# NNF rule coverage on the F* build corpus

This report tracks proof checking of Z3's `nnf-pos` and `nnf-neg` steps
(`src/ast/normal_forms/nnf.cpp`) on the `inputs/fstar-build` corpus of the
`Z3Prover/bench` regression workflow. It covers which steps were left
pending, reduced reproducers, root causes, and the checker changes made in
response. The replay protocol itself is described in
[PROOF_CHECKING.md, "NNF certificate replay"](docs/PROOF_CHECKING.md#nnf-certificate-replay-sorted-route).

## Starting point

Bench run 52961736075 (checkers built from 98bd1ad48a) evaluated all 583 F*
query logs interactively. Cherry reported **41 pending NNF roots**
(31 `nnf-neg`, 10 `nnf-pos`) in 24 files. The OCaml checker, which bench
runs with `--definition-replay`, reported none in its readable output, but
it gave PARTIAL verdicts on the same queries.

Re-running the 24 files locally with the same checker binaries, a 10 s solver
timeout and diagnostics on (WSL, 900 s per file):

| checker / route | pending `nnf-pos` | pending `nnf-neg` |
|---|---|---|
| Cherry (default) | 10 | 31 |
| OCaml `--definition-replay` | 0 | 26 |

## Reduction method

Each pending root was located by its query index in the incremental log. The
log was truncated after that `check-sat` (keeping all earlier scopes, since
earlier `push`/`pop` and option commands affect the proof Z3 produces). Then a
ddmin pass removed top-level commands while the checker still reported
`obligation<TAB>nnf-neg` for the UNSAT answer. Proof shapes were inspected
with the Z3 Python API (rule names, Skolem step sizes measured as unfolded
expression trees).

## Root causes

### A. Cherry had no definition/Skolem replay (all 10 `nnf-pos`, 5 `nnf-neg`)

Reproducer: [`tools/nnf/bijection-skolem-chain.smt2`](tools/nnf/bijection-skolem-chain.smt2),
reduced from `queries-FStar.Bijection.smt2` query 9 (298 to 23 assertions).

The negated goal `¬∀x0..x5. (H ⇒ ∀x6. (H6 ⇒ ∀x7. ...))` is normalized by one
`nnf-neg` certificate with 57 entries, including **12 nested closed `sk`
steps** (`@x0!5`, ..., `@x11!16`), each Skolemizing the next inner
quantifier after the outer witnesses are substituted. The kernel's
epsilon route collects closed Skolem definitions only up to 4,096 unfolded
expression nodes, and some of these steps are larger. Their equations are
therefore not in the choice context, the inner `sk` entries fail, and the
root stays pending, together with the top-level `sk` and `quant-intro`
steps.

The OCaml checker certifies the query on `--definition-replay`
(`Z3.Checker.Main.check_definition`), which retries with the 8,192-node
closed Skolem context, the dependent Skolem context and binder elaboration,
each with its own soundness theorem. Cherry's entry point
(`Z3.Native.Cherry.check`) called only `check_document_epsilon`, so it never
reached those routes.

### B. Closed Skolem formulas beyond 8,192 nodes (26 `nnf-neg` on OCaml)

Every one of the 26 queries still pending on OCaml `--definition-replay` has
the same shape: no open (`f(x)`) Skolem function, no `intro-def`/`apply-def`
and no lambda. Instead each has closed `sk` steps whose formulas unfold past
the larger route's 8,192-node budget:

| file | query | closed `sk` | over 8,192 | largest (nodes) |
|---|---|---|---|---|
| FStar.Algebra.CommMonoid.Fold.Nested | 1 | 184 | 9 | 11,866 |
| FStar.Integers-1 | 26 | 32 | 11 | 89,708 |
| FStar.Math.Fermat-3 | 32 | 371 | 198 | 20,538 |
| FStar.Reflection.TermEq-1 | 58 | 18 | 16 | 1,328,104 |
| Pulse.Typing.Combinators-4 | 2 | 319 | 24 | 25,154 |
| PulseCore.IndirectionTheoryActions-2 | 3 | 384 | 158 | 28,726 |
| (20 more queries) | | | | 8,746 – 67,466 |

F* encodings nest guarded quantifiers deeply. Each Skolemization step repeats
the remaining body, so the unfolded size grows with depth even though the DAG
is small.

### C. Remaining residue

After the fixes below, 9 `nnf-neg` roots remain pending on OCaml, one in each of 9 queries:

* `FStar.Reflection.TermEq-1` q58: its closed Skolem formulas reach 1.3M
  unfolded nodes, beyond the new budget. Measuring the budget on the
  expression DAG instead of the unfolded tree would cover it, but the replay
  and substitution functions currently walk trees.
* 8 queries fit the new budget but stay pending. In most of them a top-level
  `quant-intro` (rewriting the goal `∀x. A ⇒ B` to `∀x. ¬A ∨ B` with
  conjunction flattening), the closed `sk` of its negation, and the `nnf-neg`
  root are all pending together. In `FStar.Integers-1` q27 only an `nnf-neg`
  root of shape `¬(∀.. ∧ ∀..)` is pending. These need a reduced reproducer
  and further analysis.

## Changes

1. **`Z3.Checker.DefinitionFallback`** (new, verified): `certified schema doc`
   is `Main.check_definition schema doc == RootCertified`, and
   `lemma_certified` reuses `Main.lemma_certified_definition`.
2. **Cherry** (`Z3.Native.Cherry`): `diagnose` applies the definition fallback
   to a pending document, as well as the finite-field fallback. `check` is now
   `diagnostic_result (diagnose ...)`. The fallback is gated: it runs only when
   some pending obligation is an NNF/quantifier (`QuantifierIntroduction`),
   `sk`, `intro-def` or `apply-def` step, so proofs pending for theory lemmas
   alone are not replayed again.
3. **Larger closed Skolem budget**: `Z3.Quantifier.SkolemReplay.max_formula`
   is raised from 8,192 to 131,072 unfolded nodes. This route runs only after
   the 4,096-node epsilon route left a proof pending, and it still promotes
   only pending verdicts. Its interface and soundness theorems do not depend
   on the bound. The extracted boundary test
   (`tools/test_independent_skolem_replay.ml`) now checks the new limit.
4. `checker_modules.json`: the Cherry closure grows from 278 to 354 modules
   (74 moved from `tests` to `modules`, plus the new module).

## Progress

The same 24 files, 10 s solver timeout, 900 s per file:

| checker | pending `nnf-pos` | pending `nnf-neg` | files fully ACCEPT |
|---|---|---|---|
| Cherry before | 10 | 31 | 0 |
| OCaml `--definition-replay` before | 0 | 26 | 8 |
| OCaml `--definition-replay` after (budget) | 0 | **9** | 14 |
| Cherry after (fallback + budget) | 0 | ≤ 9 * | 14 |

\* Cherry runs the same verified routes, so its residue matches OCaml's.

Cherry verdicts over these files went from 554 ACCEPT / 85 PARTIAL to
**576 ACCEPT / 38 PARTIAL**. `Fermat-3` and `TermEq-1` hit the 900 s limit in
both runs.

**Cost.** The extra replay runs only on pending proofs, but on those it is
expensive. On these NNF-heavy files Cherry's wall time grows 1.5–4× (for
example `Pulse.Checker.ST`: 21 s to 86 s; it is now ACCEPT instead of
PARTIAL). The bench workflow's 60 s per-file limit for interactive F* cases
may turn some of these into timeouts, so it should be revisited for Cherry.
The proof-rule unit tests and QF_FF inputs are unaffected.

## Prototype: Skolem witness annotations

Question: can Z3 annotate its `sk` inferences so that checking them is cheap?

**Producer.** With `nnf.sk_witnesses=true` the skolemizer
(`src/ast/normal_forms/nnf.cpp`) attaches its witness terms to each `sk` step
as AST parameters, one per bound variable starting with `(VAR 0)`:
`((_ sk y!0 x!1) (~ (exists ((x Int) (y Int)) ...) ...))`. The option is off by
default, so existing proofs are unchanged.

**Transport.** The Cherry and OCaml native readers expose the parameters
like `quant-inst` bindings. The marshaller counts annotated `sk` steps
(top level and inside NNF binder certificates) without changing the document.
Both checkers accept `--skolem-witnesses`, which sets the Z3 option, reports
`skolem_witnesses=N` with `--stats`, and enables the route below.

**Checker.** For a pending proof with annotated `sk` steps, the checker first
tries `Z3.Checker.SkolemFirst`, and only then the definition replay cascade.
SkolemFirst is the closed plus argument-dependent Skolem choice-context route
in the new verified module `Z3.Quantifier.SkolemOnce`, which builds each
context once and shares it between the elaborated re-check and the closure
coverage gate. `SkolemRoot.check_dependent` builds both contexts twice.
The soundness proof reuses the existing model-extension lemmas and depends only
on the contexts' ordering and input freshness.

### Where the time goes

OCaml, `Pulse.Checker.Match-2` query 1 (3,479 proof nodes, 58 closed Skolem
definitions), one dependent Skolem route (4.2 s):

| step | time |
|---|---|
| closed context (collect, order, eligibility, order check, input freshness) | 0.46 s |
| dependent context | 0.37 s |
| elaboration | 0.09 s |
| re-check of the elaborated document | 1.30 s |
| `root_covered` gate | 1.12 s |
| closures (both contexts rebuilt) | 0.83 s |

The base check is about 1.3 s, and the definition cascade runs it again before
reaching this route.

### Findings

* **The witnesses cannot yet skip matching.** `E.eligible`, the invariant of
  every certified Skolem definition, re-derives the definition with
  `SK.definition_of`. So within the current soundness proof, the annotation
  cannot replace matching. It only tells the checker which route to run.
  Matching, ordering and freshness together cost about 0.5 s here: 12% of the
  route.
* **Most of the cost is dispatch and duplication.** That is the base check
  repeated inside `check_definition`, strategies tried and failed in the
  cascade, and contexts rebuilt for the closure gate. SkolemOnce removes the
  rebuild.
* **Same proof, same answer, less time.** On Match-2 query 1, Cherry's check
  takes 12.8 s with annotations (base check, then SkolemFirst) against 17.6 s
  through the cascade. An earlier variant that ran SkolemFirst before the base
  check took 7.8 s, but it made proofs the base check already accepts slower. The OCaml checker certifies it with no replay option, in 3.3 s
  against 3.7 s with `--definition-replay`.
* **Not every pending proof is certified by this route.** The Bijection
  reproducer needs binder elaboration (`SkolemRoot.check_binder_selected`). The
  cascade still certifies it.
* **The annotations perturb Z3.** The parameterized `sk` declarations shift AST
  ids, so Z3's search and proofs differ. For example, Bijection query 14 has 16
  pending obligations instead of 6, and Euclid-3 has 8 proof checks instead of
  7. Per-query comparisons across the two modes are therefore noisy.

### 24-file run (Cherry, base check first, then SkolemFirst, then the cascade)

| mode | ACCEPT | PARTIAL | total check time | total wall time | timeouts |
|---|---|---|---|---|---|
| without witnesses | 576 | 38 | 2,659 s | 4,266 s | 2 |
| `--skolem-witnesses` | 578 | 36 | 2,906 s | 4,299 s | 2 |

OrdSet-3 becomes fully ACCEPT. Fold.Nested (100 → 65 s), Match-2 (22 → 14 s),
CanonCommSemiring-1, Typeclasses-1, AssertWithBinders-4, Main-2 and
Combinators-4 get faster. Bijection, Euclid-3, ST, Heap-1/-4, Action-3, Base-1
and IndirectionTheoryActions-2 get slower, because the route fails on some
pending proofs before the cascade runs, or because their proofs differ.

### What annotations need in order to pay off

1. Make annotated definitions first-class. Replace the `definition_of`
   round trip in `E.eligible` with a check of the supplied witnesses
   (substitution and injectivity), so no matching is needed.
2. Build one context, then dispatch by proof shape. Certify annotated `sk`
   steps inside the base check's epsilon route with no size budget, so the
   proof is checked once instead of base check plus re-check.
3. Share expressions (ids or hash-consing). Equality on unfolded trees
   dominates large formulas; this would cover `TermEq-1` q58.
4. Emit the witness declarations without perturbing ids, or accept the
   perturbation and turn the option on by default.

## Next steps

* Reduce and analyse the 8 within-budget residual queries (category C).
* Bound Skolem formulas by DAG size, together with sharing-aware substitution,
  to cover `TermEq-1` q58 without unfolding.
* Avoid the second base check inside `check_definition` when the caller
  already has a pending verdict.
