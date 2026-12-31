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

## Next steps

* Reduce and analyse the 8 within-budget residual queries (category C).
* Bound Skolem formulas by DAG size, together with sharing-aware substitution,
  to cover `TermEq-1` q58 without unfolding.
* Avoid the second base check inside `check_definition` when the caller
  already has a pending verdict.
