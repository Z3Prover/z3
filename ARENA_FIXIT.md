# Arena infrastructure audit and integration roadmap

Initial audit date: **2026-12-12**. Z3 comparison baseline:
`79bcbaa8026ce3798c76e6f0f49fd9710f314c7d` on `arena`.
Stage 1 implementation update: based on `bd141ae4bbb0a57e161761ad18fb7b885c2f56d5`.
SeaHorn comparison: **seahorn/sea-mlir**, pinned to
`01c6add5864cc9c3dd24c800f358ec999aae9e67`, rather than the older reference
used by the previous report.

Historical receipts below remain separate from the fresh Stage 1 build and
targeted native/Python validation recorded in Section 6. No fresh sanitizer,
F*/Pulse, external-checker, or pinned corpus performance campaign was run.
Finding IDs F4/F8/F9 are retained for continuity, with delivered contracts
distinguished from remaining integration work.

## Assessment

The arena is an implemented alternative rewriting stack, not an allocator
prototype. It already has reversible graph updates, immutable term versions,
deferred expression/proof extraction, native theory plugins, generated verified
producers for guarded Basic/Arithmetic/BV subsets, scoped equation solving,
model reconstruction, and bounded speculative BV rewriting.

**It is not the default Z3 rewriter.** `arena-simplify`, `solve-eqs-arena`,
and `max-bv-sharing` with `arena=true` are the integration boundaries.
Ordinary `simplify`, `solve-eqs`, `th_rewriter`, and the default QF_BV
preamble still use legacy infrastructure. No source under `src\ast\arena`
directly includes `rewriter_def.h` or instantiates `rewriter_tpl`; its CMake
component nevertheless still declares a dependency on `rewriter`.

The next step should be a shared, goal-owned arena pipeline and explicit
compatibility/quality gates, not a global type alias or another independent
rewriter. Keep local lookahead opt-in until it accounts for retained query
sharing. Migrate existing linear-normalization work rather than duplicating it.

## 1. What is implemented

The source references below name implementation anchors, not promises of full
legacy parity.

| Layer | Current implementation and boundary |
|---|---|
| Storage and mutation | `src\ast\arena\rewrite_arena.h/.cpp`: 32-bit arena-local, kind-tagged handles; arity-specialized storage; occurrence-level intrusive uses; roots and query-reachable use counts; exact construction-signature lookup and optional hash-consing; replacements; push/pop and same-scope suffix rollback. Handles to rolled-back nodes must be discarded before row reuse. This is not a general equality-saturation e-graph. |
| Versions and ownership | `rewrite_arena.cpp` (`invalidate_ancestors`, `ensure_version`, `proof_metadata`): dirty ancestors coalesce changes; immutable child-version snapshots are produced at consumption boundaries. `rewrite_arena_bridge` preserves sharing and original input versions, pins AST identities, and rolls import entries back with allocations. `assertion_bridge` maintains fresh public version IDs and deletes abandoned payloads, retaining null tombstones. |
| Functional AST facade | `arena_rewriter::imp::ast_rewriter`: import, explicit arena traversal, binder/depth/annotation-aware memoization, binding shifts, substitution/proof/dependency context checks, exception-safe cache insertion, and export. Successful AST results can survive the arena transaction in an owning cache. `set_query_roots` supplies the original goal's sharing census; it is not a mutable, jointly costed goal session. |
| Persistent ground rewriting | `rewrite_session`: quantifier-free, ground roots; scoped graph state; unconditional rewriting, optional private-store expansion, proof extraction, and whole-root BV compression with explicit complete/trial-limit results. `arena_rewriter::normalize_query` uses changed-user/new-cone scheduling plus whole-cone completion sweeps. This is already more than repeated full-postorder rewriting. |
| Native rule families | `arena_rewriter::imp` registers Basic, arithmetic, BV, arrays and available sequence/character/datatype/finite-domain/finite-field/finite-set/FPA/PB/recursive-function plugins. Arena binder/DER support is separate. Unsupported cases remain unchanged; there is no legacy-rule fallback. Broad registration is not complete rule or parameter coverage. |
| Verified producers | Certified Basic/Arithmetic/BV plugins run before corresponding native reductions. Generated C and `Z3_Arena_Protocol.json` have a CMake source-byte provenance gate. Guarded producer soundness, native proof replay, lifecycle checking, and optimization quality are separate claims. See `ArenaCertified.md` for the detailed matrix. |
| Equation solving | `solve_eqs_arena`, `solve_eqs_plugin`, and `assertion_bridge`: theory candidate extraction, occurs checks, dependency ordering/SCC cycle breaking, scoped keep/may/must policies, normalized query trials, asserted replacements, retained definitions and optional dropping. |
| Public adapters | `src\tactic\core\arena_simplify_tactic.cpp` preserves goal proofs/dependencies. `src\ast\simplifiers\solve_eqs_arena.h` connects definitions to the standard model reconstruction trail. `src\ast\simplifiers\max_bv_sharing.cpp` has an optional ground arena path but retains its legacy rewriter member and include. |

### Delivered fixes: no longer an open queue

The previous audit's F1/F2/F3/F5/F6/F10/F11 must not be presented as
unimplemented defects:

| Former finding | Current source evidence / remaining boundary |
|---|---|
| F1: invalid regex-union arity | `seq_rewriter::regex` builds a binary union fold; `test_nested_regex_union` exercises the public tactic. The old expected-exception reproducer is obsolete. |
| F2: unconditional shared AC flattening | `rewrite_builder::can_flatten` defaults to DAG-aware handling; traversal, native polynomial paths and certified adaptation preserve tracked shared children. Python fan/prefix/product regressions exist. This is a sharing guard, not a general whole-query cost proof. `arena_dag_aware=false` deliberately selects legacy flattening. |
| F3: wide junction/monomial membership scans | `structural_index` supports collision-checked membership; junction normalization and polynomial collection use indexed structures. `test_wide_normalization` includes actual 1,000/10,000/100,000-operand nodes. This does not imply every rule is subquadratic: for example, `distinct` still compares operand pairs. |
| F5: eager ancestor snapshots | Dirty invalidation and lazy immutable versions replace eager per-replacement snapshotting; coalesced-ancestor and dirty-chain tests exist in `src\test\rewrite_arena.cpp`. Whole-cone completion is retained. Further profiling is warranted, not reimplementation of the old fix. |
| F6: rejected-trial payload retention | `assertion_bridge::undo` clears owned version slots. `assertion_payload_rollback` checks formula/proof/dependency references, nested scopes and published results. The pointer-sized, never-reused ID ledger still grows by design. |
| F10: node-count-only quality harness | `scripts\arena_bench.py` records occurrence edges, BV gate estimates, optional bit-blast/CNF metrics, isolated-worker peak memory, native counters, hashes, solver seeds and fresh-arena reruns. It supports quality gates and pinned external-output manifests; that adapter is not a completed SeaHorn differential campaign. |
| F11: only nonblocking sanitizers | `.github\workflows\arena-quality.yml` contains separate fatal ASan/UBSan jobs, explicit arena suites, pipeline-failure controls and log upload. The broader `memory-safety.yml` is still a separate best-effort reporting workflow. No hosted run was checked in this audit. |

## 2. Equation solving: useful implementation, bounded parity

### Existing behavior

`solve_eqs_arena::reduce` is transactional: normalize, repeatedly select/apply
plans, drop permitted definitions, then check required eliminations. Failure
restores assertion visibility, graph versions and definition/drop metadata.

`basic_solve_eqs` offers literals, written/reverse definitions, constants and
compound-term substitutions. `bv_solve_eqs` follows invertible paths through
addition, subtraction, negation, complement, XOR and multiplication by odd
numerals. It computes modular inverses at the actual width. Even coefficients
are not inverted. The engine is theory-extensible, but **only basic and BV
extraction plugins are registered**; arithmetic normalization is not an
Int/Real equation-extraction plugin.

The default built-in cost is lexicographic estimated gates/nodes/edges over
structurally deduplicated assertion versions. Written definitions and simple
propagation have a fast selection path; nontrivial alternatives receive bounded
normalized query trials. A custom pure `set_cost` callback routes selection
through query trials rather than assuming original definitions free. SCC
analysis breaks cycles, plans commit dependency-first, and costed full-batch
replay is checked against its prediction. This remains heuristic extraction,
not an optimal solver or complete projection procedure.

Retaining a definition freezes its assertion version and removes its active
root. `droppable` computes closure against remaining active assertions and
retained definitions. Standalone output retains definitions by default;
the simplifier adapter defaults to dropping and installs proof/dependency-
carrying substitutions on `model_reconstruction_trail`. Standalone clients
must replay exported definitions in reverse order. Must-eliminate failure is
an error, not silent partial projection.

Relevant regression anchors in `src\test\arena_rewriter.cpp` include
`scoped_arena_equations`, `arena_bv_equations`, `arena_equation_planning`,
and `assertion_payload_rollback`, covering scopes, dependencies, proofs,
cost choices, cycles, cancellation and widths beyond a machine word.

### Gaps and next actions

| Gap | Consequence / next action |
|---|---|
| Repeated whole-query discovery | `candidates` calls `uses` for each candidate; `uses` walks other assertion cones. `collect_symbols`, mention-graph construction, and `droppable` also rebuild overlapping information. Avoid claiming incremental scalability from the core use lists alone. Measure candidate count, visited edges, closure iterations and trial-normalization work on long chains and wide batches; then add scope/version-aware occurrence and symbol summaries. |
| No search-only congruence census | Sea-mlir's `solve::EqClasses::build` derives root-equality/congruence classes in side arrays. Z3's construction interning and directed replacements are not that facility. Add a census only if candidate-quality measurements justify it; never use search-only equivalences as proof premises. |
| Position-sensitive client is low-level | Z3 permits arbitrary pure query costing, but supplies no Sea-mlir-style `PlanView` with explicit eliminated-symbol user/argument positions or built-in nonlinear-use penalty. Expose read-only occurrence summaries if clients need them; do not make callbacks materialize every assertion on every trial. |
| Non-invertible and other theories | Int divisibility, Real isolation, finite-field solving, and BV even-coefficient side conditions/fresh symbols require explicit theory contracts and reconstruction. Do not silently relax the current exact-equivalence plugin contract. |
| Dropping is not externally admitted end-to-end | Native proof/dependency/model-trail support exists. The bounded admission exporter rejects asserted replacements and supplies no reconstruction witness on root removal. Synthetic checker reconstruction tests are not a native solve-eqs/drop certificate. Extend the exporter/claim boundary before asserting lifecycle admission for this pipeline. |

### Linear sharing already exists outside the arena

There is no arena-native counterpart of Sea-mlir's joint `lin-eqs` phase.
However, it is stale to say Z3 lacks a corresponding optimization altogether:
`src\ast\simplifiers\bv_canonical_sums.h/.cpp` computes modular linear forms,
balances equalities, handles low-extract/zero-extension bases, and has a bounded
bit-blast size guard in a private `ast_manager`. The guard includes relevant
context and runs sharing before comparing distinct bit-level gates.
`mk_qfbv_preamble` in `src\tactic\smtlogics\qfbv_tactic.cpp` already wires this
pass before `max-bv-sharing`.

That implementation still includes `rewriter_def.h`, uses AST intermediates,
and documents quadratic flattened prefix families. Its all-or-none circuit
guard prevents accepting measured circuit growth but does not eliminate
word-level planning costs. Sea-mlir's `ArenaLinEq.cpp` instead offers
frequency-ordered shared binary prefixes, balanced/difference forms and
site/global selection under a whole-query AIG estimate. These are related,
not identical algorithms. Port the existing semantics and measured guard;
evaluate Sea-mlir's site selection/prefix ordering as policies on the same
arena representation.

## 3. Lookahead and sharing: three different cost contracts

| Path | Actual admission contract |
|---|---|
| `lookahead_rewriter::select` | One speculative plugin candidate plus bounded deterministic native Basic/BV followups on newly built nodes. Existing operands are an immutable frontier. It compares a structural source/result cone against both the original and ordinary normalized baseline, using estimated gates/nodes/edges. It does not price the complete query or follow selected users. |
| `rewrite_session::compress_bv` | Bounded pair-sharing trials over reachable ground roots, currently BV addition/multiplication. Counts shared structures across roots, checks winner replay, and commits only strict lexicographic improvement. Returns `compression_status::complete` or `trial_limit`; a capped call retains admitted improvements without claiming fixpoint. Its gate estimate prices adders/multipliers, not the broader operation set used by local lookahead or solve-eqs. |
| `solve_eqs_arena::phase` | Whole returned/projected assertion-version costing, depending on drop policy; optional custom cost; normalization and definition bookkeeping in the trial. Cheap definitions and required eliminations are not all subject to strict cost decrease. |

Local lookahead has real isolation/replay safeguards: stable candidate IDs,
read-only matching, construction quotas, private trial memoization, node/step/
depth/candidate limits, rollback of losing alternatives, pinned structural
fingerprints, and deferred winner proofs. Replay checks label, sort, shape and
cost; mismatch falls back to ordinary rewriting. `arena_lookahead` defaults to
false. BV candidates include extract push, concat partition choices,
power-of-two multiplication and bitwise factoring. Native budget, cancellation,
replay-mismatch and row-reuse regressions exist.

**Do not generalize this into global DAG monotonicity.** A cheaper local cone
may copy work still retained by another query root. Original-goal sharing
metadata in the AST facade helps flattening but does not supply a speculative
whole-query freed/new cost. The three estimators also assign different prices
to operations; they are heuristics, not interchangeable bit-blast models.

## 4. Comparison with SeaHorn's current sea-mlir

Pinned source references:

- [S1: arena design and phase contracts](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/docs/design/Arena.md)
- [S2: solve-eqs client/theory/engine interfaces](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/SolveEqs.hh) and [implementation](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaSolveEqs.cpp)
- [S3: candidate costing, lookahead and replay](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaMachine.cpp) and [machine interfaces](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/Machine.hh)
- [S4: DAG scheduler policy](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/DagScheduler.hh)
- [S5: joint linear-equation normalization](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaLinEq.cpp) and [cost/options](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/LinEq.hh)
- [S6: solver adapter and model reconstruction](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaSolver.cpp)
- [S7: lifecycle log/checking format](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/docs/design/ArenaFormat.md)

| Feature | sea-mlir at pinned revision | Z3 at audited revision / implication |
|---|---|---|
| Representation and evidence | Mutable arena with collect/kill/forwarding lifecycle, speculation and explicit replay logs (S1/S7). | Reversible graph plus immutable versions and native proof/dependency extraction. Preserve these stronger Z3 boundary requirements; do not substitute a model trail for unsat-core provenance. |
| Search/policy separation | Rule matching/building, candidate views and scheduler choice are separate; dry-run estimates can avoid speculative allocation (S3/S4). | Theory plugins expose candidates, but local lookahead owns the policy and constructs each trial. Introduce a common read-only query-cost view before adding more schedulers or dry-run caches. |
| Root/equation propagation | Root elimination and solve-eqs phases, acyclic plans, keep/may/must, query/occurrence-aware clients, search-only congruence census (S1/S2). | Most substitution/batch/policy/model mechanisms already exist. Missing census/occurrence API and rescan costs are specific gaps, not grounds to rewrite the engine. |
| BV solved forms | BV theory offers unit-coefficient +/-1 solved forms; other odd and even coefficients are counted as reserved T4, not candidates (S2). | Z3 additionally isolates through odd modular multipliers, XOR and complement. Preserve this advantage; verify broader semantic/certificate coverage separately. |
| Joint linear equations | Shared-prefix linear-form normalization, alternate forms and whole-query site/global AIG-estimate gate (S5). | Legacy `bv-canonical-sums` plus arena pair compression provide part of the functionality; no integrated arena-native phase yet. |
| Lookahead search | Declared `RuleDef::enables` at `Result` or `Users`; result chains compose, user following starts at the initial step; separate step/user/walk budgets (S3). | One candidate plus deterministic result-local followups. No declared enable graph, user-chain joint step or equivalent search-policy API. Neither implementation is unrestricted equality saturation. |
| Lookahead cost/replay | Joint shadow dereference accounts for surviving/freed/shared nodes across roots/users; replay in commit order validates the joint view. Rejected replay restores the single-step view and reselects an admissible candidate (S3). | Strong local replay, but no joint query delta. Extend the contract before adding user search, not after. A failed joint replay must never commit a first step whose own policy would reject it. |
| Revisits and incrementality | Structure-frontier and fanout-range waits, derived wake information, carried waits/probes, and a final whole-cone sweep. The reference itself documents missed between-phase triggers and non-identical incremental outputs (S1/S3). | Changed-user/new-cone worklist and completion sweeps, without persistent policy-read watches. Keep the sweeps while introducing undo-safe policy dependencies. |
| Termination/effort | DAG policy admits decreasing lexicographic potential; check mode recounts predicted changes. Root/solve rounds remain separately bounded; fast effort reports caps and omits the final sweep (S1/S3/S4). | Compression has a decreasing measured cost. Ordinary rewriting is resource/step bounded; local lookahead improvement is not a global potential. Do not copy a termination claim across phases or expanding modes. |
| Solver boundary | Bool/BV-only arena solver rebuilds a query per check, reconstructs dropped models, explicitly provides no unsat core; rewriting is not interrupted by its solver timeout (S6). | Broader theory/binder facade and native cancellation/proof/dependency machinery. Sea-mlir is a valuable search reference, not a replacement for Z3's incremental, proof and core contracts. |

## 5. Delivered contracts and remaining findings

### F4 [closed in Stage 1]: query-private ITEs ignore dormant users

`basic_rewriter::single_use` now uses live query occurrences for rooted
children, rejects query roots, and consults `rewrite_builder::can_flatten`
to preserve shared normalized-result metadata. Rootless facade candidates
retain the physical-use fallback. Physical edges remain intact for safety
and undo; genuinely live sharing still blocks the expanding merge.

The new `session_ite_privacy` regression reproduced the original failure
before the fix: roots
`ite(c, ite(d,x,y), y)` and `P(ite(d,x,y))`, with x/y of an uninterpreted sort;
removing P produced output different from a fresh single-root session.
It now passes with repeated argument slots, live-user controls, retained
equation definitions, nested pop/re-add, and both proof/hash-consing and
check-mode settings. A facade control protects an originally shared child
whose normalized result has no live query count yet.

### F8 [P2, partially delivered]: extend derived-state oracles before policy caches

Core invariants and randomized independent query-use recounting already exist.
Stage 1 adds normal-build, opt-in `arena_check=false` and the read-only
`rewrite_arena::check_query_state` oracle. It independently traverses current
roots, counts each reachable parent's argument occurrences once, compares
reachable membership/counts, and checks clean current child-version records,
including dormant rows. Dirty nodes may await lazy snapshotting. It does not
materialize ASTs, repair versions, mutate graph state, or charge solver fuel.

Checks run at facade, session, compression and equation-reduction boundaries.
Focused tests cover dirty snapshots, duplicate/removed roots, nested rollback,
cancellation and immediate row reuse; randomized recounting remains separate.
Temporarily disabling ancestor dirty marking and query-count restoration each
failed at the new oracle assertion. Both mutants were restored.

Inventory imports, construction signatures, reachable counts, dirty/current
versions, AST cache contexts, shared-result propagation, proof materializations,
assertion visibility and drop closure. Add independent oracles incrementally,
extending beyond the initial reachability/version checks. Kill one targeted mutant per covered
restore site, including cancellation and immediate row reuse. Compare logical
state, not cumulative trial/resource counters. New wait/probe tables must join
this inventory from their first implementation.

### F9 [P1 before promoting lookahead]: define phase-specific quality/completion

Fresh-arena reruns and whole-cone sweeps are implemented; the old claim that
the benchmark never reruns arena output is false. Still missing are admission
gates that consume phase completion, require zero fresh firings only where
promised, and verify lookahead's actual whole-query cost.

Stage 1 gives `compress_bv` an explicit completion result. An exhaustive
no-improvement scan is complete, including when its final trial exactly meets
the budget; an unsearched remaining candidate or a capped improving pass is
`trial_limit`. A zero-trial budget is not a completion claim. Successful
bounded improvements remain committed; exceptions retain whole-call rollback
and return no status. The sharing adapter reports
`max-sharing-arena-completed`, `max-sharing-arena-trial-limit` and
`max-sharing-arena-trials` statistics for its admitted ground subset.
Lookahead exposes over-budget counts, but a common pipeline status and
whole-query lookahead cost contract remain open.

Factor consistent saturating cost accounting, document deliberately different
policies, and calibrate estimates against actual shared bit-blast/CNF size.
Introduce a recounted potential only for modes promising monotone progress;
keep expanding normalization modes explicitly budgeted. Do not require
byte-identical fresh output after definition dropping/cleanup.

### N1 [P1 integration]: ownership and boundary costs remain fragmented

The functional facade rolls its arena transaction back after each AST rewrite;
the tactic handles assertions one at a time. Solve-eqs owns another arena, and
the sharing adapter constructs a fresh `rewrite_session`. Combining these
passes today exports/imports between them and cannot preserve one live
query-wide policy/read set. The solve-eqs adapter also rebuilds its solver on
each `reduce`, even though the standalone engine exposes scopes.

Add a goal-owned orchestration boundary over the existing core and assertion
bridge. Share import/version/proof services across normalization, equation
solving and sharing; do not merge context-sensitive facade substitutions into
unconditional graph replacements. Measure imports/exports, materializations,
history high-water marks and peak live nodes per pipeline, not just per pass.

### N2 [P1 migration]: API similarity is not behavioral compatibility

The arena facade mirrors `th_rewriter`, but the legacy driver also implements
policies such as cheap-ITE pulling/pushing and contextual Boolean rewriting.
Arena registration/parameter descriptions do not establish that each legacy
option or rule has equivalent behavior. Native parity is incomplete across
theories; proof-replay gains do not fill native-rule gaps.

Use `ArenaPorting.md` and the detailed `ArenaCertified.md` matrix as inventories,
then verify the targeted call site's actual settings. Require focused tests for
binders/patterns, null/inverse bindings, mutable substitution contexts,
dependencies, proofs, recursive-definition changes and cancellation as
applicable. Unsupported identity output is semantically safe for a simplifier,
but can violate a lowering/evaluation client's required postcondition.

### N3 [closed in Stage 1]: arena CI covers adapters and provenance

The `arena-quality.yml` pull-request path filter now includes
`src\ast\simplifiers\solve_eqs_arena.h` and
`max_bv_sharing.*`, tactic headers/sources, arena scripts, verified-source/
provenance inputs, and `arena_unit_tests` external replay adapters. A coverage
check includes all manifest-hashed inputs. The normal gate also runs external
adapter unit tests; both existing fatal sanitizer jobs are unchanged.

Include future orchestration
and compatibility tests, and explicitly run enabled-lookahead and solve-eqs/
reconstruction quality cases. Retain the fatal sanitizer jobs. A workflow
definition or synthetic reference-manifest test is not evidence that a full
pinned benchmark/differential campaign has passed.

### Assurance evidence has improved, but has distinct scopes

The checked-in `arena_unit_tests\results.json` now records **1,145** rows:
1,140 native PASS, one known legacy mismatch and four unsupported inputs;
Pulse replay has **301 ACCEPT / 840 PARTIAL**, with four without replay.
The receipt identifies base revision
`b883581092ee47b81289f654cc3dcc6c3d417b79`. These counts were recomputed from
the receipt for this audit, not rerun. They supersede the old 264/876 replay
totals and old regex-error status. Pending leaves remain unchecked.

`arena_unit_tests\external.py`, `test_external.py` and
`external_results.json` now provide actual native-proof adapters to
Carcara/Alethe and `sea-arena-lean`, including bound input/output terms,
structural checks and strict verdict handling. The separately dated
2026-12-12 external receipt records Sea checker 247 SUCCESS / 2 TIMEOUT and
896 N/A; Carcara 84 SUCCESS / 152 FAILURE / 10 UNSUPPORTED / 3 TIMEOUT and
896 N/A. These are different source/artifact snapshots, not a single combined
current-HEAD campaign. Checker rejection is not automatically a rewrite
counterexample. Translation and toolchain trust boundaries still apply.

Thus it is stale to claim no SeaHorn-format interoperability or no external
checker campaign exists. It is equally wrong to call these local proof-DAG
checks certification of native arena lifecycle, solve-eqs/drop reconstruction,
search completeness, or optimization quality. `scripts\arena_admission.py`
adds a separate independent finite Bool/BV lifecycle gate, bounded by supported
operators and exhaustive assignment size; its native exporter limitations
remain as described in Section 2.

## 6. Integration and retirement plan

The goal is to remove dependence on the **template traversal implementation**,
not to delete every helper located under `ast\rewriter`. The lightweight
`rewriter_types.h` status/exception contract can remain initially. A source
inventory at this baseline finds **83** `.cpp`/`.h` files under `src` with
direct `rewriter_def.h` includes; deleting a handful does not retire the
infrastructure.

| Stage | Concrete work | Exit gate / dependency |
|---|---|---|
| 1. Close contracts and wire CI [delivered, bounded scope] | Query-aware F4 fix, explicit compression completion/trial-limit result and adapter statistics, expanded CI triggers, and initial opt-in reachability/current-version oracles. Existing defaults retained. | Targeted proof/hash-consing, scope, cancellation, retained-definition and row-reuse regressions pass; dirty-invalidation and query-restore mutants are killed. Broader F8/cache coverage and F9/query-wide quality gates remain open. |
| 2. Establish one goal-owned pipeline | Reuse `rewrite_arena`, `assertion_bridge` and `normalize_query` behind an opt-in dependent-expression pipeline. Import assertions once; normalize, solve equations, perform sharing/linear phases, and export once. Centralize proof/dependency/model-trail publication and transactional failure handling. | Same supported semantics as today's separate adapters; original-model validation after drops, unsat-core/proof provenance, frozen prefixes, assumptions and incremental replay. Measure actual reduction in boundary traffic. No global mutable arena or mutation of `expr*` nodes. |
| 3. Unify query costing; add user lookahead | Introduce read-only candidate/query-delta views with surviving/freed/new structures and explicit root/use dependencies. Add stable enables descriptors and bounded result/user chains, joint replay, and undo-aware committed-event watches. Retain full completion sweeps. | Shared-root counterexamples reject local-only wins; replay mismatch/cancellation restores every state owner; actual circuit/CNF deltas are recorded. Enablement-order and watch-restore mutants are killed. Default remains off until pinned end-to-end results justify promotion. |
| 4. Move linear/sharing optimization into that pipeline | Port `bv-canonical-sums` semantics and its context-sensitive circuit guard to arena planning; compare Sea-mlir shared-prefix/site-selection policies. Reuse rather than duplicate modular form handling. Avoid flattening shared prefix families before a cost gate can reject them. | Linear/equality semantic checks, geometric fan/prefix/chain bounds, wide widths, proof handling and model preservation; compare post-bit-blast and solver time/memory, not only word nodes. Stage 2 required; query-cost support from stage 3 can be delivered before user search. |
| 5. Replace the `th_rewriter` backend in controlled scopes | Keep its public facade and AST ownership contract. Before making `rewriter` depend on `arena`, remove the reverse arena CMake dependency after clean-link validation, splitting neutral utilities if necessary. Choose arena explicitly at a stable boundary, not by a type alias. Close the selected theory/option parity gaps first. | Representative QF_BV, arithmetic and sequence campaigns, proofs/cores, bindings/patterns, cache invalidation and resource behavior pass; component graph remains acyclic. No nested legacy fallback in native plugins; unsupported configurations remain explicitly on the old whole-call path during transition. |
| 6. Migrate specialized template consumers by contract | Start with pure substitutions/structural transforms and the legacy branch of max-sharing; then binder-aware transforms; only then model evaluation, bit-blasting/lowerings, QE, SMT and fixedpoint consumers. Provide narrow arena policies/hooks only when a real client needs them. | Each client meets its own postcondition and tests. Preserve evaluation/model completion, lowering completeness, scoped bindings, pre-visit pruning, macro expansion, proofs and any resume contract; an ordinary simplifying plugin is not a drop-in replacement. |
| 7. Retire the template implementation | Remove the unconditional legacy member/include in max-sharing once its old path is retired. Eliminate remaining template instantiations, then delete `rewriter_def.h` and unused core/cache code. Keep neutral status/exception utilities separate from legacy traversal. | Zero direct includes **and** zero transitive/template users across all build targets; clean CMake/Ninja shell/libz3/test/binding builds, applicable alternate builds, full unit tests and affected binding examples. The arena-to-legacy component edge must already have been removed before stage 5's backend dependency reversal. |

Some work is independent: strict lifecycle export/reconstruction admission and
the broader producer/replay coverage campaign can advance alongside stages 1-4.
They must not be conflated with native parity or used to postpone the immediate
ownership/cost fixes.

**Next implementation stage: Stage 2.** Build an opt-in goal-owned pipeline
over the existing arena/assertion bridge, with one import/export boundary and
transactional proof/dependency/model publication. Do not enable user lookahead,
replace `th_rewriter`, or delete template infrastructure as part of that first
ownership integration.

### Practical migration inventory

| Consumer class | Representative source anchors / requirement |
|---|---|
| Common theory facade | `src\ast\rewriter\th_rewriter.cpp`: `th_rewriter_cfg`/template backend; preserve external API, parameter behavior and used-dependency accounting. |
| Sharing and linear passes | `src\ast\simplifiers\max_bv_sharing.cpp`, `bv_canonical_sums.cpp`, `src\ast\rewriter\maximize_ac_sharing.h`: remove real legacy objects/instantiations, not just redundant includes. |
| Structural substitution/binders | `src\ast\rewriter\expr_replacer.cpp`, `cached_var_subst.cpp`, `rewriter.h`: binding direction, capture avoidance, scope caches and proof/dependency composition. Reuse arena binder primitives where their contracts match. |
| Evaluation | `src\model\model_evaluator.cpp`: `evaluator_cfg` and `rewriter_tpl` implement interpretation lookup/completion and evaluation settings, not merely simplification. |
| Lowering | `src\ast\rewriter\bit_blaster\bit_blaster_rewriter.cpp`, `src\ast\fpa\fpa2bv_rewriter.cpp`, PB/enum encoders: total supported lowering, fresh-symbol/model/proof obligations and recursive traversal hooks. |
| Solver-specific rewrites | Existing includes in `src\smt`, `src\qe`, `src\muz`, `src\solver` and tactics: classify custom configurations before migration; changing `th_rewriter` alone does not remove these template users. |

### Validation required for implementation/promotion

**Fresh Stage 1 validation:** a Release MSVC/CMake/Ninja build completed for
`shell`, `test-z3`, `libz3` and `build_z3_python_bindings`. All five native arena
suites and all **21** source-rooted public Python tests passed with checkout
bindings/DLL pinned. External adapter tests had **18 pass / 2 skipped**; the
skips require real external-checker campaign artifacts. Basic SMT SAT/model,
Python SAT/model, version and CLI-help checks passed. The pre-fix F4 regression
and both targeted oracle mutants failed as intended (exit 114), followed by
restoration and passing native validation.
The pre-commit full `/a` suite also passed: **154 tests, zero failures**.

Run the five named native suites explicitly:
`rewrite_arena`, `arena_rewriter`, `arena_seq_rewriter`,
`arena_theory_plugins`, `arena_certified_expansion`. Use source-rooted
`examples\python\test_arena_rewriter.py` discovery with checkout Python modules
and native library pinned. After implementation changes, also run the basic
SMT/model, Python/model and CLI-help scenarios; broaden to `/a` and affected
bindings before backend/default migration.

For quality, use pinned, same-policy/rule-overlap inputs with both lookahead
settings and multiple seeds; count unsupported, capped and unknown outcomes
separately. Include rejected trials, long equation chains, cyclic plans,
projection/reconstruction forests, removed roots, wide nodes and shared AC
families. Keep source/options/input hashes and separate preprocessing cost
from downstream bit-blast/solve costs. `arena_bench.py` currently skips
incremental SMT-LIB inputs, so its successful runs cannot validate incremental
adapter behavior; add a dedicated stateful harness rather than silently
flattening the assertion history.

For assurance, retain blocking sanitizer smoke, regenerate/verify producer
artifacts through the existing strict harness, and run proof replay with zero
pending leaves for the admitted subset. Extend native lifecycle exports to
asserted substitutions and reverse reconstruction, with independent bindings
and corrupted-trail controls. Do not replace source/runtime admission with
checked-in receipt totals. Stage 1's validation is not a sanitizer,
producer-verification, external-checker or pinned performance
campaign; those remain promotion gates at the appropriate stages.
