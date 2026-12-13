# Arena infrastructure audit and integration roadmap

Initial audit date: **2026-12-12**. Z3 comparison baseline:
`79bcbaa8026ce3798c76e6f0f49fd9710f314c7d` on `arena`.
Stage 1 implementation update: based on `bd141ae4bbb0a57e161761ad18fb7b885c2f56d5`.
Stage 2/3 implementation updates: based on `031526e393d21ba7fd0155270e944acef273464a`.
Stage 4 implementation update: based on `818ea753a3581cc2eca6a2fa90f67b7d41cae5ec`.
Stage 5 implementation update: based on `1da3e87224a90b6433eb51db80173522cfda6d5e`.
Stage 6 implementation update: based on `b6c022f99ddfd5c004ed6ae8c5292c9e42a81500`.
SeaHorn comparison: **seahorn/sea-mlir**, pinned to
`01c6add5864cc9c3dd24c800f358ec999aae9e67`, rather than the older reference
used by the previous report.

Historical receipts below remain separate from the fresh Stage 1-6 builds and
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
the opt-in `arena-pipeline` tactic/simplifier, `max-bv-sharing` with
`arena=true`, and bounded `th_rewriter`/ordinary `simplify` calls with
`arena_backend=true` are the integration boundaries.
Ordinary simplification, `solve-eqs`, and the default QF_BV preamble still use
legacy infrastructure by default. No source under `src\ast\arena` directly
includes `rewriter_def.h` or instantiates `rewriter_tpl`. The core `arena`
CMake component no longer depends on legacy rewriting: `rewriter` now depends
on it. Higher-level equation/assertion orchestration and the Stage 4 circuit
guard compile in `arena_pipeline`, which retains the `bit_blaster` dependency.

Stage 2 shares one goal-owned arena across normalization, equation solving
and BV sharing. Stage 3 adds default-off whole-query lookahead with immutable
prefix costing and transactional joint replay. Stage 4 adds opt-in arena-native
modular linear forms and balanced equalities with shared binary prefixes and a
whole-query bit-blast guard. Stage 5 introduces explicit, pre-import whole-call
backend selection for a small ground Bool/BV subset, not a global type alias
or a claim of general theory/option parity. Stage 6 removes the specialized
max-sharing template traversal through a typed structural arena adapter,
while retaining the AST-based pair-sharing kernel. Keep both lookahead modes and the
linear phase opt-in: focused linear circuit gains are not a pinned performance campaign,
and the focused lookahead gain still has no measured CNF improvement.

## 1. What is implemented

The source references below name implementation anchors, not promises of full
legacy parity.

| Layer | Current implementation and boundary |
|---|---|
| Storage and mutation | `src\ast\arena\rewrite_arena.h/.cpp`: 32-bit arena-local, kind-tagged handles; arity-specialized storage; occurrence-level intrusive uses; roots and query-reachable use counts; exact construction-signature lookup and optional hash-consing; replacements; push/pop and same-scope suffix rollback. Handles to rolled-back nodes must be discarded before row reuse. This is not a general equality-saturation e-graph. |
| Versions and ownership | `rewrite_arena.cpp` (`invalidate_ancestors`, `ensure_version`, `proof_metadata`): dirty ancestors coalesce changes; immutable child-version snapshots are produced at consumption boundaries. `rewrite_arena_bridge` preserves sharing and original input versions, pins AST identities, and rolls import entries back with allocations. `assertion_bridge` maintains fresh public version IDs and deletes abandoned payloads, retaining null tombstones. |
| Functional AST facade | `arena_rewriter::imp::ast_rewriter`: import, explicit arena traversal, binder/depth/annotation-aware memoization, binding shifts, substitution/proof/dependency context checks, exception-safe cache insertion, and export. Successful AST results can survive the arena transaction in an owning cache. `set_query_roots` supplies the original goal's sharing census; it is not a mutable, jointly costed goal session. |
| Controlled theory facade | `th_rewriter::imp::use_arena` selects the native facade only for explicitly enabled, admitted recursive expression calls. `admit` checks the complete original input before import; unsupported theories/options/binders/substitutions take the legacy whole-call path. Backend selection statistics survive ordinary `simplify` tactic cleanup and are exposed by the incremental `simplify` simplifier. |
| Structural application facade | `arena::app_rewriter` reuses arena postorder traversal without theory plugins, flattening or binder elimination. A typed shallow AST callback returns either unchanged or a final same-sort replacement; callback results are not recursively rewritten. Strict exceptions/cancellation propagate. This boundary materializes normalized applications and imports changed results; it is not an arena-native rule-kernel port. |
| Persistent ground rewriting | `rewrite_session`: quantifier-free, ground roots; scoped graph state; unconditional rewriting, optional private-store expansion, proof extraction, and whole-root BV compression with explicit complete/trial-limit results. `arena_rewriter::normalize_query` uses changed-user/new-cone scheduling plus whole-cone completion sweeps. This is already more than repeated full-postorder rewriting. |
| Native rule families | `arena_rewriter::imp` registers Basic, arithmetic, BV, arrays and available sequence/character/datatype/finite-domain/finite-field/finite-set/FPA/PB/recursive-function plugins. Arena binder/DER support is separate. Unsupported cases remain unchanged; there is no legacy-rule fallback. Broad registration is not complete rule or parameter coverage. |
| Verified producers | Certified Basic/Arithmetic/BV plugins run before corresponding native reductions. Generated C and `Z3_Arena_Protocol.json` have a CMake source-byte provenance gate. Guarded producer soundness, native proof replay, lifecycle checking, and optimization quality are separate claims. See `ArenaCertified.md` for the detailed matrix. |
| Equation solving | `solve_eqs_arena`, `solve_eqs_plugin`, and `assertion_bridge`: theory candidate extraction, occurs checks, dependency ordering/SCC cycle breaking, scoped keep/may/must policies, normalized query trials, asserted replacements, retained definitions and optional dropping. |
| Goal-owned pipeline | `solve_eqs_arena::reduce_pipeline` normalizes and eliminates equations, then borrows the same arena for `rewrite_session::compress_bv`; no intermediate assertion export/reimport. The assertion bridge refreshes versions after sharing. One outer transaction protects the complete call, with a shared committed-step budget and sharing-specific completion result. |
| Public adapters | `src\tactic\core\arena_simplify_tactic.cpp` preserves goal proofs/dependencies. `src\ast\simplifiers\solve_eqs_arena.h` connects definitions to the standard model reconstruction trail. `src\ast\simplifiers\max_bv_sharing.cpp` retains its distinct optional ground `arena=true` compression path; its ordinary pair-sharing member now uses the structural arena facade, not `rewriter_tpl`. |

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

### Linear sharing now has an opt-in arena-native phase

The existing production integration in
`src\ast\simplifiers\bv_canonical_sums.h/.cpp` computes modular linear forms,
balances equalities, handles low-extract/zero-extension bases, and has a bounded
bit-blast size guard in a private `ast_manager`. The guard includes relevant
context and runs sharing before comparing distinct bit-level gates.
`mk_qfbv_preamble` in `src\tactic\smtlogics\qfbv_tactic.cpp` already wires this
pass before `max-bv-sharing`.

Stage 4 factors its modular arithmetic into `bv_linear_form.h`, shared by
the legacy pass and `arena::linear_bv`. The legacy source no longer directly
includes `rewriter_def.h`; shared circuit measurement lives in
`bit_blaster\bv_shared_circuit.*`. Stage 6 moves the guard's max-sharing
traversal to the structural arena facade; the shallow sharing kernel remains
AST-based and bit-blasting remains template-backed. This is not a native
bit-blaster migration.

The new phase builds forms and replacements directly in the goal owner's
arena. It preserves low-extract/zero-extension bases, modular coefficients,
non-distribution of non-unit multiples of sums, negative/complement forms,
balanced equalities and the one-bit exclusion. It deliberately orders by
query-canonical leaf identity rather than original AST IDs, and emits shared
binary prefixes rather than flat n-ary sums. Coefficient numerals and conversion
nodes are interned even when general arena hash-consing is off; omitting
coefficient sharing reintroduces quadratic live output in the weighted-prefix
control. Forms still copy sparse vectors, but cumulative entry/node caps bound
that planning work before publication; there is no unbounded scalability claim.

Admission remains all-or-none under an actual shared bit-blast gate decrease,
not the Stage 3 word-level estimate. Cheap context is retained; expensive
operators are abstracted consistently with their Bool/BV arguments exposed
as outputs. The guard prices the complete live query plus immutable prefix
versions in a private AST manager. This is intentionally more conservative
than the legacy affected-root-only projection and can hit a cap on unrelated
context. Output leaves count toward the bit cap, preventing an oversized
unrelated BV output from escaping the bound. Existing `bit2bool(mkbv(...))`
wires are resolved before gate counting so low-bit contexts do not falsely
charge an entire adder.

Sea-mlir's `ArenaLinEq.cpp` offers frequency-ordered shared binary prefixes,
balanced/difference forms and site/global selection under a whole-query AIG
estimate. Z3 now has shared binary prefixes and balanced forms on its single
owner, but deliberately retains the legacy global circuit-admission policy.
Frequency/site selection is optional future policy tuning on this same
representation, not an implemented equivalence to Sea-mlir's search.

## 3. Lookahead and sharing: four distinct cost contracts

| Path | Actual admission contract |
|---|---|
| `lookahead_rewriter::select` | One speculative plugin candidate plus bounded deterministic native Basic/BV followups on newly built nodes. Existing operands are an immutable frontier. It compares a structural source/result cone against both the original and ordinary normalized baseline, using estimated gates/nodes/edges. It does not price the complete query or follow selected users. |
| `query_lookahead::run` | Default-off bounded candidate chains over the complete live query and immutable retained prefix. Intermediate states may be worse; only a strictly improving final gates/nodes/edges tuple is eligible. Rebuilds root/use watches after every action and commit, normalizes the whole active query, and validates joint replay under the shared committed-step budget. |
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

**Do not generalize local lookahead into global DAG monotonicity.** A cheaper local cone
may copy work still retained by another query root. Original-goal sharing
metadata in the AST facade helps flattening but does not supply a speculative
whole-query freed/new cost. The new query phase explicitly includes retained
roots and deduplicates canonical structure across live and frozen versions.
Its freed/created counters describe the live footprint, not physical storage
or historical-version deallocation.

`query_view` supplies shared saturating arithmetic. Query and equation costing
share operation weights, while sharing preserves its arithmetic-only policy
and local lookahead preserves its legacy prices. Their root/version policies
also remain distinct; these are heuristics, not interchangeable bit-blast models
or a common monotonicity promise across all pipeline phases.

## 4. Comparison with SeaHorn's current sea-mlir

Pinned source references:

- [S1: arena design and phase contracts](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/docs/design/Arena.md)
- [S2: solve-eqs client/theory/engine interfaces](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/SolveEqs.hh) and [implementation](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaSolveEqs.cpp)
- [S3: candidate costing, lookahead and replay](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaMachine.cpp) and [machine interfaces](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/Machine.hh)
- [S4: DAG scheduler policy](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/DagScheduler.hh)
- [S5: joint linear-equation normalization](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaLinEq.cpp) and [cost/options](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/include/sea/Expr/Arena/LinEq.hh)
- [S6: solver adapter and model reconstruction](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/lib/Expr/ArenaSolver.cpp)
- [S7: lifecycle log/checking format](https://github.com/seahorn/sea-mlir/blob/01c6add5864cc9c3dd24c800f358ec999aae9e67/docs/design/ArenaFormat.md)

| Feature | sea-mlir at pinned revision | Z3 current arena implementation / implication |
|---|---|---|
| Representation and evidence | Mutable arena with collect/kill/forwarding lifecycle, speculation and explicit replay logs (S1/S7). | Reversible graph plus immutable versions and native proof/dependency extraction. Preserve these stronger Z3 boundary requirements; do not substitute a model trail for unsat-core provenance. |
| Search/policy separation | Rule matching/building, candidate views and scheduler choice are separate; dry-run estimates can avoid speculative allocation (S3/S4). | Theory plugins expose candidates; `query_view` now supplies read-only cost/shape, root/use and footprint snapshots. The bounded query policy still constructs trials; there is no dry-run estimator or persistent policy cache. |
| Root/equation propagation | Root elimination and solve-eqs phases, acyclic plans, keep/may/must, query/occurrence-aware clients, search-only congruence census (S1/S2). | Most substitution/batch/policy/model mechanisms already exist. Missing census/occurrence API and rescan costs are specific gaps, not grounds to rewrite the engine. |
| BV solved forms | BV theory offers unit-coefficient +/-1 solved forms; other odd and even coefficients are counted as reserved T4, not candidates (S2). | Z3 additionally isolates through odd modular multipliers, XOR and complement. Preserve this advantage; verify broader semantic/certificate coverage separately. |
| Joint linear equations | Shared-prefix linear-form normalization, alternate forms and whole-query site/global AIG-estimate gate (S5). | Opt-in arena-native modular forms/balanced equalities now precede pair compression in the shared owner. Binary prefix/coefficient sharing avoids flat output families; bounded sparse-form planning and global actual-circuit admission remain distinct from Sea-mlir's frequency/site policies. |
| Lookahead search | Declared `RuleDef::enables` at `Result` or `Users`; result chains compose, user following starts at the initial step; separate step/user/walk budgets (S3). | Default-off query search dynamically discovers bounded joint chains at live results/users, using stable root-slot/path/candidate descriptors and sorted candidate IDs. It does not introduce Sea-mlir's declarative enable graph. Legacy result-local selection remains separate. Neither implementation is unrestricted equality saturation. |
| Lookahead cost/replay | Joint shadow dereference accounts for surviving/freed/shared nodes across roots/users; replay in commit order validates the joint view. Rejected replay restores the single-step view and reselects an admissible candidate (S3). | Query trials include live roots and immutable prefix versions; replay checks source uses/root occurrences, rule, full shape/sharing metadata and cost. Mismatch throws and rolls back the whole enclosing pipeline, never committing an inadmissible first step. |
| Revisits and incrementality | Structure-frontier and fanout-range waits, derived wake information, carried waits/probes, and a final whole-cone sweep. The reference itself documents missed between-phase triggers and non-identical incremental outputs (S1/S3). | Ordinary worklists and completion sweeps remain. Query watches are fully rebuilt after actions/commits; all snapshots, paths and probe tables are call/trial-local. There is no carried watch cache to restore across checks or scopes, and no claim of selective wakeup efficiency. |
| Termination/effort | DAG policy admits decreasing lexicographic potential; check mode recounts predicted changes. Root/solve rounds remain separately bounded; fast effort reports caps and omits the final sweep (S1/S3/S4). | Sharing and committed query chains decrease their respective measured costs. Query completion means the configured bounded neighborhood was exhausted; it is not equation/pipeline fixpoint or global optimality. Ordinary rewriting and intermediate query actions remain resource/step bounded. |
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

Stage 3's query snapshots and root/use watches are call/trial-local, with full
rebuilds rather than carried caches. Regressions kill stale-child-watch,
speculative-commit and interrupted-path-restore mutants and check cancellation,
retry and scoped rollback. This closes those new restore sites, not the broader
cache/materialization inventory below.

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
promised, and calibrate lookahead estimates against whole-query bit-blast/CNF.

Stage 1 gives `compress_bv` an explicit completion result. An exhaustive
no-improvement scan is complete, including when its final trial exactly meets
the budget; an unsearched remaining candidate or a capped improving pass is
`trial_limit`. A zero-trial budget is not a completion claim. Successful
bounded improvements remain committed; exceptions retain whole-call rollback
and return no status. The sharing adapter reports
`max-sharing-arena-completed`, `max-sharing-arena-trial-limit` and
`max-sharing-arena-trials` statistics for its admitted ground subset.
Stage 2 propagates that sharing-specific status through `arena-pipeline`;
it does not claim equation-planning or overall-pipeline fixpoint completion.
Stage 3 adds whole-query costing and explicit bounded-neighborhood completion/
trial-limit statistics. Capped discovery retains admitted joint improvements;
exceptions roll back the whole call. A fresh focused rerun has zero candidate
trials, but this is not a general fresh-output fixpoint guarantee.

Saturating arithmetic is now shared and different policies are documented.
The focused gate estimate improves while actual shared CNF is unchanged.
Calibration and admission gates consuming phase-specific completion remain open.
Introduce a recounted potential only for modes promising monotone progress;
keep expanding normalization modes explicitly budgeted. Do not require
byte-identical fresh output after definition dropping/cleanup.

### N1 [Stage 2 delivered]: single-call ownership is shared, persistence remains

The existing separate adapters still have fragmented ownership: the functional
facade rolls back each AST rewrite, `arena-simplify` processes assertions
individually, and composing solve-eqs with sharing exports/imports between
owners. Those paths and defaults are unchanged.

The opt-in `arena-pipeline` reuses solve-eqs' arena and assertion bridge.
Compression privately borrows existing roots and preserves the owner's
statistics and proof/version services. Normalization, elimination and sharing
therefore see one live goal; dropped definitions remain frozen for reconstruction,
not active sharing roots. Assertion refresh before final export prevents stale
pre-sharing output. Context-sensitive facade substitutions are not turned into
unconditional replacements.

The dependent-expression adapter admits an entire ground, quantifier-free
suffix, or skips it unchanged with `arena-pipeline.skipped`. It respects frozen
prefixes and recursive/declaration-parameter protections. Final formulas,
proofs, dependencies and every reconstruction substitution are prepared before
publication, with a final resource checkpoint and original trail ordering.
Solver, compression, materialization and cancellation failures precede formula/
model-trail publication; the existing framework does not provide allocator-failure
atomicity across its individual trail/formula updates.

The adapter still constructs an owner per `reduce`; this is not persistent arena
caching across independent solver checks. The standalone owner supports push/pop
and retry. Pipeline statistics expose imports/exports, visits, materializations,
committed steps, sharing trials/completion, allocated/query-node peaks and undo/
history peaks. Peaks include speculative/transient states, not just committed
phase endpoints; assertion materializations are not counted as bridge export
visits, so explicit exports and materializations must also be inspected.

### N4 [Stage 3 delivered]: bounded whole-query lookahead remains opt-in

Enable `arena_query_lookahead=true` on `arena-pipeline`. It runs after equation
reduction and before sharing; requesting query mode suppresses legacy local
lookahead, including when both flags are set. Defaults remain unchanged.
The query trial limit defaults to 128, chain depth to 2 (hard cap 16), and
snapshot live/retained node-entry limit to 4096. It reuses the existing local
candidate, extra-node and per-action normalization-step allowances.

Watches encode root slot, argument path, candidate ID, source root/use guards
and selected rule. Candidate IDs are sorted before truncation. Each next-action
search takes a fresh whole-query snapshot; every commit rebuilds watches and
retains full completion sweeps. Intermediate states can be neutral or worse,
but joint replay must reproduce the final strictly improving cost and complete
shape/sharing metadata. Probe scopes, quotas and search paths restore on
budget failure and exceptions. No watch or speculative handle survives the call.
Parent links avoid quadratic snapshot path storage; bounded candidate paths
are constructed on demand.

Supported frozen prefixes seed immutable cost context, not mutable query roots.
Their original version recipes remain priced even when suffix normalization
would otherwise make them appear freed. Existing dependent-expression symbol
freezing protects prefix variables. Prefix formulas, proofs and dependencies
are never republished or rewritten by this phase. A quantified/non-ground
prefix visibly skips query and local lookahead, while the supported suffix
continues through Stage 2. Query-mode import counts include prefix seeds.

`arena-pipeline.lookahead-*` statistics expose trials, accepted/actions/joint
chains, rejected probes, budgets, watch rebuilds, completion/trial-limit calls,
prefix skips, estimated gates and live-footprint changes. Completion exhausts
the configured bounded neighborhood, not all possible chains or the entire
pipeline. Capped search can retain validated improvements; replay mismatch or
cancellation throws and restores the enclosing call.

### N5 [Stage 4 delivered]: bounded modular planning and actual-circuit admission

`arena_linear=true` enables linear planning on `arena-pipeline`, after equation
reduction/query lookahead and before sharing. Defaults and the QF_BV preamble
are unchanged. It introduces no variable elimination or new reconstruction
entries; existing native rewrite proofs/dependencies compose through the
assertion bridge, and previous equation definitions retain their model trail.

The phase snapshots live/retained nodes through `query_view` and plans without
replacing live terms. It builds only forms needed outside other forms, shares
binary prefixes, and measures both candidates in a private manager under the
parent's remaining resource allowance. Strict gate decrease admits the complete
plan; equal/growing circuits, bounded planning and guard exhaustion publish
nothing. Root publication charges the pipeline's shared committed-step budget;
failure after an earlier root update rolls back the entire phase/enclosing call.
Native planning charges solver resources and can create declarations, so unlike
the legacy private-manager probe it does not promise source-AST-ID/counter
purity on rejection. No assertion ASTs are exported/reimported for planning
or guard measurement.

Limits default to 16,384 live/retained snapshot entries, 65,536 cumulative
sparse-form entries, and 1,000,000 combined before/after guard bits:
`arena_linear_max_query_nodes`, `arena_linear_max_form_entries`,
`arena_linear_size_guard_max_bits`. Snapshot, form, materialization and bit
bounds protect separate work. The linear result distinguishes disabled,
unchanged, accepted, rejected, over-cap and private-guard-limit outcomes;
none is a pipeline fixpoint claim. Adapter `arena-pipeline.linear-*` statistics
report accepted/rejected/capped/limited/skipped calls, committed sum/equality
counts, candidate gates, cumulative form entries and guard bits.

Frozen context is imported for either query lookahead or linear planning and
is priced from original immutable recipes. It is not a mutable candidate,
and prefix formulas/proofs/dependencies are never republished. A quantified/
non-ground prefix visibly skips linear/query/local lookahead while retaining
the existing Stage 2 supported-suffix path. The whole suffix admission,
symbol-freezing and staged final-publication contracts remain unchanged.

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

Stage 5 deliberately admits only ordinary recursive expression rewriting,
not the entire mirrored API. Its compatibility inventory is:

| Contract | Stage 5 policy |
|---|---|
| Explicit enablement | Local `arena_backend=true`, default false, exposed by `th_rewriter::get_param_descrs` and ordinary `simplify`. No default solver/preamble switch. |
| Input language | Ground monomorphic Bool/BV applications and uninterpreted constants only. Basic truth/equality/distinct/connectives/ITE; BV numerals, negation/add/subtract/multiply, AND/OR/NOT/XOR, concat/extract/extensions and signed/unsigned comparisons. Every visited result sort must be Bool/BV; BV widths are at most 256. Division, shifts, conversions, overflow predicates, UF applications, other theories and binders stay legacy. |
| Admission bounds | At most 4,096 root/argument-occurrence visits, with shared nodes expanded once and sparse call-local marks rather than storage indexed by unrelated AST IDs. Admission is iterative, resource-charged and read-only; a cap routes the original whole call to legacy. This bounds admission, not downstream output/work. No trial arena import followed by legacy retry. |
| Options | Only `arena_backend`, `cache_all`, `flat`, `flat_and_or`, `elim_and` and `sort_disjunctions` are admitted as explicit rewrite parameters. Forwarded solver metadata `unsat_core` is also allowed; it does not change rewriting policy. Any other key, including explicit resource parameters, or any populated global `rewriter` parameter module selects legacy conservatively. Describing an option is not evidence that the native backend implements it. |
| Normalization policy | Native associative flattening uses the legacy, non-DAG-aware policy. Experimental lookahead, query optimization, linear planning and equation solving are not enabled by this facade switch. Equivalent formulas need not have identical native/legacy normal forms; no complete lowering or evaluation postcondition is promised. |
| Specialized entry points | Binding substitution, shallow `mk_app`/`mk_eq` and `reduce_quantifier` remain legacy, regardless of whether a different expression call was admitted. Their existing argument traversal, shifting and pattern contracts are unchanged. |
| Substitution/dependencies | An installed substitution, even an empty one, selects legacy. Cache invalidation on opted-in parameter/setter changes preserves its pointer and accumulated dependencies. Explicit `reset`/`cleanup` retain their existing legacy meanings; mutation of a substitution still requires the legacy caller's invalidation protocol. Native calls do not clear previously accumulated dependencies. |
| Proofs/resources/failures | Admitted calls use native proof extraction. Admission and rewriting honor the manager resource limit; outer output restoration and cancellation suppression remain intact. Resource/proof exceptions never trigger a second backend attempt. Cancellation before backend entry reports zero rewrite steps, not an earlier legacy call's count. |
| Cache/statistics | Each backend owns its cache; parameter changes discard native state and invalidate legacy state, while supported setters invalidate both without dropping substitutions. Cache size sums retained entries; rewrite steps refer to the last expression backend, not shallow construction. `rewriter.arena-calls` and `rewriter.legacy-fallbacks` expose actual dispatch, alongside native arena counters. |

The acyclic component boundary is now:

```text
rewriter       -> arena -> ast, params, util
bit_blaster    -> rewriter
arena_pipeline -> arena, bit_blaster
simplifiers    -> arena_pipeline, ...
```

`assertion_bridge.cpp`, `linear_bv.cpp`, `solve_eqs_arena.cpp` and
`solve_eqs_plugin.cpp` remain in their source directory but compile in the
higher-level component. Core users can still include the neutral
`rewriter_types.h` status/exception definitions without linking the legacy
driver. `test-arena-core` builds and runs a proof-enabled BV rewrite linked
only against core arena dependencies. The legacy facade implementation and
the circuit guard's template-backed sharing/bit-blasting are not retired.

### N3 [closed in Stage 1]: arena CI covers adapters and provenance

The `arena-quality.yml` pull-request path filter now includes
`src\ast\simplifiers\solve_eqs_arena.h` and
`max_bv_sharing.*`, tactic headers/sources, arena scripts, verified-source/
provenance inputs, and `arena_unit_tests` external replay adapters. A coverage
check includes all manifest-hashed inputs. The normal gate also runs external
adapter unit tests; both fatal sanitizer jobs remain enabled.
Stage 4 adds the shared form/circuit helpers, bit-blaster sources and legacy
`bv_canonical_sums.*`/tests to triggers, and runs the legacy linear suite in
both native and sanitizer jobs.

Include future orchestration
and compatibility tests, and explicitly run enabled-lookahead and solve-eqs/
reconstruction quality cases. Retain the fatal sanitizer jobs. A workflow
definition or synthetic reference-manifest test is not evidence that a full
pinned benchmark/differential campaign has passed.

### Assurance evidence has improved, but has distinct scopes

The checked-in `arena_unit_tests\results.json` now records **1,145** rows:
1,140 native PASS, one known legacy mismatch and four unsupported inputs;
Pulse replay has **305 ACCEPT / 836 PARTIAL**, with four without replay.
The receipt identifies base revision
`79bcbaa8026ce3798c76e6f0f49fd9710f314c7d`. These counts were recomputed from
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
| 2. Establish one goal-owned pipeline [delivered, bounded scope] | Opt-in `arena-pipeline` tactic/simplifier imports a supported whole suffix once, then normalizes, solves equations and performs BV sharing in the same arena. Final extraction/reconstruction is staged; the core call is transactional and shares a committed-step budget. Linear migration remains Stage 4. | Native separate-owner comparison, original-model validation after drops, unsat-core/proof provenance, frozen prefixes, assumptions, incremental replay and cancellation/retry pass. The focused fixture avoids 13 sharing import visits. Ground quantifier-free admission and per-`reduce` ownership remain explicit; defaults are unchanged. |
| 3. Unify query costing; add user lookahead [delivered, bounded scope] | Read-only live/immutable-prefix cost, shape, root/use and footprint views; shared saturation with explicit legacy policies; stable descriptors and bounded dynamic result/user chains; joint replay. Call/trial-local watches rebuild fully after actions/commits instead of introducing persistent event caches. | Retained-root/prefix counterexamples reject local-only wins; joint enablement, replay mismatch, cancellation/retry, capped discovery and deep snapshots pass. Five targeted mutants are killed/restored. Actual circuit/CNF comparison is unchanged despite estimated gate improvement; default remains off pending pinned end-to-end evidence. |
| 4. Move linear/sharing optimization into that pipeline [delivered, bounded scope] | Opt-in arena-native modular planning shares form arithmetic/circuit measurement with the legacy pass, uses Stage 3 snapshots and the Stage 2 owner, emits shared binary prefixes and retains global actual-circuit admission. Sea-mlir's frequency/site policies remain optional tuning, not a second implementation. | Native semantic/proof/hash, width/truncation, prefix-growth, frozen/unsupported-context, cancellation/guard-limit and partial-publication rollback controls pass. Public models, cores, incremental scopes and caps pass; focused equality CNF drops 198 to 16 clauses. Sparse-vector work remains capped; pinned solver time/memory and default promotion remain separate gates. |
| 5. Replace the `th_rewriter` backend in controlled scopes [delivered, bounded scope] | Default-off `arena_backend` dispatches admitted ground Bool/BV recursive calls through the native facade. Input/configuration admission precedes import; unsupported calls remain wholly legacy. Split `arena_pipeline` removes the core reverse dependency before adding `rewriter -> arena`; a standalone core executable validates the link boundary. | Selected semantic/proof/width, cache/setter, dependency, cancellation/retry and public incremental tests pass; mixed arithmetic/sequence, binders, binding operations, wide/capped inputs and unsupported options exercise legacy fallback. Broader native theory/option parity and representative corpus/default-promotion campaigns remain open. No legacy traversal inside native plugins and no exception-triggered backend retry. |
| 6. Migrate specialized template consumers by contract [first consumer delivered] | `maximize_bv_sharing_rw` now uses typed arena structural/application-callback traversal; its existing shallow AST pair heuristic, scopes and translation remain. The ordinary simplifier, asserted-formulas preprocessor and shared-circuit guard use it. General substitutions, binder-aware transforms, evaluation, complete lowerings and solver-specific configurations remain separate migrations. | Each client meets its own postcondition and tests. Preserve evaluation/model completion, lowering completeness, scoped bindings, pre-visit pruning, macro expansion, proofs and any resume contract; an ordinary simplifying plugin is not a drop-in replacement. Max-sharing's callback, cache-retention and resource controls are described below. |
| 7. Retire the template implementation | Max-sharing's production template object and direct simplifier include are removed. Eliminate the remaining real template instantiations before deleting `rewriter_def.h` and unused core/cache code. Keep neutral status/exception utilities separate from legacy traversal. | Zero direct includes **and** zero transitive/template users across all build targets; clean CMake/Ninja shell/libz3/test/binding builds, applicable alternate builds, full unit tests and affected binding examples. The arena-to-legacy component edge was removed before stage 5's backend dependency reversal. |

Some work is independent: strict lifecycle export/reconstruction admission and
the broader producer/replay coverage campaign can advance alongside stages 1-4.
They must not be conflated with native parity or used to postpone the immediate
ownership/cost fixes.

**Next implementation work: continue Stage 6, one specialized consumer at a time.**
Max-sharing is the first bounded migration, not completion of the inventory.
Before moving general substitution, support its get-substitution-first frontier:
`default_expr_replacer` skips children of a replaced node, whereas whole-input
arena import still visits them. A wrapper that merely simplifies first or
removes an include does not preserve that resource/pruning contract.
Binder-aware transforms, evaluation and complete lowerings retain separate gates.
The component dependency reversal is delivered, but `th_rewriter` still
contains its legacy fallback backend and the circuit guard still uses
template-backed bit-blasting. Neither is template retirement.
Keep the facade selector, linear/lookahead modes and default-promotion work
separate while pinned solver time/memory and broader parity campaigns remain open.

### Practical migration inventory

| Consumer class | Representative source anchors / requirement |
|---|---|
| Common theory facade | `src\ast\rewriter\th_rewriter.cpp`: explicit native admission/dispatch plus the retained `th_rewriter_cfg`/template fallback. Extend the documented language/options only with matching postcondition, dependency, proof, cache and resource controls. |
| Sharing and linear passes | `maximize_bv_sharing_rw` no longer derives from `rewriter_tpl`, and `maximize_ac_sharing` no longer derives from `default_rewriter_cfg`. The ordinary simplifier's direct template include is gone. Its AST pair kernel and the circuit guard's template-backed bit-blaster remain; do not count them as native kernel/lowering migrations. |
| Structural substitution/binders | `src\ast\rewriter\expr_replacer.cpp`, `cached_var_subst.cpp`, `rewriter.h`: binding direction, capture avoidance, scope caches and proof/dependency composition. Reuse arena binder primitives where their contracts match. |
| Evaluation | `src\model\model_evaluator.cpp`: `evaluator_cfg` and `rewriter_tpl` implement interpretation lookup/completion and evaluation settings, not merely simplification. |
| Lowering | `src\ast\rewriter\bit_blaster\bit_blaster_rewriter.cpp`, `src\ast\fpa\fpa2bv_rewriter.cpp`, PB/enum encoders: total supported lowering, fresh-symbol/model/proof obligations and recursive traversal hooks. |
| Solver-specific rewrites | Existing includes in `src\smt`, `src\qe`, `src\muz`, `src\solver` and tactics: classify custom configurations before migration; changing `th_rewriter` alone does not remove these template users. |

### Stage 6: bounded max-sharing migration

The typed `app_rewriter` has no parameter/backend selector and cannot install
theory plugins, substitutions, custom pre-visit pruning or resume behavior.
It preserves structural binders, metadata and annotation traversal, including
the legacy proof-mode-dependent no-pattern filtering. It neither performs DER
nor drops unused declarations. Callback replacements are final, same-sort
results, with supplied proofs or the same trusted local-rewrite obligation
as the former shallow kernel; no new external proof admission is claimed.
The adapter captures proof mode at construction, like the former driver.

The existing BV add/mul/or/and pair catalogue, first-numeral handling,
128-operand reuse threshold, scopes and translation are unchanged.
`arena=true` still selects the separate goal-wide compression algorithm;
its default and proof-support gate are unchanged. Only the ordinary
pair-sharing traversal moved. The circuit guard also uses this adapter, but
still exports to a private AST manager and invokes the legacy bit-blaster.

The structural facade snapshots real source sharing before callback/proof
materialization, discounts import/template pins, excludes constants and the
current root from persistent memoization, and does not reuse an old child
cache entry as a new call's root. This matters outside BV: retaining an
otherwise-unshared Boolean child can disable clause distribution. Cancellation
clears the pair lookup and traversal caches as in the former driver and
propagates rather than returning an apparently successful unchanged result.
Traversal visit counts and memo lifetimes are not a bit-for-bit legacy policy;
after catalogue reset, equivalent opportunistic sharing trees can differ.
Reset/pop are not a new catalogue allocator-failure atomicity guarantee.

Before importing, the wrapper scans for a registered n-ary BV target or any
binder. An input with neither is provably unchanged and gets a reflexive
result without arena import; binders always traverse so annotation behavior
is preserved. The no-op path retains the existing bounded `act_cache`
ownership of genuinely shared unchanged subterms, including proof-cache keys.
This neutral AST cache is not template traversal; dropping those references
changed a proof-enabled sequence cancellation/retry fixture enough to exhaust
its fresh budget. The preflight avoids charging unrelated string/arithmetic preprocessing
for an import/export round trip without discarding its bounded memo ownership.
Targeted calls still import the whole input,
and callback materialization/import has a real boundary cost. No zero-overhead,
default theory promotion, or pinned performance claim follows from this port.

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

**Fresh Stage 2 validation:** the same Release shell/test/library/Python targets
build successfully. All five named native arena suites and all **24**
source-rooted public Python tests pass; full `/j:2 /a` also passes **154 tests,
zero failures** (103.4 seconds). SMT SAT/model, Python SAT/model, version and
CLI-help smoke checks pass with checkout bindings/DLL pinned.

`arena_goal_pipeline` checks both proof modes and hash-consing settings,
post-sharing assertion freshness, separate-owner output equality, original
model reconstruction, dependency/proof preservation, frozen prefixes, replayed
assumptions, and failed-call rollback/retry after equation work. Its shared owner
records **16 initial import visits**, no intermediate materialization/export
visits before final read, and a **12-query-node high-water mark**. The separate
sharing owner records **13 additional import visits**; the pipeline avoids those
visits and commits one sharing step. These are focused structural/boundary
measurements, not a pinned performance campaign or a global fixpoint claim.
Public tests additionally cover a reconstruction chain, tracked UNSAT cores,
whole-goal quantifier admission, zero-trial partial completion and incremental
simplifier push/pop.

**Fresh Stage 3 validation:** Release shell/test/library/Python targets build.
All five named native arena suites and all **27** source-rooted public Python
tests pass with checkout bindings/DLL pinned. Full `/j:2 /a` passes **154 tests,
zero failures** (109.5 seconds). SMT SAT/model, Python SAT/model, version and
CLI-help checks pass.

Native controls cover proof/hash modes, retained roots, two immutable prefixes,
unsupported prefix admission, scoped rollback, cancellation/retry, replay
mismatch and a 10,000-deep snapshot/path. A synthetic joint chain deliberately
worsens estimated gates **32 -> 40**, then improves them to **24**; depth-one
search rejects it. A positive extraction improves estimated gates **8 -> 4**;
retaining the expensive sum rejects that local-only win. Interrupted child-watch
discovery still admits a later valid branch and reports partial completion.

Five temporary mutants fail as intended (exit 114): unsorted candidate IDs,
stale child-watch snapshots, committed speculative probes, omitted immutable
prefix cost, and omitted search-path restoration. All are restored, followed by
the final passing targeted validation.

The fair public circuit comparison uses Stage 2 output, not raw unnormalized
input. Query mode off/on both produce **74 clauses, 123 nodes, 255 edges and
231 literals** after bit-blast/CNF. This is no measured circuit improvement,
despite the lower word-level gate estimate. No pinned solver time/memory
campaign or default-promotion evidence is claimed.

**Fresh Stage 4 validation:** Release shell/test/library/Python targets
build. The five arena suites plus `bv_canonical_sums` pass; all **30**
source-rooted public Python tests pass with checkout modules/DLL pinned.
SMT SAT/model, Python SAT/model, version and CLI-help smoke checks pass.
Full `/j:2 /a` passes **154 tests, zero failures** (116.2 seconds).
The legacy suite also exercises rejected-probe source-ID/resource purity,
ensuring the shared arithmetic/guard refactoring preserves that contract.

Native linear controls cover both proof/hash modes, widths **2/4/8/72**,
modular coefficients, negative/complement sums, unit/non-unit sum multiples,
low extracts through zero extension and narrowing, balanced equalities and
the one-bit exclusion. They check no source assertion materialization during
planning/guarding, immutable/unsupported prefixes, nested scopes, cancellation,
private guard limits, retry, and failure after the first of two published roots.
A million-bit unrelated output is rejected by the bit cap before blasting.
Shared-leaf fanout families at 16/64/256 roots admit common-prefix sharing with
at most three live nodes, six peak nodes and six charged form entries per root.

Geometric subtraction-prefix fixtures have **81 / 321 / 1,281 live nodes**
for **16 / 64 / 256** prefixes in both hash modes. The 256-prefix circuit drops
**24,788 -> 23,768 gates**; 64 coefficient-3 prefixes have **386 nodes** and
**9,876 -> 9,624 gates**. A 512-prefix call reaches **65,340 charged form entries**,
then caps before exceeding the 65,536-entry allowance and leaves all roots
unchanged. These bound live output and total planned work, not an asymptotically
linear sparse-form algorithm or physical-history reclamation.

Five temporary mutants fail (exit 114) and are restored: omitted immutable
prefix cost, omitted phase rollback, accepting equal-size circuits, unresolved
bit-selection wires, and unshared coefficient numerals. The latter fails the
weighted-prefix live-node bound. Final targeted validation runs after restoration.

The public balanced-equality fixture compares query-linear off/on after Stage 2:
CNF **198 -> 16 clauses**, **304 -> 48 nodes**, **699 -> 48 edges** and
**646 -> 32 literals**. The multi-root shared-negation counterexample and
low-bit context reject apparent word-level wins. These focused measurements
are not a pinned solver time/memory campaign; default QF_BV integration and
proof-producer/lifecycle admission campaigns remain open.

**Fresh Stage 5 validation:** Release shell/test/library/Python targets and
the new standalone `test-arena-core` build and run. Its actual link command
contains no legacy rewriter, bit-blaster, `arena_pipeline` or `libz3`.
All six named native suites pass after restoring the temporary mutants;
full `/j:2 /a` passes **154 tests, zero failures** (116.2 seconds).
All **34** source-rooted public Python tests pass with checkout modules/DLL
pinned; SMT SAT/model, Python SAT/model, version and CLI-help smoke checks pass.

Native facade controls cover both proof modes, widths **1/8/65/256**,
proof facts/checking and semantic equivalence, real dispatch counters,
cache hits, in-place rewriting, supported setters/parameter changes,
dependency retention, cleanup, toggling and cancellation/retry. Arithmetic,
sequence, UF applications, binders/free variables, null/inverse bindings,
shallow construction, width 257, the source admission cap and unsupported
local options exercise the legacy boundary. Explicit finite-step failure
matches a legacy reference, including original output and cleared proof.
Interrupting admission after a legacy call does not expose stale step counts.
Public controls cover actual selection through ordinary `simplify`, retained
statistics after tactic cleanup, original models, proofs/tracked cores,
incremental push/pop and assumptions. A child process tests global rewrite
options without mutating the parent test process.

Three temporary mutants are killed and restored: removing the substitution
admission guard and clearing a substitution during parameter invalidation
both fail native validation (exit 114); removing global-option admission
fails the public selection assertion. No fresh sanitizer/F*/external proof
campaign or representative solver time/memory campaign is claimed.
The delivered native language/options remain deliberately narrower than
the standalone arena facade, and legacy/template retirement is still open.

**Fresh Stage 6 validation:** Release shell/test/library/Python targets build;
the standalone core test also exercises a structural callback with only the
basic AST plugin. Its actual link still excludes legacy rewriting,
bit-blasting, `arena_pipeline` and `libz3`.
Final `/j:2 /a` passes **155 tests, zero failures** (115.7 seconds).
All **34** source-rooted public Python tests and **18** external-adapter unit
tests pass; **2** real-campaign tests remain skipped. SMT/model, Python/model,
version, help and diff checks pass. The Stage 4 circuit/CNF fixture retains
its **198 -> 16 clauses** result; lookahead's CNF remains unchanged.

The new `arena_bv_sharing` suite compares the retained shallow kernel under
the new traversal and a test-only legacy driver in both proof modes.
Controls cover all four supported families, arities **3/4/17/127/128/129**,
first numerals, cross-root pair reuse, scopes/reset, translation, a **2,048**
deep UF context, quantifiers/lambdas, pattern/no-pattern behavior, metadata,
unchanged Boolean/arithmetic contexts and construction-time proof mode.
After catalogue reset, a solver checks both outputs against the original
instead of assuming canonical sharing. Direct callback tests check final
replacement semantics, same-sort validation, cache reuse, strict failures,
output/proof publication and resource cancellation/retry. Global rewrite
options do not leak into structural policy.

Full-suite validation exposed and fixed two migration-specific regressions:
transient import references masquerading as source sharing, and loss of
bounded no-op/proof-key cache ownership. The existing `flatten_clauses` and
`seq_eq_facet` suites pass unchanged, including their original resource
budgets. CI now runs these alongside max-sharing/simplifier regressions.
Six temporary mutants fail (exit 114) and are restored: revisiting a final
callback result, enabling binder reduction, using the ordinary facade's
failure-publication behavior, suppressing cancellation, dropping proof-key
ownership, and counting import pins as real sharing. Final full validation
runs after restoration. No fresh sanitizer/F*/external proof campaign or
pinned solver time/memory campaign is claimed.

Run the named native suites explicitly:
`rewrite_arena`, `arena_rewriter`, `arena_bv_sharing`, `arena_seq_rewriter`,
`arena_theory_plugins`, `arena_certified_expansion`, `bv_canonical_sums`,
`simplifier`, `flatten_clauses`, `seq_eq_facet`. Use source-rooted
`examples\python\test_arena_rewriter.py` discovery with checkout Python modules
and native library pinned. Build/run `test-arena-core` to retain the independent
core link boundary. After implementation changes, also run the basic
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
checked-in receipt totals. Stage 1-4 validation is not a sanitizer,
producer-verification, external-checker or pinned performance
campaign; those remain promotion gates at the appropriate stages.
