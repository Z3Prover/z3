# Arena porting guide

## Recommendation and scope

Prioritize **connected preprocessing passes that can share one arena**:
value propagation, equation solving, unconstrained elimination, contextual
simplification and BV sharing. Complete their semantic and parameter coverage
before attempting a wholesale replacement of Z3's AST infrastructure.

The objective is to avoid constructing globally managed ASTs for intermediate
terms, reuse occurrence information, and defer expression/proof materialization.
Merely replacing a traversal class does not achieve all three objectives.

This assessment is based on the `arena` worktree at
`392746168c5f11dde560c758f010554c40188f3c`, reviewed on 2026-12-16. It includes
the equation-plugin extensions described in `Arena.md`:
integer-quotient isolation, datatype projections, sequence/string extraction,
floating-point negation and reordered array indices, together with the
opt-in ground/quantifier-free `propagate-values-arena` port added by
this milestone. The latter preserves proofs, dependencies and frozen prefixes;
its current boundaries and validation commands are recorded in `Arena.md`.

Priorities and effort below are engineering judgments, not benchmark results
or calendar estimates. Existing reports contain historical snapshots; current
implementations, explicit admission guards and matching receipts take precedence
over an older statement that a feature is missing.

## 1. What is already ported

| Area | Current implementation | What remains |
|---|---|---|
| Term storage, uses and rollback | `src\ast\arena\rewrite_arena.h/.cpp`, `rewrite_arena_bridge.h/.cpp` | Profile history, ancestor invalidation and materialization costs; do not rebuild this infrastructure. |
| General rewriting | `src\ast\arena\arena_rewriter.h/.cpp`, `rewrite_builder.h/.cpp`, `rewriter_plugin.h` | Close measured rule/parameter gaps and migrate suitable callers. |
| Theory-local reductions | Native Basic, arithmetic, BV, array, sequence/regex, character, datatype, finite-domain, finite-field, finite-set, FP, PB and recursive-function modules under `src\ast\arena` | Registration is not full rule parity, option parity or full certification. Port missing signatures incrementally. Arithmetic factoring also already has an arena implementation. |
| Binders and substitution | `arena_der_rewriter.h/.cpp`, `quantifier_rewriter.h/.cpp` and the arena facade | Reuse these services for additional clients; more sophisticated quantifier passes are separate work. |
| Equation solving | `solve_eqs_arena.h/.cpp`, `solve_eqs_plugin.h/.cpp`, `solve_eqs_theory_plugins.cpp`, `assertion_bridge.h/.cpp` | Contextual extraction, remaining non-invertible forms, inference proofs and broader lifecycle certification. Basic/BV are no longer the only extractors. |
| Unconstrained elimination | `src\ast\simplifiers\elim_unconstrained_arena.cpp` | Scheduling and orphan retirement are arena-driven, but theory inversion still uses AST-based `expr_inverter`. It shares the legacy pass's acceptance rule (monomorphic uninterpreted constants outside every binder; `unconstrained_candidate.h`) and, like it, passes proof-mode goals through unchanged. |
| Value propagation | `src\ast\arena\value_propagator.cpp`, `src\ast\simplifiers\propagate_values_arena.cpp` | Initial opt-in ground/quantifier-free port with live-user scheduling, native term matching and assertion-version proofs. Pipeline wiring and binder-aware propagation remain. |
| Contextual equations | `src\ast\arena\context_solver.cpp`, `src\ast\simplifiers\solve_context_eqs_arena.cpp` | Opt-in dominator-scoped, same-model rewriting with residual guards and componentwise non-growth. Witness-producing elimination, binder support and pipeline integration remain. |
| BV linear normalization and compression | `src\ast\arena\linear_bv.h/.cpp`, `rewrite_session.h/.cpp`, `query_lookahead.h/.cpp` | Broader integration and measured candidate quality. These are not missing ports. |
| Specialized structural traversal | `src\ast\arena\app_rewriter.h`; `src\ast\rewriter\maximize_ac_sharing.h` uses it | The AC pair-sharing kernel remains AST-based. Traversal migration is not native-kernel migration. |
| Public integration | `arena-simplify`, `solve-eqs-arena`, `arena-pipeline`, `elim-unconstrained-arena` and optional arena BV sharing | These are opt-in boundaries, not a global conversion of every simplifier or solver. |

Two configuration mechanisms must not be confused:

- `tactic.arena_simplify=true` selects the actual arena tactic when simplify
  tactic instances are constructed. It defaults to false and does not replace
  internal theory rewriters, existing instances or every preprocessing pass.
- `rewriter.arena_backend=true` is a guarded, whole-call adapter in
  `src\ast\rewriter\th_rewriter.cpp`. Its admitted Bool/BV language and parameter
  context are deliberately restricted. It is not a general parity switch.

## 2. Recommended porting order

Effort is relative: **M** is a bounded pass with existing services; **L** requires
new scoped analysis or substantial reconstruction; **XL** crosses a major
encoding, proof or solver interface. A small subset can be much cheaper than
the whole module.

| Priority | Module or workstream | Principal benefit | Effort / principal tradeoff |
|---|---|---|---|
| P0 | Extend the existing goal-owned arena pipeline | Eliminate repeated import/export between adjacent passes | L; couples pass lifetimes, transactions and model trails |
| P0 | Extend/integrate `propagate_values` port | Reuse live uses instead of repeated formula-wide propagation sweeps | M; initial opt-in port exists, with binder support and shared-pipeline integration remaining |
| P0 | Remaining `th_rewriter` rule/option parity | Makes more real callers eligible for arena execution | M-L per family; duplicate normalizers and normal-form drift |
| P1 | Extend the dominator context port and remaining `extract_eqs` cases | Expose eliminations beyond top-level equations | L; initial guarded substitutions and dual guarded-definition extraction exist; declaration elimination and non-invertible laws still need model witnesses |
| P1 | Native kernels for existing unconstrained elimination | Remove repeated AST materialization around `expr_inverter` | M-L per theory; inverse-model reconstruction is essential |
| P1 | Native AC pair sharing and additional BV preprocessing | Preserve shared circuits across normalization and slicing | L; smaller word DAGs can produce larger Boolean circuits |
| P1 | `bound_simplifier`, BV bounds and dominator simplification | Reuse contextual facts and reschedule only affected terms | L; context-sensitive caches and explanations are difficult |
| P2 | ITE, NNF and binder-oriented simplifiers | Reduce temporary DAGs in transformation-heavy pipelines | L; expansion, binders and fresh definitions change the contract |
| P2 | Bit-blaster and Boolean circuit construction | Avoid large volumes of intermediate Boolean AST allocation | XL; high potential, but a major circuit/model/proof migration |
| P2 | PB/cardinality and FP encoding passes | Keep lowering pipelines in one representation | L-XL; side constraints, fresh variables and model converters |
| P2 | Demodulation, lambda macros and selected structural clients | Reuse traversal, substitution and affected-user scheduling | M-L for bounded clients; global matching/indexing can dominate |
| Later | EUF completion, fold/unfold, general QE and solver internals | Potential longer-term sharing across larger algorithms | XL; arena directed rewriting is not an e-graph or solver state |

P0 does not mean port every theory rule before using the arena. Maintain an
explicit supported subset and choose the next rule or caller from minimized
gaps and profiles.

## 3. What each port involves

### 3.1 Shared preprocessing ownership

**Starting points:** `solve_eqs_arena::reduce_pipeline`,
`src\ast\simplifiers\solve_eqs_arena.h`,
`src\ast\arena\rewrite_session.h` and
`src\ast\simplifiers\dependent_expr_state.h`.

The current pipeline already shares an arena across normalization, equation
solving and BV processing. Generalize that ownership rather than introducing
another unrelated term store. Unconstrained elimination currently creates its
own call-local arena and is an integration candidate, not an already shared
pipeline stage.

Required work includes common assertion/root access, frozen-prefix handling,
pass-local checkpoints, shared resource accounting and an ordered model trail.
Export at the next genuinely AST-based consumer, not after every internal pass.
Invalidate or version analyses when roots, substitutions, parameters or
declarations change.

**Benefits:** amortized import cost, preserved sharing between passes and fewer
intermediate proof/expression objects.

**Tradeoffs:** a longer-lived arena retains more history and pinned identities.
Pass failure must restore assertion visibility, graph state and reconstruction
metadata together. Larger islands are not automatically faster; measure their
peak memory as well as time.

### 3.2 Value propagation and contextual simplification

**Sources:** `src\ast\simplifiers\propagate_values.cpp`,
`solve_context_eqs.h/.cpp`, `bound_simplifier.h/.cpp`,
`dominator_simplifier.h/.cpp` and `bv_bounds_simplifier.cpp`.

Legacy `propagate_values` rebuilds sharing information and performs bounded
forward/backward rounds through the assertion suffix. The initial
`propagate-values-arena` port now schedules affected users, preserves immutable
prefixes, and retains proof-carrying fact templates so changed arguments expose
new compound-term matches. Theory value classification still uses the AST
plugin contract. Quantified/open goals are conservatively unchanged; the next
steps are binder-aware scheduling and wiring the borrowing engine into the
existing shared owner. Its fixed-point/step-budget contract is deliberately
separate from legacy `max_rounds`.

The opt-in `solve-context-eqs-arena` pass uses an arena-native dominator tree,
not the legacy nested-equation safety traversal. Explicit control vertices
introduce sequential AND/OR facts, ITE branch conditions and implication
antecedents. Scoped substitution caches include context identity; separate
edge results prevent assumptions from leaking through shared nodes. The
existing equation plugins supply solved forms, but guarded preprocessing
consequences are not invoked on local facts.

Whole-query gates, distinct nodes and edges must each not increase, including
frozen assertion versions. Defining guards remain, preserving the original
models, proofs and dependencies without a model converter. This is not yet
legacy contextual declaration-elimination parity: fresh modulo witnesses,
quantified inputs and branch-dependent model reconstruction remain unported.
The initial pass is forward-context/order sensitive and is not an implicit
stage in `arena-pipeline`. `Arena.md` records its focused validation cone.

For arithmetic/BV bounds, retain the established interval and arithmetic
engines initially; map their variables to arena terms and adapt their consumers.
An arena term ID alone is not a valid cache key for a result that depends on a
branch assumption, bound scope or substitution environment.

**Benefits:** these passes repeatedly revisit overlapping terms, making them
good candidates for use-driven scheduling.

**Tradeoffs:** a contextual fact cannot justify an unconditional replacement
elsewhere in the DAG. Preserve dependencies, contradiction explanations, strict
versus nonstrict bounds, signed/unsigned BV semantics and scope rollback.
The existing arithmetic bound simplifier does not support proofs; do not
silently advertise proof support after changing its representation.

### 3.3 Complete the equation-solving and elimination ports

**Sources:** `src\ast\simplifiers\extract_eqs.cpp`,
`solve_eqs.cpp`, `src\ast\arena\solve_eqs_theory_plugins.cpp`,
`src\ast\converters\expr_inverter.h` and
`src\ast\simplifiers\model_reconstruction_trail.h/.cpp`.

Extend the existing plugin system rather than implementing independent
arithmetic, array or datatype equation solvers. Useful remaining targets include
the legacy `eliminate_mod` behavior, broader safe contextual extraction and
selected non-invertible BV equations.

The current native extensions already handle integer quotients with residual
divisibility constraints, constructor-field consequences and sequence
concatenation consequences. They are not unrestricted inverses. Preserve
constructor recognizers, other fields, string prefix/suffix conditions and
minimum lengths. Multi-constructor accessors are not generally bijections.

Separate three operations:

| Operation | Required justification |
|---|---|
| Replace an equation by an equivalent solved equation | An equivalence valid under the stated guards |
| Add a solved consequence while retaining the source | An inference from explicit premises, with their dependencies |
| Eliminate using fresh witnesses or abstraction | Equisatisfiability plus a model-extension construction |

Do not label the third operation as an equality rewrite. The existing
unconstrained pass uses an explicit proof-disabled elimination API and reuses
`expr_inverter` model definitions. Port its hottest per-theory inverter kernels
to arena nodes while retaining that reconstruction protocol. Hide auxiliary
symbols and compose inverse definitions in the correct reverse order.

**Benefits:** cascading elimination can reuse unique live occurrences and
immediately expose further candidates without rebuilding an AST reference census.

**Tradeoffs:** choice of orientation affects residual size and future solving.
The current cost heuristic may deliberately reject a valid constructor
projection that increases the DAG. Preserve this distinction between a supported
rule and a profitable default application.

### 3.4 BV sharing, slicing and linear preprocessing

**Sources:** `src\ast\rewriter\maximize_ac_sharing.h/.cpp`,
`src\ast\simplifiers\max_bv_sharing.cpp`, `bv_slice.h/.cpp`,
`bv_canonical_sums.h/.cpp` and `src\ast\arena\linear_bv.h/.cpp`.

The next sharing port is the AST-based pair-selection/construction kernel,
not the already migrated structural traversal. Use live query occurrences and
stable pair/signature tables; build selected associations directly in the arena.
Retain pair-table scoping and behavior needed by existing non-arena callers.

For BV slicing, collect boundaries and reconstruct extracts/concats through
arena builders, scheduling changed equality users rather than applying a fresh
whole-goal AST substitution. Reuse the native modular-linear representation and
shared `bv_linear_form.h` helpers instead of creating another linear algebra
implementation.

**Benefits:** avoids repeated flatten/rebuild cycles and preserves useful
prefixes, wiring and associations through to circuit generation.

**Tradeoffs:** unique-reference counts and AST IDs are not suitable substitutes
for query-aware sharing or stable ordering. Algebraically canonical flat sums
can destroy shared adders. Keep whole-query cost guards and compare actual
bit-blast gates/CNF where relevant, not just arena node counts.

### 3.5 ITE, normal forms, binders and generic substitution

**Sources:** `src\ast\simplifiers\push_ite.h`,
`elim_term_ite.h`, `blast_term_ite_simplifier.h`,
`distribute_forall.h/.cpp`, `lambda_simplifier.h/.cpp`,
`src\ast\normal_forms\nnf.h`, `elim_term_ite.h` and
`src\ast\rewriter\var_subst.h`.

Start with bounded local ITE transformations and additional clients of the
existing arena binder/substitution services. Port fresh-definition ITE
elimination and NNF/quantifier transformations separately: they maintain
definition tables, polarity, binder scope and possibly Skolemization, not merely
same-sort local rewrites.

Lambda macro elimination additionally needs definition dependency ordering,
cycle rejection, occurrence limits and proof composition. The existing
`lambda_simplifier` performs whole-assertion occurrence scans and AST
substitution; it is not replaced merely because beta reduction exists in arena.

**Benefits:** transformations that generate many temporary terms can avoid
intermediate AST allocation and share substitution machinery.

**Tradeoffs:** moving ITEs can duplicate large cones; beta reduction can expand
terms substantially. Preserve de Bruijn indices, binder depths, sorts, patterns,
no-patterns and quantifier annotations. Never reuse a memo entry across
incompatible binding environments.

Use `arena::app_rewriter` only when its contract fits: its callback receives
materialized applications and returns a final same-sort result that is not
recursively rewritten. It is a useful migration adapter, not a drop-in
replacement for every `BR_REWRITE*` traversal configuration. Do not globally
replace `expr_replacer` or `var_subst` before their clients' contracts are covered.

### 3.6 Bit-blasting and encoding passes

**Sources:** `src\ast\rewriter\bit_blaster\bit_blaster_rewriter.h/.cpp`,
`bit_blaster_tpl.h`, `bit_blaster_tpl_def.h`,
`src\ast\simplifiers\bit_blaster.cpp`,
`src\ast\rewriter\pb2bv_rewriter.h/.cpp` and
`src\tactic\fpa\fpa2bv_tactic.cpp`.

An arena-native bit-blaster is a separate project from BV word-level rewriting.
Introduce a builder interface for Boolean gates and bit vectors, then port
selected circuits while retaining the existing arithmetic/circuit algorithms.
Maintain constant-to-bit mappings, fresh-bit declarations, scoped translations,
proofs and model conversion. Choose explicitly whether the final boundary
materializes Boolean ASTs or feeds a later circuit/CNF consumer.

After that interface is useful, port PB/cardinality and FP lowering in measured
subsets. PB lowering has fresh constants and side constraints; FP lowering has
a dedicated converter and model converter. Native PB/FP simplification does
not replace these encoders.

**Benefits:** potentially removes a large population of transient Boolean
terms and preserves sharing into lower-level encodings.

**Tradeoffs:** output size may dominate regardless of allocation strategy.
Structural Boolean sharing, lazy/eager encodings, circuit shape and SAT
interfaces must remain compatible. FP adds rounding, NaNs, signed zeros and
underspecified conversions. This is high-risk work without profiles showing
that construction/materialization is a significant cost.

### 3.7 Specialist preprocessing and modules to defer

`demodulator_simplifier.h/.cpp` is a later candidate: arena users can improve
rescheduling, but matching substitutions, forward/backward indexes and instance
proofs need explicit adapters. Likewise, `seq_regular_simplifier.h/.cpp` must
retain its original-assertion/pre-normalization ordering when integrated into
an arena pipeline; it is not just another local sequence rewrite rule.

Declaration-changing passes such as `reduce_args_simplifier.cpp`,
`enum2bv_rewriter.cpp` and `src\tactic\bv\dt2bv_tactic.cpp` need fresh declaration
management and reconstruction. Consider bounded clients after the common
definition/model infrastructure is established.

Do **not** make these first-wave targets:

- `euf_completion.h/.cpp` and `fold_unfold.h/.cpp`: they use an EUF e-graph,
  explanations and, for completion, matching/conditional-rule machinery.
  Arena interning and directed replacement do not provide equality saturation.
- SAT/SMT theory state, general quantifier elimination and arithmetic decision
  procedures: their central invariants are not term-allocation invariants.
  Port isolated normalization clients where profiling justifies it.
- `ast_manager`, declaration/sort plugins, public APIs and model objects:
  retain these as ownership and interoperability boundaries. Avoid introducing
  arena-local IDs into long-lived solver objects without a separate lifetime
  design.

## 4. Non-negotiable porting contracts

**Ownership and graph semantics.** Node IDs are local to an arena and invalid
after their allocation is rolled back. Preserve pins for declarations/sorts
and immutable versions needed by proof or assertion history. For fanout and
uniqueness, use live query occurrences, including root slots and repeated
argument occurrences; physical use lists can contain dormant parents.

**Retirement is not reclamation.** Existing unconstrained elimination removes
orphan cones from live-use accounting. It does not individually recycle rows
while immutable history still refers to them. Any proposed kill/collect
optimization needs a reachability argument covering active roots, retained
definitions, proof versions, undo records and bridge caches.

**Transactions and cancellation.** Checkpoint graph, assertion, analysis and
model state consistently. Budget matching, traversal, construction and costing,
not just committed rewrites. Losing trials must not leak node handles, cache
entries, declarations or proof suffixes. Do not refund cancellation/resource
charges when rolling back logical state.

**Semantics and parameters.** Preserve sorts, arities, checked declaration
identities and parameter meanings. N-ary operators, division by zero,
out-of-range sequence operations, FP exceptional values and unsupported
signatures require explicit semantics, not guessed names or sampled behavior.
Returning unchanged is preferable to an unsupported transformation.

**Component boundaries.** The core `arena` CMake component depends on
`ast`, `params` and `util`; `rewriter` depends on `arena`.
Higher-level assertion/equation orchestration lives in `arena_pipeline`,
which can depend on `bit_blaster`. A port must not introduce the reverse
dependency cycle by calling legacy rewriting from the arena core.

## 5. Proof and validation obligations

Track these independently for each port: native behavior, model reconstruction,
native proof replay, verified producer support, replay-checker acceptance and
measured performance. A native rule label or a passing SMT equivalence query
does not establish an F* semantic theorem or native-DAG checker ACCEPT.

Consequence-producing preprocessing that lacks an inference proof must remain
disabled in proof mode, as the current guarded arithmetic/array and new
datatype/sequence preprocessing does. Extending proof support requires explicit
premises, transport and a checker contract for the operation being claimed.
Dropping definitions additionally requires reconstruction/lifecycle evidence.

| Changed behavior | Minimum relevant evidence |
|---|---|
| Local rule | Positive and refusal/guard cases, parameter behavior and proof side conditions where supported |
| Sharing or occurrence scheduling | Shared parents, repeated edges, duplicate roots, orphan cascades and scope rollback |
| Contextual inference | Premise dependencies/cores, branch isolation, frozen prefixes and contradiction cases |
| Elimination or encoding | Residual constraints, original-formula model validation, auxiliary-symbol hiding and incremental replay |
| Binders | Capture avoidance, nested binders, mixed sorts, annotations and malformed/unsupported controls |
| Costed speculation | No-gain rejection, limits, rollback, deterministic replay and source/winner cost agreement |
| Certified producer/checker | Complete affected proof closure, actual transport replay, strict provenance and retained controls |

Tests and artifacts serve different purposes:

| Location | Role |
|---|---|
| `src\test` | Native structural, semantic, lifecycle, model and proof regressions; `main.cpp` defines selectors |
| `arena_rewriter_unit_tests` | Paired `.smt2`/`.out` public-tactic behavior fixtures |
| `elim_unconstrained_unit_tests` | Public elimination/model-validation fixtures |
| `arena_unit_tests` | F*/Pulse fixtures, row-based extraction/replay harness and report bookkeeping |
| `build\arena_unit_tests\native` | Generated `.source.smt2`, `.actual.smt2`, `.expected.smt2` and proof artifacts; not the source test inventory |

Generated artifact counts can reflect an older or selected extraction. Select
by authoritative matrix row IDs and manifests, not the number of files in a
build directory. Unsupported or PARTIAL results must remain distinct from
ACCEPT; a selected replay does not establish a fresh whole-matrix campaign.

For example, an equation-extraction change can use the existing configured
build, from a compiler-enabled shell:

```powershell
cmake --build build --target shell test-z3 --parallel 4
.\build\test-z3.exe /j:2 arena_rewriter arena_seq_rewriter arena_theory_plugins
python arena_rewriter_unit_tests\run.py --z3 build\z3.exe --case "solve_eqs_*"
```

Adjust workers for the shared host and selectors for the actual cone. Storage,
sharing or lifecycle changes may require `rewrite_arena` and `arena_bv_sharing`;
elimination changes require `elim_unconstrained_arena` and its public fixtures.
Certification changes use the affected complete F* dependency closure and
selected native-DAG replay roots, following `.github\copilot-instructions.md`
and `fstar\README.md`, not a speculative full rebuild.

## 6. Rollout and success criteria

1. **Establish a measured boundary.** Pick one connected pass or rule family.
   Record source identity, options, imported/exported nodes, rewriting time,
   materialization time, live DAG size and peak memory. Include small inputs
   where arena setup may lose.
2. **Implement a bounded native subset.** Retain existing public entry points
   and add explicit opt-in integration. Land focused guards, model/proof
   contracts and refusal cases with the implementation.
3. **Connect adjacent passes.** Reuse the existing owner and assertion bridge.
   Measure whether reduced materialization outweighs retained arena/history
   memory. Do not assume independently profitable ports compose profitably.
4. **Broaden admission only with evidence.** Compare legacy and arena semantics,
   operational options and solver behavior. Report construction wins separately
   from bit-blast/CNF and end-to-end solving results.
5. **Promote defaults separately.** Require representative corpus evidence,
   compatibility coverage and an intentional rollback path. Keep historical,
   scoped and fresh full-campaign measurements labeled separately.

The first concrete milestone should therefore be **arena-native value
propagation integrated with existing normalization/equation solving**, followed
by contextual inference and native unconstrained-inverter kernels. In parallel,
close benchmark-derived theory gaps. Treat bit-blasting as the next major
architecture project only after profiles justify its larger cost and risk.
