# Arena-based rewriter infrastructure

## Selecting simplification in solver tactic pipelines

Set `tactic.arena_simplify=true` to construct `arena-simplify` in place of
`simplify` steps in solver tactic pipelines. The default is `false`, retaining
the legacy simplifier. Set the global option before constructing the solver or
tactic; existing tactic instances are not replaced dynamically.

```powershell
.\build\z3.exe -T:5 tactic.arena_simplify=false input.smt2
.\build\z3.exe -T:5 tactic.arena_simplify=true input.smt2
```

This chooses the actual arena tactic, unlike the bounded Boolean/BV-only
`rewriter.arena_backend` adapter. It does not replace internal theory rewriters,
the standalone `simplify` SMT-LIB command or the `Z3_simplify` API. Explicit
`arena-simplify` invocations remain available regardless of the switch.

## Arena-driven unconstrained-variable elimination

The opt-in `elim-unconstrained-arena` tactic/simplifier maintains a worklist
of uninterpreted constants with exactly one **live query occurrence**, including
root occurrences. It follows arena use lists to their current parents.
`rewrite_arena::query_changes` reports use-count updates since a checkpoint,
so replacement can wake newly unique variables without rebuilding a whole-goal
reference-count census. Repeated arguments, shared parents and root uses remain
distinct occurrences. Work is still subject to the core's ancestor/history costs.

The pass reuses `expr_inverter`'s theory rules and inverse model definitions,
not the legacy eliminator's AST-node graph or heap. Only inversion arguments
and final assertions cross the AST boundary. It shares the legacy converter's
model-trail installation code: fresh symbols are hidden, definitions are
composed backwards, and original changed constraints are retained for
incremental replay. Frozen declarations are not eliminated.

Both passes share one acceptance rule (`unconstrained_candidate.h`): only
uninterpreted **monomorphic** constants are candidates. A polymorphic instance
such as `c<(_ BitVec 8)>` can be constrained by lazily instantiated polymorphic
axioms or by a processed prefix, which freezes the root `c` and not the instance.
Constants are disabled by binder scope: a constant that occurs anywhere under a
quantifier or lambda (body, patterns or no-patterns) is never eliminated, while
constants occurring only outside every binder stay candidates even when the
same formula contains a quantifier. Pattern nodes are never parents. Proof mode
is pass-through for both (`supports_proofs()` is false); this is the only
difference from the legacy rule besides valid alternative inversions.

`rewrite_arena::eliminate` explicitly denotes equisatisfiable preprocessing,
not an equality rewrite. It rejects proof-enabled arenas and admission logging;
the simplifier does not claim proof support. Its call-local arena recursively
removes orphan cones from live-use accounting. Physical rows, immutable versions
and undo information remain until that arena is destroyed after reduction.
There is no individual-row collection or ID reuse while history is retained.

`src\test\elim_unconstrained_arena.cpp` checks deep cascades, orphan-induced
wakeups, model reconstruction, immutable prefixes, replay and resource limits.
Its differential fixtures run both passes and require the same eliminated
constants and valid reconstructed models for binder scopes, patterns, lambdas,
recursive functions, declaration parameters, polymorphic instances and proof mode.
The public paired fixtures are replayed with original-model validation:

```powershell
python elim_unconstrained_unit_tests\run.py --z3 build\z3.exe
```

The runner always passes `model_validate=true`; `.out` snapshots also retain
original-formula evaluations and unsat-core output. The min/max unsigned-BV
fixture is arena-only: the legacy eliminator produces an invalid model there,
also reproduced with its original model-trail implementation. Other fixtures
retain the legacy comparison. Existing simplifier defaults are unchanged.

## Arena value propagation

The opt-in `propagate-values-arena` tactic and simplifier propagate asserted
Boolean facts and equalities with a value endpoint. The implementation is
`src\ast\arena\value_propagator.cpp`, with a `dependent_expr_state` adapter in
`src\ast\simplifiers\propagate_values_arena.cpp`. Existing propagation defaults
and tactic pipelines are unchanged.

The engine borrows an arena, assertion bridge and native rewriter. It imports
the input DAG once, schedules one initial bottom-up traversal when facts exist,
then follows live users and root watches. Immutable term-version signatures
match distinct nodes that become structurally equal after substitution. There
are no repeated whole-goal sharing censuses or propagation sweeps. Newly built
cones are scheduled separately; changed live-use counts can wake reducers too.

Justifying assertions remain in the output as immutable versions. Private
proof-carrying fact templates follow changes to their arguments: `f(x) = 2`
and a later `x = 1` can expose `f(1) = 2` without consuming their own premises.
Template roots conservatively contribute to live-use counts and add temporary
storage/history overhead. AST conversion is used for theory value
classification and fact/result proof boundaries, not intermediate term matching.
Assertion-version premises carry only the dependencies actually used. This is
same-model propagation, so there is no model converter.

Frozen prefixes supply facts but are never published as changed assertions.
All result materialization precedes suffix publication; cancellation or step
exhaustion leaves the input state unchanged. This first adapter leaves an
entire goal containing quantifiers or free variables unchanged. It has not yet
been wired into `arena-pipeline`; the borrowing engine is the integration point.
Unlike legacy `max_rounds`, the arena pass runs its worklist to a fixed point
under `arena_max_steps` (default 10000 committed substitutions/reductions).
Zero steps raises a resource exception if a substitution is needed.

```powershell
.\build\test-z3.exe propagate_values_arena
python propagate_values_arena_unit_tests\run.py --z3 build\z3.exe
```

Native cases cover reverse chains, newly congruent compound/nested terms,
retained-fact contradictions, Boolean/equality propositions, exact dependencies,
prefixes, same-model equivalence, proof replay and retry after resource limits.
The nine paired `.smt2`/`.out` fixtures additionally exercise datatype, array,
sequence, string and BV values, the quantified-input guard and unsat cores.
The runner enforces `model_validate=true`. This is native proof reconstruction,
not new F*/Pulse certification or a measured performance claim.

## Dominator-scoped contextual equations

The opt-in `solve-context-eqs-arena` tactic and simplifier use the native
`context_solver` borrowing engine. This is a new dominator analysis, not a copy
of `solve_context_eqs` or the AST-based dominator simplifier. Existing defaults
and `arena-pipeline` are unchanged.

The graph contains arena application vertices and explicit Boolean context
vertices. Later AND operands assume earlier operands true; OR operands assume
them false. ITE arms assume their respective condition, and implication
consequents assume the antecedent. Sequential context spines avoid copying
every prefix. Topological ordering and binary-lifting LCA compute immediate
dominators; a scoped iterative traversal then rebuilds terms. Context identity
is part of every substitution-cache key. Separate occurrence results at control
edges allow one use of a shared term to simplify without publishing that
conditional result to another branch or assertion.

True contextual equations reuse the existing basic/theory equation plugins.
Their global preprocessing hooks are not called on branch-local assumptions.
The basic plugin additionally recognizes the dual guarded definition
`(and (or p (= x a)) (or (not p) (= x b)))`, yielding
`x = ite(p,b,a)`. Complementary orientations are checked independently.

Conditional substitutions are never passed to `replace_asserted`. Only complete
Boolean assertion roots receive unconditional rewrite records. Defining guards
remain in the output, so the transformation preserves the original models and
requires no model converter. Root changes are transactional: the whole live
query, including frozen assertion versions, must not grow in **any** of
`query_view`'s gates, distinct nodes or edges. Failed cost checks roll back the
entire proposal. Dependencies remain those of the source assertion; frozen
prefixes are never republished. All results/proofs are materialized before
updating the suffix.

The adapter currently requires a ground, quantifier-free goal. It performs one
forward-context traversal, not repeated bidirectional sweeps or cross-assertion
fact propagation. `arena_context_max_nodes` (20000) bounds cost snapshots;
`arena_context_max_visits` (200000) and `arena_max_steps` bound traversal and
reductions/commits. Cancellation or step exhaustion is atomic. This is guarded
rewriting, **not** complete contextual declaration elimination: fresh modulo
witnesses, arbitrary non-invertible laws and branch-specific model
reconstruction remain separate work. Producer/F*/Pulse coverage is unchanged.

```powershell
.\build\test-z3.exe solve_context_eqs_arena
python solve_context_eqs_arena_unit_tests\run.py --z3 build\z3.exe
python arena_rewriter_unit_tests\run.py --z3 build\z3.exe --case "solve_eqs*"
```

The native suite checks same-model equivalence, reconstructed models, proof
checker side conditions, scoped/shared/nonmonotone contexts, arithmetic/BV
inversion, preserved residuals, duplicate roots, exact source dependencies,
frozen prefixes, non-growth refusal and cancellation/limit retry. The public
paired `.smt2`/`.out` fixtures compare `solve-eqs` with the new tactic and enforce
`model_validate=true`. The validation cone additionally selects `rewrite_arena`,
`arena_rewriter`, `arena_theory_plugins` and `propagate_values_arena`: these cover
the reused transaction/proof infrastructure and shared equation plugins.

## Scoped equation propagation: implementation status

`src\ast\arena\solve_eqs_arena.h/.cpp` exposes `push`, `pop`,
`assert_expr(expr*, proof*, expr_dependency*)`, `reduce`, `read(unsigned)` and
`num_assertions`. Counts include all currently visible assertions, including
enclosing scopes; normalization can split conjunctions into separate assertions.
`read` returns a `dependent_expr` containing the formula, proof and dependency.
Reduction operates on arena nodes; expression and proof reconstruction is deferred
until reading results. Standalone calls retain definitions by default. The
`solve-eqs-arena` simplifier drops reconstructible definitions by default and
installs their proof-carrying substitutions on the state's model reconstruction
trail. Set `arena_solve_eqs_drop_defs=false` to keep equivalence-preserving output.

`assertion_bridge.h/.cpp` is the reusable tracking layer. Unsigned version IDs
index an append-only log. Updates invalidate the previous visible version without
destroying its justification. Rollback restores visibility and arena state;
popped version IDs are rejected and never reused. Each abandoned version is
deleted during undo, releasing its seed and cached formula/proof/dependency
payloads; only a null ID tombstone remains. Rollback work follows the undone
updates rather than rescanning earlier tombstones. Borrowed version/result
references must not outlive rollback of their version; owning AST, proof and
dependency references remain valid. Replacement recipes distinguish
theory-rule labels from assertion-version premises. Import preserves the original
input snapshot even when its children already have contextual replacements.
`src\ast\simplifiers\solve_eqs_arena.h` registers `solve-eqs-arena` and adapts
the bridge-backed reducer to `dependent_expr_state`.

`solve_eqs_plugin.h/.cpp` separates theory-specific extraction from the engine's
use checks, occurs checks, assertion dependencies and transactional replacement.
Plugins enumerate candidates and the cones of their prospective solved terms
without allocating arena nodes. Terms are built only during a trial or commit.
Additional plugins can be registered through `solve_eqs_arena::register_plugin`.

The built-in theory extractors cover arithmetic, arrays, finite fields,
datatypes, sequences/strings and floating-point negation. Integer isolation
through nonzero numeral coefficients uses integer quotients and retains the
original equation to enforce divisibility. It is off by default
(`arena_solve_eqs_max_quotient_terms` = 0, the largest equation, in
monomials, to isolate from): on bit-level circuits the substituted
quotients expand the query. Constructor-field projections and
concatenation-to-extraction definitions likewise retain constructor, prefix,
suffix and length constraints. These consequence-producing preprocessing rules
carry premise dependencies and are disabled in proof mode. Unary
single-constructor datatypes and floating-point negation also support
equivalence-preserving inversion in proof mode; integer-valued datatype
selectors compose with arithmetic isolation after normalization.

Pointwise array definitions allow any permutation of distinct bound indices.
The lambda's declarations and de Bruijn indices are reordered together, including
guarded fallback bodies. Repeated or missing indices, nested quantifiers,
occurs checks and UF/array-alias blocking retain their existing restrictions.
The plugin regressions are in `src\test\arena_rewriter.cpp` and the
`arena_rewriter_unit_tests\solve_eqs_*.smt2` paired fixtures. This native extension
does not add F* producer or replay-checker coverage.

The BV plugin isolates constants through addition, subtraction, negation,
complement, XOR and multiplication by odd numerals, including nested expressions
and either side of an equation. Odd factors are inverted modulo `2^width`;
even factors are not treated as invertible. A theory orientation records an
equivalence rewrite to `x = t` before retaining that assertion as the substitution
premise. Proof construction remains deferred; rule labels alone are not proofs.

The remaining equation-solving mechanisms from sea-mlir's `ArenaSolveEqs.cpp` are
implemented:

- **Cost-aware alternatives.** Direct written definitions and constant propagation
  are selected first. Reverse definitions competing with BV isolation, theory
  orientations and compound-term alternatives are compared by bounded, normalized
  whole-query trials. Costs count structurally shared gates, nodes and edges,
  including immutable retained definitions when requested. Rejected trials restore
  graph state, assertion visibility and reconstruction metadata. A committed
  costed batch is rebuilt and checked against its predicted cost. `set_cost`
  accepts a pure query-level callback for position-sensitive or nonlinear costs;
  custom costs also price original definitions rather than assuming them free.
- **Acyclic batches.** Iterative SCC decomposition breaks mention cycles by
  releasing a low-use, non-required orientation where possible, then retries
  alternatives. Definitions are committed in dependency order and normalized once
  per batch. Only a selected assertion's version is refreshed before retention;
  other changed assertions are refreshed together after the batch.
- **Elimination policies.** `set_policy(constant, policy::keep/may/must)` is scoped
  by `push`/`pop`. `arena_solve_eqs_keep_others=true` supplies the projection policy
  of keeping every other constant. Required orientations bypass profitability and
  optional-trial limits; an unresolved required symbol fails the whole reduction
  transaction rather than silently returning an incomplete projection. With
  retained output, the requirement applies to the residual active assertions;
  with dropping enabled it applies to the complete returned formula.
- **Dropping and reconstruction.** `get_definitions` exports dropped equalities,
  their proofs and dependencies in reconstruction-trail order. Dropped slots read
  as proved `true`; standalone clients must apply the exported substitutions in
  reverse order to extend a residual model. A closure check keeps any definition
  whose variable still occurs in a retained compound equation or another kept
  definition. Scopes and failed reductions restore both definitions and drops.
  The simplifier respects frozen symbols, recursive-definition restrictions and
  dependency labels, and its standard model trail replays substitutions for later
  assertions and restores equalities when proof-enabled assumptions require it.

`arena_solve_eqs_cost` and `arena_solve_eqs_batch` default to `true`;
`arena_solve_eqs_max_trials=128` bounds optional trials per phase and
`arena_solve_eqs_min_gain=1` sets the least lexicographic improvement.
`arena_solve_eqs_cost_dropped=true` prices reconstructible definitions as absent,
independently of the output policy. `arena_max_steps=10000` bounds committed
rewrites/substitutions; cancellation applies during enumeration, graph analysis,
costing and normalization. Simplifier statistics report phases, substitutions,
orientations, trials, rejected costs, cycle breaks and drops.

Retained definitions remain frozen snapshots. Selection is heuristic, not an
optimal extraction or a complete quantifier-elimination procedure; even BV
coefficients and other non-invertible forms still require theory-specific side
conditions. The external SeaHorn certificate format and its search-only congruence
census are not emitted. Tests cover both proof modes,
cost choices and rejection, cyclic/overlapping batches, projected models, replayed
dependencies, frozen prefixes, cancellation, nested scopes and 1-, 4- and 65-bit
solving.

Revamp the rewriter around a **private, ID-based term arena per rewrite session**, keeping Z3's `ast_manager` as the boundary to the rest of the solver. The goal is not merely faster allocation: it is to avoid constructing, hash-consing, reference-counting, and deleting globally managed ASTs for every intermediate rewrite.

The reference in `C:\sea-arena-lean` is the checker/replay side, not the original C++ rewriter. Its useful architectural ingredients are in `ArenaReplay\State.lean` and `docs\Replay.md`: node columns, an edge pool, intrusive use lists, signatures, and separate proof information.

The design review in Section 9 also uses Arie Gurfinkel's attached report,
*The Arena: A DAG-Aware, Certifying Term Rewriter for Bit-Vector Verification
Queries* (`sea-arena-doc-e7afdb8.pdf`, draft through 2026-12-01). Its implementation
and measurements concern sea-mlir, not this Z3 checkout.

## 1. What changes and what stays

Today, Z3 already has a useful separation:

| Current module | Responsibility |
|---|---|
| `src\ast\rewriter\rewriter.h`, `rewriter.cpp`, `rewriter_def.h` | Explicit traversal frames, result stacks, scoped caches, substitution, proof composition |
| `th_rewriter.cpp` | Theory dispatch, parameters, substitutions and their dependencies |
| `bool_rewriter`, `arith_rewriter`, `bv_rewriter`, etc. | Local theory-specific reductions |
| `src\ast\ast.cpp` | Allocation, structural hash-consing, AST metadata and reference counting |
| `src\ast\act_cache.h` | Reference-owning rewrite-result cache |

Preserve **the theory/traversal separation and the public `th_rewriter` interface**, but introduce a different internal term representation:

```text
Z3 expr*
   |
   | import, preserving sharing
   v
private term arena
   |
   | traversal + theory rules + replacement
   v
rewritten arena roots + justification
   |
   | export reachable results
   v
Z3 expr_ref + proof_ref + dependencies
```

**Never patch an existing Z3 `app` in place.** Its identity, hash, cached metadata, and solver consumers assume the manager's structural representation remains stable.

## 2. Proposed module organization

These are conceptual boundaries; small ones can share implementation files.

| Proposed module | Main responsibility |
|---|---|
| `rewrite_arena` | Arity-specialized node storage, IDs, argument blocks, payloads and lifetime |
| `rewrite_ast_bridge` | Import/export, declaration and sort identity, pinning external ASTs |
| `rewrite_builder` | Typed construction and structural interning |
| `rewrite_session` | Roots, parameters, budgets, scoped state, cancellation and resumption |
| `arena_rewriter` | Traversal frames, revisit policy and scheduling |
| `rewrite_rules` / theory-specific rules | Match terms and propose reductions |
| `rewrite_update` | Replacement, use-list maintenance, invalidation and dirty-parent scheduling |
| `rewrite_undo` | E-graph-style tagged updates, arena-owned push/pop and same-scope suffix rollback |
| `rewrite_justification` | Rewrite facts, congruence, dependencies and proof/log adapters |
| `rewrite_arena_proof` | Native proof extraction from the core's immutable snapshot journal |

The dependency direction should be simple: **rules inspect arena terms and build candidates; only the update layer commits changes**. All arena mutations, including construction, go through journaled operations. Neither allocator details nor proof serialization should leak into individual arithmetic or Boolean rules.

## 3. Central data structures

### Term arena

Use strong, session-local IDs rather than pointers:

```cpp
node_id
use_id
```

Use **kind-tagged page tables**, not a generic node vector followed by separate argument-table lookups. Three bits in the node index identify one of seven row kinds: variable, quantifier, nullary application, unary application, binary application, ternary application, or variadic application. The remaining index bits address a page and a row in that kind's pool.

```text
CommonState (inline in each typed row):
    representative
    first_use
    proof_journal_index
    reachable_query_use_count
    reachable_list_index

Variable[row]:
    CommonState
    sort*
    de_Bruijn_index

Quantifier[row]:
    CommonState
    quantifier* -> pinned binder metadata template
    arguments (body, patterns, no-patterns)

Nullary[row]:
    CommonState
    func_decl*

Unary[row]:
    CommonState
    func_decl*
    arg0

Binary[row]:
    CommonState
    func_decl*
    arg0, arg1

Ternary[row]:
    CommonState
    func_decl*
    arg0, arg1, arg2

Variadic[row]:
    CommonState
    func_decl*
    arguments -> stable argument block

ArgumentSlot:
    original (immutable construction ID)
    target (active rewrite edge)
    previous_use
    next_use
    linked
```

The table-kind tag supplies fixed arity; variable-size blocks supply their own length. Application rows need only a declaration pointer as their AST payload: the sort comes from the declaration's range, and they contain no quantifier or sort pointer. Variables and quantifiers carry only their respective payloads. There is no stored node-kind tag, generic row locator, or owner ID in a row.

Here `arg0`, etc. are argument slots, not just target IDs. Unary, binary and ternary applications avoid a variable-size argument allocation and its pointer indirection. Functions with more than three arguments use the variadic table and a contiguous argument block. All rows are allocated in stable 256-row pages. Growing a page-pointer table does not move existing rows.

Use stable allocation for variadic blocks, not pointers into a growing vector. Row-and-slot handles identify the descriptor without needing a block header. Nontrivial payloads have explicit destruction/ownership handling. Rules see a uniform `application_view` with indexed argument access and do not assume every arity has an ordinary contiguous `node_id*` array.

### Deriving the owner of an argument

**A per-argument owner field is unnecessary if the use handle identifies the containing row.** Represent a `use_id` as `(encoded_node_index, argument_index)`; use-list heads and links store these handles. Decode the index to select the kind, page and row. The owner handle is reconstructed directly from that index. This eliminates owner IDs from both argument slots and table rows.

If using raw argument-slot pointers instead, the owner can be recovered from the containing block header only when the slot's ordinal or allocation layout makes that header address recoverable. An arbitrary pointer into a variable-length block does not, by itself, reveal where the block begins. Prefer row-and-slot handles over scanning backward or searching argument ranges. A compact handle encoding must specify its row/arity limits and sentinel values.

Rows are not moved or reused while undo records or use handles can reference them. An arity-changing transformation constructs a replacement node in the appropriate table rather than resizing the original row. This keeps owner recovery and rollback simple. Quantifier slots contain the body, patterns and no-patterns, in that order. The pinned original template supplies immutable binder properties; arena-local declaration selections and pattern counts describe transformed binders without allocating quantifier ASTs.

For Z3, the representation must be richer than the reference:

- Applications retain **exact declaration identity**, including indexed parameters.
- Variables retain de Bruijn index and sort.
- Quantifiers retain binder sorts/names, body, patterns, no-patterns, weight and IDs.
- Numerals and other nontrivial values live in managed payload tables.

Do not copy the reference's single foreign sort, `other`, into Z3's internal representation.

IDs and row addresses remain stable while live; only page-pointer arrays may move. Rules must not retain row or argument pointers after the corresponding scope is rolled back. Initially, dead nodes remain tombstones: no free-list reuse or moving compaction while history can refer to them. Rollback removes newly appended rows and releases pages no longer containing live rows, after undoing all references to them.

Pack `node_id` into a 32-bit index without generation bits: 3 high bits for kind, 21 bits for page number and 8 low bits for row number. Kind 7 is invalid, including the sentinel index `0xffffffff`. Each of the seven kinds can hold 2,097,152 pages of 256 rows (536,870,912 nodes per kind). Rollback preserves surviving nodes' IDs; removed indices can be reused immediately. Correct clients must discard references to rolled-back nodes and never mix handles from different arenas. Index validity checks do not enforce either lifetime or arena identity.

### Bridge and ownership tables

Maintain:

```text
expr* -> node_id                 import memo
node_id -> expr*                original AST, when applicable
immutable version -> expr_ref   undo-aligned export/snapshot cache
decl_id / sort_id -> pinned AST
```

The bridge pins input roots and externally managed declarations, sorts, and payloads. Arena argument slots need no AST reference-count operations. Bridge memo and pin changes participate in rollback; ASTs referenced by retained state or undo history remain pinned until that state/history is released. A checkpoint names a journal boundary; it does not retain discarded history.

Export walks only the reachable result DAG, bottom-up. An unchanged node can reuse its original AST; changed nodes go through `ast_manager` and regain normal global canonicalization.

### Structural interning

Hash-consing is an optional construction-time hash-table lookup, not a rewrite
or a pass over existing nodes. Raw allocation still does not intern. The key is:

```text
(kind, exact declaration/payload, sort, ordered child IDs as supplied)
```

That is **structural equality, not semantic equality**.

`find_app`, `find_var` and `find_quantifier` return a null handle on a miss;
`mk_shared_app`, `mk_shared_var` and `mk_shared_quantifier` reuse a match or call
the corresponding raw constructor. Lookup
does not follow the root of either a supplied child or the returned duplicate.
All retained nodes are eligible, including nodes with rewrite successors. The
earliest matching row is returned unchanged. Hash-consing subterms during their
own construction provides recursive sharing; lookup does not traverse them.
Variables include index and sort. Binder comparison preserves kind, declaration
names/sorts, weight, qid/skid, patterns and no-patterns; its original template
body is deliberately replaced in the key by the supplied body handle. Hash collisions always
receive exact key comparison, with no alpha-equivalence or AC normalization.

The rewriter's builders always hash-cons application and variable construction;
the former `arena_hash_consing` option has been removed. This covers native
plugins, application rebuilding, smart constructors, lookahead and
persistent-session builders. Raw arena constructors, bridge imports (which
already preserve AST sharing), and binder reconstruction are unchanged. It does
not merge existing nodes or perform congruence closure. Rollback uses the
existing insertion-level signature-index undo.

Without proofs, builders use `mk_shared_*`: a match that has since been rewritten
is reused, and accessors read it as its result, so a rebuilt term reuses work
already done. With proofs, a congruence step names the term it constructed, so
builders use `mk_current_app`/`mk_current_var`. These reuse a match only while it
is unreplaced and its current children are exactly the requested arguments.
Otherwise they build a new row and make it the signature's representative
(`arena_table::prefer_signature`). Rolling that row back erases the entry, and
later lookups miss.

Each argument retains its immutable construction ID separately from its mutable
active rewrite target. The hash-table key uses the former. Existing rewriting
and use-list maintenance still resolve and retarget active edges, but never
change a construction key. For example, after `x -> y` and `f(x) -> z`, a shared
construction of `f(x)` returns the original `f(x)` handle, not `z`; construction
of `f(y)` uses a different key. Following the returned handle through `find` is
an explicit rewriting operation, separate from hash-consing.

The table is extended lazily from retained construction identities on lookup.
A per-kind indexed prefix records how many rows have already been inspected;
later lookups inspect only newly appended rows. Rewriting does not invalidate
construction keys. Allocation undo removes an indexed row's entry only when
that row owns the key, before releasing its pinned metadata, and trims the
corresponding indexed prefix. Duplicate raw rows never erase a surviving owner's
entry. A table first populated inside a trial therefore retains valid survivor
entries after rollback without exposing discarded handles or rebuilding the
whole index. Undo probes immutable argument slots directly, without allocating
a temporary key. Graph and proof changes retain their journal.

A duplicate hit allocates no node and adds no rewrite or proof
record. There is no `hashcons(root)` pass and no structural merging through
`replace`. Hash-consing does not turn rewrite equality into structural identity.
Benchmark before enabling shared construction by default or claiming a speedup.

Use **directed representative links** for replacement caching, without full congruence closure or equality saturation. Initially `representative[A] = A`; replacing A by B sets `representative[find(A)] = find(B)`. Later replacing B by C makes `find(A)` resolve to C too. Worklists and argument queries resolve obsolete handles through `find`.

This is union-find-like, but representative selection follows the chosen rewrite, not union-by-rank. A balanced union-find would require a separate preferred-term field per class. Initially `find` performs no path compression and appends no undo records; if compression is added, every changed link must be journaled. Proof reasons remain separate from representative links.

### Replacement caching versus traversal caching

A representative names the current replacement; it does not say the term is fully simplified. The arena core has no completion stamps, content revisions or completion-invalidation walk. Traversal caches belong to their consumers: normalization keys results by arena node, binder depth, revisit budget and annotation mode, while persistent sessions traverse the current reachable DAG. Context-dependent replacements require context-specific nodes/arenas or cache entries; global representative links are only for equivalences valid throughout their arena context.

Representative links and proof history remain undoable. Clients must discard references to abandoned nodes and clear or undo any cache entries holding them before indices are reused. Checkpoint and journal-prefix serials remain separate, non-reused tokens for validating rollback boundaries, not content revisions.

### Session state

Move the existing explicit stacks into a session:

```text
frames
results
binder/substitution contexts
rewrite memo
dirty-parent queue
epoch marks
roots
resource counters
justification recorder
undo journal and scope-limit stack
```

Keep the current `BR_FAILED`, `BR_DONE`, and bounded/full revisit distinctions. A dirty-parent queue must not silently turn a bounded rewrite into unrestricted fixed-point simplification.

### Fully undoable arena operations

**Every arena operation produces an undo-log segment.** Read-only and no-op operations produce an empty segment; every state-changing operation records enough information to restore its pre-operation logical state. The journal is separate from the semantic proof/certificate log: one explains how to restore storage, the other explains why terms are equivalent.

Follow `src\ast\euf\euf_egraph` for undo management: a flat `svector<update_record>` with an explicit tag and inverse payload, plus a `svector<scope>` containing journal limits and unique scope identities. The arena owns and exposes `push()` and `pop(num_scopes)`. This avoids per-update virtual trail objects and keeps inverse locations indexed rather than referencing fields in resizable tables. A `util/trail.h` implementation would instead take a caller-owned trail stack and leave push/pop to that caller; the initial core chooses the e-graph pattern.

Keep the public API small: constructors return `node_id`, mutations return `void`, and undo records remain internal. Expose nested scopes and an opaque checkpoint for rolling back a suffix within the current scope without popping it:

```text
push() -> save current journal position as a scope limit
pop(n) -> undo updates to the oldest of the n popped scope limits
mark() -> checkpoint at the current journal position
operation(...) -> result, with inverse records appended internally
rollback(checkpoint) -> undo every update after the checkpoint in the same scope
```

Undo is suffix-based, not arbitrary selective deletion of an earlier operation: later terms and facts may depend on it. `rollback(checkpoint)` is valid only in the checkpoint's own scope and leaves scope nesting and limits unchanged. Rollback across a `push()` is disallowed, including an empty push at the same journal position. Give each pushed scope a unique identity so a checkpoint from a popped scope cannot be reused in a sibling scope at the same depth. A parent-scope checkpoint becomes usable again once child scopes are popped, provided its journal prefix remains valid. Validate arena ownership, scope identity and the retained journal-prefix serial before changing any state. There is no public `commit`, individual-update `undo`, undo-segment type or result wrapper.

A composite rewrite groups construction, justification, replacement and scheduling into one atomic transaction. Each core mutation privately remembers its entry journal position and restores that suffix if it fails, preserving exception safety without exposing an operation checkpoint. History is released only at an explicit boundary that gives up the ability to roll back before that boundary.

Use typed inverse records addressed by stable table/row/field IDs, never addresses into resizable arrays:

| Forward change | Required inverse information |
|---|---|
| Overwrite a node field, argument target or use-list link | Field location and old value |
| Append nodes, rows, argument blocks or payloads | Previous sizes/allocation marks and owned-resource cleanup |
| Change roots, liveness, signatures or bridge mappings | Previous entries, immutable keys and retained resources |
| Enqueue/dequeue work, change marks, memo entries or scope state | Previous logical queue/state and overwritten entries |
| Record a justification or dependency | Previous recorder state and retained referenced term versions |
| Clear/reset arena state | Retained previous buffers and state; no irreversible free while undoable |

Replacement must restore both sides' use-list heads, every touched slot/link, affected parent signatures and metadata, roots, proof versions, dependencies, and pending work. Restoring only argument targets is not sufficient. Record before mutation, reserve journal capacity before each change, and roll back a failed operation to its entry checkpoint. Inverse replay must not allocate, invoke rewrite rules, or append further undo records.

Scratch state may be discarded instead of restored only if it is inaccessible afterward and its discard is part of the operation contract. Reusable caches and marks must be restored or invalidated so rollback never exposes data computed for abandoned terms. Undo or invalidate abandoned cache entries before indices are reused after branching.

Undo restores logical arena/session state, not allocator addresses, retained capacity, elapsed time, or external effects. Resource accounting for actual work must not refund spent effort on rollback. Published AST outputs and streamed certificates cannot be retracted; buffer transaction-local output until publication, and make publication/history release explicit boundaries. Ordinary arena reset remains undoable; final session destruction is a lifetime boundary, not a reversible arena operation.

The cost is proportional to the changed fields plus retained history. A high-fanout replacement necessarily has a large undo segment. Coalesce repeated writes within an operation where safe, but do not discard an inner operation's pre-state when it must remain separately undoable.

## 4. How a rewrite executes

Consider simplifying `f(x + 0)` where `x + 0` is shared.

1. Save a checkpoint and import the DAG once, preserving the shared node; import changes are journaled too.
2. Traverse children using ID-based frames.
3. The arithmetic rule proposes `x + 0 -> x`.
4. Record the rewrite justification inside the composite update's internal transaction.
5. Apply the replacement in the private arena through journaled operations.
6. Retarget the replaced node's uses, update parent signatures and metadata, and schedule affected parents; complete the update only after all invariants hold, otherwise restore its internal entry journal position.
7. Export the final reachable roots and publish only when the enclosing transaction is accepted.

Retargeting and its undo-log costs scale with the affected use slots, not with the whole formula. Proof recording additionally visits affected ancestors; there is no separate completion-invalidation walk. List splicing can be constant-time, but retargeting, journaling and parent maintenance are not free. Each use handle identifies its owner through the corresponding arity-table row, without a per-slot owner field.

Two safeguards are essential:

**Scope:** a replacement derived under a binder, substitution environment, or local assumption cannot patch uses outside that context. Share arena nodes across contexts only when the transformation is context-independent; otherwise use context-keyed results or copy-on-write nodes.

**Cycles:** `a -> b` cannot be patched globally if `b` currently depends on `a`. Expansions need an independent replacement structure or a snapshot. Reject cyclic commits rather than treating every directed rewrite as safe graph mutation.

## 5. Theory rules need a real construction boundary

Today, rules accept `expr*` arguments and return `expr_ref`, often constructing intermediate terms through `ast_manager`. Replacing only the traversal stacks with an arena would miss most of the benefit.

Move toward:

```text
reduce(application_view, rewrite_context, builder)
    -> unchanged
     | replacement(node_id, revisit_policy, justification)
```

The rule API needs a small vocabulary:

- Inspect operators, arguments, sorts and values.
- Compare structural identity.
- Construct applications, constants and binders.
- Return a replacement and revisit policy.

Port Boolean rules first, then bit-vector rules, then arithmetic. Avoid a universal abstraction over every `ast_manager` operation.

Unported rules can temporarily materialize AST arguments, invoke the existing rule, and import its result. That is a compatibility path, not the fast path.

## 6. Proofs, dependencies and caching

**Mutable term structure and immutable proof meaning must be separate.** A fact about a node cannot change meaning because its arguments were later patched.

Record immutable term versions, or immutable snapshot IDs, in justification records:

```text
before, after, rule, premises, child equalities, dependencies
```

The initial recorder produces existing Z3 proofs from immutable AST snapshots; richer certificates and dependency adapters remain future work. The reference's split between definition arguments (`darg`) and current arguments (`carg`) illustrates this distinction.

`replace(from, to, symbol const& rule = symbol::null)` records an optional rewrite-rule label as the equality's reason, not a proof object or expression annotation. Replacement never constructs a proof. During extraction, use the existing `ast_manager::mk_rewrite(before, after, rule)` overload to create a `PR_REWRITE` leaf carrying that symbol as its declaration parameter; a null symbol preserves the untagged rewrite form. `get_rewrite_rule(proof)` retrieves the annotation. Symbols require no AST pins and are retained even when proof production is disabled. Record the current source and target terms, not whatever those nodes will denote after later mutations. Replacements with no semantic term change use reflexivity. A label identifies the rewrite but does not itself establish its validity.

Journal definitions at node creation and direct replacements. Invalidate affected ancestors immediately, but coalesce their congruence versions until a version boundary consumes them. Each record links to that node's preceding version. A replacement also links to the target's version at replacement time; a definition or congruence record retains the exact child-version indices. Congruence explanations therefore depend on the old/new child equalities they actually use, rather than a single global rewrite premise. Flush dirty ancestor versions bottom-up so shared parents see all updated child terms. Each row keeps an operational index and dirty flag, not proof or snapshot pointers.

In either proof mode, construction and replacement record immutable version links
without constructing AST snapshots. Exact child versions and the pinned immutable
row payloads suffice to reconstruct applications, variables and binders later.
`get_proof_record`, `explain`, or proof extraction materialize
only the snapshots they need, iteratively and memoized by version. The cache pins
one resulting expression per materialized version and does not append undo records;
rollback drops cache entries with discarded versions. Cached surviving versions
remain valid. This avoids eager term-AST allocation in the core, not AST declaration construction,
explicit import/export, or the AST-facing adapter's result construction. Version
records and ancestor propagation still incur storage and traversal costs.
Requesting a dirty current `proof_version` (including through export/extraction)
can append undoable congruence records; inspecting an existing immutable record
does not create new versions.

`extract_proof(node_id)` proves the node's term **at arena creation** equals the term of its current representative. Start from that node's definition and current representative version, then traverse only their equality explanations: local predecessor chains, representative links and child-version pairs required by congruence. There is no global journal scan. A replacement target's earlier history is excluded unless another dependency explicitly needs it. Compose steps with transitivity and lift the exact child equalities through applications using congruence, or through quantifiers/lambdas using binding and quantifier introduction. The traversal is iterative and memoizes version-pair goals. `explain(node_id)` returns an `svector<symbol>` containing only the distinct non-null rule labels in that dependency graph. Native proof construction requires a proof-enabled manager; rule extraction does not. Argument retargeting is private to replacement propagation, not a public mutation API. For an occurrence-specific rewrite, construct a modified parent and replace the old parent with it; shared child nodes remain unchanged and the parent rewrite participates in proof history.

The semantic journal has its own pinned snapshots and metadata, but its lengths, pins and row indices are restored by the arena's existing undo journal. Same-scope rollback, scope pop and failed-operation rollback all restore proof history atomically with graph state. A returned `proof_ref` owns an immutable published proof and remains valid after arena rollback. `num_proof_records()` and `get_proof_record(index)` expose read-only records; borrowed expressions and journal indices must not be retained across rollback of their records. The separate `rewrite_arena_proof_extractor` class supplies the implementation behind the arena convenience method.

For functional arena normalization, `proof_trace.h/.cpp` exposes the shared
`arena::proof_trace` recipe recorder independently of `arena_rewriter`. Native
rewriters can record local rewrites, application/quantifier congruence, binder
elimination, supplied proofs and transitivity without constructing intermediate
ASTs or proofs. `extract` exports endpoints and memoizes proof construction only
after normalization. The manager and bridge must outlive the trace, and recorded
nodes must remain valid and unchanged until extraction. This call-scoped utility
does not replace the immutable-version extractor for mutable arena history.

Also preserve Z3's substitution dependency tracking. An assumption-dependent rewrite is not an unconditional equality.

Caching must change too:

- `get_ref_count() > 1` no longer measures arena sharing; use actual graph uses.
- Mutable-result caches require revisions or invalidation.
- Context-sensitive memoization requires binder/substitution context identity.
- Arena caches cannot outlive their arena.
- Cancellation and `resume()` require retaining the whole suspended session, not clearing its storage.
- Undo records retain any immutable term versions they need; rollback removes abandoned facts and restores dependency state. Undo history alone is not a semantic proof.

The existing Lean checker primarily covers Boolean/bit-vector terms. Its infrastructure is a useful model, but it does not automatically certify Z3's arithmetic, arrays, sequences, or quantifiers.

## 7. Migration order

Separate **representation migration from scheduling changes**:

1. Implement arity-specialized storage, undo logging and import/export; verify lossless round trips and rollback before adding graph mutation.
2. Reproduce the existing traversal and revisit behavior using IDs.
3. Port Boolean and bit-vector rules to native arena construction.
4. Add transactional mutable replacement, owner-free use handles and dirty-parent scheduling behind a separate option.
5. Expand theory and binder coverage, then integrate proof production.

Validation should cover equivalence, sharing, scoped substitution, metadata invalidation, cycles, proofs, dependencies, and cancellation/resumption. For undo, compare complete logical state before and after rollback, test nested push/pop and same-scope rollback, failures partway through replacement, arity changes, stale handles after branching, signature-table growth/deletion, queue changes, payload cleanup, and proof/dependency restoration. Run randomized operation sequences followed by reverse undo and recheck graph invariants after each step. Performance measurements should distinguish import/export overhead from avoided intermediate AST construction, and measure arity dispatch, argument locality, undo bytes and retained-history memory.

## 8. Initial core implementation

`src\ast\arena\arena_table.h` implements the paged DAG, with argument slots, parent-use lists and a per-row extension. The seven typed pools own stable 256-row pages through `scoped_ptr_vector`. Fixed-arity application rows embed their argument slots; quantifier and variadic rows embed fixed-size argument vectors that own their buffers. Each row caches groundness, binder presence and depth over its original children at construction. `rewrite_arena` supplies the per-row representative, proof and query state, and journals structural changes alongside rewrite operations.

The core supports applications with exact declaration identity, de Bruijn variables, and quantifiers with arena body/annotation slots, a pinned metadata template and an optional retained-declaration selection. It provides directed representative lookup, owner-free use handles, private argument retargeting, sort/cycle validation, ancestor proof recording, internal undo records, nested scopes and same-scope suffix rollback. Node IDs use 32-bit kind-tagged indices without generations; this initial implementation is single-threaded and does not use atomic increments. Representative lookup does not compress paths.

The arena exposes `push()`, `pop(num_scopes)` and `num_scopes()`, with an e-graph-style tagged update vector and scope limits, plus `mark()` and `rollback(checkpoint)` for suffix rollback within the checkpoint's scope. Constructors return `node_id`; mutations return `void`. Checkpoints and journal-prefix serials validate rollback boundaries; operation entry positions remain private. Graph queries do not append journal entries; requesting a dirty current term version may flush deferred congruence records. Inverse records capture common node state, argument slots, a kind's allocation limit, proof-journal and snapshot-pin limits, or admission-log length; immutable row payloads need no separate update records. Dirty ancestor invalidation is coalesced until a version boundary. Cycle checks use one local `util/uint_set` bitmap per node kind, indexed by the row number. This avoids allocating bitmaps for gaps in the kind-tagged index space while using the repository's integer-set implementation.

`rewrite_arena_bridge.h/.cpp` provide iterative `import_expr(expr*)` and `export_expr(node_id)` conversions. Import memoizes and pins original ASTs, preserving DAG sharing and returning the current representative on repeated imports. Each memo entry corresponds to a newly allocated arena node; a private rollback notification discards removed-node entries and releases their pins immediately, including on exception rollback. An import is atomic with respect to the arena journal. Bridges borrow their arena and must be destroyed before it.

Export uses the arena's iterative immutable-version materializer and shares its pinned cache with proof snapshots. Repeated exports of an unchanged version are constant-time; replacement produces a different version rather than invalidating unrelated exports. Rollback truncates discarded cache versions alongside proof history and preserves surviving entries, including across index reuse. Applications, quantifier bodies, annotations and selected declarations are reconstructed only on export. Canonicalization recovers unchanged AST identity. Tests cover cache reuse, fixed and variadic arities, shared/deep DAGs, replacements, nested rollback, immediate index reuse, multiple bridges and binders.

The core now maintains an undoable immutable-snapshot proof journal, and `rewrite_arena_proof.h/.cpp` extract native Z3 equality proofs. Replacements accept optional symbol rule labels. Tests check deferred proof allocation, label retention with proofs disabled, null and numeric labels, node-local label deduplication, replacement chains, shared/deep contexts, quantified and lambda bodies, published-proof lifetime across rollback, and occurrence-specific parent replacements that leave shared children untouched. They run Z3's proof checker and discharge its trusted rewrite side conditions with the existing theory rewriter for the selected examples.

### DAG-aware normalization and quality admission

`arena_dag_aware=true` is the default AC policy. An associative child with
multiple reachable query uses is retained rather than copied into each user.
The AST tactic counts the original whole goal (not one assertion at a time)
and carries sharing onto normalized results. Traversal, native polynomial
reducers, and generated flattening proposals use the same gate. This is a
conservative sufficient cost test: opening a private child removes its row and
one edge; opening a shared child cannot claim that saving. It does not attempt
global factoring. Set `arena_dag_aware=false` explicitly for legacy flattening
normal forms. Deliberate polynomial expansion remains separately parameterized.

Boolean membership/complement/absorption checks and BV monomial merging use
structural hash buckets, with full equality checks on collisions; distinct
arena rows denoting the same term are not distinct literals. Native query
normalization schedules changed users and new result cones, followed by a
whole-cone completion sweep. Ancestor invalidation stops at already dirty rows.
Immutable congruence snapshots are coalesced until export, proof/version access,
or construction/replacement consumes an endpoint. Published versions remain
immutable, and both dirty flags and deferred snapshots are undoable.

`scripts\arena_bench.py` now reports unique-DAG argument-occurrence edges and
width-weighted BV gate estimates alongside nodes. `--gate-quality` fails on
edge/gate growth, including the shared-sum fan even when node count falls.
`--bitblast-metrics` adds bounded CNF clauses/literals and explicitly reports
residual unsupported theories; estimates are not actual CNF counts.
Arena counters include allocations, peak live node/history/undo payload sizes,
comparison pairs, ancestor/normalization visits and child-version entries.
They are collected in a separate bounded tactic-solver run. Peak process memory
is the isolated worker's high-water RSS/working set across all its runs, **not**
an arena-only peak. JSONL records retain input/library/options hashes, timeouts,
resource limits, fresh-arena reruns and per-seed equivalence outcomes.
Use `--solver-seeds 0 1 2 --rlimit <budget>` with a pinned full-corpus manifest
for full-tier comparisons; a smoke result is not a promotion decision.

`--reference-manifest file.json` compares pinned same-rule external outputs,
including SeaHorn exports on overlapping representations. The JSON object is
keyed by input SHA256; each supported entry has `status: "ok"`, `engine`,
40-hex `commit`, nonempty `rules`, `policy` (`dag-aware` or `legacy-flat`),
`output_smt2` (complete declarations/assertions) and its UTF-8 `output_sha256`.
Entries with `status: "unsupported"` carry a `reason`. Semantic disagreements
and unknown checks fail the run; textual/representation differences and
explicit policy differences are classified separately. Missing overlaps are
reported as unsupported, not counted as successful comparisons. The adapter
tests are not evidence of an executed SeaHorn campaign.

### Strict finite admission contract

`rewrite_arena::enable_admission_log()` (also exposed on `rewrite_session`)
must be called before construction. `write_admission_log(std::ostream&)`
exports `z3-arena-admission-v1`: ordered typed definitions, root-slot additions,
unconditional replacements, removals and final representative roots. Exported
birth IDs are monotonically fresh even across rolled-back allocations; rollback
removes abandoned log suffixes. Logging is opt-in and independent of proof mode.

`python scripts\arena_admission.py transcript.json bindings.json` is a separate
strict gate, not the progress/PARTIAL replay test. Bindings supply independently
encoded `inputs` and `outputs`: typed terms with `sort` (`"Bool"` or a positive
BV width), `op`, `args`, and `name`/`value` for symbols/numerals. The checker
does not import Z3 or the exporter. It type-checks and replays every event,
binds complete input/output root terms, rejects stale/reused handles,
cycles, dormant-source replacements and dead-node resurrection, and exhaustively
checks every replacement plus the final input/output claim. Its admitted subset
is ground Bool/BV applications supported by `typed`, at most 12 input bits by
default (hard ceiling 16), BV widths at most 64, and 10,000 events. Unsupported
operators, budgets and evidence are rejection, never PARTIAL or ACCEPT.

The checker also accepts definition removals only with `variable` and `term`
handles identifying the removed equality, no remaining uses of the variable,
and a final `reconstruction` list in reverse drop order. Every reconstructed
model is checked against all original inputs. The native exporter deliberately
rejects assertion-justified replacements, and native `remove_root` alone has no
reconstruction evidence: **solve-eqs/drop runs are not yet admitted by this
adapter**. This bounded Z3-specific contract is not a claim of SeaHorn-format
interoperability or general arithmetic/binder certification. It establishes a
strict starting subset without silently trusting tagged native rewrite leaves.

The blocking `arena-quality.yml` workflow runs native scaling/rollback tests,
public-tactic regressions, identity and actual-rewrite exports in both proof
modes, and independent corruption/reconstruction checks. Historical
`arena_unit_tests\results.json` and F*/Pulse coverage remain separate evidence.
Separate ASan and UBSan matrix jobs build instrumented Debug tests and run the
five named arena suites, including generated cases, cancellation and nested
rollback. Diagnostics are fatal, test pipelines preserve nonzero exit status,
and logs are uploaded even on failure. Each job first injects a bounds error
to verify its sanitizer/pipeline failure path. The broader scheduled
`memory-safety.yml` campaign remains best-effort reporting, not this gate.

### Native rewrite implementation

The `arena` CMake component now also contains the following native implementations, all in `src\ast\arena`:

| Files | Responsibility |
|---|---|
| `rewrite_builder.h/.cpp` | Inspect node handles; compare arena terms iteratively; raw and optional shared typed application construction |
| `arena_rewriter.h/.cpp` | AST boundary/cache, internalization, context-keyed arena normalization and certified-first/native local dispatch |
| `proof_trace.h/.cpp` | Shared deferred proof recipes for arena rewriters; endpoint export and memoized Z3 proof construction occur only during extraction |
| `lookahead_rewriter.h/.cpp` | Opt-in result-local candidate trials, isolated memoization, undo scopes, structural costing and guarded winner replay; no AST/proof extraction in trials |
| `seq_rewriter.h/.cpp`, `char_rewriter.h/.cpp` | Native strings/sequences/regex and character reduction; precise coverage and remaining work in `ArenaPorting.md` |
| `{datatype,dl,ff,finite_set,fpa,pb,recfun}_rewriter.h/.cpp` | Native initial coverage for the remaining theory families used by `th_rewriter`; unsupported cases remain unchanged |
| `array_rewriter.h/.cpp` | Native arena select/store, constant-array, map/set and selected array-equality rules |
| `arena_der_rewriter.h/.cpp`, `quantifier_rewriter.h/.cpp` | Standalone ID-based destructive multi-equality resolution and its local-dispatch adapter |
| `rewriter_plugin.h` | Common theory-plugin interface: family ID, application/equality reduction, boundary preparation, candidate enumeration/replay and parameter updates |
| `basic_rewriter.h/.cpp` | Boolean constants, junction flattening, duplicates/complements/absorption, equality, conditionals, implication, XOR and distinct |
| `arith_rewriter.h/.cpp` | Rational polynomial normalization, coefficient cancellation, products/distribution/factoring, comparisons and integer-bound rounding, div/mod/rem, conversions, powers and elementary transcendental identities |
| `bv_rewriter.h/.cpp` | Modular polynomial and bitwise normalization, concat/extract/extensions, shifts/rotates, signed/unsigned division and comparisons, conversions, bit predicates and overflow predicates |
| `certified_rewriter_plugin.h`, `certified_{basic,arith,bv}_rewriter.h/.cpp` | Family-indexed adapters to F*-verified rule producers, tried before native plugins |
| `certified_rewrite_builder.h/.cpp`, `generated/Z3Arena*.c/.h` | Fresh local pattern views, runtime-free generated reducers/checker and construction-plan interpretation |

Rules inspect arena rows and return candidate node handles. They never call the existing AST rewriters or export a subtree for rule execution. `ast_manager` is used for declaration construction and immutable proof snapshots, not as an AST-rewriter adapter. The public rewriter accepts ASTs and manages the transactional import/export boundary internally:

```cpp
arena::arena_rewriter rewriter(m, params);
expr_ref result(m);
proof_ref proof(m);
rewriter(expression, result, proof);
// With a proof-enabled manager, proof establishes expression = result.
```

`arena-simplify` exposes this boundary as an opt-in tactic with proof and
unsat-core support. `scripts\arena_bench.py` compares it with `simplify` on
QF_BV/QF_SLIA/QF_NIA inputs. See `ArenaPorting.md` for native parity and
`ArenaRewritePlan.md` for benchmark gap mining and non-confluent lookahead status.
`arena_lookahead=true` enables bounded result-local trials and checked replay for
extraction, competing concat partitions, power-of-two multiplication and bitwise
factoring. The default is off; local estimated gate reductions do not necessarily
improve whole-query DAG size or actual bit-blast cost. Query-aware costing and
recursive speculative chains remain planned. These additions do not switch
default legacy call sites.

The driver owns one native and one certified family-indexed plugin registry, shared by traversal and smart construction. Basic, arithmetic and BV plugins are registered in both. Native plugins also cover arrays, sequences/strings/regex, characters, datatypes, finite domains, finite fields, finite sets, floating point, pseudo-Booleans and recursive functions; optional families require their declaration plugin. Coverage and remaining rules are inventoried in `ArenaPorting.md`. Application reduction looks up the operator declaration's family ID and tries the certified reducer first. Certified success bypasses native reduction; failure rolls back that attempt's temporary work before trying the native fallback. Equality additionally tries the operand sort family's optional certified `reduce_eq` hook before the operator-family certified reducer, then the corresponding native hooks. An absent plugin leaves the application unchanged. New theories can be added through `register_plugin(plugin)` or `register_certified_plugin(plugin)` without editing dispatch: registration takes ownership even on failure, rejects duplicate or unknown families within that registry, supplies the accumulated parameters and invalidates the worklist cache. Parameter updates accumulate and are broadcast to both registries. Plugins construct candidates; the adapter retains the selected rule label without a temporary replacement or local proof extraction.

There is one iterative enter/children/revisit worklist over arena node IDs, with status-driven bounded or full revisits. `reduce` is its private one-step dispatcher, also used by smart construction. The old public node-ID rewrite API and unused completion/context/revision machinery remain removed. An AST call opens one arena transaction for internalization, normalization and final extraction; it rolls back only after publishing independently owned AST/proof results. Failed local candidates roll back their allocations without exporting. `max_steps` bounds uncached application/binder entries, reported by `get_num_steps()`; traversal and construction also check the manager's resource limit. Parameter changes and successful registration request AST-cache invalidation at the next rewrite.

The boundary first imports the input DAG, explicit substitutions, bindings and
applicable cached results through the bridge. Normalization then operates only
on arena nodes: child results, rebuilt applications, flattening, substitution,
capture-avoiding shifts, binder pruning, annotation updates and revisits never
construct expressions or call the bridge. Functional rebuilding avoids forwarding
shared variables across binder contexts. Memo keys include scope, revisit budget
and annotation-only mode. There is no per-reduction `current` expression.

With proofs enabled, `proof_trace` retains arena endpoint handles and recipe
dependencies, not rebuilt ASTs. After normalization finishes, the bridge exports
the result and materializes requested proof endpoints through its version cache.
Proofs and reusable AST results are published before the transaction rolls back;
recipes are then released. Tagged leaves preserve rule labels and supplied
substitution proofs are reused. Smart construction still performs just one local
arena reduction, without recursively normalizing supplied arguments.

`src\test\arena_rewriter.cpp` exercises native Boolean, arithmetic and BV normalization through the AST API, shared and deep DAGs, nested and depth-growing replacements, cache reuse and parameter invalidation, no-op allocation cleanup, cancellation/step-limit rollback, proof extraction and proof-checker side conditions. Test-only sequence plugins verify late registration through AST calls, certified-first/native fallback, equality hooks, cumulative parameters, cleanup without losing registrations and ownership on registration failure; the built-in array family follows the same duplicate-registration policy as other defaults. Small-width BV operations are exhaustively compared with the existing rewriter as a test oracle. Symbolic equalities are checked by the SMT solver; the mixed integer/BV conversion example and its proof leaves are validated over their complete small finite input domain.

This is a native rule implementation, not a claim of complete rule/parameter parity with the established theory rewriters. Unsupported native operators and patterns are retained unchanged; algebraic-number folding and additional legacy optimizations remain extensions. Existing `th_rewriter` call sites have not been switched to arenas. Optional construction-time hash-consing and the independent AST-facing interface are implemented below; a shared AST/arena local kernel, dirty-work scheduling and reversible reset/history release remain separate work. Callers supplying their own replacements must ensure validity throughout their arena context. Tagged trusted rewrite leaves are not automatic semantic verification of arbitrary replacements or rule annotations.

### Certified rewrite pilot

Generated certified `reduce` functions run by default, before their native
counterparts. `glue/arena/bool/Z3.Arena.Bool.Rewriter.fst`, `glue/arena/arith/Z3.Arena.Arith.Rewriter.fst` and
`glue/arena/bv/Z3.Arena.Bv.Rewriter.fst` provide the theory modules. Each returns either failure
or a checked construction plan. The C++ adapter interprets that plan without invoking a native reducer.
Unsupported patterns fall back to native rewriting and are not certified.
There is no opt-in candidate-checking switch. The following table describes the
original pilot; the expanded Basic, Arithmetic and BV catalog is in
`ArenaCertified.md`.

| Source declaration name | Certified transformation |
|---|---|
| `not` | `not(not(x)) -> x` for Bool |
| `+` | Binary `x + 0 -> x` or `0 + x -> x`, separately for Int and Real |
| `<` | `(a*x < b) -> (x <= ceil(b/a)-1)` for a non-numeral Int term `x`, positive Int32 coefficient `a` and Int32 literal `b` |
| `extract` | `extract(w-1, 0, x) -> x` for any supported positive BV width `w` |

The generated rounding producer computes `q = ceil(b/a)-1` using proved-safe
signed division, remainder and subtraction. Its specification establishes
`a*q < b <= a*(q+1)`. The separate checker validates these boundaries with
Int64 products proved not to overflow for every Int32 input, including `q+1`.
Nonpositive coefficients, out-of-range literals, and the unrepresentable
`a=1, b=INT32_MIN` result are outside source coverage. The checker verifies
operator tags, sorts, arities, parameter counts, node identities and BV widths;
an operator name or a proposed rule symbol alone cannot establish validity.

`fstar\glue\arena\Z3.Arena.Protocol.fst` proves the executable checks' structural obligations
and the corresponding identities for arbitrary Boolean, integer and real
values, and bounded BV values. It uses no legacy `model_sound` assumption.
Each theory producer's return refinement establishes failure or a checked
construction plan; ghost realization describes the resulting term.
`glue/arena/Z3.Arena.RewriterTests.fst` checks producers and malformed pattern/certificate
controls. `fstar\tools\build_arena_pilot.py` strictly verifies eleven modules
and extracts the shared classifier/checker and three theory reducers into
separate units with F*'s Custard C backend. Proofs and
Real-valued specification code are erased; the resulting C has no F* runtime,
heap allocation, global initialization, solver calls or recursive traversal.
The generator validates shared record layouts across module headers. CMake
builds the checked-in generated C as C11 and checks source/test/generated-file
hashes against its provenance. `--check` requires byte-identical regeneration.

The C++ adapter is a trust boundary: it must faithfully classify the actual
families, sorts, declarations, constants and current representative handles.
Views are copied afresh for every reduction; no handle cache survives rollback
or index reuse. Plan interpretation is also trusted. This pilot proves local
rule production, not the entire C++ arena, scheduler, undo mechanism, adapter
or extraction/compiler toolchain. Tests cover
actual arena candidates, wrong-family lookalikes, wrong targets/sorts, negative
bounds, large widths, overflow controls, certified-first dispatch, native
fallback bypass, rollback and native proof extraction.

Certified replacements use the rewritten application's top-level declaration
name, just like native replacements. Internal numeric rule IDs belong to the
generated plans/checker and require no separate proof-label mapping. Proof
reconstruction still builds tagged `mk_rewrite` objects only when requested and
composes the existing node-local congruence dependencies. There is no eager proof
object in the producer or `replace`; the numerical certificate is recoverable
from the immutable before/after expressions. Labels on arbitrary caller-supplied
replacements remain untrusted, and unrelated rewrite leaves are not certified
merely because their operator names match a certified rule.

Migration extends each F* theory module's certified `reduce` coverage while
retaining native fallback for unported cases. Additional families register
their own certified plugins. Once a family's intended behavior and parameters
are fully ported, its native fallback can be removed independently.

`ArenaCertified.md` tracks the BV expansion by rule group, including exact
coverage, parameter guards, native fallback gaps and validation status.

## 9. Design review: replacement, search and hash-consing

The compatibility facade and optional construction-time structural index are now
implemented as described below. The shared local kernel, DAG-cost policy and
optimizing search remain design recommendations, not implemented features.

### 9.1 Can `arena_rewriter` replace `th_rewriter`?

**Yes, incrementally, but replacing the traversal is not sufficient.** Keep
`th_rewriter`'s AST-facing contract and use arenas internally where a rewrite
session benefits from them. Keep cheap AST-facing smart constructors cheap:
creating a full arena for every `mk_app` would defeat their purpose.

There are three different operations to expose:

| Operation | Contract |
|---|---|
| Raw arena construction | Allocate a typed application, without simplification or mandatory interning |
| Local reduction / smart construction | Invoke the local dispatcher on the supplied declaration and arguments; return its result or the raw application |
| Traversal with substitution | Visit the DAG under a binder/substitution context and honor the requested result-revisit coverage |

In this checkout, `th_rewriter_cfg::mk_app` calls `reduce_app` once and only
constructs the original application on `BR_FAILED`
(`src\ast\rewriter\th_rewriter.cpp:653-697`). It does not traverse the supplied
arguments, apply the installed expression substitution, or follow a returned
`BR_REWRITE1/2/3/FULL`. "One step" therefore means one dispatcher invocation,
not necessarily one elementary identity: a reducer can fold, flatten or build
several nodes internally. Preserve this behavior rather than defining `mk_app`
as `rewrite(mk_raw_app(...))`. `mk_eq` has its own dispatch/fallback path and
also needs compatibility coverage (`th_rewriter.cpp:699-740`).

Expression substitutions are separate: `get_subst` is consulted before ordinary
visitation and accumulates the dependencies of substitutions actually used
(`th_rewriter.cpp:1017-1051`; `rewriter_def.h:142-161`). De Bruijn bindings require
index shifting under binders (`rewriter_def.h:43-65`). The replacement must
preserve these contracts, substitution proofs, dependency reset/cache behavior,
quantifier reduction and annotation handling, parameter defaults, special
cross-theory dispatch, resource limits and public reset/cleanup behavior.
Clearing a traversal cache cannot undo context-dependent
representative replacements already committed. Use a fresh context-specific
arena, rollback, or context-keyed functional results for a new substitution
environment; never apply a binder-local replacement to all uses globally.

**Implemented independent AST facade:** `arena_rewriter(ast_manager&, params)`
and the complete AST-facing `th_rewriter` method surface are available in
`src\ast\arena\arena_rewriter.h/.cpp`. There is no production include,
allocation or call to `th_rewriter`. The first traversal lazily creates an
explicit iterative arena-node worklist owned by `arena_rewriter`, not `rewriter_tpl` or
the legacy theory dispatcher. Frames retain source handles, binder depth, revisit
budget, child-stack position and prefix recipe IDs. Memo keys include source,
binder depth, annotation mode and revisit budget, so a bounded result cannot satisfy a full
request or leak binding-sensitive results across scopes. The worklist handles
substitution proofs and used dependencies, de Bruijn capture avoidance,
annotation traversal, resource checks and bounded/unbounded revisits.

An AST call imports its DAG and contextual inputs once into a shared arena,
normalizes handles using the certified-first/native Basic/Arithmetic/BV/Array
dispatcher, then exports the final result and extracts requested proofs.
No expression is built during normalization, including failed reductions and
bounded/full revisits. The call transaction always rolls back, including success;
published ASTs/proofs retain their own references. Functional child rebuilding
prevents binder-local forwarding from escaping. Unchanged candidates report
failure, preventing infinite full-revisit cycles. `mk_app` uses one local dispatch
without argument normalization or substitution; `operator()` supplies the
context-sensitive node worklist. Zero-argument Boolean smart
constructors retain their identities without violating the raw arena allocator's
positive-arity associative invariant.

Array applications/equalities use `arena::array_rewriter` over stored arena
nodes, not the AST array reducer. Arena binder transforms handle constant
lambdas, eta-reduction and capture-avoiding variable shifting.
Quantifier updates preserve metadata and annotations, apply installed
substitutions to annotations, eliminate unused variables and try the guarded
arena-native DER rules described in Section 12. There are no production
dependencies on `ast/rewriter/array_rewriter.h`, `der.h` or `rewriter_def.h`.
The facade is source-compatible, not rule/normal-form parity: native equality
ordering and other normalizations may differ. Unported theory operators are
preserved, not sent to the legacy theory dispatcher. Legacy cross-theory
heuristics and broader quantifier rewrites are not silently reintroduced.
The AST step counter now counts uncached application/binder worklist entries;
its numeric values are not legacy frame-iteration counts.

The constructor taking `rewrite_arena&` remains available to borrow the shared
context; the manager constructor owns it. Both expose only the AST rewriting
API. A single implementation owns the builder, bridge, cumulative parameters,
substitution/dependency state and plugin registries; the worklist borrows it.
Public plugin registration therefore affects AST traversal and smart
construction immediately. `get_num_steps()` and `get_cache_size()` describe
the sole worklist. Settings and parameter updates request deferred invalidation.
Before lookup, the cache compares binding values and the substitution's mappings,
proofs and dependencies against pinned snapshots; pointer identity alone does
not suffice, since installed maps may be edited in place. `reset` clears the
installed substitution but preserves cache entries if the next rewrite has the
same effective context. Reinstalling an equivalent map, restoring the same map
after a reset, and repeating identical bindings therefore reuse cached results.
Proof-mode changes also invalidate incompatible entries. `cleanup` clears cache
state and used dependencies and restores setter defaults, but retains registered plugins and
accumulated parameters. Neither operation erases caller-owned arena history.
The adapter rolls back each complete AST call transaction to prevent binder-local or
substitution-dependent replacements from leaking into shared native nodes.

Each AST-cache insertion is trailed. A failed call erases only its inserted
suffix, preserving earlier entries; a successful call retains its published
AST/proof cache independently of the scratch arena rollback. Cached entries carry
their own substitution dependencies, which are replayed on hits, so resetting
the used-dependency accumulator does not flush reusable work. Binding-sensitive
entries are reused only at their original binder scope; a scope-zero binding
result cannot replace a bound variable under a quantifier. Arena export/snapshot
cache versions continue to roll back individually with their version records.

The AST API is now an internalization/extraction boundary around arena-only
context-sensitive traversal. Binder shifts, unused-variable elimination and
annotation substitution use arena transforms, not AST utilities. The separate
ground session retains persistent roots; the facade retains its call-scoped
semantics and persistent AST result cache. A shared local kernel for cheap
AST smart construction remains a possible optimization, not a prerequisite
for AST-free normalization or a measured speedup claim.

Focused differential tests cover local construction versus traversal, vector
constructor overloads, proofs, substitution/dependency reset, arrays, Boolean
setters, accumulated parameters, capture avoidance, quantified annotations,
quantifier reduction and cleanup. Native-specific tests check declaration-name
proof labels, one-dispatch versus full traversal, empty-junction identities,
capture avoidance without DER masking it, annotation substitution and
step-limit failure/recovery. An external-arena test ensures AST calls do not
allocate rows in a caller-owned arena. Tests retain `th_rewriter` only as an
independent differential/equivalence oracle. Additional tests cover proof/no-proof
worklists, mixed changed/unchanged congruence premises, quantified proof lifting,
lambda eta-reduction, lexical cache isolation, multiple-binding order, cached
second calls, cancellation recovery and 3,000-deep terms. Native array tests
check semantic equivalence, proof side conditions, rollback, multi-index
disequality, store sorting, maps/sets and store-equality expansion.

Validation for this stage: the shell/test/library/Python targets build; both
arena suites pass, including all 548 existing certified BV applications; the
full `test-z3 /a /j:8` run passes 148/148 tests. Basic SMT/model generation,
CLI help and the Python binding smoke test pass. No certified F* sources or
generated producer artifacts changed in this stage. Compiled header dependency
closures for the driver and new modules exclude all three removed headers;
object-symbol checks show no references to legacy `array_rewriter`, `der`,
`th_rewriter` or `rewriter_tpl`.

**Reuse rules through a shared local kernel, not through an arena marshal.**
The legacy theory reducers already expose `mk_app_core(f, num, args, result)`
and equality hooks; their implementations depend on `expr*`, `expr_ref`, AST
utilities and `ast_manager` construction. They cannot consume arena IDs
unchanged. Conversely, the current arena `rewriter_plugin::reduce` requires a
stored node, and its `rewrite_builder` is tied to `rewrite_arena`.

Refactor selected rule groups to consume a small application view
`(declaration, argument handles)` and term-access/builder services. Supply an
AST backend and an arena backend, preferably with compile-time specialization
of hot accessors. Both run the same rule body and return status, result and
justification; neither runs a traversal. The root view must not require
allocating a stored application merely to inspect it. Scope this abstraction to
the operations rules actually need, rather than templating the whole manager.
The fresh local views and construction plans of
`certified_rewrite_builder.cpp:56-95` already demonstrate a narrower version of
this separation. They are arena-only today; an AST classifier and plan
interpreter could reuse the generated certified producers without an arena.

An AST-facing `mk_app` can then run the AST backend directly, with no import or
export; a stored-arena rewrite uses the arena backend. Port rule groups once
into this shared kernel instead of maintaining two independent implementations.
As a transition, the AST-facing constructor can call the legacy dispatcher
directly. For an unported arena rule, materialize only the actual argument cones
it needs and import its result, reusing bridge/snapshot mappings. That avoids
a whole-session marshal but can still cost a large subtree, allocate global
ASTs and retain rejected intermediates. It is not an allocation-free backend.
Do not substitute opaque proxy constants for arbitrary arguments: legacy rules
inspect nested operators, sorts and identities, so proxies lose rule behavior.
Preserve the full dispatcher, not just a family switch: the legacy code also
has sort-directed equality/ITE and sequence-related cross-family cases
(`th_rewriter.cpp:172-253`).

Gate migration with differential tests for local constructors separately from
full traversal: unchanged arguments, returned revisit statuses, parameter
combinations, all supported theory families, substitutions/dependencies,
capture avoidance, patterns/no-patterns and proof results. Do not switch callers
until their required contracts pass. Keep legacy fallback for unported groups.

### 9.2 How can arenas explore alternative graph rewrites?

**Adopt transactional, DAG-aware candidate selection first, not equality
saturation.** Arie's arena keeps one chosen graph and explores alternatives
temporarily. Its greedy policy, shared-user groups and bounded lookahead do not
find a global optimum (report Sections 8-9 and 14). The reported 69 of 1612
runs above the port's cost are evidence of that limit, not Z3 measurements.

Our use lists and same-scope `mark()`/`rollback()` supply much of the storage
foundation. The current driver takes the first successful certified/native
reduction, however; plugins generally produce one result, with no enumeration
or gain calculation. Extend the interface to separate matching/proposal from
building. A candidate records the rule case, bindings, choices, context and
revisions it read. The policy selects candidates; only the driver mutates.
The existing `BR_*` status describes revisiting, not profitability.

For each candidate, build under a checkpoint, score the resulting reachable
graph, then roll back. Rebuild and revalidate the winner before committing.
Initially, recounting the whole root DAG in each trial is a simple correctness
oracle. Once use counts and structural lookup exist, compute local gain:

```text
gain = cost(old reachable nodes no longer needed)
     - cost(new reachable nodes not already reusable)
```

The freed set is the root's maximum fanout-free cone (MFFC), minus the nodes
retained by the replacement. Trial dereference must count argument occurrences,
including repeated children, and external root uses. "Parents" alone are not
enough. The core now registers root slots and derives root-reachable use counts
(`query_uses`), excluding dormant rows; Section 16 describes the first session
consumer. Register every live session root/retained client handle that affects
liveness. Do not confuse manager reference counts, proof-history pins or
allocated rows with uses in the optimized query.

The core also has no `collect`/kill API: forwarded rows and obsolete history
remain allocated. MFFC gain can predict *output* savings without immediately
freeing those rows. It does not predict peak arena memory. Core
allocation and ancestor updates now retain immutable versions without eager AST
snapshots in either proof mode; explicit explanations and proof extraction
materialize snapshots on demand (Section 6). Explicit exports and the
AST-facing adapter still allocate results through the manager, so this alone
does not provide an end-to-end no-global-AST speculative path. Roll back candidate
proof records, indexes and policy state as well as nodes;
discard all temporary handles before index reuse.

A concrete first experiment is shared BV sums. Let `s = a+b+c` at width 8,
with assertions `s+x = s+y` and `s+z <u s+w`. Flattening one user keeps `s`
alive: it removes one 8-bit adder and adds three, for gain -16. Cancelling `s`
directly in the equality removes two adders, gain +16, while preserving `s`
below the unsigned comparison. Do not cancel a common sum in that comparison:
modular wraparound makes the analogous inequality transformation unsound.
This is the report's running example (Sections 2 and 8).

Start with additive nonnegative costs over the reachable DAG, paying once per
structurally shared node: edge count for flattening blowups and width-weighted
adder counts for BV sums. Track predicted bit-blast gates separately from
memory and solver time; a smaller DAG is not necessarily faster to solve.
Use private-only flattening and virtual flattening for cancellation before
materializing shared operands. Extend to joint rewrites over all users of a
shared node, then bounded declared follow-ups. Jointly recount the final graph;
summing independent gains double-counts shared savings. A negative first step
is admissible only as part of a validated improving bundle, not as an isolated
commit that hopes later work pays. Zero-gain normalization needs a well-founded
orientation/potential; retain resource budgets, and reject budget-exhausted
trials without changing the chosen graph. The report's exact potential is
specific to its BV rule set, not a termination argument for Z3's full rules.

Rejected candidates must be reconsidered when relevant fanouts, structures,
contexts or revisions change: a later candidate can create a reusable subterm
that makes a previous rejection profitable. Structural term ordering with full
collision checks can make tie-breaking reproducible; current builder ordering
uses manager declaration/template IDs (`rewrite_builder.cpp:99-125`), so it
does not promise independence from manager history. Log/prove only committed
semantic steps; undo records are not equality justifications. Existing
certified rules can supply local validity, but do not certify the scheduler,
gain accounting or unported native steps.

As a second experiment, separate semantic simplification from compression for
bit-blasting. Reassociate sums into shared pairs, comparing with the existing
`maximize_bv_sharing_rw` used by
`src\ast\simplifiers\max_bv_sharing.cpp:23-50`. Ensure no later flattening pass
undoes the pairs. Arie's two-phase pipeline is explicitly planned, not built
(report Section 11.6). Bounded beam/portfolio search is a later extension:
explore schedules from checkpoints or isolated arenas, score final roots, and
retain the best valid result. A true optimum needs a specified search space and
exhaustive search or an optimization encoding; introducing an e-graph alone
does not make shared-DAG extraction optimal.

Validate predicted gains against whole-root recounts, rejected-trial state
restoration, shared-user bundles, cycle guards, proof validity and re-import
fixpoints. Measure import, search, export, snapshot/undo memory and downstream
solving separately. No performance conclusion for this checkout follows from
the report's corpus.

### 9.3 Should hash-consing be integrated now?

**Yes as an explicit facility needed by candidate reuse and costing; no as a
mandatory eager invariant of every allocation and replacement.** Preserve raw
`rewrite_arena::mk_app/mk_var/mk_quantifier` allocation semantics. Explicit
find-or-make builder operations opt into the table. No operation traverses root
links to decide structural identity, and no deduplication pass merges old nodes.

Import still preserves sharing through an `expr*` memo, and raw native
construction still allocates a new row. Optional lookup/shared constructors
are now available; their implementation and rollback model are
described in Section 3's Structural interning subsection. Native reducers have
not switched their default builders to interning. Structural equality remains
the fallback for distinct, separately allocated child cones. Manager hash-consing
of proof snapshots and exported ASTs alone does not deduplicate arena rows.

Keep the following invariants explicit:

1. Keys use exact declaration identity and ordered construction-time child IDs;
   variables include index/sort, and binders include all preserved metadata
   and annotations plus body. Alpha-equivalence and AC normalization are
   separate transformations. Hashes only filter; compare complete keys.
2. Index retained construction identities, including nodes that have since been
   rewritten. Active-edge retargeting does not change construction keys. Several
   raw nodes may have one key; lookup returns the earliest matching row itself,
   without following its root. Lookups incrementally index newly appended rows.
3. Keep hash-consing separate from replacement, completion and proof history.
   A hit returns an existing handle without adding a rule or merging nodes.
   Share children explicitly at construction if recursive sharing is desired.
   Allocation undo removes only discarded rows' owned entries before releasing
   their metadata; surviving keys remain cached across rollback.
4. Build the index lazily, or make its lookup mode explicit, so a sharing-preserving
   import need not pay for an index it never queries. Preserve rollback correctness
   when the index is first built inside a trial. Track the indexed prefix of each
   row kind, and retain exact ordered-key comparison even when hashes collide.

Do not turn replacement into an implicit cascade of merges. Costing must account
consistently for separately allocated duplicates rather than treating
hash-consing as a rewrite. Maintain root liveness separately from the index.

Compatibility contracts, optional construction-time hash-consing and independent
arena-backed AST reduction are implemented. Sections 12.2 and 16 now add native
DER with context-sensitive substitution and root-aware candidate transactions.
Remaining work includes a marshal-free shared local rule kernel, measured cost
refinement, broader groups/lookahead and phase-specific policies. Tests cover duplicate creation,
raw versus rewritten child identity, rewritten duplicate roots, repeated arguments,
binders, forced hash collisions, lazy index creation after rewriting, rollback
rebuilds, index reuse and preservation of rewrite explanations. Benchmark
against raw construction before making interning the native builder default.

## 10. Current performance bottlenecks

This is a source-level analysis of the current implementation, not a profile or
measured speedup claim. Priority below reflects structural risk; actual time
shares depend on the workload. In particular, a cached second rewrite of the
same completed root is cheap and should not be used to characterize first-run
rewriting.

| Priority | Path and evidence | Cost and recommended direction |
|---|---|---|
| Reduced in both proof modes | `rewrite_arena.cpp`, `allocate`, `version_term`, `record`, `record_ancestors`; `arena_rewriter.cpp`, `proof_trace` | The core records immutable versions without eager AST snapshots. Proof recipes retain arena handles and are extracted only after normalization. Version history and ancestor propagation still cost time/memory; final exports construct requested ASTs. |
| Removed per reduction | `arena_rewriter.cpp`, `normalization`, `run`; `rewrite_arena_bridge.cpp`, import/export | The boundary internalizes input/context DAGs before the node worklist starts. Reduction, rebuilding, binder changes and revisits operate only on arena nodes. Exports occur after normalization and reuse undo-aligned immutable-version caches. Boundary conversion and persistent-session retention remain measurable costs. |
| High | `rewrite_arena.cpp`, `replace`, `affected`, `record_ancestors` | Core replacement walks ancestors for discovery and immutable proof-version dependencies. The unused completion-invalidation walk has been removed. Changed wide ancestors require scanning their arguments. Reuse one affected closure and maintain dependency order. The AST adapter dispatches local reductions without committing replacements; it is not a persistent whole-query replacement scheduler. |
| High | `rewrite_builder.cpp`, `equal`, `compare`; raw `mk_app` | Builders now always hash-cons construction, so identical candidates share rows. `equal` decides identical, shallow-mismatch and same-children cases without allocating, and walks the terms only otherwise. Structural equality remains the fallback for rows that differ only below the top level. |
| High | `basic_rewriter.cpp`, `junction`; `bv_rewriter.cpp`, `bitwise`, `polynomial`; `arith_rewriter.cpp`, `collect` | Duplicate/complement checks and monomial merging scan accumulated results, invoking structural comparisons. Wide junctions and sums can require quadratic comparisons. Bucket by exact structural term/factor keys, verify collisions, and preserve multiplicities and output ordering. |
| Medium | `rewrite_arena.cpp`, `link`, `unlink`, `retarget`, `save_node`, `save_slot`, `record` | An edge move records several full slot/node inverses; a slot can be saved repeatedly within one operation. Full-state tagged union records also make small updates pay for the largest inverse payload. Measure undo bytes, then coalesce first writes within a well-defined operation boundary or specialize inverse payloads. |
| Medium | `certified_rewrite_builder.cpp`, `describe`, `input`, `input_eq`; certified plugin adapters | Each attempt builds a multi-node request, classifies sorts/operators/numerals and reads parameters, including fields irrelevant to many rule cases. Equality dispatch may build several requests before native fallback. Add cheap operator/coverage filters and operation-specific views; keep classification faithful and rollback-safe. |
| Medium | `rewrite_arena_bridge.cpp`, import/export; `rewrite_builder.cpp`, `args_view`, `mk`; variadic rows | Read-only argument copies have been replaced by borrowed views and common-arity construction scratch buffers are inline. Export now shares the rollback-safe version cache. Declaration lookup, variadic storage, import bookkeeping and retained export/history pins remain costs. |

**Implemented argument-allocation cleanup:** `rewrite_builder::args_view` returns
an indexed, iterable, non-owning range; `copy_args` explicitly takes a snapshot.
Reducers and certified-plan interpretation iterate existing arguments without
materializing an input vector. Construction accepts borrowed views, vectors,
inline buffers and initializer lists. Argument/domain scratch storage for up to
three children is inline, and bridge/proof materialization reuses local buffers.
Hash-cons probes borrow raw construction IDs without allocating a key child
vector; retained signatures store up to three child IDs inline and still use
immutable `original` IDs, never rewrite representatives.

Array-select traversal keeps the current array in a scalar rather than copying
and editing the input argument list. DER walks children by index and allocates
a replacement child list only after the first changed child; single-root
transforms avoid singleton input/output vectors. Arithmetic distribution first
checks the existing `som_blowup` bound, then enumerates combinations using one
factor buffer instead of copying every partial product. Read-only session cost
measurement streams postorder nodes; mutation passes retain explicit postorder
and argument snapshots. Arena-backed views must not span replacement or
rollback, and contiguous backing storage must outlive its view. These changes
remove identified allocation sites, not every scratch allocation. The later
arena-only driver also removes per-reduction cone import/export.

### 10.1 Amplification and qualifications

**Boundary amplification has been removed from reduction.** The arena-node
worklist retains its context-keyed memo throughout normalization; input/context
DAGs are imported beforehand and results/proofs exported afterward. AST result
caches avoid repeated calls and the version cache avoids repeated reconstruction.
The former depth/FIFO scheduler and stale revision-tagged entries remain removed.
Independently, core
`replace` still discovers affected ancestors and `record_ancestors` scans child
slots for proof dependency readiness. A future persistent arena driver would
need incremental dirty scheduling; simply dropping an ancestor whose immediate
child ID stayed unchanged would miss descendant changes.

**Shared-DAG comparison has been corrected.** Both `equal` and `compare` now
memoize node pairs within each call, using a full 32/32-bit key. This fixes the
previous overlapping 24-bit encoding and prevents exponential unfolding of
different-ID shared DAGs such as `x[k+1]=f(x[k],x[k])`. Regression tests exercise
an actual kind-tagged-ID key collision, deep equal DAGs and replacement/undo.
Repeated comparisons in separate sorting/rule calls can still duplicate work;
revision-keyed summaries with exact collision checks remain a possible follow-up.
`compare` first descends without allocation while at most one child pair
differs by identity, as `ast_lt` does, and AC sorts run only on unsorted lists.
Wide junction and bitwise duplicate sets key current representatives by
hash-consed identity (`identity_index`); lists below eight entries still compare
structurally. See `ARENA_PERF.md`, round 2.
Like `ast_lt`, `compare` orders by the representative row's creation depth
before descending; ITE rules use `equal` with a two-pair budget, close to legacy
pointer equality. `arena-simplify` wraps its goal in an `arena_rewriter` batch
(`begin_batch`/`end_batch`), so subterms shared across formulas and cached results
are imported once per goal rather than once per formula transaction. See round 3.
`equal`/`compare` read representative rows directly, small duplicate sets use a
two-pair `equal` budget, plugin parameter views are cached per local/global
parameter generation (`gparams::generation()`), and the hot `rewrite_arena`
accessors are inline. See round 3, part 2.
The signature (hash-consing) index is an open-addressed table of row IDs keyed by
construction-time children (`argument::original`), with an fmix64-finalized hash;
`arena.signature-probes`/`arena.signature-finds` expose clustering. See round 4.
Each allocation journals a single `allocation_undo` entry, which also truncates the
row's definition proof record on rollback; `append_record` writes that record unjournaled.
`compare` orders lexicographically like `ast_lt`. It and `equal` share an exact pair memo:
inline for the first 64 pairs, then a hash map. `identity_index` keeps small sets inline.
`arena_rewriter` caches its rewriter options per parameter update. See round 5.
In a batch, the query is goal-wide: `begin_batch` registers every query root once,
and transactions skip `add_root` for persistent batch roots (`arena.query-visits`).
`rewrite_arena::is_root` is an O(1) per-row `root_slots` counter, journaled with
the node state and transferred by `replace`. See round 6.
`rewrite_arena` accessors read rows unchecked after a validating `find`.
`normalize` consumes already-completed children without pushing frames
(`arena.normalization-frames`), and query-use counts are a dense vector by AST id.
See round 7.
Without proofs, a batch keeps each formula's arena work (rewrite records, allocations
and the shared-result marks in `batch_shared`) until `end_batch`, instead of the
export/rollback/re-import expression cache. An invalidation in a batch, or a failed
formula, rolls back to the mark set after `begin_batch` registered its roots. See round 8.
`arena-simplify` discards its rewriter after each application rather than rolling the
batch back. `compare` descends through first differing children without traversal
state, falling back to the memoized walk only at unshared duplicates, and
`rewrite_builder::sort_nodes` sorts with each operand's row read once. See round 9.
BV `concat` returns `BR_FAILED` when it would rebuild the same application and builds
fused numeral/extract runs once; hot temporaries use stack buffers and maps are
allocated lazily. See round 10.
Plugins report a result equal to the input's representative as `BR_FAILED`, like
legacy; Boolean junctions and equalities reuse the original via `mk_like`, and BV
`sum_changes` also accepts negated summands. `mk_shared_app`/`mk_current_app` skip the
hash-cons lookup when an argument is an unreplaced row without uses: such a lookup
must miss, because edges leave a child only on replacement and rollback removes rows
with their edges. See round 11.
`sort_nodes` orders by per-operand preorder prefixes of shallow keys (the order of
`compare`, which decides when a prefix runs out); `arena_table::shape` reads a row with
one dispatch. The undo, proof-version and child-version logs are `paged_log`s, and a row
built after a missed lookup is entered with that lookup's hash. See round 12.

Flattening and polynomial collection also read occurrences rather than unique
nodes. That is sometimes semantically necessary (a sum is not idempotent), but
repeatedly expanding a shared sum into every user can increase edges and work
quadratically. Memoized linear forms/occurrence coefficients and private-only
flattening avoid materializing the expansion. Preserve XOR parity, arithmetic
coefficients and BV modular arithmetic; a generic visited-node set would be
wrong. Arithmetic `som` expansion already has a `som_blowup` bound
(`arith_rewriter.cpp:137-160`); it is not unconditionally exponential, although
large configured bounds still increase temporary vectors and rational work.

**Representative lookup is another multiplier.** `find` follows uncompressed
directed links, and most public accessors resolve their input again. Long
replacement chains make repeated kind/arity/argument/sort queries expensive.
Resolve once per short-lived view, or introduce revision/rollback-safe lookup
caches. Do not add unjournaled path compression: checkpoints can restore the
old representative graph. Plain kind dispatch alone is a lower priority than
eliminating repeated traversals and AST construction.

**Retained work is not the output DAG.** Committed obsolete rows, snapshots and
undo history remain until rollback/destruction; there is no history-release or
collection boundary. Unforwarded nodes unreachable from the roots can still
contribute use-list edges. One cannot infer live-query memory or fanout from
`num_nodes()` or all allocated parents. Track reachable output nodes/edges,
retained versions/pins, allocated rows and undo bytes separately. Frequent
small trials crossing page boundaries also allocate, initialize and free whole
256-row pages; pooling may help, but must not revive stale handles.

### 10.2 Measurement and optimization order

Add opt-in counters/timers to the existing arena test/benchmark infrastructure,
not a new parallel framework. Count successful rewrites separately from rule
attempts; `get_num_steps()` measures uncached application/binder worklist entries,
not rule attempts. Record traversal/cache hits, import/export edge visits,
ancestor visits, materializations, construction
attempts/no-ops, comparison pair visits, representative hops, certified misses,
undo bytes and peak retained history. Measure import, rewrite, export and proof
extraction separately in an optimized build, with proofs both enabled and
disabled (snapshot materialization is lazy in both modes). Use fresh equivalent inputs for
first-run measurements and report completed-cache hits separately.

Use bounded families for deep leaf rewrites, wide shared junctions/sums,
duplicate shared DAG comparisons, long representative chains, variadic nodes
and nested read-over-write queries. Include realistic mixed-theory formulas;
compare output terms/edges and solver cost as well as rewrite time. Vary size
to distinguish linear, quadratic and sharing-unfolding behavior. Use the
current native suite's equivalence/proof/rollback controls while changing one
mechanism at a time. Do not increase semantic coverage or change scheduling
policy during representation-only comparisons.

The pair-key fix, call-local comparison memoization and initial counters are
implemented. Lazy snapshots now cover both proof modes and AST-worklist proofs
are deferred until simplification completes. Next, avoid unchanged candidate
allocation and add structural reuse; unify ancestor propagation and dirty
scheduling; replace quadratic rule scans;
then tune certified views, temporary buffers and inverse-record layout based
on the resulting profile. Dependency-sensitive rules below require explicit
wake-ups even if the general scheduling optimization is deferred.

## 11. Plan: private-store read-over-write expansion

The native array plugin is now implemented (Section 12). The following
private-store profitability policy remains a separate extension, not an
unconditional change to `th_rewriter` or an implicit fanout-sensitive rule:

```text
q = select(s, j), s = store(A, i, v)
    -> ite(i = j, v, select(A, j))
provided s has exactly one current argument use: q's array argument
```

The read-over-write identity is valid regardless of sharing. The parent check
is a profitability/representation guard, not a logical premise. A shared
`select` is allowed: replacing its one node patches all its users without
duplicating the replacement. A store with a second select or any other parent
must not take this expansion. Check the store's own uses, not the uses of its
base array `A`.

### 11.1 Guard, cost and API

Resolve the select and store representatives and verify the array declaration
family, `OP_SELECT`/`OP_STORE`, exact arities and sort compatibility. Initially
support one-index arrays only (`select` arity 2, `store` arity 3); leave
multi-index arrays unchanged. A later extension uses the conjunction of all
index equalities, not one equality chosen from the index tuple.

The existing `parents(s)` returns one entry per argument occurrence and
allocates a vector for the entire list (`rewrite_arena.cpp:767-772`). A prototype
can require `parents.size()==1 && parents[0]==q`. For the production fast path,
add an allocation-free `has_single_use(s, q, slot=0)` query that checks the first
use handle, its owner/slot, and the absence of a next handle. After resolving
representatives, this is O(1) and does not enumerate a high-fanout store.
Count use occurrences, not distinct
parent IDs: two uses in one parent are not a private single array edge. The
predicate is read-only and must resolve obsolete handles without exporting ASTs.

For the stronger claim that eliminating `q` also eliminates `s` from the
query, exclude registered root/external uses of `s`. Use lists currently omit
those. Also define whether dormant unforwarded rows count; counting all rows
is conservative for the argument-use guard but may reject a store that is
private in the reachable query. Start with the conservative list predicate,
and document this limitation until root ownership/reachable-use maintenance is
added. Do not use manager refcounts, which include bridge/proof pins.

**The guard prevents retaining the store for other argument users; it does not
prove zero node growth.** With all four operands retained elsewhere, unknown
indices and no reusable structures, removing the old select and store removes
two operator nodes, while adding equality, ITE and base select adds three:
one extra operator node. Known equal/different indices and structural reuse can
reduce that cost. Treat this as a private-store elimination heuristic that
permits bounded local growth, not as a `never-raises` rule. A strict non-growth
mode would additionally require the root-aware gain check of Section 9.2;
do not silently impose that extra restriction on the requested rule. Track
array-store elimination and added ITE/equality nodes separately from total size.

The legacy array reducer already expands read-over-write, but has different
gates (`src\ast\rewriter\array_rewriter.cpp:320-382`): in its unknown-index case
it checks flags, constant-array/value cases and the *base* array's refcount.
Do not copy that condition as the arena's store-parent test. Preserve legacy
options on the compatibility path; expose this new heuristic through a
separate arena option, initially opt-in, to isolate performance/UX changes.

### 11.2 Plugin integration and construction

`src\ast\arena\array_rewriter.h/.cpp` now implements `rewriter_plugin`, is
compiled into the arena component and supplies the default array-family rules.
It is owned by the same `rewriter_plugin` registry as Basic, Arithmetic and BV,
with no separate scoped pointer, fallback dispatch or parameter-update path.
Duplicate array-family registration is rejected just like other built-ins;
sequence-family test doubles exercise the extension registry. Add the separate
private-store option to this plugin only after its use-dependency wake-ups and
root-retention policy exist.

Check the gate before allocating candidates. Build the equality `i=j`, then
the base select using the original select declaration and arguments `(A,j)`,
then a basic-family ITE with branches of the select's result sort. Use separate
construction statements and optional structural find-or-make. Return a
replacement/status for the driver; never call `replace` from the plugin and
never replace the store with the scalar value or ITE. The current AST adapter
publishes the exported candidate and proof, then rolls back its local arena
transaction. Generated terms must be revisited through the sole worklist's
bounded/full status handling and resource/step limits. Same-index elimination
can return `v` directly as a companion cheap
case; index disequality must be established by sound existing local reasoning,
not by unequal node IDs.

After replacing `q`, the old store becomes argument-unused, but its row and
outgoing uses remain because the core has no collector. On nested store chains
these dormant uses can prevent later base selects from passing the guard.
Add undoable reachable-liveness/collection maintenance, or explicitly defer
recursive private-store expansion and accept this conservative missed case.
Do not unlink an unused store's children without tracking root retention,
reactivation by later imports, proof versions and rollback. This is an
implementation dependency for a complete nested-chain optimization, not a
reason to reinterpret stale edges as current reachable users.

### 11.3 Wake-ups, proofs and validation

The rule would read a structural dependency absent from the current AST cache:
the store's whole-query use list. Per-application scratch imports do not expose
all users or retained roots, so the current adapter cannot safely implement
the proposed global private-store policy. First introduce a persistent,
context-safe reachable-query view. In that design, if `s` feeds two reads and
the second simplifies to `v`, removing its use can make the first eligible
without changing the first read's arguments. Core `replace` updates proof
history for ancestors of the removed read, not the surviving sibling read.

Record a wait for rejected private-store candidates and notify it when a
committed use change leaves one use. Enqueue the surviving select and clear its
cache entry through a policy-dependency revision/event path; a content-only
cache cannot detect a fanout change. Notify on merges, reachability changes and externally registered root
changes as appropriate. Do not wake on tentative construction/rollback, and
restore waits/queue state or rebuild it after undo. Parameter epochs alone do
not capture fanout changes. Recheck the gate immediately before commit.

Initially the existing immutable before/after snapshots and native tagged
rewrite proof describe the array identity; validate its rewrite side condition
with the SMT solver/proof checker. The parent guard need not enter the equality
proof. Existing F* BV/basic/arithmetic certificates do not cover array
semantics: a certified array plugin requires a new array/select/store semantic
model and a proved read-over-write producer/classifier, as a separate milestone.

Extend `src\test\arena_rewriter.cpp` and, for the use predicate/liveness events,
`src\test\rewrite_arena.cpp`. Cover the eligible symbolic-index case, a shared
select over a private store, same-index reduction, two different selects,
non-select store users, repeated uses in one parent, wrong-family lookalikes,
multi-index rejection, a separately retained store root, nested stores and
dormant users, and forwarded handles. Verify the second-user-disappears wake-up,
parameter invalidation, candidate-failure cleanup, cancellation, nested pop and
same-scope rollback. Check semantic equivalence, exact expected structure,
proof extraction, unchanged shared stores and measured node/edge deltas; include
the +1-node example so tests do not encode a false no-growth guarantee.

Run the two targeted native test modules after building `test-z3`; also perform
the repository's basic SMT, Python-binding and CLI-help checks when code is
implemented. Scale private/shared and nested-read families in Release builds,
recording guard hits/misses, wake-ups, retained store rows, output ITEs and
solver work. This section remains an integration plan for the private-store
policy; the native array rules below do not claim that policy or a speedup.

## 12. Independent traversal, native arrays and DER migration

**Implemented:** the arena production sources no longer include or call the
legacy AST array reducer, DER engine or `rewriter_tpl` implementation. The AST
facade owns an iterative worklist with explicit enter/children/revisit states.
Application proofs compose non-reflexive child premises by congruence, then
compose the arena rule proof and any requested revisit proof. Binder proofs
lift body equalities with bind/quantifier-introduction proofs. Substitution
values are terminal, while result revisits respect their separate depth budget.
Cache invalidation is deferred until the effective binding/substitution context
changes or settings require it. Failed calls undo only their cache insertions.
Binding-only calls reuse matching contexts and return no proof, even with a
proof-enabled manager.

### 12.1 Native array coverage

`arena::array_rewriter` reads and constructs arena IDs through `rewrite_builder`;
it does not export operands to an AST rewriter. It supports:

- Select over same-index stores, provably different numeric/Boolean indices,
  constant arrays, maps and as-array declarations; optional select-over-ITE.
- Store overwrite, store-back of a matching select, redundant constant-array
  stores and optional sorting of provably disjoint stores.
- Maps over constant arrays and set operations lowered to Boolean maps.
- Constant-array equality, store-versus-its-base equality and optional
  same-base store-chain equality expansion into pointwise constraints.

Multi-index comparisons inspect the whole tuple: one provably unequal index
is sufficient even when earlier indices are unknown. Unequal IDs alone never
prove disequality. Unknown read-over-write can produce a conjunction of index
equalities and an ITE. `blast_select_store` permits expansion through store
chains; `expand_select_store` conservatively handles a store whose base is not
another store. Neither gate depends on use counts or AST reference counts, so
the private-store wake-up mechanism of Section 11 is not silently required.
Constant-array bases also permit expansion. These are native policy choices,
not exact legacy sharing-heuristic parity.

Unported rules, including general lambda beta-reduction and advanced nested-store
expansion, leave terms unchanged. Constant/eta lambda rules currently live at
the AST binder boundary, not in the native ID-based rule layer. Native arrays and quantifier
rules use tagged rewrite proofs with checked test side conditions; they are
**not** covered by the existing F* Basic/Arithmetic/BV certificates.

### 12.2 Removing DER without globally rewriting bound variables

`arena_der_rewriter.h/.cpp` now provides a self-contained, arena-native
destructive multi-equality resolution service:

```cpp
arena::arena_der_rewriter der(a);
arena::node_id result = der(root);
// For a speculative local candidate, without forwarding root:
arena::node_id candidate;
br_status status = der.reduce(root, candidate);
```

The whole-DAG entry point rewrites nested quantifiers bottom-up to a fixpoint
and publishes one equality at the supplied root. `reduce` handles one
quantifier to its local fixpoint, returning `BR_REWRITE_FULL` on change; a caller
may then publish or discard the candidate. Both APIs roll back scratch work on
no change or exceptions. They use the active arena body, never the template's
possibly stale AST body. Lambda binders are traversed capture-safely but are
not themselves DER targets.

For `exists`, flatten conjunctions and solve equalities/Boolean literals; for
`forall`, flatten disjunctions and solve disequalities/Boolean literals, also
handling Boolean equivalences and negated Boolean variables. Preserve
non-definition literals and choose the first definition per variable. An
ID-based dependency traversal breaks cycles by retaining one defining literal;
topologically normalize the remaining definitions and substitute them
simultaneously. Self-dependent definitions remain unresolved. Shared
connectives are flattened once, rather than unfolded into an exponential tree.
Nonempty-sort semantics are retained: universal positive equalities over
arbitrary sorts are not reduced to false, because singleton domains matter.

The internal iterative binder transformer memoizes by `(node, binder depth)`
within each substitution plan. It shifts replacement free variables beneath
nested quantifiers/lambdas, then removes unused declarations and lowers outer
indices. Names, sorts, qid/skid/weight, patterns and no-patterns move together.
As in legacy unused-variable elimination, a ground residual body drops the
outer binder and its annotations. Unlike legacy DER's conservative terminal
check, quantified right-hand sides can be processed using binder-aware
dependency analysis. No shared de Bruijn variable is globally forwarded.

Bodies, dependency analysis, substitutions and reindexing stay in arena IDs;
there are no production calls to legacy DER, AST substitution or a theory
rewriter. Bodies and annotations are ordinary arena argument slots; retained
declarations refer to the immutable original metadata. Transformed patterns,
variables and quantifiers are reconstructed only by final bridge export or
explicit proof extraction. Reduction itself is AST-free in either proof mode.

The `quantifier_rewriter` adapter delegates local reduction to this service.
The AST facade still honors `enable_der=false` and preserves its existing
pattern gate for compatibility; direct standalone use supports annotations.
Its other binder housekeeping now also runs on arena nodes. The standalone service records
a trusted `arena.der` root equality; ordinary arena history/congruence supplies
the explanation and supports later proof extraction after proof-disabled
execution. This does **not** extend the F* certificate set.

Tests cover guarded existential/universal formulas, dependent/duplicate/cyclic
definitions, Boolean polarities, mixed sorts, open indices, nested quantifiers
and lambdas, annotations and metadata, raw native bodies, shared DAGs,
idempotence, staged candidates, cancellation, nested pop and suffix rollback.
Both proof modes and late proof extraction are checked; legacy DER is only a
test oracle, with semantic rather than universal syntactic parity. A public
general-purpose binder-transform API, beta-reduction and quantified
`rewrite_session` support remain separate next steps.

## 13. Comparison with SeaHorn's current C++ arena

This comparison inspects the requested [SeaHorn `Arena.hh`][sea-arena-header],
at file revision `1df7913fb3f0a5f834ea16df1b12a14be72dcc7a`
(2026-12-07; header blob `e5dd8740ce88d86995fe916117cf81761d1c4338`),
against this checkout's `src\ast\arena` sources, including lazy proof-disabled
snapshots. The header supplies API contracts and inline code, not a verification
of its out-of-line implementations or performance. These findings extend the
report-based discussion in Section 9; they are not benchmark results.

Sections 13-15 retain the comparison baseline and proposed milestones before
the implementation in Section 16. In particular, root slots, nonallocating use
iteration, pair-comparison fixes and a separate ground session are now present.

**The main opportunity is a persistent, root-aware transformation session, not
another allocator redesign.** SeaHorn's arena is directly query-oriented: it
tracks external roots, use counts, speculative candidates, collection and
policy-dependency events. Our core has stronger general rollback support and
richer Z3 terms. The public facade now imports once, normalizes arena nodes and
exports afterward, then rolls back the call. It does not expose a persistent
whole-query mutable DAG optimizer; that remains the separate root-aware session.

### 13.1 Contracts worth adopting, and contracts to keep distinct

| Area | SeaHorn header contract | This implementation and recommendation |
|---|---|---|
| Term storage | Operator-specific Boolean/BV representation, SoA node/edge columns, compact sorts, inline small numerals and interned wide values | We retain exact Z3 declarations/sorts, variables and binder metadata in kind-tagged stable pages with inline small-arity slots. Keep this generality and owner-free use handles. Measure bytes per node/edge, cache misses and declaration construction before considering hot/cold field splitting or a BV-specific payload fast path. Do not copy the lossy foreign-sort encoding. |
| Roots and uses | [`users`, `fanout`, `addRoot`][sea-arena-query] expose edge occurrences, root slots and constant-time use counts | `parents` allocates a vector and omits roots; `uses` provides a nonallocating occurrence range. Journaled root slots, incremental reachable-query counts and a dense reachable list now support persistent sessions. Distinguish graph-edge counts from reachable-query uses: dormant unforwarded rows still own edges today. |
| Structural reuse | [`mkShared`/`lookupShared`][sea-arena-mutation] search current structure, excluding forwarded answers; `hashcons` separately merges congruent live nodes | Our `find_*`/`mk_shared_*` index immutable construction children, may return rewritten rows and never resolve the returned handle. Preserve that API. If candidate costing needs current-graph reuse, introduce a separately named active-signature lookup, maintained on patches or rebuilt per trial. Never silently turn construction lookup into representative lookup. |
| Replacement and cycles | `replace` patches edges and roots; a rank bound filters cycle searches, with a paranoid full-walk cross-check | Our `replace` resolves representatives, does a full reachability check, discovers ancestors and records proof versions. Consider a journaled rank fast path after measuring cycle-walk cost. Ranks must strictly dominate every active child, with upward repair on edge changes and correct restoration on undo; an unchecked or stale depth is not a sound cycle guard. |
| Candidate transactions | [`Speculation`][sea-arena-speculation] allows tentative construction, not replacement of existing nodes; commit keeps reachable candidates and reject restores the construction state | Our `mark`/`rollback` also undo replacements and proof versions, and support nested scopes. Keep that stronger general facility. Add an exception-safe candidate-scope wrapper with explicit commit/reject, initially over the existing journal. A specialized append-only fast path is justified only by measured journal cost and must still undo use-list/index changes to old children. |
| Cache dependencies | Term keys, export `epoch`, and cone-dirty tracking describe distinct invalidation domains | The bridge shares an immutable-version AST cache with proof snapshots. Version identities and journal-aligned truncation preserve surviving entries and prevent index-reuse confusion. Policy-dependent term caches still need explicit dependencies, including use counts, roots and context where appropriate. |
| Scheduling events | [`setFanoutWatch`, `setFanoutChangeWatch`, `setStaleWatch`][sea-arena-events] distinguish threshold crossings, watched use-count changes and term-key invalidation | There is no corresponding public notification path here. Add committed-event delivery and deduplicated wake-ups for waiting candidates, with queues/watches restored or rebuilt after rollback. Cover root changes and removal of dormant uses, not just argument retargeting. The header's threshold watch is specifically kill-driven; it is not by itself a complete Z3 dependency protocol. |
| Collection and lifetime | `kill`/`collect` remove zero-use nodes and their fanout-free cones; logged IDs remain tombstones except rejected unlogged speculation | We retain rows and immutable history until rollback/destruction, and may reuse rolled-back indices. Separate active-query liveness, historical version retention and physical storage. Start with root-reachable costing without reclamation. Later add an explicit phase/history-release boundary or rebuild survivors into a fresh arena, with handle remapping and published-proof safety. Do not erase payloads still needed for lazy explanations. |
| Reasons and logical effects | [`Reason`][sea-arena-reasons] is mandatory; fact IDs, firing hints and premises are explicit. `weaken` is distinct from equality replacement | Our optional symbol label identifies a trusted rewrite, and `replace` accepts only context-valid equalities. Require a reason at new transformation-session commit sites, while keeping congruence, certified steps and trusted steps distinguishable. Labels alone are not certificates. Introduce separate root/definition/elimination operations before using arenas for non-equational preprocessing. |
| Diagnostics | `ArenaStats`, [`verify`, `state`, index cross-checking and mutation hooks][sea-arena-checks] make maintenance costs and restoration observable | We have node/undo/version counts, `check_invariant`, rollback tests, random undo and collision tests. Extend these rather than replace them: expose operation counters and a test-only logical-state digest, compare maintained caches with slow reference queries, and inject failures at update boundaries. |

SeaHorn's current-signature index and our construction-signature index solve
different problems. For example, after `x -> y`, an active `f(x)` row has child
`y`; SeaHorn-style active lookup can reuse it for `f(y)`. Our construction
lookup still identifies its original `f(x)` signature. Neither behavior implies
an arena-wide congruence invariant. A future deduplication pass needs a separate
contract for representatives, roots, completion, use events, rollback and
congruence explanations; it is not a change to `mk_shared_app`.

Local evidence: `rewrite_arena.h` defines the public use/lookup/checkpoint APIs;
`rewrite_arena.cpp` contains `argument`, `node_state`, `make_signature`,
`restore`, `reaches`, `affected`, `record_ancestors` and `replace`;
`rewrite_arena_bridge.cpp` contains import memoization and version-cached export;
`arena_rewriter.cpp:normalization` contains the arena-only context worklist.

### 13.2 Performance improvements suggested by the comparison

Prioritize avoiding work, then reducing per-update cost:

1. **Keep the query in the arena between reductions.** Add a separate persistent
   session/ID worklist rather than changing the AST facade's scoping semantics.
   Import all selected roots once and export committed roots at the boundary.
   This removes repeated cone marshaling and supplies the whole-query use view
   required by Section 11. Begin with ground, unconditional rules; the existing
   adapter remains the compatibility path for binder/substitution-sensitive work.
2. **Probe before building.** SeaHorn exposes lookup without term construction
   (derived indexes may allocate) and term-key/shallow-comparison helpers for
   planned nodes. Add candidate descriptors
   and dry-run estimates, using a distinct active lookup where required. Validate
   estimates against a whole-root trial recount before relying on them. A probe
   cache must record all fanout, reuse-availability and context dependencies it
   reads; rejecting a candidate cannot mark it complete forever.
3. **Make comparisons DAG-aware.** The comparison found overlapping pair keys
   in `rewrite_builder::equal` and sharing-unfolding in `compare`; both are now
   fixed with full-width keys and call-local memoization (Section 10.1).
   Revision-keyed structural summaries remain a possible extension.
   SeaHorn's cached term keys are a useful filter/order design, not
   proof of equality. If reproducibility across manager histories matters,
   define stable declaration, sort and binder keys instead of pointer/AST-ID
   ordering; do not make printed names alone the declaration identity.
4. **Share mutation propagation and instrument it.** Reuse one affected closure
   for invalidation, dependency scheduling and bottom-up version updates where
   possible. Measure ancestor/argument visits, representative hops, edge patches,
   comparison pairs, signature hits, import/export visits, materialized versions
   and undo bytes. Then evaluate rank guards, short-lived resolved views and
   first-write inverse coalescing. Keep cancellation checks in long walks.
5. **Bound retained state explicitly.** Lazy snapshots already remove eager
   AST allocation with proofs disabled; disabling an external log, as SeaHorn
   permits, would not remove our version/ancestor costs. Retain the current
   ability to explain history and enable proofs later. Any future history-free
   mode must be an explicit, different contract. Do not reclaim rows merely
   because current roots stopped reaching them.

For costing, distinguish allocated rows, active root-reachable IDs, structurally
distinct exported terms and downstream gates. Two distinct arena IDs can export
to the same hash-consed AST. Initially report both ID-DAG and structural-DAG
counts, using an exact scratch structural recount as the oracle; otherwise a
reuse estimate can claim savings that export would already obtain. Root slots
and repeated argument occurrences matter to MFFC accounting, while history pins
do not. The `setDying` view in SeaHorn is relevant to future definition removal,
but is unnecessary for the first equality-only optimizer.

## 14. Uses beyond replacing `th_rewriter`

An arena is useful wherever a phase creates many temporary term graphs, needs
reverse dependencies, or compares alternative outputs before publishing ASTs.
It is not a replacement for every solver graph. These are candidate integrations,
not claims that the current rewriter already implements them.

| Use and existing integration point | Arena contribution | Required boundary and first experiment |
|---|---|---|
| **Goal-wide BV compression before bit-blasting**: `src\ast\simplifiers\max_bv_sharing.cpp`, `src\ast\rewriter\maximize_ac_sharing.h` | Compare factorizations/reassociations jointly across assertions; preserve shared sums/products and select by reachable-DAG or predicted circuit cost | Best first non-`th_rewriter` consumer. Import a batch of ground BV roots, run a separate compression phase, export equality proofs and keep formula dependencies. Compare with `maximize_bv_sharing_rw`; ensure subsequent flattening does not immediately undo compression. |
| **Boolean/BV circuit construction**: `src\ast\simplifiers\bit_blaster.cpp`, `src\ast\rewriter\bit_blaster` | Build and share transient Boolean circuits, try local balancing/factoring, export only the chosen circuit or lower through a dedicated SAT adapter | Follow compression, not part of its first milestone. Preserve bit order, constant-to-bit mappings, hidden fresh declarations, model reconstruction and proof support. SAT literal identities and clause justifications belong to the lowering layer, not arena IDs. |
| **Equation solving and definition elimination**: `src\ast\simplifiers\solve_eqs.cpp` | Maintain occurrence/free-variable summaries through parent lists; trial alternative acyclic definitions and estimate the whole-query substitution cost | The source already notes repeated subterm traversal in substitution extraction. First prototype ground uninterpreted-constant definitions with frozen-symbol checks. Carry equation dependencies and model reconstruction on a transaction trail. A goal assumption `x=t` is not an unconditional justification for globally forwarding `x` outside that goal context. |
| **ITE lifting and definitional preprocessing**: `src\ast\normal_forms\elim_term_ite.cpp` | Reuse names across roots, compare lifting against local expansion, and avoid constructing rejected definition DAGs as global ASTs | Commit the rewritten roots, added defining assertions, fresh-name ownership, proofs and model-converter entries atomically. Replacing `ite(c,t,e)` by a fresh constant alone is not an equality. Keep failed-trial declarations private to the phase or explicitly account for their manager lifetime. |
| **Binder transforms**: `src\ast\arena\arena_der_rewriter.cpp`, Section 12.2 | DER now has internal capture-avoiding substitution/shift and unused-variable elimination; a reusable public service and beta-reduction remain extensions | Memoize by node plus binder depth/cutoff and substitution-plan identity. Transform annotations together with bodies and never forward a shared de Bruijn variable globally. This is a general transformation service, not another theory simplification rule. |
| **Projection and QE candidate construction**: `src\qe\mbp\mbp_term_graph.h` | Scratch storage for alternative projected formulas, vocabulary/occurs summaries, candidate rollback and output-size comparison | Later experiment around one projection plugin. Keep the existing term graph's congruence classes, disequalities and model reasoning authoritative. Directed rewrite representatives do not provide congruence closure, model-based projection or quantifier elimination by themselves. |
| **Bounded transformation portfolios**: transaction/costing layer of Section 9.2 | Try short rule schedules or follow-up bundles, retain the best valid roots, replay only the winning history | Start within one ground preprocessing phase, with step/node/time budgets and deterministic tie-breaking. Keep the unchanged input as a fallback. This optimizes a bounded search space, not a global optimum; sequential rollback is sufficient initially, with no shared-arena parallel mutation. |

### 14.1 Separate equality, assumptions and goal transformations

The current core's equality explanation is a useful narrow contract. Preserve it
instead of extending `replace` to mean every preprocessing action:

- An unconditional rewrite supplies `old = new`; congruence propagates it to any
  use in the same context. Root-specific dependencies still travel with the
  surrounding assertions.
- An assumption-dependent rewrite additionally carries the assumptions/dependency
  set and its scope. It cannot pollute another root/context's unconditional
  representative or completion cache.
- Introducing/eliminating definitions changes the assertion set and often its
  signature; it requires goal-level proof rules and model reconstruction.
  Projection may preserve an existential relation or only the model-based
  projection contract, not pointwise equality of the old and new formula.

Put roots, dependencies, proofs and model-trail actions in a session-level
transaction coordinated with `dependent_expr_state` and
`model_reconstruction_trail`. Keep the storage core's equality journal separate.
SeaHorn's explicit `weaken`/premise/fact interfaces are evidence that these
logical effects need different operations, not APIs to copy without their
semantics. No direct replacement of the SMT/EUF e-graph, persistent AST manager,
or MBP congruence graph is proposed.

## 15. Scoped next steps and acceptance gates

Implement the following as separate changes. M1 depends on M0; M2 on M1;
M3 on M2; M4 on M3. M5 follows the measured outcome of M4, with additional
consumer-specific prerequisites below. Sections 11 and 12 remain the detailed
rule/binder plans; this sequence supplies their missing query-level foundation.

| Milestone | Bounded scope and likely files | Acceptance gate |
|---|---|---|
| **M0: comparison correctness and a baseline** | Fix full-width pair keys and memoize shared-DAG comparisons in `rewrite_builder.cpp`; add focused comparison tests and opt-in counters in existing arena sources/tests. Establish first-run raw/shared-construction, proof-on/off and import/export baselines | Separately allocated shared DAGs compare correctly without exponential pair visits; collision/rollback tests pass; no claimed speedup without measurements. Record AST allocations, reachable nodes/edges, undo/history bytes and phase times. |
| **M1: query roots and observable uses** | Extend `rewrite_arena.h/.cpp` with nonallocating use access and journaled roots/use accounting; add committed use-change events. Keep root metadata/policy in a thin session layer where possible | Repeated edges and duplicate root slots count separately; forwarded roots retarget and undo correctly; dormant allocated edges are distinguishable from query-reachable uses; rejected trials deliver no policy events. Random undo and slow root/edge recount agree. |
| **M2: persistent ground equality session** | Add a small session/ID worklist using `rewrite_arena`, existing plugins and the bridge. Import a multi-root batch once; retain the AST-facing `arena_rewriter` unchanged as the compatibility path | Native ground basic/BV rules reach the intended fixpoint, including descendant changes with unchanged immediate child IDs. Check equality proofs, shared roots, cancellation and nested rollback. Explicitly decline context-dependent/binder cases until their context service exists. |
| **M3: bounded candidate selection** | Add candidate descriptors, RAII trial scopes and whole-root structural cost recount. Supply separately named active reuse lookup only where needed; implement the Section 11 private-store policy as a second focused pilot | Rebuild/revalidate the winner and atomically commit it; failed candidates restore logical state, watches and queues. Two-user-to-one-user and root-removal wake-ups work. Check predicted gains against recounts and retain the documented possible +1-node select/store expansion. No collector, e-graph or beam search required. |
| **M4: first external consumer** | Integrate a separately selectable ground BV compression pilot at `max_bv_sharing.cpp`, comparing it with the existing pass and unchanged input | Preserve assertion dependencies/proofs and push/pop behavior; export only committed results. Measure rewrite overhead, actual circuit/gate counts, peak retained memory and downstream solving. A cost improvement alone is not evidence of faster solving. |
| **M5: extend only demonstrated mechanisms** | Choose the next measured need: active-signature maintenance/dry-run caching; phase-boundary rebuild/history release; or one new consumer from Section 14 | Each has its own gate. Collection requires history/handle safety; solve-eqs/ITE require goal transactions and model reconstruction; binder work requires Section 12.2's scoped transform; projection requires its semantic contract. No blanket migration of solver subsystems. |

For implemented changes, extend `src\test\rewrite_arena.cpp` and
`src\test\arena_rewriter.cpp` rather than introduce a parallel test framework.
Add complete logical-state comparison around rejected trials (excluding
monotonic diagnostic counters and semantically transparent lazy caches), slow
reference checks for derived indexes/counts, and fault injection for partial
updates. SeaHorn's index-walk cross-check and per-maintenance-site mutation hooks
are especially useful models for detecting a missing undo/invalidation site.
Build and run the affected tests plus the repository's SMT/Python/help smoke
checks when code changes; this comparison itself changes documentation only.

**Defer** allocator replacement, moving compaction, mandatory eager hash-consing,
full equality saturation, parallel mutation and history-free defaults. None is
a prerequisite for the first query-wide, DAG-aware optimization experiment.

## 16. Implemented ground-session and compression pilot

The first implementation follows M0-M4 with two deliberate simplifications:
root-reachable counts are derived and cached, not maintained by a new per-node
fanout column; and the ground scheduler conservatively rescans reachable nodes
after committed changes instead of exposing fine-grained watch queues. This
provides fanout-only wake-ups without publishing speculative events. It is a
correctness-first baseline, not the final incremental scheduler.

### 16.1 Storage, diagnostics and session API

`rewrite_arena` now provides journaled `add_root`/`remove_root`, resolving `root`
and immutable-handle `root_origin` access, and a nonallocating `uses` occurrence
range. Duplicate root slots and repeated argument occurrences count separately.
Root slots resolve directed replacements without rescanning/patching every slot;
undoing those links restores roots too. Removed slots remain holes until their
creation is rolled back. `query_nodes` and `query_uses` count only root-reachable
parents and root slots, not dormant retained nodes. Counts and dense-list
membership are maintained incrementally: root changes and replacement transfer
incoming counts, and only zero/nonzero reachability transitions propagate to
outgoing edges. Dedicated query undo records restore counts, membership and
swap-removal positions without rebuilding the query. Graph-state undo records
remain separate from query deltas. Read-only queries append no undo records;
unreachable speculative construction and its rollback perform no query-cache
work. Root removal/replacement check cancellation during propagation and undo
partial updates atomically. Inverse list growth reuses retained capacity.

Optional non-owning `rewrite_arena::statistics` counters cover construction,
sharing hits, replacements, edge patches, representative hops, comparison pairs,
import/export visits, snapshot materializations, query-delta visits and newly
indexed signature rows. Counters
are cumulative across rejected trials. `num_undo_bytes` and `num_history_bytes`
report used journal/version payload bytes, **not** total allocator capacity,
snapshot AST memory or process peak memory. Bridge walks and comparison walks
now check the manager's resource limit.

`rewrite_session.h/.cpp` adds a separate multi-root ground, quantifier-free
driver. It shares the existing certified-first/native dispatch through a private
entry point without changing the public AST-facing rewriter contract. It imports
inputs at registration, performs ID-based reductions between exports, and uses
exception-safe transactions for individual candidates and whole calls. A failed
or canceled call rolls back its graph changes, including earlier commits within
that call. Push/pop and root removal are supported. Re-imports may reuse already
rewritten terms; session input pins preserve the caller's original expression,
and proof extraction composes a trusted `arena.import` equality when rebasing
such an input is necessary. Like native rule labels, this is not a new formally
certified schema.

```cpp
arena::rewrite_session session(m, params);
unsigned root = session.add_root(input);
session.push();
session.rewrite();                  // native ground normalization
expr_ref output = session.export_root(root);
proof_ref equality = session.proof(root); // requires proofs enabled
session.pop();                     // published output/proof remain valid
```

`arena_max_steps` defaults to 10000 committed steps/groups per call; exhaustion
throws and restores the call's starting state. Resource-limit cancellation has
the same rollback behavior. Binder/open-term input is explicitly rejected, not
silently treated as context-independent.

### 16.2 Private-store policy and bounded BV alternatives

With `arena_private_store=true`, native unknown-index select/store expansion is
deferred to the session. The session expands a one-dimensional read only when
its store has exactly one root-reachable argument use and no retained root use.
Same-index/provably different-index simplification remains available normally.
Full rescans reconsider reads when another user simplifies away or a root is
removed. This implements the policy in Section 11 without requiring collection
or confusing dormant allocated edges with live query uses. The rewrite can add
one operator node; subsequent arithmetic equality normalization can add more.
The AST facade alone cannot implement this global policy.

`compress_bv()` is a separate phase: it does not run native flattening afterward.
It enumerates operand pairs in BV sums/products, trials factoring a pair jointly
across matching reachable n-ary users, and scores the complete structural DAG.
The score is lexicographic: width-weighted adder/multiplier proxy, structural
nodes, then edges. Width products/sums saturate rather than wrap on overflow.
Exact declaration/child structural keys merge duplicate IDs for costing only;
neither construction-identity interning nor arena representatives are changed
by that recount. Only strictly improving candidates are accepted, after replay
and revalidation. `arena_max_trials` defaults to 128 total probes per compression
call; reaching that bound retains the best evaluated candidate, including one
found at the boundary. Zero trials leaves the graph unchanged.

`max-bv-sharing` opts into this ground, goal-wide compression with parameter
`arena=true`; its default remains the existing implementation. It batches
eligible assertions, stages all exports/proofs before publishing updates,
preserves each assertion's dependencies and introduces no fresh symbols or
model-trail changes. Unsupported quantified/open assertions remain unchanged.
The phase supports native equality proofs when selected. Existing local and
AST-facing rewrite behavior is otherwise unchanged.

For example, the Python solver preprocessor is selected explicitly:

```python
compression = Simplifier("max-bv-sharing").using_params(arena=True)
solver = compression.add(Solver())
```

### 16.3 Validation and measured limitations

The native arena tests cover full-width comparison-key collisions, deep shared
DAGs, query/dormant uses, duplicate roots, root removal/undo, persistent multi-root
rewrites, re-import proofs, step exhaustion, cancellation during speculative
replacement, trial-boundary replay, private-store eligibility and sibling-user
wake-ups, compression fixpoints and goal dependency/proof preservation. Both
initial proof modes are exercised. Checked proof leaves are discharged by the
existing test solver/oracle; this does not extend the F* certified rule set.
The production solver/library/Python targets build successfully; native arena
tests, basic SMT/model and CLI-help checks, and Python compression with
sat/unsat/push/pop and proof extraction pass.

Release ARM64 microcases on this checkout produce these structural observations:

| Case | Observed result |
|---|---|
| Two separately built 128-level shared DAGs, raw vs shared construction | 257 vs 129 reachable IDs; proof-disabled construction allocates zero term ASTs in both modes. Used undo payload: 164320 vs 82320 bytes; version payload: 18496 vs 9280 bytes. These are small synthetic inputs, not peak-memory measurements. |
| Two 8-bit three-operand sums with common non-prefix operands | BV proxy 32 to 24, structural nodes 8 to 9, bit-blasted basic-Boolean operator DAG 290 to 222. |
| The same common operands already form the input sums' prefix | The same proxy decrease, but bit-blasted Boolean operators remain 222: the existing blaster already shares that prefix. |

The tests also emit fresh construction/import/export and solver timings. Single
sub-millisecond microcase timings are noisy and do not establish throughput or
solver speedups. Boolean operator DAG counts are not SAT clause counts. The
prefix result shows why a proxy improvement is insufficient to enable this
policy by default.

**Next measured step (M5):** refine/differentially validate the circuit-cost
model, especially existing prefix sharing, before broadening rule coverage.
Then profile full-query rescans and cache rebuilds on realistic inputs before
choosing fine-grained dependency events, active-signature maintenance or inverse
coalescing. A phase-boundary rebuild/history-release API, collector, public
watch interface, public general-purpose binder service and non-equational goal transformations remain
future work. The initial pilot deliberately does not claim their completion.

[sea-arena-header]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh
[sea-arena-reasons]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L59-L156
[sea-arena-query]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L274-L416
[sea-arena-mutation]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L421-L562
[sea-arena-speculation]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L564-L595
[sea-arena-events]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L601-L629
[sea-arena-checks]: https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L631-L676

**The organizing principle:** `ast_manager` owns persistent solver terms; arity-specialized arena tables own transient rewrite work; rules propose transformations; one journaled update layer maintains graph invariants; undo restores operational state; justifications preserve immutable meaning. That gives an incremental route to the reference's DAG-oriented design without replacing Z3's AST infrastructure wholesale.
