# Arena-based rewriter infrastructure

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
    revision
    first_use
    completion_context
    proof_journal_index
    complete

Variable[row]:
    CommonState
    sort*
    de_Bruijn_index

Quantifier[row]:
    CommonState
    quantifier* -> pinned binder metadata template
    body (one inline ArgumentSlot)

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

Rows are not moved or reused while undo records or use handles can reference them. An arity-changing transformation constructs a replacement node in the appropriate table rather than resizing the original row. This keeps owner recovery and rollback simple. A quantifier has exactly one inline argument, its body. Patterns, no-patterns and other annotations remain metadata in the pinned quantifier template, not additional argument slots; any future annotation rewriting is handled separately.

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
(node_id, revision) -> expr_ref  export memo, if exporting during a session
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
the corresponding raw constructor. `rewrite_builder::mk_shared` provides the
family/operator form without changing the existing builder defaults. Lookup
does not follow the root of either a supplied child or the returned duplicate.
All retained nodes are eligible, including nodes with rewrite successors. The
earliest matching row is returned unchanged. Hash-consing subterms during their
own construction provides recursive sharing; lookup does not traverse them.
Variables include index and sort. Binder comparison preserves kind, declaration
names/sorts, weight, qid/skid, patterns and no-patterns; its original template
body is deliberately replaced in the key by the supplied body handle. Hash collisions always
receive exact key comparison, with no alpha-equivalence or AC normalization.

Each argument retains its immutable construction ID separately from its mutable
active rewrite target. The hash-table key uses the former. Existing rewriting
and use-list maintenance still resolve and retarget active edges, but never
change a construction key. For example, after `x -> y` and `f(x) -> z`, a shared
construction of `f(x)` returns the original `f(x)` handle, not `z`; construction
of `f(y)` uses a different key. Following the returned handle through `find` is
an explicit rewriting operation, separate from hash-consing.

The table is built lazily from retained construction identities on the first
lookup. Once active, successful allocations insert their keys incrementally;
rewriting does not invalidate it. Rollback discards the derived table before
undoing graph changes or releasing pinned payloads; the next lookup rebuilds
from retained rows. Thus a table first built inside a trial cannot expose stale
handles after rollback or index reuse. Its buckets are not semantic state and
need no inverse log. Immutable argument IDs share the existing allocation and
slot undo records. Graph, proof and completion changes retain their journal.

A duplicate hit allocates no node and adds no rewrite, proof or completion
record. There is no `hashcons(root)` pass and no structural merging through
`replace`. Hash-consing does not turn rewrite equality into structural identity.
Benchmark before enabling shared construction by default or claiming a speedup.

Use **directed representative links** for replacement caching, without full congruence closure or equality saturation. Initially `representative[A] = A`; replacing A by B sets `representative[find(A)] = find(B)`. Later replacing B by C makes `find(A)` resolve to C too. Worklists and argument queries resolve obsolete handles through `find`.

This is union-find-like, but representative selection follows the chosen rewrite, not union-by-rank. A balanced union-find would require a separate preferred-term field per class. Initially `find` performs no path compression and appends no undo records; if compression is added, every changed link must be journaled. Proof reasons remain separate from representative links.

### Replacement caching versus completion caching

A representative names the current replacement; it does not say the term is fully simplified. Keep a separate completion stamp on the representative:

```text
(content revision, context identity, rule/configuration epoch,
 revisit coverage) -> completed
```

Reuse completion only when the stamp matches. Replacing a representative forwards old handles to the next result. Changing an argument invalidates completion on the node and its ancestors through use lists, even when an ancestor's immediate argument ID has not changed. Invalidate first, then let the driver process dirty terms bottom-up with the permitted revisit coverage. Context-dependent replacements require context-specific nodes/arenas or cache entries; global representative links are only for equivalences valid throughout their arena context.

Completion changes, ancestor invalidation, representative links and revisions are all undoable. Clients must discard references to abandoned nodes and clear or undo any cache entries holding them before indices are reused. The initial core uses exact context/epoch/coverage matching rather than inferring that one bounded completion subsumes another. The driver is responsible for marking a node complete only after the requested work is finished.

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

Replacement must restore both sides' use-list heads, every touched slot/link, affected parent signatures and metadata, roots, revisions, dependencies, and pending work. Restoring only argument targets is not sufficient. Record before mutation, reserve journal capacity before each change, and roll back a failed operation to its entry checkpoint. Inverse replay must not allocate, invoke rewrite rules, or append further undo records.

Scratch state may be discarded instead of restored only if it is inaccessible afterward and its discard is part of the operation contract. Reusable caches and marks must be restored or invalidated so rollback never exposes data computed for abandoned terms. Undo or invalidate abandoned cache entries before indices are reused after branching. Content revisions use separate non-reused session tokens.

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

Retargeting and its undo-log costs scale with the affected use slots, not with the whole formula. Completion invalidation additionally visits affected ancestors. List splicing can be constant-time, but retargeting, journaling and parent maintenance are not free. Each use handle identifies its owner through the corresponding arity-table row, without a per-slot owner field.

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

Journal definitions at node creation, direct replacements, and congruence changes to affected ancestors. Each record links to that node's preceding version. A replacement also links to the target's version at replacement time; a definition or congruence record retains the exact child-version indices. Congruence explanations therefore depend on the old/new child equalities they actually use, rather than a single global rewrite premise. Update ancestor snapshots bottom-up so shared parents see all updated child terms. Each row keeps only an operational index into the separate proof journal; it does not gain proof or snapshot pointers. The current implementation pins `expr*` snapshots and constructs them through `ast_manager`, even when native proof construction is disabled. This prioritizes a correct proof-history boundary over eliminating intermediate AST construction; an immutable arena-version representation can reduce that overhead later.

`extract_proof(node_id)` proves the node's term **at arena creation** equals the term of its current representative. Start from that node's definition and current representative version, then traverse only their equality explanations: local predecessor chains, representative links and child-version pairs required by congruence. There is no global journal scan. A replacement target's earlier history is excluded unless another dependency explicitly needs it. Compose steps with transitivity and lift the exact child equalities through applications using congruence, or through quantifiers/lambdas using binding and quantifier introduction. The traversal is iterative and memoizes version-pair goals. `explain(node_id)` returns an `svector<symbol>` containing only the distinct non-null rule labels in that dependency graph. Native proof construction requires a proof-enabled manager; rule extraction does not. Argument retargeting is private to replacement propagation, not a public mutation API. For an occurrence-specific rewrite, construct a modified parent and replace the old parent with it; shared child nodes remain unchanged and the parent rewrite participates in proof history.

The semantic journal has its own pinned snapshots and metadata, but its lengths, pins and row indices are restored by the arena's existing undo journal. Same-scope rollback, scope pop and failed-operation rollback all restore proof history atomically with graph state. A returned `proof_ref` owns an immutable published proof and remains valid after arena rollback. `num_proof_records()` and `get_proof_record(index)` expose read-only records; borrowed expressions and journal indices must not be retained across rollback of their records. The separate `rewrite_arena_proof_extractor` class supplies the implementation behind the arena convenience method.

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

`src\ast\arena\rewrite_arena.h` and `rewrite_arena.cpp` implement the storage and mutation layer as `arena::rewrite_arena`. Use `util/vector.h` containers and `scoped_ptr` ownership, not `std::vector` or `std::unique_ptr`. Seven typed page pools replace the generic node vector and separate argument tables. Each pool owns stable 256-row pages through `scoped_ptr_vector`. Fixed-arity rows store only the common operational state, declaration pointer and inline argument slots; variadic rows own separately allocated, fixed-size argument vectors through `scoped_ptr`.

The core supports applications with exact declaration identity, de Bruijn variables, and quantifiers with a single inline body argument and a pinned template for binder metadata and annotations. It provides directed representative lookup, owner-free use handles, private argument retargeting, sort/cycle validation, ancestor completion invalidation, context/epoch/coverage stamps, internal undo records, nested scopes and same-scope suffix rollback. Node IDs use 32-bit kind-tagged indices without generations; this initial implementation is single-threaded and does not use atomic increments. Representative lookup does not compress paths.

The arena exposes `push()`, `pop(num_scopes)` and `num_scopes()`, with an e-graph-style tagged update vector and scope limits, plus `mark()` and `rollback(checkpoint)` for suffix rollback within the checkpoint's scope. Constructors return `node_id`; mutations return `void`. Checkpoints and journal-prefix serials validate rollback boundaries; operation entry positions remain private. Read-only queries do not append journal entries. Inverse records capture common node state, argument slots, a kind's allocation limit, or proof-journal and snapshot-pin limits; immutable row payloads need no separate update records. Field-level coalescing remains a later optimization. Cycle checks and invalidation use one local `util/uint_set` bitmap per node kind, indexed by the row number. This avoids allocating bitmaps for gaps in the kind-tagged index space while using the repository's integer-set implementation.

`rewrite_arena_bridge.h/.cpp` provide iterative `import_expr(expr*)` and `export_expr(node_id)` conversions. Import memoizes and pins original ASTs, preserving DAG sharing and returning the current representative on repeated imports. Each memo entry corresponds to a newly allocated arena node; a private rollback notification discards removed-node entries and releases their pins immediately, including on exception rollback. An import is atomic with respect to the arena journal. Bridges borrow their arena and must be destroyed before it.

Export traverses current representatives bottom-up, using a call-local memo and AST pins. Unchanged terms regain their original AST identity through `ast_manager` canonicalization; changed applications and quantifier bodies are reconstructed through the manager. Quantifier annotations remain in their pinned templates. No persistent export cache survives a mutation or rollback, so revision-keyed export caching is deferred. Tests cover fixed and variadic arities, shared and deep DAGs, replacements, same-scope rollback, nested scopes, immediate index reuse, multiple bridges, and quantifier/lambda metadata.

The core now maintains an undoable immutable-snapshot proof journal, and `rewrite_arena_proof.h/.cpp` extract native Z3 equality proofs. Replacements accept optional symbol rule labels. Tests check deferred proof allocation, label retention with proofs disabled, null and numeric labels, node-local label deduplication, replacement chains, shared/deep contexts, quantified and lambda bodies, published-proof lifetime across rollback, and occurrence-specific parent replacements that leave shared children untouched. They run Z3's proof checker and discharge its trusted rewrite side conditions with the existing theory rewriter for the selected examples.

### Native rewrite implementation

The `arena` CMake component now also contains the following native implementations, all in `src\ast\arena`:

| Files | Responsibility |
|---|---|
| `rewrite_builder.h/.cpp` | Inspect node handles; compare arena terms iteratively; raw and optional shared typed application construction |
| `arena_rewriter.h/.cpp` | One AST worklist with scoped caches, a shared arena context and certified-first/native local dispatch |
| `array_rewriter.h/.cpp` | Native arena select/store, constant-array, map/set and selected array-equality rules |
| `quantifier_rewriter.h/.cpp` | Guarded arena-native terminal DER rules with iterative occurs checking |
| `rewriter_plugin.h` | Common theory-plugin interface: family ID, application reduction, optional equality reduction and parameter updates |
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

The driver owns one native and one certified family-indexed plugin registry, shared by traversal and smart construction. Basic, arithmetic and BV plugins are registered in both; arrays have a native plugin. Application reduction looks up the operator declaration's family ID and tries the certified reducer first. Certified success bypasses native reduction; failure rolls back that attempt's temporary work before trying the native fallback. Equality additionally tries the operand sort family's optional certified `reduce_eq` hook before the operator-family certified reducer, then the corresponding native hooks. An absent plugin leaves the application unchanged. New theories can be added through `register_plugin(plugin)` or `register_certified_plugin(plugin)` without editing dispatch: registration takes ownership even on failure, rejects duplicate or unknown families within that registry, supplies the accumulated parameters and invalidates the worklist cache. Parameter updates accumulate and are broadcast to both registries. Plugins construct candidates; only the adapter records temporary replacements for proof extraction.

There is one iterative enter/children/revisit worklist, with status-driven bounded or full revisits. `reduce` is its private one-step dispatcher, also used by smart construction. The old public `rewrite(node_id)`/`num_steps()` API, depth-indexed FIFO scheduler, depth/revision memo, completion-context identity and driver rule epoch have been removed. The arena core's independently usable completion and undo facilities remain. Every local reduction rolls its arena transaction back, on success as well as failure, after exporting the candidate and any requested proof. Thus AST calls do not retain forwarding, allocations or proof records in a borrowed arena. Tagged proof leaves retain operator/rule labels, and published proofs survive rollback. The AST worklist composes these proofs with congruence, binder and revisit proofs. `max_steps` bounds uncached application/binder entries, reported by `get_num_steps()`; traversal and construction also check the manager's resource limit. Parameter changes and successful registration clear the sole worklist cache.

`src\test\arena_rewriter.cpp` exercises native Boolean, arithmetic and BV normalization through the AST API, shared and deep DAGs, nested and depth-growing replacements, cache reuse and parameter invalidation, no-op allocation cleanup, cancellation/step-limit rollback, proof extraction and proof-checker side conditions. Test-only sequence plugins verify late registration through AST calls, certified-first/native fallback, equality hooks, cumulative parameters, cleanup without losing registrations and ownership on registration failure; the built-in array family follows the same duplicate-registration policy as other defaults. Small-width BV operations are exhaustively compared with the existing rewriter as a test oracle. Symbolic equalities are checked by the SMT solver; the mixed integer/BV conversion example and its proof leaves are validated over their complete small finite input domain.

This is a native rule implementation, not a claim of complete rule/parameter parity with the established theory rewriters. Unsupported native operators and patterns are retained unchanged; algebraic-number folding, ID-only binder/substitution traversal and additional legacy optimizations remain extensions. Existing `th_rewriter` call sites have not been switched to arenas. Optional construction-time hash-consing and the independent AST-facing interface are implemented below; a marshal-free shared AST/arena local kernel, dirty-work scheduling and reversible reset/history release remain separate work. Callers supplying their own replacements must ensure validity throughout their arena context. Tagged trusted rewrite leaves are not automatic semantic verification of arbitrary replacements or rule annotations.

### Certified rewrite pilot

Generated certified `reduce` functions run by default, before their native
counterparts. `Z3ArenaBasicRewriter.fst`, `Z3ArenaArithRewriter.fst` and
`Z3ArenaBvRewriter.fst` provide the theory modules. Each returns either failure
or a construction plan: select an existing node, or build an integer upper
bound. The C++ adapter interprets that plan without invoking a native reducer.
Unsupported patterns fall back to native rewriting and are not certified.
There is no opt-in candidate-checking switch.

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

`fstar\Z3ArenaPilot.fst` proves the executable checks' structural obligations
and the corresponding identities for arbitrary Boolean, integer and real
values, and bounded BV values. It uses no legacy `model_sound` assumption.
Each theory producer's return refinement establishes failure or a checked
construction plan; ghost realization describes the resulting term.
`Z3ArenaPilotTests.fst` checks producers and malformed pattern/certificate
controls. `fstar\tools\build_arena_pilot.py` strictly verifies all five modules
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
An epoch change invalidates completion, but cannot undo context-dependent
representative replacements already committed. Use a fresh context-specific
arena, rollback, or context-keyed functional results for a new substitution
environment; never apply a binder-local replacement to all uses globally.

**Implemented independent AST facade:** `arena_rewriter(ast_manager&, params)`
and the complete AST-facing `th_rewriter` method surface are available in
`src\ast\arena\arena_rewriter.h/.cpp`. There is no production include,
allocation or call to `th_rewriter`. The first traversal lazily creates an
explicit iterative worklist owned by `arena_rewriter`, not `rewriter_tpl` or
the legacy theory dispatcher. Frames retain source terms, binder depth, revisit
budget, child-stack position and prefix proofs. Cache keys include source,
binder depth and revisit budget, so a bounded result cannot satisfy a full
request or leak binding-sensitive results across scopes. The worklist handles
substitution proofs and used dependencies, de Bruijn capture avoidance,
annotation traversal, resource checks and bounded/unbounded revisits.

Each local application reduction imports the supplied argument cones into a
single shared arena, tries the certified-first/native Basic/Arithmetic/BV/Array
dispatcher once, exports its candidate and extracts the labeled proof when
requested. The local transaction always rolls back, including successful calls;
published ASTs/proofs retain their own references. No binder-local or
substitution-dependent forwarding survives in the scratch arena. Unchanged
candidates report failure, preventing infinite full-revisit cycles. `mk_app`
uses exactly this one dispatch, without argument traversal or substitution;
`operator()` supplies the independent worklist. Zero-argument Boolean smart
constructors retain their identities without violating the raw arena allocator's
positive-arity associative invariant.

Array applications/equalities use `arena::array_rewriter` over stored arena
nodes, not the AST array reducer. The AST binder boundary handles constant
lambdas and eta-reduction using declaration utilities and variable shifting.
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
the sole worklist. Settings, substitutions and parameter updates invalidate its
cache. `reset` clears caches and the installed substitution, preserving used
dependencies until explicitly reset. `cleanup` additionally clears used
dependencies and restores setter defaults, but retains registered plugins and
accumulated parameters. Neither operation erases caller-owned arena history.
The adapter rolls back every local transaction to prevent binder-local or
substitution-dependent replacements from leaking into shared native nodes.

The AST API now owns its context-sensitive traversal and executes arena rules.
It still shares variable-shifting, unused-variable elimination and annotation
replacement utilities, so the CMake dependency on the `rewriter` component
remains; this is not complete independence from every AST utility. There is no
second ID-only driver or general ID-based binder-local substitution engine.
The next performance stage is a marshal-free shared local
kernel below, followed by fully ID-based context-sensitive traversal. Current
per-dispatch cone import/export can repeat work on deep DAGs; this is a
correctness-first migration, not a speedup claim.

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
enough: the arena currently lists argument occurrences but has no root-slot
ownership or fanout column (`rewrite_arena.h`). Register every live session
root/retained client handle that affects liveness, or define a strictly
root-scoped reachable-graph objective. Do not confuse manager reference counts,
proof-history pins or allocated rows with uses in the optimized query.

The core also has no `collect`/kill API: forwarded rows and obsolete history
remain allocated. MFFC gain can predict *output* savings without immediately
freeing those rows. It does not predict peak arena memory. Moreover, allocation
and ancestor updates currently materialize and pin immutable AST snapshots even
with proofs disabled (`rewrite_arena.cpp:436-470,499-574`). Rollback restores
arena state, but trial AST allocations still go through the manager. Replace
these snapshots with immutable arena versions, or defer materialization, before
claiming the report's no-global-AST speculative path. Roll back candidate
proof records, completion stamps, indexes and policy state as well as nodes;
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
   without following its root. Allocation inserts incrementally after activation.
3. Keep hash-consing separate from replacement, completion and proof history.
   A hit returns an existing handle without adding a rule or merging nodes.
   Share children explicitly at construction if recursive sharing is desired.
   Rollback restores graph state and invalidates the derived table before
   releasing nodes, keys or metadata.
4. Build the index lazily, or make its lookup mode explicit, so a sharing-preserving
   import need not pay for an index it never queries. Preserve rollback correctness
   when the index is first built inside a trial. Rebuild only after invalidation,
   and retain exact ordered-key comparison even when hashes collide.

Do not turn replacement into an implicit cascade of merges. Costing must account
consistently for separately allocated duplicates rather than treating
hash-consing as a rewrite. Maintain root liveness separately from the index.

Compatibility contracts, optional construction-time hash-consing and independent
arena-backed AST reduction are implemented. The
remaining order is: marshal-free shared local rule kernel; fully ID-based
context-sensitive substitution and general DER; root-aware recount/costing and candidate
transactions; then groups, lookahead and phase-specific policies. Tests cover duplicate creation,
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
| Highest | `rewrite_arena.cpp`, `allocate`, `materialize`, `record`, `record_ancestors` | Every constructed node gets an AST snapshot, and each changed ancestor gets another, even with proofs disabled. This retains manager allocation/hash-consing/reference counting on the hot path. Introduce immutable arena versions and materialize only at publication/proof boundaries; retain exact proof meaning and rollback. |
| Highest | `arena_rewriter.cpp`, `reduce_app`; `rewrite_arena_bridge.cpp`, import/export | Each local application dispatch imports its argument cones, exports the candidate and rolls back. The sole AST worklist avoids duplicate scheduling, but deep cones can still be repeatedly marshaled and snapshotted. Introduce a shared representation/kernel or persistent context-safe arena views before claiming arena-only traversal costs. |
| High | `rewrite_arena.cpp`, `replace`, `affected`, `invalidate`, `record_ancestors` | Core replacement walks ancestors for discovery, invalidation and proof snapshots. Changed wide ancestors require scanning their arguments. Reuse one affected closure and maintain dependency order. The AST adapter uses temporary replacements for proofs, not a persistent whole-query replacement scheduler. |
| High | `rewrite_builder.cpp`, `equal`, `compare`; raw `mk_app` | Default native builders still allocate structurally identical candidates and compare them with an explicit term walk before rolling back no-ops. Optional construction-time hash-consing is now available; benchmark before enabling it by default, and retain structural equality as a fallback. |
| High | `basic_rewriter.cpp`, `junction`; `bv_rewriter.cpp`, `bitwise`, `polynomial`; `arith_rewriter.cpp`, `collect` | Duplicate/complement checks and monomial merging scan accumulated results, invoking structural comparisons. Wide junctions and sums can require quadratic comparisons. Bucket by exact structural term/factor keys, verify collisions, and preserve multiplicities and output ordering. |
| Medium | `rewrite_arena.cpp`, `link`, `unlink`, `retarget`, `save_node`, `save_slot`, `record` | An edge move records several full slot/node inverses; a slot can be saved repeatedly within one operation. Full-state tagged union records also make small updates pay for the largest inverse payload. Measure undo bytes, then coalesce first writes within a well-defined operation boundary or specialize inverse payloads. |
| Medium | `certified_rewrite_builder.cpp`, `describe`, `input`, `input_eq`; certified plugin adapters | Each attempt builds a multi-node request, classifies sorts/operators/numerals and reads parameters, including fields irrelevant to many rule cases. Equality dispatch may build several requests before native fallback. Add cheap operator/coverage filters and operation-specific views; keep classification faithful and rollback-safe. |
| Medium | `rewrite_arena_bridge.cpp`, import/export; `rewrite_builder.cpp`, `args`, `mk`; variadic rows | Repeated temporary argument/domain vectors, manager declaration lookup, per-variadic-node allocation and call-local export memoization add allocation/probing overhead. Use stack/small-buffer views where appropriate and consider revision-safe export reuse; measure before changing stable storage. |

### 10.1 Amplification and qualifications

**One worklist does not eliminate boundary amplification.** The AST cache skips
matching source/scope/revisit requests, but each uncached local dispatch imports
its argument cones into a transaction that is then discarded. Deep contexts can
therefore be re-imported at successive parents. The former depth/FIFO scheduler
and its stale revision-tagged entries no longer exist. Independently, core
`replace` still invalidates affected ancestors and `record_ancestors` scans child
slots for proof dependency readiness. A future persistent arena driver would
need incremental dirty scheduling; simply dropping an ancestor whose immediate
child ID stayed unchanged would miss descendant changes.

**Term comparison can unfold sharing.** `equal` has a call-local visited-pair
map, but `compare` has none. Comparing two different-ID, structurally equal
graphs `x[k+1]=f(x[k],x[k])` and `y[k+1]=f(y[k],y[k])` can unfold exponentially
many paths in `compare`, despite each DAG having only linear size. Sorting can
multiply that cost. Cache comparisons by full node-pair and revisions or use
structural keys with exact collision fallback. Before reusing `equal`'s memo
logic, correct its pair encoding: `(uint64_t(x.index) << 24) | y.index` overlaps
the two 32-bit IDs and is not an injective pair key; use a full 32/32 packing.
This is a correctness prerequisite, not a performance-only shortcut.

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
disabled (snapshots still exist in both). Use fresh equivalent inputs for
first-run measurements and report completed-cache hits separately.

Use bounded families for deep leaf rewrites, wide shared junctions/sums,
duplicate shared DAG comparisons, long representative chains, variadic nodes
and nested read-over-write queries. Include realistic mixed-theory formulas;
compare output terms/edges and solver cost as well as rewrite time. Vary size
to distinguish linear, quadratic and sharing-unfolding behavior. Use the
current native suite's equivalence/proof/rollback controls while changing one
mechanism at a time. Do not increase semantic coverage or change scheduling
policy during representation-only comparisons.

Recommended sequence: fix the pair-key correctness issue and establish
counters; avoid unchanged candidate allocation and add structural reuse;
remove eager snapshot materialization through immutable arena versions; unify
ancestor propagation and dirty scheduling; replace quadratic rule scans;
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
without changing the first read's arguments. Core `replace` invalidates
ancestors of the removed read, not the surviving sibling read.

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
Cache invalidation follows parameter, setter, substitution, reset and failure
boundaries. Binding-only calls use a fresh cache environment and return no proof,
even with a proof-enabled manager.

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
the AST binder boundary, not in the ID-only driver. Native arrays and quantifier
rules use tagged rewrite proofs with checked test side conditions; they are
**not** covered by the existing F* Basic/Arithmetic/BV certificates.

### 12.2 Removing DER without globally rewriting bound variables

`quantifier_rewriter.h/.cpp` supplies the first arena-native DER stage. For
pattern-free quantifiers it recognizes terminal bound Boolean literals,
Boolean equalities/disequalities, existential `x=t` and universal `x!=t`.
The defining term must not contain `x`; an iterative ID-based occurs check
declines nested binders conservatively. Sorts remain nonempty as in SMT-LIB.
Universal positive equalities over arbitrary sorts are not reduced to false:
singleton domains make that unsound. `enable_der=false` disables these rules.
The AST facade applies them in its rollback-isolated scratch arena, and the
ID-only driver can apply the same rules. No call to `der.h` remains.

General guarded DER is the next stage, with these implementation boundaries:

1. Normalize the Boolean skeleton into existential conjunctions or universal
   disjunctions. Extract oriented bound-variable definitions with the correct
   polarity, preserving all non-definition literals. Record a functional
   substitution plan and its dependency graph; never forward a bound-variable
   node globally with `replace`.
2. Introduce a reusable arena binder-transform service. Key its memo by node,
   binder depth/cutoff and substitution-plan identity. Perform depth-aware occurs
   checks and topologically order acyclic definitions; reject cycles and keep
   nested quantifiers opaque until this scoped transform is available. The
   same service should support lambda beta-reduction and native unused-variable
   elimination instead of duplicating index-shifting logic.
3. Apply definitions simultaneously to the retained body and annotations,
   shifting non-ground replacement values when crossing binders. Remove solved
   declarations and reindex remaining variables, names, sorts, patterns and
   no-patterns together. Preserve qid/skid/weight and decline transformations
   whose annotations cannot yet be updated safely.
4. Execute the plan in a checkpointed arena transaction. Compose substitution,
   binder-congruence and DER/elimination justifications; commit only a completed
   result. Cancellation, malformed plans or sort/occurs failures restore the
   checkpoint and invalidate context-local caches. Prove any new certified
   schema separately rather than treating a trusted DER tag as certification.
5. Test dependent definitions, cycles, nested binders, mixed sorts, annotation
   references, capture avoidance, open terms, both proof modes and nested undo.
   Compare semantic results with the existing DER engine as a test-only oracle;
   do not restore a runtime fallback for unsupported cases.

This removes the requested direct dependencies now while making the remaining
substitution work explicit. Shared AST shifting/unused-variable utilities are
still dependencies until the scoped arena binder-transform service replaces
them; no claim of complete legacy quantifier normalization is made.

**The organizing principle:** `ast_manager` owns persistent solver terms; arity-specialized arena tables own transient rewrite work; rules propose transformations; one journaled update layer maintains graph invariants; undo restores operational state; justifications preserve immutable meaning. That gives an incremental route to the reference's DAG-oriented design without replacing Z3's AST infrastructure wholesale.
