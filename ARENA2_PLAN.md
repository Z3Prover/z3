# ARENA2: a column-store arena over hash-consed expressions

Status: plan only (2026-12-26). No arena2 code exists yet. This file
describes the representation, the porting steps and the tests that decide
whether arena2 replaces the current arena.

## 1. Goal

The current arena (`src/ast/arena`) stores every term as a row in its own
table, separate from the `ast_manager`. Each row has its own child slots,
use-list links, signature index and proof versions. Moving a formula
between the solver and the arena means copying it in (import) and building
it back as an AST (export).

arena2 keeps the arena's interface (handles, use lists, `replace`, rollback,
proofs) but stores terms as ordinary hash-consed `expr`s. It has two main
columns, both indexed by `expr::get_id()`:

```cpp
expr_ref_vector m_exprs;     // m_exprs.get(e->get_id()) == e for every inserted e
svector<link>   m_parents;   // use list of each inserted expression
```

- **Downward links are the expressions' own arguments.** `to_app(e)->get_arg(i)`
  is child i. Children never change, so the table has no child slots, no
  `set_child`, and no separate copy of a term's original children.
- **Upward links are the use lists in `m_parents`.** They are the only
  structure arena2 adds on top of the `ast_manager`.
- **Hash-consing is the `ast_manager`'s.** arena2 has no signature index, no
  "superseded" entries and no `prefer_signature`.

`arena2_table.h` wraps the two columns: insertion, iteration over parents and
LIFO rollback. `rewrite_arena2.h/.cpp` adds the columns for replacement,
query counts and proofs (the job of `rewrite_row_ext` and
`rewrite_arena::imp` today). The other arena files are ported to arena2 names
(section 6).

## 2. What changes, compared with `arena_table`

| Aspect | `arena_table` today | arena2 |
|---|---|---|
| Node storage | per-arity paged rows (`arena_table.h` L109-150) | the `expr` itself, pinned in `m_exprs` |
| Handle | `node_id` with a 3-bit kind tag and a 29-bit row | `node_id` wrapping `expr::get_id()`, no kind tag |
| Children | `argument` slots holding the current child, the construction-time child and prev/next links (L97-103) | `app::get_arg(i)`, immutable |
| Hash-consing | lazily built open-addressing signature index (L196-330) | `ast_manager` |
| Redirecting an edge | `set_child` moves a slot to another child's use list (L601) | not possible; `replace` sets a root and readers apply `find` |
| Use lists | doubly linked through argument slots | singly linked cells, appended and rolled back LIFO |
| Flags | per-row `depth`, `is_ground`, `has_binders` | `app::get_depth()`, `is_ground()`, `has_quantifiers()` (`ast.h` L790-792) |
| Binders | `quantifier_row` with arena-local derived declarations | real `quantifier` expressions built with the `ast_manager` |
| Import | copy every subterm into rows | insert the `expr`s and add use cells; no new ASTs |
| Export of an unchanged term | rebuild an AST from the row | the stored `expr` |
| Proof terms | versions materialized from rows on demand | the stored `expr`s |
| Rollback | shrink the row tables | pop use cells; drop references in `m_exprs` |

Expression IDs come from the manager's expression ID generator. Sorts and
declarations use a separate generator (`ast.cpp` L1477-1479), so the columns
are dense in the manager's expression count, not in all ASTs.

## 3. `arena2_table.h`

### 3.1 Data

```cpp
namespace arena2 {

struct node_id {                 // an inserted expression
    static constexpr unsigned null_index = UINT32_MAX;
    unsigned id = null_index;    // expr::get_id()
    bool valid() const { return id != null_index; }
    bool operator==(node_id const&) const = default;
};

class arena2_table {
    struct use {                 // per argument occurrence
        unsigned parent;         // expr id of the parent
        unsigned arg;            // argument position in the parent
        unsigned next;           // next older cell of the same child, or null
    };
    ast_manager&    m;
    expr_ref_vector m_exprs;     // indexed by expr id; null if not inserted
    unsigned_vector m_parents;   // indexed by expr id: newest use cell, or null
    svector<use>    m_uses;      // cell pool, in insertion order
    unsigned_vector m_inserted;  // expr ids in insertion order, for rollback
    ...
};

}
```

The two per-expression columns are `m_exprs` and `m_parents`. The cell pool
`m_uses` belongs to the use-list implementation, because one expression can
be used by many parents.

### 3.2 Invariants

1. `m_exprs.get(i)` is null, or it is the expression with ID `i`. Inserted
   expressions stay pinned (reference count above zero), so the manager
   cannot recycle their IDs while they are in the table.
2. Insertion is bottom-up. Every argument of an inserted application, and
   the body, patterns and no-patterns of an inserted quantifier, are inserted
   first.
3. For each inserted `p` and argument position `i`, exactly one cell
   `{p, i, ...}` is on the use list of `p`'s argument `i`. `m_parents[c]` is the
   head of `c`'s list, or null. The list length is not cached (16.4 F9, N1).
4. Cells and insertions are removed in reverse insertion order. The cells of
   the newest parent are the first cells of their children's lists, so
   removing them only resets list heads: no list needs a middle unlink.

### 3.3 Operations

| Operation | Behavior | Cost |
|---|---|---|
| `insert(expr* e)` | iteratively inserts uninserted subterms, then pins and adds cells | O(new nodes + their arity) |
| `contains(expr* e)`, `contains(node_id)` | null check on `m_exprs` | O(1) |
| `get(node_id)` | `m_exprs.get(id)` | O(1) |
| `parents(node_id)` | iterator over cells, yielding `{parent, arg}`; no allocation | O(occurrences) |
| `num_uses(node_id)`, `has_ge_uses(n, k)` | walk the list, or stop after k cells | O(uses) or O(k) |
| `mark()` / `rollback(mark)` | sizes of `m_uses` and `m_inserted`; pops newest first, resets heads, nulls slots | O(undone work) |
| `reserve(max_id)` | grows the columns before bulk import | amortized |

`parents` returns occurrences, matching `arena_table::parents` (L589), so
`f(x, x)` lists `f` twice. Callers that want distinct parents deduplicate.

Columns grow to the largest inserted ID. If a long-lived manager has many
dead or unrelated IDs, the columns are sparse. Section 8 measures this; the
fallback is paging the columns the way `paged_log` does.

## 4. `rewrite_arena2.h/.cpp`

This replaces `rewrite_arena` and keeps its public API wherever the
semantics allow (section 5). Each per-node column is an `svector` indexed by
expression ID, laid out struct-of-arrays so a pass touches only the columns
it reads:

| Column | Replaces | Content |
|---|---|---|
| `m_root` | `rewrite_row_ext::root` | null (unprocessed), self, or the replacement or rewrite result |
| `m_class_next` | edge redirection in `replace_core` | circular list of the expressions merged into a representative |
| `m_flags` | `dirty`, `recorded` | bit flags |
| `m_query_count`, `m_query_index` | same fields | live uses from roots and reachable parents |
| `m_root_slots` | same field | root slots that resolve to this representative |
| `m_proof_index`, `m_rewrite_proof` | same fields | indices into the proof records |
| `m_current` | `version_term` cache | ID of the current term built from `find` of the children; invalidated upward on `replace` |

Every column write goes through one journal (`update_record`, as today), so
`mark`/`rollback`/`push`/`pop` keep their meaning.

### 4.1 `replace` without moving edges

Today `replace_core` (`rewrite_arena.cpp` L1065-1095) moves every edge into
`from` onto `to` and sets `root(from) = to`. Afterwards `arg(p, i)` returns
`to` and `parents(to)` lists `p`.

arena2 cannot move edges, so it gives the same answers another way:

1. `m_root[from] = to`, and `from`'s class list is spliced into `to`'s. Both
   are O(1) and undone by swapping the two `next` links back.
2. `arg(p, i)` returns `find(get_arg(p, i))`.
3. `parents(n)` walks the class of `find(n)` and each member's use cells,
   skipping parents that are themselves replaced. That is the same set as
   today: the redirected edges become the cells of the class members.
4. Query counts and root slots move from `from` to `to` exactly as today.
5. `m_current` is invalidated for the ancestors of `from`, the same
   traversal as today's `invalidate_ancestors`.

`find` must stay nearly O(1), because the rewriters call `arg`/`get_decl`
on every visit. On `replace`, arena2 sets every member of `from`'s class to
point directly at `to`, so `find` takes at most one hop. The journal records
each update. Today's edge redirection already costs O(parents), so this is
the same order of work. Long merge chains could make it quadratic. Section 8
measures this with `representative_hops` and a new counter for class
updates; path compression with journaled writes is the fallback.

The occurs condition is unchanged: `to` must not contain `from`. Checking it
moves into the candidate-graph design in SOLVE_EQS_DESIGN.md.

### 4.2 Recorded rewrites

`record_rewrite` sets `m_root` only and does not redirect edges, as it does
today. Parents are rewritten by congruence, and the result's subterms are
real expressions.

### 4.3 Proofs

Every term version is an `expr` the table holds, so proof records store
expression IDs:

```cpp
struct proof_record {
    enum class kind { definition, replacement, congruence } tag;
    unsigned before, after;        // expr ids, both pinned by m_exprs
    symbol rule;
    unsigned previous, child_begin, child_count, assertion;
};
```

- `extract_proof` builds `mk_rewrite`, `mk_congruence` and `mk_transitivity`
  directly over these expressions. No version materialization is needed, so
  `version_term`, `proof_child` and `proof_decl` become accessors on the
  stored expressions.
- The admission log reads the same records. Its event format is unchanged
  except that node handles are expression IDs.
- Certified producers keep their F* ABI. Their packets are filled through
  builder accessors (declaration, children, sorts, numerals), and arena2
  provides the same accessors. Generated C and
  `Z3_Arena_Protocol.json` must stay byte-identical (section 7.4).

### 4.4 Construction and hash-consing

| Today | arena2 |
|---|---|
| `mk_app` (always a new row) | `m.mk_app(...)`, then `insert`. An existing expression is returned. |
| `mk_shared_app` | identical to `mk_app` |
| `mk_current_app` | `mk_app`. A replaced result resolves through `find`. |
| `find_app` (lookup without building) | "is `f(args)` already inserted". Needs a manager lookup that does not allocate (see 6.3, step D4). |
| `mk_quantifier`, `rebuild_quantifier` | `m.mk_quantifier` / `m.update_quantifier` with the retained declarations; arena-local binder metadata goes away |
| `mk_var` | `m.mk_var` |
| `eliminate` | as today; replacement in a proof-disabled arena |

**Main semantic risk.** Today `mk_app` can create a fresh row with the same
signature as a replaced row: `mk_current_app` and `prefer_signature` exist
for this. arena2 cannot: `f(a)` is one expression, and if it was replaced,
`find(f(a))` is its replacement.

That is sound, because the replacement is equal to `f(a)`. It changes which
handle callers receive, though. Code that builds a term identical to a
replaced node and expects an unreplaced handle must change. Example:
solve-eqs exporting the left-hand side `x` of a definition after
`replace(x, t)` must read `get(x)`, not `find(x)`. Port step D3 lists every
caller.

## 5. API mapping

| `rewrite_arena` / `arena_table` | arena2 | Notes |
|---|---|---|
| `node_id::kind()`, `node_kind::*` (96 uses in 7 files) | `is_app` / `is_var` / `is_quantifier` on `get(n)`, `num_args` | the kind dispatch in the builder and certified adapters is rewritten |
| `arg`, `num_args`, `get_decl`, `get_sort`, `app_decl`, `depth` | same names; `arg` applies `find` | depth comes from `app::get_depth()`, which is capped at `APP_DEPTH_NUM_BITS` bits (`ast.h` L749) |
| `parents`, `uses`, `has_ge_parents` | same names, over class members (4.1) | |
| `set_child` (3 uses in 2 files) | removed | the callers are `replace` and the rollback journal |
| `extension(i)` (34 files) | named columns in `rewrite_arena2` | extensions owned by plugins become plugin-owned columns |
| `find_app` (22 uses in 6 files), `mk_current_*` (8 uses in 4 files), `prefer_signature` (2 files) | 4.4 | audited one by one |
| `rebuild_quantifier` (9 uses in 6 files) | `m.update_quantifier` | |
| `record_rewrite` (7 uses in 4 files), `replace`, `replace_asserted`, `eliminate` | same | |
| `mark`, `rollback`, `push`, `pop`, `forget_undo` | same | |
| `export_term` | `get(find(n))` if no child changed, else the `m_current` rebuild | |
| `remember_import`, `rewrite_arena_bridge` | `insert` | the bridge only inserts and resolves |
| `query_uses`, `is_root`, `query_changes`, `query_transitions` | same; the columns are listed in section 4 | |
| `statistics` | same fields | adds `ast_allocations`, `class_updates` and `rollback_frees`; drops `signature_visits` |

Usage counts come from a grep of the 113 arena source and test files on
2026-12-26 (`d88db39a9` with a dirty tree).

## 6. Porting plan

### 6.1 Layout and names

arena1 stays untouched until the comparison is decided, so both engines can
be measured in the same build and the same process.

| Current | arena2 |
|---|---|
| `src/ast/arena/arena_table.h` | `src/ast/arena2/arena2_table.h` |
| `rewrite_arena.h/.cpp` | `rewrite_arena2.h/.cpp` |
| `rewrite_arena_bridge.*`, `rewrite_arena_proof.*`, `proof_trace.*` | `arena2_bridge.*`, `arena2_proof.*`, `arena2_proof_trace.*` |
| `rewrite_builder.*`, `rewrite_session.*`, `arena_rewriter.*` | `arena2_builder.*`, `arena2_session.*`, `arena2_rewriter.*` |
| `<theory>_rewriter.*`, `certified_<theory>_rewriter.*` | `arena2_<theory>_rewriter.*`, `arena2_certified_<theory>_rewriter.*` |
| `solve_eqs_arena.*`, `solve_eqs_plugin.*`, `linear_bv.*`, `lookahead_rewriter.*`, `query_lookahead.*`, `query_view.*`, `value_propagator.*`, `context_solver.*`, `assertion_bridge.*` | `arena2_` prefix |
| `src/ast/simplifiers/*_arena.*` | `*_arena2.*` |
| `src/tactic/core/arena_simplify_tactic.cpp` | adds tactics `arena2-simplify` and `arena2-pipeline` |
| `src/test/arena_*.cpp`, `rewrite_arena.cpp` | `arena2_*.cpp` for the ported suites (section 7) |

- The code moves to namespace `arena2`, in its own CMake component
  `arena2`. It has the same dependency rule as arena: core must not depend on
  the rewriter or bit-blaster.
- Theory plugins are mostly mechanical copies. A script
  (`scripts/arena2_port.py`) performs the renames and lists the files it
  could not translate, so hand edits are confined to the semantic points in
  section 5.
- Avoiding duplicated plugin code (templating plugins over the arena type)
  is deferred until arena2 is chosen. If it is not chosen, the arena2 tree
  is deleted.

### 6.2 Parameters

- Same parameter names under `arena2_*`, or one switch
  `arena.engine={arena,arena2}` read by the existing tactics.
- The comparison harness uses the separate tactic names (`arena2-simplify`,
  `arena2-pipeline`), so runs of the two engines cannot be confused.

### 6.3 Steps

Each step ends with its tests passing (section 7).

- **A. Table.** Write `arena2_table.h` and `src/test/arena2_table.cpp`
  (7.1).
- **B. Rewrite core.** Write `rewrite_arena2` with the replace, root, query
  and journal columns, without proofs. Port the non-proof cases of
  `src/test/rewrite_arena.cpp` to `rewrite_arena2.cpp`.
- **C. Proofs.** Add proof records, `extract_proof`, `explain` and the
  admission log, and port the proof cases.
- **D. Builder and plugins.**
  1. Port `rewrite_builder` and `arena_rewriter`.
  2. Run the port script over the theory plugins.
  3. Audit every `mk_current_*`, `find_app`, `prefer_signature` and
     `.original` use (section 4.4), record each decision in this file, and
     add a regression test for each changed behavior.
  4. Decide how `find_app` looks up terms without building them. Option 1
     is a non-allocating lookup through the manager's AST table
     (`ast_manager::contains` exists, `ast.h` L1715). It needs a probe
     object, and building one may require a small manager addition. Option 2
     builds the term and lets the reference count free it on a miss; it is
     simpler but costs allocations, which section 8 measures.
- **E. Certified adapters.** Port `certified_rewrite_builder` and the
  per-theory adapters to arena2 accessors. Confirm the F* sources, generated
  C/H and protocol JSON are unchanged (`build_arena_pilot.py --check`).
- **F. Equation solving and pipeline.** Port `solve_eqs_arena`,
  `solve_eqs_plugin` and the theory plugins, `linear_bv`, the lookahead code
  and `assertion_bridge`. Later changes to `solve_eqs_arena` that follow
  SOLVE_EQS_DESIGN.md (candidate graph, solving under quantifiers) should
  land in arena1 first and be ported mechanically, so the comparison stays
  between representations, not algorithms.
- **G. Simplifiers and tactics.** Port `solve_eqs_arena2`,
  `elim_unconstrained_arena2`, `propagate_values_arena2` and
  `solve_context_eqs_arena2`, and add the `arena2-simplify` and
  `arena2-pipeline` tactics.
- **G2. Bottom-up rewriting (design option, section 12).** Enforce the 12.0
  invariant with height-ordered scheduling in `arena_rewriter`:
  1. the scheduler only, over the current core;
  2. the link-only core: remove `rep`, versions and `recorded`, make `arg`
     the immediate child, and rebuild parents on link.

  Adopt or reject it by the 12.0 gate. It is an arena2-only change. arena1 keeps
  the depth-first order, so a comparison with arena1 then measures the
  representation and the order together; report both against arena2 with
  option A.
- **H. Evaluation and decision** (sections 7 and 8).

Steps A-C do not depend on the theory plugins. Steps D-G can be split by
plugin once D1 is done.

## 7. Test plan

### 7.1 Table unit tests (`src/test/arena2_table.cpp`)

- Insert a DAG with shared and repeated arguments (`f(x, x)`). Check the
  cell counts, the parent iteration order (newest first) and invariant 3.
- Insert a subterm that already exists in the manager but not in the table,
  and a term whose subterms are partly inserted.
- Roll back to marks in the middle of an insertion sequence. Heads must be
  restored, slots nulled and reference counts dropped, so the manager may
  recycle IDs. A recycled ID used by a new expression must be insertable.
- Quantifiers: body, patterns and no-patterns get use cells; variables have
  no children.
- Sparse IDs: create many unrelated expressions first, then insert a few
  terms. Check memory with `reserve` and the `m_exprs` size.
- `check_structure()`: recompute all use lists from scratch and compare.
  Run it after every operation in a randomized sequence (fixed seed).

### 7.2 Rewrite core and proofs (`src/test/rewrite_arena2.cpp`)

- Port each case of `src/test/rewrite_arena.cpp` that does not test row
  internals: replace and find, `parents` and `uses` after replace (through
  class members), query counts and root slots, `query_changes` and
  `query_transitions`, push/pop and rollback across replacements, and
  `forget_undo`.
- For row-internal cases (`set_child`, signature supersession), write a
  replacement test that checks the observable behavior.
- A randomized differential test against arena1: one sequence of
  `mk_app`/`replace`/`record_rewrite`/`mark`/`rollback` applied to both
  engines. After each step compare `find`, `arg`, the `parents` multisets,
  `query_uses` and the exported terms. Export the terms, not handles,
  because handles differ.
- Proofs: in a proof-enabled manager, check `extract_proof` with
  `proof_checker` for replacement, congruence and transitivity chains,
  including after rollback.

### 7.3 Ported native suites

| arena1 suite | arena2 suite |
|---|---|
| `rewrite_arena`, `arena_core` | `rewrite_arena2`, `arena2_table` |
| `arena_rewriter` | `arena2_rewriter` |
| `arena_bv_sharing` | `arena2_bv_sharing` |
| `arena_seq_rewriter` | `arena2_seq_rewriter` |
| `arena_theory_plugins` | `arena2_theory_plugins` |
| `arena_certified_*` | `arena2_certified_*` |
| `elim_unconstrained_arena`, `solve_context_eqs_arena` | `*_arena2` |

Register them in `src/test/main.cpp`. For each change, run only the affected
suites (the cone rule in `.github/copilot-instructions.md`).

### 7.4 Certified producers

- `build_arena_pilot.py --check` must report byte-identical generated files.
  No F* verification is needed when no proof source changes.
- Run `arena2_certified_*` in both proof modes.
- Selected `arena_rewriter_unit_tests` fixtures through `arena2-simplify`:
  the same ACCEPT/PARTIAL outcomes as arena1 for the same DAGs.

### 7.5 Output equivalence on the corpus

Run both engines in one process on the same goal, in the same manager.
Equal results are then the same expression pointer, which is a cheap and
exact check.

- Add a test-z3 command `arena2_differential <file list>`. It parses each
  file, runs `arena-simplify` and `arena2-simplify` (later both pipelines)
  on copies of the goal, and reports per file: equal, different (with both
  sizes) or error.
- Inputs: the corpus in ARENA_THEORY_COMPARE.md (about 9.9k files in 26
  logics so far, plus the 37 arena failures) and
  `C:\bench\inputs\QF_BV_small`.
- Expected differences come only from the semantic points in 4.4. Each
  class of difference is explained here or fixed.

## 8. Performance comparison

### 8.1 What arena2 should win or lose

- **Wins:**
  - No import copy: the input formula's ASTs already exist.
  - No export rebuild of unchanged subterms.
  - No signature index.
  - Proofs need no version materialization.
  - Smaller per-node state when most nodes are untouched imports.
- **Losses:**
  - Every new transient term is a manager allocation, with a hash-table
    insertion and reference counts, instead of a row append.
  - Rollback frees ASTs instead of truncating rows.
  - The lookahead, which builds and discards many trial terms, carries both
    costs.
  - `find` is applied on child reads.
  - Columns are sparse in a long-lived manager.

### 8.2 Measurements

All measurements are in ARENA_THEORY_COMPARE.md, as new rounds.

1. Extend `scripts/arena_theory_compare.py` with the configurations
   `arena2`, `arena2_se_lin` and `arena2_se_lin_la`, matching the existing
   strings with `arena-` replaced by `arena2-`. Use the same 2 s timeout,
   1024 MB limit, pinned binary per round and corpus.
2. Scatterplots for `arena` vs `arena2`, `arena_se_lin` vs `arena2_se_lin`
   and `arena_se_lin_la` vs `arena2_se_lin_la`, for time and output nodes.
   Output nodes should be equal (7.5).
3. Per run, record the statistics:
   - allocations, `ast_allocations`, `class_updates`, `rollback_frees`;
   - `representative_hops`, `import_visits`, `export_visits`;
   - peak nodes and undo bytes;
   - process peak memory (`-st` `max memory`).

   Add the corresponding columns to the plot tables.
4. Targeted families:
   - QF_NRA `20161105-Sturm-MBO`, where arena times out (large inputs, so
     the import cost matters);
   - QF_BV_small;
   - lookahead-heavy inputs (the files where `arena_se_lin_la` is at least
     2x slower than `arena_se_lin` in r0);
   - quantified logics, for binder handling.
5. Microbenchmarks in test-z3 (`arena2_bench`, an extra test outside `/a`):
   - import of a 1M-node DAG;
   - 100k replace/rollback cycles;
   - lookahead-style trial building and rollback;
   - long replacement chains (the class-update worst case, 4.1).

### 8.3 Decision criteria

Choose arena2 when all of the following hold:

- no new errors or crashes on the corpus, and all ported suites pass;
- every output difference is explained (7.5);
- the geometric-mean tactic time is no worse than arena1's overall and
  within 10% on each theory group, with an improvement on large inputs;
- peak memory is no worse than arena1's;
- certified producer outcomes are unchanged.

Otherwise, keep arena1 and record which measured cost decided it. For
example, if allocation-heavy lookahead dominates, a hybrid is the next
candidate: arena2 for imported terms plus a small row arena for trial terms.

## 9. Risks and open questions

- **Handles from replaced terms.** The handle-semantics change in 4.4 is
  the main porting risk. Step D3 audits every caller.
- **Recycled IDs.** After rollback frees an expression, the manager may
  reuse its ID. Caches outside the table that are keyed by node ID must be
  cleared on rollback. arena1 has the same rule for reused rows ("discard
  handles to removed rows"); check every plugin cache.
- **Manager growth.** Trial terms enter the manager's hash table and
  allocator, and other components see them until they are freed. Measure
  the manager's AST count before and after a run to confirm nothing leaks.
- **Depth.** `app::get_depth()` is capped by its bit width. Any arena code
  that uses depth as an exact bound must use its own bound instead.
- **Groundness.** `app::is_ground()` is false for terms that contain
  quantifiers. Compare every use of `is_ground` and `has_binders` with the
  arena1 definitions (`arena_table.h` `append`).
- **Threads.** arena2 shares the manager, so it has the manager's
  single-thread rule. This is the same as arena1, which exports into the
  manager.
- **Parent field of a use cell: `unsigned` or `expr*`.** The table keeps
  `unsigned parent` (cells of 12 bytes).
  - `expr*` would make cells 16 bytes. It would also add a dependent load
    from the parent expression to every state-only walk: liveness filtering,
    `invalidate_ancestors` and parent counting index `st` by the parent id.
  - It would save one `m_exprs` read only where the parent term is
    inspected (`find_app`, rewriter seeding).
  - Both are rollback-safe, because cells are popped before their parent.
  - Decision: keep `unsigned` internally, and yield `expr*` from the public
    `use`/`parents` API after the section 11 refactoring. Revisit only if a
    timed variant on the 10.5 sample and the replace/rollback
    microbenchmark (8.2 (5)) shows otherwise.

- **Rewriting order (open decision, 12.0).** Option A, the current depth-first
  order, makes `reduce` see normal-form children only within the walked cone.
  External replacements depend on argument views and version invalidation.
  Option B, height banks, enforces the bottom-up invariant globally and
  removes `rep`, versions and the cycle guard. It trades lazy views for eager
  parent rebuilding, which costed solve-eqs and lookahead trials must absorb.
  Decide by the 12.0 gate after step G2.1.

## 10. Implementation progress

### 10.1 Status (2026-12-27, base `d88db39a9`, uncommitted)

| Step | Status |
|---|---|
| A. Table | done: `src/ast/arena2/arena2_table.h`, `src/test/arena2_table.cpp` |
| B. Rewrite core | done: `src/ast/arena2/rewrite_arena2.h/.cpp` |
| C. Proofs and admission log | done: proof journal in `rewrite_arena2.cpp`, `arena2_proof.h/.cpp` (port of `rewrite_arena_proof.*`), admission log |
| D. Builder and plugins | done: ported, corpus differential round r0 (10.5) |
| E. Certified adapters | skipped by decision (2026-12-26); arena2 runs without them (10.5) |
| Native suites (7.3) | done: 11 suites ported, all pass (10.6) |
| F. Pipeline | done: `arena2_pipeline` component (10.6) |
| G. Simplifiers and tactics | done: `arena2-simplify`, `arena2-pipeline`, `solve-eqs-arena2`, `elim-unconstrained-arena2` in `z3` (10.6) |
| Performance | rounds a2r0, a2r1 (sea-mlir harness) and a2t1 (theory corpus) done (10.7) |
| G2. Bottom-up rewriting (option, 12.0) | designed, not started |
| D. Deferred parent rebuilds (13) | designed, not started |
| L. Legacy theory rewriters as rule source (14) | L-family implemented (`arena2_legacy_rewriter.{h,cpp}`, `:arena2_theory_rewriters`); X1-X3 measured in a2t3 (`ARENA_THEORY_COMPARE.md`) |
| R. Existing rewriters patched with arena2 rules; arena2 keeps only its bv rules; linear solve-eqs (15) | planned (2026-12-26), not started |
| P. Profile and narrow the most expensive rewrites, RDL/IDL first (16) | P0/P1 done (a2p1): counters, `:arena2_profile`, phase timers, `scripts/arena2_profile.py`. F4 (arith `BR_DONE`, `arena2_arith_done`) done in a2t5: 0.81x on IDL/RDL in a same-load A/B. a2t6: engine step timers, flatten-once (`arena2_flatten_once`), 0.91x. a2t7: option snapshots, small numeral cache, atom `-` (`arena2_sub_atoms`), 0.93x on files over 50 ms. a2t8: binary `distinct` final over uninterpreted terms (`arena2_distinct_done`), 0.84x on UF/DT files over 50 ms. Full round a2t9 (k=5): rw arena2/simplify 2.13 (a2t3 2.34), QF_RDL 4.16 (7.72), QF_IDL 4.36 (6.57). a2t10: inline monomials (F6), 0.91x on arithmetic files over 50 ms. F3 deprioritized: `cross.reduce` costs about 30 ns per node. a2t11: comparisons collect `-` children directly (`arena2_defer_linear`), 0.84x on IDL/RDL files over 50 ms in a fair A/B. a2t12: snapshot the remaining plugin options; this removes the A/B bias (QF_BV probe 0.88x to 0.98x), with a neutral speed effect. a2t13: left-nested `-` chains collected once (`arena2_defer_sub_chain`), TM 0.52-0.74x, QF_LRA 0.95x. a2t14 (full, k=10): inline collect/render buffers; rw arena2/simplify 1.97 (a2t9 2.13), RDL 3.05, IDL 3.73, LRA 3.19, LIA 2.84; pipelines 0.83x of arena1. a2t15: binary Int/Real `distinct` final (`arena2_arith_distinct_done`), Bouvier 0.78-0.80x. a2t16: skip guard-reverted root `distinct` (`arena2_skip_expanding_roots`), Bouvier 0.30-0.48x, QF_UFDT 2.96 to 1.01 against simplify. a2t17: trusted root import, `uint_set` root set, unjournaled import (`arena2_unjournaled_import`); 0.947x over ten logics, k71 import 21.9 to 12.4 ms. a2t18: rebuilt and/or junctions without flattened or same-operator operands are final (`arena2_junction_done`), halving `or` reductions on scheduling files; QF_RDL 0.85x, QF_IDL 0.92x. a2t19 (full, k=15): difference bounds `(op (- x y) c)` built directly (`arena2_difference_bound`); rw arena2/simplify 1.75 (a2t14 1.97), arena2/arena 0.61, QF_UFDT 0.73, IDL 3.17, RDL 2.71; pipelines 0.82x of arena1; a2r5 arena2/sea 1.06-1.08x. a2t20: and/or reduced over their new arguments before building (`rewriter_plugin::reduce_args`, `arena2_reduce_args`); tempo allocations -23%, QF_RDL 0.885x, QF_IDL 0.957x. a2t21: comparisons reduced before building (`arena2_reduce_args_arith`) are neutral (1.038x, noise); opt-in, default off. a2t22: revisit rereads no longer mark produced results shared (`arena2_revisit_reads`, a canonicity bug since t2) and rendered sums/products are final (`arena2_sum_done`); 0.977x, LassoRanker 0.8x. a2t23: shared coefficient products read as monomials (`arena2_coefficient_monomials`); time neutral, LIA output nodes vs simplify 1.010 to 0.969, LRA 0.931 to 0.901. a2t24 (full, k=20): rw arena2/simplify 1.74 (a2t19 1.75; IDL 2.96, LIA 2.64, RDL 2.60), nodes 0.909, arena2/arena 0.61, pipelines 0.82x; heavier load; same-binary noise floor 0.976; a2r6 contention-degraded, a2r5 stays the WSL sea baseline. a2t25: same-sign zero-bound comparisons keep one non-unit term on the right (`arena2_same_sign_split`); 0.987x, 230 of 245 changed outputs smaller, 61 of 168 a2t24 growths undone. a2t26: BV add/sub chains collected once (`arena2_defer_bv_chain`); sage bench_1297 9x, QF_BV over 50 ms 0.93x, QF_UFBV 0.89x. a2t27: BV offset sums fail cheaply (`arena2_bv_offset_sum`); catchconv/sage 0.82x, QF_BV 0.946x, identical outputs. a2t28 (opt-in `arena2_sort_changed_only`): skipping reorder-only disjunction rebuilds gives QF_UF 0.949x (NEQ 0.755x) but grows 122 outputs, so the default is off; reorder cost is node construction, about 1 us per clause. Next: BV families at 6x simplify (Goel-hwbench, bruttomesso, spear, uclid catchconv); sums under comparisons, `-` under `+` (hoisting exactness), `=` over shared sums (LassoRanker), section 17 arithmetic lookahead |
| H. Switch-over | not started |

Build and test wiring:

- CMake component `arena2` (`src/ast/arena2/CMakeLists.txt`), added after
  `arena` in `src/ast/CMakeLists.txt`.
- Standalone test executable `test-arena2` (`EXCLUDE_FROM_ALL`,
  `src/test/arena2_main.cpp`), so arena2 builds without the whole
  `test-z3`. Suites: `arena2_table`, `rewrite_arena2`; no argument runs
  both.

```text
ninja -C build -j 4 test-arena2        (Release, from a vcvars shell)
build\test-arena2.exe [arena2_table] [rewrite_arena2]
```

Measured on this host (Release, 4 jobs):

- An incremental rebuild of `rewrite_arena2.cpp` plus the link takes about
  30 s.
- `arena2_table` runs in 0.03 s; `rewrite_arena2` runs in 0.39 s,
  including the differential runs.

### 10.2 Tests

`rewrite_arena2` ports these cases of `src/test/rewrite_arena.cpp`:
tables_and_rollback, rewrite_records, forwarding, cycles,
checkpoint_suffix, hashcons_semantics, random_undo, query_roots,
recorded_root_query_state, query_cancellation, bridge, bridge_quantifiers,
proof_journal, quantifier_proofs, deep_proof_context and admission_export.

New cases:

- `test_recorded_root_removal` and `test_recorded_child_replacement`: the
  regressions for 10.4.
- `test_differential(mode, seed)`: seeds 1-24, with and without proofs. It
  applies one random sequence of `mk_var`/`mk_app`/`replace`/
  `record_rewrite`/`add_root`/`remove_root`/`push`/`pop` to arena1 and
  arena2 in the same manager. After each step it compares exported terms,
  argument exports, parent counts, query counts, root and processed/replaced
  flags, and `query_nodes` sizes. With proofs it also checks:
  - arena1 and arena2 proofs have the same right-hand side;
  - arena2's left-hand side is the stored expression;
  - `proof_checker` accepts arena2's proof.

  `check_invariant` on arena2 runs after every step. A run stops comparing
  when arena1 fails its own `check_query_state`, which happens through the
  arena1 defect in 10.4 (2). Current result: 5,230 steps compared; 18 of 48
  runs reach all 160 steps without arena1 violating its invariant.

### 10.3 Deviations from sections 3-4

- **State layout.** Per-node state is one array of structs (`node_state`,
  trivially copyable), not struct-of-arrays columns. The journal snapshots
  a whole entry (`state_undo`), which keeps rollback simple. Splitting the
  hot fields (`rep`, `root`) into their own columns is a measured
  optimization for step H.
- **`find`.** Each node stores its class representative (`rep`). `replace`
  relabels every member of `from`'s class and splices the circular class
  lists. A replaced node resolves in one step; recorded links add one hop
  each. The relabel costs O(class size) per replace. This is the quadratic
  risk named in 4.1, still to be measured.
- **Arguments.** Children are the stored expression's own arguments, and
  `arg(n, i)` is the representative of the raw child, not its `find`. This
  matches arena1, where recorded links do not redirect parents' edges.
  When `mk_app` is given a recorded argument, it builds over the argument's
  `find`, like arena1's `mk_current_app`.
- **`m_current`.** Not a separate column. The proof journal's version terms
  (`proof_terms`) serve as the current-term cache, as in arena1, and
  `export_term` reads the current version of `find(n)`.
- **Definition versions.** A node's definition version is its stored
  expression. Arena1 versions a row built over replaced arguments from its
  current children, so for those nodes the two engines' proofs have
  different left-hand sides and the same right-hand side.
- **Construction.** These follow 4.4:
  - `mk_app` returns an existing node, which may already be replaced or
    processed.
  - `ast_manager::mk_app` nests associative applications with more than two
    arguments.
  - `rebuild_quantifier` builds a real quantifier, so binder declaration
    indices are the quantifier's own.
  - `find_app` (step D4) needs neither option: it scans the live parents of
    the first argument's class through the use lists and matches the
    declaration and every argument view. It allocates nothing and also finds
    a node built over since-replaced arguments, as arena1's signature lookup
    does. Only constants fall back to a probe term, counted in
    `statistics::lookup_allocations`.
- **Root accounting.** `query_anchor(n)` is new. It returns the node that
  carries `n`'s root slots and query count: `replace` links are followed,
  `record_rewrite` links are not. `add_root`/`remove_root` charge that node.
  The observers `is_root` and `query_uses` still report on `find(n)`, as in
  arena1.

### 10.4 Arena1 defects found by the differential test

Both are in `src/ast/arena/rewrite_arena.cpp`, which has uncommitted edits
from another session, so arena1 was not changed. Arena2 implements the
fixed behavior.

1. **Roots across recorded links.** `add_root`/`remove_root` resolve the
   slot with `find`, which follows `record_rewrite` links. The query
   invariant (`check_query_state`, "query counts move with replace() only")
   charges the recorded node instead. Recording a root and then removing it
   decrements the rewrite target. The target's root and query counts then
   underflow, and `adjust_query` reads `reachable[~0u]`. That is the access
   violation the first differential run hit. Adding a root to an already
   recorded node charges the target and breaks the invariant the same way.
   Fix: charge the replace-only representative (arena2 `query_anchor`).
   The differential test skips these two sequences for arena1.
2. **Recorded owners are not invalidated.** `invalidate_ancestors` walks
   only live uses, which skip every replaced owner, recorded ones included.
   `replace` still retargets a recorded owner's edge. The recorded node
   keeps a clean version that cites the old child version, and its parents
   are not marked dirty either. `export_term` then returns a stale term that
   mentions a replaced node, and `check_query_state` fails. Fix: walk the
   uses of every owner that is not moved (arena2 `live(..., recorded =
   true)`).


### 10.5 Step D: builder, plugins and rewriter (2026-12-26)

**Port.** `scripts/arena2_port.py` computes the include closure of
`arena_rewriter.cpp` and `rewrite_builder.cpp` inside `src/ast/arena`: 49
files, about 9.4k lines. It copies them to `src/ast/arena2` under the
section 6.1 names and renames the namespace and includes.
- Hand-ported files (table, core, bridge, proof helpers) map to their arena2
  counterparts.
- Certified includes are reported, not followed.
- `src/ast/arena2/PORT_MANIFEST.json` records each source's SHA-256, so a
  re-sync shows which arena1 files changed. Arena1 is still being edited by
  another session.
- An existing target is overwritten only with `--force`, so hand edits are
  kept.

Hand edits after the port:

| File | Change |
|---|---|
| `arena2_node_set.h` | one dense set/vector keyed by expression ID (no kind partitions) |
| `arena2_builder.cpp` | `equal`/`compare`/`sort_nodes` read shapes through arena accessors instead of arena1 rows; same order (kind, declaration/variable/binder, arity, depth, then lexicographic) |
| `arena2_query_lookahead.cpp` | the cost of born/dead nodes reads each node's own stored term (`get_expr`), as arena1 read the row |
| `arena2_rewriter.cpp` | certified adapters removed (step E skipped); the pin counts of the sharing heuristics become 3: table, definition version and bridge |
| `arena2_certified_rewriter_plugin.h` | interface only, so explicitly registered certified plugins still work |
| `rewrite_arena2.h/.cpp` | `node_limit`/`exchange_node_limit`, `count`, the builder/rewriter statistics fields and friends; `signature_finds`/`signature_probes` are 0; use-list `find_app` (10.3); the bridge keeps arena1's contract: `import_expr` returns `find`, `import_original`, and the list of originals imported through it (`original(id)` is null for other nodes, because the rewriter caches only those) |

**Step E is skipped** by decision. The default `arena.certified=false`
already excludes the certified plugins in both engines, so the comparisons
below are like for like, and the "certified producer outcomes unchanged"
criterion of 8.3 does not apply.

**Rewriter-level differential.** `test-arena2 arena2_rewriter_diff` (source
`src/test/arena2_rewriter_diff.cpp`) parses each file once, rewrites every
assertion with arena1's `arena_rewriter` and arena2's port in the same
manager, and compares the outputs by pointer.

```text
test-arena2 arena2_rewriter_diff [-proofs] [-v] [-check] [-explain:N] [-p:NAME=true|false] [-timeout:MS] [-report:FILE] <file | dir | @list>...
```

- `-explain:N` prints the smallest differing subterm pair and the input for
  the first N differences.
- The report is a TSV of per-file assertions, equal/different counts,
  failures and per-engine rewrite seconds.

Round r0:
- Run on 2026-12-26 against base `d88db39a9` with the dirty tree, Release,
  single-threaded, without proofs, with a 2 s per-assertion timeout.
- Sample: the first 10 files of each logic directory of the corpus, 260
  files in all.
- End-to-end wall time 636 s, mostly parsing.

| Logic | Assertions | Different | arena1 s | arena2 s | arena2/arena1 |
|---|---:|---:|---:|---:|---:|
| QF_ABV | 881 | 1 | 0.412 | 0.277 | 0.67 |
| QF_ALIA | 6,750 | 0 | 0.347 | 0.264 | 0.76 |
| QF_AUFBV | 356 | 0 | 2.459 | 2.324 | 0.95 |
| QF_AUFNIA | 9,350 | 0 | 0.404 | 0.308 | 0.76 |
| QF_BV | 1,420 | 0 | 0.127 | 0.088 | 0.70 |
| QF_IDL | 163,143 | 0 | 8.571 | 7.386 | 0.86 |
| QF_LRA | 3,067 | 0 | 0.396 | 0.288 | 0.73 |
| QF_NIA | 78 | 3 | 0.080 | 0.058 | 0.73 |
| QF_UFBV | 15,343 | 0 | 0.968 | 0.714 | 0.74 |
| QF_UFDT | 42,127 | 0 | 2.046 | 1.631 | 0.80 |
| QF_UFIDL | 72,668 | 0 | 3.901 | 3.213 | 0.82 |
| QF_UFLIA | 73,773 | 42 | 14.945 | 13.538 | 0.91 |
| other 15 groups | 2,131 | 0 | 1.870 | 1.556 | 0.83 |
| **Total** | **391,087** | **46** | **36.53** | **31.65** | **0.87** |

There are no failures or timeouts in either engine. Arena2 is faster in
every group with more than 0.01 s of work.

The 46 differences, located with `-explain`:

1. **Shared normal forms are not flattened (37).** Several input
   conjunctions normalize to the same term, for example the range
   `(and (<= x C) (>= x C'))` written in different orientations.
   - In arena2 that result is one hash-consed node, so its query use count
     exceeds 1 and DAG-aware flattening (`can_flatten`) keeps it nested.
   - Arena1 builds unshared duplicate rows and flattens each one.

   This is the 4.4 semantics. The arena2 result is a smaller DAG with the
   same conjuncts.
2. **Duplicate conjuncts (2, the same cause).** Arena1 emits `(and X X)`
   because its two `X` rows are distinct; arena2's are one expression, so
   `and` deduplicates.
3. **Partially flattened shared conjuncts (3, the same cause).**
4. **Arithmetic equality orientation (2, QF_NIA).** Arena1 gives
   `(= (+ ...) y)` and arena2 `(= (+ (* -1 y) ...) 0)`. Polynomial
   flattening in the arithmetic plugin is also gated by `can_flatten`, so
   this is the same sharing effect.
5. **QF_ABV (1).** One assertion where the outputs differ in the arguments
   of shared `concat`/`extract` bit selections. It persists without DAG
   awareness; its cause is not yet located.

Confirmation:
- With `-p:arena_dag_aware=false`, 45 of the 46 differences disappear, so
  items 1-4 are sharing effects.
- `-check` asks the SMT kernel whether `o1 != o2` is satisfiable, with a
  5 s timeout. All 46 differing outputs are equivalent to arena1's: 0
  inequivalent, 0 unknown.
- In proof mode (`-proofs`, the first 3 files of each logic, 81 files,
  73,827 assertions), only the 2 QF_NIA outputs of item 4 differ. There are
  no failures, and rewrite time is 3.76 s for arena2 vs 4.61 s for arena1.

Next steps for step D:
- Locate item 5.
- Check arena2's proofs with `proof_checker` in the differential.
- Widen the sample when CPU work is allowed.
- Port the remaining native suites (7.3): done, see 10.6.

### 10.6 Native suites, step F and step G (2026-12-26)

**Pipeline (step F).** `scripts/arena2_port.py` ported the closure of
`assertion_bridge`, `context_solver`, `linear_bv`, `value_propagator`,
`solve_eqs_arena` (renamed `arena2_solve_eqs`), `solve_eqs_plugin`,
`solve_eqs_theory_plugins` and `rewrite_session` (renamed `arena2_session`).
`src/ast/arena2/CMakeLists.txt` now defines two components:
- `arena2`: the core, the builder, the plugins and the session (deps `ast`,
  `params`, `util`);
- `arena2_pipeline`: equation solving and assertion orchestration (deps
  `arena2`, `bit_blaster`), the counterpart of `arena_pipeline`.

The only compile fix was in `arena2_solve_eqs.cpp`: the canonical-signature
walk read the node kind from arena1's `node_kind`; it now reads
`get_expr(n)->get_kind()`.

**Simplifiers and tactics (step G).** `arena2_port.py --files` ports files
outside `src/ast/arena` through its `EXTERNAL` table and renames the
global identifiers, so arena1 and arena2 link into one `z3`:
- `src/ast/simplifiers/{solve_eqs,elim_unconstrained,propagate_values,solve_context_eqs}_arena2.*`,
  registered in the `simplifiers` component (which now also depends on
  `arena2_pipeline`);
- `src/tactic/core/arena2_simplify_tactic.{h,cpp}` with the tactics
  `arena2-simplify`, `arena2-pipeline`, `solve-eqs-arena2` and
  `elim-unconstrained-arena2`, and the simplifiers `solve-eqs-arena2`,
  `arena2-pipeline`, `elim-unconstrained-arena2`, `propagate-values-arena2`
  and `solve-context-eqs-arena2`.

Parameter and statistic names are unchanged (`arena_linear`,
`arena-solve-eqs-*`, ...), so a configuration string carries over by
replacing the tactic name. A smoke run of all four tactic pairs on the
median file of each of the 26 corpus logics gave identical goal sizes.

**Native suites (7.3).** Ported with `arena2_port.py --files` into
`test-arena2`:

| arena1 suite | arena2 suite | changes |
|---|---|---|
| `arena_rewriter`, `arena_rewrite_records`, `arena_proofs` | `arena2_rewriter`, ... | certified sections removed (step E); signature-index check replaced |
| `arena_bv_sharing` | `arena2_bv_sharing` | none |
| `arena_seq_rewriter` | `arena2_seq_rewriter` | runs without `arena_certified`; 10 certified-only rewrites expect the source unchanged |
| `arena_theory_plugins`, `arena_fpa_rewriter`, `arena_factor_rewriter` | `arena2_*` | none |
| `elim_unconstrained_arena`, `propagate_values_arena`, `solve_context_eqs_arena` | `*_arena2` | none |

```text
build\test-arena2.exe          (all 13 suites; each prints PASS and its time)
```

The driver now reports an uncaught exception as a suite failure instead of
terminating. The certified test files (`arena_certified_*`) are not ported
(step E).

The ports exposed these arena2 issues, all fixed:

1. **Constructions counted as imports.** `mk_app`, `mk_var` and the
   quantifier constructors insert through `import`, which counted an
   `import_visits` statistic. Arena1 counts a built node only as an
   allocation, and the theory-plugin suites require that reducing a node
   imports nothing. Constructors now pass `imported = false`.
2. **Bridges kept rolled-back expressions alive.** A bridge drops the
   originals of removed nodes lazily, on its next use, so after a rollback
   it still held references, and the `app_rewriter` ownership checks
   (`get_ref_count() == 1`) failed. As in arena1, bridges now attach to
   their arena, and `restore` makes them discard removed originals at once.
3. **Proof steps named a rewritten node's result.** `proof_trace` exported
   each step's endpoints with `export_expr`, which follows `find`. The
   congruence result `(not (not p))` built while normalizing `not^4 p` is
   the existing hash-consed node that had already been rewritten to `p`,
   so the step claimed `not^4 p = p` by congruence, and `proof_checker`
   rejected the monotonicity step (`nested_replacements`). Arena1's fresh
   row had no rewrite yet. Steps now use `export_version`: the node's own
   current version, without following recorded rewrites.
4. **Value propagation templates (deviation from 4.4).** `value_propagator`
   learns a fact `t = v` on a compound `t` by building a template
   assertion over `clone(t)`. In arena1, `clone` makes an unshared row that
   follows `t`'s arguments but is not replaced by the fact itself. In
   arena2, `clone` hash-conses:
   - after `x = 1`, `clone(f(x))` is the existing `f(1)` that other
     assertions use. That node becomes a pattern, which the propagator never
     replaces, so `f(1) > 1` stayed unsolved;
   - before `x = 1`, `clone(f(x))` is `f(x)` itself, so replacing the
     variable consumes the template, and the later `f(1)` gets no fact.

   Two changes make the `propagate_values_arena2` suite pass (it had 12 failing
   checks):
   - a pattern whose arguments are all values can no longer follow argument
     changes, so its fact also applies to it;
   - facts on constants are learned first, and the other assertions are
     learned when the run loop visits their normalized roots. Without any
     constant fact, the initial pass is arena1's.

   A compound fact learned before its arguments settle can still stop
   following later argument changes. An exact fix needs a pattern that is
   not a node, for example `(decl, argument nodes)` evaluated through
   `find`, with its own justification. It is open.

The proof-mode corpus differential (81 files, 73,827 assertions) is
unchanged after these fixes: 2 known differences, no failures; rewrite time
3.82 s for arena2 vs 4.61 s for arena1.

### 10.7 Performance rounds

Tactic-level rounds against arena1, simplify and sea-mlir are recorded in
`SEA_MLIR_COMPARE.md` ("arena2 (column-store port)"). The theory-corpus rounds
will go in `ARENA_THEORY_COMPARE.md` (configurations `arena2`, `arena2_se_lin`,
`arena2_se_lin_la` in `scripts/arena_theory_compare.py`).

Round a2r0 (QF_BV_small, WSL):
- rewriting only: arena2 is 0.935x arena1's time, with identical outputs;
- se: 1.039x, with 64 vs 46 timeouts;
- se_lin: 1.023x, with 32 vs 27 timeouts;
- se_lin_la: 1.038x, with 91 vs 78 timeouts;
- se_keep: 1.026x, with 44 vs 39 timeouts.

The equation-solving gap traced to undo journal size: 64-byte records, because
each change snapshotted the whole `node_state`, against about 40 bytes in
arena1, over the same number of records.

**Change (measured in a2r1).** `state_undo` is replaced by `field_undo {index,
old, field, flag}`. It journals one mutable field: version (`proof_index` with
`dirty`), `dirty`, `root` (with `recorded`), `rewrite_proof`, `root_slots` or
`rep`. A journal record is now at most 32 bytes (`static_assert`). Every write to
`node_state` after allocation goes through one of these fields; query counts and
class splices keep their own records.

Round a2r1 (`se` only, same setup): peak undo on minigzip predicate_704 is
15.5 MB (was 31.0; arena1 19.4). Quiet reruns of the four largest files give
arena2/arena1 0.96-1.07x (predicate_704 now faster). The full round gives
1.048x with 49 vs 41 timeouts, under shared-host load; outputs are unchanged
(10 files larger under arena2).

Round a2t1 (theory corpus, 9,894 files, `ARENA_THEORY_COMPARE.md`), one binary
for all configurations: arena2 against arena1 is 0.88x in rewriting and 0.90x in
both pipelines (time geomean), with node geomean 1.000. Pipeline timeouts are
250 vs 238. The three crashes (certora QF_UFNIA) are shared with arena1.

Round a2t2 (rewriting only): `normalize` reduces a single-use chain of one
associative operator once, as `rewriter_tpl` does, instead of at every level.
Settled hash-consed nodes use identity in `equal` and `ast_manager::are_distinct`
in `distinct`. arena2/simplify goes from 2.35x to 2.11x, and arena2/arena1 from
0.88x to 0.79x. Timeouts drop from 26 to 4; 13 of them become 1 GB memouts.

**Rounds a2t3, a2r2, a2p1, a2t5-a2t8, the full rounds a2t9/a2r3, a2t14/a2r4 and a2t19/a2r5, and a2t10-a2t20** (`ARENA_THEORY_COMPARE.md`,
`SEA_MLIR_COMPARE.md`):
- **a2t3**, a full round. The legacy rule source (section 14) costs 0.93x
  arena2's rewriting time but produces larger output, and the pipelines lose
  80-90 files to timeouts.
- **a2r2.** With legacy bv rules, the QF_BV pipelines time out on about 300
  files, against 31-68 with arena2's rules.
- **a2p1**, a profile. The rewrite phase is 87% of the time, and plugin reduce 49%.
  - On IDL, arith returns `BR_REWRITE*` on almost every call.
  - 34% of reduce calls are `BR_FAILED`.
  - arena2 degrades more than `simplify` under parallel load.
- **a2t5**, focused (k=1). Arith comparisons and `-` results rendered over
  normalized monomials are `BR_DONE` (`arena2_arith_done`).
  - The same-load A/B gives 0.81x on QF_IDL/QF_RDL with identical outputs.
  - Cross-round ratios are load-confounded (the QF_BV control is 1.34x).
- **a2t6**, focused (k=2). Engine step timers showed `rebuild` (associative
  flattening) dominating chain-heavy files. Chain links handed to their parent
  are no longer flattened, only the chain's top (`arena2_flatten_once`).
  - The same-load A/B gives 0.91x on eight logics (QF_RDL 0.86x), 6/3,768
    outputs differing within 1.2% with identical `check-sat` results.
- **a2t7**, focused (k=3). Option snapshots in the arith/basic plugins, cached
  small numeral declarations and a direct `(- x y)` rule over atoms
  (`arena2_sub_atoms`).
  - A t7-against-t6 same-load A/B gives 0.93x on files over 50 ms (QF_IDL/RDL
    0.91x) with identical outputs on all 3,252 files. arena2/simplify on
    QF_RDL/IDL is now about 3.5 (7.7/6.6 in a2t3).
- **a2t8**, focused (k=4). Binary `distinct` over uninterpreted applications of an
  uninterpreted or datatype sort returns its `not (= ..)` as final
  (`arena2_distinct_done`).
  - The same-binary A/B gives 0.84x on files over 50 ms (QF_UFDT 0.79x, QF_DT
    0.82x) with identical outputs. QF_UFDT arena2/simplify is 2.75 (4.48 in
    a2t3).
- **a2t9/a2r3**, full (k=5), with the a2t8 binary over all ten configurations
  (98,940 runs) plus WSL QF_BV_small.
  - rw arena2/simplify 2.13 (a2t3 2.34): QF_RDL 4.16 (7.72), QF_IDL 4.36 (6.57),
    QF_UFIDL 4.06 (4.97), QF_LRA 3.88 (4.73), QF_UFDT 3.89 (4.48). Untouched
    logics are level (QF_AX 1.22, QF_LIA 3.55).
  - arena2 is 0.74x arena1 in rw (0.82). The pipelines are 0.86-0.88x arena1,
    but time out on 257 files against arena1's 248.
  - `arena2L` is 0.96x arena2 in rw; its pipelines are 1.01-1.02x slower.
  - a2r3: arena2 against arena1 is 0.99-1.05x and against sea 1.07-1.39x, under a
    heavier load than a2r2 (sea's own timeouts nearly doubled).
  - a2t9 is the baseline for focused rounds k=6..9.
- **a2t10**, focused (k=6). Monomials in the arith rewriter store their factors
  and the monomial lists inline (`sbuffer`/`buffer`), removing 8-10 heap
  allocations per comparison.
  - A t10-against-t9 same-load A/B gives 0.95x (0.91x on files over 50 ms) on
    seven arithmetic logics, with identical outputs; the QF_UF control is flat.
- **a2t11**, focused (k=7). A `-` under an arithmetic comparison is handed up
  unreduced and collected by the comparison (`arena2_defer_linear`). This is
  section 13's deferred rebuild for linear terms.
  - A fair A/B (both arms explicit) gives 0.84x on QF_IDL/RDL files over 50 ms,
    with identical outputs.
  - The round also found that an A/B whose variant adds a parameter is biased
    (QF_BV control 0.88x), because generated getters scan the local list. So a2t5
    and a2t8 overstated their gains by about 10%. The harness now has `--base`.
- **a2t12**, focused (k=8). The bv, array, seq and fpa plugins, and arith's
  polynomial options, now snapshot their per-node options (`options_stale`).
  - The variant-only bias probe on QF_BV moves from 0.88x to 0.98x, which is
    noise.
  - The speed effect is small (0.98x on files over 50 ms) and the outputs are
    identical.
- **a2t13**, focused (k=9). A `-` under a `-` is also deferred
  (`arena2_defer_sub_chain`), so left-nested difference chains (TM planning
  files) are collected once instead of being rendered and recollected at every
  level.
  - TM files run at 0.52-0.74x, and QF_LRA at 0.95x in a fair A/B.
  - Logics without such chains are unchanged.
- **a2t14/a2r4**, full round (k=10), with `collect`/`render` buffers kept inline
  (0.88x on profiled QF_LRA files).
  - rw arena2/simplify 1.97 (a2t9: 2.13), QF_RDL 3.05 (4.16), QF_IDL 3.73 (4.36),
    QF_LRA 3.19 (3.88), QF_LIA 2.84 (3.55). arena2/arena rw 0.69x.
  - Pipelines run at 0.83x/0.81x of arena1, with 220 timeouts against 239.
  - QF_BV_small (a2r4): arena2/arena 0.98-1.01x, arena2/sea 1.07-1.09x.
  - New baseline for focused rounds: `a2t14.jsonl` and the a2r4 CSVs.
- **a2t15**, focused (k=11). Binary `distinct` over uninterpreted Int/Real atoms
  returns `(not (= x y))` as final (`arena2_arith_distinct_done`), gated on the
  arithmetic options that keep arith's split form.
  - Bouvier vlsat files run at 0.78-0.80x, and QF_UFIDL files over 50 ms at
    0.83x.
  - Outputs are identical.
- **a2t16**, focused (k=12). `arena2-simplify` no longer rewrites root binary
  `distinct` atoms whose final form `(not (= y x))` the no-expand guard would
  revert (`arena2_skip_expanding_roots`). `distinct` with one difference also
  skips `junction`.
  - Bouvier files run at 0.30-0.48x. QF_UFDT arena2/simplify drops from 2.96 to
    1.01.
  - The setup split shows the root import is 10-19% of arena2's time: the next
    candidate.
- **a2t17**, focused (k=13). The root import trusts goal-owned roots (no
  `ast_manager::contains` check), keeps the root set as a `uint_set` of
  expression IDs, and suspends the undo journal while importing
  (`arena2_unjournaled_import`).
  - 0.947x over ten logics (0.900 over 50 ms); outputs identical. arena2/simplify
    over those logics falls from 1.77 to 1.68; QF_DT (0.98) and QF_UFDT (0.61)
    now beat simplify.
  - The arithmetic logics (2.4-2.5x simplify) remain the main rw gap.
- **a2t18**, focused (k=14). A rebuilt `and`/`or` whose operands were neither
  flattened nor of its own operator is returned as final (`arena2_junction_done`).
  Sorting disjunction operands no longer costs a second, failing reduction.
  - `or` reductions halve on tempo/scen. QF_RDL 0.854x, QF_IDL 0.917x; against
    simplify, RDL 2.47 to 2.11 and IDL 2.48 to 2.28. Outputs identical.
  - A first build also marked junctions with unflattened chain-link operands
    final and left `false` operands in six outputs; the operator condition fixes it.
- **a2t19/a2r5**, full round (k=15). Difference bounds `(op (- x y) c)` over two
  atoms are built directly as `x op y + c` (`arena2_difference_bound`); jobshop
  rewrite 0.91x.
  - rw arena2/simplify 1.75 (a2t14: 1.97); arena2/arena 0.61x. QF_UFDT 0.73 (3.35),
    QF_DT 1.22 (1.89), QF_UFIDL 2.57 (3.69), QF_IDL 3.17 (3.73), QF_RDL 2.71 (3.05),
    QF_LRA 3.03, QF_LIA 2.82.
  - Pipelines 0.82x of arena1; `arena2_se_lin` timeouts 205 against arena1's 222.
  - QF_BV_small (a2r5): arena2/arena 0.96-0.98x, arena2/sea 1.06-1.08x.
  - New baseline for focused rounds: `a2t19.jsonl` and the a2r5 CSVs.
- **a2t20**, focused (k=16). The engine reduces `and`/`or` over their new
  arguments before building them, like `rewriter_tpl` (`rewriter_plugin::reduce_args`,
  `arena2_reduce_args`). Building first left an intermediate junction behind every
  rewritten one.
  - `tempo-width-5`: allocations 154,612 to 118,797, rewrite 148 to 108 ms.
    QF_RDL 0.885x, QF_IDL 0.957x; against simplify RDL 2.66 to 2.36. Outputs
    identical.
  - Next: the same for comparisons and sums, whose reducers already take
    arguments.
- **a2t21**, focused (k=17). Comparisons reduced before building
  (`arena2_reduce_args_arith`): neutral. 1.038x over IDL/LIA/LRA/RDL in a concurrent
  A/B, and the LRA excess is noise on re-timing. Outputs are identical. Comparison
  children are rarely changed, so nothing is left behind. Kept opt-in, default off.
  The build-then-reduce order is not where the remaining LIA/LRA gap is.
- **a2t22**, focused (k=18). Two changes:
  - Engine fix, dating back to t2: a revisit candidate rereading its requester's
    produced results marked them shared, which blocked flattening. Results then
    depended on the rewrite path, e.g. comparisons were left unsplit.
    `arena2_revisit_reads` fixes it.
  - Sums and products rendered from collected terms are final (`arena2_sum_done`).
  - Results: 0.977x over 4,269 files; LassoRanker 0.8x; QF_LRA files over 50 ms 0.89x.
    214 outputs changed, mostly smaller and sampled proved equivalent.
  - Next: split coefficient monomials of DAG-shared products in `collect`.
- **a2t23**, focused (k=19). Shared binary coefficient products `(* c t)` are read as
  monomials (`arena2_coefficient_monomials`).
  - Time is neutral (1.005x). 792 of 4,017 outputs changed.
  - Output nodes against simplify: QF_LIA 1.010 to 0.969, QF_LRA 0.931 to 0.901,
    QF_NRA 0.854 to 0.831. Sampled outputs were proved equivalent.
  - A sum literally reused across roots stays opaque, by DAG-aware design.
- **a2t29/a2r7**, full (k=25), with no new change. These are the final measurements
  of the scheduled performance rounds, which were wrapped up at the user's request.
  - rw arena2/simplify is 1.72 (a2t24 1.74); nodes 0.909; arena2/arena 0.61.
  - Pipelines are 0.82-0.83x of arena1.
  - a2r7 covers `se` and `se_lin` only, with `se_lin_la` abandoned. arena2/arena is
    0.99-1.00 and arena2/sea is 1.08 (`se`).
- **a2t28**, focused (k=24, measured, opt-in): `arena2_sort_changed_only` keeps an
  existing disjunction unsorted unless it otherwise changes.
  - With the option on: QF_UF 0.949 (NEQ 0.755, files over 50 ms 0.643), all 0.982.
  - 122 outputs grow (QG-classification up to 8.7%) because differently ordered
    duplicate clauses are no longer merged. The default stays off.
  - The cost of sorting is building the reordered node, about 1 us each (20K per NEQ
    file), not the sort itself.
  - Next: build sorted clauses without a separate node, at import or in `reduce_args`.
- **a2t27**, focused (k=23): BV `sum_changes` accepts one nonzero numeral, so offset
  sums `x + c` fail cheaply instead of collecting and rendering the same node
  (`arena2_bv_offset_sum`).
  - Time ratios: uclid catchconv plus sage 0.82, QF_BV 0.946, all 0.973.
  - No outputs changed.
  - An exact `normalize_eq` fast path for `x = y + c` was measured and rejected: the cost
    is building the reoriented equation, not the collect.
  - Next for BV: per-node engine cost on equation-heavy traces (about 1.8 us per visit
    on catchconv).
- **a2t26**, focused (k=22): single-use `bvadd`/`bvsub` children of a `bvadd`/`bvsub`
  are passed up unreduced (`arena2_defer_bv_chain`, the BV analogue of a2t13). Mixed
  chains are now collected once instead of quadratically.
  - `sage/bench_1297`: 61.9 to 6.9 ms.
  - Time ratios: QF_BV files over 50 ms 0.93, QF_UFBV 0.89, all 0.988.
  - Six outputs changed; five were proved equivalent.
  - Next for BV: the remaining 1.5-2.8x rw gap (Goel-hwbench, bruttomesso, spear,
    uclid catchconv at 6x).
- **a2t25**, focused (k=21): same-sign comparisons with a zero bound move one
  non-unit term to the right (`arena2_same_sign_split`).
  - Time is 0.987 (QF_LRA 0.941), within noise.
  - 245 outputs changed: 230 smaller, 15 larger by 1 to 25 nodes; the sampled
    changes were proved equivalent.
  - 61 of the 168 outputs that grew in a2t24 are back to their a2t19 size.
  - The rest of the growth is Sydr QF_BV (`revisit_reads`) and genuine extra
    simplification.
- **a2t24/a2r6**, full (k=20), with no new change. This is the new baseline for
  focused rounds.
  - rw arena2/simplify is level, 1.75 to 1.74; against arena1 it stays 0.61.
    Gains where the changes apply: IDL 2.96, LIA 2.64, RDL 2.60, NRA 1.71, UFIDL
    2.44.
  - The output nodes ratio against simplify is 0.909 (0.918).
  - Pipelines 0.82-0.83x of arena1, with 1.1% smaller output.
  - Load was heavier: simplify +13%, and more timeouts for every config.
  - The UFDT shift (0.73 to 1.16) is noise on millisecond files.
  - The same-binary noise floor (`arena2_base`/`arena2_variant`) is 0.976.
  - a2r6 (WSL) was degraded by host contention, `sea_dag` included. arena2/arena is
    0.98-1.01; arena2/sea is not comparable, so a2r5 stays the WSL sea baseline.
  - Follow-ups:
    - inspect a sample of the 167 larger outputs (done in a2t25);
    - same-load A/B on QF_BV/UFNIA;
    - rerun a2r6 on a quiet host;
    - 16.4 F9.

## 11. Refactoring guide: `expr*` instead of `node_id`

### 11.1 Why

In arena2 a node is the expression itself: `node_id{e->get_id()}` names `e`
once `e` is inserted, and `table().get(id) == e`. A `node_id` therefore adds
nothing for consumers. It is a second name for a pointer they could hold
directly, and it costs a column read (`m_exprs[id]`) on every accessor.

Using `expr*` throughout lets consumers use the ordinary AST API (`is_app`,
`to_app`, `get_sort`, `mk_pp`, `expr_mark`, `obj_map`). `rewrite_arena_bridge`
shrinks to `insert`/`original`, and conversions at plugin boundaries go away.
`node_id` stays only as an internal column index inside `arena2_table` and
`rewrite_arena2.cpp`.

### 11.2 Rules for consumers

1. **Handle = inserted expression.** A value of type `expr*` that a consumer
   passes to or receives from the arena must be inserted (`a.contains(e)`).
   - Arena constructors (`mk_app`, `mk_var`, `mk_quantifier`, `import_expr`)
     return inserted expressions.
   - Insert any expression built outside the arena with `import_expr` before
     it reaches another arena call.
   - The invalid handle `node_id{}` becomes `nullptr`, and `n.valid()`
     becomes `n != nullptr`.
2. **Stored term vs. current view.** This is the one semantic trap.
   - `e->get_arg(i)`, `to_app(e)->get_decl()` and `e->get_sort()` read the
     stored term.
   - The arena accessors read the current view:
     - `a.arg(e, i)` is the class representative of the stored child;
     - `a.find(e)` follows replacements and recorded rewrites;
     - `a.get_decl(e)` and `a.num_args(e)` describe `find(e)`.

   Rewriter plugins must keep using the arena accessors wherever they mean
   "the current term". The stored structure is correct only where arena1 read
   a row's own fields, for example the lookahead cost of replaced nodes
   (`arena2_query_lookahead.cpp`, `weight`). Sorts never change under
   replacement, so `e->get_sort()` is always correct.
3. **Lifetime.** The table holds one reference per inserted expression. A
   rollback past an insertion drops it, and the manager may free the
   expression and later recycle its ID.
   - Never keep an `expr*` handle across a rollback that may remove it. This
     is the same discipline as arena1's "discard handles to removed rows".
   - `a.contains(e)` dereferences `e`, so it cannot test a possibly freed
     handle. Code that must survive rollback keeps an `expr_ref`, or records
     `e->get_id()` together with a checkpoint.
   - Debug builds can wrap the handle (`arena2::term`, an `expr*` plus
     `SASSERT(a.contains(e))` on use) during the migration and drop the
     wrapper afterwards.
4. **Maps and sets keyed by node.**
   - `node_set`, `node_vector` and `node_index_map` key by `e->get_id()`.
     IDs are dense in the manager's expression count, so the existing dense
     structures remain correct.
   - Do not key by pointer value: `u_map<...>(uintptr_t)` orders differ
     between runs.
   - `expr_mark` and `obj_map<expr, T>` are acceptable where a structure is
     short-lived. They are not rollback-safe across recycled IDs; see 3.
5. **Ordering.** Every order that compared `node_id::index` compares
   `e->get_id()`: the same values, so the same order. `rewrite_builder::compare`
   and `sort_nodes` already read through accessors and need only the type
   change.
6. **Results of plugin reductions.**
   - `node_id& result` becomes `expr*& result`.
   - The result must be inserted. Arena constructors already guarantee this,
     and the table pins it, so no `expr_ref` is needed until the next
     rollback.
7. **Uses and parents.** `use{node_id parent; unsigned index}` becomes
   `use{expr* parent; unsigned index}`. `parents(e)` returns `ptr_vector<expr>`.
8. **Proof records and the journal** keep `unsigned` IDs internally (they are
   trivially copyable and rolled back by truncation). `get_proof_record`
   reports expressions.
9. **Certified ABI.** Step E is skipped; if it is resumed, packets keep
   numeric node IDs (`e->get_id()`) at that boundary only.

### 11.3 Migration steps

Each step compiles and passes `test-arena2` (both suites and
`arena2_rewriter_diff` on the 10.5 sample with an unchanged result) before
the next begins.

1. **Dual API in `rewrite_arena2.h`.** Add `expr*` overloads of every public
   operation, forwarding to the `node_id` versions via
   `node_id{e->get_id()}` and `get_expr(n)`. No consumer changes yet.
2. **Builder.**
   - Change `rewrite_builder`'s `node_id` uses to `expr*`: `argument_view`,
     `mk_*` helpers, `boolean`, `negate`, numerals and the shared/produced
     sets.
   - This is the main fan-out: every plugin calls the builder.
3. **Plugins.** Change the reducer signatures (`reduce(expr* n, expr*&
   result, ...)`) and their bodies. Mechanical substitutions, in
   `scripts/arena2_port.py` as an optional `--expr-handles` pass over arena2
   files only:

   | From | To |
   |---|---|
   | `node_id x` | `expr* x` |
   | `node_id{}` | `nullptr` |
   | `x.valid()` | `x != nullptr` |
   | `x.index` | `x->get_id()` |

   Then a manual audit of every `get_expr(...)` call: with `expr*` handles it
   disappears. Check each removal against rule 2.
4. **Rewriter, lookahead and query view.** Same substitutions. Change
   `node_set`/`node_vector` signatures to take `expr*` (keyed by ID).
5. **Bridge.** `import_expr(e)` returns `find(e)` as an `expr*`;
   `import_original(e)` returns `e` itself once inserted. Keep the
   imported-original list (10.5) for the rewriter's cache decisions.
6. **Remove the `node_id` API.** Delete the `node_id` overloads from the
   public header and move `node_id` into the implementation. The unit tests
   (`rewrite_arena2.cpp`) switch to `expr*`. The differential test keeps
   `arena::node_id` for arena1 only.

### 11.4 Checks

- Grep gates after step 6, outside `arena2_table.h` and
  `rewrite_arena2.cpp`:
  - no `node_id` in `src/ast/arena2` or in arena2 consumers;
  - no `get_expr(`.
- Rule 2 audit: list every new `->get_arg(`, `get_decl()` and `get_num_args()`
  on arena handles in plugin code, with a one-line justification each, or
  change it to the arena accessor. The differential test against arena1
  catches most mistakes, because a raw read of a replaced child yields a
  stale subterm (as in 10.4 (2)).
- Performance: count accessor calls saved (no `m_exprs` reads) using the
  rewriter-level timings in 10.5, before and after the refactoring.

## 12. Proposal: one link per node, parents rebuilt, height-ordered rewriting

Status: design option (2026-12-26), not implemented. 12.0 states the
bottom-up invariant and the options for enforcing it. 12.1-12.5 develop
option B, which also simplifies the core.

### 12.0 Design change: rewriting applies bottom-up

**Invariant.** When `arena_rewriter` calls a plugin's `reduce(n)`, every child of
`n` is a normal form: `root(arg(n, i)) == arg(n, i)`. It follows that:
- `reduce` reads `arg` directly; it never needs `find` or an argument view;
- a node's `root` link is a complete cache entry: null means not processed,
  itself means normal form, any other node means the rewrite result;
- a rewrite of a child is never missed by its parent, so no rewrite is cut,
  revisited or applied to a stale argument.

**Current state.** `normalize` (`arena2_rewriter.cpp`) is a depth-first post-order
over frames (`enter`, `children`, `revisit`). It reaches the invariant for the
cone it walks. It needs:
- the active-rewrite guard and provisional (not memoized) results for rewrite
  cycles;
- argument views (`rep`) for children replaced outside the walk;
- versions and `invalidate_ancestors` for parents that are not revisited.

External replacements (solve-eqs, value propagation, elim-unconstrained) are not
ordered against rewriting: they redirect edges and dirty ancestors, and
normalization catches up when it next reaches those nodes.

**Options for enforcing the invariant:**

| | A. Depth-first post-order (current) | B. Height banks (12.1-12.5) | C. Hybrid |
|---|---|---|---|
| Order | DFS per root; results revisited on the frame stack | global: shallowest pending node first; one todo vector per height plus a min-heap of non-empty heights | B as the global queue; inside one pop, a short DFS normalizes a result's fresh cone |
| External `replace` | redirects edges (`rep`), dirties ancestors | links the node and schedules its processed parents; they are rebuilt (congruence) when popped | as B |
| Children seen by `reduce` | argument views (`rep`) | immediate children, which are normal forms | as B |
| Rewrite cycles | active-rewrite guard, provisional results | links go to `find(target)`, so a cycle ends in a normal form | as B |
| Core state needed | `rep`, class lists, versions, `dirty`, `recorded` | `root` and query counts only | as B |
| Cost model | lazy: views make costed trials cheap without rebuilding | eager: a replacement rebuilds its live ancestor cone before measuring | as B, fewer heap operations on deep results |

**Recommendation.** Option B, staged (12.5). First, add the banked scheduler over
the current core, so that only the order changes and outputs can be compared
with a2r0. Then remove the state that option A needs.
- Option C is a later optimization if heap traffic is measurable.
- Option A remains the fallback if eager rebuilding makes solve-eqs trials
  slower (12.4 (1)).

**Decision gate.** Adopt option B if all of these hold:
- the native suites pass, after re-baselining any expected forms that change
  because of the order;
- node counts on the a2r0 corpus are equal or smaller in every configuration;
- the solve-eqs configurations are not slower than arena2 with option A
  (round a2r1);
- peak undo bytes and materializations drop.

### 12.1 Idea

Each node has one link, `root`:
- null (`UINT_MAX`): not processed;
- itself: processed, and a normal form;
- another node: rewritten or replaced into that node.

`root` is then the rewrite cache. Expressions are immutable and hash-consed, so
`arg(n, i)` is the expression's immediate child; nothing redirects edges.
Congruence is pushed up by rebuilding parents. When a child is linked away, each
affected parent `p` is rebuilt over the children's `find`s, as the hash-consed
`p'`, and `p` is linked to `p'`. The rebuild is deferred to the time `p` is popped,
not done at link time (section 13).

`arena_rewriter` reduces nodes in order of height (`node_state::depth`, which is
already 1 + the maximum child height). It keeps one todo vector per height and a
min-heap of the non-empty heights, and always pops from the shallowest non-empty
bank. A node is reduced only after every pending node of smaller height has been
processed, so its children are normal forms when `reduce` sees it.

### 12.2 What it removes

The current core emulates arena1's edge redirection: `replace` makes parents that
have not been rebuilt read the new child. That needs:

- `rep`, `class_next`, the class relabel in `replace` (O(class size) per replace,
  the quadratic risk named in 4.1) and `splice_undo`;
- `view` / `view_child`;
- versions: `proof_index`, `origin`, `dirty`, `invalidate_ancestors`,
  `ensure_version`, congruence version records, and `version_term`
  materialization;
- the `recorded` flag, which distinguishes lazy links from redirecting links.

All of these go. Export becomes `get_expr(find(n))`, O(1) and without
materialization. On minigzip predicate_704 (a2r0) that is 110,930
materializations.

### 12.3 Operations

- **`find(n)`.** Follow `root` links to a node whose root is null or itself.
  - Link to `find(target)` at link time, so chains form only when the target is
    linked later.
  - Compress on `find` with journaled `field_undo` writes, or not at all if
    chains measure short.
  - Linking to `find(target)` also breaks rewrite cycles. If `reduce(r)` returns
    `n` and `n` is already linked to `r`, the link is `r -> find(n) = r`, which
    marks `r` as a normal form. This replaces the active-rewrite guard.
- **Pop `n`:**
  - skip `n` if it was removed (rollback) or is already linked to another node;
  - if some child `c` has `find(c) != c`, build `n' = f(find(c_1), ...)`, link
    `n -> n'` with a congruence justification, and schedule `n'`;
  - otherwise, if `root` is null, `reduce(n)`:
    - no change: link `n -> n`;
    - result `r`: link `n -> find(r)`, then schedule `r` and every node of its cone
      whose root is null (stop at processed nodes).
- **Linking `n` to another node** schedules `n`'s live parents that are already
  processed. Unprocessed parents pull the change when they are popped. External
  `replace` (solve-eqs, value propagation, elim-unconstrained) is such a link.
- **Order invariant.** Every unprocessed or relinked node reachable from a
  scheduled node is itself scheduled. Children have smaller height, so they are
  popped first.
  - A result deeper than `n` goes to a later bank.
  - A shallower result goes to a lower bank, which is popped next.
  - The order is therefore not monotone, but the shallowest pending node always
    comes first, and that is all `reduce` needs.
- **Proofs.** A link carries its justification: a rule, an assertion premise, or
  congruence over the children's links. The proof of `n = find(n)` is the
  transitivity chain of links. The proof journal is per link, not per version.
- **Query counts.** As now, linking `n` moves `n`'s query uses to the target
  (`adjust_query`).
- **Scheduler state** (banks, heap, queued bits) is private to `arena_rewriter`
  and not journaled. A pop revalidates the node (`contains`, `root`), so a
  rollback leaves only stale entries, which are skipped.

### 12.4 Risks and audit points

1. **Rebuilding cost.** A `replace` of a variable eventually rebuilds its live
   ancestor cone as new expressions. Section 13 defers this to pop time, so a
   batch of replacements rebuilds each ancestor once, and a rolled-back trial
   rebuilds only what it normalized.
   - Arena1 also re-versions that cone, but lazily: costed solve-eqs and
     lookahead trials count the query through views without materializing.
   - Here a trial must propagate congruences (rebuild) before measuring. Measure
     solve-eqs trial cost first.
2. **Stale children.** Consumers that read `arg` of a node whose children were
   replaced but which has not yet been rebuilt see the old child. This affects
   `value_propagator`, `solve_eqs`, `context_solver` and `elim_unconstrained`.
   They must call `find(arg(...))` or propagate first. Inside `reduce` this
   cannot happen, by the order invariant.
3. **Normalization policy.** DAG-aware costing, `can_flatten`, the
   provisional/memoize distinctions and lookahead are tied to the current
   post-order frames (`normalize`), and must be re-expressed over banks.

### 12.5 Staging

1. Height-banked scheduler in `arena_rewriter` over the current core: change the
   order only, and check the native suites and a2r0 node counts.
2. Link-only core: drop `rep` and the versions, make `arg` the immediate child,
   and rebuild parents when popped (section 13). Audit 12.4 (2).
3. Measure against a2r0/a2r1 (`SEA_MLIR_COMPARE.md`): undo bytes,
   materializations, solve-eqs trial cost.

## 13. Deferring parent rebuilds after replacement

Status: findings and design (2026-12-26), not implemented.

Question: when solve-eqs, value propagation and the other consumers of
`arena2_table` replace an expression by another, must the parents be rebuilt
eagerly, or can rebuilding wait until all replacements of a step are done?

**Short answer: it can wait.**
- No consumer needs the rebuilt parent expressions between two replacements.
- Each consumer needs one of three things in that window:
  - reads through `find`;
  - congruence keys over `find`s of children;
  - an exact cost of the resulting query.
- None of them needs a new `expr`. Rebuilding is needed only:
  - before `reduce` sees a node (its children must be normal forms);
  - before export;
  - for exact cost after simplification.
- If parents are rebuilt once per batch, bottom-up, each affected ancestor is
  rebuilt once with its final children. Eager rebuilding instead costs the
  ancestor cone of every replacement separately.

### 13.1 What the current core does per replace

The current core (option A in 12.0) never builds an `expr` in `replace`, but
`replace_core` (`rewrite_arena2.cpp`) does eager work over the ancestor cone on
every call:

| work in `replace_core` | cost per call | in a batch of k replaces |
|---|---|---|
| `ensure_version(from)`, `ensure_version(to)` | walks the dirty part of both cones and records a congruence version per node | an ancestor that later replaces dirty again is versioned again: up to k times |
| `invalidate_ancestors(from)` | marks the clean part of the ancestor cone dirty; stops at dirty nodes | union of the cones, provided no `ensure_version` cleans them in between; otherwise up to k times |
| class relabel of `from` | O(size of from's class) | merging chains into the same target: O(k^2) |
| `adjust_query`, root slots | O(1) amortized | k |

Expressions are built later, by materialization (`version_term`, export) and by
the rewriter's renormalization of dirty nodes. On minigzip predicate_704 (the
`arena2-pipeline` with `drop_defs`), the run records 110,930 materializations
for 62 substitutions, about 1,800 per substitution. The quadratic patterns are
therefore:
- `ensure_version` interleaved with invalidation of shared ancestors;
- class relabeling.

The expression rebuild itself is already lazy.

### 13.2 What each consumer reads between replacements

| consumer | replacements | reads between replacements | needs rebuilt parents? |
|---|---|---|---|
| `solve_eqs_arena::apply` | a batch: orientation replaces, then one `replace_asserted` per definition, then one `normalize(since)` | `intact` (arg path), `get_candidates` on `find(equation)`, `occurs(variable, term)`, `find`, `proof_version` | no. `occurs` must follow `find` of leaves (13.4); `get_candidates` must read children through `find` |
| solve-eqs costed trials and batched trials (r8) | apply, normalize, measure (`query_view`), rollback | as above, plus the cost of the normalized query | only for the cone that `normalize` pops. Trials rejected by a pre-simplification screen need none (13.3, the virtual view) |
| `value_propagator` | one at a time (`replace`), then `enqueue(result)` and `changed(mark)` | `select` reads `arg` of `find(assertion.node)`; `term()` value-numbers proof versions; `shared` reads `query_uses`; `reduce_node(n)` when `n` is popped | only when a node is popped for `reduce_node`. Fact keys are congruence signatures over `find` (what `term()` computes from versions now) |
| `context_solver` | builds results functionally (`substitute`, `mk_shared_app`, its own memo), then replaces only assertion roots, in a batch | `query_view after` for the cost check | no: its own memo is the rebuild. `query_view` must read through `find` |
| `elim_unconstrained_arena2` | `eliminate(parent, target)` one at a time | `uses(n)`, `query_uses`, `export_expr(arg(parent, j))` for the inverter | the inverter's arguments must be exported through `find` and settled (13.3, `settle`); parents themselves need no rebuild |
| `query_lookahead` | `replace(source, target)`, then `normalize(charge, since)` | the arg path from a root; cost after normalize | as solve-eqs trials |
| `arena2_session` (private-store, bv share) | one replace inside a rewrite loop | the rewriter | as the rewriter: pop order |

Use counts stay sound in the window.
- `adjust_query` moves query uses at link time.
- Before rebuild, two parents that will become congruent are counted separately.
  Counts are therefore upper bounds: they only overstate sharing.
- Consequences:
  - elim-unconstrained's `query_uses(n) == 1` test stays sound, though it may miss
    a candidate until the rebuild;
  - value propagation's `shared` test may over-approximate, which is a heuristic
    difference, not a soundness one;
  - costs measured before the rebuild overstate size, so the cost check settles
    first or uses the virtual view.

### 13.3 Mechanism

Four operations replace eager rebuilding:

1. **Link (O(1)).** `replace(from, to)`:
   - links `from -> find(to)`;
   - moves query uses and root slots;
   - marks `from`'s live, processed parents as pending, in the height banks (12.1).
   - Marking stops at pending nodes, so a batch marks the union of its cones once.
   - In the current core this step replaces `invalidate_ancestors` without the
     interleaved `ensure_version`.
2. **Read through `find`.** Between links, consumers read `find(arg(n, i))`, not
   `arg(n, i)` or an argument view. Provide `arg_find(n, i)` and an `args_find`
   view, and port the reads listed in 13.2. A debug check asserts that `arg` is
   not read on a pending node outside the scheduler.
3. **Virtual view (no allocation).** Value-number nodes by the signature
   (decl, `find` class ids of the children), memoized per batch. This is what
   `value_propagator::term()` computes from proof versions.
   - It gives exact congruence-closed query counts and sizes without building
     expressions, journaling undo or materializing.
   - Use it for:
     - fact keys;
     - `query_view` measurements before simplification;
     - screening costed trials. A trial whose substitution alone, before
       simplification, exceeds the budget by more than the observed
       simplification gain is rejected without rebuilding.
4. **Settle.** Settling rebuilds pending nodes bottom-up: pop the shallowest pending
   node, build `f(find(c_1), ...)`, and link the node to the result. Settle in these
   cases:
   - globally at a batch end (`normalize(since)` in solve-eqs, the rewriter's
     loop);
   - on demand for one cone, `settle(n)`, before export or before a plugin
     reads structure deeper than one level (the elim-unconstrained inverter,
     `export_term` of a definition's `term_node`).

   Each pending node is rebuilt once per settle, because its children are
   settled first (height order). A node that becomes pending again after a
   later link is rebuilt again, but only across settle boundaries, not per
   replacement.

Costs for k replacements with ancestor cones C_1, ..., C_k:

| | eager rebuild per replacement | deferred (link, then settle) |
|---|---|---|
| expressions built | sum of the live parts of all C_i | size of the union of the C_i |
| undo / journal | per rebuilt node per replacement | per link plus per settled node |
| rolled-back trial | its whole cone | only what the trial's `normalize` popped; nothing if screened |
| proof records | a congruence version per node per replacement | one congruence link per settled node; versions not needed (12.2) |

Two shapes show the difference:
- **Star:** k variables under one shared root of size n costs O(k·n) eager vs
  O(n) deferred.
- **Triangular solved form:** solve-eqs's `x_i := t_i`, where `t_i` mentions
  `x_{i-1}`, rebuilds each `t_i`'s users once per batch instead of once per
  earlier definition.

### 13.4 Occurs check and definitions under deferral

The solved terms of a batch are not rebuilt before they are linked: `term_node`
can mention variables that were replaced earlier in the same batch.
- **Cycle safety.**
  - `apply` already orders the chosen candidates topologically, and the phase
    graph rejects cycles (`SOLVE_EQS_DESIGN.md`).
  - The per-item backstop `occurs(variable, term)` must follow `find` of the
    term's leaves, so that `x := f(y)` followed by `y := g(x)` is caught.
  - Linking to `find(target)` (12.3) rejects a self-link.
- **Definitions** keep the unsettled `term_node`. `settle(term_node)` runs before
  the model converter or proof export reads it.
  - Because of the topological order, settling a definition composes the
    earlier substitutions: this is the triangular-to-idempotent conversion that
    legacy `solve_eqs` does with `expr_substitution`, done once.

### 13.5 Proofs

Option A pins proof versions of `from` and `to` in every `replace`
(`ensure_version`), which is the eager per-replacement walk in 13.1. Two ways to
defer it:
- **Within option A:** record the replacement as (`from`, `to`, journal
  position), and build congruence versions only when a proof or `proof_version`
  is requested. `value_propagator::term()` and `apply`'s `proof_version` calls
  move to the virtual view (13.3), so only real proof export pays.
- **With links (section 12):** a link is its own proof step, and congruence is
  recorded once, when a node is settled. No versions exist to pin.

### 13.6 Staging and measurement

1. **D1, current core, small:**
   - add a batch scope (`replace_batch`) that takes the links and invalidates
     once, and runs `ensure_version` once at the scope's end;
   - replace the class relabel with union-find on `rep` (find with journaled
     compression);
   - use the scope in `solve_eqs_arena::apply` and the `context_solver` root
     batch.
2. **D2, reads through `find`:**
   - add `arg_find` and `args_find`, and port the 13.2 reads in solve-eqs
     (`intact`, `get_candidates`, `occurs`), the value propagator (`select`),
     elim-unconstrained and `query_view`;
   - add the debug check on `arg`.
3. **D3, virtual view:**
   - signature value numbering for fact keys, `query_view` counts and trial
     screening;
   - drop `term()`'s dependence on proof versions.
4. **D4, with G2 / section 12:**
   - link-only replace plus pending marks in the height banks;
   - settle at pop, plus on-demand `settle(n)` for export and definitions.

Counters to add to the tactic statistics, and to compare on minigzip
predicate_704 and on the a2r1 `se` round: ancestor visits, class updates,
congruence versions recorded, rebuilt nodes, settles, screened trials and
materializations. The current baseline is 110,930 materializations, 62
substitutions and 15.5 MB peak undo. Add two native regressions that are
quadratic under eager rebuilding: a star (k variables under one shared root)
and a triangular chain. Bound their ancestor-visit and rebuild counters
linearly.

## 14. Plan: legacy theory rewriters as arena2's rule source

Status: plan (2026-12-26), not implemented. Make the rule source configurable:
arena2's own theory rewriters (`arena2_*_rewriter`, ported from arena1), or the
theory rewriters in `src/ast/rewriter` called through their `reduce_app` /
`reduce_eq` entry points. Traversal, sharing, the query, solve-eqs and the
pipeline stay arena2's in both cases, so the experiment separates the engine from
the rule set.

### 14.1 Why this is cheap in arena2

arena2 nodes are hash-consed `expr`s (section 2): a node's id is
`e->get_id()`, and a normalized child is an ordinary `expr`.
- When `reduce(n)` runs, the children are normal forms (12.0). The arguments to
  pass are therefore `get_expr(arg(n, i))`, with no export or copying. Under the
  current core, `arg` reads the argument view; after section 12, it reads the
  immediate child.
- A legacy result is a hash-consed `expr`. `import_expr` inserts only its new
  subterms; existing nodes are found by id.
- Arena1 could not do this without exporting each node and importing each result
  (its `app_reduce` path in `arena2_rewriter.cpp` still does).

### 14.2 What `src/ast/rewriter` provides

| entry point | where | what it covers |
|---|---|---|
| `th_rewriter_cfg::reduce_app(f, n, args, result, pr)` | `th_rewriter.cpp` (private struct) | family dispatch (`reduce_app_core`); basic `=` via `reduce_eq`; bv `ite` and `distinct`; seq Boolean ops and `<=`; push/pull ite; partial-array equality |
| `th_rewriter_cfg::reduce_eq(a, b, result)` | same | dispatch by sort family to `mk_eq_core`, then `extended_bv_eq` (bv2int) and `apply_tamagotchi` |
| `T::mk_app_core(f, n, args, result)` / `T::mk_eq_core(a, b, result)` | `arith_rewriter`, `bv_rewriter`, `array_rewriter`, `datatype_rewriter`, `fpa_rewriter`, `dl_rewriter`, `pb_rewriter`, `seq_rewriter`, `char_rewriter`, `recfun_rewriter`, `ff_rewriter`, `finite_set_rewriter`, `bool_rewriter` | one family each |
| `th_rewriter::reduce_quantifier` | `th_rewriter.h` (public) | DER, unused-variable elimination, pattern rewriting |

All return `br_status`: `BR_FAILED`, `BR_DONE` (the result is a normal form), or
`BR_REWRITE1..3` / `BR_REWRITE_FULL` (rewrite the result again, to that depth).

### 14.3 Two adapters

**L-all: whole dispatcher.**
- Expose `reduce_app` and `reduce_eq` on the public `th_rewriter` (`th_rewriter.h`),
  forwarding to `m_imp->cfg()` without the `rewriter_tpl` traversal. This is a
  small additive change.
- In this mode, `arena_rewriter::imp::reduce_core` calls `th_rewriter::reduce_app`
  for every application, instead of the cross-theory rewriter and the plugin
  registry.
- This is exactly the per-node semantics of `simplify`, including its
  cross-family glue.

**L-family: per-family plugins.**
- `legacy_plugin<T>` implements `rewriter_plugin` over one legacy rewriter `T`:
  - `reduce(n, result)` calls `T::mk_app_core(decl, num_args, args, r)`;
  - `reduce_eq(l, r, result)` calls `T::mk_eq_core`;
  - the rule label is `legacy.<family>`.
- It is registered in place of the arena2 plugin for the selected families. The
  existing `reduce_core` routing applies (equality by sort family, then the
  decl's family).
- `arena2_cross_theory_rewriter` keeps the cross-family glue, so families can be
  mixed. For example, legacy `bv` with arena2 `arith` isolates the contribution of
  the bv rules.

Both adapters map statuses alike:
- `BR_DONE` finishes;
- any `BR_REWRITE*` revisits the result. arena2 normalizes the result's new cone
  completely, which is at least `BR_REWRITE_FULL` (14.6 (3)).
- Proof mode records `trace.rewrite(n, result, rule)`; legacy rewrites return no
  proof object of their own.

### 14.4 Configuration

- **Parameter.** One new parameter in `src/params/arena_params.hpp` (additive;
  arena1 ignores it): `arena_theory_rewriters` (string, default `arena`). Values:
  - `arena`: the current plugins;
  - `legacy`: L-all;
  - `legacy:<families>`: L-family for the listed families, for example
    `legacy:bv,arith`. Family names are the `ast_manager` family names: basic,
    arith, bv, array, seq, char, datatype, datalog_relation, ff, finite_set, fpa,
    pb, recfun.
  - Companion boolean `arena_legacy_quantifiers` (default false): use
    `th_rewriter::reduce_quantifier` instead of `arena2_der_rewriter`.
- **Where it is read.** In `arena_rewriter::imp`'s constructor and `updt_params`.
  A change re-registers plugins and resets the cache, as `register_plugin` already
  does.
- **Component layering.**
  - `rewriter` depends on arena1 (`src/ast/rewriter/CMakeLists.txt`), not on
    arena2, so arena2 could link `rewriter` today. At switch-over (step H),
    `rewriter` may need arena2, and arena2 core must not depend on it.
  - The adapters therefore go in a new component `arena2_legacy` (sources
    `arena2_legacy_rewriter.{h,cpp}`, dependencies `arena2` and `rewriter`).
  - arena2 core gets a provider interface:
    `struct theory_rule_provider { virtual rewriter_plugin* mk_plugin(family_id); virtual br_status reduce_app(...); virtual br_status reduce_eq(...); }`,
    installed through a new `arena_rewriter` constructor argument and set by its
    owners: `arena2-simplify`, `arena2_session` and the simplifiers, which already
    depend on `rewriter`.
  - When `legacy` is selected and no provider is installed, the rewriter fails with
    a clear error; it does not fall back silently.
- **Tactic level.** No new tactics: `(using-params arena2-simplify
  :arena_theory_rewriters legacy)` and the pipeline equivalent.

### 14.5 Experiments (to run later)

| id | setting | question |
|---|---|---|
| X1 | `legacy` with `arena2-simplify` against `simplify` (rw) | Overhead of arena2's traversal and query with identical rules. The outputs should be nearly equal to `simplify`; every difference is either a traversal effect (sharing, flattening, revisits) or an adapter bug. |
| X2 | `legacy` against `arena` (rw) | Value of the arena2 rules (sea-mlir rules, DAG-aware costs) in time and nodes. |
| X3 | `legacy` against `arena` in `se`, `se_lin`, `se_lin_la`, `se_keep` | Whether solve-eqs and lookahead depend on the arena2 normal forms. |
| X4 | `legacy:<f>` for each family f | Per-theory attribution of X2, on the theory corpus groups. |
| X5 | `arena_legacy_quantifiers` | DER and quantifier rewriting parity. |

- **Harness.**
  - `scripts/sea_mlir_compare.py`: a tool `arena2L` (`arena2-` tactics with
    `:arena_theory_rewriters legacy`).
  - `scripts/arena_theory_compare.py`: configurations `arena2L`, `arena2L_se_lin`
    and `arena2L_se_lin_la`.
  - Scatter tables gain rows rw, se, se_lin, se_lin_la, se_keep for `arena2L`
    against `arena2` and against `simplify`.
- **Recording.** Results go to `SEA_MLIR_COMPARE.md` / `ARENA_THEORY_COMPARE.md`
  as rounds `a2L<n>`.
- **Measured per round:**
  - time (geometric mean, more than 50 ms);
  - timeouts;
  - nodes (geometric mean, smaller/larger counts);
  - crashes;
  - rewrite steps and revisits (`arena-pipeline.*` statistics).

### 14.6 Risks and audit points

1. **Policy lost per rule.**
   - arena2 plugins are DAG-aware: they consult query use counts, refuse
     duplicating rewrites and have `can_flatten`.
   - Legacy rules are not, so a legacy rewrite can enlarge a shared DAG.
   - The goal-level "never enlarge" guard (ARENA_THEORY_COMPARE r5) still holds,
     but per-rule decisions do not. X2 node counts measure this.
2. **Lookahead.** Legacy plugins offer no `get_candidates` / `apply_candidate`, so
   `lookahead` and `query_lookahead` see no candidates in legacy families. In L-all
   they see none at all, so `se_lin_la` equals `se_lin` up to arena2 families.
3. **Rewrite depth and termination.**
   - Legacy rules rely on `rewriter_tpl` rewriting a `BR_REWRITEn` result only to
     depth n.
   - arena2 normalizes the whole new cone, which can expose rule cycles that
     legacy avoids.
   - The cycle guard (provisional results; `find(target)` links after section
     12) and `max_steps` bound this. Count crashes and timeouts in X1, and if
     needed honor the depth by marking subterms below depth n as processed
     (`root = self`).
4. **Flattening.** `rewriter_tpl` flattens associative operators before
   `reduce_app` when `flat` is set; arena2 does it in `flat_assoc`. Legacy
   `mk_app_core` must see the same argument shape; otherwise X1 shows systematic
   differences. Audit `bool_rewriter` (and/or), `poly_rewriter` (+, *) and bv
   (bvadd, bvand, bvor, bvxor).
5. **Rewriter state.**
   - Legacy rewriters keep caches keyed by `expr` (seq/regex, arith, recfun
     definitions). They are not rollback-aware, but stay valid because `expr`s
     are immutable; they only keep rolled-back results alive in memory.
   - `recfun` needs its definitions refreshed per goal (`prepare`, as in
     `arena2_recfun_rewriter`).
6. **Parameters.** Legacy rewriters read the `rewriter` module (`flat`, `som`,
   `hi_div0`, `blast_eq_value`, `elim_and`, `sort_store`, ...). Pass the same
   `params_ref` that arena2 plugins get, and the effective `flat_and_or` /
   `order_eq` (`update_basic`). `arena_*` parameters have no effect on legacy
   rules.
7. **Proofs.** Legacy steps are recorded as rewrite steps labelled
   `legacy.<family>`. The arena2_proofs suite runs in both modes; proof checking
   itself is deferred (as for step E).
8. **Solve-eqs plugins and certified plugins are unaffected.** They are separate
   registries; certified plugins remain skipped.

### 14.7 Staging

1. **L1.** Make `th_rewriter::reduce_app` / `reduce_eq` public and add a
   unit test that they equal `th_rewriter::mk_app` on single applications.
2. **L2.**
   - Add the provider interface in arena2 core and the `arena2_legacy` component
     with L-all.
   - Add the parameter, and install the provider in `arena2-simplify`, the
     session and the simplifiers.
   - Native check: run all 13 arena2 suites in both modes. In `legacy` mode,
     syntactic expectations become solver-equivalence checks; a selector
     `arena2_rewriter_legacy` reruns the rewriter suites that way.
3. **L3.** L-family: `legacy_plugin<T>` for each family, with the
   `legacy:<families>` parser and plugin replacement.
4. **L4.** Harness tools and configurations (14.5); run X1 first, since its
   differences against `simplify` validate the adapter.
5. **L5.** Run X2 to X5 as requested, and record decisions here and in 10.1.

**Status (a2t3, 2026-12-26).**
- L-family is implemented as `arena2_legacy_rewriter.{h,cpp}`.
  - It differs from 14.3: `arena2` links `rewriter` directly, without the
    provider component, and calls `mk_app_core` / `mk_eq_core` over exported
    arguments.
  - L-all is not implemented: it needs `th_rewriter.h`.
- X1-X3 results, over the full theory corpus:
  - `legacy` is 0.93x arena2's time in rw: arithmetic 0.65-0.82x, bv 1.10-1.28x
    slower.
  - Output nodes: legacy rules make 3,645 files larger and 998 smaller;
    QF_RDL output is 27% larger.
  - The pipelines are 1.02-1.04x slower, with 80-90 more timeouts.
- Decision: section 15.

## 15. Plan: keep the existing rewriters, patch them with arena2's improvements

Status: plan (2026-12-26), not started.

The direction is to keep the theory rewriters in `src/ast/rewriter` as arena2's
rule source and to stop maintaining a second rule set:

- Rules where arena2 is better are ported into those rewriters.
- arena2 keeps its own bit-vector rewriter (`arena2_bv_rewriter`), the one family
  where its rules are both faster and smaller (a2t3).
- Solving `b + 1 + 2 = 2b` as `b = 3` moves from the rewriter's normal form into
  solve-eqs, so solve-eqs no longer depends on which rule set produced the
  equation.

This changes shared code outside arena2 (`src/ast/rewriter`,
`src/ast/simplifiers`), at the user's request. Every ported rule sits behind a
rewriter parameter whose default keeps `simplify` and the SMT core unchanged.

### 15.1 Evidence (a2t3, legacy rules against arena2 rules)

| family | rw time, legacy / arena2 | nodes, legacy / arena2 | reading |
|---|---:|---:|---|
| arith (QF_RDL, LIA, LRA, IDL, NIA, NRA) | 0.65-0.82 | 0.92-1.27 | Legacy rules are cheaper, but arena2's normal form is smaller in difference logic and LRA. Port the normal form, not the engine. |
| bv (QF_BV, ABV, UFBV) | 1.10-1.28 | 0.92-1.06 | arena2 is faster. Keep `arena2_bv_rewriter`. |
| basic / UF / arrays / DT (QF_UF, AX, DT, UFDT, AUFLIA) | 0.89-1.02 | 1.000 | No measurable difference; use the legacy rules. |
| strings (QF_S, SLIA) | 0.96-1.04 | 0.81-0.89 | Legacy output is smaller. Use the legacy rules. |
| pipelines (se_lin, se_lin_la) | 1.02-1.04, about 85 more timeouts | 1.02-1.03 | solve-eqs depends on arena2's normal form (15.4). |

### 15.2 Target configuration

- `arena2_theory_rewriters` gains a value `mixed`: legacy rules for every family
  except `bv`, and arena2's bv plugin for `bv`. `mixed` becomes the default once
  15.6's gates pass.
- arena2's cross-theory glue stays: lookahead candidates, `can_flatten` and the
  DAG-aware guards.
- **Candidate generators are separate from rules.** `rewriter_plugin` currently
  provides both `reduce` and `get_candidates` / `apply_candidate` (lookahead).
  - Split it into a rule source (legacy or arena2) and a candidate provider,
    which is always arena2's.
  - Then `se_lin_la` keeps arena2's arithmetic and Boolean lookahead candidates
    with legacy rules (risk 14.6 (2)).
- `arena2_{basic,arith,array,datatype,seq,fpa,pb,char,...}_rewriter` become dead
  code once `mixed` is the default. Delete them after step H, keeping their
  native tests as equivalence tests against the legacy rules.

### 15.3 Finding the rules to port: shadow comparison

Code reading alone does not tell which arena2 rules carry the node and time
differences, so the inventory is measured.

- **Shadow mode.** A new parameter `arena2_rule_shadow` (default off), arena2
  only.
  - On each `reduce(n)` in a non-bv family, run both the arena2 plugin and the
    legacy `mk_app_core` / `mk_eq_core` on the same normalized children. These
    are the same `expr`s (14.1).
  - Keep arena2's result, and record (arena2 rule label, legacy status, size of
    each result, whether the results are identical).
- **Report.** A per-rule table: firings, the share with legacy `BR_FAILED`, total
  node delta, and corpus logics.
  - Rank the rules by node delta times frequency.
  - Collect it over the theory corpus with one focused run of the arithmetic and
    Boolean logics, under 10,000 runs.
- **Candidates already visible in the code** (to confirm or drop by measurement):

| arena2 rule (file) | legacy counterpart | port target |
|---|---|---|
| Comparison normal form split by sign: `sum(pos) op sum(-neg) + bound`, no `-1` multipliers, so `x = y`, `x <= y`, `x = y + z` keep their size (`arena2_arith_rewriter.cpp` `comparison`) | `arith_rewriter::mk_le_ge_eq_core` with `arith_lhs` / `gcd_rounding` moves all terms left, adding `(* -1 x)` | new parameter `arith.split_sign_cmp` in `arith_rewriter`/`poly_rewriter` |
| Monomial merge and pair factoring hashed over whole-cone structure (`collect`, `term_index`, `arena2_factor_rewriter`) | `poly_rewriter::mk_add` sorting merge; no shared-factor extraction | performance port to `poly_rewriter`, only if shadow timing shows a gap |
| Value-ITE comparisons: an equality of `ite` trees whose leaves are values becomes a Boolean over the conditions, bounded to two leaf pairs (`basic` `ite_values_fit`); `(a = b) = a` becomes `b` | `bool_rewriter::mk_eq_core`, `push_ite` (unbounded or off) | `bool_rewriter` with a bound parameter |
| Junction absorption after flattening (a complemented literal inside an opposite junction); xor parity folding that does not introduce a new equation | `bool_rewriter::mk_and/or_core`, `mk_xor` | `bool_rewriter` |
| Swapped repeated ITE arms, guarded by size | `bool_rewriter::mk_ite_core` | `bool_rewriter` |
| Arithmetic special comparisons, division, power and transcendental folding (`special_comparison`, `division`, `power`) | mostly ported from legacy | audit only; port differences found by shadow mode |

### 15.4 Linear solving in solve-eqs

**Problem.** Today `b + 1 + 2 = 2b` reaches solve-eqs as `b = 3` only because
arena2's bv rewriter isolates `b`:
- `reduce_eq` in `arena2_bv_rewriter.cpp` normalizes `c*t = y` with odd `c` to
  `t = c^-1 y`.
- The legacy bv rules produce `(= (bvmul #xff b) #xfd)`, and the arithmetic
  rules give a similar sign-normalized sum.
- solve-eqs extracts candidates along invertible paths from one side of the
  equation, `bv_solve_eqs::get_candidates` and the legacy `extract_eqs.cpp`.
  - A variable that occurs on both sides fails the occurs check, as in
    `b + 3 = 2b`.
  - A candidate below a numeral multiple gives an unsimplified right-hand side.
- So the pipeline's strength depends on the rule set (a2t3's extra timeouts).

**Design.** A linear extractor, `linear_solve`, shared by the arena2 bv and arith
solve-eqs plugins (`arena2_solve_eqs_plugin.cpp`,
`arena2_solve_eqs_theory_plugins.cpp`):

1. **Linearize.** For an equation `l = r` of bv or arithmetic sort, compute
   `L = l - r` as `sum c_i * a_i + k` over atoms `a_i`.
   - Atoms are the maximal non-linear subterms: anything that is not `+`, `-`,
     unary minus, a numeral, or multiplication by a numeral.
   - Atoms are merged by `expr` id, so `b` on both sides combines: `b + 1 + 2 - 2b`
     gives `-1*b + 3`.
   - Coefficients are reduced modulo `2^w` for bv.
   - Linearizing is bounded by a term budget, like `linear_bv`.
2. **Choose solvable atoms.** An atom `x` with coefficient `c` qualifies if:
   - `x` is a variable that solve-eqs may eliminate (`is_variable`, not frozen);
   - `c` is invertible: odd for bv; nonzero for reals; ±1 for integers, or
     divisible into every other coefficient and `k`;
   - `x` does not occur inside any other atom `a_j`. This is the occurs check,
     restricted to the other atoms' cones. It can use the reachability
     summaries of `SOLVE_EQS_DESIGN.md`; coefficients need no check.
3. **Solution.**
   - bv: `x = c^-1 * (-(L - c*x))`.
   - Arithmetic: `x = (-(L - c*x)) / c`.
   - The right-hand side is built directly in linear normal form: constants
     folded, coefficients merged, numeral multiples of atoms. So `b + 1 + 2 = 2b`
     yields `b = 3` with either rule set and needs no further rewrite to be
     ground.
4. **Candidate generation.**
   - `linear_solve` candidates are added beside the existing path candidates,
     with the same `priority::theory` and the existing cost model and trials.
   - The path extractor still covers non-linear invertible paths (`bvxor`,
     `bvnot`, nested subtraction).
   - Candidates are deduplicated per (equation, variable).
5. **Proofs.** The step `l = r` ⇒ `x = t` is justified by a rewrite of `l = r` to
   `x = t`.
   - Record it as a rewrite step labelled `solve-eqs.linear`.
   - For proof checking, emit the linear-arithmetic certificate (the coefficient
     vector and inverse) as the step's hint.
6. **Legacy solve-eqs.**
   - Port the same extractor into `extract_eqs.cpp` (`bv_extract_eq`,
     `arith_extract_eq`) behind `solve_eqs.linear` (default off).
   - The `solve-eqs` simplifier and tactic then gain it too; their current
     `solve_add` / `solve_mul` are its special cases.

Tests:
- `b + 1 + 2 = 2b` and the arithmetic analogue `x + 1 + 2 = 2x`;
- an odd coefficient across both sides;
- an integer case with a non-unit coefficient that must not be solved;
- the occurs-check case `x = f(x) + 1`;
- a frozen variable.

Run each in `arena2` and `mixed` modes, in `test-arena2` (`arena2_solve_eqs`
suite), and in `src/test/simplifier.cpp` for the legacy port.

### 15.5 DAG awareness in the existing rewriters

Several arena2 rules are good only because they consult sharing. For example:
"a shared `ite` stays in the query, so accept only a result no larger than the
equality", and `single_use(lhs)` before narrowing a sign extension. The legacy
rewriters have no use counts. Porting the rewrite without its guard would make
it a DAG-enlarging rule (14.6 (1)).

- **Interface.** A small optional interface, set on a rewriter and also
  reachable from `th_rewriter`:
  `struct rewriter_sharing { virtual bool is_shared(expr* e) const = 0; }`,
  installed with `set_sharing(rewriter_sharing*)` on `bool_rewriter`,
  `arith_rewriter` / `poly_rewriter` and `seq_rewriter`.
- **Default (nullptr).** The current legacy behavior.
- **arena2's legacy adapter.** It implements the interface from the query's use
  counts (`single_use`), so a ported rule makes the same decision as in arena2.
- **Guarded rules.** Ported rules with a sharing guard fire only when a sharing
  oracle is installed, so `simplify` is unaffected unless it opts in.

### 15.6 Staging and gates

| step | change | where | validation |
|---|---|---|---|
| R0 | Shadow mode and per-rule report (15.3); rank the rules to port | arena2 only | report over a focused arith + Boolean run (< 10K runs) |
| R1 | `linear_solve` in the arena2 bv and arith solve-eqs plugins (15.4 1-5) | arena2 only | new `arena2_solve_eqs` tests; focused `arena2_se_lin`, `arena2L_se_lin` on QF_BV, QF_LIA, QF_LRA, QF_IDL, QF_UFBV. Gate: `arena2L_se_lin` timeouts no worse than `arena2_se_lin` in a2t3. |
| R2 | Split rule source from candidate provider; add the `mixed` rule-source value | arena2 only | `se_lin_la` unchanged in `arena` mode; `mixed` keeps lookahead candidates |
| R3 | `rewriter_sharing` interface; arena2 adapter installs it | `src/ast/rewriter` (additive) | `simplify` outputs byte-identical with no oracle (focused `simplify` rerun, node and output hashes) |
| R4 | Port the arithmetic rules: `arith.split_sign_cmp`, then the R0-ranked rules | `arith_rewriter`, `poly_rewriter` | `src/test` arith rewriter tests; shadow report shows the node delta closed; focused `mixed` round on arithmetic logics |
| R5 | Port the Boolean / ITE rules with sharing guards | `bool_rewriter` | same, on QF_UF, QF_AX, QF_UFLIA, QF_ABV |
| R6 | Port the linear extractor into `extract_eqs.cpp` behind `solve_eqs.linear` | `src/ast/simplifiers` | `solve-eqs` tests; focused `simplify`+`solve-eqs` sanity check |
| R7 | Make `mixed` the default; convert arena2 rewriter suites to equivalence checks; mark `arena2_*_rewriter` (non-bv) for deletion at H | arena2 | full round (every fifth measurement round) |

Gates for making `mixed` the default (R7), against the arena2 rules in the same
round:
- rw time at most 1.00x and nodes at most 1.01x overall, and no logic worse than
  1.10x in time;
- `se_lin` / `se_lin_la`: no additional timeouts and time at most 1.00x;
- `simplify` unchanged when the new parameters are off;
- all `test-arena2` suites pass;
- a `(check-sat)` soundness sample shows no sat/unsat disagreements.

### 15.7 Risks

1. **Shared-code impact.** Every port is parameter-gated, default off. Until it
   is deliberately enabled for `simplify`, the SMT core and `simplify` keep
   their current normal forms; the R3 byte-identical check enforces this.
2. **Normal-form coupling.** arena2's solve-eqs, linear (`arena2_linear_bv`) and
   lookahead assume arena2 normal forms. R1 and R2 remove the known dependencies;
   R0's shadow report and the R7 pipeline gate catch the rest.
3. **Performance attribution.** Part of the arithmetic rw gap against `simplify`
   is arena2's driver, not its rules (arena2L is still 5.0x on QF_RDL). Porting
   rules does not close that part; it remains the subject of the scheduled
   driver work (per-goal setup, export/import per call).
4. **bv split.** Keeping only arena2's bv rules leaves cross-family terms
   (`bv2int`, `int2bv`, bv inside arrays) where legacy arith or array rules
   meet arena2 bv normal forms. The cross-theory glue and R0's shadow report on
   QF_ABV / QF_AUFBV cover this.

## 16. Plan: profile and narrow the most expensive arena2 rewrites

Status: P0/P1 done in round a2p1 (2026-12-26; `ARENA_THEORY_COMPARE.md`, section
a2p1). The P3 decision is F4+F7 first, then F3, F6 and F1; section 12's
scheduler is deferred.
- Rewrite phase 87%; plugin reduce is 49% of the total, the engine about 38%.
- On IDL, 99.99% of arith calls return `BR_REWRITE*`, and revisits are 43% of
  visits. One atom costs 10 reduce calls.
- 34% of reduce calls are `BR_FAILED`, mostly basic and datatype on UF/DT.
- Under the 18-worker load, arena2 slows 3-14x against `simplify`'s 2-4x
  (allocation bound).

F4 is done (a2t5, measurement round k=1).
- Comparisons and `-` results rendered over normalized monomials, and numeral
  results, are `BR_DONE`. `+` and `*` keep `BR_REWRITE_FULL`, because `sum()`
  factors and `product()` distributes.
- A same-load A/B gives 0.81x on QF_IDL/QF_RDL, with identical outputs.
- The parameter `arena2_arith_done` keeps the old behavior available.
- Since load confounds cross-round ratios, later fix rounds use the
  `arena2_base` / `arena2_variant` A/B configurations of
  `arena_theory_compare.py`.

Engine step timers and flatten-once are done (a2t6, measurement round k=2).
- `:arena2_profile` also reports per-operator reduce cost and
  `arena2.engine.{enter,children,rebuild,reduce,finish}-ms`. Plugin reduce is
  only 16-41% of the rewrite phase on the costliest files.
- `rebuild` dominated chain-heavy files (ParallelPrefixSum, skdmxa): each chain
  link was flattened before the top flattened the whole chain again (quadratic).
  Links are now rebuilt unflattened (`arena2_flatten_once`, default true).
- The same-load A/B gives 0.91x on eight logics, 0.77x on QF_RDL files over
  50 ms. Next: arith `-` (F7) and binary `distinct`, which dominate `reduce`
  on jobshop50 and vlsat3.

Option snapshots, small numerals and atom differences are done (a2t7, k=3).
- Generated parameter getters scan parameter lists per call; arith and basic
  now read snapshot fields. Small integral numeral declarations are cached.
  `(- x y)` over atoms is built directly (`arena2_sub_atoms`).
- 0.93x on files over 50 ms, identical outputs. Node construction (hash-consing
  plus arena insertion, about 0.5 us per node) is now the floor for `-` and
  comparisons. The next step is to avoid materializing intermediate linear terms:
  comparisons collect `-`/`+` children directly instead of normalizing them first.

Binary `distinct` is final over uninterpreted terms (a2t8, k=4).
- On vlsat3 (QF_UFDT/QF_DT), each `(distinct (u p) (u q))` was rewritten to
  `not (=)`, and both nodes were revisited with failing reduces. The result is
  now `BR_DONE` when no theory `reduce_eq` can apply (`arena2_distinct_done`).
- 0.84x on files over 50 ms, identical outputs. Next: F3, the no-rule fast path
  (`cross.reduce` fails on every node; engine overhead around `config.reduce`).

The goal is to narrow arena2's rewriting (rw) gap against `simplify` where it is
largest. Profiling comes first: the cost is not necessarily in the theory rules.
It may come from how arena2's engine schedules and repeats rewrites, which
section 12 (bottom-up, height-ordered rewriting) addresses separately. This
section decides, from measurements, which costs belong to section 12, to section
15 (rule ports), or to the driver and per-goal overhead.

### 16.1 Targets

Rows from the a2t3 table "Rewriting time ratio against `simplify` by logic"
(`ARENA_THEORY_COMPARE.md`, section a2t3): geometric means of the time ratio,
with the nodes ratio in parentheses.

| logic | files | arena2 / simplify | arena2L / simplify | reading |
|---|---:|---:|---:|---|
| QF_RDL | 252 | 7.72 (0.695) | 5.00 (0.884) | Legacy rules reduce the gap to 5.0x only; most of the cost is outside the rules. |
| QF_IDL | 500 | 6.57 (0.850) | 5.30 (0.908) | same |
| QF_UFIDL | 500 | 4.97 (0.740) | 4.65 (0.723) | Rules hardly matter. |
| QF_LRA | 500 | 4.73 (0.934) | 3.87 (0.956) | Rules about 20%, engine the rest. |
| QF_UFDT | 177 | 4.48 (0.556) | 3.97 (0.556) | No arithmetic; engine and per-goal cost. arena2 output is 44% smaller. |
| QF_LIA | 460 | 3.56 (1.020) | 2.53 (0.941) | Rules about 30%. |
| QF_UFBV | 500 | 3.07 (0.840) | 3.38 (0.888) | bv rules are already arena2's best (15.1). |
| QF_UFLRA, QF_UFLIA | 1,000 | 2.95, 2.55 | 2.74, 2.08 | |
| **all** | 9,894 | 2.34 (0.916) | 2.17 (0.911) | Per-goal median 2.5 ms against 0.4 ms (a2t3, 18 workers). |

Two observations frame the plan:
- **Changing the rules removes at most a third of the arithmetic gap.** On
  QF_RDL/IDL/UFIDL/UFDT, arena2 with `simplify`'s own rules (arena2L) is still
  4-5x slower than `simplify`.
- **Small goals dominate the geometric mean,** so per-goal fixed cost matters as
  much as asymptotic cost.

The r1 profile of arena1 on QF_IDL `15.1.schur.lp`
(`ARENA_THEORY_COMPARE.md`, "Profiles behind the plan") is the prior. It showed:
- normalization 64%, of which `reduce_core` was only 33%; the rest was
  traversal and transaction bookkeeping;
- goal import 17%;
- vector reallocation 9%;
- teardown 4%;
- about a quarter of samples in heap and page-fault code.

### 16.2 Cost hypotheses to test

| id | hypothesis | engine or rules | counter or profile evidence |
|---|---|---|---|
| H1 | Per-goal fixed cost: plugin registry construction, parameter reads, table sizing, teardown | engine (driver) | time with an empty goal; phase timer `setup`/`teardown` |
| H2 | Goal import (`import_expr`) and export visit every node through hash lookups | engine | phase timers `import`/`export`; nodes imported |
| H3 | Traversal bookkeeping: frames, argument views (`rep`), versions, `invalidate_ancestors`, undo journal | engine; section 12 removes most of it | frames pushed, view reads, version bumps, ancestors invalidated, journal bytes |
| H4 | Repeated work: a node reduced more than once (revisits after `BR_REWRITE*`, provisional results, renormalization after `replace`) | engine scheduling (section 12) | reduce calls per distinct node, revisits, provisional results |
| H5 | Wasted reduce calls: `reduce` called on nodes no rule can change (constants, uninterpreted applications, comparisons already in normal form) that return `BR_FAILED` after work | rules and dispatch | `BR_FAILED` share per family and per decl kind; time per `BR_FAILED` call |
| H6 | Arithmetic normal form recomputed on atoms already in normal form (`collect` / hash / sort / render, then compare with the input): in IDL/RDL nearly every atom is `x - y <= k` | rules (arith) | time per comparison call; share whose output equals the input |
| H7 | Junction normalization (and/or flattening, sorting, identity index): 13% in r1 | rules (basic) | time per junction call; arguments per call |
| H8 | Allocation: per-monomial vectors, frame vectors, `expr_ref` churn | both | heap samples in the profile; allocation counters |
| H9 | Goal-level size guard and measuring ("never enlarge", r5) | engine | phase timer `measure` |

### 16.3 Profiling steps

**P0. Select files.**
- From `a2t3.jsonl`, for each target logic (16.1), take:
  - the three files at the median of the arena2/simplify time ratio;
  - the three files with the largest absolute excess (arena2 time minus
    `simplify` time).
- Add one empty-goal file and one control from QF_BV, about 40 files in total.
- Record the list in `files\arena2_profile_set.txt` (session) and in the round
  section.

**P1. Counters and phase timers.** These are arena2-only, behind a parameter
`arena2.profile` (default false) so the timing runs keep their cost.
- **Phase wall-clock:** `setup`, `import`, `normalize`, `export`, `measure`,
  `teardown`, using `stopwatch` around each phase in `arena2-simplify`.
- **Engine counters:**
  - reduce calls, distinct nodes reduced, and reduce calls per distinct node;
  - revisits, provisional results and frames pushed;
  - argument-view reads, version bumps and ancestors invalidated;
  - journal bytes and `mk_app` calls.
- **Rule attribution:**
  - time and calls per plugin family and per decl kind;
  - status breakdown (`BR_FAILED` / `BR_DONE` / `BR_REWRITE*`);
  - the share of calls whose result equals the input.
- **Comparison with `simplify`:** its `rewriter` steps (`num_steps`) on the same
  files, so reduce calls can be compared directly.
- **Output:** the counters are printed with `-st`. A script tabulates them per
  file against `simplify`'s time.

**P2. Sampling profile.**
- A RelWithDebInfo build in a separate directory (`build-prof`). Do not overlap
  it with timing runs.
- Windows: VSDiagnostics/xperf, as in r1. WSL: `perf record -g` on the Linux
  build.
- Goals under 10 ms are profiled by repeating `(apply arena2-simplify)` 200 times
  in one script over the same assertions, so samples accumulate. The repetition
  must not change behavior: each `apply` builds a fresh arena.
- Report inclusive and exclusive shares in these buckets:
  - engine scheduling and bookkeeping (`normalize`, frames, views, versions,
    journal, query maintenance);
  - plugin `reduce` by family;
  - builder (`mk_*`, hash-consing);
  - import/export;
  - measure;
  - allocator and kernel.

**P3. Attribution table and decision.** Map each hotspot to one remedy:

| if the dominant bucket is | then | where |
|---|---|---|
| revisits, provisional results, views, versions, `invalidate_ancestors` (H3, H4) | the height-banked scheduler: section 12.5 step 1 behind `arena2.schedule={dfs,height}`, then the link-only core | section 12, section 13 |
| fixed per-goal cost, import/export, measure (H1, H2, H9) | driver fixes F1, F2, F8 (16.4) | arena2 driver |
| `BR_FAILED` or identity results (H5, H6) | fast paths F3, F7 (16.4) | dispatch and arith plugin |
| one family's rule cost with larger output | rule port or rule-source choice | section 15 |
| junctions, allocation (H7, H8) | F5, F6 | basic plugin, builder |

### 16.4 Candidate fixes (selected by P3, one per scheduled round)

- **F1. Per-goal setup.**
  - Construct the plugin registry once per tactic instance and reset it per goal.
  - Read parameters once into plain fields; r1 found `params::get_bool` at 3% on
    a hot path.
  - Register only plugins for the families present in the goal.
  - Size tables from the goal's node count.
- **F2. Import.** arena2 nodes are hash-consed `expr`s, so import should be one
  pass over new `expr` ids into id-indexed vectors with no hash lookups, pre-sized
  by the goal's maximum `expr` id.
- **F3. No-rule fast path.** Keep a per-`func_decl` memo "no rule can apply". This
  covers uninterpreted functions, constants and constructors without rules. Such
  nodes are marked normal forms (`root = self`) without calling `reduce`, which
  targets the QF_UF/UFDT/UFIDL overhead.
- **F4. Bounded revisits.**
  - A `BR_DONE` result is final.
  - `BR_REWRITE1`/`2` renormalize only to that depth, as in `rewriter_tpl`
    (14.6 (3)).
  - A result that equals an already normalized node is linked, not re-entered.
  - Subsumed by section 12 if that is adopted first.
- **F5. Junctions.** If the arguments are already sorted and free of duplicates
  (settled nodes, `is_settled`), return `BR_FAILED` without building the identity
  index.
- **F6. Allocation.** Reuse per-plugin scratch buffers (monomial factor vectors,
  frame stacks) across calls instead of allocating per call.
- **F7. Difference-logic fast path (RDL/IDL).**
  - Recognize atoms `x - y op k`, `x + (* -1 y) op k`, `x op y + k`,
    `x op k` with unit coefficients.
  - Check canonicity directly (operand order, constant placement, strictness
    for integers) without `collect`/hash/sort/render.
  - Return `BR_FAILED` when the atom is already canonical, and canonicalize
    directly otherwise.
  - This also applies to `arith_rewriter` under section 15 (R4) if it shows the
    same cost there.
- **F8. Measure.** Maintain goal size incrementally from the rewrite steps
  instead of re-measuring the whole goal for the "never enlarge" guard.
- **F9. Drop `arena2_table::link::count`.** Done in round N1 (19.3). The field cached the length of a
  node's use list (its in-degree in the table, not `num_children`), so it is
  redundant with walking `parents(n)`.
  - No production code reads it. Only `src/test/arena2_table.cpp` (via
    `num_uses`), `check_structure()` and an `SASSERT` in `shrink()` do. Sharing
    decisions use `rewrite_arena`'s `query_count` instead.
  - It still costs one increment per argument in `insert` and one decrement in
    `shrink`, and 4 bytes per id slot in the id-indexed `m_parents` column.
  - Change:
    - `link` keeps only `first`, or `m_parents` becomes an `unsigned_vector`.
    - `num_uses` walks the list, or is removed and the unit test counts
      `parents(n)`.
    - `check_structure()` compares the walked length against the recomputed
      counts.
    - Update invariant 3 in section 3.2.
  - Gates: `test-arena2`, including the `arena2_table` suite, and a plain timing
    check on import-heavy files (k71, tempo). Expect a small gain; count it only
    if it is above the same-binary noise floor (a2t24: 0.976).

### 16.5 Measurement and gates

- **Profile rounds.** P1 and P2 are one scheduled round. Counters are recorded in
  the round section, with no timing campaign.
- **Fix rounds.** Each fix is a focused round under the 10,000-run budget:
  - logics: QF_RDL, QF_IDL, QF_UFIDL, QF_LRA, QF_UFDT, QF_LIA, plus QF_BV as
    control (about 2,900 files);
  - reruns `arena2`, and `arena2L` if the change affects the legacy path (about
    5,800 runs);
  - `simplify`/`arena` baselines come from the last full round.
- **Each round reports:**
  - per-logic arena2/simplify ratios against the a2t3 baseline;
  - the P1 counters on the profile set (reduce calls per node, phase shares);
  - nodes, which must not grow.
- **Gates for keeping a fix:**
  - no logic slower by more than 2%;
  - total nodes unchanged or smaller;
  - all 13 `test-arena2` suites pass;
  - outputs unchanged except where a rule intentionally changes.
- **Targets for this plan:**
  - QF_RDL and QF_IDL at most 3x `simplify`;
  - all logics together at most 1.5x;
  - median per-goal time at most 2x `simplify`'s.

### 16.6 Relation to section 12

- Section 12 changes scheduling order and the core state. This section measures
  first and uses section 12 only where scheduling is the measured cost (H3, H4).
- If P1 shows more than one reduce call per distinct node on the targets, or P2
  attributes more than 30% to traversal bookkeeping, then 12.5 step 1 (the
  banked scheduler over the current core, `arena2.schedule=height`) is the next
  round. It is measured with the same counters as an A/B test against `dfs`.
- Otherwise the driver and fast-path fixes (F1-F3, F7) come first. They are
  independent of the core and remain useful after section 12.

## 17. Plan: arithmetic costs and candidates for lookahead

### 17.1 Current state

Lookahead already has the structure arithmetic needs, but arithmetic contributes
nothing to it.
- **How trials are scored.**
  - `lookahead_rewriter::select` normalizes each candidate a plugin offers
    (`get_candidates` / `apply_candidate`).
  - `measure` scores the result by the tuple `(gates, nodes, edges)` over
    hash-consed shapes, and the smallest score wins, provided a replay
    reproduces it.
  - `query_lookahead` and solve-eqs (`arena2_solve_eqs.cpp`, `arena2_session.cpp`)
    score with the same `query_cost::weight`.
- **Gate prices are bit-vector only.** `bvmul` costs width?, `bvadd`/`and`/`or`/`xor`
  cost width per extra argument, and `=` over bit-vectors costs width. Sea-style
  effective widths (`gate_estimate` in `arena2_linear_bv.cpp`) refine this:
  constant bits are free.
- **Only `bv_rewriter` offers candidates.**
- **Consequence for arithmetic:**
  - Every arithmetic node has gate cost 0, so the tie-break on nodes and edges
    decides.
  - Arithmetic choices are fixed globally by options (`som`, `hoist_mul`,
    `arith_eq_isolate`, `push_ite_arith`, `factor`, `mul_to_power`), not per
    occurrence.
  - Solve-eqs cannot tell that eliminating `x := y*z` turns every linear atom over
    `x` into a nonlinear one.

### 17.2 Cost model: linear is cheap, products of unknowns are expensive

This is the analogue of the bit-blast estimate.
- **Solver cost.** For the arithmetic solvers, the dominant cost is the number of
  distinct nonlinear monomials, and their degree.
  - The simplex works on linear rows over atoms.
  - Each distinct product of two or more non-constant factors becomes a
    monomial variable for nla/nlsat. Every occurrence of a variable inside such
    a monomial creates tangent, order and sign lemmas.
  - Division, `mod` and `to_int` by non-numerals, and transcendental functions,
    are worse again.
- **Add a tier `arith` between `gates` and `nodes`.** The cost tuple becomes
  `(gates, arith, nodes, edges)`. Like `gates`, `arith` is priced once per
  distinct hash-consed shape (one monomial variable per distinct product):

| node | `arith` price |
|---|---|
| `+`, `-`, unary `-`, numeral-times-term, comparisons, `to_real` | 0 (linear; covered by nodes/edges) |
| `*` with d >= 2 non-numeral factors (after flattening) | `W_nl * (d - 1)`; d counts multiplicity, so x*x*y has degree 3 |
| `^` with a non-numeral base and numeral exponent k >= 2 | `W_nl * (k - 1)` |
| `div`/`mod`/`rem` by a nonzero numeral (Int) | `W_div` (one auxiliary variable and its bounds) |
| `/`, `div`, `mod` by a non-numeral; `^` with a non-numeral exponent | `W_nldiv` (larger than `W_nl`) |
| `to_int`, `is_int` | `W_div` |
| transcendental functions, irrational algebraic numerals | `W_trans` (largest) |

- **Effective degree.** This is the analogue of the effective width, where constant
  bits are free: a factor whose value set is known to be small does not raise
  the degree.
  - Numerals and terms known to be constant count 0.
  - A 0/1-valued factor counts 0, because the product is linear per case:
    `(ite c 1 0)`, `to_real` of such a term, or a variable with bounds `[0,1]`
    from the bound tracker in section 15/R3.
  - `(* x (ite c 1 0))` is the linear `(ite c x 0)`.
  - Do not trust names: decide 0/1-valuedness from the node's structure or from
    proved bounds.
- **Weights.** Start with `W_nl = 64`, `W_div = 16`, `W_nldiv = 256` and
  `W_trans = 1024`, then tune by measurement (17.5).
  - Pure linear queries price at 0, so their decisions stay with nodes/edges,
    as today.
  - Mixed bit-vector/arithmetic queries (bv2int, int2bv) add both tiers into
    one `gates` sum with these weights. A first experiment keeps separate tiers
    with bit-vector gates first.

### 17.3 Arithmetic candidates

Each candidate is offered only when its trigger shape is present, so linear inputs
pay one kind check per node and no trial. The lookahead keeps a candidate only
when its normalized result lowers the cost. This replaces global switches with
per-occurrence choices; the global options stay as defaults.

| id | trigger | candidate | what can win |
|---|---|---|---|
| A0 | `*` with a sum factor and a non-numeral cofactor (`som` off) | distribute | cancellation: `(- (* x (+ y 1)) (* x y))` becomes `x` (nonlinear count 2 to 0) |
| A1 | `+` whose monomials share a non-numeral factor (`hoist_mul` off) | hoist the common factor | `x*y + x*z + x*w` becomes `x*(y+z+w)`: 3 monomials to 1 |
| A2 | `*` with an `ite` factor whose branches are numerals or linear | push the product into the `ite` (per occurrence, unlike global `push_ite_arith`) | `(* x (ite c 1 0))` becomes `(ite c x 0)`; `(* x (ite c 2 3))` becomes linear per branch |
| A3 | `^` with a numeral exponent and a sum base | expand / keep | expansion wins when terms cancel against siblings |
| A4 | `(= (* f1..fk) 0)` or `(= (* f1..fk) c)` | case split `(or (= f1 0) ...)` (existing `zero_product`), or isolate when `fi` is linear and the rest is constant | removes the monomial |
| A5 | an `=`/`<=` over a linear sum | isolate form against split form (`arith_eq_isolate`) | breaks ties by nodes/edges and sharing (the a2t11/a2t13 sharing cuts) |
| A6 | Int `div`/`mod` by a numeral inside a linear sum | keep, or rewrite to the `(+ (* k (div x k)) (mod x k))` identity when the sum cancels `x` | removes the `div`/`mod` pair |

A0 and A1 are inverses. Offer both only when both are enabled, and let the cost
decide. The tie-break on nodes prevents ping-pong because the losing form is never
committed.

### 17.4 Where the costs are used

1. **Local lookahead** (`lookahead_rewriter`): a new
   `arith_rewriter::get_candidates/apply_candidate` (17.3), and `measure` gains
   the `arith` tier.
2. **Query lookahead** (`arena2_query_lookahead`): `query_cost::weight` gains the
   `arith` tier, so a trial that removes one shared product anywhere in the
   query is credited once.
3. **Solve-eqs elimination choice.** When several definitions of a variable exist,
   or there is a choice between eliminating `x` and `y`, price each by the
   `arith` cost of the substituted occurrences.
   - Example: `x = y*z` used in ten linear atoms adds ten nonlinear occurrences,
     but only one distinct monomial, which hash-consing captures.
   - Prefer linear definitions, and refuse a substitution that turns a linear
     query nonlinear unless its net cost falls (sea-mlir's se/lin gate, applied
     to arithmetic).
   - This also gives arena2's `linear_solve` (section 15 R1) its acceptance
     test.

### 17.5 Steps and measurement

- **L0:** add `query_cost::arith_weight` and the `arith` tier, behind the
  parameter `arena2_lookahead_arith` (default off).
  - Unit tests check prices for linear, degree-2/3, 0/1-factor, div and
    transcendental shapes.
  - With the tier off, no score changes.
- **L1:** add A2 and A4 first: they are the cheapest to trigger and turn
  nonlinear terms linear outright. Then add A0, A1 and A3. Each gets a
  test-arena2 case: the candidate is accepted when it lowers cost, and rejected
  (and rolled back) otherwise.
- **L2:** solve-eqs elimination pricing (17.4.3), shadowed first: count the
  decisions that change.
- **Measurement.**
  - Rewrite time is only half the picture: the aim is a cheaper query, as with
    bit-vector lookahead.
  - Run `arena2_se_lin_la` with and without `arena2_lookahead_arith` on QF_NIA,
    QF_NRA, QF_UFNIA, QF_ANIA and QF_AUFNIA.
  - Report nonlinear-monomial counts before and after, and `check-sat`
    time/outcome on a sampled subset, with an equal timeout per arm.
  - Use QF_LIA/QF_LRA as controls: they must show no change in outputs and
    under 2% in time (only trigger checks).
- **Risks.**
  - Effective-degree rules need proved 0/1 bounds. Treat an unknown as a full
    factor.
  - `W_*` weights tuned on one corpus may misprice another: keep them as
    parameters.
  - Distribution can blow up: keep `som_blowup` and the lookahead node and step
    budgets.

## 18. Experiment status (2026-12-27)

The status of every experiment proposed in sections 12-17 and of the
measurement rounds in 10.7. "Adopted" means the change is in the code and on by
default. "Opt-in" means the code is kept behind a parameter whose default is
off. "Rejected" means it was measured and then removed. Round ids refer to
`ARENA_THEORY_COMPARE.md` (a2t, a2p) and `SEA_MLIR_COMPARE.md` (a2r).

| id | experiment | status | why / evidence |
|---|---|---|---|
| 12 / G2 | height-banked, bottom-up scheduler; link-only core | not started | 16.6 makes it the next step only if traversal bookkeeping dominates. The P1 counters instead pointed at rule results and allocation, fixed by F4/F7/a2t18-a2t22. |
| 13 / D1 | batched `replace` scope, union-find `rep` | not started | Waiting on 12. No round measured solve-eqs replacement as the bottleneck. |
| 13 / D2 | reads through `find` (`arg_find`) in the consumers | not started | Needed only with D1/D4. |
| 13 / D3 | virtual view (signature value numbering) | not started | Same. |
| 13 / D4 | link-only replace with pending marks, settled at pop | not started | Requires G2. |
| 13, rewriter-local | deferred rebuild of linear subterms: a child handed up unreduced to a parent that collects it | adopted (a2t11, a2t13, a2t26) | `-` under comparisons 0.84x on IDL/RDL; `-` chains 0.52-0.74x on TM; BV add/sub chains: `bench_1297` 9x, QF_UFBV over 50 ms 0.89x. Outputs identical. |
| 14 / L1 | public `th_rewriter::reduce_app` / `reduce_eq` | not started | L-all was not needed to answer X1-X3. |
| 14 / L2 | provider interface and L-all | partly done | `:arena2_theory_rewriters` exists; L-all and the provider component do not (arena2 links `rewriter` directly). |
| 14 / L3 | L-family `legacy_plugin<T>` | done | `arena2_legacy_rewriter.{h,cpp}`. |
| 14 / L4 | harness configurations `arena2L*` | done | Run in every full round. |
| 14 / X1-X3 | legacy rules vs simplify, arena2 rules and pipelines | done (a2t3; a2r2 for bv) | Legacy rules are 0.93x arena2 in rw but give larger outputs (3,645 files larger), 80-90 more pipeline timeouts, and about 300 QF_BV pipeline timeouts with legacy bv. Legacy as the default rule source was therefore not adopted; this led to section 15. |
| 14 / X4, X5 | per-family attribution; legacy quantifiers | not run | Superseded by section 15's shadow comparison (R0). |
| 15 / R0-R7 | port arena2 rules into `src/ast/rewriter`, `mixed` rule source, linear solve-eqs (`b + 1 + 2 = 2b` to `b = 3`) | not started | Planned. The scheduled rounds were restricted to arena2-only changes (user instruction). |
| 16 / P0, P1 | profile set, counters, `:arena2_profile`, phase and engine-step timers | done (a2p1, a2t6) | Basis for every later round. |
| 16 / P2 | sampling profile (xperf / perf) | not done | This host has no administrator rights and the Release build has no PDB. Option-toggle sensitivity and counters were used instead (a2t28). |
| 16 / F1 | per-goal setup and parameter snapshots | partly adopted (a2t7, a2t12) | Generated getters scanned parameter lists per call; snapshots also removed a 10% A/B bias. The per-goal plugin registry is not done. |
| 16 / F2 | cheaper import | partly adopted (a2t17) | Trusted roots, `uint_set`, unjournaled import: 0.947x, k71 import 21.9 to 12.4 ms. |
| 16 / F3 | no-rule fast path | deprioritized | `cross.reduce` costs about 30 ns per node, too little to pay off. |
| 16 / F4 | final (`BR_DONE`) results instead of revisits | adopted (a2t5, a2t8, a2t15, a2t18, a2t22) | arith 0.81x IDL/RDL; `distinct` 0.84x UF/DT; junctions halve `or` reductions; rendered sums final. |
| 16 / F5 | junction fast path when operands are already sorted | rejected (a2t28) | A sorted pre-check in `sort_nodes` gained nothing (58.9 vs 57.5 ms on NEQ015): the cost is building the reordered node, not sorting. Reverted. |
| 16 / F6 | inline buffers instead of per-call allocation | adopted (a2t10, a2t14) | 0.91x and 0.88x on arithmetic files over 50 ms. |
| 16 / F7 | difference-logic fast paths | adopted (a2t7, a2t19) | `arena2_sub_atoms`, `arena2_difference_bound`: IDL/RDL 0.91x, jobshop 0.91x. |
| 16 / F8 | incremental goal-size measure | not started | Not shown as a hotspot in the P1 counters. |
| 16 / F9 | drop `link::count` | adopted (N1, a2t30) | `m_parents` is an `unsigned_vector` of list heads; `num_uses` walks the list. Outputs identical; time level (files over 50 ms 0.974x, noise). Saves 4 bytes per id slot and the per-argument count updates. |
| 17 / L0-L2 | arithmetic cost tier and candidates A0-A6 for lookahead and solve-eqs | not started | Planned. |
| a2t2 | single-use associative chains reduced once | adopted | arena2/simplify 2.35 to 2.11. |
| a2r1 | 32-byte `field_undo` journal records | adopted | Peak undo 31.0 to 15.5 MB on predicate_704. |
| a2t6 | flatten only the top of a chain (`arena2_flatten_once`) | adopted | Removes quadratic rebuilds; 0.91x. |
| a2t16 | skip root `distinct` rewrites the guard would revert | adopted | Bouvier 0.30-0.48x; QF_UFDT 2.96 to 1.01 against simplify. |
| a2t20 | reduce and/or over new arguments before building (`arena2_reduce_args`) | adopted | 23% fewer allocations on tempo; RDL 0.885x. |
| a2t21 | the same for comparisons (`arena2_reduce_args_arith`) | opt-in | Neutral (1.038x, within noise): comparison children rarely change, so nothing was left behind. |
| a2t22 | `arena2_revisit_reads` (bug fix), `arena2_sum_done` | adopted | Fixed path-dependent results that blocked flattening; 0.977x, LassoRanker 0.8x; changed outputs proved equivalent. |
| a2t23 | shared coefficient products read as monomials | adopted | Time neutral; output nodes vs simplify LIA 1.010 to 0.969, LRA 0.931 to 0.901. |
| a2t25 | same-sign zero-bound comparisons keep one term on the right | adopted | Undid 61 of 168 a2t24 output growths; 230 of 245 changed outputs smaller. |
| a2t27 | BV offset sums fail cheaply (`arena2_bv_offset_sum`) | adopted | catchconv and sage 0.82x, QF_BV 0.946x, identical outputs. |
| a2t27, variant | exact `normalize_eq` fast path for `x = y + c` | rejected | BV `=` time unchanged (25 ms per 8,021 calls): the cost is building the reoriented equation, not collecting. Removed. |
| a2t28 | keep existing disjunctions unsorted (`arena2_sort_changed_only`) | opt-in | QF_UF 0.949x (NEQ 0.755x), but 122 outputs grow (QG up to 8.7%) because differently ordered duplicate clauses are no longer merged. |
| E | certified adapters | skipped by decision | 10.1 (2026-12-26). |
| H | switch-over | not started | |

Measurement baselines: a2t29 (k=25, full) supersedes a2t24 for later focused rounds.
For WSL, a2r7 covers `se`/`se_lin`; a2r5 remains the `se_lin_la` baseline. The
scheduled performance rounds were wrapped up after k=25.

## 19. Plan: next rounds (2026-12-27)

The scheduled performance rounds ended after k=25 (a2t29/a2r7). The next rounds
follow six objectives. They replace the "arena2 only, do not touch arena1 or
shared code" restriction where needed: objective 6 needs edits to shared code
that links arena1. Measurement is now a one-off gate per decision, not a
recurring round. Each gate stays under 10,000 runs, is seeded from a2t29 (theory)
and a2r7/a2r5 (WSL), and uses `simplify` and frozen data as the reference once
arena1 is retired.

### 19.1 Order

| round | objective | depends on | gate |
|---|---|---|---|
| N1 | (2) `link` becomes one `unsigned` | none | `arena2_table` plus all 13 test-arena2 suites; import time not worse (a focused rw A/B on QF_BV and QF_LIA) |
| N2 | (3a) unit tests pass; F* replay baseline with arena1 | none | test-arena2 13/13, the arena1 test-z3 suites green, a scoped replay receipt recorded |
| N3 | (1a) per-family rule-source decision, `mixed` default (arith deferred to N3b) | N1 | per-family A/B (19.2) |
| N3b | consolidate arena2 arithmetic into `src\ast\rewriter\arith_rewriter` (19.9) | N3 | output identity per step (19.9) |
| N4 | (1b) delete unused custom plugins, stop `arena2L*` comparisons | N3 | build, converted tests, outputs identical to N3 |
| N5 | (5) certified producers linked to arena2 | N4 (plugin set settled) | hash gate unchanged, ported certified suite, proof-mode checks |
| N6 | (3b) F* replay extracts from arena2 | N5 | replay summary compared with the N2 baseline |
| N7 | (6) retire arena1 from build and tests | N5, N6 | clean configure and build of shell/test-z3/test-arena2; selected shared-code tests |
| N8+ | (4) prioritized experiments (19.6) | N7 | per-experiment A/B |

N2 comes before N7 on purpose: the arena1 replay baseline must be taken while
arena1 still builds.

### 19.2 Objective 1: legacy plugins where they perform better

- **Decision per family**, with `:arena2_theory_rewriters legacy:<fam>` against
  `arena`, on the logics that family dominates, for both rw and the
  `se_lin`/`se_lin_la` pipelines.
- **Adoption rule:** take legacy for a family only if it is not slower (time
  ratio <= 1.0, outside the 0.976 noise floor counted against legacy), output
  nodes <= 1.01, and pipeline timeouts are not higher.
- **Expected from 15.1 (a2t3) and later rounds:**
  - basic/UF, array, datatype, seq/char, fpa, pb and dl go to legacy;
  - bv stays `arena2_bv_rewriter` (legacy bv gave about 300 more QF_BV pipeline
    timeouts);
  - arith is decided by 19.9, not by an A/B test of today's code. Legacy was
    0.65-0.82x the time at a2t3, but arena2's normal form is smaller in
    RDL/LRA and solve-eqs relies on it (15.4). 19.9 ports arena2's arithmetic
    improvements into `arith_rewriter` until legacy reproduces arena2's outputs;
    then arith moves to legacy and `arena2_arith_rewriter` is deleted.
- **basic is special:** `arena2_basic_rewriter` carries the junction and
  `distinct` changes adopted in a2t16, a2t20 and a2t28. Measure QF_UF, QF_UFDT
  and the Bouvier/NEQ files explicitly; if legacy loses there, keep the arena2
  basic plugin.
- **Plugins are both rule sources and candidate providers** (15.2):
  `rewriter_plugin` gives `reduce` as well as `get_candidates`/`apply_candidate`.
  - Split them before switching, so lookahead keeps arena2's candidates.
  - Check `arena2_solve_eqs_theory_plugins.cpp` and `arena2_query_lookahead.cpp`
    for direct calls into the custom plugins.
- **Implementation:**
  - the value `mixed` is the per-family choice from the table above;
  - it becomes the default for `arena2_theory_rewriters`;
  - `arena` and `legacy` stay available only until N4.
- **N4 removal:**
  - delete every `arena2_*_rewriter.{h,cpp}` that `mixed` no longer selects and
    nothing else references;
  - remove them from `src\ast\arena2\CMakeLists.txt`;
  - convert or delete the suites that only exercise them
    (`arena2_seq_rewriter`, `arena2_fpa_rewriter`, parts of
    `arena2_theory_plugins`). Keep cases that test the engine (sharing, revert,
    proofs) by retargeting them to the legacy rule source;
  - drop the `arena2L*` configs from `scripts\arena_theory_compare.py`'s defaults
    and from the round instructions. `arena2v` in `sea_mlir_compare` is the
    same comparison, so drop it too.
- Cross-theory glue stays: lookahead candidates, `can_flatten`, DAG guards and
  `factor`.

### 19.3 Objective 2: `link` as an `unsigned`

**Done (N1, 2026-12-27).**
- Correction to the original premise: `m_parents[n]` was `link {first, count}`,
  where `first` is the head of `n`'s use list (one cell per argument occurrence
  of `n` in an inserted parent). `count` was the length of that list, i.e. `n`'s
  in-degree, not `num_children(n)`.
  - Only `num_uses` (called from one unit test), `check_structure` and a
    `shrink` assertion read it.
  - A node's cells are not contiguous in `m_uses` (a parent's cells are), so
    the head index cannot be paired with a derived length.
- **Change:**
  - `m_parents` is a `svector<unsigned>` of list heads (`null_cell` when empty);
  - `insert`/`shrink` only relink heads;
  - `num_uses` walks the list;
  - `check_structure` compares walked lengths with recomputed in-degrees;
  - 3.1 and invariant 3 in 3.2 are updated.
- **Validation:**
  - test-arena2 13/13;
  - A/B t29 vs t30 (`z3-arena2-t30.exe`, SHA A6307FC3) on QF_BV and QF_LIA,
    3 interleaved repetitions each, 6,000 runs. Results are in
    `ARENA_THEORY_COMPARE.md` a2t30.

### 19.4 Objective 3: proof tests

**3a (N2): baseline.**
- Run all 13 test-arena2 suites, including `arena2_proofs` and
  `arena2_rewrite_records`.
- Run the arena1 suites that test-z3 still selects: `rewrite_arena`,
  `arena_rewriter`, `arena_bv_sharing`, `arena_seq_rewriter`,
  `arena_theory_plugins`, `arena_certified_expansion` and `arena_proofs`.
- Fix any failure before continuing.
- Then run the F* replay (`arena_unit_tests\run.py extract/prepare/pulse`) on the
  unit-test rows only (an explicit nonempty `--rows` scope), on WSL native
  storage with the checkout Z3 as SMT backend.
- **Summary to record:**
  - ACCEPT / PARTIAL / REJECT counts per theory family;
  - which rows are PARTIAL and why (unsupported signature, opaque transport,
    pending leaves);
  - proof-preparation time (cold and warm) against replay time.

**3b (N6): extract from arena2.**
- Port `arena_unit_tests\native.cpp` from `ast/arena/arena_rewriter.h` and the
  `certified_*` headers to the arena2 rewriter and its proof trace (`arena2_proof_trace`).
- The emitted DAG format, and the tags in `Z3.Ast.Tags.fsti`, must stay
  unchanged.
- Rerun the same rows and compare with 3a:
  - a row that changes outcome is investigated, not relabelled;
  - arena2 DAGs that differ from arena1's must be authenticated as emitted, not
    assumed to match.

### 19.5 Objective 5: certified rewrites linked to arena2

- **What already exists:**
  - `arena2_certified_rewriter_plugin.h`;
  - `register_certified_plugins()` in `arena2_rewriter.cpp`, still empty
    (step E in 6.3);
  - the `:arena2_certified` option.
- **Producers:** the generated C (`src\ast\arena\generated`, gated by the hashes in
  `Z3_Arena_Protocol.json`) stays where it is, so `build_arena_pilot.py --check`
  and the CMake byte-hash gate keep working unchanged.
- **Build split:** move the generated C and the hash gate into their own CMake
  component `arena_certified`, defined in `src\ast\arena\CMakeLists.txt`. It
  depends only on `util` and has no arena1 C++.
- **Adapters:** write `arena2_certified_rewrite_builder` (packet encoding from
  arena2 nodes and `expr`s to the Protocol ABI, and result decoding through the
  arena2 builder). Then port the family adapters one at a time:
  basic, arith, bv, seq, finite_set, array, datatype, ff, pb, fpa.
  - Same guards as arena1: exact declarations/sorts, node and depth budgets,
    rollback on refusal.
  - Candidate reducers forward the effective options.
- **Tests:** a `arena2_certified` suite in test-arena2, ported from
  `arena_certified_expansion` and the per-family certified tests, in both proof
  modes.
- **Gates:**
  - no regeneration and no edits to the generated files or the Protocol JSON;
  - the default path stays unchanged while `:arena2_certified` is off.

### 19.6 Objective 6: retire arena1

Keep every file under `src\ast\arena`. Remove only build and test wiring.

1. **Build:** `src\ast\CMakeLists.txt` keeps `add_subdirectory(arena)`, but that
   directory defines only `arena_certified` (19.5). The components `arena` and
   `arena_pipeline` are removed.
2. **`th_rewriter.cpp`:** remove the arena backend (`m_arena`, `use_arena`, the
   `rewriter.arena_backend` parameter and its statistics), restoring the legacy-only
   path.
3. **`maximize_ac_sharing.h`:** replace `arena::app_rewriter` with the upstream
   (pre-arena) implementation from Git history.
4. **`max_bv_sharing.cpp`:** drop the `arena::rewrite_session` path, or point it
   at arena2's bv-sharing session if `arena2_bv_sharing` already covers it.
   `arena_sharing_params` goes with it.
5. **Simplifiers:** remove `elim_unconstrained_arena`, `propagate_values_arena`,
   `solve_context_eqs_arena` and `solve_eqs_arena` from CMake. Also remove their
   registrations, including the `ADD_SIMPLIFIER`/`ADD_TACTIC` headers scanned
   by `mk_install_tactic` and any parameter modules.
6. **Tactic:** remove `arena_simplify_tactic` from `tactic\core` and its registration
   (`arena2-simplify` remains). Grep `src` for `arena_simplify`, `arena-simplify` and
   `arena::` users in `cmd_context`, the API and `solver`.
7. **Tests:**
   - remove `arena_pipeline` from `z3_test_deps`, the `test-arena-core` target
     and `arena2_rewriter_diff.cpp`;
   - remove the arena1 test files and their entries in `src\test\main.cpp`;
   - keep the arena2 suites, plus the ported certified suite in test-arena2.
8. **Documentation:** update `.github\copilot-instructions.md`'s validation table
   (it names the arena1 suites) and `README-CMake.md` if it mentions the
   components.
9. **Validation:**
   - a fresh configure, and builds of `shell`, `test-z3` and `test-arena2`;
   - test-arena2 all suites, plus test-z3 suites touching the edited shared code
     (`simplifier`, `th_rewriter`-based tests, `max_bv_sharing`);
   - a smoke run of `arena2-simplify` and the default `simplify` on a few corpus
     files with output identical to a2t29.

### 19.7 Objective 4: pending experiments ranked by expected yield

Ranking from the 18 table, the a2t29 gaps and the risk/size of each change:

| rank | experiment | expected yield | cost | why |
|---|---|---|---|---|
| 1 | 15.4 linear solve-eqs (`b + 1 + 2 = 2b` to `b = 3`) | high | medium | Needed if arith moves to legacy rules (solve-eqs depends on arena2's normal form); pipelines are where arena2 still loses timeouts. |
| 2 | memory-limit crashes on certora UFNIA/UFLIA (a2t29) | high (robustness) | small to medium | Three crashes, against arena1's timeouts. Find the growth (likely nonlinear monomial expansion) and add a budget. |
| 3 | 17 L0-L2 arithmetic cost tier for lookahead | medium | medium | Prioritize linear over nonlinear candidates in `se_lin_la`, like the BV bit-blast estimate. |
| 4 | duplicate-clause merging without reorder rebuilds (from a2t28) | medium (QF_UF 0.95x) | medium | Find duplicates through an order-insensitive key, so existing clauses need not be rebuilt sorted; this removes a2t28's output growth. |
| 5 | arithmetic rw gap (QF_LRA 2.94, QF_IDL 2.95, QF_RDL 2.73, QF_LIA 2.72 against simplify) | medium | open | Continue P1-driven fixes, or take the legacy arith rules if 19.2 says so. |
| 6 | F1 per-goal plugin registry | low to medium (small files) | small | Sub-millisecond QF_BV files are dominated by setup. |
| 7 | remove neutral opt-ins (a2t21, a2t28 if 4 succeeds) | cleanup | small | Fewer parameters and less dead code. |
| 8 | F8 incremental goal-size measure | low | small | Not a hotspot. |
| 9 | 12 G2, 13 D1-D4 | unknown | large | Only if a profile shows traversal or replace bookkeeping dominating. |
| - | 14 L1/L2 provider, X4/X5 | subsumed | - | Covered by objective 1. |
| - | 16 P2 sampling profile | blocked | - | No administrator rights or PDB on this host. |

### 19.8 Open questions

- Arith: resolved by 19.9. Arith moves to legacy only once the patched
  `arith_rewriter` reproduces arena2's outputs. Open sub-question: whether to
  later turn the ported normal-form parameters on by default for `simplify` and
  the SMT preprocessor. That changes solver behavior and needs its own
  regression run; this plan keeps them off.
- Objective 6 edits shared code (`th_rewriter`, `maximize_ac_sharing`,
  `max_bv_sharing`, the simplifiers and tactics). This plan assumes that is now
  permitted.

### 19.9 Consolidating arena2 arithmetic into `arith_rewriter` (N3b)

**Goal:** move the measured gains of `arena2_arith_rewriter` into the legacy
`src\ast\rewriter\arith_rewriter.cpp` / `poly_rewriter_def.h`, so that one
arithmetic rule set serves arena2, `simplify` and the solvers, and
`arena2_arith_rewriter` can be deleted (19.2). This is 15's R-series, made
concrete for arithmetic.

**Constraint:** `arith_rewriter` is shared by `simplify`, the SMT preprocessor
(`asserted_formulas`), spacer (which sets `arith_ineq_lhs`), nlsat and others.
Every port therefore falls into one of three classes:

- **A (output-preserving speed):** on by default with no parameter. Gate:
  `simplify` output on the corpus is byte-identical to the unpatched binary.
- **B (normal form):** behind new `arith_rewriter_params` options, default off.
  The arena2 legacy adapter turns them on. Gate: arena2 with legacy arith plus
  these options gives the same output as arena2 with its own arith.
- **E (engine):** stays in the arena2 engine. Only the plugin hook must work with
  the legacy adapter.

**Inventory**

| arena2 change (round) | what it does | class | port target and note |
|---|---|---|---|
| sign-split comparison (default when not `arith_lhs`) | `sum(pos) op sum(neg) + c`: no -1 multipliers | B | `mk_le_ge_eq_core`, after `cancel_monomials`. Legacy keeps each side as written and only cancels shared monomials. This is the main source of the smaller RDL/LRA outputs. |
| `difference_bound` (a2t19) | `(op (- x y) c)` becomes `x op y + c`; Int strict bounds tightened | B, with an A fast path | Implied by sign-split. Keep it as a fast path that avoids collecting monomials. |
| `same_sign_split` (a2t25) | all terms one sign, bound 0: move the last non-unit term across | B | Depends on sign-split. |
| `arith_eq_isolate` | an equality becomes `x = rest` over the smallest unit-coefficient atom | B | Ties to 15.4: `b + 1 + 2 = 2b` collects to `3 = b` and isolates to `b = 3`. Shared with the solve-eqs work (19.7 rank 1). |
| common factor in `= 0` | `x*y + x*z = 0` becomes `x = 0 or y + z = 0`; nonnegative terms decide or split comparisons (`zero_product`, `nonnegative`) | B | Compare with legacy `factor_le_ge_eq`, `is_separated` and `is_bound`. Port only the differences found in R0. |
| `sub_atoms` (a2t7) | `(- x y)` over two atoms builds `(+ x (* -1 y))` without collecting | A | `poly_rewriter::mk_sub` fast path; same output as legacy's add path. |
| final results (a2t5, F4, `arith_done`, a2t22 `sum_done`) | rendered normal forms return `BR_DONE`, not a full revisit | A | Find legacy paths that return `BR_REWRITE*` on their own normal form with rewriter step counters. Each change must keep output identical. |
| `coefficient_monomials` (a2t23) | shared `(* c x)` products read as monomials | A or B (check first) | Legacy `get_power_product` may already do this. Port only if R0 shows a difference. |
| term index in `collect`, pair factoring in `sum`, inline buffers (a2t14) | hashed merging instead of quadratic scans; no per-call allocation | A | Only where a profile shows legacy `mk_nflat_add_core`, `som` or `cancel_monomials` is quadratic or allocation-bound. Do not port speculatively. |
| deferred linear rebuild (a2t11, a2t13), `reduce_args` (a2t20, a2t21), `flatten_once` (a2t6), single-use chains (a2t2) | engine scheduling | E | The legacy adapter must handle an unreduced `-` child handed up by `defer_linear`. Legacy `get_monomials` flattens `+` only, so it would treat `(- x y)` as an atom. Either flatten `-` in the adapter or disable deferral for legacy arith. Check this before any measurement. |

**Steps**

1. **R0, shadow comparison** (15.3). Run arena2 with `legacy:arith` and with
   its own arith on IDL/RDL/LIA/LRA/NIA/NRA/UFLIA. Diff the outputs per file
   and classify each difference by the rule above. This gives the exact port
   list; the table is the hypothesis.
2. **Fix the E hook** (unreduced `-` children) and add a unit test for it.
3. **Port class B under parameters**, one rule per step. After each step,
   rerun R0 on the logic set. The target is identical output on those logics;
   any file left different is explained in the round notes.
4. **Port class A.** After each change, check `simplify` output identity on the
   corpus and compare `simplify` time against a2t29's `simplify` rows. A gain
   here speeds plain `simplify` and the solvers, not only arena2.
5. **Switch:** when 3 reaches identity, `mixed` selects legacy arith plus the
   class B options. Then delete `arena2_arith_rewriter.{h,cpp}`, and either move
   its arena2 unit cases to `src\test\arith_rewriter.cpp` with the options set,
   or point them at the legacy rule source.

**Validation per step**
- `test-z3 arith_rewriter`, all test-arena2 suites, and the `simplify` corpus
  identity check for class A.
- For class B, the R0 identity check plus 5 sampled changed outputs proved
  equivalent (the `eqcheck` harness).
- Run budget: about 2,500 arithmetic files x 3 configs, under 10,000 runs.

**Risks**
- Legacy `BR_DONE` stops rewriting a result. Arena2's final results rely on its
  factors already being normalized; class A changes must guarantee the same for
  legacy factors.
- Class B options off by default means `simplify`'s own RDL/LRA outputs stay
  larger. Turning them on for everyone is a separate decision (19.8).
- spacer, `asserted_formulas` and other callers set `arith_lhs` /
  `arith_ineq_lhs`. New options must not change behavior when those are set.
