# E-graph simplification on the arena

This is a design study: how an E-graph could do simplification inside z3's
rewrite arena, and how that compares with the existing `euf-completion`
simplifier and with egg/egglog. It covers:

- how to instantiate `arena_table<Ext>` for an E-graph;
- what E-graph rewriting would add to the current arena pipeline;
- whether the E-graph should be `euf::egraph` or encoded directly in arena
  rows.

No code changes are proposed here; the last section gives a staged plan.

Sources (z3 working tree at `d88db39a9`):

- arena storage and rewriting:
  - `src/ast/arena/arena_table.h`
  - `src/ast/arena/rewrite_arena.{h,cpp}`
- E-graph simplifier and data structure:
  - `src/ast/simplifiers/euf_completion.{h,cpp}`
  - `src/ast/euf/euf_egraph.{h,cpp}`, `euf_enode.h`, `euf_plugin.h`,
    `euf_ac_plugin.h`
  - `src/tactic/portfolio/euf_completion_tactic.{h,cpp}`
- related designs: [SOLVE_EQS_DESIGN.md](SOLVE_EQS_DESIGN.md),
  [SEA_MLIR_FEATURES.md](SEA_MLIR_FEATURES.md),
  [SEA_MLIR_COMPARE.md](SEA_MLIR_COMPARE.md).

## 1. What exists today

### 1.1 `euf-completion`

`euf-completion` is registered as both a tactic and a simplifier ("simplify
modulo congruence closure", `euf_completion_tactic.h` L44-48). It simplifies
a goal through an `euf::egraph`.

**Ingestion** (`completion::add_constraint`, `euf_completion.cpp`
L318-429). Each assertion is first rewritten with `th_rewriter`. Then:

- `t = s` merges the two terms;
- `¬f` merges `f` with `false`;
- any other `f` merges `f` with `true`.

Each merge carries the assertion's proof and dependency. Truth values
therefore become ordinary class merges.

**Rules and quantifiers**:

- Implications, disjunctions and equality clauses become *conditional rules*
  (`add_rule`, L529-660). A rule watches its body and fires when the body's
  class becomes `true`.
- Quantifiers are compiled to MAM patterns (`add_constraint`, L400-425).
  Matches go through `on_binding` and `apply_binding` (L811-871) under a
  generation cap and `qi_max_instances`.
- Bodies of quantifiers are added as *closures*. Bound variables become
  fresh constants shared by identical prefixes, so equalities propagate
  inside binders (`euf_completion.h` L178-187).
- A side-condition solver decides rule conditions against the ground
  assertions (`euf_completion_tactic.cpp` L23-112).
- Arithmetic and BV `euf` plugins are installed (L97-101).

**Rounds** (`completion::reduce`, L228-243). There are at most four rounds,
continuing only while new equalities appear. Each round does:

1. `add_egraph`: add the pending assertions;
2. `map_canonical`: choose a representative per class (L1397-1421);
3. `read_egraph`: write the canonized assertions back to the goal.

After the rounds, congruence and consequence markers are added.

**Representative choice** is local to each class:

- a value is preferred;
- otherwise the smallest term by `is_gt` (L1347-1395): depth, then
  expression count, then declaration id, arity and arguments.

The canonical term of a class is built bottom-up from the representative's
arguments' canonical terms, with `m_rewriter.mk_app` at each step. This is a
greedy, tree-cost extraction.

**Justifications.** `add_definitions` (L920-974) re-asserts equalities that
connect replaced terms to their canonical forms. Their dependencies come
from `explain_eq`, which walks the E-graph proof forest. Without them, a
simplified goal could justify itself (#12004, fixed in 477eea18e).
`supports_proofs()` is false, because the marker formulas carry null proofs
(`euf_completion.h` L239-247). There is no model-reconstruction trail.

**Known limits stated in the source**:

- closures miss equal bodies under different prefixes;
- nested quantifiers are a TODO;
- arithmetic merges may lack reasons (L728-729);
- quantified proof reconstruction is a TODO (L1220-1222);
- the simplifier cannot be translated (L194-196).

### 1.2 `euf::egraph`

Each `enode` (`euf_enode.h` L31-62) holds:

- an `expr*` and an argument tail;
- the class ring `m_next`, `m_root` and class size;
- a parent vector;
- a congruence-table id;
- interpreted, value, merge-enabled and congruence-enabled flags;
- theory variables;
- proof-forest `m_target` and justification.

The rest of the structure:

- **Storage.** Nodes live in a `region`. `m_expr2enode` maps AST ids to
  nodes, and the AST manager owns and refcounts the terms.
- **Congruence table.** `etable` keys each node on its declaration and the
  roots of its arguments' classes.
- **Merge** (L508-557). It merges the smaller class into the larger, with
  preferences for interpreted terms and values. Then it splices the rings,
  records the justification and re-hashes the parents of the smaller class;
  table collisions queue new congruence merges.
- **Explanations.** `explain_eq` (L692-705, L833-900) walks the forest to
  the lowest common ancestor and expands external, congruence and dependent
  justifications.
- **Backtracking.** `push`/`pop` trail every mutation and region scope.
- **Plugins.** `register_node`, `merge_eh`, `diseq_eh`, `propagate` and
  `undo` (`euf_plugin.h` L25-63). AC, arithmetic, BV and specrel plugins
  exist.

### 1.3 The arena is already halfway to an E-graph

`arena_table<Ext>` (`arena_table.h` L85) is a paged DAG. Row tables are
specialized by arity:

- `var`, `quantifier`, `nullary`, `unary`, `binary`, `ternary`, `variadic`.

A `node_id` is 32 bits, with the kind in the top three bits. Each argument
slot (L97-103) holds:

- `child`;
- `prev`/`next` use links, threading the slot into the child's intrusive
  use list;
- `original`, the child at construction.

So every edge knows its own position in its child's use list. Moving an edge
to another child is O(1) (`set_child`, L601). Each row header (L109)
inherits the extension `Ext` and adds `first_use`, `depth`, `is_ground` and
`has_binders`.

The table has a **hash-consing index over construction signatures** (L192):
the declaration or binder plus the *original* children. `set_child` does not
change the keys. `prefer_signature` (L502) re-points a signature at a newer
row, and `shrink` (L706) undoes appends.

`rewrite_arena` instantiates it as `arena_table<rewrite_row_ext>`
(`rewrite_arena.cpp` L50). Its extension holds `root`, `proof_index`, query
use counts, root slots and `recorded`/`dirty` flags. On top of that it
provides:

- **`replace(from, to)`** (`replace_core`, L1053). Union to `to`, *redirect
  every edge into `from`* to `to`, move root slots and query counts, and log
  a `replacement` proof record. It asserts `!reaches(to, from)`, so the
  arena forbids cyclic replacements.
- **`record_rewrite`** (L912). Sets `root` without redirecting edges.
  Parents are fixed later "by congruence", and a `congruence` proof record
  versions the parent.
- **Checkpoints with `rollback`**. These are used by lookahead,
  solve-eqs trials and sharing trials.
- **Liveness.** `query_uses`, `query_changes` and `query_transitions`.

How these compare with E-graph concepts:

| E-graph concept | Arena today | Missing |
|---|---|---|
| e-class id / union-find | `root` chain, `find()` | union by size; the loser is discarded, not kept as an alternative |
| e-node | a row | — |
| class parent list | the use list of the representative after `replace` redirects edges | parents of `record_rewrite` sources stay on the source |
| hash-cons / memo | signature index on *construction* children | a congruence index keyed on *current* children (`mk_current_app` works around this) |
| merge propagates upward | `replace` redirects edges, but parents are not re-hashed or merged with congruent rows | congruence detection on redirection |
| rebuild / repair | normalization revisits dirty parents | an explicit worklist like egg's `rebuild` |
| explanations | `proof_record` (`definition`/`replacement`/`congruence`) | a proof forest for arbitrary pairs of class members |
| undo | journal, `checkpoint`, `rollback`, `shrink` | — (egg has none) |
| alternatives per class | none; `replace` is destructive | the class ring |
| cycles | forbidden (`!reaches(to, from)`) | must be allowed in classes and excluded at extraction |

## 2. egg, egglog and what euf-completion pursues

| Feature | egg | egglog | euf-completion | Value for arena simplification |
|---|---|---|---|---|
| Hash-consed e-nodes over class ids | yes | yes (function tables) | yes (`etable`) | needed |
| Deferred **rebuild** (restore congruence in batches) | yes: the key speedup of egg | yes | no: eager re-hash of parents in `merge` | yes: batch per rewrite pass |
| **E-class analysis** (semilattice data per class, `make`/`merge`/`modify`) | yes | `:merge` expressions on functions, lattices | values only (preferred representative) and theory plugins | constant folding, known bits, intervals, cost |
| **Equality saturation** (apply rules without destroying terms, then extract) | yes | yes, with rulesets and schedules (`run`, `saturate`, `seq`, `repeat`) | no: canonical forms are rewritten with `th_rewriter` between at most four rounds | the main new capability |
| Rule search | e-matching over patterns; relational e-matching | relational join with semi-naive evaluation and timestamps | MAM over enodes (quantifiers only) | arena rules are procedural plugins, not patterns (§4.3) |
| Scheduling and limits | node, iteration and time limits; backoff scheduler | rulesets with explicit schedules | `rounds <= 3`, instance cap | required |
| **Extraction** | tree cost (greedy); LP extraction in extensions | `extract` (tree cost); DAG/ILP extractors in tools | greedy smallest term (`is_gt`) | DAG-aware, gate-aware (§4.5) |
| **Explanations / proofs** | yes (Flatt et al. 2022) | proof support in progress | dependencies; no full proofs | arena proof records plus a forest |
| Conditional and contextual equalities | via conditions in rules | queries over facts | conditional rules and side-condition solver | ite and context simplification (colored e-graphs) |
| Binders | de Bruijn / lambda encodings; slotted e-graphs (2025) | none built in | closures with fresh constants | ground merges only, plus de Bruijn congruence (§4.6) |
| Deletion / subsumption | none | `delete`, `subsume` (hide a term from matching) | none | maps exactly onto destructive `replace` |
| Undo / backtracking | none | push/pop | trail | arena journal, already present |
| Acyclic variant (Cranelift æ-graphs) | — | — | — | rewrite on insertion, union nodes, no rebuild: the cheapest step (§5, stage 1) |

What euf-completion contributes beyond egg:

- ground equalities taken from **asserted** formulas;
- true/false merging of literals;
- conditional rules with a side-condition solver;
- quantifier instantiation driven by the E-graph;
- **justification equalities** that keep the simplified goal equivalent.

What it lacks compared with egg/egglog:

- non-destructive rule application;
- analyses beyond values;
- extraction that sees sharing;
- deferred rebuilding.

## 3. What E-graph rewriting would add to the arena

1. **No phase ordering.** Today a rewrite commits (`replace`); a better
   rewrite found later must undo it, which is why trials and rollback exist.
   `query_lookahead` and the costed trials in solve-eqs and `compress_bv`
   (SEA_MLIR_COMPARE.md rounds 5-10 and 18-22) work like a small,
   rollback-based E-graph: they explore one alternative at a time and
   measure the whole query each time. An E-graph keeps all the alternatives
   and chooses once, at extraction.
2. **Global, sharing-aware choice instead of per-rule guards.** The sharing
   blowups found in the comparison rounds (flattening shared conjunctions,
   `extract` through a shared `ite`, projecting bits of shared words) were
   all fixed with local guards. A DAG cost at extraction makes these
   decisions in one place. It also provides sea's gain test (§7 of
   SEA_MLIR_FEATURES.md) for free.
3. **Congruence closure over asserted equalities**, as euf-completion does,
   inside the arena pipeline. For `t1 = t2` where neither side is a
   variable, solve-eqs has no candidate; congruence closure still
   substitutes the smaller term everywhere. Asserted literals merge with
   `true`/`false`, the same job `value_propagator` does procedurally.
4. **Analyses that make rules cheap and complete**:
   - constants per class (`bv.eq.ite-const`, ite value lifting);
   - known bits or trailing zeros (`bv.eq.low-zero`);
   - unsigned/signed intervals (`cmp.slice`, `cmp.range`);
   - groundness;
   - best cost.

   These are the sea-mlir gaps listed in SEA_MLIR_FEATURES.md, done once
   for each class instead of searched for in each rule.
5. **Rules that are safe in both directions.** Distributivity and its
   inverse, factoring (`compress_bv`, `add.extract`), and extract pushed into
   or out of an `ite` can coexist without looping, since saturation limits
   replace termination orderings.
6. **Solve-eqs and occurs checks as extraction.** Merging `x` with
   `t[x, y]` is legal in an E-graph: the class is simply cyclic. The occurs
   check becomes the requirement that extraction choose an acyclic
   representative per class, which is the candidate-graph SCC problem of
   [SOLVE_EQS_DESIGN.md](SOLVE_EQS_DESIGN.md) in another form. The SCC and
   greedy-insertion machinery designed there works as an extraction
   constraint. Eliminating `x` still needs the model trail.
7. **Explanations.** A proof forest gives a minimal set of assertions behind
   each equality. That gives dependencies for unsat cores and the
   justification equalities of euf-completion (#12004).

Costs and risks:

- **Blowup.** AC, distributivity and bit-level rules can grow without bound,
  so node and iteration limits, rulesets and schedules are needed.
- **Extraction.** Optimal DAG extraction is NP-hard; heuristics are needed.
- **Rules that expect structure.** Arena plugins assume normalized children.
- **Memory.** Classes keep their dead alternatives.
- **Determinism.** Every choice that iterates over classes must have a fixed
  order.

## 4. Representation

### 4.1 Encode the E-graph directly in arena rows

**Invariant (after rebuild):** every edge points to a class representative.
Then the representative's row id *is* the e-class id, and the
representative's use list *is* the class's parent list.

This is how `replace_core` already works: it redirects every edge into the
loser. In an E-graph the loser is not discarded; it stays in the class ring,
and its own child edges stay valid. The design differs from `euf::egraph`,
where each node keeps its own parent vector and congruence re-hashes the
smaller class's parents. Here, redirecting the smaller class's edges *moves*
its parents onto the winner's list:

- each move is an O(1) `set_child` on the intrusive list;
- union by use count bounds the total work by O(m log n) moves;
- no parent vectors are copied.

### 4.2 The `Ext` instantiation

```cpp
struct egraph_row_ext {
    node_id  root;          // union-find parent; self for a representative
    node_id  next;          // class ring (circular); self for a singleton
    node_id  target;        // proof-forest edge (Nieuwenhuis–Oliveras), null at the forest root
    unsigned justification; // index into the justification log: assertion, congruence, rule, analysis
    unsigned size;          // at the representative: class size (or uses, for union-by-uses)
    unsigned table;         // slot in the congruence index, or ~0 when not indexed
    unsigned data;          // at the representative: index into the e-class analysis table
    unsigned birth;         // timestamp (rebuild epoch) for semi-naive rule search
    uint16_t generation;    // instantiation/rule depth, as in MAM generations
    uint8_t  flags;         // value, interpreted, subsumed (egglog), cgc-enabled, dirty
};
using egraph_table = arena_table<egraph_row_ext>;
```

The extension is 35 bytes plus padding, on top of the 16-byte row header. A
binary application adds a declaration pointer and two 24-byte argument slots.
An `enode` instead holds an `expr*` and pointer arguments, has a separate
parent `vector`, and relies on the AST manager's own node and hash entry.

The `rewrite_row_ext` fields still needed beside it:

- `query_count`, `query_index` and `root_slots`, for liveness and roots;
- `proof_index` and `rewrite_proof`, for arena proof versions.

Two options for combining them:

- **(a)** extend `rewrite_row_ext` with `next`, `target`, `justification`,
  `table`, `data` and `birth`, keeping one table;
- **(b)** use a separate `egraph_table` populated from the arena.

Prefer **(a)**. With (b), every term would be copied between tables, which
is the import/export cost the arena exists to avoid.

### 4.3 Changes to `arena_table` itself

1. **A congruence index keyed on current children.** The existing index is
   deliberately keyed on `original` children, so that rollback and
   construction lookups stay stable. That makes it a hash-cons, not a
   congruence table. Add a second open-addressing index over
   `(decl or binder, child[0..n))` read from `argument::child`, holding only
   class members, with the hash cached in `egraph_row_ext::table`.
   - **During rebuild**, remove a parent's key before `set_child` and
     reinsert it afterwards. A collision with a row from another class
     queues a congruence merge.
   - **Policy for the existing index**: `find_app` on representatives can
     still use the construction index, because a new row's original
     children *are* representatives. Old rows are found through the
     congruence index. This also removes the `mk_current_app` workaround.
2. **Allow cyclic classes.** `replace_core`'s `!reaches(to, from)` check
   stays for destructive replacement. E-graph merges do not need it.
   Acyclicity is required only of the extracted DAG.
3. **Rollback.** Journal four kinds of change:
   - ring splices;
   - `root`/`size`/`target` updates;
   - congruence index entries;
   - analysis joins.

   `shrink` already undoes appends, and `set_child` is its own undo. The
   journal replaces euf's `push`/`pop` trail, and lookahead keeps working on
   top of it.
4. **Lazily materialized class iteration.** The ring gives the class
   members; the representative's use list gives the parents. Neither needs
   allocation.

### 4.4 Merge and rebuild

```
merge(a, b, justification):
    a, b := find(a), find(b);  if a == b return
    choose winner w: value/interpreted first (as euf), else larger use count
    loser l; splice rings; root[l] := w; size[w] += size[l]
    proof forest: reroot a's tree, target[a] := b, justification[a] := j
    analysis[w] := join(analysis[w], analysis[l]); a conflict (two distinct values) merges true with false
    worklist += l
rebuild():                                   // egg-style, called once per pass
    while worklist not empty:
        l := pop; w := find(l)
        while first_use(l) valid:            // move l's parents onto w
            u := first_use(l); p := owner(u)
            remove p from congruence index
            set_child(u, w)
            if congruence index already holds p's new key as q with find(q) != find(p):
                merge(p, q, congruence)       // may push more work
            else insert p
        re-run analysis `modify` on w (e.g. add a numeral member when the value is known)
```

Rebuilding in batches (Willsey et al. 2021) keeps congruence repair linear in
the number of moved edges per pass. euf repairs eagerly on every merge.

### 4.5 Rules and extraction with arena plugins

The arena rewriters (`basic`, `bv`, `arith`, `seq`, …) are **procedural**:
`reduce(n)` inspects `n`'s children through the builder (`is_bv(child,
OP_BADD)`, `bv_numeral(child, v)`), not through patterns. An E-graph needs
one of three ways to apply them:

1. **Representative-directed (default).** A plugin sees each child as the
   class's *best* member (current extraction choice, numerals preferred via
   the analysis). It runs on every new or changed e-node; its result is
   inserted and merged, not used to replace. This is euf-completion's
   approach (rewrite canonical forms) without destruction, and it keeps the
   plugins unchanged.
2. **Member enumeration for chosen rules.** When a rule needs "some member
   of the child class is an `ite` of numerals", iterate the ring, with a
   bound per rule. This is the procedural equivalent of e-matching.
3. **Pattern rules** (optional, later). Use relational e-matching, as in
   egglog, over the congruence index; it suits rules written as data, such
   as the sea-mlir rule tables.

Choose the **extraction** cost to match the arena's objective:

- the node count of the shared DAG, or the gate estimate in `linear_bv`
  (SEA_MLIR_COMPARE.md rounds 13-15), not tree size;
- a greedy pass bottom-up by tree cost first;
- then DAG-aware improvement local to each class: price a choice with
  `query_uses`-style sharing, as in sea's MFFC gain.

Extraction must be acyclic: choose an order of classes such that every chosen
e-node's children were already chosen. Classes with no acyclic member
(possible only after cyclic merges from solve-eqs) keep a variable
representative. This is where the SOLVE_EQS_DESIGN.md candidate graph applies.

When the extraction is destructive, materialize it with the existing
`replace`. The arena then returns to its normal single-term form for the
later pipeline stages and for export.

### 4.6 Binders and quantifiers

- **What can be merged.** Arena rows for de Bruijn variables and quantifiers
  hash-cons alpha-equivalent terms by construction. So congruence over them
  is sound for **rewrite equalities**: a plugin's rewrite holds for every
  valuation of the free variables. **Asserted** equalities are merged only
  when both sides are ground (`is_ground`), as solve-eqs should do
  (SOLVE_EQS_DESIGN.md, quantifier section). This avoids euf-completion's
  closure constants and its missed equalities under different prefixes.
- **Contextual merges.** Equalities valid only under a guard (an `ite`
  branch, a conditional rule) need either colored e-graphs (Singher &
  Itzhaky) or the existing `context_solver` route. Do not merge them into
  the main graph.
- **Quantifier instantiation** (euf-completion's MAM, conditional rules and
  side-condition solver) is a separate stage (§5, stage 4). MAM is written
  against `enode*` and is not easy to port.

## 5. `euf::egraph` or arena-native?

Comparison:

| Criterion | Reuse `euf::egraph` | Arena-native E-graph |
|---|---|---|
| Term identity | every term and rewrite result must be an AST (`expr*`): allocation, refcounting and global hash-consing in `ast_manager` | `node_id` rows; ASTs only at export |
| Integration | a round trip arena → AST → enode → AST → arena each round; plugins run on ASTs through `th_rewriter`, not the arena plugins | arena plugins run directly on rows; liveness, root slots and proof versions are shared |
| Parent tracking | a parent `vector` per enode, copied on merge | intrusive use lists; a merge moves edges |
| Undo | `push`/`pop` scopes (LIFO) | journal with any checkpoint (lookahead, trials) |
| Ready-made features | proof forest and `explain_eq`, AC/arith/BV plugins, MAM, conditional rules, theory variables | must build: congruence index, forest, analyses, extraction |
| Unused cost for simplification | theory variables, disequality propagation, SAT relevancy, plugin trails | none |
| Proofs | euf-style justifications; completion does not support proofs | extends the arena's proof records and certified rewrite steps (congruence records already exist) |

**Recommendation: encode the E-graph directly in the arena (§4) and bypass
`euf::egraph` for ground simplification.**

- **Why not reuse `euf::egraph`.** The arena exists to keep transient terms
  out of the AST manager. Routing every rewrite result through `expr*` would
  bring back the import/export and AST-allocation costs that the arena
  removed.
- **Why the arena fits.** It already has three of the four core mechanisms:
  - union-find through `root`;
  - moving parents by redirecting edges in `replace`;
  - undo through the journal.

  The missing pieces (congruence index, ring, forest, analysis, extraction)
  are each small, and testable on their own.

Keep `euf::egraph` where it is irreplaceable today: quantifier instantiation
with MAM and AC completion. euf-completion can stay the stage for quantified
goals. A later bridge can export only the ground classes an instantiation
needs, rather than the whole query.

### Staged plan

0. **Baseline.** Measure what the E-graph would replace: lookahead trials,
   solve-eqs costed trials, `compress_bv` measurements and per-rule guard
   refusals. Use the ARENA_THEORY_COMPARE.md corpus and QF_BV_small.
   euf-completion is the reference for congruence results; record its
   outputs on the same corpus.
1. **Æ-graph step (no congruence repair).** Add the class ring and
   non-destructive *union* of a rewrite result with its source. Extract with
   a DAG cost at the end of `arena-simplify`, then materialize with
   `replace`.
   - This is the Cranelift æ-graph model: rewrite on insertion, union
     alternatives, no rebuild.
   - It replaces lookahead trials with alternatives stored once.
   - Validate it against `query_lookahead` on node counts and time.
2. **Congruence closure over ground assertions.** Add:
   - the congruence index (§4.3);
   - `merge`/`rebuild` (§4.4);
   - true/false merging of literals;
   - the proof forest and justification equalities, as in euf-completion;
   - a values analysis.

   Parity target: euf-completion's ground results (without quantifiers),
   with proofs supported.
3. **Analyses and saturation.** Add known bits, intervals and cost;
   rulesets; node and iteration limits; semi-naive rule search using
   `birth`. Move the sea-mlir gap rules (SEA_MLIR_FEATURES.md §1-5) into
   analyses. Fold solve-eqs into extraction as described in §3, item 6.
4. **Quantified goals.** Decide between a MAM port and an export bridge to
   `euf::egraph` from measured need. Contextual equalities (colored classes)
   only after `context_solver` coverage is measured.

Validation cone per stage:

- `test-z3` suites `rewrite_arena`, `arena_rewriter` and `arena_bv_sharing`,
  plus a new `arena_egraph` suite: congruence, rollback, cyclic classes,
  acyclic extraction, explanation minimality;
- euf-completion differential tests on ground inputs;
- the two benchmark comparisons for node counts and time.

## References

- G. Nelson, D. Oppen. *Fast decision procedures based on congruence
  closure.* JACM 1980.
- P. Downey, R. Sethi, R. Tarjan. *Variations on the common subexpression
  problem.* JACM 1980.
- R. Nieuwenhuis, A. Oliveras. *Proof-producing congruence closure.* RTA
  2005; *Fast congruence closure and extensions.* I&C 2007.
- L. de Moura, N. Bjørner. *Efficient E-matching for SMT solvers.* CADE 2007.
- R. Tate, M. Stepp, Z. Tatlock, S. Lerner. *Equality saturation: a new
  approach to optimization.* POPL 2009.
- M. Willsey, C. Nandi, Y. Wang, O. Flatt, Z. Tatlock, P. Panchekha. *egg:
  Fast and extensible equality saturation.* POPL 2021.
- Y. Zhang, Y. Wang, M. Willsey, Z. Tatlock. *Relational e-matching.* POPL
  2022.
- O. Flatt, S. Coward, M. Willsey, Z. Tatlock, P. Panchekha. *Small proofs
  from congruence closure.* FMCAD 2022.
- Y. Zhang et al. *Better together: unifying Datalog and equality
  saturation* (egglog). PLDI 2023.
- E. Singher, S. Itzhaky. *Colored e-graph: equality reasoning with
  conditions.* 2023.
- C. Fallin. *ægraphs: acyclic e-graphs for efficient optimization in a
  production compiler* (Cranelift). EGRAPHS workshop 2023.
- R. Schneider et al. *Slotted e-graphs: first-class support for (bound)
  variables in e-graphs.* PLDI 2025.
