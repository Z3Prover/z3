# E-graph simplification on arena2

This is a design study: how `euf-completion` and E-graph simplification can be
built on arena2, z3's column-store rewrite arena over hash-consed expressions,
and how that compares with egg/egglog. It covers:

- what arena2 already provides toward an E-graph, and what is missing;
- how to switch euf-completion's rewriting to arena2;
- how to add an E-graph overlay to arena2;
- whether congruence closure should stay in `euf::egraph` or move into arena2.

**Revision (2026-12-27).** The first version of this study targeted arena1
(`arena_table<Ext>` rows, parents moved by redirecting edges with
`set_child`). arena2 replaces arena1, which is to be retired (ARENA2_PLAN.md
§19.6). arena2 changes the design in four ways:

1. **Terms are `expr*`.** A node id is the expression id, so euf-completion's
   enodes and arena2's nodes name the same terms. Moving a term between them
   needs no import or export.
2. **Children never change.** `replace` merges replacement classes, and the
   argument view reads the class representative. Parents are found through
   the use cells of every class member, so a merge moves no edges.
3. **Classes exist.** The class ring (`class_next`) and representative column
   (`rep`) are already there.
4. **The rewriter has `th_rewriter`'s interface.** arena2's `arena_rewriter`
   uses the legacy theory rewriters for most families (the `mixed` rule
   source, ARENA2_PLAN.md §14, §19.2 and §19.9). euf-completion can switch
   rewriters without its rule set changing much.

As a result, the recommendation in §5 changes. The first step is now to keep
`euf::egraph` and rewrite with arena2 (track A). A native E-graph in arena2
follows (track B).

No code changes are made by this document; §5 gives the staged plan.

Sources (z3 working tree at `5afd8b516`). The euf-completion and `euf::egraph`
files are unchanged since `d88db39a9`, so the line numbers in §1.1 and §1.2
still hold.

- arena2 storage and rewriting:
  - `src/ast/arena2/arena2_table.h`
  - `src/ast/arena2/rewrite_arena2.{h,cpp}`
  - `src/ast/arena2/arena2_rewriter.h`, `arena2_legacy_rewriter.cpp`
  - `src/tactic/core/arena2_simplify_tactic.h`: the tactics
    `arena2-simplify`, `arena2-pipeline`, `solve-eqs-arena2` and
    `elim-unconstrained-arena2`
- E-graph simplifier and data structure:
  - `src/ast/simplifiers/euf_completion.{h,cpp}`
  - `src/ast/euf/euf_egraph.{h,cpp}`, `euf_enode.h`, `euf_plugin.h`,
    `euf_ac_plugin.h`
  - `src/tactic/portfolio/euf_completion_tactic.{h,cpp}`
- related designs:
  - [ARENA2_PLAN.md](ARENA2_PLAN.md): §4 the rewrite core, §12 link-only
    rewriting, §13 deferred rebuilds, §14 legacy rule source, §19 the round
    order;
  - [SOLVE_EQS_DESIGN.md](SOLVE_EQS_DESIGN.md),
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

### 1.3 arena2 is already a partial E-graph

`arena2_table` (`arena2_table.h` L58) stores columns indexed by expression id:

- `m_exprs`: the pinned expression. The expression *is* the node; its
  arguments are the downward edges, and they never change.
- `m_parents`: per expression, the head of its use list.
- `m_uses`: a pool of cells `{parent, arg, next}` (L62-66). Cells are
  appended on insertion and removed in LIFO order on rollback.

`rewrite_arena` (`rewrite_arena2.h`) adds a `node_state` per expression
(`rewrite_arena2.cpp` L42-53) with these fields:

- `root`;
- proof version and origin;
- query count and index, root slots;
- `rep` and `class_next`;
- depth and flags.

Every change is journaled, as a 32-byte field record or a ring splice, under
`mark`/`rollback` and `push`/`pop`. The operations relevant to an E-graph:

- **`replace(from, to)`** (L575-610). Both sides are resolved through `find`.
  It then:
  - pins proof versions;
  - invalidates `from`'s ancestors;
  - records a `replacement` proof record;
  - moves query counts and root slots;
  - relabels `rep` for every member of `from`'s class, at O(class size);
  - splices the two rings;
  - links `from.root := to`.

  It asserts `!reaches(to, from)`.
- **`arg(p, i)`** returns the class representative of `p`'s raw argument.
- **`parents(n)` and `uses(n)`** walk the use cells of every member of `n`'s
  class.
- **`record_rewrite`** links a node to its result without merging classes.
- **`find_app`** (L895) looks for a live parent of the first argument's
  class whose argument views equal the requested classes. This is a
  congruence lookup without an index, linear in that class's parents.
- **Proof records** hold `before`/`after` expressions, the rule, a premise
  and children.

How these compare with E-graph concepts:

| E-graph concept | arena2 today | Missing |
|---|---|---|
| e-node | the hash-consed `expr` itself | — |
| e-class id / union-find | `rep`, relabeled over the whole losing class; the direction is fixed by `replace(from, to)` | union by size (ARENA2_PLAN.md §13.6 D1 proposes path-compressed `find` instead) |
| class ring | `class_next`, spliced by `replace` | — |
| class parent list | the use cells of all members; a merge moves nothing | — |
| hash-cons | `ast_manager`, over the *raw* children | a congruence index over the children's classes (§13.3's signature value numbering) |
| merge propagates upward | `invalidate_ancestors` marks parents dirty; normalization rebuilds them as new expressions, and hash-consing then finds existing congruent ones | congruence detection without materializing; merging two existing parents that become congruent |
| rebuild / repair | per replacement (an ancestor walk); deferred settling is designed in §13 | a batched worklist |
| explanations | proof records (`definition`/`replacement`/`congruence`) over expressions | a proof forest for arbitrary pairs of members |
| undo | journal, `checkpoint`/`rollback`, `push`/`pop` | — |
| alternatives per class | losers stay in the ring with their children and use cells, but `replace` moves query state and roots to `to`, so the losers are dead for the query | merging without choosing; the choice is made at extraction |
| cycles | forbidden: the argument view must stay acyclic for export, `reaches` and normalization | allowed in E-graph classes, excluded at extraction |

The gap is smaller than it was for arena1. The ring, parent lists that need no
moves, and term identity shared with `euf::egraph` all exist. Three things
remain:

- congruence detection without materialization;
- merges that do not commit a choice;
- cycles.

The cycles decide the representation (§4.1): E-graph merges cannot reuse
`rep`, because `rep` is the argument view.

## 2. egg, egglog and what euf-completion pursues

| Feature | egg | egglog | euf-completion | Value for arena simplification |
|---|---|---|---|---|
| Hash-consed e-nodes over class ids | yes | yes (function tables) | yes (`etable`) | needed |
| Deferred **rebuild** (restore congruence in batches) | yes: the key speedup of egg | yes | no: eager re-hash of parents in `merge` | yes: batch per rewrite pass |
| **E-class analysis** (semilattice data per class, `make`/`merge`/`modify`) | yes | `:merge` expressions on functions, lattices | values only (preferred representative) and theory plugins | constant folding, known bits, intervals, cost |
| **Equality saturation** (apply rules without destroying terms, then extract) | yes | yes, with rulesets and schedules (`run`, `saturate`, `seq`, `repeat`) | no: canonical forms are rewritten with `th_rewriter` between at most four rounds | the main new capability |
| Rule search | e-matching over patterns; relational e-matching | relational join with semi-naive evaluation and timestamps | MAM over enodes (quantifiers only) | arena rules are procedural plugins, not patterns (§4.4) |
| Scheduling and limits | node, iteration and time limits; backoff scheduler | rulesets with explicit schedules | `rounds <= 3`, instance cap | required |
| **Extraction** | tree cost (greedy); LP extraction in extensions | `extract` (tree cost); DAG/ILP extractors in tools | greedy smallest term (`is_gt`) | DAG-aware, gate-aware (§4.5) |
| **Explanations / proofs** | yes (Flatt et al. 2022) | proof support in progress | dependencies; no full proofs | arena proof records plus a forest |
| Conditional and contextual equalities | via conditions in rules | queries over facts | conditional rules and side-condition solver | ite and context simplification (colored e-graphs) |
| Binders | de Bruijn / lambda encodings; slotted e-graphs (2025) | none built in | closures with fresh constants | ground merges only, plus de Bruijn congruence (§4.7) |
| Deletion / subsumption | none | `delete`, `subsume` (hide a term from matching) | none | maps exactly onto destructive `replace` |
| Undo / backtracking | none | push/pop | trail | arena journal, already present |
| Acyclic variant (Cranelift æ-graphs) | — | — | — | rewrite on insertion, union nodes, no rebuild: the cheapest step (§5, B1) |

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

## 3. What E-graph rewriting would add to arena2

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

8. **One rewriter for euf-completion and the arena pipeline.** Today
   euf-completion rewrites its canonical forms with `th_rewriter` in every
   round. With arena2 (§5, track A):
   - the normal forms of shared subterms persist in one arena across rounds;
   - its canonical forms follow the same rule source as `arena2-pipeline`;
   - the pipeline's non-expansion rule can apply to its output.

Costs and risks:

- **Blowup.** AC, distributivity and bit-level rules can grow without bound,
  so node and iteration limits, rulesets and schedules are needed.
- **Extraction.** Optimal DAG extraction is NP-hard; heuristics are needed.
- **Rules that expect structure.** Arena plugins assume normalized children.
- **Memory.** Classes keep their dead alternatives.
- **Determinism.** Every choice that iterates over classes must have a fixed
  order.

## 4. Representation on arena2

### 4.1 An overlay of columns, not a new `Ext`

arena2 has no `Ext` parameter. The E-graph state is a set of extra columns
indexed by expression id. A new class `arena2::egraph` owns them and shares
one `rewrite_arena`: its table, its use cells and its journal.

The overlay has its own union-find and ring. It does not reuse
`rep`/`class_next`, for three reasons:

- **`rep` is the argument view.** `arg`, `export_term`, `reaches`,
  `invalidate_ancestors` and normalization all read through `rep` and assume
  it is acyclic. An E-graph merge of `x` with `f(x)` would make
  `export_term(x)` loop.
- **`replace` commits a choice.** It moves query counts and roots and links
  `root`. An E-graph merge must not do any of this.
- **The partitions stay compatible.** After extraction (§4.5), each
  replacement class is a subset of one E-graph class.

```cpp
struct egraph_state {        // per expression id registered in the E-graph
    unsigned find;           // union-find parent; self for a representative
    unsigned next;           // E-class ring (circular)
    unsigned size;           // at the representative: class size
    unsigned target;         // proof-forest edge (Nieuwenhuis–Oliveras), UINT_MAX at the forest root
    unsigned justification;  // assertion index, proof-record index of a rule, or a congruence marker
    unsigned table;          // slot in the congruence index, UINT_MAX when not indexed
    unsigned data;           // at the representative: analysis record (value, known bits, interval, cost)
    unsigned best;           // at the representative: the current extraction choice
    unsigned birth;          // rebuild epoch, for semi-naive rule search
    uint16_t generation;     // rule/instantiation depth, as in MAM generations
    uint8_t  flags;          // registered, value, interpreted, subsumed, congruence-enabled
};
```

**Storage.** The struct is 40 bytes. arena2's columns are dense over the id
range, so store it in an `svector` that grows on registration, like
`node_state`.

**Rollback.** Add an `update_record` tag for overlay fields and one for
overlay ring splices to the existing journal. `field_undo` keeps its 32
bytes; its field enum gains values. `mark`/`rollback` and `push`/`pop` then
cover the overlay, and lookahead keeps working.

**Why an overlay.** It is preferred over extending `node_state`. Rewriting-only
uses (`arena2-simplify`, solve-eqs) would otherwise pay 40 bytes more per node,
in a struct that every view reads.

### 4.2 Congruence index

**Key.**

- An application is keyed on `(decl, find(arg_1), ..., find(arg_n))`.
- A binder is keyed on its quantifier template and `find` of its body.

Children are read from the expression (`to_app(e)->get_arg(i)`), so a key
changes only when `find` changes.

**Table.** One journaled open-addressing table holds expression ids and caches
each hash in `table`. It replaces two mechanisms:

- the scan in `rewrite_arena::find_app`, which is linear in the first argument
  class's parents;
- the virtual view of ARENA2_PLAN.md §13.3 (D3). Signature value numbering is
  the same table, read over `rep` instead of overlay `find`. Build it once,
  parameterized by the union-find it reads, so D3 and the E-graph share code
  and D3 can land first.

**Do not use hash-consing instead.** The `ast_manager`'s hash-consing should
not serve as the congruence table. Probing for `f(find(a), ...)` by building
the expression allocates for every parent of every merged class; `find_app`
already counts that probe cost in `lookup_allocations`.

### 4.3 Merge and rebuild

```
merge(a, b, j):
    a, b := find(a), find(b);  if a == b return
    choose winner w: value/interpreted first (as in euf), else larger size; loser l
    for each member m in l's ring:             // parents are queued, not moved
        for each use cell (p, i) of m with p registered:
            erase p from the index; worklist += p
        find[m] := w
    splice the rings; size[w] += size[l]
    proof forest: reroot a's tree, target[a] := b, justification[a] := j
    data[w] := join(data[w], data[l]); two distinct values merge true with false
rebuild():                                     // once per pass, as in egg
    while worklist not empty:
        p := pop
        if the index holds q with key(q) == key(p) and find(q) != find(p):
            merge(p, q, congruence(p, q))
        else insert p
```

**Parent traffic** is only erasing and reinserting through the use cells.
Nothing corresponds to arena1's edge moves (`set_child`), and no parent
vectors are copied, unlike `euf::egraph`, which keeps one per enode.

**Relabeling** every member of the loser costs O(n log n) in total under
union by size, and keeps `find` O(1). `replace` relabels this way today, and
`euf::egraph` does the same with `m_root`. The use-cell walk is proportional
to the same members, so parent visits total O(m log n).

**Rebuild batching.** Rebuilding once per pass, as egg does (Willsey et al.
2021), keeps congruence repair linear in the queued parents of each pass. euf
repairs eagerly on every merge.

### 4.4 Rules with arena2 plugins

arena2's rewriters are procedural. `reduce(n)` reads children through
`rewrite_builder` and the arena's `arg`. The legacy adapter
(`arena2_legacy_rewriter.cpp` L62) exports them with `export_term`. An E-graph
can apply them in three ways:

1. **Representative-directed (the default).** Run `reduce(n)` with the child
   view `best(find(child))` instead of `rep`. Add this as a view mode in two
   places: the builder's `arg`, and the adapter's child export. The result is
   an ordinary node: register it and merge it with `n` instead of calling
   `record_rewrite` or `replace`. The plugins and legacy rules are otherwise
   unchanged.
2. **Member enumeration for chosen rules.** When a rule needs "some member of
   the child class is an `ite` of numerals", walk the overlay ring, with a
   bound per rule. This is the procedural equivalent of e-matching.
3. **Pattern rules (optional, later).** Use relational e-matching over the
   congruence index, or MAM through `euf::egraph` (§5).

### 4.5 Extraction and materialization

Choose the **extraction** cost to match the arena's objective:

- the node count of the shared DAG, or the gate estimate in
  `arena2_linear_bv`;
- a greedy pass bottom-up by tree cost first;
- then DAG-aware improvement local to each class, pricing a choice with
  `query_uses`-style sharing, as in sea's MFFC gain.

**Extraction must be acyclic.** Choose an order of classes such that every
chosen node's children were already chosen. A class with no acyclic member
(possible only after cyclic merges from solve-eqs) keeps a variable
representative. This is where the SOLVE_EQS_DESIGN.md candidate graph
applies.

**Materialization.**

- **Commit.** For each live member `m != best` used by the query, call
  `replace(m, best)`, bottom-up. The acyclic extraction guarantees
  `!reaches(best, m)`.
- **Record.** Each `replace` carries the rule `egraph` and the explanation of
  `m = best` (§4.6).
- **Effect on later stages.** The arena then holds one term per class again,
  for the later pipeline stages and for export. The pipeline's size
  measurements (`query_view`) apply unchanged. A materialization that would
  enlarge the query is not committed.

### 4.6 Explanations and proofs

`explain(a, b)` walks the forest to the common ancestor, as
`euf::egraph::explain_eq` does. It returns three kinds of premise:

- assertion indices, numbered as in `replace_asserted`;
- rule proof records;
- congruence pairs, expanded recursively.

These map onto existing machinery:

- **Dependencies** for unsat cores, and for euf-completion's justification
  equalities (#12004), come from the assertion indices.
- **Proofs** are `replacement` records whose premises are the explanation's
  records:
  - an asserted equality is its asserted record;
  - a rule is its own record;
  - a congruence pair becomes a `congruence` record.

  This gives euf-completion a proof-producing ground path, which
  `supports_proofs()` lacks today.

### 4.7 Binders and quantifiers

- **What can be merged.** arena2 binders are quantifier expressions over de
  Bruijn variables, so the manager hash-conses alpha-equivalent terms. A
  rebuilt binder keeps only its retained declarations (`rewrite_arena2.h`).
  Congruence over binders is therefore sound for **rewrite equalities**: a
  plugin's rewrite holds for every valuation of the free variables.
  **Asserted** equalities are merged only when both sides are ground
  (`is_ground`), as solve-eqs should do (SOLVE_EQS_DESIGN.md, quantifier
  section). This avoids euf-completion's closure constants and the equalities
  they miss under different prefixes.
- **Contextual merges.** Equalities valid only under a guard (an `ite`
  branch, a conditional rule) need either colored e-graphs (Singher &
  Itzhaky) or the existing `arena2_context_solver` route. Do not merge them
  into the main graph.
- **Quantifier instantiation** stays in `euf::egraph`: euf-completion's MAM,
  conditional rules and side-condition solver (§5, track B). MAM is written
  against `enode*`.

## 5. `euf::egraph` or arena2-native?

Comparison:

| Criterion | Keep `euf::egraph`, rewrite with arena2 (track A) | arena2-native overlay (track B) |
|---|---|---|
| Term identity | both sides use `expr*`; registering an arena2 node is one `egraph::mk(e, ...)`, with no conversion | the same expressions, without enodes |
| Memory per term | an enode in a region, a parent vector and an `etable` entry | a 40-byte overlay row and an index entry; parents are arena2's existing use cells |
| Rules | `th_rewriter` today; arena2's `arena_rewriter` has the same interface (`operator()`, `mk_app`, `mk_eq`, `set_order_eq`, `set_flat_and_or`, `reset`) | arena2 plugins directly, over class views (§4.4) |
| Undo | `push`/`pop` | arena2 journal: checkpoints for lookahead and trials |
| Ready-made features | proof forest and `explain_eq`, AC/arith/BV plugins, MAM, conditional rules, side-condition solver | must build: index, forest, analyses, extraction |
| Proofs | euf-completion has none | arena2 proof records (§4.6) |
| Use in `arena2-pipeline` | a round trip per stage, now cheap since the terms are the same | in the arena, sharing liveness, roots and proof versions |

**What changed since the arena1 study.** The arena1 study rejected reuse of
`euf::egraph` mainly because terms had to cross from arena rows into `expr*`.
In arena2 they already are `expr*`, and arena2's rewriter can replace
`th_rewriter` directly. Hence two tracks, in order.

**Track A: euf-completion rewrites with arena2.** Leave euf-completion's
E-graph, MAM, conditional rules and side-condition solver as they are. Behind
a parameter, replace `completion::m_rewriter` with `arena2::arena_rewriter`,
using one arena for the simplifier's lifetime.

`m_rewriter` is declared at `euf_completion.h` L144. It is used in
`euf_completion.cpp` at:

- configuration: L81-82;
- binding normalization: L120 and L131;
- the rounds: L267, L280, L329-390 and L694;
- definitions: L970-971;
- equality canonization: L1078-1106 and L1166-1170;
- canonical-term construction: L1470.

What this gains:

- Canonical terms of successive rounds share normal forms in one arena.
- `map_canonical` builds canonical terms bottom-up with `mk_app` (L1470), and
  arena2's `mk_app` returns final normal forms.
- The rules stay `th_rewriter`'s for the legacy families, and are arena2's
  for basic, array and BV (and arith until N3b).

Pitfalls to check:

- **`set_order_eq(true)`** must order equalities as `th_rewriter` does.
  Otherwise canonical equalities, and with them the justification equalities
  of #12004, can differ.
- **Proof mode.** arena2's rewriter must be used in one proof mode only (see
  `arena_rewriter::reset`).
- **Scopes.** euf-completion has `push`/`pop` (`m_trail`). Rewriting results
  are scope-independent, but arena memory grows. Either use `begin_batch`
  with `end_batch` per `reduce()`, or `cleanup()` at `pop`. Measure both.

**Track B: ground congruence closure in arena2 (§4).** Add the overlay as a
stage of `arena2-pipeline`. Then run euf-completion's ground part on it:

- ingesting ground equalities and literals;
- choosing canonical terms;
- the justification equalities.

`euf::egraph` remains for quantified goals: MAM, conditional rules and
closures. Instantiations, which are ground formulas, come back as assertions.
Only the ground classes an instantiation needs go to `euf::egraph`, through
`egraph::mk` on the same expressions, with merges replayed from the overlay's
forest.

**Whether track B pays off** is decided by measurement after A2 and B1 below.
The arena1 study's argument for an arena-native E-graph (no AST round trips)
no longer holds. What remains for B is:

- proofs;
- non-committing alternatives in the arena pipeline (lookahead and costed
  trials);
- DAG-aware extraction;
- sharing the congruence index with ARENA2_PLAN.md §13 D3.

### Staged plan

The tracks are ordered against the arena2 rounds (ARENA2_PLAN.md §19.1):

- **Track A** can be implemented now behind a parameter. Take its measured
  baseline after N4, because N3b and N4 still change the rule source.
- **Track B** starts after N7, when arena1 is retired and there is no parallel
  arena1 design. Its index lands with §13 D3, and its scheduling is
  coordinated with §12 (G2) and §13 D4.

0. **Baseline.** Record:
   - euf-completion outputs and times on the ARENA_THEORY_COMPARE.md corpus
     (especially QF_UF, QF_UFLIA and the certora UF* files);
   - `arena2-pipeline` on the same files;
   - lookahead trials, solve-eqs costed trials and the §13.6 counters
     (materializations, rebuilt nodes).
1. **A1: rewriter swap.** Add a parameter (for example
   `euf_completion.arena2`, default false) that selects `th_rewriter` or
   `arena2::arena_rewriter` behind a small wrapper with the five calls euf
   uses.
   - Gate: outputs identical wherever the rule sets agree; categorized
     differences elsewhere.
   - Gate: no new failures, with proofs both off and on.
   - Gate: times on the baseline corpus.
2. **A2: non-expanding canonical forms.**
   - In `read_egraph`, keep the original assertion when the canonized one is
     larger by the DAG measure, as the arena pipeline's non-expansion rule
     does.
   - Build the canonical terms in the arena, so the exported goal is shared.
3. **B1: æ-graph step.** Add the overlay columns and ring, and union rewrite
   results with their sources (§4.4, mode 1). Extract and materialize at the
   end of `arena2-simplify` (§4.5).
   - This is the Cranelift model: no congruence repair yet.
   - Validate against `arena2_query_lookahead` on node counts and time.
4. **B2: congruence closure over ground assertions.** Add:
   - the shared index (§4.2, together with §13 D3);
   - `merge`/`rebuild` (§4.3);
   - true/false merging of literals;
   - the forest and explanations (§4.6);
   - a values analysis.

   Parity target: euf-completion's ground results, with proofs supported.
5. **B3: euf-completion on the overlay.** Behind a parameter, run
   euf-completion's ground ingestion and canonization on the overlay.
   `euf::egraph` is created only for goals with quantifiers or conditional
   rules, through the bridge of track B.
6. **B4: analyses and saturation.**
   - Add known bits, intervals and cost; rulesets; node and iteration limits;
     semi-naive rule search using `birth`.
   - Move the sea-mlir gap rules (SEA_MLIR_FEATURES.md §1-5) into analyses.
   - Fold solve-eqs into extraction (§3, item 6).
7. **B5: quantified goals.** Choose between a MAM port and the bridge from
   measured need. Add contextual (colored) classes only after
   `arena2_context_solver` coverage is measured.

Validation cone per stage:

- **Track A:** euf-completion differential runs, `th_rewriter` against
  arena2, on the baseline corpus, with proofs off and on. There is no
  dedicated euf-completion unit suite, so add fixtures for the wrapper and
  for #12004's justification equalities.
- **Track B:** the 13 test-arena2 suites, plus a new `arena2_egraph` suite
  covering:
  - congruence;
  - rollback across checkpoints;
  - cyclic classes;
  - acyclic extraction;
  - explanation minimality;
  - overlay independence: `export_term` and `reaches` never follow overlay
    merges.

  Also a differential against euf-completion on ground inputs.
- **Both:** the ARENA_THEORY_COMPARE.md comparisons for node counts and time.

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
