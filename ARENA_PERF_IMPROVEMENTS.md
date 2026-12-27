# Arena simplifier: performance improvements, round by round

This report explains the code changes that took `arena-simplify` from 376 timeouts to 5 on
`QF_BV_small`, and the ideas behind each one. Measurements, profiles and plots for every
round are in [`ARENA_PERF.md`](ARENA_PERF.md); this document focuses on *why* each fix
works. The code snippets are taken from the current sources and are lightly abbreviated.

## The setting

`arena-simplify` rewrites a goal using the arena: a table of rows (`arena_table`) with
child edges, parent use lists and an undo journal. Rewriting replaces a row by its result
(`replace`), and `find` follows those replacements to the current representative. The
legacy `simplify` tactic instead rewrites hash-consed `ast`s with a memoizing
`rewriter_tpl`.

The benchmark compares the two tactics on all 1,376 files of `QF_BV_small`, with a 2 s
timeout and 20 parallel workers (`scripts\arena_simplify_perf.py`).

| Round | Theme | Arena timeouts | Arena-only timeouts | Geomean arena/simplify |
|---|---|---:|---:|---:|
| Baseline | | 376 | 366 | 1.37 (999 files) |
| 0 | Profile-driven fixes; certified rewriters off by default | 173 | 167 | 1.55 (1,202 files) |
| 1 | Hash-consing always; legacy extract strategy | 165 | | 1.55 |
| 2 | Sort only unsorted lists; identity sets; dense import index | 100 | | 1.39 |
| 3 | Depth in comparisons; bounded ITE equality; batched imports | 40 | | 1.39 |
| 3b | Per-node constant factors | 37 | | 1.34 |
| 4 | Open-addressed signature index; one undo entry per allocation | 34 | 30 | 1.29 |
| 5 | Lexicographic compare; inline small sets; cached options | 28 | 26 | 1.27 |
| 6 | Goal-wide query roots | 22 | 20 | 1.30 |
| 7 | Unchecked accessors; dense query counts; frame-free children | 16 | 14 | 1.25 |
| 8 | Keep batch work instead of export/rollback/re-import | 9 | 7 | 1.16 |
| 9 | `ast_lt`-style descent; one-read sorting; cheaper BV sums | 8 | 5 | 1.13 |
| 10 | `concat` no-ops; run fusion; fewer allocations | 5 | 3 | 1.12 |
| 11 | Unchanged results report `BR_FAILED`; skip lookups that must miss | 5 | 2 | 1.10 |
| 12 | Preorder sort keys; one-dispatch row reads; paged logs; eager signature entry | 4 | 2 | 1.10 |
| 13 | Global parameters read once per change; batch formulas skip import | 6 | 4 | 1.05 |

The geometric means of the early rounds were taken over different file sets, as more files
completed, and host load varied between runs. The early columns are therefore not directly
comparable.

## Cross-cutting insights

1. **Sharing is the foundation.** Without hash-consing, every rebuilt term is a new row,
   and rewriting a shared DAG degenerates into rewriting a tree. Round 1 made hash-consing
   unconditional; several 25-million-row blowups disappeared at once.
2. **Never let a reducer walk a cone.** Several blowups came from helpers that silently
   walked an operand's whole subterm DAG: structural hashing, comparison, equality,
   eager extract pushing and query-root registration. Each fix bounds the walk, or
   decides the common case from the top constructor and its immediate children.
3. **Follow the legacy rewriter's cheap invariants.** `ast_lt` orders by depth before
   descending and needs no memo. The legacy rewriter compares ITE branches by pointer,
   pushes an extract into an `ite` one level at a time, and reports `BR_FAILED` for
   unchanged terms. Rounds 1, 3, 9 and 11 adopted these behaviors.
4. **Pay fixed costs once per goal, not once per formula.** The tactic rewrites each
   assertion separately. Importing, registering query roots, exporting and rolling back per
   formula turned shared work into formulas x DAG size. Rounds 3, 6 and 8 moved this work
   to the batch.
5. **After the blowups, the gap is a constant factor per visit.** From round 5 on, the
   arena makes only a quarter to a third as many visits as legacy takes steps, yet costs
   several times more per visit. Each later round removes some of that per-visit work:
   redundant `find` calls, parameter lookups, hash-table probes, allocations and rebuilding
   unchanged nodes.
6. **Measure before optimizing.** Several plausible fixes measured as noise: inline
   accessors alone (round 3b), skipping rollback of failed attempts (round 4) and
   skipping hash-cons lookups that must miss (round 11). The report keeps them because
   the rounds record them honestly, and because some remove work without changing time.

---

## Round 0 (2026-12-23): first profile

**Symptom.** At the baseline, 366 files timed out only with arena. A Sydr file spent 1.47 s
in arena against 0.05 s in `simplify`.

### Recursive-function templates recompiled on every call

The SMT-LIB parser registers every `define-fun` with the recfun plugin. On every call,
`recfun_rewriter::prepare` compared all definitions against a snapshot. That is
2,339 calls x 11,362 definitions on one Sydr file.

**Insight:** a generation counter turns "did anything change?" into an O(1) check.

```cpp
bool recfun_rewriter::refresh_definitions() {
    m_unfolds = 0;
    if (u.get_generation() == m_generation) return false;   // O(1) on the common path
    m_generation = u.get_generation();
    m_index.reset(); m_programs.reset(); m_pins.reset();     // compile lazily on next use
    return true;
}
```

### Whole-cone structural hashing

`junction` deduplicates operands through `structural_index`, whose hash walked each
literal's entire cone.

**Insight:** a hash only needs to separate likely-different terms; `equal` confirms
matches. Bounding depth and fan-out makes it O(1) per node.

```cpp
uint64_t structural_index::hash(node_id n, unsigned depth) {
    ...
    if (depth > 0)
        for (unsigned i = 0; i < num_args && i < max_fanout; ++i)   // max_depth = max_fanout = 4
            combine(hash(b.a.arg(n, i), depth - 1));
    m_hashes.insert(key, h);                                        // memoized per (node, depth)
    return h;
}
```

### Other changes

- The certified-kernel input builder read each node about 20 times and rebuilt parameter
  views by module name on every reduction. It now reads the declaration once and caches
  the options.
- The cycle check in `record_rewrite` walked the result's cone for every rewrite. Reducers
  are required to be well formed, so it became a debug-only `SASSERT`.
- The new `rewriter.arena_certified` parameter, false by default, stops the certified
  plugins from loading unless requested.

---

## Round 1 (2026-12-23): hash-consing always, legacy extract strategy

**Symptom.**
- `countbitssrl032` grew the arena to 25 million rows and overflowed a vector, against
  4,394 ASTs for `simplify`.
- `nlzbe256` took 16.7 s with 470k visits.

### Hash-consing is no longer optional

The arena previously built a fresh row for every construction. Now
`rewrite_builder::mk` always goes through the signature index (`mk_shared_app`).

The proof-mode variant needs care: a proof step must name the term it constructed. So
`mk_current_app` reuses only unreplaced rows whose current children are exactly the
requested ones. Otherwise it builds a new row and makes it the signature's representative.

`nlzbe256` went from 16.7 s to 0.4 s, with 9,755 visits instead of 470k.

### Legacy extract strategy

`bv_rewriter::extract` pushed an extract recursively into both `ite` branches, concat
pieces and bitwise operands, with no memo. Over a shared `ite` DAG this is a tree walk,
exponential in its depth.

**Insight:** rewrite one level and let normalization's memo do the recursion. Do not
duplicate a shared `ite` tree.

```cpp
if (b.is_basic(n, OP_ITE)) {
    // As in the legacy rewriter, do not duplicate a shared ite tree.
    auto then_branch = b.a.arg(n, 1), else_branch = b.a.arg(n, 2);
    if (single_use(then_branch) || single_use(else_branch) ||
        !b.is_basic(then_branch, OP_ITE) || !b.is_basic(else_branch, OP_ITE)) {
        auto t = extract_node(high, low, then_branch);   // plain extract node: constant-time folds only
        auto e = extract_node(high, low, else_branch);
        return b.mk_basic(OP_ITE, {b.a.arg(n, 0), t, e});
    }
    return b.mk_bv(OP_EXTRACT, {n}, 2, params);          // leave it; no exponential push
}
```

`countbitssrl032` went from 41 s with an overflow to 0.01 s.

### Allocation-free `equal` fast path

Structural equality allocated a worklist and a visited-pair map on every call. Most calls
are decided at the top, so those cases now return before anything is allocated.

```cpp
x = a.find(x);
y = a.find(y);
if (x == y) return true;                        // hash-consed identity
if (!shallow(x, y)) return false;               // sort, kind, arity, declaration
bool children_equal = true;
for (unsigned i = 0; i < n && children_equal; ++i)
    children_equal = a.find(t.arg(x, i)) == a.find(t.arg(y, i));
if (children_equal) return true;
// only now: sbuffer worklist + pair memo
```

`bitwise` also deduplicates wide operand lists through a hash filter instead of a
quadratic scan.

---

## Round 2 (2026-12-23): sorted operand lists, identity sets, dense import index

**Symptom.** `umulov`/`smulov` chains (640-768 deep) took 39 s to over 60 s, and
`float_div2` spent 35% of its time importing.

- **The sort created new nodes.** `bitwise` always sorted its operands with `compare`.
  Even when the list was already sorted, the sort produced a new vector, which built a new
  node, which was then renormalized. Sorting now runs only when `std::is_sorted` fails.
  A synthetic chain went from 50,020 visits to 3,020.

  ```cpp
  auto lt = [&](node_id x, node_id y) { return b.compare(x, y) < 0; };
  if (!std::is_sorted(args.begin(), args.end(), lt))
      std::sort(args.begin(), args.end(), lt);
  ```

- **Hash fan-out.** The depth-4 structural hash still reached into k-argument flattened
  prefixes, which is cubic over a chain. It now hashes at most four children per node
  (`max_fanout`), as shown in round 0.
- **Identity-keyed duplicate sets.** With hash-consing, duplicates share a representative,
  so `junction` and `bitwise` key their duplicate sets by representative index, like
  legacy pointer sets. This is `identity_index`, refined in round 5.
- **Dense import index.** The bridge's `u_map` from row to import position became per-kind
  dense vectors. `node_id.index` carries the node kind in its top three bits, so a single
  vector would be enormous; the first attempt did that and cost 1 s per run.

---

## Round 3 (2026-12-24): depth in comparisons, bounded ITE equality, batched imports

### Order by depth before descending

BMC terms compare `f^k(x)` against `f^(k+1)(x)`. Arena's `compare` walked both chains;
`ast_lt` decides on depth immediately.

```cpp
// Like ast_lt, order by depth before descending. A row's depth is fixed at
// creation, so the order stays a strict weak ordering after redirection.
unsigned hx = t.depth(x.index), hy = t.depth(y.index);
if (hx != hy)
    return hx < hy ? -1 : 1;
```

`bmc-bv_ex30` dropped from 14.7 million comparison pairs and 2.17 s to 0.24 s.

### Budgeted equality in the ITE rules

`conditional` asked whether two branches are equal with full structural `equal`, which
explored same-shaped shift terms down to their leaves. Legacy compares ITE branches by
pointer. Here equality is bounded to identity plus shallow children, and a miss is
conservative: the rule just does not fire.

```cpp
auto same = [&](node_id x, node_id y) { return b.equal(x, y, 2); };   // at most 2 node pairs
```

### Batched imports

Each formula's transaction imported its whole DAG and rolled it back, so shared subterms
were imported once per formula. `begin_batch`/`end_batch` now hold a checkpoint across the
goal: inputs and published cache results are imported once, and later hits are memo
lookups. Allocations on `float_sin2.c.20` fell from 3.46M to 90k.

---

## Round 3b (2026-12-24): per-node constant factors

At this point the arena visited fewer nodes than legacy took steps, yet spent about 4 us
per visit. The fixes reduce the work done per visit.

- **Read rows directly.** `equal`/`compare` resolve each pair with `find` once and then read
  the table rows directly. Previously every accessor (`get_kind`, `get_decl`, `num_args`,
  `depth`) resolved the representative again, about ten `find`s per pair.
- **Bounded small-set dedup.** Duplicate checks for fewer than eight operands use
  `equal(x, y, 2)`, which is close to legacy pointer equality. Missing a deep duplicate
  only keeps a redundant literal.
- **Cached parameter views.** Generated parameter classes copy the global `rewriter`
  module under a lock when constructed, and plugins constructed them per call (in
  `junction`, per operand). They are now built once per parameter generation:

  ```cpp
  template<class P> class cached_params {
      mutable std::optional<P> m_value;
      mutable unsigned m_generation = 0, m_global = 0;
  public:
      P const& get(rewriter_plugin const& owner) const {
          unsigned global = gparams::generation();          // bumped by every gparams::set/reset
          if (!m_value || m_generation != owner.m_params_generation || m_global != global) {
              m_value.reset();
              m_value.emplace(*owner.m_params);
              m_generation = owner.m_params_generation;
              m_global = global;
          }
          return *m_value;
      }
  };
  ```

- **One probe per indexed row.** `index_row` uses `try_emplace` instead of `find` followed
  by `emplace`.

Inline accessors alone measured as noise. The profile showed accessor *work*, not call
overhead, so the gains came from removing the repeated `find` calls.

---

## Round 4 (2026-12-24): open-addressed signature index, one undo entry per allocation

### Signature index without per-row allocation

Hash-consing used an `std::unordered_map` keyed by copies of each row's children: one heap
node and one key copy per row. Each row now keeps its construction-time children
(`argument::original`), and the index is a linear-probing table of row ids with cached
32-bit hashes. Rollback leaves tombstones, and the table is rebuilt when live entries plus
tombstones exceed half its capacity.

### The hash finalizer

The first open-addressed version reused a combine function that mixes bits only downward.
Aligned declaration pointers share their low bits, and the table indexes by low bits. On
one file each lookup scanned about 30,000 slots, and the file went from 0.83 s to 44 s.

```cpp
for (unsigned i = 0; i < key.size(); ++i) combine(key.child(i));
// Finalize (fmix64): the table indexes by low bits, and pointers have none.
h ^= h >> 33;
h *= UINT64_C(0xff51afd7ed558ccd);
h ^= h >> 33;
h *= UINT64_C(0xc4ceb9fe1a85ec53);
h ^= h >> 33;
return static_cast<uint32_t>(h);
```

That file dropped to 3.3 probes per lookup. The `arena.signature-probes` statistic and
`test_signature_index_constants` guard against this regressing.

### One undo entry per allocation

Every allocation journaled three entries: the allocation, a proof-history entry and a
snapshot of the new row's state. Rolling back the allocation discards the row, so the
snapshot is redundant. The proof arrays always grow together, so the allocation entry can
record where to truncate them.

```cpp
struct allocation_undo { node_kind kind; unsigned size; unsigned pins; unsigned proof; };
...
save(allocation_undo{k, size(k), pins.size(), proof_journal.size()});
...
append_record(proof_record::kind::definition, id, {});   // not journaled: undone by the allocation entry
```

Peak undo on `vlsat3_a84` dropped from 23.1 MB to 7.7 MB.

Two other changes: `distinct` caches family ids instead of looking them up by name, and
builds ASTs only for interpreted constants.

**Measured non-cause:** skipping the rollback of failed reducer attempts kept every file
within +-0.03 s, so rollback of failed attempts stayed.

---

## Round 5 (2026-12-24): lexicographic compare, inline small sets, cached options

**Symptom.** On `mcm`, sorting disjunctions of conjunctions cost 2.38 million comparison
pairs. `compare` switched to a memoized, allocating traversal whenever the first differing
children looked alike.

- **Lexicographic `compare` like `ast_lt`.** An inline frame stack descends into the next
  differing child pair only when the previous pair's subtrees are structurally equal.
  `equal` and `compare` share a pair memo whose first 64 pairs are inline and scanned
  linearly, so short comparisons do not allocate.
- **`identity_index` keeps up to eight representatives inline.** With hash-consing, only
  leaves (two `mk_var(0)` rows, for example) still need a structural check.

  ```cpp
  bool identity_index::contains(node_id n) const {
      n = b.a.find(n);
      if (wide()) return m_ids_ptr->contains(n.index);        // map allocated only when wide
      bool leaf = b.a.num_args(n) == 0;
      for (auto prior : m_small)
          if (prior == n || (leaf && b.a.num_args(prior) == 0 && b.equal(prior, n, structural_pairs)))
              return true;
      return false;
  }
  ```

- **Options read per node are copied into a struct** when parameters change. `params_ref`
  getters scan lists by name.

  ```cpp
  // Parameter lookups scan the local and global lists; options read per node are
  // copied here whenever either list changes.
  struct options {
      size_t max_memory = SIZE_MAX;
      unsigned max_steps = UINT_MAX;
      bool enable_der = true, pull_cheap_ite = false, push_ite_arith = false, push_ite_bv = false;
      bool rewrite_patterns = false;
  } m_options;
  ```

  `step()` also reads the locked global allocation counter only when `max_memory` is
  bounded, as `th_rewriter` does.

`mcm_174` went from 1.17 s to 0.92 s.

---

## Round 6 (2026-12-24): goal-wide query roots

**Symptom.** On `float_sin.c.75`, `adjust_query` was the top cost: 30.3 million query visits
for only 15,899 query nodes. The goal splits into 4,292 formulas over one shared DAG. Each
formula registered itself as a root, which walks its shared cone, and then rolled that
back.

**Insight:** in a batch the query is the whole goal. Register every root once.

```cpp
void arena_rewriter::begin_batch() {
    ...
    // The query is the whole goal: register every query root once for the batch rather
    // than once per formula, which re-walked shared cones for each formula.
    for (expr* e : m_imp->query_roots) {
        if (!m_imp->batch_roots.insert(e).second) continue;
        m_imp->arena.add_root(m_imp->bridge.import_expr(e));
    }
    m_imp->batch_work.emplace(m_imp->arena.mark());
}
...
if (!persistent || !config.batch_roots.count(term)) config.arena.add_root(root);  // per formula
```

`is_root` became O(1) through a journaled per-row `root_slots` counter. It replaced scans
of all root slots in `single_use`.

Query visits dropped from 30.3M to 111k, and time from 1.20 s to 0.76 s.

---

## Round 7 (2026-12-24): unchecked accessors, dense query counts, frame-free children

The profiles of this round's files showed only per-visit overhead:

- **Accessors validate once.** `get_kind`, `get_decl`, `num_args` and `arg` are inline and
  read the row unchecked after the validating `find`. `rewrite_builder::is` is inline, and
  `app_decl` returns the declaration or null in one call. Node-classification helpers had
  been 28% of arena-exclusive samples.
- **Query-use counts are a dense vector indexed by AST id.** They used to be an
  `unordered_map`. Query roots pin their ASTs, so the ids are stable.

  ```cpp
  unsigned_vector query_uses;
  unsigned query_use_count(expr* e) const {
      return e->get_id() < query_uses.size() ? query_uses[e->get_id()] : 0;
  }
  ```

- **Completed children skip the frame stack.** `normalize` consumed an already-normalized
  child by pushing a frame and popping it immediately. It now applies the cache hit inline:

  ```cpp
  // The enter path's cache hit, applied to a request without pushing its frame.
  auto completed = [&](node_id const& request, value& result) {
      if (!find_node_record(request, result)) return false;
      ...
      result = resolve(result);
      if (!b.can_flatten(request)) shared.insert(result.node);
      return true;
  };
  ```

The selected files improved by 10-20%.

---

## Round 8 (2026-12-24): keep the batch's work

**Symptom.** Each formula exported its shared results to an expression cache, rolled the
arena back, and imported those results again for later formulas. A re-imported result
has no rewrite records, so a rewrite that looks through it normalized its whole cone
again. On `float_sin.c.125`, 84k of 196k visits to imported terms were such repeats.

**Insight:** without proofs, nothing needs the rollback. Commit each formula's transaction
and let its rewrite records serve the later formulas.

```cpp
// Without proofs, a batch keeps each formula's work: its rewrite records then
// serve later formulas directly, instead of exporting shared results to the
// expression cache, rolling back and importing them again.
bool keep = persistent && !proofs;
normalization work(*this, proofs, keep ? nullptr : &cache, cache_all, &app_cache, input,
                   keep ? &config.batch_shared : nullptr);
...
if (keep) {
    scope.commit();            // no rollback
    guard.active = false;
    config.batch_kept = true;
}
```

Two subtleties:

- **Shared-result marks must persist with the work.** `can_flatten` reads query uses through
  a request's representative, which is now its rewritten result and has no query uses. Per
  formula, a `shared` node set covers this; across formulas it was empty, and batched
  output differed from unbatched output on 62 of 300 sampled files. The batch now owns
  `batch_shared`. A `node_set` holds bare row indices, so it is cleared whenever kept work
  is rolled back.
- **Invalidation rolls back to a mark.** If `reset_cache` invalidates kept work (a `recfun`
  change or `updt_params`), the next formula first rolls back to `batch_work`. That mark is
  taken after the roots are registered. A failed formula also marks the kept work stale.

Arena-only timeouts went from 14 to 7, and the geomean from 1.25 to 1.16.

---

## Round 9 (2026-12-24): `ast_lt`-style descent, one-read sorting, cheaper BV sums

### Descend through first differing children without state

On `mcm_182`, sorting 148 disjunctions of up to 3,773 operands took 1.16 million
comparisons. 1.05 million of them still built the memoized walk, because the first
differing children had equal shallow keys. Distinct hash-consed representatives are
almost always structurally different, so `compare` now follows first differing child pairs
downward, as `ast_lt` does. It falls back to the walk only at a structurally equal pair.

```cpp
for (node_id dx = x, dy = y;;) {
    unsigned first = 0, count = t.num_args(dx);
    node_id cx, cy;
    for (; first < count; ++first) {
        cx = a.find(t.arg(dx, first));
        cy = a.find(t.arg(dy, first));
        if (cx != cy) break;
    }
    if (first == count) {
        if (dx == x) return 0;   // identical children at the top: equal
        break;                   // unshared duplicate below: full lexicographic walk
    }
    if (int r = shallow(cx, cy)) return r;
    dx = cx; dy = cy;            // descend, no frame stack, no memo
}
```

Comparison walks on `mcm_182` dropped from 1.05M to 0.

### Sort with each operand read once

`std::sort` calls the comparator O(n log n) times, and each call re-read both operands'
rows. `sort_nodes` reads each operand's key and child representatives once, then sorts an
index permutation. Its comparator decides most pairs from the precomputed keys and returns
exactly what `compare` would, so the order is identical.

```cpp
struct key { node_id rep; ast_kind kind; unsigned id, num_args, depth, children; };
...
if (x.id != y.id)             return x.id < y.id ? -1 : 1;
if (x.num_args != y.num_args) return x.num_args < y.num_args ? -1 : 1;
if (x.depth != y.depth)       return x.depth < y.depth ? -1 : 1;
for (unsigned i = 0; i < x.num_args; ++i) {
    auto cx = children[x.children + i], cy = children[y.children + i];
    if (cx == cy) continue;
    if (int r = compare(cx, cy)) return r;
    return compare(x.rep, y.rep);   // structurally equal children: defer to compare
}
```

`test_sort_nodes_matches_compare` checks that the result equals `std::sort` with `compare`,
including after a replacement.

### Cheaper BV sums and equations

- **Small sums skip the hash index.** BV `collect` built a `structural_index` and an
  `unordered_map` per call. It now matches up to eight terms linearly and builds the
  buckets only for wider sums. Equal terms share a hash, so the first match is the same.
- **Unchanged equations are recognized cheaply.** `normalize_eq` first checks whether the
  summands contain a numeral, a product or two equal summands. Without any of these the
  equation cannot change, so it returns before building monomials.

### Discard instead of rolling back

`arena-simplify`'s tactic is wrapped in `cleanup_tactical`, which destroys the rewriter
after each application. Rolling the whole kept batch back first (7% of samples) was
pointless:

```cpp
// cleanup_tactical discards the rewriter after this call. Discarding it here
// also releases the batch with the arena, instead of first undoing every
// update the batch kept.
struct discard_scope {
    arena_simplify_tactic& t;
    ~discard_scope() { t.cleanup(); }
} discard{*this};
rewriter->begin_batch();
```

`mcm_182` went from 1.48 s to 1.12 s.

---

## Round 10 (2026-12-24): `concat` no-ops, run fusion, fewer allocations

**Symptom.**
- On `float_sin.c.125`, `concat` was the most expensive operator. 76% of its 34k calls
  scanned every argument, rebuilt the same application and reported a rewrite.
- The allocator took 12.8% of samples.

**Insight 1: detect "nothing to do" in one pass and say so.** A concatenation changes only
with a nested concat, adjacent numerals or adjacent contiguous extracts of one term.

```cpp
bool bv_rewriter::concat_changes(argument_view args) const {
    ...
    for (auto n : args) {
        auto* d = b.a.app_decl(n);
        ...
        if (k == OP_CONCAT) return true;
        if (numeral && prior is a numeral) return true;
        if (k == OP_EXTRACT && prior is OP_EXTRACT &&
            prior->get_parameter(1).get_int() == d->get_parameter(0).get_int() + 1 &&
            b.equal(b.a.arg(prior_node, 0), b.a.arg(n, 0)))
            return true;
        prior = d; prior_node = n;
    }
    return false;          // reduce() returns BR_FAILED, as legacy does
}
```

**Insight 2: fuse a run once, not pairwise.** Fusing adjacent numerals pairwise allocated a
node at every step: `((_ repeat 64) #b0)` built 63 intermediate numerals. `concat` now
accumulates a run of numerals or contiguous extracts and builds it once when the run ends.

**Insight 3: allocation is a per-call constant.**
- Hot `vector<node_id>` temporaries became stack `sbuffer`s.
- Monomial factors became an inline `sbuffer<node_id, 2>`.
- The `u_map`s in `bitwise`/`distinct` and the `unordered_map` in `collect` allocate even
  when empty on MSVC; they are now created only when used.

Arena-only timeouts went from 5 to 3.

---

## Round 11 (2026-12-24): report unchanged results; skip lookups that must miss

### Unchanged is `BR_FAILED`

Timing each operator on `mcm_182` split its calls into changed and unchanged:

| Operator | Calls | Unchanged |
|---|---:|---:|
| `bvadd` | 86,976 | 86,976 |
| `and` | 86,977 | 86,977 |
| `=` | 114,956 | 92,906 |

Every unchanged Boolean result was still reported as `BR_REWRITE_FULL`, after rebuilding
the same application through a declaration lookup and a hash-cons probe. Legacy reports
`BR_FAILED`. The plugin now returns `BR_FAILED` when the result is the input's
representative, and `junction`/`equality` rebuild through `mk_like`, which returns the
original when it already is that application:

```cpp
node_id rewrite_builder::mk_like(node_id original, family_id family, decl_kind kind, argument_view args) {
    if (original.valid()) {
        auto o = a.find(original);
        auto* d = a.app_decl(o);
        if (d && d->get_family_id() == family && d->get_decl_kind() == kind &&
            d->get_num_parameters() == 0 && a.num_args(o) == args.size()) {
            bool same = true;
            for (unsigned i = 0; i < args.size() && same; ++i)
                same = a.find(a.arg(o, i)) == a.find(args[i]);
            if (same) return o;                    // no declaration lookup, no hash-cons probe
        }
    }
    return mk(family, kind, args);
}
```

`not` is reduced only over `true`, `false` or a negation, since nothing else changes.

### Unchanged BV sums with negated summands

Round 10's `sum_changes` recognized only half of the unchanged sums. The rest contain a
negated summand such as `(bvneg (bvshl X1 S11))`. Above width one, `(bvneg t)` is a
monomial with coefficient -1, and `render` builds it back as `(bvneg t)`. Duplicates are
checked on the negated term, so `x + -x` still changes. At width one, -1 equals 1, so the
negation does rewrite.

```cpp
auto factor = [&](node_id n) { return b.is_bv(n, OP_BNEG) ? b.a.arg(n, 0) : n; };
bool wide = b.bv.get_bv_size(b.a.get_sort(args[0])) > 1;
for (unsigned i = 0; i < args.size(); ++i) {
    auto n = args[i];
    if (b.is_bv(n, OP_BNEG) ? !wide || !plain(b.a.arg(n, 0)) : !plain(n)) return true;
    for (unsigned j = 0; j < i; ++j)
        if (b.equal(factor(args[j]), factor(n))) return true;   // x + -x combines
    if (i > 0 && bv_params().bv_sort_ac() && b.compare(args[i - 1], n) > 0) return true;
}
return false;
```

BV `polynomial` dropped from 5.6-6.6% of samples to 2.8-3.6%.

### Skip hash-cons lookups that must miss

**Question asked during this round:** when a new node is created over a child that has no
parents, can the hash-table lookup be skipped?

Yes. Every row's edges are in its children's use lists, and an edge leaves a child only
when that child is replaced. Rollback removes rows together with their edges. So a valid,
unreplaced row without uses is no row's construction argument, and the lookup must miss.

```cpp
// ... So no row has a construction signature over an unreplaced child without uses,
// and looking up an application over such a child, typically one just built, must miss.
bool has_unused_child(unsigned count, node_id const* args) const {
    for (unsigned i = 0; i < count; ++i)
        if (contains(args[i]) && !replaced(args[i]) && !first_use(args[i].index).valid())
            return true;
    return false;
}
```

- **How often it applies:** 48% of constructions on `mcm_182`, none of which had hit.
  Lookups drop from 1.39M to 1.12M.
- **Time:** an A/B showed no difference beyond noise. A miss costs about 1.5 probes, and
  the new row is still hashed when inserted.
- **Why keep it:** it is sound and removes work, but it is not a speed source.

Arena-only timeouts went from 3 to 2.

---

## Round 12 (2026-12-24): measure directly, then sort and log cheaply

Round 12 again targeted `mcm_182`/`mcm_183`. Its first lesson is about measurement: the
sampling profile blamed `internal_symbol_tables::get_str` (parameter lookups) and
`memory::reallocate`. Caching parameter values as plain fields, and replacing the logs'
reallocation, changed nothing measurable. The `get_str` samples were folded code with the
wrong symbol. Scoped wall-clock timers around a dozen functions found where the time went
instead: the disjunction sort (141 ms of about 770 ms of normalization), allocation (175 ms
for 828k rows) and lazy signature indexing (72 ms).

### Sort by preorder keys

`compare` is lexicographic over the *preorder* of shallow keys (kind, declaration,
arity, depth): it descends only into children that differ by identity, and identical
children have identical preorders. So a short preorder prefix, read once per operand,
decides most comparisons without touching rows again:

```cpp
static constexpr unsigned prefix_nodes = 8;
...
auto cmp = [&](key const& x, key const& y) {
    if (x.rep == y.rep) return 0;
    unsigned n = std::min(x.size, y.size);
    for (unsigned i = 0; i < n; ++i) { /* compare packed (kind,id) and (arity,depth) */ }
    if (x.complete && y.complete) return 0;   // structurally equal (unshared duplicates)
    return compare(x.rep, y.rep);             // prefix ran out, or a binder
};
```

The order is exactly `compare`'s; `compare` remains the fallback when operands share a
large first child. `compare` itself now reads each row once through
`arena_table::shape(index)` (declaration, depth, arity and argument slots in one switch)
instead of about a dozen kind dispatches per step. On `mcm_182` the sort fell from 141 ms to
66 ms and `compare` from 84 ms to 32 ms.

### Logs grow by pages

The undo journal, the proof-version journal and the child-version log reached 170 MB on
`mcm`. As `svector`s, every growth step copied and faulted in a fresh copy. `paged_log<T>`
appends fixed 4,096-entry pages instead:

```cpp
void push_back(T const& value) {
    if ((m_size >> Shift) == m_pages.size())
        m_pages.push_back(static_cast<T*>(memory::allocate(sizeof(T) * page_size)));
    new (&(*this)[m_size]) T(value);
    ++m_size;
}
```

This lowered peak memory on `mcm_182` from 481 MB to 428 MB. The time saved was within
noise.

### Enter a missed row with the hash already computed

A failed `find_app` has computed the signature hash. Previously the row built next was
hashed and probed again when the next lookup indexed it lazily. `index_new_row` enters it
immediately, when it is the next row to index:

```cpp
uint32_t hash = 0;
auto id = m_imp->table::find_app(decl, count, args, visit, &hash);
if (id != node_id{}) { ...; return id; }
id = mk_app(decl, count, args);
m_imp->index_new_row(id, hash, visit);
```

### Outcome

In isolation `mcm_182` went from 1.03 s to 0.90 s and `mcm_183` from 1.00 s to 0.89 s
(`simplify`: 0.34 s). The full benchmark was flat: geomean 1.10, the same two arena-only
timeouts under 20-way load. The remaining cost is structural. Each arena node carries undo,
version and use-list bookkeeping that hash-consed ASTs do not, so allocation alone takes
about 200 ns per row.

---

## Round 13 (2026-12-24): per-formula overhead

The geomean (1.05 vs 1.04) and the four arena-only timeouts are not regressions: the
sea-mlir rounds changed the code between round 12 and round 13, and all four timeouts
are files whose parse alone takes 1.3-1.4 s, as in the
[round 13 run](ARENA_PERF.md#round-13-2026-12-24-per-formula-overhead).

Round 13 picked its files by isolated tactic time rather than by the end-to-end ratio. Files
whose ratio looks worst are tiny (at most 10 ms in isolation), so their ratio is noise. The
five largest isolated gaps were `mcm_182`, `mcm_179`, `Bouvier_vlsat3_a84`,
`picorv32_mutAX` and `float_sin.c.125`.

### Global defaults are read once per change, not once per formula

`Bouvier_vlsat3_a84` has 120,000 tiny assertions. The profile showed `params::get_bool`,
`gparams::get_module` and string lookups under `run_transaction`. `prepare_plugins()` runs
once per formula and called `refresh_global_rewriter_params()`. That call looked up the
`rewriter` module in `gparams`, copied its parameters and re-read seven options. Global
defaults change only through `gparams::set`/`reset`, which bump `gparams::generation()`,
so the refresh is now skipped while the generation is unchanged:

```cpp
void refresh_global_rewriter_params() {
    // Read the generation first, so a concurrent change is picked up by the next refresh.
    m_rewriter_generation = gparams::generation();
    auto defaults = gparams::get_module("rewriter");
    ...
}
void prepare_plugins() {
    if (m_rewriter_generation != gparams::generation()) refresh_global_rewriter_params();
    ...
}
```

Local parameters are unaffected: `updt_params` refreshes the options directly. An
existing test sets `rewriter.max_steps` globally between two calls on a live rewriter. It
fails when the guard never refreshes, so it covers the staleness this cache could
introduce.

### Formulas of a batch are already imported

`begin_batch` imports every goal formula as a query root. The per-formula `import_expr`
call then set up a checkpoint, an `expr_ref` and a work list only to find the root already
imported. It now returns at once:

```cpp
// Batch formulas are imported when the batch registers its roots.
if (is_imported(e)) return m_arena.find(import(e));
```

### Outcome

Isolated tactic time (s), best of three:

| File | simplify | arena before | arena after |
|---|---:|---:|---:|
| `mcm_182` | 0.31 | 0.91 | 0.88 |
| `mcm_179` | 0.15 | 0.50 | 0.45 |
| `Bouvier_vlsat3_a84` | 0.15 | 0.39 | 0.35 |
| `picorv32_mutAX` | 0.06 | 0.21 | 0.20 |
| `float_sin.c.125` | 0.24 | 0.45 | 0.47 |

The full benchmark stayed within noise: geomean 1.05, 575 files faster.

Two observations narrow where the remaining gap lies:

- **Not all of the gap is overhead.** On `Bouvier_vlsat3_a84` arena's output has 240,000
  nodes against simplify's 360,000, and on `picorv32_mutAX` 77,000 against 114,000.
  `bv_rewriter::bitwise` alone takes 13% of the Bouvier profile, so part of the time buys a
  third fewer nodes.
- **On `mcm`, the hash-consing core dominates.** `ast_manager::register_node_core`,
  `find` and `ast_table` insertion take the largest exclusive shares, ahead of `junction`
  sorting.

A stack buffer replacing the per-import work list was measured and showed no gain, so it
was not kept.

---

## Where the gap remains

After round 12 the arena still loses on `mcm_182`/`mcm_183`: about 0.90 s against 0.34 s
in isolation. Round 11 profiles pointed to three places; round 12 addressed the sort and
the logs' growth:

- **`junction` (8-10%):** sorting disjunctions of thousands of conjunctions, and the
  per-operand duplicate set.
- **`find` (8% exclusive):** representative hops on every argument read.
- **Memory:** about twice the legacy peak on `mcm`, driven by 2 million child-version
  entries and 102 MB of peak undo. These records are kept with proofs off, because export
  rebuilds terms from them.

The scheduled rounds continue until a fresh benchmark shows:
- no arena-only timeouts;
- a geomean of at most 1.0;
- no file more than 1.2x and 50 ms slower, confirmed in isolation.
