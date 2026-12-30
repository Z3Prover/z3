# AIG arena: lookahead simplification of and-inverter graphs

Status: `src/tactic/aig/aig_arena.cpp` and `src/tactic/aig/aig_arena2.cpp` (section 8) are written\nbut **not compiled, registered or run**.
This report compares it with `src/tactic/aig/aig.cpp` (and `aig_tactic.cpp`), and lists
the integration steps and the validation plan. See also `ARENA_PORTING_GUIDE.md` P2-6,
which keeps AIG nodes out of arena2 and calls for a specialized AIG arena.

## 1. Design in one page

| Component | `aig.cpp` | `aig_arena.cpp` |
|---|---|---|
| Node store | heap `aig` objects (32 bytes), pointer literals with bit 0 = sign | dense `svector<node>`; literal = `2*id + sign`; node 0 = true |
| Structural hash | `chashtable` on the child pair | `unordered_map<uint64_t, unsigned>` on the sorted child pair |
| Fanout | none (reference counts only) | use-cell lists `{parent, next}`, lazily validated |
| Undo | none | journal of hash inserts, `refs` and use-list heads; node and cell stacks shrink on rollback |
| Rewriting entry point | `mk_node` (two-level rules at construction) | `reduce` (the same rules), applied at construction **and** whenever `replace` changes a fanin |
| Global pass | `max_sharing` (re-association) | functional hashing over cuts, sharing, then lookahead rewriting; up to `aig_arena_passes` rounds |
| Output | `aig2expr` (ite/iff detection, OR flattening, split of root conjunction) | ported unchanged (`to_expr`) |
| Tactic | `aig`, fails under proofs, 1.2x size guard | `aig-arena`, same dependency handling, guard and proof policy |

The lookahead loop has the same shape as `arena2_query_lookahead`:

1. pick a cut;
2. dereference the node's maximum fanout-free cone (MFFC);
3. `begin_trial`, build a candidate, measure its cost, `rollback`;
4. keep the best gain;
5. replay the winner outside any trial and call `replace`.

Cost counts new nodes plus existing nodes that only the MFFC kept alive.
`gain = |MFFC| - cost`, and a rewrite is committed only when `gain > 0`
(`aig_arena_zero_gain` also allows 0).

`replace(x, y)` redirects roots and fanouts, re-reduces each fanout with the two-level rules
and cascades:

- if a fanout becomes a literal or a duplicate of an existing node, it is replaced in turn;
- a dead node forwards through `m_repl`;
- before any replacement, the cycle check `reaches(y, x)` runs with a budget; if the budget is
  exhausted, it answers "reaches", so the replacement is skipped.

## 2. Coverage of `aig.cpp` rules

Every rule of `mk_node` (`aig.cpp` L211-417) is ported literally in `aig_arena::reduce`, keeping
its order and its `goto start` restarts.

| # | `aig.cpp` rule | Form | `aig_arena` |
|---|---|---|---|
| 1 | constant | `true∧r = r`, `false∧r = false` (both sides) | `reduce`, same |
| 2 | idempotence / contradiction | `l∧l = l`, `l∧¬l = false` | `reduce`, same |
| 3 | contradiction, one AND | `(a∧b)∧r = false` if `a=¬r` or `b=¬r` | same, both orientations |
| 4 | subsumption, one NAND | `¬(a∧b)∧r = r` if `a=¬r` or `b=¬r` | same |
| 5 | absorption | `(a∧b)∧a = (a∧b)` | same |
| 6 | substitution | `¬(a∧b)∧a = ¬b∧a` (restart) | same |
| 7 | contradiction, two ANDs | `(a∧b)∧(c∧d) = false` on any cross complement | same |
| 8 | idempotence, two ANDs | drop a shared child (four ordered tests) | same order |
| 9 | subsumption, NAND∧AND | `¬(a∧b)∧(c∧d) = (c∧d)` on cross complement | same, both orientations |
| 10 | substitution, NAND∧AND | `¬(a∧b)∧(c∧d) = ¬a∧(c∧d)` if `b∈{c,d}` | same, both orientations |
| 11 | resolution | `¬(a∧b)∧¬(a∧¬b) = ¬a`; `¬(a∧b)∧¬(¬a∧b) = ¬b` | same (relies on child order, as in `aig.cpp`) |
| 12 | n-ary AND/OR | sort by id, inverted first; left-deep chain | `mk_and_chain`, same order |
| 13 | ite/iff/xor/implies | both `aig_default_gate_encoding` encodings; `xor = iff(¬a,b)`; `implies = or(¬a,b)` | same |
| 14 | `max_sharing` (L1048-1320) | `(a∧b)∧c → a∧(b∧c)` when `b∧c` exists | `share_node`: both sides and both inner orders; requires the inner node to have one reference and checks for cycles. Lookahead also re-creates sharing in synthesized cubes (`mk_and_tree` builds existing pairs first). |
| 15 | `expr2aig` | true/false/not/and/or/xor/implies/Bool ite/Bool `=` (2 args); other terms become variables | same; non-binary Bool `=` raises the same exception |
| 16 | `aig2expr` | `is_ite`/`is_iff` detection, AND as `not(or ...)`, flattening of single-reference positive ANDs, split root conjunction | ported (`is_ite`, `to_expr`); iff appears as `ite` with `t = ¬e` |
| 17 | tactic behaviour | per-formula for dependencies, conjunction otherwise, 1.2x guard, proofs rejected | same |

Differences that are not rule changes:

- **Ids.** `aig.cpp` numbers variables below `UINT_MAX/2` and AND nodes above it. The arena uses
  one dense counter. The rules only need *a* consistent order, so the `SASSERT`-guarded cases of
  rule 11 are still impossible: the children of a node are sorted by literal.
- **Rule reach.** The rules run on every fanin change during `replace`, not only at
  construction. This is strictly more application of the same rules, and it is what makes
  replacements cascade.
- **Sharing condition.** `max_sharing` keys on reference counts over the whole tree. `share_node`
  applies the rewrite only when it strictly frees the inner node. In the other cases, lookahead
  over the cut `{a, b, c}` finds the same rewrite if it has positive gain.

**Conclusion: all of `aig.cpp`'s rules are covered.** Rules 1-13 are covered by a literal port.
Rule 14 is covered by `share_node` plus gain-driven re-association. Rules 15-17 are covered by the
ported conversion and tactic.

## 3. What cuts add: gates with up to 6 inputs

Each live AND node has up to `aig_arena_cuts` (8) K-feasible cuts, with K ≤ `aig_arena_cut_size`
(6, the maximum).

- **Function.** A cut's function is a 64-bit truth table, replicated so that tables over fewer
  variables are well-defined.
- **Merging cuts.** When two child cuts merge, `stretch` maps each child table onto the union of
  leaves, and `compact` drops leaves the function does not depend on.
- **Pruning.** Dominated cuts (supersets of another cut) are pruned, and smaller cuts are kept first.

| Gate class | `aig.cpp` | `aig_arena.cpp` |
|---|---|---|
| 2-input, two-level (a node and its grandchildren) | rules 1-11 | rules 1-11, plus every cut of ≤ 4 leaves spanning two levels |
| constant node (unsatisfiable or valid cone) | only if two-level | any cone whose cut table is 0 or all ones (`compact` gives a 0-leaf cut) |
| buffer / inverter (cone equal to one input) | only if two-level | 1-leaf cut with table `x` or `¬x` (projection) |
| 3-input gates (maj, mux, xor3, and3 …) | structural only | functional hashing; rewritten when `aig_arena_rewrite_cut_size ≥ 3` (default 4) |
| 4-input gates | structural only | functional hashing; lookahead rewriting by default |
| 5- and 6-input gates | structural only | functional hashing by default; rewriting when `aig_arena_rewrite_cut_size` is 5 or 6 |
| duplicate functions with different structure | not detected | merged when a cut has the same leaves and the same table up to complement |

**Functional hash (6 inputs, 64-bit tables).** The key is `(sorted leaf ids, table)`. The table
is normalized so that bit 0 (the all-false minterm) is 0, and complements share a key and carry a
phase bit. All 2^(2^6) functions of 6 variables fit in one `uint64_t`.

On a hit with another live node, the node whose replacement passes the cycle check is replaced by
the other node's literal, with the phase applied. This finds every duplicate whose two nodes share
a common ≤ 6-leaf cut among the enumerated ones. The cut limit and pruning can miss duplicates
that only share larger or pruned cuts.

**Lookahead re-synthesis** for a cut with k ≤ `rewrite_cut_size` leaves tries:

- constant or projection;
- the ISOP (Minato-Morreale) of `f`, built as a NAND of NAND cubes;
- the ISOP of `¬f`, complemented;
- for each variable that `f` depends on, up to `aig_arena_synthesis_depth` nested levels (default 1):
  - XOR decomposition when `f|x=1 = ¬f|x=0`;
  - otherwise Shannon expansion `ite(x, f|x=1, f|x=0)`, for `k ≤ 5`.

Every option is costed inside a trial; cubes reuse existing AND pairs first. The cheapest option is
compared against the MFFC size.

## 4. What is not covered

| Gap | Why it matters | Possible follow-up |
|---|---|---|
| No exact NPN-class library (ABC `rewrite` uses precomputed 4-input subgraphs) | ISOP, XOR and Shannon synthesis can miss the optimal structure, e.g. for majority or parity mixed with AND | add the 222 4-input NPN classes with optimal AIG templates, keyed by canonical table |
| No SAT sweeping / fraiging beyond cuts | equivalences that need larger cuts or reasoning remain | random simulation signatures plus SAT confirmation, as a separate pass |
| No balancing or depth objective | rewrites count nodes only; depth may grow (`aig_arena.cpp`; `aig_arena2.cpp` never increases depth, section 8) | add a level column and reject rewrites that raise depth (ABC `-l`) |
| Cut enumeration is local and limited (8 per node) | some duplicates are missed | priority cuts by area flow; recompute cuts after replacement waves |
| Functional key requires *identical* leaves | equivalence under leaf permutation or complement (NPN) across different leaf sets is out of scope | canonicalize the leaf order with the table (NPN canonical form) |
| No proofs | same as `aig`; the tactic fails under proof generation | an AIG equivalence certificate could reuse the arena2 lookahead proof hooks |
| Cycle check has a budget | when exhausted, replacements are skipped (sound, incomplete) | maintain levels to order merges without a DFS |

Soundness argument:

- every committed replacement is `node ↔ literal` over the original inputs;
- it is justified either by a two-level identity or by equality of truth tables over a common cut;
- a cut table is the node's exact function of the cut leaves.

So replacements are equivalences and are valid for all assertions. `aig_arena_check` compares 64
random simulation patterns per root before and after, as a debugging aid.

## 5. Cost and memory

- **Per node:** 28 bytes of node data, plus side columns (replacement, three stamps, a counted flag)
  and up to 9 cuts of 40 bytes each.
- **Cuts:** computed on demand with an iterative stack.
- **Rewriting work:** per node, up to `cuts × (2 + 2k)` trial builds of at most a few dozen AND
  nodes each.
- **Trial overhead:** each trial appends journal entries; rollback is linear in what the trial
  did. This replaces `aig.cpp`'s strategy of building the whole result and comparing sizes once.
- **Expected cost:** a few times `aig` on the post-bit-blast `qfbv` inputs. The pass count and cut
  limits bound it, and `max_memory` and cancellation are checked on every allocation and
  replacement wave.

## 6. Integration (not done)

1. Add `src/tactic/aig/aig_arena_tactic.h`:

   ```cpp
   tactic* mk_aig_arena_tactic(params_ref const& p = params_ref());
   Z3_ADD_TACTIC(aig_arena, "aig-arena", "simplify Boolean structure using AIGs with cut-based lookahead.", mk_aig_arena_tactic());
   ```

   This mirrors `aig_tactic.h`. Then drop the forward declaration (and its default argument)
   from `aig_arena.cpp` and include the header instead.
2. Add `aig_arena.cpp` to `SOURCES` and the header to `TACTIC_HEADERS` in
   `src/tactic/aig/CMakeLists.txt`.
3. Compile and fix the issues expected from writing without a compiler: `svector` of
   non-trivially-copyable types, missing includes such as `util/memory_manager.h`, and
   const-correctness of `reduce` and `lookup`.
4. Optionally offer `aig-arena` in place of `aig` behind a parameter in `qfbv_tactic.cpp` (L159,
   `if_no_proofs(mk_aig_tactic())`), `qflia` (L96) and `qfidl` (L84).

## 7. Validation plan

**Unit tests**, in a new `src/test/aig_arena.cpp` or through `(apply aig-arena)`:

- each `mk_node` rule 1-11 on minimal formulas;
- encodings with `aig_default_gate_encoding` true and false;
- `max_sharing` re-association;
- 3-input majority and xor3 duplicates with different structure (functional merge);
- constant cones, e.g. `(a∧b)∧¬(a∨b)` → false;
- a cascade where one replacement exposes a two-level rule upstream;
- cycle-rejection cases.

**Differential testing:** for random Boolean formulas, check that `(and f (not (aig-arena f)))`
is unsat, and also run with `aig_arena_check=true`.

**Benchmarks:** QF_BV post-bit-blast goals (`(then simplify bit-blast aig)` against
`(then simplify bit-blast aig-arena)`), comparing:

- AIG size (`aig-arena.nodes-before/after`);
- output expression count;
- end-to-end SAT time;
- tactic time.

Report rewrites, merges and gain from the statistics counters.

## 8. `aig_arena2.cpp`: the same simplifier on arena2, with measured commits

`aig_arena.cpp` estimates a rewrite's gain from the maximum fanout-free cone (MFFC): nodes freed
minus nodes added. It then replays the winner, trusting the estimate. `aig_arena2.cpp` instead runs
every rewrite inside an arena2 trial and measures the outcome.

| Step | arena2 mechanism |
|---|---|
| Representation | binary `and` and `not` terms in an `arena2::rewrite_arena`, built with `rewrite_builder::mk_basic`; atoms are imported with `import_expr` |
| Trial | `rewrite_arena::mark()`, then `rollback()` unless committed (nested for chains) |
| Apply | `rewrite_arena::replace(n, target, rule)` with rules `aig.constant`, `aig.duplicate`, `aig.share`, `aig.isop`, `aig.xor`, `aig.shannon` |
| Local rewrites after a replacement | parents (`parents()`) are re-reduced with the `aig.cpp` two-level rules (`aig.two_level`); hash-consing merges duplicates, and the cascade continues upward |
| Measure | `query_transitions(mark, born, died)`: the query nodes the trial made live or dead |
| Commit | only if AND gates do not grow, nodes do not grow (`aig_arena2_pareto`, default true), and `(ands, nodes, edges)` strictly decreases lexicographically |
| Joint chains | a non-improving step may be followed by cheap steps (constant, projection, duplicate, re-association) at the nodes it created and their users, up to `aig_arena2_depth` (2). The chain is judged against its starting mark, as in arena2's `query_lookahead::run_local`. |
| Cycle check | none: a replacement must satisfy `depth(to) <= depth(from)`, where `rewrite_arena::depth` is the O(1) height of the stored term (see below) |
| Export | `export_term`, then a readable form: n-ary and/or flattening of single-use gates, ite/iff detection |

So the commit rule is a measured guarantee: no committed trial increases the AND count or the node
count of the network reachable from the goal's roots. This is the guarantee asked for in
section 1's caveats, which `aig_arena.cpp` only estimates.

Why this tactic does not reuse arena2's `query_lookahead` driver and plugin interface:
- `arena_rewriter` registers its own `basic_rewriter` for the basic family and rejects a second
  plugin for that family.
- `lookahead_query` is private to `arena_rewriter`'s friends, such as `solve_eqs_arena`.
- `query_cost::weight` gives Boolean connectives weight 0, so a Boolean rewrite would be judged
  only on nodes and edges.

`aig_arena2.cpp` therefore implements the same trial, measure and commit loop over the public
`rewrite_arena` API and counts AND gates explicitly. A later arena2 change could make it a
lookahead plugin instead. That would need:
- a way to install candidate hooks for the basic family alongside `basic_rewriter`;
- a public lookahead entry point;
- an AND weight in `query_cost`.

Differences from `aig_arena.cpp`:

| | `aig_arena.cpp` | `aig_arena2.cpp` |
|---|---|---|
| Gain | estimated: MFFC minus cost, then a trusted replay | measured: born minus died nodes, per trial |
| Non-growth guarantee | holds for AIG node count if the replay matches the estimate | enforced on every commit (AND gates and nodes) |
| Joint rewrites | none | chains of up to `aig_arena2_depth` steps |
| Speed | dense private nodes, cheap trials | each trial pays for arena journaling and hash-consed term construction; no traversal for cycles |
| Cycles and depth | budgeted DFS (`reaches`); depth may grow | height rule: no DFS, and depth never grows |
| Synthesis inside a candidate | picks the cheapest strategy by nested trials | one candidate per strategy, measured by the outer trial; inner functions use the smaller cover |
| Rules, cuts and the 64-bit functional hash | sections 2-3 | same |
| Proofs | fails under proofs | fails under proofs; the arena already records rule names, but resynthesis has no proof certificate |

### Height instead of an occurs check

A replacement `from -> to` could create a cycle if `to`'s current cone contains `from`.
`aig_arena2.cpp` never searches for that. It accepts a replacement only if
`depth(to) <= depth(from)`, where `depth` is the height of the representative's stored term.

**Why this rules out cycles.** Arena2 stores immutable terms and computes their heights when they
are created. A node's current argument is the representative of its stored child. Each replacement
in that child's history was required to be no taller, so the current argument is no taller than the
stored child, which is strictly shorter than the node. Every edge of the current network therefore
descends in height. A path from `to` to `from` would need `depth(to) > depth(from)`, which the
rule forbids.

**Effects of the rule:**
- **Re-reduction needs no check.** A re-reduced parent is built from its current arguments, so it
  is never taller than the parent.
- **Duplicates.** Functional duplicates replace the taller of the two nodes by the shorter one.
- **Depth guard.** The rule gives section 4's missing depth guard for free: the network's depth
  never grows.
- **Fewer accepted rewrites.** Rewrites that would deepen a cone are rejected even when they save
  nodes, for example re-association `(a∧b)∧c → a∧(b∧c)` when `c` is the tallest operand. This is
  the same tradeoff as ABC's level-preserving rewriting.

`aig_arena.cpp` cannot use this rule as cheaply. It edits fanins in place, so heights would have to
be updated upward after each replacement. That is why it keeps the budgeted search.

Integration also needs `arena2` in the aig component's `COMPONENT_DEPENDENCIES` in
`src/tactic/aig/CMakeLists.txt`, plus its own `aig_arena2_tactic.h` with
`Z3_ADD_TACTIC(aig_arena2, "aig-arena2", ..., mk_aig_arena2_tactic())`.

Measuring the effect: run `aig`, `aig-arena` and `aig-arena2` after `bit-blast` on the same QF_BV
goals. Compare:
- `aig-arena2.ands-before/after`, commits, joint chains and rejected trials;
- for `aig-arena`, nodes and gain;
- output expression counts and SAT time.

The difference between the estimated gains of `aig-arena` and the measured commits of
`aig-arena2` shows how often MFFC estimates disagree with the real network.