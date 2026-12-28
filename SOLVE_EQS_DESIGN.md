# Avoiding repeated occurs checks in arena equation solving

**Recommendation.** Replace per-candidate occurs checks with one graph per
solving phase. Its vertices are shared term representatives. Its edges are
subterm edges plus one edge for each candidate substitution, from the LHS
vertex to its RHS. Run one SCC pass. A candidate edge outside every
nontrivial SCC can never lie on a cycle, so it needs no further check.
Resolve only the cyclic cores. The preferred method is a single
priority-ordered greedy insertion pass whose cycle searches stay inside one
SCC. A simpler, conservative alternative bans one candidate per SCC per round
and recomputes SCCs only inside those cores. Neither recomputes the whole
graph after a removal. Choosing a *maximum* acyclic set of substitutions is
NP-hard, so both methods are heuristics. Keep a cheap check on the
constructed solved forms. If that check fails, reject the candidate instead of
throwing. Bloom filters are not needed for this design; an exact one-bit
relevance mark prunes the graph better.

## What the code does today

This report describes the `arena` working tree based on `d88db39a9`, including
local changes to the planner. The implementation is named `solve_eqs_arena`;
the public pass is `solve-eqs-arena`.

| Site | What it checks | Where work repeats |
| --- | --- | --- |
| [`candidates()`](src/ast/arena/solve_eqs_arena.cpp#L207), after policy and use checks | For each proposal, reject it if its left-hand side occurs in any of the plugin's `term_leaves()`. These are cones of the prospective RHS, which need not exist yet as a node. | `occurs()` starts with a fresh visited set for **each leaf**. Shared suffixes get traversed again across leaves and proposals. |
| [`order()`](src/ast/arena/solve_eqs_arena.cpp#L447) | For a plan with at most one choice per assertion and LHS, discover which chosen LHSs appear in each proposal's leaves. Run Kosaraju on that projected graph and return dependency-first order or one cyclic component. | It walks the leaves once per selected proposal, and checks every visited node against every selected compound LHS. Replanning after a cycle, non-stacked cost trials, and the final `order()` call can repeat discovery. |
| [`apply()`](src/ast/arena/solve_eqs_arena.cpp#L516) | Construct the actual RHS and check that it is neither equal to nor contains its LHS before applying replacements. Stacked trials can reach this point in a different arena state from candidate discovery. | Another traversal per solved form, including speculative trials. The arena also has a debug representative-reachability assertion in [`replace_core()`](src/ast/arena/rewrite_arena.cpp#L1029); it is not a release-mode substitute for this check. |

The legacy [`solve_eqs::extract_subst()`](src/ast/simplifiers/solve_eqs.cpp#L93)
already expresses the invariant as a strict level order: it walks each
attempted RHS to find eligible LHS occurrences, rejects dependencies at or
below the current level, and schedules unexplored ones. Its explicit
`occurs(v,t)` is a debug assertion, not an additional release traversal.
The legacy code still pays for repeated discovery on shared RHSs, and its
greedy level assignment does not implement the arena's choice ranking or
cost trials. The arena's existing assertion-use index answers a different
question (who uses the LHS and how often); it is not an index of what each
RHS can reach.

For example, take `k` useful definitions `x_i = f_i(T)` whose common `T` is a
shared `n`-node DAG containing no `x_i`. With fixed-size wrappers and external
uses of each `x_i`, the input DAG can have `O(n + k)` nodes and edges, but
candidate checking alone visits `Theta(k*n)` nodes. Conversely, if `T`
mentions `k` other selected symbols `y_j`, each with a constant definition
`y_j = c_j`, the plan can be acyclic and still have `k*k` projected `x_i -> y_j`
edges. Explicitly listing every RHS's dependencies can thus be quadratic
even when the term graph is small. Memoizing a flat list per RHS only helps
if the planner can also keep that list shared.
Neither example is necessarily representative of real queries; these are
complexity examples, not measurements.

## What must remain true

- **Reject an orientation, not the formula.** `x = f(x)` can be satisfiable in
  SMT, for example with `f` interpreted as identity. Even `x = f(y), y = g(x)`
  can be satisfiable. A cycle means these definitions cannot all be installed
  as finite directed rewrites. Keep the original assertion (or try another
  legitimate orientation); do not infer a contradiction.
- **Match the planner's equality.** A monomorphic uninterpreted constant can
  be keyed by declaration identity. A compound LHS needs structural equality
  as in [`rewrite_builder::equal()`](src/ast/arena/rewrite_builder.cpp#L235),
  not just a node index: sharing may be disabled and representatives can
  change. Include the root in membership, use the same `args_view()` edges,
  and validate hash hits by structural comparison. A syntactically *ground*
  term can contain many eliminable constants; a free-de-Bruijn-variable
  summary does not answer this query.
- **Keep planning and commit evidence distinct.** The
  [`term_leaves()` contract](src/ast/arena/solve_eqs_plugin.h#L28-L29) describes
  cones used to build an RHS. For example, arithmetic and BV inversion use
  the other side of the equation and the siblings of the selected path.
  Advertised cones can overapproximate what survives construction, and a
  constructor can create a compound LHS match not present in any leaf.
  E.g., reporting only `a` does not advertise a match for LHS `f(a)` if one
  constructs `f(a)` around it. Do not infer concrete acyclicity from an
  unchecked leaf list; nor does an actual *self*-occurrence check validate
  all *mutual* dependencies of a new plugin.
- **Honor scope and transactions.** Preserve proof reasons, assertion
  dependencies, retained definitions, reconstruction order, keep/may/must
  policy, cost and tie-breaking, binder handling and cancellation. A node
  index, by itself, is not a cache key across replacement or rollback.
  Parent edges can be retargeted by [`replace_core()`](src/ast/arena/rewrite_arena.cpp#L1029).
  Even caching a negative across a stack of successful trials is unsafe:
  if `T = f(y)` and `y` is forwarded to `g(x)`, a cached `x`-absent answer
  for `T` is now wrong.

### Quantified formulas are not a reason to skip ground substitutions

Check closedness at the **substitution boundary**, not across all assertions.
An asserted equality `s = t` with closed endpoints can justify replacing
`s` by `t` under a quantifier: `t` has no free de Bruijn indices to shift or
capture, and any binders internal to `t` keep their own scope. For example,
from `x = f(a)` and `forall y. P(x, y)` the pass can rewrite the latter to
`forall y. P(f(a), y)` without changing the binding of `y`. Do not exclude a
formula from receiving this substitution just because it contains quantifiers
or open subterms. No general-purpose capture-avoiding substitution for open
terms is needed for this closed-endpoint case.

The current restrictions are at different boundaries:

- Standalone `solve-eqs-arena` calls
  [`ground(n, true, &closed)`](src/ast/arena/solve_eqs_arena.cpp#L425) when
  **collecting** candidates. That check permits binders and rejects free
  de Bruijn indices relative to the assertion root. It is not a blanket ban
  on quantified assertions, nor does it control which assertions can
  receive a rewrite. Ordinary extractors do not generally turn equations
  found inside quantifier bodies into top-level definitions; the
  [array preprocessor](src/ast/arena/solve_eqs_theory_plugins.cpp#L375) has
  separate rules for particular universally quantified definitions.
- The combined `arena-pipeline` does have a blanket admission gate: the
  [adapter](src/ast/simplifiers/solve_eqs_arena.h#L120) skips the suffix if an
  assertion is non-ground or contains a quantifier, and
  [`reduce_pipeline()`](src/ast/arena/solve_eqs_arena.cpp#L975) enforces the
  ground, quantifier-free contract. With quantified input, the pipeline
  therefore does no equation solving at all.

**Recommended change.** Remove the whole-input filter from the equation
phase in the adapter and `reduce_pipeline()`. Solve equations first. Apply
any remaining ground/quantifier-free requirement only to the later stages
that need it (query lookahead, linear BV planning and BV sharing). Each
such stage should skip non-ground assertions or be disabled individually,
rather than preventing substitutions that are safe.

For candidate extraction, replace the whole-assertion gate only where the
extractor can establish both closed endpoints and a valid justification for
the solved equality; check the constructed RHS if the plugin builds it lazily.
Closedness is not proof of that justification: an equality under a
quantifier, disjunction or implication is not thereby an asserted fact, even
if both sides happen to be closed. Do not globally forward a term with free
de Bruijn indices, and preserve the quantifier's binder metadata and valid
triggers when rebuilding it.

## Global candidate graph

### Graph

Build one graph per `phase()`, after candidate extraction and before
planning. It replaces the occurs check in `candidates()`, the per-proposal
walks in `order()`, the replan loop around cycle losers, and the
`order(plan + i)` call made for each costed trial.

```text
vertices:  one per representative term in the union of all RHS cones;
           one per LHS class (an atom keyed by declaration, a compound
           keyed by structural class)
subterm:   term -> child                    (args_view order)
match:     term -> LHS class                if the term is (equal to) that LHS
candidate: LHS class -> RHS root(s)         one edge per proposal
```

Edges point from a term to the terms it depends on. Every structurally equal
occurrence of an LHS must reach the same LHS-class vertex. Use declaration
identity for atoms; for compound LHSs, use the structural hash with equality-
checked buckets. Do not rely on node indices: hash-consing may be disabled.
Treat a plugin that advertises several cones as having one candidate edge
per cone. They form one unit and are accepted or rejected together.

Put **all** eligible alternatives into the graph, not one chosen plan:
several orientations of one equation, several candidates for one LHS, and
all `may`/`must` choices. Selection constraints come later (at most one
substitution per LHS and per assertion slot). This avoids the planner's
current rebuild-per-loser loop and also lets selection fall back to another
alternative.

Prune before building. Compute one exact bit per term bottom-up: whether its
cone contains any candidate LHS. A term without the bit is a sink and cannot
lie on a cycle. Omit it and its cone. This bit is exact, unlike a Bloom filter.
It also prevents large shared constant or definition-free DAGs from
dominating the graph.

The graph is valid only for one frozen arena snapshot: build it after
`normalize()`, and discard it on replacement, rollback or scope change.
Build it downward from live RHS cones, not from use lists. Orphaned rows can
never be reached that way, so the arena needs no garbage collection for this
design. Take use counts from `query_uses()`, which counts only root-reachable
uses.

### Facts that make it efficient

1. **Subterm edges are acyclic.** The arena term DAG is acyclic, so every
   cycle contains a candidate edge. A cycle that goes through one candidate
   edge is exactly a failed occurs check: the RHS reaches its own LHS. A
   cycle through several candidate edges is a mutual dependency.
2. **Deleting edges never creates a cycle.** If a candidate edge is not on a
   cycle of the full graph, it is not on a cycle of any subgraph. In one
   Tarjan pass, a candidate edge whose endpoints are in different SCCs, or
   whose SCC is trivial, is therefore *safe forever*. This holds for any
   selection made among the edges.
3. **Cycle searches are local.** If `u` and `v` lie in SCC `C`, every path
   from `v` back to `u` stays in `C`. A path that leaves `C` cannot return,
   because the condensation is acyclic. Any later test for an edge inside `C`
   only needs `C`'s vertices and edges.

Consequently, build the graph and run one Tarjan pass in
`O(N + E + P + M)` time. Here `N/E` are the remaining term vertices and
subterm edges, `P` counts candidate edges, and `M` counts match edges. This
excludes hashing and structural comparison. After that pass, only the nontrivial
SCCs ("cyclic cores") need further work. The acyclic remainder, which is
usually most of the graph, is never visited again.

### Is there an efficient algorithm for edge removal?

In theory, yes: **decremental SCC maintenance**. Bernstein, Probst Gutenberg
and Wulff-Nilsen maintain SCCs under arbitrary edge deletions in
near-linear total time, `O~(m)`. Their algorithm is randomized and complex,
and it maintains SCCs under adversarial deletion sequences. This planner does
not need that generality:

- It deletes only edges inside nontrivial SCCs. By fact 2, all other edges
  are settled.
- It can choose *which* edges to remove, in batches.
- Its goal is an acyclic selected subset, not SCCs after each deletion.

So the practical answer is to avoid general decremental SCC. Recompute SCCs
only inside each affected core, or better, avoid deletion rounds entirely
with insertion. The problem also has an optimization aspect. Choosing a
maximum-priority subset of candidate edges whose union with the subterm
edges is acyclic generalizes minimum feedback arc set, which is NP-complete
(Karp, 1972). The selection constraints (at most one per LHS and per slot)
make it no easier. No algorithm should promise the optimum. Both methods
below produce a *maximal* selection: each rejected candidate either conflicts
with a selection constraint or would close a cycle with the accepted set.

### Preferred: one priority-ordered insertion pass

Sort all candidates by the existing policy: `must` before `may`; rank
`definition`, then `theory`, then `term`; written before reversed; then use
count and a stable index for ties. Start with the subterm and match edges,
which form a DAG, and insert candidates in that order:

```text
for proposal p in priority order:
    if LHS(p) or slot(p) is already taken: skip
    if p is not inside a nontrivial SCC:        // fact 2: no check needed
        accept p
    else if no accepted path RHS(p) ->* LHS(p) inside SCC(p):   // fact 3
        accept p
    else:
        reject p (record its cycle witness for diagnostics)
```

Accepting `p` adds its candidate edge. Later searches traverse accepted
candidate edges and all subterm and match edges, never unaccepted
candidates. This one pass handles alternatives automatically. If `x = f(y)`
loses to `y = g(x)`, the next alternative `x = 0` is considered when its turn
comes; no SCC recomputation is required.

The cycle test is reachability inside one SCC. A plain bounded DFS costs
`O(|C|)` per in-core candidate, so the worst case is `O(c_C * |C|)` for a core
with `c_C` candidates: quadratic only inside cyclic cores, never across the
whole query. If measurements show large cores, maintain a topological order
of the accepted core and use Pearce-Kelly: an edge `u -> v` with
`pos(u) < pos(v)` needs no search, and otherwise only the affected order
interval is searched. Bender, Fineman, Gilbert and Tarjan give an
`O(min(m^{1/2}, n^{2/3}) * m)` total bound if a guarantee is needed.

This also fits the costed planner. That path only grows the plan by
`add_plan()`; it never removes accepted choices. A trial should test the
choice for safety using insertion instead of a full `order(plan + i)` on the
whole plan. It inserts the edge only if the trial is accepted. Speculative
arena edits do not change the planning graph, which belongs to the phase
snapshot. The stacked-trial rules that defer stale candidates stay as they
are.

The commit order follows from the final accepted graph: one linear Kahn or
Tarjan pass projected onto candidates gives a dependency-first order. If
Pearce-Kelly maintains it, the order is already available.

### Conservative alternative: SCC rounds with banned candidates

This is simpler to implement and still avoids global recomputation:

```text
compute SCCs once
safe := candidate edges not inside a nontrivial SCC    // fact 2
work := nontrivial SCCs
while work is not empty:
    for each core C in work:
        ban the lowest-priority candidate edge in C
    recompute SCCs only on each core's induced subgraph
    move newly safe candidate edges to safe; keep remaining nontrivial cores
select from safe: at most one per LHS and per slot, in priority order
```

It is sound: by fact 2, any subset of `safe` is acyclic. It terminates
because each round removes at least one candidate edge from each remaining
core. A round costs time linear in the remaining cores, not the whole graph.
The worst case is still `O(c * |C|)` when each round splits off only one
candidate. Ban a *candidate edge*, not every candidate of an LHS vertex: with
all alternatives in the graph, removing `y = g(x)` lets `x = f(y)` and
`y = 0` survive. Ban `must` candidates last. If a core contains only `must`
candidates, report it through the existing `must` failure path.

Use this version as a fallback or differential check. It is less precise than
insertion. It decides which edges are safe before applying selection
constraints, so it can ban an edge whose cycle could never be selected (for
example, alternatives for the same LHS that are mutually exclusive). Then it
loses a substitution that the insertion pass would keep.

### Compound LHSs and commit-time validation

The graph keeps the subterm edges of a compound LHS, as `order()` does now.
This is conservative. Suppose `f(a) -> t` is applied before `a -> g(f(a))`.
Then occurrences of `f(a)` are already redirected to `t` when `a` is solved.
The graph still reports `f(a) -> a -> g(f(a)) -> f(a)` as a cycle. Removing
those edges for a selected compound LHS would require the commit order and
arena replacement semantics to guarantee that ordering. Treat that as a
separate, proved refinement.

The advertised `term_leaves()` cones are planning evidence, not a
certificate for the solved form. Keep a check on each RHS constructed in
`apply()`: it must not equal or contain its LHS. Building the constructed RHSs
into the same graph can extend that check to mutual dependencies when plugins
are not trusted. If validation fails, mark the candidate rejected, roll back
the transaction, count the event and replan. Do not throw
`std::logic_error`. Today that exception is not translated at the tactic
boundary. Only `Z3_solver_check` catches it; on the CLI and direct tactic
paths it terminates the process (see the analysis log).

### Migration notes

A different but valid topological order, or a different set of losers, can
change committed prefixes (`batch=false`), proof artifacts and cost-tie
outcomes. Letting cyclic candidates into `choices` also changes per-slot
theory flags and rank competition. Treat the new selection as a planner policy
change: compare complete accepted plans and losers against the old planner,
not just final satisfiability results.

## Related representation changes

| Approach | Where it avoids the check | Fit for this pass |
| --- | --- | --- |
| Variable alias classes | Union pure `x = y` aliases and orient members directly toward a chosen representative. No chain of opposing alias edges is needed. | Useful special case. Union-find alone cannot detect `x = f(y), y = g(x)`; collapse aliases *before* checking non-alias dependencies. Respect kept symbols, proof reasons, scope and cost; do not collapse arbitrary theory equations as definitions. |
| Finite-tree unification | Paterson-Wegman processes a shared term graph in linear time; Martelli-Montanari uses multiequations and a counter-based elimination discipline that embeds acyclicity instead of rescanning a substituted tree. | Good design models for shared structure and delayed binding. Not drop-in: free constructors and substitutable variables are not arbitrary SMT functions/symbols, and this pass may keep equations, try alternatives and use theory inverses. |
| Congruence closure or rational trees | Represent cyclic equivalences without expanding them: EUF merges equality classes and tracks congruence; rational-tree unification deliberately allows recursive terms. | EUF can retain facts that are not finite rewrite definitions. Rational trees change the term semantics; neither representation automatically supplies the required acyclic substitution and model reconstruction. |
| Theory-specific elimination | Collect coefficients, cancel occurrences and choose pivots, e.g. `x + y = 2*x` becomes `x = y`. A checked pivot construction can guarantee `x` is absent from its normalized RHS. | Valuable within a theory with proved side conditions (integer divisibility, invertible BV coefficients, etc.). The dependency order across pivots and other plugins still matters. Never test the original unsolved equation for syntactic occurrence and assume that settles eliminability. |

## Membership summaries and Bloom filters

In the global design, the graph and its SCCs answer every occurs question.
Membership summaries are needed in only two places: the exact one-bit
relevance mark used for pruning (above), and fast paths for tiny phases
where building a graph costs more than a direct walk. The rest of this section
describes those fast paths. They are optional.

**Start with a phase-local memo, not a global mutable filter.** Before adding
summaries, share the exact walk's visited set across a candidate's leaves and
return on the first hit (the current `cyclic |= ...` visits every leaf).
Skip allocating a walk for empty or trivially decided cones. Memoizing
`(LHS class, RHS root)` results can help repeated tests of the same pair, but
does not help the many-distinct-`x_i` example and needs a space limit.

**Use exact bits when the target universe is small.** After screening out
choices that fail non-cycle eligibility, assign dense IDs to the remaining
LHS classes. In a bottom-up pass, OR child summaries and set the bit for
any match at the node itself. With `K` targets and machine word width `w`,
the full bitset costs `O(N*ceil(K/w))` words and
`O((N+E)*ceil(K/w))` word operations, excluding match discovery. One word
for small `K` is an attractive baseline. Beyond a memory cap, try interned
small sorted sets (union by sharing, not copying large flat sets), or switch
to a one-sided summary. For a few queried LHSs and many roots, a reverse
walk from each target using parent edges and marking ancestors is another
exact method. Restrict it to the needed graph and seed every structurally
equal occurrence for a compound target. Reverse walks are poor when many
targets have many shared ancestors.

**Use OR-composable Bloom summaries for large, sparse cones.** Build lazily
in postorder, per representative in a frozen snapshot:

```text
summary(n) = bits(key(n)) OR union(summary(child) for child in args_view(n))
if (summary(root) & bits(key(lhs))) != bits(key(lhs)):
    definitely absent
else:
    search exactly; skip child cones with an absent answer
```

For the initial atomic path, set bits only for eligible declaration IDs;
other nodes contribute only child summaries. Use the same eligible-key set
when building and querying summaries. For compounds, use an equality-compatible
structural fingerprint for *every* matching node (including duplicate
handles), or use the existing exact walk for those candidates. A plain term
hash is not a subtree-membership summary. With `b` bits, `h` bit positions
per key and `s` distinct inserted keys, the usual approximate false-positive
rate is `(1 - exp(-h*s/b))^h` under ideal hashing. Compare 64- and 128-bit
masks with a small `h`; OR costs, memory traffic and the actual distinct-key
distribution matter more than an idealized optimal `h`. Distinct keys with
identical fingerprints and overlapping cones make real hit rates workload
dependent. Mark a nearly full filter uninformative; do not allocate larger
filters by default. A positive is *never* a reason to reject a proposal or
add a dependency. A saturated filter sends the work back to exact search
and therefore does not improve the worst-case bound.

Summaries must be complete before producing negatives. If traversal is
budgeted or the key is outside the indexed universe, fall back to the exact
walk (or propagate cancellation), not to absent. In an insertion-only graph,
old masks can miss new bits; after deletion alone an overapproximation is
safe but less selective. Arena updates do both. Start with scratch tied to
one immutable phase or one concrete construction batch and discard it on
replacement, normalization, scope change or rollback. Do not start with
counting Bloom filters: maintaining distinct reachable membership through
shared subgraphs and rollback is harder than OR-ing phase-local masks, and
per-node counters do not solve that invalidation problem.

## Implementation and validation order

1. **Measure.** Split counters and time for the candidate self-check, plan
   dependency discovery and SCC, replan rounds, per-trial `order()` calls, and
   concrete validation. Count nodes/edges visited, term comparisons, plan
   rebuilds, trials and allocations. These numbers show whether repeated
   whole-plan analysis or cone walks dominate on real inputs.
2. **Build the phase graph and the safe set.** Add relevance pruning, one
   Tarjan pass, and the classification of candidate edges as safe or
   in-core. Initially, use the result only to skip the occurs check for safe
   candidates and assert that the old planner agrees. This step is low risk
   and already removes most repeated walks.
3. **Replace planning with priority-ordered insertion.** Use in-core DFS
   first; add Pearce-Kelly only if large cores are measured. Replace the
   cycle-loser loop and per-trial `order(plan + i)` calls. Keep the SCC-round
   algorithm as a differential test oracle. Compare accepted plans and losers
   as a deliberate policy change.
4. **Make validation decline instead of throw.** Keep the constructed-RHS
   check, reject and replan on failure, and preserve the arena debug
   invariant. Refine compound-LHS edges only with a proof of the commit-order
   argument.

**Regression and performance cone for an implementation.** For the graph,
include cores where the first loser has a surviving alternative, two
orientations of one equation forming a 2-cycle, nested cores that split over
several rounds, a `must`-only core, safe candidates that depend on a core,
and a shared acyclic DAG that pruning must not visit. Use ladders of
increasing size for shared RHSs with absent targets, saturated summaries,
dense projected dependencies with a compact shared graph, and tiny unrelated
definitions. Include direct occurrence at the root and deep in a shared
subterm, multiple disjoint SCCs, a mutual cycle with an alternative orientation,
equal compound LHSs with distinct handles, and a plugin that introduces a
dependency during construction. Include a trial that makes a prior negative
stale and a rollback that restores the old answer. Compare retained and dropped
definitions, proof/dependency paths and reconstructed models. For quantified
input, exercise a top-level ground definition used under nested binders,
unchanged bound indices, and refusal to promote an equality from an existential
body to a global definition. Use stable
visit-count bounds for regression tests rather than timing thresholds; use
wall time and peak memory on both synthetic inputs and real solve-eqs-heavy
queries before selecting defaults.

The existing native starting point is `test-z3 arena_rewriter` (including
[`scoped_arena_equations`, `arena_bv_equations`, and `arena_equation_planning`](src/test/arena_rewriter.cpp#L6866-L6868)).
Add `rewrite_arena` if the replacement or rollback boundary changes. For the
public theory paths, build the `shell` target and run, with the executable path
adjusted for the checkout's build directory,
`python arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe --case "solve_eqs*"`.
This report changes no solver code and makes no performance claim.

## Analysis log

Analysis of the `arena` checkout at `d88db39a9`. The tree has uncommitted
changes in `solve_eqs_arena.cpp`, `solve_eqs_theory_plugins.cpp` and the
simplifier adapter, so line links refer to the working tree. No solver
code has been changed and nothing has been measured; every entry is from
reading source.

| Date | Question | Finding | Status |
| --- | --- | --- | --- |
| 2026-12-25 | Where are occurs checks done? | Three sites. [`candidates()`](src/ast/arena/solve_eqs_arena.cpp#L437-L440) silently drops a candidate whose LHS occurs in an advertised RHS cone, walking once per leaf. [`order()`](src/ast/arena/solve_eqs_arena.cpp#L447) finds mutual cycles among the chosen plan. [`apply()`](src/ast/arena/solve_eqs_arena.cpp#L522-L525) checks each constructed RHS. Planning repeats `order()` after every cycle loser and for every costed trial. | Replaced in the design by the global candidate graph. |
| 2026-12-25 | What happens when `apply()` finds a cycle? | It throws `std::logic_error("arena equation plugin returned an invalid solved form")` before any replacement in that call. A final cyclic plan throws `"cyclic arena equation plan"` from [`phase()`](src/ast/arena/solve_eqs_arena.cpp#L694). Both are invariant violations, not normal rejections. | Design: reject the candidate and replan instead. |
| 2026-12-25 | Where is that exception caught? | Not in `solve_eqs_arena`; its [`trial` destructor](src/ast/arena/solve_eqs_arena.cpp#L20-L25) only rolls back during unwinding. [`dependent_expr_state_tactic`](src/tactic/dependent_expr_state_tactic.h#L140-L145) translates only `rewriter_exception`. [`solver::check_sat`](src/solver/solver.cpp#L326-L336) records the reason and rethrows. [`Z3_solver_check`](src/api/api_solver.cpp#L713-L731) catches `std::exception` and returns `unknown`. [`Z3_tactic_apply`](src/api/api_tactic.cpp#L439-L448), [`check-sat`](src/cmd_context/cmd_context.cpp#L2015-L2031), [`check-sat-using`](src/tactic/tactic.cpp#L541-L551), [`apply`](src/cmd_context/tactic_cmds.cpp#L399-L405), the [SMT2 parser](src/parsers/smt2/smt2parser.cpp#L3343-L3365) and [`shell` `main`](src/shell/main.cpp#L495-L502) catch only `z3_exception`/`z3_error` or narrower. On those paths, including the CLI, `std::logic_error` is unhandled and terminates the process. | Open. Fix together with the replan change, or translate it at the adapter. |
| 2026-12-25 | Does the pass work with quantified formulas? | Standalone `solve-eqs-arena` only rejects candidates whose equation has free de Bruijn indices. `arena-pipeline` rejects the whole input if any assertion is non-ground or quantified ([adapter](src/ast/simplifiers/solve_eqs_arena.h#L120-L125), [`reduce_pipeline()`](src/ast/arena/solve_eqs_arena.cpp#L983-L985)). A substitution with closed endpoints cannot cause capture under binders. | Design: filter only the later stages that need ground input. |
| 2026-12-25 | Does sea-mlir or Z3 reclaim orphaned nodes, and does that matter for occurrence tracking? | **sea-mlir:** `replace(a, b)` leaves `a` live with fanout 0; [`kill`/`collect`](https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L556-L562) remove a zero-fanout node and its fanout-free cone (its MFFC), leaving [tombstone IDs](https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/include/sea/Expr/Arena/Arena.hh#L8-L12). Solve-eqs calls `collect` after each replacement ([e.g.](https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/lib/Expr/ArenaSolveEqs.cpp#L1194-L1195)). Its occurs check is an *upward* walk over users from the variable ([`markAncestors`](https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/lib/Expr/ArenaSolveEqs.cpp#L709-L731)), so uncollected orphans would add cost. Its [`breakCycles`](https://github.com/seahorn/sea-mlir/blob/1df7913fb3f0a5f834ea16df1b12a14be72dcc7a/lib/Expr/ArenaSolveEqs.cpp#L875-L912) already does the conservative round algorithm: it reruns SCC on the whole plan and drops the lowest-fanout variable per cycle each round. **Z3 AST manager:** eager reference counting; [`dec_ref`](src/ast/ast.h#L1726-L1732) frees a node at count zero and [`delete_node`](src/ast/ast.cpp#L1786) cascades. Counts include every pin (caches, proofs, bridges), so they are not occurrence counts; legacy solve-eqs recounts occurrences by walking. **Z3 arena:** no per-node reclamation; rows stay until rollback or destruction ([Arena.md](Arena.md#L39-L43)). Logical liveness is tracked instead: [`query_count`](src/ast/arena/rewrite_arena.cpp#L141-L179) counts root-reachable uses and drops an orphaned cone's contributions when it becomes unreachable. Use lists still include unreachable but unreplaced owners ([`live()`](src/ast/arena/rewrite_arena.cpp#L330-L337) filters only replaced owners). **Does it matter?** Not for soundness: downward checks from a live RHS never reach an orphan. Arena `query_count` is already exact for reachability, so orphans do not inflate it. Orphans do inflate anything derived from use lists: `parents()`/`uses()`, upward walks, and use counts computed from them. Without collection, sea-mlir's `fanout` and `markAncestors` would have the same issue. A stale use can make a candidate look shared or used and so miss an elimination, but never make an unsafe one look safe. Physical reclamation only saves memory; occurrence tracking needs current reachable counts. | Design: build the graph downward and use `query_uses`, not use lists or AST refcounts. No GC needed. |
| 2026-12-25 | Does sea-mlir use congruence closure for simplification? | Not over asserted equalities. sea-mlir `779fdd44` has a batch union-find congruence closure over the root equalities ([`EqClasses`](https://github.com/seahorn/sea-mlir/blob/779fdd44d295998c11169ac167ed4e191348c9f3/include/sea/Expr/Arena/SolveEqs.hh)), but it is built only with `--solve-eqs-census` (off by default), and nothing reads it: it only produces `cc-*` statistics. Its rebuild per phase cost 14-22% of rewrite time on some query families ([SolveEqs.md](https://github.com/seahorn/sea-mlir/blob/779fdd44d295998c11169ac167ed4e191348c9f3/docs/design/SolveEqs.md)). Substitution instead composes definition chains and relies on `mkShared` to find the merges congruence would predict. What simplification does use is `hashcons()`: a batch pass that merges structurally equal live nodes after `replace` has patched edges ([Arena.md](https://github.com/seahorn/sea-mlir/blob/779fdd44d295998c11169ac167ed4e191348c9f3/docs/design/Arena.md)). The rewrite machine runs it once per round ([ArenaMachine.cpp](https://github.com/seahorn/sea-mlir/blob/779fdd44d295998c11169ac167ed4e191348c9f3/lib/Expr/ArenaMachine.cpp)), as does linear-equation normalization at the start of `LinEq::run` ([ArenaLinEq.cpp](https://github.com/seahorn/sea-mlir/blob/779fdd44d295998c11169ac167ed4e191348c9f3/lib/Expr/ArenaLinEq.cpp)). This is congruence closure restricted to equalities already applied as replacements; `replace` itself does not cascade. Full union-find congruence closure appears only in the trusted log checker (`arena-check.py`), which derives the equalities the arena relies on. `--seam-congruence` is unrelated: it refutes address equalities by divisibility. | Context for the design: the global graph needs only applied structure, not an e-graph. A congruence census is a search-only option, and the measured rebuild cost argues against making it default. |
| 2026-12-25 | Can edge removal avoid repeated whole-graph SCC passes? | Deleting edges never creates a cycle, so substitution edges outside nontrivial SCCs are settled after one Tarjan pass. Cycle searches stay inside one SCC. General decremental SCC exists (near-linear, randomized) but is not needed. Optimal selection is NP-hard (feedback arc set). | Design: priority-ordered insertion within cores; SCC rounds with banned candidates as fallback and test oracle. |
| 2026-12-28 | How much does the occurs check cost in practice? | Measured on arena2 (t94, `arena2-pipeline` `se`) on bruttomesso lfsr_008_143_128, one phase of 1,024 substitutions: the candidate occurs filter took 0.6 ms (28,035 signature visits) of about 58 ms. The cost was elsewhere: query-count maintenance in `apply()` walked whole definition chains per substitution (1.89M visits, quadratic; fixed by pinning the term across retain and replace), and the exact use-count index spent 10.5 ms on per-edge hash maps (now dense arrays). Both fixes are output-identical over the corpus. | The signature filter is adequate on this family; the quadratic term was in bookkeeping, not cycle checks. See ARENA2_PLAN.md N9.2. |

**Open items.** Measure the current split between candidate checks, replan
rounds and per-trial `order()` calls on solve-eqs-heavy inputs before
implementing anything. Then decide whether to fix exception translation in
the first implementation step. Also prove or refute the compound-LHS
commit-order refinement.

## References

- M. S. Paterson and M. N. Wegman, [Linear Unification](https://doi.org/10.1016/0022-0000(78)90043-0), 1978.
- A. Martelli and U. Montanari, [An Efficient Unification Algorithm](https://doi.org/10.1145/357162.357169), 1982.
- M. A. Bender, J. T. Fineman, S. Gilbert and R. E. Tarjan, [A New Approach to Incremental Cycle Detection and Related Problems](https://arxiv.org/abs/1112.0784).
- A. Bernstein, M. Probst Gutenberg and C. Wulff-Nilsen, [Decremental Strongly-Connected Components and Single-Source Reachability in Near-Linear Time](https://arxiv.org/abs/1901.03615), 2019.
- D. J. Pearce and P. H. J. Kelly, [A Dynamic Topological Sort Algorithm for Directed Acyclic Graphs](https://doi.org/10.1145/1187436.1210590), 2006.
- R. E. Tarjan, [Depth-First Search and Linear Graph Algorithms](https://doi.org/10.1137/0201010), 1972.
- R. M. Karp, [Reducibility Among Combinatorial Problems](https://doi.org/10.1007/978-1-4684-2001-2_9), 1972 (feedback arc set).
- B. H. Bloom, [Space/Time Trade-offs in Hash Coding with Allowable Errors](https://doi.org/10.1145/362686.362692), 1970.
