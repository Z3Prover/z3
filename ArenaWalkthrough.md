# Arena walkthrough: DAGs, rewrites, lookahead and pipelines

This guide describes the implemented `arena` branch at
`a6b3653eab75b450513781a9f5a105dcd010bd9d`, not an equality-saturation
design proposal. The examples below were executed on 2026-12-16 with the native
Release shell built from `702173d41b87ccd547a83d69a316decdd40ed7cf`.
The difference between these revisions is reporting, not rewriter source.
See [Arena.md](Arena.md) for the broader architecture and
[ArenaCertified.md](ArenaCertified.md) for the separate certification evidence.

## 1. What "bidirectional DAG" means

Operand edges form a directed acyclic graph: an application points to its
arguments, and shared arguments have several incoming occurrences. Each
occurrence also participates in the child's intrusive reverse-use list, so
rewriting can efficiently find the parents that need attention. Counting both
forward and reverse navigation arrows would make cycles; **acyclicity applies
to the term/operand edges**, not to the navigation indexes.

[rewrite_arena.h](src/ast/arena/rewrite_arena.h) and
[rewrite_arena.cpp](src/ast/arena/rewrite_arena.cpp) separate five structures:

| Structure | Meaning |
|---|---|
| Node rows | Arena-local 32-bit handles, with three high kind bits; separate paged storage for variables, binders and nullary/unary/binary/ternary/variadic applications. |
| Operand occurrences | Each `(parent, argument-index)` stores an immutable construction `original`, a mutable current `target`, and reverse-list `prev`/`next` links. |
| Representatives | A rewritten node points to its replacement. `find` follows these links; this is directed replacement, not merging arbitrary equivalence classes. |
| Root slots and reachability | A slot retains the original handle; `root(slot)` resolves its current representative. Live query membership and use counts are tracked separately from all allocated rows. |
| Immutable versions | Definition, replacement and congruence records retain the versions needed for explanations/proofs even after the live DAG changes. |

```mermaid
flowchart TB
    r["root slot: original u"] --> u["u: +"]
    u -->|"argument 0"| t["t: +"]
    u -->|"argument 1"| t
    t -->|"argument 0"| x["x : Int"]
    t -->|"argument 1"| z["0 : Int"]
    t -.->|"uses: (u,0), (u,1)"| u
    x -.->|"uses: (t,0)"| t
```

For `u = (+ t t)`, `t` has **two occurrences**, not one deduplicated parent.
`uses(t)` is allocation-free and reports both `(u,0)` and `(u,1)`;
`parents(t)` returns a vector that can contain `u` twice.
Neither borrowed use iterators nor argument views should survive mutation.

`query_uses(t)` counts root-slot contributions plus operand occurrences from
**reachable parents**. It is not the number of root-to-`t` paths. If a parent
becomes reachable, each of its argument slots contributes once; acquiring a
second incoming use does not recursively count all its children again.
Unreachable allocated rows can still have physical edges, but do not inflate
the live-query cost.

### Construction identity is not current congruence

The AST bridge imports a shared Z3 `expr*` once and preserves its sharing.
Arena-built nodes can additionally reuse exact construction signatures with
`arena_hash_consing=true` (default: false). `find_app` deliberately keys the
**original** children, not mutable rewrite targets. A construction-table hit
can therefore return an old handle whose current answer must be obtained with
`find`. Retargeting operands does not turn the table into a general congruence
closure or an e-graph.

Z3's manager-owned ASTs are never patched in place. The
[bridge](src/ast/arena/rewrite_arena_bridge.cpp) imports/exports across that
boundary and pins the declaration, sort and original-expression identities.

## 2. How the DAG changes

### Replacing a shared child

At the storage API level, `replace(t,x)` changes `(+ t t)` to `(+ x x)` in
one operation. Both occurrence slots are patched; a later arithmetic rewrite
can produce `(* 2 x)`. This is an illustration of the storage operation,
not a recorded internal trace of the functional public tactic.

```mermaid
flowchart TB
    r["same root slot"] --> u["u: +"]
    u -->|"argument 0"| x["x : Int"]
    u -->|"argument 1"| x
    old["old t: replaced"] -.->|"find(t) = x"| x
    x -.->|"uses: (u,0), (u,1)"| u
    classDef historical fill:#eeeeee,stroke:#777777,color:#24292f
    class old historical
```

[`replace_core`](src/ast/arena/rewrite_arena.cpp#L1348) does the following:

1. Resolve both representatives, return on identity, and reject sort mismatches
   or a replacement that would create a term cycle.
2. Ensure the source/target's current immutable versions and mark affected
   ancestors dirty.
3. Record the replacement, with either a rule label or an assertion-version
   premise.
4. Transfer live-query use contributions and propagate only reachability
   transitions through descendants.
5. Unlink and relink every incoming operand occurrence to the new target.
   Unlink the replaced node's outgoing live-use entries.
6. Redirect the old representative. Journaled changes are restored if an
   exception interrupts the mutation.

Dirty ancestors are not eagerly rebuilt into full ASTs after each child
change. `ensure_version` creates the needed congruence records lazily,
bottom-up. Immutable child-version references prevent a later replacement
from silently changing the meaning of an earlier explanation.

### Scheduling and rollback

There are two related drivers, not one implementation hidden behind two names:

| Entry point | Traversal and lifetime |
|---|---|
| `arena_rewriter::operator()` / public `arena-simplify` | Functional AST facade: import, explicit normalization frames, context-sensitive memoization, rewrite generated results when requested, then export. The facade handles binder/substitution/proof contexts. |
| `rewrite_session::rewrite` / persistent goal owner | Ground, quantifier-free live roots. `normalize_query` uses postorder cones, revisits affected parents, queues new result cones and performs completion sweeps for context-dependent guards. |

See [arena_rewriter.cpp](src/ast/arena/arena_rewriter.cpp#L760) and
[rewrite_session.cpp](src/ast/arena/rewrite_session.cpp).
A plugin's "rewrite this result fully" status matters: returning a newly
generated expression is not an excuse to leave its newly exposed redexes
unvisited.

Checkpoints and `push`/`pop` journal allocations, operand/list changes,
representatives, roots, query membership and proof history. Rollback restores
the old graph, not just the visible expression. Bridge import entries for
discarded allocations are removed too. Handles to rolled-back nodes must be
discarded before those row indices are reused.

## 3. What lookahead actually searches

### Result-local lookahead

[`lookahead_rewriter::select`](src/ast/arena/lookahead_rewriter.cpp) asks a
theory plugin for bounded alternatives, sorts/deduplicates their IDs, and
tries them inside rollback scopes. It normalizes new candidate structure
while respecting the original frontier. It compares structurally shared
costs lexicographically:

```text
(estimated BV gates, distinct structural nodes, operand occurrences)
```

The winner must beat **both** the original term and its ordinary core-normalized
baseline. Every speculative graph is rolled back; the selected alternative is
then rebuilt and normalized once more. Rule label, sort, normalized shape and
cost must match the trial before it is accepted. Proof-enabled execution also
reconstructs the selected rewrite trace. A failed trial or mismatching replay
is not committed.

`arena_lookahead` defaults to false. Defaults bound candidates to 4, new nodes
to 256, normalization visits to 64 and depth to 16. Zeroing one of these local
budgets disables the search; it does not weaken the semantics.

### Whole-query lookahead and joint steps

[`query_lookahead::run`](src/ast/arena/query_lookahead.cpp) measures the union
of live query terms, including retained/frozen cost context, rather than only
the proposed result. A wide operation is not "freed" while another assertion
still uses it. Candidate watches remember a root-relative path and its
use/root guards. Search can cross an individually unprofitable intermediate
state to discover a profitable **chain**.

The selected chain is replayed transactionally with its guards and labels
rechecked. Final whole-query shape and cost must equal the prediction and
improve the baseline; watches are rebuilt after a commit. Defaults are 128
probes, chain depth 2 (hard-capped at 16), and 4096 query snapshot entries,
in addition to the per-trial limits.

Use `arena_query_lookahead=true` with **`arena-pipeline`**. This option suppresses
result-local lookahead; merely passing it to `arena-simplify` does not run the
whole-query pipeline.

These are heuristic gate estimates, **not measured CNF clauses, solver
speedups or optimality certificates**. An 8-bit binary addition contributes
8 to this estimate; concatenation/extraction does not add arithmetic gates.

## 4. Pipelining means shared state between passes

[`solve_eqs_arena::reduce_pipeline`](src/ast/arena/solve_eqs_arena.cpp#L608)
executes these passes in order:

```mermaid
flowchart TB
    i["Import assertions into one goal-owned arena"] --> n["Normalize and propagate / solve equations"]
    n --> q["Optional whole-query lookahead"]
    q --> l["Optional modular BV linear planning and circuit guard"]
    l --> s["Goal-wide BV pair sharing"]
    s --> a["Refresh assertion versions"]
    a --> e["Export residual assertions and model reconstruction"]
```

This is a **sequential transformation pipeline**, not parallel stages or
instruction-level pipelining. The passes share node handles, use lists, root
reachability and versions. In particular, compression borrows the existing
arena instead of exporting every assertion and importing it into a second
session. One outer transaction protects the call, and committed work shares
the `arena_max_steps` budget. Sharing reports complete versus trial-limited;
query lookahead has its own completion status. No optimal fixed point is
promised when a budget is exhausted.

Whole-query lookahead and `arena_linear` are default-off. The latter is a
separate modular-linear planning pass with a circuit guard, not another name
for local lookahead.

The public [pipeline adapter](src/ast/simplifiers/solve_eqs_arena.h) preserves
proofs/dependencies and places dropped definitions on the model reconstruction
trail. **It drops reconstructible definitions by default**, unlike the
standalone C++ equation solver. Thus a projected residual goal is generally
equisatisfiable with the input, not pointwise equivalent for an arbitrary
assignment to an eliminated variable. Set `arena_solve_eqs_drop_defs=false`
to retain equivalence-preserving output.

The corresponding native tests are in
[arena_rewriter.cpp](src/test/arena_rewriter.cpp): `bounded_lookahead`,
`lookahead_trial_isolation`, `arena_query_chains`, `arena_query_pipeline` and
`arena_goal_pipeline`. They exercise rejection, replay mismatches, budgets,
proof modes, sharing configurations and rollback. See
[rewrite_arena.cpp](src/test/rewrite_arena.cpp) for the storage invariants.

## 5. Executed examples

Each SMT-LIB block is a complete input file for `z3 example.smt2`.
`arena-simplify` invokes the real `arena_rewriter`; `arena-pipeline` additionally
owns the goal-wide passes above. The default `simplify` tactic is not being
silently substituted.

`B`, `I`, `R`, `P`, `Q`, `Q4` and `Q5` below are uninterpreted observation
functions. Wrapping a term lets us see its normal form without the surrounding
goal deleting a tautology or splitting a top-level conjunction. The wrapper
does not assume any mathematical property of its argument.

The diagrams are DAGs of the actual parsed input and returned terms, **not
arena allocation IDs or invented rewrite-event traces**. Operand arrows point
downward and carry zero-based argument positions. Blue outlines mark assertion
roots; yellow boxes have multiple incoming operand occurrences. Reverse uses,
replacement links and immutable history are omitted here to keep the layouts
readable. Equal subterms are drawn once per view.

`pp.flat_assoc=false` is important: default pretty-printing can flatten
`(bvadd (bvadd a b) c)`, hiding precisely the shared group we want to inspect.
`print_statistics` exposes the actual tactic counters; zero counters may be
omitted by the printer. The output blocks show goal assertions, without the
outer `(goals (goal ... :precision ...))` envelope or unrelated memory counters.

### 5.1 Boolean sharing and two occurrence slots

The two `not`s cancel, and the repeated Boolean operand is idempotent.
In the input, `p` is used twice directly by `and` and once by the inner `not`.

<!-- arena-generated:boolean-sharing:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const p Bool)
(declare-fun B (Bool) Bool)
(assert (B (and p (not (not p)) p)))
(apply arena-simplify :print_statistics true)
```

Observed goal assertions:

```text
(B p)
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["B<br/>Bool"]
        v0n1["and<br/>Bool"]
        v0n2["p<br/>Bool"]
        v0n3["not<br/>Bool"]
        v0n4["not<br/>Bool"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n3
        v0n1 -->|"2"| v0n2
        v0n3 -->|"0"| v0n4
        v0n4 -->|"0"| v0n2
    end
    subgraph s1["After"]
        direction TB
        v1n0["B<br/>Bool"]
        v1n1["p<br/>Bool"]
        v1n0 -->|"0"| v1n1
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
    class v0n2 shared
```
<!-- arena-generated:boolean-sharing:end -->

### 5.2 Arithmetic: a shared child simplifies once semantically

Let `t = (+ x 0)`. The input is `I(+ t t)`, not two different variables
that happen to print the same way. The returned term is `I(2*x)`.
The two operand slots using `t` are visible in the input graph.

<!-- arena-generated:arithmetic-sharing:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x Int)
(declare-fun I (Int) Bool)
(assert (I (+ (+ x 0) (+ x 0))))
(apply arena-simplify :print_statistics true)
```

Observed goal assertions:

```text
(I (* 2 x))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["I<br/>Bool"]
        v0n1["+<br/>Int"]
        v0n2["+<br/>Int"]
        v0n3["x<br/>Int"]
        v0n4["0<br/>Int"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n2
        v0n2 -->|"0"| v0n3
        v0n2 -->|"1"| v0n4
    end
    subgraph s1["After"]
        direction TB
        v1n0["I<br/>Bool"]
        v1n1["*<br/>Int"]
        v1n2["2<br/>Int"]
        v1n3["x<br/>Int"]
        v1n0 -->|"0"| v1n1
        v1n1 -->|"0"| v1n2
        v1n1 -->|"1"| v1n3
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
    class v0n2 shared
```
<!-- arena-generated:arithmetic-sharing:end -->

### 5.3 An array read exposes arithmetic work

This is the term shape used by the public generated-term-revisit fixture,
wrapped in `I`. Arithmetic establishes `(+ 1 2) = 3`, so the read selects the
stored value; `(+ x 0)` reduces to `x`. The result must not retain an
unprocessed generated arithmetic term.

<!-- arena-generated:generated-array-revisit:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x Int)
(declare-fun I (Int) Bool)
(assert (I (select (store ((as const (Array Int Int)) 0) 3 (+ x 0)) (+ 1 2))))
(apply arena-simplify :print_statistics true)
```

Observed goal assertions:

```text
(I x)
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["I<br/>Bool"]
        v0n1["select<br/>Int"]
        v0n2["store<br/>Array(Int, Int)"]
        v0n3["+<br/>Int"]
        v0n4["const<br/>Array(Int, Int)"]
        v0n5["3<br/>Int"]
        v0n6["+<br/>Int"]
        v0n7["1<br/>Int"]
        v0n8["2<br/>Int"]
        v0n9["0<br/>Int"]
        v0n10["x<br/>Int"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n3
        v0n2 -->|"0"| v0n4
        v0n2 -->|"1"| v0n5
        v0n2 -->|"2"| v0n6
        v0n3 -->|"0"| v0n7
        v0n3 -->|"1"| v0n8
        v0n4 -->|"0"| v0n9
        v0n6 -->|"0"| v0n10
        v0n6 -->|"1"| v0n9
    end
    subgraph s1["After"]
        direction TB
        v1n0["I<br/>Bool"]
        v1n1["x<br/>Int"]
        v1n0 -->|"0"| v1n1
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
    class v0n9 shared
```
<!-- arena-generated:generated-array-revisit:end -->

### 5.4 A symbolic array read is not the same case

Nothing states that `i = j` or `i != j`. The ordinary public path conservatively
retains this symbolic read. In particular, it does not return `v` merely
because a `store` is nearby.

There is a separate `rewrite_session::rewrite` private-store transformation:
with its option enabled and exactly one live use of the store, it can build
`ite(i=j, v, select(A,j))`. That is not the public-path result claimed below,
and passing `arena_private_store` to the functional facade alone does not
invoke that session operation.

<!-- arena-generated:symbolic-array-read:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const A (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(declare-const v Int)
(declare-fun I (Int) Bool)
(assert (I (select (store A i v) j)))
(apply arena-simplify :print_statistics true)
```

Observed goal assertions:

```text
(I (select (store A i v) j))
```

```mermaid
flowchart LR
    subgraph s0["Before = after"]
        direction TB
        v0n0["I<br/>Bool"]
        v0n1["select<br/>Int"]
        v0n2["store<br/>Array(Int, Int)"]
        v0n3["j<br/>Int"]
        v0n4["A<br/>Array(Int, Int)"]
        v0n5["i<br/>Int"]
        v0n6["v<br/>Int"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n3
        v0n2 -->|"0"| v0n4
        v0n2 -->|"1"| v0n5
        v0n2 -->|"2"| v0n6
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0 root
```
<!-- arena-generated:symbolic-array-read:end -->

### 5.5 Strings generate an arithmetic result

The empty suffix disappears and the two-character literal contributes 2 to
the length. The remaining symbolic `str.len(s)` stays symbolic rather than
being replaced by a guessed number.

<!-- arena-generated:string-length:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const s String)
(declare-fun I (Int) Bool)
(assert (I (str.len (str.++ "ab" s ""))))
(apply arena-simplify :print_statistics true)
```

Observed goal assertions:

```text
(I (+ 2 (str.len s)))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["I<br/>Bool"]
        v0n1["str.len<br/>Int"]
        v0n2["str.++<br/>String"]
        v0n3["&quot;ab&quot;<br/>String"]
        v0n4["str.++<br/>String"]
        v0n5["s<br/>String"]
        v0n6["&quot;&quot;<br/>String"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n2 -->|"0"| v0n3
        v0n2 -->|"1"| v0n4
        v0n4 -->|"0"| v0n5
        v0n4 -->|"1"| v0n6
    end
    subgraph s1["After"]
        direction TB
        v1n0["I<br/>Bool"]
        v1n1["+<br/>Int"]
        v1n2["2<br/>Int"]
        v1n3["str.len<br/>Int"]
        v1n4["s<br/>String"]
        v1n0 -->|"0"| v1n1
        v1n1 -->|"0"| v1n2
        v1n1 -->|"1"| v1n3
        v1n3 -->|"0"| v1n4
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
```
<!-- arena-generated:string-length:end -->

### 5.6 Local lookahead crosses a useful intermediate shape

Here `x,y` are 4-bit values. The high field of one 8-bit operand and the low
field of the other cannot overlap. Splitting at the concatenation boundary
exposes `0 & y` and `x & 0`, ultimately yielding the 8-bit zero.

<!-- arena-generated:local-on:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-fun R ((_ BitVec 8)) Bool)
(declare-const z (_ BitVec 8))
(assert (R (bvand (concat #x0 x) (concat y #x0))))
(apply (using-params arena-simplify :arena_lookahead true) :print_statistics true)
```

Observed goal assertions:

```text
(R #x00)
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["R<br/>Bool"]
        v0n1["bvand<br/>BV8"]
        v0n2["concat<br/>BV8"]
        v0n3["concat<br/>BV8"]
        v0n4["#x0<br/>BV4"]
        v0n5["x<br/>BV4"]
        v0n6["y<br/>BV4"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n3
        v0n2 -->|"0"| v0n4
        v0n2 -->|"1"| v0n5
        v0n3 -->|"0"| v0n6
        v0n3 -->|"1"| v0n4
    end
    subgraph s1["Default or zero budget"]
        direction TB
        v1n0["R<br/>Bool"]
        v1n1["bvand<br/>BV8"]
        v1n2["concat<br/>BV8"]
        v1n3["concat<br/>BV8"]
        v1n4["y<br/>BV4"]
        v1n5["#x0<br/>BV4"]
        v1n6["x<br/>BV4"]
        v1n0 -->|"0"| v1n1
        v1n1 -->|"0"| v1n2
        v1n1 -->|"1"| v1n3
        v1n2 -->|"0"| v1n4
        v1n2 -->|"1"| v1n5
        v1n3 -->|"0"| v1n5
        v1n3 -->|"1"| v1n6
    end
    subgraph s2["Local lookahead"]
        direction TB
        v2n0["R<br/>Bool"]
        v2n1["#x00<br/>BV8"]
        v2n0 -->|"0"| v2n1
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0,v2n0 root
    class v0n4,v1n5 shared
```
<!-- arena-generated:local-on:end -->

With the same declarations/assertion, replace the `apply` line by either:

```smt2
(apply arena-simplify :print_statistics true)
```

or:

```smt2
(apply (using-params arena-simplify
         :arena_lookahead true :arena_lookahead_max_steps 0)
       :print_statistics true)
```

Both executions return the ordinary result shown in the middle graph:
`(R (bvand (concat y #x0) (concat #x0 x)))`. Only the commutative operand
ordering changes. With lookahead enabled, the actual counters are
**3 tried / 1 accepted**. The zero-step variant performs no speculative
search and returns the ordinary result, rather than a partial unsound rewrite.

### 5.7 A local alternative can be sound but unprofitable

`z` is an opaque 8-bit word. Splitting its fields does not create zeros that
would eliminate the AND. This run tries **2** alternatives and accepts **0**;
the only visible difference is ordinary commutative ordering.

<!-- arena-generated:local-no-gain:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-fun R ((_ BitVec 8)) Bool)
(declare-const z (_ BitVec 8))
(assert (R (bvand (concat x y) z)))
(apply (using-params arena-simplify :arena_lookahead true) :print_statistics true)
```

Observed goal assertions:

```text
(R (bvand z (concat x y)))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["R<br/>Bool"]
        v0n1["bvand<br/>BV8"]
        v0n2["concat<br/>BV8"]
        v0n3["z<br/>BV8"]
        v0n4["x<br/>BV4"]
        v0n5["y<br/>BV4"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n1 -->|"1"| v0n3
        v0n2 -->|"0"| v0n4
        v0n2 -->|"1"| v0n5
    end
    subgraph s1["After"]
        direction TB
        v1n0["R<br/>Bool"]
        v1n1["bvand<br/>BV8"]
        v1n2["z<br/>BV8"]
        v1n3["concat<br/>BV8"]
        v1n4["x<br/>BV4"]
        v1n5["y<br/>BV4"]
        v1n0 -->|"0"| v1n1
        v1n1 -->|"0"| v1n2
        v1n1 -->|"1"| v1n3
        v1n3 -->|"0"| v1n4
        v1n3 -->|"1"| v1n5
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
```
<!-- arena-generated:local-no-gain:end -->

### 5.8 Whole-query cost accepts a narrower isolated sum

An observer needs only the low four bits of an 8-bit sum. Moving extraction
inside addition removes the only live wide addition: the measured query
gate estimate changes **8 -> 4**, with **1 trial / 1 accepted action**.

<!-- arena-generated:query-isolated:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-fun Q ((_ BitVec 4)) Bool)
(declare-fun P ((_ BitVec 8)) Bool)
(assert (Q ((_ extract 3 0) (bvadd x y))))
(apply (using-params arena-pipeline :arena_query_lookahead true) :print_statistics true)
```

Observed goal assertions:

```text
(Q (bvadd ((_ extract 3 0) x) ((_ extract 3 0) y)))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["Q<br/>Bool"]
        v0n1["extract[3:0]<br/>BV4"]
        v0n2["bvadd<br/>BV8"]
        v0n3["x<br/>BV8"]
        v0n4["y<br/>BV8"]
        v0n0 -->|"0"| v0n1
        v0n1 -->|"0"| v0n2
        v0n2 -->|"0"| v0n3
        v0n2 -->|"1"| v0n4
    end
    subgraph s1["After"]
        direction TB
        v1n0["Q<br/>Bool"]
        v1n1["bvadd<br/>BV4"]
        v1n2["extract[3:0]<br/>BV4"]
        v1n3["extract[3:0]<br/>BV4"]
        v1n4["x<br/>BV8"]
        v1n5["y<br/>BV8"]
        v1n0 -->|"0"| v1n1
        v1n1 -->|"0"| v1n2
        v1n1 -->|"1"| v1n3
        v1n2 -->|"0"| v1n4
        v1n3 -->|"0"| v1n5
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v1n0 root
```
<!-- arena-generated:query-isolated:end -->

### 5.9 A second user reverses that profitability decision

Add `P(x+y)` to the preceding goal. Both roots now reach the same wide sum.
Narrowing only the first root would keep the 8-bit addition and add a new
4-bit addition: an estimated **8 -> 12**, not a saving.

The actual run rejects the candidate: **1 trial / 0 accepted**, with committed
cost **8 -> 8**. Both assertions and their shared sum remain unchanged.

<!-- arena-generated:query-retained-user:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-fun Q ((_ BitVec 4)) Bool)
(declare-fun P ((_ BitVec 8)) Bool)
(assert (Q ((_ extract 3 0) (bvadd x y))))
(assert (P (bvadd x y)))
(apply (using-params arena-pipeline :arena_query_lookahead true) :print_statistics true)
```

Observed goal assertions:

```text
(Q ((_ extract 3 0) (bvadd x y)))
(P (bvadd x y))
```

```mermaid
flowchart LR
    subgraph s0["Before = after"]
        direction TB
        v0n0["Q<br/>Bool"]
        v0n1["P<br/>Bool"]
        v0n2["extract[3:0]<br/>BV4"]
        v0n3["bvadd<br/>BV8"]
        v0n4["x<br/>BV8"]
        v0n5["y<br/>BV8"]
        v0n0 -->|"0"| v0n2
        v0n1 -->|"0"| v0n3
        v0n2 -->|"0"| v0n3
        v0n3 -->|"0"| v0n4
        v0n3 -->|"1"| v0n5
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v0n1 root
    class v0n3 shared
```
<!-- arena-generated:query-retained-user:end -->

### 5.10 Joint lookahead: two bad individual moves, one good chain

Use a 16-bit sum with two observers, of its low four and low five bits.
Either single move keeps the wide sum, increasing the estimate to 20 or 21.
The pair of moves removes that sum and leaves two narrow additions:
**16 -> 4+5 = 9**.

<!-- arena-generated:joint-depth-two:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const x (_ BitVec 16))
(declare-const y (_ BitVec 16))
(declare-fun Q4 ((_ BitVec 4)) Bool)
(declare-fun Q5 ((_ BitVec 5)) Bool)
(assert (Q4 ((_ extract 3 0) (bvadd x y))))
(assert (Q5 ((_ extract 4 0) (bvadd x y))))
(apply (using-params arena-pipeline :arena_query_lookahead true) :print_statistics true)
```

Observed goal assertions:

```text
(Q4 (bvadd ((_ extract 3 0) x) ((_ extract 3 0) y)))
(Q5 (bvadd ((_ extract 4 0) x) ((_ extract 4 0) y)))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["Q4<br/>Bool"]
        v0n1["Q5<br/>Bool"]
        v0n2["extract[3:0]<br/>BV4"]
        v0n3["extract[4:0]<br/>BV5"]
        v0n4["bvadd<br/>BV16"]
        v0n5["x<br/>BV16"]
        v0n6["y<br/>BV16"]
        v0n0 -->|"0"| v0n2
        v0n1 -->|"0"| v0n3
        v0n2 -->|"0"| v0n4
        v0n3 -->|"0"| v0n4
        v0n4 -->|"0"| v0n5
        v0n4 -->|"1"| v0n6
    end
    subgraph s1["After"]
        direction TB
        v1n0["Q4<br/>Bool"]
        v1n1["Q5<br/>Bool"]
        v1n2["bvadd<br/>BV4"]
        v1n3["bvadd<br/>BV5"]
        v1n4["extract[3:0]<br/>BV4"]
        v1n5["extract[3:0]<br/>BV4"]
        v1n6["extract[4:0]<br/>BV5"]
        v1n7["extract[4:0]<br/>BV5"]
        v1n8["x<br/>BV16"]
        v1n9["y<br/>BV16"]
        v1n0 -->|"0"| v1n2
        v1n1 -->|"0"| v1n3
        v1n2 -->|"0"| v1n4
        v1n2 -->|"1"| v1n5
        v1n3 -->|"0"| v1n6
        v1n3 -->|"1"| v1n7
        v1n4 -->|"0"| v1n8
        v1n5 -->|"0"| v1n9
        v1n6 -->|"0"| v1n8
        v1n7 -->|"0"| v1n9
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v0n1,v1n0,v1n1 root
    class v0n4,v1n8,v1n9 shared
```
<!-- arena-generated:joint-depth-two:end -->

With the same input but `:arena_query_lookahead_max_depth 1`, the complete
`apply` line is:

```smt2
(apply (using-params arena-pipeline :arena_query_lookahead true
         :arena_query_lookahead_max_depth 1)
       :print_statistics true)
```

That separately executed variant tries **2** candidates, accepts **0** and
leaves the input graph unchanged at **16** gates.
At the default depth 2 the actual counters are **4 trials / 1 accepted chain /
2 actions / 1 joint chain**, and the final estimate is **9**.
The intermediate 20/21 figures explain the circuit accounting; they are not
additional committed states or separately measured solver runtimes.

### 5.11 A complete pipeline: eliminate, then recover DAG sharing

The written definition eliminates `w` from the two predicate assertions.
Goal-wide sharing then exposes the same `(bvadd a b)` in both outputs.
It is a single node with two parents in the returned DAG.

<!-- arena-generated:equations-and-sharing:begin -->
```smt2
(set-option :pp.flat_assoc false)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-const c (_ BitVec 8))
(declare-const d (_ BitVec 8))
(declare-const w (_ BitVec 8))
(declare-fun P ((_ BitVec 8)) Bool)
(assert (P (bvadd w c)))
(assert (P (bvadd a b d)))
(assert (= w (bvadd a b)))
(apply arena-pipeline :print_statistics true)
```

Observed goal assertions:

```text
(P (bvadd (bvadd a b) c))
(P (bvadd (bvadd a b) d))
```

```mermaid
flowchart LR
    subgraph s0["Before"]
        direction TB
        v0n0["P<br/>Bool"]
        v0n1["P<br/>Bool"]
        v0n2["=<br/>Bool"]
        v0n3["bvadd<br/>BV8"]
        v0n4["bvadd<br/>BV8"]
        v0n5["w<br/>BV8"]
        v0n6["bvadd<br/>BV8"]
        v0n7["c<br/>BV8"]
        v0n8["a<br/>BV8"]
        v0n9["b<br/>BV8"]
        v0n10["d<br/>BV8"]
        v0n0 -->|"0"| v0n3
        v0n1 -->|"0"| v0n4
        v0n2 -->|"0"| v0n5
        v0n2 -->|"1"| v0n6
        v0n3 -->|"0"| v0n5
        v0n3 -->|"1"| v0n7
        v0n4 -->|"0"| v0n8
        v0n4 -->|"1"| v0n9
        v0n4 -->|"2"| v0n10
        v0n6 -->|"0"| v0n8
        v0n6 -->|"1"| v0n9
    end
    subgraph s1["After"]
        direction TB
        v1n0["P<br/>Bool"]
        v1n1["P<br/>Bool"]
        v1n2["bvadd<br/>BV8"]
        v1n3["bvadd<br/>BV8"]
        v1n4["bvadd<br/>BV8"]
        v1n5["c<br/>BV8"]
        v1n6["d<br/>BV8"]
        v1n7["a<br/>BV8"]
        v1n8["b<br/>BV8"]
        v1n0 -->|"0"| v1n2
        v1n1 -->|"0"| v1n3
        v1n2 -->|"0"| v1n4
        v1n2 -->|"1"| v1n5
        v1n3 -->|"0"| v1n4
        v1n3 -->|"1"| v1n6
        v1n4 -->|"0"| v1n7
        v1n4 -->|"1"| v1n8
    end
    classDef root stroke:#1f6feb,stroke-width:3px
    classDef shared fill:#fff2cc,stroke:#9a6700,color:#24292f
    class v0n0,v0n1,v0n2,v1n0,v1n1 root
    class v0n5,v0n8,v0n9,v1n4 shared
```
<!-- arena-generated:equations-and-sharing:end -->

The observed counters include **3 imported assertions**, **1 substitution**,
**1 dropped definition**, **1 sharing step** and **9 sharing trials**.
At the public export/reconstruction boundary the adapter reports 4 exports:
three assertion slots (one now `true`) and the reconstruction definition.
The public tactic removes the redundant `true` from the printed goal.

The residual formula does not constrain an arbitrary old value of `w`.
To reconstruct a model, set `w = bvadd(a,b)`. Validation checks both
`input => residual` and
`(residual AND w=bvadd(a,b)) => input`, rather than falsely claiming that
dropping the definition preserves pointwise equivalence in `w`.

This pipeline avoids **intermediate** assertion export/reimport; it does not
claim that the public adapter performs no final AST/proof materialization.
For example, the observed complete call reports 9 materializations.
The native pipeline test checks zero materializations before its first `read`.

## 6. What was validated, and what was not

The 11 displayed examples plus the disabled/budget/depth variants make
**14 executed public-tactic cases**. The simplification skill and direct
CLI executions agree on every returned assertion. **15 negated semantic
checks return `unsat`**: 13 ordinary equivalence checks and the two
constructive projection checks for the final pipeline.
Exact commands, outputs, counters, binary hash and timings were captured.

The native binary and all implementation/F*/generated-producer inputs are
unchanged from R28. This documentation update does not claim another native
build, F* verification, independent control campaign or certification frame.
In particular, native arena behavior, a native proof object, a generated
verified producer, and acceptance by the independent F*/Pulse checker are
different evidence layers. Executing these illustrative terms is not a
claim that every illustrated operation has an independent checker ACCEPT.

The measured example-validation/publication costs and retained R28 build
evidence are recorded in [ARENA_PROFILE.md](ARENA_PROFILE.md).
