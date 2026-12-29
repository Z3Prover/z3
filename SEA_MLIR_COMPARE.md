# sea-mlir rewriter vs z3 arena-simplify

This report compares sea-mlir's arena BV rewriter (`sea-terms --rewrite`) with z3's
`arena-simplify` tactic on `QF_BV_small` (1,376 files, 2 s timeout). The goal is to find
instances where sea-mlir's rewriting is faster or produces smaller output, and to use
its ideas to improve the arena rewriter. The fix rounds are in "Rounds" below.

## Setup

Both tools run on the same host and OS: WSL Ubuntu 26.04, aarch64, 20 cores, clang 21.

- **sea-mlir** 0.15.0 (`779fdd44`), built from source with its pinned LLVM/MLIR
  (`3ef8b8cd3ba3`, Release, `LLVM_ENABLE_ASSERTIONS=ON`, as its build guide requires),
  z3 5.5.0 (`a73b5d7`) as its SMT-LIB parser, Boost 1.83 and GMP 6.3.
  - Its Release build compiles with `-UNDEBUG -D_GLIBCXX_ASSERTIONS` by its own design.
  - The only local change is a measurement timer: `sea-terms` prints `rewrite-seconds`,
    the time spent in `runArena`.
- **z3**: this checkout (the `C:\z3arena` working tree), built with
  `cmake -GNinja -DCMAKE_BUILD_TYPE=Release` and clang, target `shell`.

### Compatible functionality

`sea-terms --rewrite=dag` normally runs more than rewriting: solve-eqs and linear-equation
canonicalization are on by default. They are turned off, so that only rewriting is
measured:

    sea-terms --from=smt2 --rewrite=<policy> --solve-eqs=false --rewrite-lin-eqs=false

- Root elimination (`--rewrite-root-elim`) is off by default.
- No workload transformation is applied.
- The remaining dag-policy rules stay on: `ite.chain`, `cmp`, `extract.ext` and `eq.ext`
  are local size rules, not preprocessing.

Lookahead is off on both sides:
- z3's `arena_lookahead` is false by default.
- sea's policies have no query lookahead; their gain test is per candidate.

Two sea policies are measured:
- **dag**, the DAG-aware policy: it costs each candidate with sharing and takes a step
  only when the cost does not rise.
- **port**, which fires every candidate like a classic rewriter.

### What is measured

Time is each tool's own simplification time, without parsing:
- **z3:** a `z3 -in` session parses the file, an `(echo)` marks the end, then
  `(apply arena-simplify :print false)` is timed up to a second echo.
- **sea:** `rewrite-seconds`, which covers arena import, rewriting and export.

Both are the best of 2 runs. 16 files run in parallel. Over 2 s is a timeout.

Nodes are counted the same way for every tool: z3's `num-exprs` probe, the unique DAG
nodes of a goal. An n-ary associative application with k arguments counts k-1, so
flattening a shared term into many users shows up as growth.
- arena-simplify (and legacy `simplify`): the result goal, counted directly.
- input and sea output: the file and sea's `--out-smt2`, parsed by z3 without rewriting
  and counted the same way.

z3's SMT-LIB benchmark printer loses sharing across assertions (1.1 GB for one goal), so
outputs are not printed.

Scripts (all paths in the session can be reproduced from these):
- `scripts\sea_mlir_compare.py`: the harness (writes a CSV);
- `scripts\sea_mlir_plot.py`: the scatter plots and the summary tables.

## Baseline (round 0, 2026-12-24)

### DAG-aware policy (`--rewrite=dag`)

![time](sea_mlir_r0_dag_time.png)
![nodes after](sea_mlir_r0_dag_nodes.png)
![relative size](sea_mlir_r0_dag_reduction.png)

Files: 1376. Errors: sea_dag 0, arena 0.

| | sea_dag | arena-simplify |
|---|---:|---:|
| Timeouts (2 s) | 37 | 0 |
| Only this tool times out | 37 | 0 |
| Clearly faster (>1.2x and >50 ms) | 8 | 301 |
| Smaller output | 358 | 766 |
| Summed time, files both complete (s) | 133.5 | 65.7 |
| Summed output nodes | 29097217 | 33263375 |

Geometric mean of arena/sea_dag time over 1339 files both complete: 0.67. Equal output size: 214 files. Summed input nodes over the counted files: 31042399.

Largest output gaps where sea_dag is smaller (difference relative to the input size):

| File | input | sea_dag | arena | gap |
|---|---:|---:|---:|---:|
| brummayerbiere2_smulov4bw1024.smt2 | 8227 | 8223 | 541171 | 6478.0% |
| brummayerbiere2_smulov3bw1024.smt2 | 8227 | 8223 | 541171 | 6478.0% |
| brummayerbiere2_umulov2bw1024.smt2 | 8203 | 8203 | 529927 | 6360.2% |
| brummayerbiere2_smulov4bw0896.smt2 | 7203 | 7199 | 416179 | 5677.9% |
| brummayerbiere2_smulov3bw0896.smt2 | 7203 | 7199 | 416179 | 5677.9% |
| brummayerbiere2_umulov2bw0896.smt2 | 7179 | 7179 | 406343 | 5560.2% |
| brummayerbiere2_smulov4bw0768.smt2 | 6179 | 6175 | 307571 | 4877.7% |
| brummayerbiere2_smulov3bw0768.smt2 | 6179 | 6175 | 307571 | 4877.7% |
| brummayerbiere2_umulov2bw0768.smt2 | 6155 | 6155 | 299143 | 4760.2% |
| brummayerbiere2_smulov4bw0640.smt2 | 5155 | 5151 | 215347 | 4077.5% |
| brummayerbiere2_smulov3bw0640.smt2 | 5155 | 5151 | 215347 | 4077.5% |
| brummayerbiere2_umulov2bw0640.smt2 | 5131 | 5131 | 208327 | 3960.2% |
| brummayerbiere2_smulov4bw0512.smt2 | 4131 | 4127 | 139507 | 3277.2% |
| brummayerbiere2_smulov3bw0512.smt2 | 4131 | 4127 | 139507 | 3277.2% |
| brummayerbiere2_umulov2bw0512.smt2 | 4107 | 4107 | 133895 | 3160.2% |

Largest time gaps where sea_dag is faster:

| File | sea_dag (s) | arena (s) |
|---|---:|---:|
| brummayerbiere_countbitssrl256.smt2 | 0.010 | 0.224 |
| brummayerbiere_countbitssrl128.smt2 | 0.006 | 0.059 |
| brummayerbiere3_minandmaxor256.smt2 | 0.068 | 0.197 |
| brummayerbiere3_minand256.smt2 | 0.034 | 0.093 |
| brummayerbiere3_minxorminand256.smt2 | 0.104 | 0.212 |
| bmc-bv_intSqRoot.smt2 | 0.288 | 0.446 |
| brummayerbiere2_smulov4bw0896.smt2 | 0.174 | 0.233 |
| brummayerbiere2_smulov3bw0896.smt2 | 0.180 | 0.241 |

### Port policy (`--rewrite=port`)

![time](sea_mlir_r0_port_time.png)
![nodes after](sea_mlir_r0_port_nodes.png)
![relative size](sea_mlir_r0_port_reduction.png)

Files: 1376. Errors: sea_port 0, arena 0.

| | sea_port | arena-simplify |
|---|---:|---:|
| Timeouts (2 s) | 8 | 0 |
| Only this tool times out | 8 | 0 |
| Clearly faster (>1.2x and >50 ms) | 130 | 59 |
| Smaller output | 479 | 675 |
| Summed time, files both complete (s) | 65.3 | 69.5 |
| Summed output nodes | 33784713 | 34417264 |

Geometric mean of arena/sea_port time over 1368 files both complete: 1.47. Equal output size: 213 files. Summed input nodes over the counted files: 32117639.

Largest output gaps where sea_port is smaller (difference relative to the input size):

| File | input | sea_port | arena | gap |
|---|---:|---:|---:|---:|
| brummayerbiere2_smulov4bw1024.smt2 | 8227 | 275153 | 541171 | 3233.5% |
| brummayerbiere2_smulov3bw1024.smt2 | 8227 | 275153 | 541171 | 3233.5% |
| brummayerbiere2_umulov2bw1024.smt2 | 8203 | 269794 | 529927 | 3171.2% |
| brummayerbiere2_smulov4bw0896.smt2 | 7203 | 205892 | 416179 | 2919.4% |
| brummayerbiere2_smulov3bw0896.smt2 | 7203 | 205892 | 416179 | 2919.4% |
| brummayerbiere2_umulov2bw0896.smt2 | 7179 | 213366 | 406343 | 2688.1% |
| brummayerbiere2_smulov4bw0768.smt2 | 6179 | 149963 | 307571 | 2550.7% |
| brummayerbiere2_smulov3bw0768.smt2 | 6179 | 149963 | 307571 | 2550.7% |
| brummayerbiere2_umulov2bw0768.smt2 | 6155 | 152642 | 299143 | 2380.2% |
| brummayerbiere2_smulov4bw0640.smt2 | 5155 | 106979 | 215347 | 2102.2% |
| brummayerbiere2_smulov3bw0640.smt2 | 5155 | 106979 | 215347 | 2102.2% |
| brummayerbiere2_umulov2bw0640.smt2 | 5131 | 107803 | 208327 | 1959.2% |
| brummayerbiere2_smulov4bw0512.smt2 | 4131 | 66667 | 139507 | 1763.3% |
| brummayerbiere2_smulov3bw0512.smt2 | 4131 | 66667 | 139507 | 1763.3% |
| brummayerbiere2_umulov2bw0512.smt2 | 4107 | 67244 | 133895 | 1622.9% |


### Observations

- sea-mlir parses and rewrites every file without error under both policies.
- **Time:** arena-simplify is faster than sea's DAG policy: geomean 0.67, 0 timeouts
  against 37. Against the port policy it is slower: geomean 1.47, with 130 files clearly
  slower and 59 clearly faster. On small files sea-port's import and rewrite cost
  less per node.
- **Output size:** sea-dag's output is smaller on 358 files, arena's on 766. The large
  gaps are arena *growth*, which legacy `simplify` shares. Legacy is smaller than arena on
  176 files and larger on 1,050.

Two root causes found so far:

1. **Flattening shared conjunctions** (`brummayerbiere2_{s,u}mulov*`): 8k input nodes
   become 541k for arena, against 8k for sea-dag.
   - The 1-bit `bvand` chains turn into Boolean `and` chains through the lazy `bit()`
     conversion.
   - Each prefix conjunction is then flattened into every user, giving quadratic edges.
   - `:flat false` gives 10k nodes, so the cause is flattening rather than the rules.
   - `arena_dag_aware` already limits flattening to `query_uses <= 1`. A node built during
     a reduction is not yet counted for its fresh parent, though, and `record_rewrite`
     does not redirect parent edges, so its real fanout is undercounted.
   - Minimal repro: a chain `a(k+1) = bvand(a(k), bvnot(bit k))` with each `a(k)` used by
     its own `(= #b1 (bvor a(k) ...))` gives 35 nodes, against 25 with `:flat false`.
2. **`extract` pushed into a shared `ite`** (`brummayerbiere_countbitssrl*`): 4.6k nodes
   become 68k, against 3k for sea-dag.
   - `v(k+1) = ite(v(k) != 0, bvlshr(v(k), 1), v(k))`. The shift lowers to
     `concat(0, extract(w-1, 1, v(k)))`, and the next level's `extract` is pushed into the
     shared `ite` (`bv_rewriter::extract`, the guard copied from legacy).
   - Every level and width gets a new `ite`, about n²/2 in total (33k for n = 256).
   - sea keeps `bvlshr` by a constant, and its gain test refuses the duplication.

## Rounds

Each round:
- selects instances where sea-mlir beats arena-simplify on time, nodes after, or
  relative reduction;
- explains the sea-mlir rule or policy responsible;
- fixes the arena rewriter with a focused regression;
- reruns this comparison.

### Round 1 (2026-12-24): sharing of produced results, extract over shared `ite`

The round fixes both root causes listed under the baseline observations.

**Fix 1: count hash-consed results as shared** (`src/ast/arena/arena_rewriter.cpp`).

- Hash-consing a new parent can return a row that some earlier request was already
  rewritten to. That parent then reads the result directly as a normal form
  (request == result).
- `query_uses` never saw that second use, so `can_flatten` stayed true. Each prefix
  conjunction of the mulov chain was then copied into every user.
- The normalization now records every result that rewrites a different request
  (`produced`, kept across a batch as `batch_produced`).
- A result becomes `shared`, and is never flattened, when one of three things happens:
  - a second request produces it;
  - a completed read reaches a produced result;
  - a completed read reaches a rewritten request.
- Revisit candidates continue their requester's chain, so they do not count as a
  second producer.

```cpp
// finish(): a second request producing the same result shares it
if (!f.candidate && f.request != result.node) {
    if (produced.contains(result.node)) shared.insert(result.node);
    else produced.insert(result.node);
}
// completed(): a cache hit is another parent's use
if (!b.can_flatten(request) || request != result.node || produced.contains(result.node))
    shared.insert(result.node);
```

**Fix 2: no `extract` push into a shared `ite`** (`src/ast/arena/bv_rewriter.cpp`).

- The legacy guard only refuses duplication when both branches are shared `ite`s.
- `extract(ite(c, t, e))` now additionally requires either numeral branches or a
  flattenable `ite`. Otherwise it keeps `extract` over the shared `ite`, as sea's gain
  test does.
- With `arena_dag_aware=false`, `can_flatten` is always true, so legacy behaviour is
  unchanged there.

```cpp
bool constant = b.bv_numeral(then_branch, tv) && b.bv_numeral(else_branch, ev);
if ((single_use(then_branch) || single_use(else_branch) ||
     !b.is_basic(then_branch, OP_ITE) || !b.is_basic(else_branch, OP_ITE)) &&
    (constant || b.can_flatten(n))) { /* push extract into both branches */ }
```

**Regressions** (`src/test/arena_rewriter.cpp`):

- `test_bit_conjunction_chain_stays_shared` (n = 30): 147 DAG nodes with the dag-aware
  policy, against 552 when flattening.
- `test_extract_keeps_shared_ite`: popcount shape, w = 24.

Each test fails when its fix is disabled. The full `arena_rewriter` suite and the 20
focused arena selectors pass.

**Targeted results** (nodes after, `num-exprs`):

| File | input | arena r0 | arena r1 | sea_dag |
|---|---:|---:|---:|---:|
| brummayerbiere2_smulov4bw0512 | 4,131 | 139,507 | 10,221 | 4,127 |
| brummayerbiere_countbitssrl256 | 4.6k | 68,354 | 3,076 | 3,082 |

**Full comparison** (`full_r1.csv`, 1,376 files, 2 s, 16 jobs):

| | r0 vs sea_dag | r1 vs sea_dag | r0 vs sea_port | r1 vs sea_port |
|---|---:|---:|---:|---:|
| arena/sea time geomean | 0.67 | 0.64 | 1.47 | 1.43 |
| sea smaller output | 358 | 318 | 479 | 391 |
| arena smaller output | 766 | 810 | 675 | 763 |
| sea timeouts / arena timeouts | 37 / 0 | 33 / 0 | 8 / 0 | 8 / 0 |
| summed output nodes, sea / arena | | 29.2M / 26.7M | | 33.8M / 27.7M |

- Sea timeouts are measured against the same sea build, so the 37 → 33 change is run
  noise near the 2 s limit.
- Legacy parity improved too (`scripts/arena_simplify_perf.py`, 2 s, 20 jobs):
  - arena/simplify geomean 1.10 → 1.06;
  - files where arena is more than 50 ms slower: 365 → 288;
  - timeouts unchanged (arena 4, simplify 5).

Plots: `sea_mlir_r1_dag_{time,nodes,reduction}.png` and
`sea_mlir_r1_port_{time,nodes,reduction}.png`.

![r1 dag nodes](sea_mlir_r1_dag_nodes.png)
![r1 dag reduction](sea_mlir_r1_dag_reduction.png)
![r1 dag time](sea_mlir_r1_dag_time.png)

**Remaining gaps:**

- `brummayerbiere_nlzbe256`: 5.4k → 52k nodes, against 4.7k for sea_dag. This is the
  largest output gap and also exceeds sea_port.
- mulov: 10k against 4k.
- `bmc-bv_intSqRoot`: 73k against 37k.
- Small files: sea_port is faster (geomean 1.43), led by `brummayerbiere3_*`, `mcm_*`
  and `Sydr`.

### Round 2 (2026-12-24): Boolean projections of shared bit-vectors

Both remaining large output gaps came from the same mechanism: lowering 1-bit terms to
Boolean form through `bit2bool` projections (`bv_rewriter::bit`). sea-mlir keeps 1-bit
bit-vector terms and never projects bits out of a shared wide term, so it has neither
problem.

**Fix 1: a projection of a shared term is shared** (`arena_rewriter.cpp`, `finish`).

`brummayerbiere_nlzbe256` (52,479 nodes, sea_dag 4,740) builds a 1-bit disjunction chain
`f(k) = bvor(f(k-1), bvnot(b(k)))` and reads every prefix with `(= #b1 f(k))`.

- The bit-vector chain is shared correctly: the original `f(k)` has two query uses.
- `(= #b1 f(k+1))` becomes `or(bit2bool(f(k)'), ...)`. That `bit2bool` request is a fresh
  node with no recorded uses, so its Boolean `or` result was flattened into the next
  prefix, giving quadratic edges.
- A `bit2bool` request now inherits the sharing of its argument:

```cpp
if (!b.can_flatten(f.request)) shared.insert(result.node);
// A Boolean projection of a shared bit-vector ... is used by every user of that term.
else if (b.is_bv(f.request, OP_BIT2BOOL) && !b.can_flatten(b.a.arg(f.request, 0)))
    shared.insert(result.node);
```

**Fix 2: keep projections out of shared wide bitwise terms** (`bv_rewriter.cpp`, `bit`).

The mulov files (`smulov4bw0512`: 10,221 nodes, sea_dag 4,127) read every bit of a
shared 512-bit XNOR, `bvand(bvnot(bvand(bvnot v, bvnot w)), bvnot(bvand(v, w)))`, through
`extract(k, k, ·)` inside a 1-bit conjunction chain.

- `bit(n, k)` pushed each projection through the XNOR's operators. That copied about
  six Boolean nodes per bit instead of one projection of the shared term.
- Legacy `simplify` does the same (140k nodes).
- `bit` now keeps `bit2bool(n)` for a wide, non-flattenable `bvand`/`bvor`/`bvxor`/`ite`
  unless at most one operand is symbolic. In that case the push folds to a single
  projection, as in `bit(bvand(x, mask))`.
- `bit2bool` reports `BR_FAILED` when nothing changes.

```cpp
if (width(n) > 1 && !b.can_flatten(n) &&
    (b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR) || b.is_basic(n, OP_ITE))) {
    unsigned symbolic = 0;   // non-numeral operands (ite: branches)
    ...
    if (symbolic > 1) return b.mk_bv(OP_BIT2BOOL, {n}, 1, &position);
}
```

Both fixes are inactive with `arena_dag_aware=false`.

**Regressions** (`src/test/arena_rewriter.cpp`):

- `test_bit_projection_inherits_sharing`: rewrites one goal formula per prefix in a single
  batch (`dag_aware_batch_size`), as the tactic does. 240 nodes, against 646 without
  fix 1 or with the dag-aware policy off. A single-formula version did not distinguish
  the fix.
- `test_bit_projection_keeps_shared_bitwise`: a 32-bit shared XNOR chain. It fails when
  fix 2 is disabled.
- The full `arena_rewriter` suite and the 20 focused selectors pass.

**Targeted results** (nodes after):

| File | arena r1 | arena r2 | sea_dag | sea_port | legacy simplify |
|---|---:|---:|---:|---:|---:|
| brummayerbiere_nlzbe256 | 52,479 | 3,965 | 4,740 | 31,105 | 52,362 |
| brummayerbiere2_smulov4bw0512 | 10,221 | 4,120 | 4,127 | 66,667 | 140,527 |
| brummayerbiere2_smulov2bw512 | 11,245 | 5,144 | 6,171 | 68,711 | 141,551 |
| bmc-bv_intSqRoot | 73,386 | 37,303 | 37,116 | 438,917 | 571,382 |

**Full comparison** (`full_r2.csv`):

| | r1 vs sea_dag | r2 vs sea_dag | r1 vs sea_port | r2 vs sea_port |
|---|---:|---:|---:|---:|
| arena/sea time geomean | 0.64 | 0.64 | 1.43 | 1.42 |
| sea smaller output | 318 | 292 | 391 | 383 |
| arena smaller output | 810 | 834 | 763 | 771 |
| summed output nodes, sea / arena | 29.2M / 26.7M | 29.2M / 26.5M | 33.8M / 27.7M | 33.8M / 27.6M |

- The largest remaining output gap against sea_dag is 2 nodes, on 6-node
  `pspace_ndist.a.*` files: relative 33%, absolute negligible.
- Against sea_port it is `calypto_problem_13` (489 vs 359).

Legacy parity (`scripts/arena_simplify_perf.py`, two runs):

- Geomean 1.08 and 1.07, against 1.06 in round 1.
- Timeouts: arena 5/6, simplify 5/7. They come from files whose parse time alone is
  1.2–1.6 s (for example `Sydr_master_yices_predicate_12114`: arena 0.78 s and simplify
  0.70 s unloaded, arena output 22.7k nodes against 35.3k).
- These shifts are within run-to-run noise; unchanged parse time also varied by 6%.

Plots: `sea_mlir_r2_{dag,port}_{time,nodes,reduction}.png`.

![r2 dag nodes](sea_mlir_r2_dag_nodes.png)
![r2 dag reduction](sea_mlir_r2_dag_reduction.png)
![r2 port time](sea_mlir_r2_port_time.png)

**Remaining gaps:**

- Speed against sea_port on small files: `brummayerbiere3_minxor256` (0.010 s vs 0.087 s),
  `mcm_*` and `Sydr` predicates.
- `pspace_ndist`: 2 nodes.
- `calypto_problem_13` against sea_port.

### Round 3 (2026-12-24): wide powers of two; remaining node gaps are notation

**Node gaps examined.** Neither remaining node gap is a sharing problem.

- `pspace_ndist.a.*` (6 vs 8 nodes): z3 writes `bvult x y` canonically as
  `(not (bvule y x))`, adding one `not` per comparison. Legacy `simplify` does the same.
  This is a normal-form convention.
- `calypto_problem_13` (arena 489, legacy 488, sea_port 359): `sign_extend` is eliminated
  to `concat(repeat(msb), x)` and `repeat` to a concat of copies of the sign bit. Legacy
  does the same. A k-fold sign extension then counts as about k nodes instead of one.
  No shared structure is duplicated, so the legacy normal form is kept.

**Time gap by input size** (arena/sea_port geomean, r2):

| input nodes | files | arena/sea_port | arena median | sea_port median |
|---|---:|---:|---:|---:|
| 1-9 | 57 | 1.77 | 0.37 ms | 0.64 ms |
| 10-99 | 76 | 4.52 | 3.77 ms | 0.70 ms |
| 100-999 | 116 | 0.99 | 1.16 ms | 1.25 ms |
| 1k-10k | 624 | 1.52 | 6.45 ms | 3.97 ms |
| 10k-100k | 428 | 1.11 | 82 ms | 70 ms |

**The 10–99 node outlier: `rational::power_of_two` on very wide bit-vectors.** The bucket is
mostly `log-slicing_bvadd/bvsub_*` and `pspace_*`: 27–48 nodes over bit-vectors 20k–30k bits
wide. `log-slicing_bvadd_27966` took 28 ms in arena against 0.7 ms in sea.

- Repeating the `apply` 150 times in one process took only 0.08 s in total, so the cost is
  a one-time cost per process.
- The profile put it in `bv_rewriter::bitwise` → `rational::power_of_two(w)` →
  `mk_power_up_to`. That global cache stores every power `2^0 … 2^w`: about `w²/2` bits,
  49 MB at w = 28k.
- The arena BV code (`bv_rewriter.cpp`, `linear_bv.cpp`) now uses `pow2`:

```cpp
// rational::power_of_two caches every smaller power as well, which takes time and
// memory quadratic in k on very wide bit-vectors; wide powers are computed directly.
inline rational pow2(unsigned k) {
    return k <= 1024 ? rational::power_of_two(k) : rational(2).expt(static_cast<int>(k));
}
```

Results:

- `log-slicing_bvadd_27966`: 28.4 ms → 0.30 ms. `log-slicing_bvsub_22943`: 25.1 ms →
  0.64 ms. Legacy takes 23 ms and 135 ms; sea_port takes 0.7 ms on both.
- Output is unchanged (26 and 48 nodes).

**Regression:** `test_wide_bitwise_avoids_power_cache` rewrites `bvand(bvand(x, y), z) = u`
at width 60,000 and requires the allocated memory to grow by less than 32 MB. The old cache
would allocate about 225 MB.

- The cache is process-wide, and later tests in the suite grow it to 1.1 GB through other
  code paths. The test is therefore registered first in `tst_arena_rewriter`.
- It fails with `pow2` forced to the cached path.
- The full `arena_rewriter` suite and the 20 focused selectors pass.

**Full comparison** (`full_r3.csv`):

| | r2 | r3 |
|---|---:|---:|
| arena/sea_port time geomean | 1.42 | 1.25 |
| arena/sea_dag time geomean | 0.64 | 0.56 |
| sea_port smaller output / arena smaller | 383 / 771 | 383 / 771 |
| sea_dag smaller output / arena smaller | 292 / 834 | 292 / 831 |

By input size, r3:

| input nodes | arena/sea_port | arena median | sea_port median |
|---|---:|---:|---:|
| 1-9 | 0.47 | 0.33 ms | 0.66 ms |
| 10-99 | 0.57 | 0.43 ms | 0.70 ms |
| 100-999 | 1.04 | 1.18 ms | 1.25 ms |
| 1k-10k | 1.47 | 6.78 ms | 4.22 ms |
| 10k-100k | 1.11 | 82 ms | 69 ms |
| ≥100k | 1.19 | 235 ms | 225 ms |

Legacy parity improved: arena/simplify geomean 1.04, against 1.07–1.08 in round 2.
Timeouts were 7 for arena and 8 for simplify under heavier host load; parse time was 328 s
against 313–326 s.

Plots: `sea_mlir_r3_{dag,port}_{time,nodes,reduction}.png`.

![r3 port time](sea_mlir_r3_port_time.png)

**Remaining gap: per-node constant cost on 1k–10k node files.** Profile of `mcm_138`
(46.9k nodes; 0.103 s arena, 0.028 s simplify, 0.030 s sea_port), measured with the
`apply` repeated 40 times:

- Arena runs 47.6k normalization frames, against legacy's 138k rewriter steps. Its cost
  per frame is about 10× legacy's cost per step.
- Inclusive time:
  - `normalize`: 66%, of which `reduce_core` is 43% (BV 20%, basic 14%) and
    `mk_shared_app` 14%;
  - import (`begin_batch`): 10%; export: 7%; teardown: 5%.
- No single hotspot: the largest exclusive costs are `find` (8.8%),
  `register_node_core` (7.7%), `rewrite_builder::is`, `ast_table::push_erase`,
  `equal`, `append_record`.
- Output size equals legacy's (50.7k vs 50.0k). sea_port leaves the input unchanged.

### Schedule stopped (2026-12-24)

The sea-mlir-guided rounds are stopped. The remaining differences are not rewrite or
sharing gaps that a sea-mlir insight could fix in the arena rewriter:

- **Output size:** every remaining case where sea is smaller comes from z3's normal forms,
  which legacy `simplify` shares:
  - `bvult` written as `not bvule`;
  - sign extension eliminated to `concat`/`repeat`.

  The quadratic sharing losses (mulov, nlzbe, countbitssrl, intSqRoot) were fixed in
  rounds 1–2. Arena's summed output is 26.4M nodes, against 29.1M for sea_dag and 33.8M
  for sea_port.
- **Time:** arena is faster than sea_dag (geomean 0.56) and faster than sea_port on files
  with fewer than 100 input nodes. On 1k–10k node files it is about 1.5× slower than
  sea_port. That comes from arena's per-node constant cost: hash-consing, history and undo
  records, import and export. It is not a sea-mlir rewrite or policy, and sea_port mostly
  leaves those inputs unchanged. Reducing it is engineering on arena's data structures,
  the subject of the legacy-parity rounds in `ARENA_PERF_IMPROVEMENTS.md`.
- **Out of scope:** sea-mlir's solve-eqs, linear-equation and root-elimination features
  stay disabled in all measurements.

## Feature comparison

The rewriting-only rounds above disable sea-mlir's solve-eqs, linear equations and root
elimination. Here those features are on, paired with the corresponding parts of z3's
`arena-pipeline` tactic (normalization, solve-eqs, linear forms, whole-query lookahead and
sharing in one arena). Legacy `(then simplify solve-eqs)` is reported where it is the
counterpart.

### Paired configurations

`scripts\sea_mlir_compare.py --config <name>` selects a pair. Without `--config` the
harness keeps the rewriting-only mode of rounds 0–3.

| Config | z3 (`arena-pipeline` params) | sea-terms (`--from=smt2 --rewrite=dag` plus) | legacy |
|---|---|---|---|
| `se` | `:arena_solve_eqs_drop_defs true` | `--solve-eqs=true --rewrite-lin-eqs=false --solve-eqs-drop-defs=on` | `(then simplify solve-eqs)` |
| `se_lin` | `se` + `:arena_linear true` | `--solve-eqs=true --rewrite-lin-eqs=true --solve-eqs-drop-defs=on` | same |
| `se_lin_la` | `se_lin` + `:arena_query_lookahead true` | `se_lin` + `--rewrite-root-elim --root-elim-estimate=trial` | same |
| `se_keep` | `:arena_solve_eqs_drop_defs false` | `--solve-eqs=true --rewrite-lin-eqs=false --solve-eqs-drop-defs=off` | none |

- **Definition dropping is matched.** Dropped definitions leave the goal for the model
  trail in z3 and the existential projection in sea; both count only what remains.
  `se_keep` keeps them on both sides.
- **Speculation.** sea-terms has no query lookahead. Root elimination with
  `--root-elim-estimate=trial` (rule firings on the rebuilt nodes before committing) is its
  closest analogue, so it is paired with z3's whole-query lookahead. Neither side's
  speculation is on in the other configurations.
- `--rewrite-effort` stays at sea's default, `full`.
- Measurement is unchanged from the rewriting-only rounds: tool time without parsing, best
  of 2, 2 s timeout, 16 files in parallel, `num-exprs` node counts.

### Feature round 1 (2026-12-24): baseline and three pipeline scaling bugs

**Baseline (f0).** The arena pipeline failed or timed out on about 40% of the files in
every configuration:

| | `se` | `se_lin` | `se_lin_la` | `se_keep` |
|---|---:|---:|---:|---:|
| arena ok / timeout / error | 804 / 279 / 293 | 802 / 282 / 292 | 765 / 318 / 293 | 803 / 280 / 293 |
| arena/sea time geomean (files both complete) | 7.30 | 14.71 | 16.20 | 7.36 |
| arena summed time / sea summed time (s) | 233.6 / 13.3 | 313.0 / 16.3 | 342.7 / 16.7 | 226.6 / 12.8 |

![f0 se time](sea_mlir_f0_se_time.png)

All 293 errors were `max. steps exceeded`. On `log-slicing_bvashr_0526` (3k nodes) arena
took 1.05 s, against 0.08 s for legacy and 0.02 s for sea, with equal output (1,908 vs
1,913 nodes).

**Diagnosis.** Profiles of `log-slicing_bvashr_0526` and
`2018-Mann_arbiter_data_integrity_n4q8w8d8b30` (10k substitutions) showed:

1. **Fixed step budget.** The pipeline inherited the generic `arena_max_steps = 10000`.
   `normalize_query` charges one step per normalized node, so every goal past about 10k
   nodes failed outright, regardless of time. sea-mlir and legacy solve-eqs bound rounds
   and resources, not total steps.
2. **Term-candidate uses were quadratic.** For each non-atom candidate (`T = t`),
   `solve_eqs_arena::uses` walked the whole query with a fresh work list and visited set,
   comparing every node with `equal`. That was 82% of `log-slicing` (47% in allocation).
   Atom candidates already used a one-pass index.
3. **Quadratic bookkeeping per phase and per trial:**
   - `compatible` compared each choice with every plan entry by `equal`;
   - the costed branch scanned all choices for every slot;
   - `droppable` and `collect_symbols` tested membership with linear
     `ptr_vector::contains` and ran a definitions × definitions × symbols fixpoint;
   - `measure` keyed canonical signatures in a `std::map`;
   - the array plugin's `pre_process` re-walked every assertion's shared cone, even when
     no assertion was a quantified array definition.

**Fixes** (`src/ast/arena/solve_eqs_arena.cpp`, `solve_eqs_theory_plugins.cpp`,
`src/ast/simplifiers/solve_eqs_arena.h`):

- `arena-pipeline` and `solve-eqs-arena` default to an unlimited `arena_max_steps`. They
  are bounded by the resource limits, like legacy `solve-eqs`. An explicit
  `arena_max_steps` still applies.
- Term-candidate uses come from one indexed pass per phase:
  - edges into each representative, counted per assertion;
  - representatives bucketed by a structural hash consistent with
    `rewrite_builder::equal` (`structural_hash`);
  - each lookup verified with `equal`.

  The counts are exactly those of the old walk.
- The plan keeps slot and variable indexes, so `compatible` is a hashed lookup. Choices
  are grouped by slot for the costed trials.
- `droppable` collects live symbols in one walk into a hash set and propagates kept
  definitions through a symbol→definition index. `measure` uses a hash map; its ids follow
  insertion order, so costs are unchanged.
- The array plugin's `pre_process` returns immediately without quantified assertions, and
  shares one visited set across assertions.

Every fix preserves results. Outputs and solve-eqs statistics (substitutions, trials,
rejections, drops) are identical before and after on the profiled files and on all
common files of the rerun.

| File | before | after | legacy | sea |
|---|---:|---:|---:|---:|
| `log-slicing_bvashr_0526` (isolated, Windows) | 4.13 s | 0.25 s | 0.08 s | 0.02 s |
| `2018-Mann_arbiter…n4q8w8d8b30` | step error (13.85 s unlimited) | 5.93 s | 0.19 s | timeout |

**Regressions** (`src/test/arena_rewriter.cpp`), each failing under its mutation:

- `arena_equation_term_use_scans`: 64 term equations; term-use visits must be linear.
  Rebuilding the index per candidate gives 110,592 visits against a bound of about 2k.
- `arena_pipeline_default_steps`: a 12k-step goal completes with default parameters, and
  an explicit 10,000-step budget still fails. Removing the default aborts the suite.

All 20 focused arena selectors and the full `arena_rewriter` suite pass.

**After (f1).** The arena column changed; sea and legacy are the same tools:

| | `se` | `se_lin` | `se_lin_la` | `se_keep` |
|---|---:|---:|---:|---:|
| arena ok / timeout / error | 1,088 / 288 / 0 | 1,057 / 319 / 0 | 1,029 / 347 / 0 | 1,086 / 290 / 0 |
| arena f1/f0 time geomean, files both runs complete | 0.50 (798) | 0.50 (788) | 0.66 (752) | 0.51 (797) |
| identical arena output on those files | all | all | all | all |
| arena/sea time geomean (files both complete) | 3.49 (1,087) | 6.75 (1,056) | 8.98 (1,028) | 3.59 (1,085) |
| arena output smaller / sea smaller | 761 / 220 | 741 / 231 | 671 / 276 | 597 / 446 |
| summed output nodes, sea / arena | 12.74M / 12.28M | 11.78M / 11.48M | 11.66M / 11.40M | 12.79M / 12.50M |
| arena vs legacy: time geomean / arena smaller / larger | 3.56 / 883 / 130 | 7.31 / 919 / 58 | 10.75 / 903 / 50 | — |

The f0 and f1 cross-tool geomeans cover different file sets (f1 adds the ~290 files that
used to fail), so compare the f1/f0 row for speed.

![f1 se time](sea_mlir_f1_se_time.png)
![f1 se nodes](sea_mlir_f1_se_nodes.png)
![f1 se reduction](sea_mlir_f1_se_reduction.png)

Plots for every configuration and both runs: `sea_mlir_f{0,1}_<config>_{time,nodes,reduction}.png`.

The legacy parity benchmark is unchanged: `arena-simplify` geomean 1.054 against 1.047 in
round 13, and the same parse-bound arena-only timeouts. `qf_bv_small_f1.csv`.

**Findings for the next rounds.**

- **Output size:** arena already produces smaller output than sea on most files in every
  configuration, and about 2.5% fewer summed nodes.

  sea's smaller cases are the known normal-form differences (`pspace_*`, 6–9 node
  inputs). One linear-form case stands out: `brummayerbiere3_isqrtnoif`, 262 vs 191 nodes
  in `se_lin`.
- **Time:** time is the dominant gap. sea's solve-eqs commits a whole phase for one
  costed trial, and its size phase is incremental.

  The arena pipeline still does whole-query work per trial: speculative `apply` plus
  `normalize`, `measure`, `droppable`, and the per-phase term index. That gives 5.9 s on
  `Mann_arbiter` against 0.19 s for legacy.
- **Remaining timeouts:** mostly Sydr (139), float (93) and mcm (34). Lookahead (`se_lin_la`)
  and linear forms (`se_lin`) add 30–60 timeouts each.

  The next rounds target incremental trial costing (cost deltas over the touched cone
  rather than a whole-query `measure`) and these families.
### Feature round 2 (2026-12-24)

**Selection.** This round took the smallest arena-timeout representatives from the f1 `se`
run, one per family, plus `Mann_arbiter`. Each was timed in isolation (Windows ARM64,
best of 2, `(using-params arena-pipeline :arena_solve_eqs_drop_defs true)`):

| File | f1 arena | f2 arena | legacy | sea | output nodes |
|---|---:|---:|---:|---:|---:|
| `mcm_126` | 1.48 s | 0.21 s | 0.15 s | 0.08 s | 50,763 (unchanged) |
| `20210219-Sydr_symbolic_memory_linear_faad_predicate_1385` | 1.77 s | 0.82 s | 0.06 s | 0.16 s | 11,188 (unchanged) |
| `float_test_v3_r8_vr5_c1_s8257` | 2.59 s | 0.27 s | 0.02 s | 0.18 s | 9,934 (unchanged) |
| `2019-Wolf-fmbench_2018E_VexRiscv-regch0-15-unrolled-nomem` | 3.82 s | 1.33 s | 0.07 s | 0.39 s | 5,973 (unchanged) |
| `2018-Mann_arbiter_data_integrity_n4q8w8d8b30` | 5.93 s | 2.64 s | 0.11 s | timeout | 8,306 (unchanged) |

Legacy output is much larger on these files (for example 29,358 nodes on Mann and 45,043
on Sydr), so the arena work buys real reduction; the gap is the cost of computing it.

**Insight 1: identity-hashed maps keyed by node index cluster.** A `node_id.index` keeps
the node kind in bits 29-31 and the row in the low bits. `u_map` hashes with the
identity, and the table masks the low bits. Nodes in the same row but of different kinds
therefore share a probe start, and runs of consecutive rows merge into long clusters
under linear probing. On `mcm_126`, 59k iterations of `structural_hash` took 0.83 s.
Mixing the key fixes it:

```cpp
// node_set.h
struct node_index_hash { unsigned operator()(unsigned u) const { return hash_u(u); } };
template<typename Value> using node_index_map = map<unsigned, Value, node_index_hash, u_eq>;
```

It replaces `u_map` for the solve-eqs `structural_hash` memo, the term-use counters and
the phase hashes. It also replaces it in `rewrite_session::measure`, which costs each of
up to 128 BV-sharing trials and was 73% of the `float` profile. That `measure` also
switched its canonical-signature table from `std::map` to a hashed `std::unordered_map`.
Ids are assigned in insertion order, so the cost does not depend on the container.
Proof versions form a single dense sequence and do not cluster, so maps keyed by version
stay `u_map`.

**Insight 2: avoid work whose result is empty.**

- `assertion_bridge::read_version` extracted, for every rewritten version, the assertions
  that the rewrite relied on, only to join their dependencies. This was 36% of the Wolf
  profile. Without proofs, and when no seed carries a proof or a dependency, that join is
  empty. The bridge now counts justified seeds and, in that case, only waits for
  `previous`:

  ```cpp
  unsigned_vector deps;
  if (m_justified_seeds || m.proofs_enabled()) deps = premises(current);
  else if (!v.seed) deps.push_back(v.previous);
  ```

  The count is not decremented on rollback, so it errs toward the full computation.
- Each definition's symbol set was collected eagerly by walking its term (31% of `apply`
  on Mann). It is now computed on first use from the definition's immutable proof
  versions, and only `droppable` (for kept definitions) and `check_must` use it.
- `measure(projected)` used to call `droppable()`, a second walk over all unretained
  assertions, on every trial. Unretained roots are never skipped, so `measure` now walks
  them first and collects the live symbols as it goes. It then decides the projection and
  walks the retained roots. The root conjunction's cost does not depend on the walk order.
- `m_dropped.contains(i)` and `dropped(slot)` were linear scans, which made `droppable`'s
  fixpoint and `read()` quadratic with 10k dropped definitions. They are replaced by a
  per-definition flag and per-slot counts, maintained on add and on rollback/pop.

Results stay identical:

- A temporary check compared the version-walk symbol sets (definitions and live symbols)
  and the resulting drop vectors with the old arena walks. All 1,376 files agreed in
  `se_lin`, `se_lin_la` and `se_keep`.
- The check found one bug first: `unsigned_vector todo{version}` calls z3's `vector`
  size constructor, so the walk started from record 0.
- Node counts are identical on every file that completes in both runs.

**Remaining Mann cost.** All 86 costed trials there are term-to-term equations such as
`(= (ite c #b1 #b0) (ite d #b1 #b0))`. By symmetry each is cost-neutral and gets
rejected. Each trial still re-normalizes the whole query (38% of the profile), and that
sweep is deliberate because context-dependent guards can change anywhere.

**Regression.** `arena_assertion_read_premises` (in `src/test/arena_rewriter.cpp`):

- without dependencies, no premise extraction may run (0 queries);
- with a dependency, extraction runs (64 queries) and the dependency reaches the
  rewritten assertions.

Forcing the extraction path (`if (true)`) fails the test (64 queries without
justification). All 20 focused arena selectors and the full `arena_rewriter` suite
(117 s) pass.

**After (f2):**

| | `se` | `se_lin` | `se_lin_la` | `se_keep` |
|---|---:|---:|---:|---:|
| arena ok / timeout (f1) | 1,088 / 288 | 1,057 / 319 | 1,029 / 347 | 1,086 / 290 |
| arena ok / timeout (f2) | 1,214 / 162 | 1,178 / 198 | 1,158 / 218 | 1,224 / 152 |
| f2/f1 arena time geomean, files both complete | 0.60 (1,087) | 0.78 (1,056) | 0.83 (1,024) | 0.57 (1,086) |
| identical arena output on those files | all | all | all | all |
| arena/sea time geomean, files both complete (f1 → f2) | 3.67 → 2.15 | 6.02 → 4.59 | 7.99 → 5.99 | 3.78 → 2.13 |
| arena/sea node geomean (f2) | 0.923 | 0.931 | 0.939 | 0.961 |
| files newly complete / lost | 127 / 1 | 122 / 1 | 134 / 5 | 138 / 0 |

The lost files sit near the 2 s limit under 16-way load. For example,
`brummayerbiere3_minandmaxor256` takes 1.27 s isolated and took 1.45 s in f1.

![f2 se time](sea_mlir_f2_se_time.png)
![f2 se nodes](sea_mlir_f2_se_nodes.png)
![f2 se reduction](sea_mlir_f2_se_reduction.png)

Plots for every configuration: `sea_mlir_f2_<config>_{time,nodes,reduction}.png`.

The legacy parity benchmark has not regressed: `arena-simplify` geomean 1.047, equal to
round 13 (1.054 in f1). Arena-only timeouts: `float_sin.c.125`, `mcm_182`, `mcm_183`
(parse-bound, as in round 13). See `qf_bv_small_f2.csv`.

**Next targets.** The `se` timeouts are now Sydr 111, float 23, Wolf 11, mcm 9, and 136
of them complete in sea. Output size still favours arena. The remaining time gap is
whole-query re-normalization and measurement per costed trial. The next rounds can make
that incremental or reject cost-neutral trials without running them, while keeping
decisions identical.
### Feature round 3 (2026-12-25)

**Selection.** The five smallest remaining `se` timeouts, each from a different family:

| File | f2 arena | f3 arena | legacy | sea | output nodes |
|---|---:|---:|---:|---:|---:|
| `20210219-Sydr_symbolic_memory_linear_minigzip_predicate_492` | 30.8 s | 13.6 s | 0.12 s | 0.71 s | 42,954 (unchanged) |
| `2019-Mann_digital-estimation-convergence-bmc-fwd` | 2.57 s | 2.03 s | 0.06 s | 1.10 s | 1,491 (unchanged) |
| `float_sin2.c.20` | 2.55 s | 1.15 s | 0.08 s | 0.43 s | 20,068 (unchanged) |
| `20210219-Sydr_symbolic_memory_linear_faad_predicate_1624` | 1.76 s | 0.76 s | 0.06 s | 0.24 s | 14,413 (unchanged) |
| `brummayerbiere3_minandmaxor256` | 1.23 s | 1.20 s | 0.64 s | 0.09 s | 15,093 (unchanged) |

**Insight 1: per-assertion walks over a shared DAG.** The solve-eqs use counts (how often
a candidate occurs outside its own equation) walked every assertion's DAG separately. When
the assertions share a large memory DAG, that is quadratic. Sydr faad 1624 counted 7.85M
term-use and 4.09M atom-use visits for a 55k-node query.

The counts have a closed form. For each node p, let S(p) be the set of assertions whose DAG
contains p. Then:

- count(r, i) = the number of edges p → r with i ∈ S(p), plus 1 if r is root i;
- total(r) = Σ |S(p)| over the edges p → r.

One union pass in topological order computes S(p) as a bitset per node. Totals become
popcounts, and the own-assertion count is a bit test per edge into the candidate:

```cpp
for (unsigned k = 0; k < count; ++k) {              // parents before children
    uint64_t const* bits = occ.reach.data() + uint64_t(k) * words;
    uint64_t weight = popcount(bits);              // |S(p)|
    for (auto child : b.args_view(occ.nodes[k])) {
        or_into(reach(child), bits);               // S(child) |= S(p)
        add_edge(child, k, weight);                // total(find(child)) += |S(p)|
    }
}
```

The bitsets are bounded at 4M words (32 MB). Past that bound the per-assertion walks
remain. A temporary check compared both methods on every call: all 1,248 files that reach
the index agreed exactly, so the plans and outputs do not change. Sydr faad 1624 went from
1.76 s to 0.79 s, and float_sin2 from 2.55 s to 1.16 s.

**Insight 2: sparse proof-version keys cluster too.** After that fix, minigzip spent 57%
in solve-eqs `measure`, and almost all of it in `u_map::find_core` on `ids`, keyed by proof
version. Round 2 assumed dense version numbers were safe for an identity hash. But
`measure` keys only a sparse subset of a long version sequence, and versions that differ
by a multiple of the table capacity land in the same bucket.

`measure`'s `ids`, and `query_view`'s `ids`, `root_counts`, `versions` and `positions`, now
use the mixing `node_index_map`. minigzip went from 30.8 s to 13.6 s.

The same switch in `lookahead_rewriter` (`ids`, `memo`) slowed the legacy-parity
benchmark: its geomean was 1.067–1.069 in two runs. Those maps are tiny and built per
call, so the mixing hash only adds cost there. Reverting that file restored 1.043.

**Remaining minigzip cost.** 69% of minigzip is `normalize_query`. Each of its 62
accepted costed trials re-reduces all 45k nodes, and `bv_rewriter` rebuilds polynomial
forms that hash-cons back to the same nodes, each creating congruence versions. Skipping
nodes already in normal form is not a local fix: `reduce_node` reads context such as
guards, `query_uses` and parent counts. This is left for a dedicated change.

**Regression.** `arena_equation_shared_use_scans`: 128 assertions over a 512-deep shared
chain need 4,112 use visits. Forcing the per-assertion walk gives 65,984, which fails the
6,144 bound. All 20 focused selectors and the full `arena_rewriter` suite (118 s) pass.

**After (f3).** The WSL run still contained the lookahead-map switch that was later
reverted. It affects only `se_lin_la`.

| | `se` | `se_lin` | `se_lin_la` | `se_keep` |
|---|---:|---:|---:|---:|
| arena ok / timeout (f2 → f3) | 1,214/162 → 1,233/143 | 1,178/198 → 1,195/181 | 1,158/218 → 1,196/180 | 1,224/152 → 1,239/137 |
| f3/f2 arena time geomean, files both complete | 0.93 (1,213) | 0.88 (1,165) | 0.80 (1,156) | 0.99 (1,221) |
| identical arena output on those files | all | all | all | all |
| arena/sea time geomean (f2 → f3) | 2.15 → 2.05 | 4.59 → 3.94 | 5.99 → 4.97 | 2.13 → 2.12 |
| arena/sea node geomean (f3) | 0.920 | 0.933 | 0.935 | 0.956 |

Some files were lost, all near the 2 s limit under 16-way load: 1, 13, 2 and 3 in the four
configurations. Isolated, the `se_lin` losses run in 1.1–1.4 s, with the same time under
the old use-count walk (for example readelf 2118: 1.17 s versus 1.10 s).

![f3 se time](sea_mlir_f3_se_time.png)
![f3 se_lin_la time](sea_mlir_f3_se_lin_la_time.png)

Plots: `sea_mlir_f3_<config>_{time,nodes,reduction}.png`.

The legacy parity benchmark has not regressed: `arena-simplify` geomean 1.043, against
1.047 in round 13 (`qf_bv_small_f3c.csv`). The earlier f3 runs (1.069 and 1.067) measured
the lookahead-map switch before its revert.

**Next targets.** The `se` timeouts are Sydr 105, float 14, Wolf 11 and mcm 8; sea
completes 122 of them. Per-trial whole-query normalization is now the dominant cost.
## Review of `arena-for-nikolaj.md` (2026-12-25)

An external review listed six items and some lessons from the sea-mlir arena. Action taken
on each:

| # | Item | Action |
|---|---|---|
| 1 | No cycle check in release builds | **Not added, by design.** Reductions must be cycle-free; this is a contract on reducers, not something storage checks at run time. `replace_core` now treats a cycle as a debug assertion like `record_rewrite` does: `SASSERT(!reaches(to, from))`. It throws only on a sort mismatch. The tests that expected an exception for a cyclic `replace` were removed. |
| 2 | Results cut by the cycle guard were memoized | **Fixed.** A result cut by the active-rewrite guard, or by a failed `schedule_revisit`, is *provisional*. Every result built on it is provisional too, and provisional results are never memoized. New stat `arena.normalization-guard-cuts`. The reviewer's interacting rules `p(x)->g(q(x))`, `q(x)->h(p(x))` are now the regression `guard_cut_not_memoized`. |
| 3 | `check_query_state` failed after a kept `record_rewrite` on a root | **Fixed.** A journaled `rewrite_row_ext::recorded` flag marks links made by `record_rewrite`, which move no edges, counts or root slots. The checker resolves only `replace` links. The `is_root`/`query_uses` documentation now describes what they actually do (they read the representative); their behavior is unchanged because rewriters depend on it. Regression `test_recorded_root_query_state`. |
| 4 | Rollback lost a hash-cons entry | **Fixed.** `prefer_signature` logs the row it displaces, per kind and in row order. `arena_table::shrink` hands the entry back to that row when the newer row is removed. Regression `test_superseded_signature_rollback` (the reviewer's case 4). |
| 5 | `replace` walked the target's cone on every call | **Resolved by item 1.** The walk is now a debug assertion, so release builds pay nothing; the rank patch is not needed. |
| 6 | Undo/proof history kept with proofs off | **Deferred.** It would need history-free export and dropping the journal at commit, with a rebuild on invalidation. That is an architectural change, and the review's evidence is synthetic: 600 to 520 ns per row on construction only. Profiles of the current comparison targets are dominated by `normalize_query` sweeps, not journaling. We will revisit this if a feature round profiles it as a hotspot. |

Lessons:
- *Congruent rows after `replace`* are already handled for output: export re-hash-conses through the `ast_manager`, and node counts match sea on `se`. Merging them internally is deferred.
- *Wake on use-count change* is the same direction as the incremental `normalize_query` target already planned.
- *Measure-bounded rule interaction* and *idempotence gating* match the existing step limit and the parity/sea comparisons.

Validation:
- All three regressions are mutation-verified. Removing `if (provisional) memoize = false;` makes `record_rewrite` hit its cycle assertion on the reviewer's rules. Resolving through recorded links fails `check_query_state`. Skipping the superseded restore fails `find_app(f,{x}) == n`.
- The 20 arena selectors and `arena_rewriter` pass.
- QF_BV_small: the guard cut fires on 0 of 1376 files. Parity geomean is 1.043, unchanged from f3c, with the same timeouts.
### Feature round 4 (2026-12-25): cost of the linear-form guard

**Targets.**
- The largest se_lin overheads relative to se: `log-slicing_bvsub_*` (48 input nodes, about 1.2–1.7 s), `float_mult1/2.c.50`, `float_div2.c.30`, `mcm_131` and `bmc-bv_ex30`.
- Sea finishes all of them in 2–250 ms.
- Linear forms added 138 s in total over se in f3.

**Diagnosis.** The ARM64 profile of float_mult1 showed `linear_bv::run` taking 72% of the time. Timers around its phases showed three causes:

1. **Clustered hash maps.**
   - The planner's `form_of`/`replacement` maps and the guard's `terms`/`versions` maps were `u_map`s.
   - These are keyed by node handles (the kind tag sits in the high bits) and by sparse proof-version indexes. Under the identity hash they cluster, as the measure and query-view maps did in rounds 2–3.
   - Building the guard terms took 0.44 s; plan building and the leaf cuts took 0.04 s each.
   - The fix switches the four maps to `node_index_map`. On float_mult1 the guard terms drop from 0.44 s to 0.034 s and plan building from 0.041 s to 0.006 s.
2. **Quadratic sharing pass.**
   - `bv::shared_circuit_gates` called `maximize_bv_sharing_rw` once per circuit output.
   - That pass runs on the arena `app_rewriter`, which has no cache across calls, so every output re-imported the shared cone.
   - The fix wraps all outputs of a circuit in a fresh uninterpreted predicate and runs one sharing pass. The sharing rewriter does not target the predicate.
3. **Double bit-blasting.**
   - The before and after circuits share most of their structure, but each was blasted by its own `bit_blaster_rewriter`.
   - The new overload `shared_circuit_gates(m, before, after)` uses one blaster and one wire map for both. Each side keeps its own sharing pass, since `maximize_ac_sharing` remembers pairs.
   - Gate counts can still shift slightly, because the blaster orders gate arguments by expression id. They already varied this way before.
   - On these files, and on all 1376 files, every guard decision and output size is unchanged.

```cpp
// linear_bv.cpp: before/after counted in one pass
std::tie(out.gates_before, out.gates_after) = bv::shared_circuit_gates(shadow, cb, ca);
```

| file (se_lin) | before | after |
|---|---:|---:|
| float_mult1.c.50 | 1.46 s | 0.70 s |
| float_div2.c.30 | 1.32 s | 0.58 s |
| mcm_131 | 1.05 s | 0.48 s |
| bmc-bv_ex30 | 1.07 s | 0.75 s |
| log-slicing_bvsub_17958 | 1.05 s | 0.84 s |

**What remains.**
- log-slicing is dominated by blasting itself: 17958-bit words give about 680K gates, which is under the 1M-bit guard budget. The accepted rewrite saves 36K gates (10%), so the budget is left unchanged.
- Linear forms raise word-level node counts on float (88 files) and Sydr (51 files), e.g. `float_div2.c.30` goes from 9344 to 10692 nodes while sea stays at 9344, even as gates fall by 35%. The guard optimizes gates, sea's metric is nodes. This is the next round's target.

**Validation.**
- `arena_rewriter`, `bv_canonical_sums` and the 20 arena selectors pass.
- f4 output node counts are identical to f3 on every file in every configuration.

**f4 results** (plots `sea_mlir_f4_<config>_{time,nodes,reduction}.png`):

| config | timeouts f3 → f4 | summed time f3 → f4 (files both complete) | arena/sea geomean |
|---|---:|---:|---:|
| se | 143 → 130 | 219.9 → 191.6 s | 1.76 |
| se_lin | 181 → 151 | 325.4 → 257.0 s | 3.56 |
| se_lin_la | 180 → 151 | 421.6 → 349.9 s | 4.51 |
| se_keep | 137 → 127 | | 1.80 |

se does not run linear forms, so its gain is mostly run-to-run variance.

Parity: geomean 1.052 under load, and 1.041 on a rerun (`qf_bv_small_f4b.csv`; f3c was 1.043).
### Feature round 5 (2026-12-25): incremental renormalization in lookahead trials

**Targets.** These Sydr and mcm files lose the most time to lookahead (se_lin_la minus se_lin in f4):
- `Sydr_master_yices_predicate_1754/2288/2066`, +1.0–1.3 s each;
- `Sydr_symbolic_memory_bst_yices_predicate_575`;
- `mcm_42`.

Lookahead gains these files one node, or none.

**Diagnosis.** The profile of predicate_1754 shows `query_lookahead::run` at 59% and `arena_rewriter::normalize_query` at 54%. Each of the 128 trials:
1. applies one candidate;
2. renormalizes with `normalize_query`, which sweeps the whole query cone and calls `reduce_node` on every node, ending with a sweep that changes nothing;
3. measures the result.

Almost all of that sweep is untouched, already-normal nodes.

**Fix.** New method `arena_rewriter::normalize_query_since(checkpoint, step)`:
- After an edit, only nodes in the cone of changed state can newly reduce. Rules read their whole cone: structure (`replace` retargets edges), use counts (single-use and `can_flatten` guards at any depth) and root status.
- It seeds from `query_changes(since)`, the journaled use-count changes. These cover the new nodes, the cone that lost uses, and root-slot moves.
- It closes the seeds upward over live parents and processes them children-first, using the same reduce/replace loop as `normalize_query`. It then re-seeds from the changes made by its own rewrites until none remain.
- A first version seeded only changed nodes and their direct parents. Instrumentation showed it missed rewrites two levels up: an `=` over a `concat` whose grandchild changed. That is why the closure goes all the way up.

```cpp
for (auto c : changes) if (a.contains(c)) seed(c);
for (unsigned i = 0; i < seeds.size(); ++i)
    for (auto parent : a.parents(seeds[i])) seed(parent);   // whole upward closure
```

This is only valid when the query was a fixpoint before the trial. Pipeline lookahead starts right after `drop_definitions`, so that is not guaranteed. On the first `apply`, before any edit, `query_lookahead::run` probes once: a full `normalize_query` inside a rolled-back trial. Trials go incremental only if the probe rewrites nothing; otherwise they keep the full sweep, as before. A commit replays the winner through the same incremental path, so the next round's baseline is again a fixpoint.

**Exactness.**
- A temporary check ran a full `normalize_query` after every incremental trial normalization, inside a nested trial, over all 1376 files (se_lin_la, 20 s limit). It found **0** additional rewrites. 44 runs timed out and were only partly checked.
- Across f4→f5, output node counts are identical on every file of every configuration except one. `Sydr_master_pk2bm_predicate_430` went from 2021 to 2020 nodes: the incremental queue visits nodes in a different order than the sweep, and the rules are not confluent.

**Regression.** `arena_query_lookahead_incremental`:
- 48 independent `q(extract(3,0,x_i+y_i))` assertions, lookahead depth 1;
- 1176 trials, all 48 narrowed;
- 7824 normalization visits, asserted below 20 per trial.

Forcing full sweeps (mutation) gives 315016 visits and fails the assertion.

Per-file times (Windows ARM64 vs the f4 WSL figures): predicate_1754 1.66→0.72 s, predicate_2288 1.53→0.79 s, bst_575 0.94→0.41 s, mcm_42 0.92→0.61 s, nested_589 0.85→0.45 s.

**f5 results** (plots `sea_mlir_f5_<config>_*.png`):

| config | timeouts f4 → f5 | summed time f4 → f5 | f5/f4 time geomean | arena/sea geomean |
|---|---:|---:|---:|---:|
| se | 130 → 137 | 198.7 → 204.9 s | 1.021 | 1.78 |
| se_lin | 151 → 145 | 297.1 → 295.6 s | 0.995 | 3.61 |
| se_lin_la | 151 → 146 | 383.4 → 332.2 s | **0.864** | 4.51 → **3.89** |
| se_keep | 127 → 131 | 218.3 → 219.7 s | 0.998 | 1.80 |

Only se_lin_la runs the changed code; the other rows show run-to-run variance. Parity: geomean 1.046 (`qf_bv_small_f5.csv`).

**Next.** Solve-eqs costed trials (`solve_eqs_arena::phase`) also call `normalize()` with a full sweep per trial. That sweep was the dominant cost on minigzip and the Mann trials in round 3, and the same incremental path applies there.
### Feature round 6 (2026-12-25): incremental renormalization in solve-eqs costed trials

**Targets.** In se and se_keep, the files sea beats most are trial-heavy solve-eqs instances: `Sydr_master_yices_predicate_7206` and other Sydr predicates, minigzip, and the Mann arbiters. On these files, `solve_eqs_arena::phase` runs one speculative trial per costed slot.

**Diagnosis.** Each costed trial does three things:
1. it applies the substitution choices;
2. it calls `normalize()`, which runs a full `normalize_query` sweep over the whole query;
3. it measures the cost and rolls back.

This is the same pattern round 5 fixed for lookahead. Most of the sweep revisits nodes that are already normal.

**Fix.**
- `solve_eqs_arena::normalize(checkpoint const* since = nullptr)` and `apply(..., since)` route to `arena_rewriter::normalize_query_since` when given a checkpoint.
- `phase()` uses the same lazy probe as lookahead. Before the first speculative trial, it runs a trial with a full `normalize_query` and rolls it back. Trials use the incremental path only if that probe rewrites nothing.
- Each trial takes `auto since = m_arena.mark()` before `apply`.
- The final, non-speculative apply still does a full sweep, and `verify_cost` checks that its result matches the trial's measured cost.

```cpp
if (!incremental) {                       // once per phase
    trial probe(*this);
    bool rewrote = false;
    m_rewriter.normalize_query([&] { rewrote = true; });
    incremental = !rewrote;
}
auto since = m_arena.mark();
if (!apply(choices, ordered, true, *incremental ? &since : nullptr)) continue;
```

`normalize_query_since` now closes its seed set upward with the non-allocating `a.uses(n)` iterator instead of `a.parents(n)`, which builds a vector on every call.

**Exactness.** A temporary check ran a full `normalize_query` after every incremental trial, inside a nested trial, over all 1376 files (se config, 20 s limit). It found **0** additional rewrites; 48 runs timed out and were only partly checked. Output node counts are identical between f5 and f6 on every file that completed in both runs, in all four configurations.

**Regression.** `arena_solve_eqs_incremental_trials` builds 32 copies of `3x+y=z`, `p(x)`, `p(y)` with `z` kept, giving 64 trials and 20006 normalization visits. The assertion bounds visits at 400 per trial. Forcing full sweeps (the mutation) gives 32227 visits.

Per-file time: Sydr predicate_7206 (27 trials) went from 1.77 to 0.89 s. The Mann arbiter stays at about 2.0 s, because one substitution's upward closure is nearly the whole query.

**f6 results** (plots `sea_mlir_f6_<config>_*.png`). Summed times cap each file at 2 s.

| config | timeouts f5 ? f6 | summed time f5 ? f6 | f6/f5 time geomean | arena/sea geomean |
|---|---:|---:|---:|---:|
| se | 137 ? **88** | 486.9 ? 420.9 s | 0.908 | 1.61 |
| se_lin | 145 ? 107 | 603.8 ? 562.1 s | 0.911 | 3.28 |
| se_lin_la | 146 ? 111 | 639.1 ? 607.9 s | 0.957 | 3.61 |
| se_keep | 131 ? 87 | 486.6 ? 424.7 s | 0.908 | 1.63 |

There are no node-count differences in any configuration. Parity: geomean 1.029 (`qf_bv_small_f6.csv`; f3c was 1.043).

### Feature round 7 (2026-12-25): quadratic numeral bit operations and deep hash collisions

**Targets.** In f6, these instances take arena hundreds of milliseconds or seconds and sea a few milliseconds:
- `brummayerbiere_bitrev8192`: 190 input nodes; se_lin_la timeout vs sea 0.002 s.
- `20200415-Yurichev_t2`: se_lin_la timeout vs sea 0.008 s.
- `Sydr_symbolic_memory_nested_pk2bm_predicate_449`: se_lin_la 1.18 s vs sea 0.02 s.
- `log-slicing_bvsub_18955`: 48 nodes; se_lin 1.14 s.
- `brummayerbiere_countbitsrotate128/256`: se_lin about 1 s or timeout.

**Diagnosis.**
1. **bitrev8192** (8.2 s on Windows; each of the 128 lookahead trials renormalizes). 80% of the time is in `bv_rewriter::bitwise` ? `bitwise_and`, which calls `mpn_manager::div`. Without GMP, `mpz_manager::bitwise_and/or/xor` processed 64 bits per iteration with big-number `mod`, `div` and `mul`, so each operation was quadratic in width. 8192-bit masks made each trial cost about 60 ms. `rational::get_num_bits` (from `pack_fields`, 10%) was quadratic in the same way: it divided by 2 repeatedly.
2. **Yurichev_t2** (3.8 s): 73% in `rewrite_builder::equal`, called from `bv_rewriter::collect`. The popcount sums have about 60 summands, and their depth-4/fanout-4 bounded structural hashes coincide. Instrumentation counted 958k candidate scans with buckets of up to 60 entries. Each miss ran an `equal` walk down to where the terms differ, around depth 10�16. Raising the bounded depth to 8 did not help; 16 did, so a fixed depth is brittle.
3. **pk2bm_449** has no single hotspot: lookahead normalization 21%, linear guard 18%, `query_view` construction 11%. `query_view` interned signatures in a `std::map` keyed by `pair<unsigned, vector>`.
4. **log-slicing and countbitsrotate**: 70�81% is in `bv::shared_circuit_gates`, which bit-blasts the linear-form guard: 815k guard bits (about 380k gates) at width 18955, and 229k bits for countbitsrotate128. This is the cost of the exact gate guard. Sea has no gate guard.

**Fixes.**
- `src/util/mpz.cpp`: the non-GMP `bitwise_and/or/xor` combine digit arrays directly, in linear time. Both operands are read through `sign_cell` into a buffer before `c` is written, so aliasing `c` with `a` or `b` stays safe.

```cpp
sign_cell ca(*this, a), cb(*this, b);
unsigned sa = ca.cell()->m_size, sb = cb.cell()->m_size;
unsigned sz = std::min(sa, sb);                 // and; or/xor use max
sbuffer<digit_t, 64> r(sz, 0);
for (unsigned i = 0; i < sz; ++i) {
    digit_t x = i < sa ? ca.cell()->m_digits[i] : 0;
    digit_t y = i < sb ? cb.cell()->m_digits[i] : 0;
    r[i] = x & y;
}
set_digits(c, sz, r.data());
```

- `src/util/rational.h`: `get_num_bits()` is `prev_power_of_two() + 1`, or 1 for zero. This uses the digit-level `mpz::log2`.
- `structural_index::may_equal`: a memoized whole-cone hash, computed once per node and only for colliding bucket mates. Equal terms always have equal full hashes, so this filter cannot lose a match. `collect`, `contains` and `insert` check it before running `equal`.
- `query_view` interns signatures in an `unordered_map`. Canonical ids follow insertion order, so the shape and cost are unchanged.
- The linear guard keeps its exact semantics; see "Remaining gaps" below.

**Per-file times** (Windows ARM64, same results and gate counts):

| file | before | after |
|---|---:|---:|
| bitrev8192 (se_lin_la) | 8.24 s | 0.10 s |
| Yurichev_t2 (se_lin_la) | 3.83 s | 0.32 s |
| countbitsrotate128 (se_lin) | 0.68 s | 0.71 s (guard) |
| log-slicing_bvsub_18955 (se_lin) | 0.82 s | 0.81 s (guard) |

**Regressions.**
- mpz test `tst_bitwise_wide` covers random operands from 0 to 1000 bits in every width pair, compares and/or/xor bitwise against `get_bit`, checks `get_num_bits` against the digit-count definition, and checks aliased in-place operations. Mutation (OR sized by `min`): fails at the OR bit check.
- `test_sum_deep_bucket_collisions`: 32 summands `f^12(v_i)` plus one duplicate.
  - With the fix: 1084 comparison pairs, all from canonical ordering's deep `compare`.
  - Bound: `4 * k * depth` = 1536.
  - Mutation (`may_equal` always true): 7168 pairs; fails.
- All 24 selected suites pass, including mpz, rational, tbv, mpq, mpbq, mpff, bit_vector and bits.

**f7 results** (plots `sea_mlir_f7_<config>_*.png`).
- The first f7 batch showed +16 se_lin and +11 se_lin_la timeouts, all on files near the limit.
- A Windows A/B on the four slowest new timeouts, with and without `may_equal`, gave equal or faster times with the fix.
- Rerunning both configurations (`f7b_*`) gave 105 and 108 timeouts. The table uses the reruns.

| config | timeouts f6 ? f7 | summed time f6 ? f7 | f7/f6 time geomean | arena/sea geomean |
|---|---:|---:|---:|---:|
| se | 88 ? 84 | 420.9 ? 420.4 s | 0.994 | 1.60 |
| se_lin | 107 ? 105 | 562.1 ? 558.2 s | 0.991 | 3.23 |
| se_lin_la | 111 ? 108 | 607.9 ? 598.0 s | 0.988 | 3.66 |
| se_keep | 87 ? 84 | 424.7 ? 417.5 s | 0.980 | 1.61 |

Output node counts are identical to f6 on every file that completed in both runs. Under se_lin_la, bitrev8192 and Yurichev_t2 now complete (0.08 s and 0.33 s, previously timeouts), and pk2bm_449 drops from 1.18 to 0.49 s. Parity: geomean 1.042 (`qf_bv_small_f7.csv`; noise band 1.03�1.05).

**Remaining gaps after rounds 4�7.**
- **Linear gate guard.** log-slicing and countbitsrotate spend most of their time bit-blasting the guard that compares before and after gate counts. Sea applies linear forms with no gate objective, so this is an objective difference rather than a performance bug. `arena_linear_size_guard_max_bits` trades it off: guards over budget reject the rewrite.
- **Sydr solve-eqs timeouts** (se, about 50). One substitution's upward closure is most of the query (see round 6), and the remaining time is spread across `measure`, `candidates` and `droppable`.
- **Node-count differences** under linear forms and lookahead are the gates-versus-nodes objective difference documented in round 4.

### Feature round 8 (2026-12-25): lazy proof versions on allocation

**Targets** from f7, se config (Windows timings below):
- `rubik_8moves_mti_9-Atd_00004_bmc`: arena 0.36 s vs sea 0.013 s.
- `brummayerbiere3_maxxor256`: arena 0.40 s vs sea 0.033 s.
- `gulwani-pldi08_mccarthy91`: arena 0.52 s vs sea 0.06 s.
- `fft_Sz1024_unknown`: arena 0.15 s vs sea 0.018 s.
- `calypto_problem_3`: 688 nodes vs sea's 486.

**Diagnosis.**
- **rubik.** 45% of the time is in `rewrite_arena::imp::ensure_version`, called from `mk_app` in `basic_rewriter::conditional`. `replace` marks the whole upward cone of the replaced node dirty, meaning its last proof version no longer matches its structure.
  - `allocate` then forced `ensure_version` on every child. That records a congruence version for each dirty row below the child.
  - In BMC unrollings, dirty chains are hundreds of rows deep (stack depth up to 616), and each new replacement re-dirties the chain.
  - Instrumentation found 5.5M congruence records for under 65k allocations on maxxor256, and 4.4M on rubik: about 100 re-versioned rows per allocation.
  - Proof versions exist even with proofs off. This is review item 6 (history/undo with proofs off), which was deferred.
- **mccarthy91.** Costed solve-eqs trials evaluate the accepted plan plus one candidate (`attempt = plan + i`). All 108 trials are optional and the plan grows by one per accepted slot, so trial work is quadratic in plan size.
  - Keeping the plan applied and trialing only the new candidate would change semantics. Today the plan is applied simultaneously: all solved forms are computed in the phase's start state. Applying candidates one after another can be unsound, because a candidate's plugin-specific `path` into its equation goes stale once normalization rewrites that equation.
  - Not changed this round.
- **fft and calypto.** No dominant hotspot.

**Fix (`rewrite_arena.cpp`).** `allocate` no longer forces child versions. A new row whose child is dirty is marked dirty itself. Its version is then recorded from its current children when someone reads it: `replace` already forces `from` and `to`, and `proof_version` forces its argument.

This keeps the invariant that a dirty row's ancestors are dirty, because a new row has no parents yet. Clean rows still have clean, version-matched children, as `check_query_state` verifies. `remember_import` skips its eager congruence record for a dirty row.

```cpp
// Versions are recorded lazily: a row over a child whose structure changed since its
// last version is itself dirty and is versioned when a replacement or proof_version
// reads it. Forcing the child here re-versioned long dirty chains per allocation.
bool stale = false;
for (auto child : current) stale |= state(child.index).dirty;
...
append_record(proof_record::kind::definition, id, {});
state(id.index).dirty = stale;
```

**Exactness.** The `apply` output of `arena-pipeline` is byte-identical before and after on all five targets. Output node counts are identical to f7 on every file that completed in both runs, in all four configurations.

**Regression.** `test_lazy_allocation_versions` (rewrite_arena):
- Setup: a 200-deep chain, then 50 rounds of replacing its bottom leaf and allocating `g(top)`.
- Asserted: fewer than 500 snapshots (records). The fixed code takes 150.
- After `proof_version(last)`, the test walks the recorded version chain down to the latest leaf and checks `check_invariant()`.
- Mutation: forcing child versions at allocation again gives 10150 snapshots and fails the assertion.

All 24 selected suites pass.

**Per-file times** (Windows ARM64, best of 3, se config):

| file | before | after |
|---|---:|---:|
| rubik_8moves_mti_9 | 0.343 s | 0.110 s |
| brummayerbiere3_maxxor256 | 0.343 s | 0.108 s |
| calypto_problem_3 | 0.044 s | 0.034 s |
| fft_Sz1024_unknown | 0.208 s | 0.203 s |
| mccarthy91 | 0.550 s | 0.540 s |

**f8 results.** The first se_keep run jumped to 114 timeouts (geomean 1.236) on near-limit files; a rerun (`f8b_se_keep`) gave 87, so the table uses the rerun.

| config | timeouts f7 → f8 | summed time f7 → f8 | f8/f7 time geomean | arena/sea geomean |
|---|---:|---:|---:|---:|
| se | 84 → 82 | 420.4 → 406.3 s | 0.968 | 1.58 |
| se_lin | 105 → 94 | 558.2 → 550.5 s | 0.997 | 3.24 |
| se_lin_la | 108 → 97 | 598.0 → 581.9 s | 0.972 | 3.54 |
| se_keep | 84 → 87 | 417.5 → 412.7 s | 0.979 | 1.60 |

On WSL, rubik drops from 0.36 to 0.05 s and maxxor256 from 0.40 to 0.05 s (se).

**Parity.** The first run gave geomean 1.043, with three new arena-only timeouts on Sydr files. Those files run in 0.83–1.0 s unloaded, both before and after the change. A rerun (`qf_bv_small_f8b.csv`) gave 1.042 (f3c baseline 1.043).

**Scatter plots** (f8). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f8 se time](sea_mlir_f8_se_time.png) | ![f8 se reduction](sea_mlir_f8_se_reduction.png) | ![f8 se nodes](sea_mlir_f8_se_nodes.png) |
| se_lin | ![f8 se_lin time](sea_mlir_f8_se_lin_time.png) | ![f8 se_lin reduction](sea_mlir_f8_se_lin_reduction.png) | ![f8 se_lin nodes](sea_mlir_f8_se_lin_nodes.png) |
| se_lin_la | ![f8 se_lin_la time](sea_mlir_f8_se_lin_la_time.png) | ![f8 se_lin_la reduction](sea_mlir_f8_se_lin_la_reduction.png) | ![f8 se_lin_la nodes](sea_mlir_f8_se_lin_la_nodes.png) |
| se_keep | ![f8 se_keep time](sea_mlir_f8_se_keep_time.png) | ![f8 se_keep reduction](sea_mlir_f8_se_keep_reduction.png) | ![f8 se_keep nodes](sea_mlir_f8_se_keep_nodes.png) |

### Feature round 9 (2026-12-25): sharing trials that cannot pay off

**Targets** from f8:
- `fft_Sz1024_34824` (se): arena about 10x slower than sea.
- `2019-Mann_digital-estimation-convergence-fwd_prove_ind` (se_keep): 0.2 s vs sea's 0.016 s.
- `brummayerbiere2_smulov2bw224` and `log-slicing_bvashr_0572` (se).
- The minigzip timeouts (se). These had no new root cause beyond solve-eqs trial cost, covered by the Mann fix below.

**Diagnosis.**
- **fft.** `compress_bv` runs 128 sharing trials. Each shares one candidate pair `(x, y)` across the n-ary add/mul operand lists that contain both, then calls `rewrite_session::measure` on the whole query. `measure` dominated the profile. It also built a `std::vector` key per node.
- **Mann (se_keep).** 128 costed solve-eqs trials. `solve_eqs_arena::measure`/`current_cost` take 21%, again with per-node `std::vector` signature keys.
- **Interim regression.** The first f9 run exposed a slowdown in maxxor256 and countbits:
  - maxxor256 went 0.108 → 0.49 s on Windows; countbits1024 went 0.044 → 0.58 s on WSL.
  - The first version of fix A decided whether the pair was new by calling `rewrite_builder::equal` against every binary node with the same operator, in every trial. `equal` falls back to a deep pairwise walk when shallow checks match, and in xor/add trees it reached 44% of the profile.

**Fix A (`rewrite_session.cpp`): skip measuring trials that cannot improve the cost.**

The cost is lexicographic `(bv_gates, nodes, edges)` over structurally canonical nodes. Suppose a trial rewrites exactly one operand list and the shared pair `op(x, y)` is structurally new. Then:
- it adds one node and one edge;
- it keeps the gate weight unchanged (`w + w(k-2) = w(k-1)`).

So it can never be the best candidate, and `compress_bv` skips `measure` for it.

"Structurally new" is decided once per iteration, from the canonical ids that the iteration's initial `measure` already computes. The pair can only coincide with a binary add/mul node of the pre-trial query: any node whose cone the trial changes contains the shared pair, so it is too large to equal it. That turns the per-trial scan into one hash lookup:

```cpp
node_index_map<unsigned> ids;
cost best_cost = measure(ids);
...
std::unordered_set<binary_key, binary_hash> binary;
for (auto n : nodes)
    if (m_arena.num_args(n) == 2 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
        binary.insert({m_arena.get_decl(n)->get_id(), ids.find(m_arena.find(m_arena.arg(n, 0)).index),
                       ids.find(m_arena.find(m_arena.arg(n, 1)).index)});
auto apply = [&](pair const& p, bool& fresh) {
    size_t before = m_arena.num_nodes();
    auto shared = m_builder.mk_app(p.decl, {p.x, p.y});
    fresh = m_arena.num_nodes() > before &&
        !binary.contains({p.decl->get_id(), ids.find(m_arena.find(p.x).index), ids.find(m_arena.find(p.y).index)});
    ...
};
...
unsigned changed = apply(p, fresh);
if (changed == 1 && fresh) { ++m_skipped_measures; continue; }
```

**Fix B (`rewrite_session.cpp`, `solve_eqs_arena.cpp`): flat-buffer structural keys.** Both `measure` functions now store a node's signature `[decl/kind, payload, child ids...]` as a slice of one `unsigned_vector`, hashed and compared in place. A duplicate key's slice is truncated immediately. Ids are still assigned in insertion order, so costs are unchanged.

```cpp
unsigned offset = buffer.size();
buffer.push_back(m_arena.get_decl(n)->get_id());
for (unsigned i = 0; i < m_arena.num_args(n); ++i)
    buffer.push_back(ids.find(m_arena.arg(n, i).index));
auto [it, fresh] = canonical.emplace(key{offset, buffer.size() - offset}, static_cast<unsigned>(canonical.size()));
ids.insert(n.index, it->second);
if (!fresh) { buffer.shrink(offset); return; }
```

**Exactness.** The `apply` output of `arena-pipeline` is byte-identical between the round-8 binary and the final round-9 binary on fft, smulov2bw224, log-slicing_bvashr and maxxor256. It is also identical between the interim binary and the final one on Mann (se_keep). Output node counts are identical to f8 on every file that completed in both runs, in all four configurations.

**Regressions** (`session_bv_compression` in arena_rewriter):
- *lone*: the query has a single 3-ary sum `add(a, b, c)`. All three pairs are shared by that one list only, so `num_skipped_measures() == 3` out of 3 trials and the root is unchanged.
  - Mutation: disabling the skip gives 0 skipped measures, and the assertion fails.
- *reuse*: `add(a, b)` also occurs as a separate root, so sharing `(a, b)` reuses that node. The trial must be measured, and compression must reduce the cost.
  - Mutation: treating every pair as fresh skips it; the cost stays at its initial value and the assertion fails.

All 24 selected suites pass.

**Per-file times** (Windows ARM64, best of 3):

| file | config | before | after |
|---|---|---:|---:|
| fft_Sz1024_34824 | se | 0.191 s | 0.150 s |
| Mann digital-estimation | se_keep | 0.253 s | 0.222 s |
| brummayerbiere3_maxxor256 | se | 0.108 s (f8) / 0.490 s (interim) | 0.096 s |
| smulov2bw224 | se | 0.176 s | 0.172 s |
| log-slicing_bvashr_0572 | se | 0.119 s | 0.114 s |

**f9 results** (final binary; the interim run is kept as `f9a_*.csv`). Node counts are unchanged on every file that completed in both runs. The se_lin_la timeout count moved because near-limit Sydr files flipped in both directions: 7 timeout → ok and 11 ok → timeout.

| config | timeouts f8 → f9 | summed time f8 → f9 | f9/f8 time geomean | arena/sea geomean f8 → f9 |
|---|---:|---:|---:|---:|
| se | 82 → 75 | 406.3 → 377.6 s | 0.907 | 1.58 → 1.44 |
| se_lin | 94 → 88 | 550.5 → 515.0 s | 0.946 | 3.24 → 3.11 |
| se_lin_la | 97 → 101 | 581.9 → 545.8 s | 0.911 | 3.54 → 3.33 |
| se_keep | 87 → 79 | 412.7 → 373.3 s | 0.890 | 1.60 → 1.43 |

**Parity.** `qf_bv_small_f9.csv` gives a geomean of 1.040 against legacy simplify (f3c baseline 1.043).

**Remaining gaps.**
- mccarthy91: quadratic costed solve-eqs trials. This needs a sound incremental design.
- Sydr solve-eqs timeouts.
- Linear gate-guard bit-blasting in se_lin/se_lin_la, where the arena/sea geomean is still above 3.
- The gates-vs-nodes objective difference (calypto).

**Scatter plots** (f9). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f9 se time](sea_mlir_f9_se_time.png) | ![f9 se reduction](sea_mlir_f9_se_reduction.png) | ![f9 se nodes](sea_mlir_f9_se_nodes.png) |
| se_lin | ![f9 se_lin time](sea_mlir_f9_se_lin_time.png) | ![f9 se_lin reduction](sea_mlir_f9_se_lin_reduction.png) | ![f9 se_lin nodes](sea_mlir_f9_se_lin_nodes.png) |
| se_lin_la | ![f9 se_lin_la time](sea_mlir_f9_se_lin_la_time.png) | ![f9 se_lin_la reduction](sea_mlir_f9_se_lin_la_reduction.png) | ![f9 se_lin_la nodes](sea_mlir_f9_se_lin_la_nodes.png) |
| se_keep | ![f9 se_keep time](sea_mlir_f9_se_keep_time.png) | ![f9 se_keep reduction](sea_mlir_f9_se_keep_reduction.png) | ![f9 se_keep nodes](sea_mlir_f9_se_keep_nodes.png) |

### Feature round 10 (2026-12-25): per-rewrite and per-trial scans of the whole query

**Targets** from f9:
- `Sydr_symbolic_memory_linear_hdp_predicate_2871` (se): timeout vs sea's 0.42 s.
- `mcm_172` (se): timeout vs 0.61 s.
- `float_div2.c.50` (se_lin): 1.68 s vs 0.17 s.
- `brummayerbiere_countbitsrotate256` (se_lin): timeout on a 3081-node input, vs 0.064 s.
- `galois_iffyInterleavedModMult-128` (se_lin): timeout vs 0.09 s.

**Diagnosis** (Windows ARM64 profiles):
- **countbitsrotate256 and galois.** 85–90% of the time is in `bv::shared_circuit_gates`, the before/after gate count of the linear-form guard.
  - The exclusive time is the legacy bit-blaster creating and erasing nodes (`register_node_core`, `ast_table::push_erase`).
  - countbits estimates 918k guard bits, just under the shared 1M-bit cap (`arena_linear_size_guard_max_bits`, the same default as `bv-canonical-sums`). Plain `(apply bit-blast)` of the input alone also takes 7.1 s and 2 GB.
  - The exact gate counts are the guard objective, so this is a guard-policy gap rather than an arena defect. Not changed.
- **float_div2 (se_lin).** Half of the time is the same guard bit-blast. `solve_eqs_arena::ground` takes another 10%: `candidates()` checked each assertion for free variables by walking its whole cone. Assertions share most of their DAG, so this is quadratic.
- **mcm_172.** Two whole-query scans repeated per step:
  - `normalize_query` called its `cone` walk once per rewritten node. Each call built a fresh `node_set local` whose bitmap is zeroed up to the newest (highest) row: 11% of the time, all in `vector::resize`.
  - `compress_bv`'s trial `apply` scanned the whole postorder (about 300k nodes) in each of its 128 trials, looking for operand lists that contain the pair: 14% exclusive.
- **Sydr hdp.** The time is spread over 8 solve-eqs phases: normalize 35%, apply 24%, `candidates` 22% (13% of that is the per-phase reachability index), cost 8%. Only the `ground` and `cone` parts were addressed.

**Fix 1 (`arena_rewriter.cpp`, `normalize_query`).** Outside a completion sweep, every node the walk visits is also inserted into `known`, and the walk already skips nodes in `known`. So the per-call set only repeated `known`'s pruning. The walk now uses `known` itself, and the traversal order is unchanged.

```cpp
if (!completion && known.contains(root)) return;
// Outside a completion sweep every visited node also enters known, which already
// prunes the walk: a per-call set would only repeat it, and zeroing one sized to the
// newest (highest) row made each rewrite's walk cost the arena's size.
auto& seen = completion ? swept : known;
```

**Fix 2 (`rewrite_session.cpp`, `compress_bv`).** A trial replaces only n-ary sums and products. `rewrite_arena::replace_core` redirects only the replaced node and its edges; it never merges other nodes. So no other node's representative can become such a list during a trial. The lists are collected once per iteration, in postorder, and each trial scans only them. Replacements happen in the same order, so results are identical.

```cpp
vector<node_id> lists;
for (auto n : nodes)
    if (m_arena.num_args(n) >= 3 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
        lists.push_back(n);
...
for (auto n : lists) {   // was: for (auto n : nodes)
```

**Fix 3 (`solve_eqs_arena.cpp`, `ground`).** A node outside every binder is closed (has no free variables) independently of the assertion it occurs in. `candidates()` now keeps a `node_set closed` across its assertions:
- after a successful check, `ground` adds the outermost nodes it visited to the set;
- later walks stop at nodes already in the set.

A failed walk adds nothing.

```cpp
if (closed && depth == 0) {
    if (closed->contains(n)) continue;
    outer.push_back(n);
}
...
if (closed)
    for (auto m : outer) closed->insert(m);
return true;
```

A small-set mode for `node_set` (a 16-entry list before the dense bitmaps) was also tried as a general version of fix 1. It was neutral on all repros and was reverted.

**Exactness.** The `apply` output of `arena-pipeline` is byte-identical between the round-9 and round-10 binaries on mcm_172, Sydr hdp_2871, float_div2.c.50 and the round-9 repros (fft, smulov, log-slicing, maxxor256, Mann). Output node counts are identical to f9 on every file that completed in both runs, in all four configurations.

**Regression.** `arena_equation_shared_use_scans` (arena_rewriter) uses 64 equation/predicate pairs over a shared 512-deep chain. It now also bounds the new `arena-solve-eqs-ground-visits` statistic by the existing one-walk-per-phase bound.
- With the fix: 1552 visits.
- Mutation (no `closed` set): 67136 visits, and the assertion fails.

Fixes 1 and 2 are exact refactorings of a traversal with no observable effect besides time; the existing suites cover them. All 24 selected suites pass.

**Per-file times** (Windows ARM64, best of 3; config as in the target list):

| file | before | after |
|---|---:|---:|
| mcm_172 (se) | 1.94 s | 1.40 s |
| Sydr linear_hdp_2871 (se) | 1.72 s | 1.54 s |
| float_div2.c.50 (se_lin) | 1.24 s | 1.07 s |
| countbitsrotate256 (se_lin) | 7.27 s | unchanged (guard bit-blast) |
| galois_iffyInterleavedModMult-128 (se_lin) | 2.83 s | unchanged (guard bit-blast, rejected) |

On WSL, mcm_172 and hdp_2871 now finish under the limit in se (1.44 s and 1.38 s); float_div2.c.50 drops from 0.38 to 0.19 s in se and from 1.68 to 1.23 s in se_lin.

**f10 results.** The first se_lin_la and se_keep runs were noisy: se_keep had 152 timeouts and a geomean of 1.32. Reruns (`f10b_*`) gave 86 and 67, and the table uses them.

| config | timeouts f9 → f10 | summed time f9 → f10 | f10/f9 time geomean | arena/sea geomean f9 → f10 |
|---|---:|---:|---:|---:|
| se | 75 → 68 | 377.6 → 349.3 s | 0.905 | 1.44 → 1.28 |
| se_lin | 88 → 84 | 515.0 → 484.5 s | 0.919 | 3.11 → 2.88 |
| se_lin_la | 101 → 86 | 545.8 → 524.6 s | 1.008 | 3.33 → 3.24 |
| se_keep | 79 → 67 | 373.3 → 349.8 s | 0.945 | 1.43 → 1.30 |

**Parity.** `qf_bv_small_f10.csv` gives a geomean of 1.045 against legacy simplify (f3c baseline 1.043; noise band 1.03–1.05).

**Remaining gaps.**
- The linear-guard bit-blast on circuits just under the bit cap (countbits, galois). This is a policy question: the cap is shared with `bv-canonical-sums`.
- The per-phase solve-eqs work on Sydr (normalize, apply, the occurrence index).
- mccarthy91's quadratic costed trials.

**Scatter plots** (f10; the se_lin_la and se_keep plots use the f10b reruns). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f10 se time](sea_mlir_f10_se_time.png) | ![f10 se reduction](sea_mlir_f10_se_reduction.png) | ![f10 se nodes](sea_mlir_f10_se_nodes.png) |
| se_lin | ![f10 se_lin time](sea_mlir_f10_se_lin_time.png) | ![f10 se_lin reduction](sea_mlir_f10_se_lin_reduction.png) | ![f10 se_lin nodes](sea_mlir_f10_se_lin_nodes.png) |
| se_lin_la | ![f10 se_lin_la time](sea_mlir_f10_se_lin_la_time.png) | ![f10 se_lin_la reduction](sea_mlir_f10_se_lin_la_reduction.png) | ![f10 se_lin_la nodes](sea_mlir_f10_se_lin_la_nodes.png) |
| se_keep | ![f10 se_keep time](sea_mlir_f10_se_keep_time.png) | ![f10 se_keep reduction](sea_mlir_f10_se_keep_reduction.png) | ![f10 se_keep nodes](sea_mlir_f10_se_keep_nodes.png) |

### Feature round 11 (2026-12-25): remaining gaps are guard cost and trial design; schedule stopped

**Targets** from f10:
- `Sydr_symbolic_memory_linear_hdp_predicate_3051` (se): timeout vs sea's 0.51 s.
- `brummayerbiere2_smulov2bw512` (se): 0.58 s vs 0.145 s.
- `Sydr_symbolic_memory_linear_faad_predicate_1215` (se_lin): timeout vs 0.17 s.
- `2019-Wolf-fmbench_2018E_VexRiscv-regch0-20-unrolled-nomem` (se_lin): timeout vs 0.51 s.
- `log-slicing_bvashr_0388` (se), representing the 61 log-slicing files over 3x.

Also examined: the sage family, whose arena se_lin time is 10.4x its se time (geomean over 66 files) for identical output.

**Diagnosis** (Windows ARM64 profiles and counters):
- **se_lin overhead (sage, faad, float, mcm, countbits, galois).** The linear-form guard bit-blasts the before and after circuits with the legacy bit-blaster (`bv::shared_circuit_gates`) and keeps the rewrite only if the gate count drops.
  - In sage_app1_bench_847, the guard blasts 88k + 97k gates, rejects the rewrite, and takes 0.33 of 0.37 s. The output is identical to se.
  - faad_1215 needs 928k guard bits, just under the 1M cap.
  - The profile time is the bit-blaster itself: `rewriter_tpl` 68%, wire-map lookups 13%, teardown 9%.
  - The exact gate counts are the guard's objective, so speeding them up without changing results would mean changing the legacy bit-blaster or the guard policy (cap, or a cheaper estimate). Both are out of scope for exact tuning.
- **smulov2bw512 and log-slicing.** These are dominated by solve-eqs costed trials: 128 and 107 trials.
  - Each trial re-applies `plan + i` from the phase start, re-dirties the query's upward cones (`invalidate_ancestors`, 26% in smulov), renormalizes and remeasures. Rollback then undoes it.
  - The cost reads proof versions, so the dirty marks are required.
  - This is the quadratic trial design already noted for mccarthy91. Applying candidates incrementally on top of the plan can leave plugin paths stale and changes normalization order, so it is not an exact change.
- **VexRiscv.** Counters show quadratic per-proposal cone walks:
  - `occurs` makes 6090 calls with 6.4M visits;
  - `order` makes 3.0M visits and 1.27M term-variable comparisons.
  - Only 3399 distinct (variable, leaf) pairs occur, mostly repeated across phases, where the arena has changed and no cache is valid.
- **Sydr hdp_3051.** As in round 10, the time is spread across 9 phases of normalize, apply and candidates.

**Attempts, all exact (byte-identical `apply` output), measured and reverted** (Windows ARM64, best of 3):

| change | effect |
|---|---|
| `resolve_wires`: one wire-map lookup per argument instead of three | sage 0.352 → 0.366 s (noise) |
| `order`: compare visited nodes only with term variables in their structural-hash bucket | VexRiscv 1.14 → 1.16 s (noise) |
| `occurs`: check `seen` before `equal`, push only unseen children | VexRiscv 1.17 → 1.13 s, Sydr 2.02 → 2.00 s (within noise) |
| `node_set`: 16-entry list before the dense bitmaps (from round 10) | neutral |

**No code change this round.** The arena binary is the round-10 binary, so the f11 plots below come from the f10/f10b measurements. Parity is unchanged at 1.045 (`qf_bv_small_f10.csv`).

**Why the schedule stops here.** The remaining gaps against sea-mlir fall into three groups:
1. **Guard cost.** se_lin and se_lin_la spend most of their extra time proving, by exact bit-blasting, that a linear rewrite does not increase gates. Closing this needs a policy decision: a lower `arena_linear_size_guard_max_bits`, a cheaper gate estimate, or skipping the guard when the linear form does not reduce word-level cost. Any of these changes which rewrites are accepted.
2. **Costed solve-eqs trial design.** Trials are quadratic (mccarthy91, smulov, log-slicing). An incremental design must apply candidates against the plan's current state while keeping plugin candidate paths valid. That is a soundness-sensitive redesign, not a tuning fix.
3. **Per-proposal cone walks** in `occurs`/`order` and per-phase rebuilds on huge Sydr instances. Avoiding them needs a persistent reachability structure that stays valid across replacements.

Each needs a design or policy decision rather than an exact tuning change, so per the schedule's stopping rule the schedule ends after round 11.

**Scatter plots** (f11 = f10 binary and measurements; the se_lin_la and se_keep plots use the f10b reruns). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f11 se time](sea_mlir_f11_se_time.png) | ![f11 se reduction](sea_mlir_f11_se_reduction.png) | ![f11 se nodes](sea_mlir_f11_se_nodes.png) |
| se_lin | ![f11 se_lin time](sea_mlir_f11_se_lin_time.png) | ![f11 se_lin reduction](sea_mlir_f11_se_lin_reduction.png) | ![f11 se_lin nodes](sea_mlir_f11_se_lin_nodes.png) |
| se_lin_la | ![f11 se_lin_la time](sea_mlir_f11_se_lin_la_time.png) | ![f11 se_lin_la reduction](sea_mlir_f11_se_lin_la_reduction.png) | ![f11 se_lin_la nodes](sea_mlir_f11_se_lin_la_nodes.png) |
| se_keep | ![f11 se_keep time](sea_mlir_f11_se_keep_time.png) | ![f11 se_keep reduction](sea_mlir_f11_se_keep_reduction.png) | ![f11 se_keep nodes](sea_mlir_f11_se_keep_nodes.png) |

### Feature round 12 (2026-12-25): the linear guard rebuilt a rewriter per bvneg

**Target.** se_lin spends its extra time in the linear-form guard. The guard bit-blasts the before and after circuits (`bv::shared_circuit_gates`) and keeps a linear rewrite only if the gate count drops. On float_div3.c.40 the guard takes 50% of the time, and 29% of the total is `th_rewriter::operator()` *inside* the bit-blaster.

**Cause.** `blaster_rewriter_cfg::reduce_app` has no case for `OP_BNEG`. Unsupported operators fall into the default branch, which builds a fresh `th_rewriter` for every occurrence and rewrites `f(blasted args)`:

```cpp
// bit_blaster_rewriter.cpp, default branch (before)
expr_ref r(m().mk_app(f, num, args), m());
result = r;
th_rewriter rw(m());   // empty cache on every bvneg
rw(result);            // re-traverses the whole blasted argument circuits
```

The arguments are already blasted Boolean circuits, so each bvneg re-traverses everything below it with an empty cache. That is quadratic in a chain of negations.

**Fix.** A private parameter `blast_reuse_fallback` (off by default, so the legacy bit-blast tactic is unchanged) keeps one `th_rewriter` per bit-blaster. The guard's `shared_circuit_gates` turns it on:

```cpp
if (m_reuse_fallback) {
    if (!m_fallback) m_fallback = alloc(th_rewriter, m());
    (*m_fallback)(result);      // the cache spans all fallback calls
}
```

**Exactness.** Rewriting is per-subterm deterministic, but a reused cache keeps transient nodes alive. A fresh rewriter frees them and their ids are recycled. So the two can differ in id-dependent argument order of commutative nodes: the regression found `(or k!17 k!16)` vs `(or k!16 k!17)`. The circuits are equivalent, and in practice the guard decisions did not change:
- 37 of 40 random QF_BV_small files under se_lin give byte-identical `apply` output and gate statistics. The other three are timeouts or nondeterministic: they differ between two runs of the *old* binary too.
- In the WSL runs below, output node counts are identical to f10 on every file that finished in both runs, in all four configurations.

**Regression.** `blast_reused_fallback` (arena_rewriter) blasts a chain of nested `bvneg`/`bvadd` over named input bits, with and without reuse. It checks that the reused result is pure Boolean and SMT-equivalent to the fresh one. Mutation (skip the reused rewrite): the test fails. All 24 selected suites pass.

**Per-file times** (Windows ARM64, se_lin repro, best of 2):

| file | before | after |
|---|---:|---:|
| float_div3.c.40 | 0.83 s | 0.45 s |
| float_div2.c.50 | 1.07 s | 0.65 s |
| sage_app1_bench_847 (rejected guard) | 0.41 s | 0.36 s |
| countbitsrotate256 | 7.47 s | 7.71 s (noise; no bvneg) |

**f12 results.** The first f12 run overlapped my own builds and is discarded. The quiet reruns (`f12b_*`) are in the table.

| config | timeouts f10 → f12 | summed time f10 → f12 | f12/f10 time geomean | arena/sea geomean f10 → f12 |
|---|---:|---:|---:|---:|
| se | 68 → 67 | 349.3 → 345.0 s | 0.979 | 1.28 → 1.28 |
| se_lin | 84 → 81 | 484.5 → 477.1 s | 1.028 | 2.88 → 2.85 |
| se_lin_la | 86 → 86 | 524.6 → 508.2 s | 0.963 | 3.24 → 3.16 |
| se_keep | 67 → 74 | 349.8 → 351.7 s | 1.141 | 1.30 → 1.41 |

se_keep never runs the guard (no `arena_linear`), so its difference is noise. A further rerun (`f12c_se_keep`) on the shared host gave 148 timeouts with identical node counts, confirming the variance.

**Parity.** `qf_bv_small_f12.csv` gives a geomean of 1.047 against legacy simplify (noise band 1.03–1.05).

**In progress (round 13, not yet measured on the corpus).** Costed solve-eqs trials are now *stacked*, via `arena_solve_eqs_stack_trials`, default on. The accepted plan stays applied, and each further candidate is costed alone on top of it, instead of replaying `plan + i` from the phase start for every trial. A candidate whose equation or variable the plan already rewrote is deferred to the next phase, where it is recomputed. This keeps plugin paths valid and stays sound. The final plan is still replayed at once from the phase start.
- Regression in `arena_equation_planning`: twelve independent penalized equations. Stacked trials apply at most 2n speculative substitutions; the replay design needs more than three times that.
- Mutation (`stacking = false`): the test fails.

**Strategy change after this round.** The next rounds focus on se_lin. Outliers where sea-mlir wins under se_lin drive a differential analysis of the code paths in sea-mlir and z3. Code differences are summarized here before any updates.

**Scatter plots** (f12b; se_keep uses f12b). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f12 se time](sea_mlir_f12_se_time.png) | ![f12 se reduction](sea_mlir_f12_se_reduction.png) | ![f12 se nodes](sea_mlir_f12_se_nodes.png) |
| se_lin | ![f12 se_lin time](sea_mlir_f12_se_lin_time.png) | ![f12 se_lin reduction](sea_mlir_f12_se_lin_reduction.png) | ![f12 se_lin nodes](sea_mlir_f12_se_lin_nodes.png) |
| se_lin_la | ![f12 se_lin_la time](sea_mlir_f12_se_lin_la_time.png) | ![f12 se_lin_la reduction](sea_mlir_f12_se_lin_la_reduction.png) | ![f12 se_lin_la nodes](sea_mlir_f12_se_lin_la_nodes.png) |
| se_keep | ![f12 se_keep time](sea_mlir_f12_se_keep_time.png) | ![f12 se_keep reduction](sea_mlir_f12_se_keep_reduction.png) | ![f12 se_keep nodes](sea_mlir_f12_se_keep_nodes.png) |

### se_lin differential analysis (2026-12-25): how sea-mlir and z3 gate linear forms

**Why se_lin.** In f12b, se_lin is 2.85x slower than sea-mlir (geomean). se on the same corpus is 1.28x. The table lists the largest outliers (f12b, WSL, 2 s limit).

| file | z3 se_lin | z3 se | sea se_lin | z3 / sea nodes |
|---|---:|---:|---:|---:|
| log-slicing_bvsub_19952 (17 siblings, ratio 30–234x) | 1.58 s | 0.04 s | 0.002 s | 33 / 34 |
| countbitsrotate256 | timeout | — | 0.036 s | — / 2567 |
| countbitsrotate128 | 1.13 s | 0.055 s | 0.021 s | 1152 / 1287 |
| maxxor128 / maxor128 | 0.58 / 0.67 s | 0.07 s | 0.014 / 0.018 s | 2582 / 4004, 3848 / 5397 |
| sage family (66 files, geomean 6.3x) | ~0.39 s | ~0.03 s | ~0.07 s | 1912 / 2262 (bench_37) |
| fft_Sz1024 | 0.20 s | 0.08 s | 0.02 s | 8087 / 8134 |

In every case the difference between z3's se and se_lin is the linear guard. Statistics (Windows ARM64):
- bvsub_19952: 858k guard bits, 399k → 359k gates, accepted. 0.97 s against 0.04 s for se.
- countbitsrotate128: 230k bits, 153k → 122k gates, accepted.
- maxxor128: 528k bits, accepted.
- sage_847: 58k bits, 88k → 97k gates, rejected, so the output is identical to se.

mcm_182/183 time out in se as well; they are not a linear-guard gap.

**z3's path** (`linear_bv::run`, `src/ast/arena/linear_bv.cpp`):
1. The planner computes canonical forms for *all* linear sums and equalities in the query, giving one replacement map.
2. The guard copies the whole query twice (before and after) into a private `ast_manager`. Non-cheap operators are cut to fresh constants.
3. It bit-blasts both copies with the legacy `bit_blaster_rewriter`, runs `maximize_bv_sharing`, and counts AND gates (`bv::shared_circuit_gates`).
4. The cost is proportional to the *sum of bit widths* of the whole query, capped at 1M bits. A 48-node query over 19952-bit vectors costs almost a million blasted bits.
5. The decision is all-or-nothing: either every rewrite in the plan is published, or none is.

**sea-mlir's path** (`linEqPhase`, `lib/Expr/ArenaLinEq.cpp`, ~650 lines):
1. **Sites.** Each live equation `l = r` with a linear side (`bvadd`, `bvsub`, `bvneg`, multiplication by a numeral) becomes a difference form `D = c`. Sites with more than 64 bases are skipped. Standalone sums are not rewritten.
2. **Three forms per site.** Each site offers:
   - the equation as it is,
   - `P - N = c` (diff),
   - `P + c' = N` (balanced, the default).
   Terms are chained left-associatively and ordered by how many sites they occur in. Bases shared by a family of equations therefore form common, hash-consed prefixes.
3. **Analytic AIG estimate, not bit-blasting.** `aig(n)` prices each node in AND gates per bit of *effective width* `ew(n)`, the bits that are not constant. For example, a sum of zero-extended leaves has the max leaf width plus `ceil(log2 terms)`. The per-bit prices:

   | operation | AND gates |
   |---|---|
   | `=` of two terms | 4 per bit |
   | `=` against a numeral | 1 per bit |
   | adder | 7 per bit per extra term |
   | adder with a constant operand | 4 per bit |
   | `bvsub` | 10 per bit |
   | `bvmul` by a numeral | (popcount − 1) adders over `w − tz` bits |
   | `bvxor` | 3 per bit |
   | `bvand` / `bvor` | 1 per bit |
   | `ite`, `bvneg` | 3 per bit |
   | extract, concat, `bvnot` | free |

   This takes O(1) per node, independent of width.
4. **Incremental reference counting.** Sites are switches over the DAG. Flipping a switch runs `inc` on the new form's cone and `dec` on the old one. Only nodes whose reference count crosses zero change the total, so nodes that exist and stay are free and every probe touches only the cone that changes.
5. **Per-site greedy choice.** `Gate::Site` starts with no site rewritten and keeps each site's best form. `Gate::Global` starts with all sites rewritten and runs up to 8 passes of best-response to a fixpoint. The cheaper of the two is kept, so good sites are kept even when others are bad.
6. **Commit** is one speculation with the chosen replacements.

**Code differences behind the gap.**

| aspect | z3 | sea-mlir | effect |
|---|---|---|---|
| guard metric | exact gates of a legacy bit-blast + sharing pass | per-node AIG estimate over effective width | z3 is O(Σ widths), sea is O(nodes); explains bvsub (19952-bit), maxxor and countbits |
| granularity | one plan, all-or-nothing | per site, three forms, greedy + global | z3 rejects whole plans (sage); sea keeps profitable sites |
| incremental work | rebuilds and blasts both whole queries | reference-counted cone deltas per switch | z3 pays full cost even when one site changes |
| sums | rewrites standalone sums too (127–256 on countbits/maxxor) | equations only | z3 produces fewer nodes on maxxor/countbits |
| term order | canonical (structural) | by site frequency, for shared prefixes | sea shares more chain prefixes across equation families |
| translation | copies the query into a private manager | in-arena speculation | extra copy in z3 (a smaller cost) |

**Output quality.** z3's exact guard pays off in node counts:
- sage: z3 rejects and keeps the se output (1912 nodes), while sea's estimate accepts and gives 2262.
- maxxor128: 2582 vs 4004.

So the obvious fix, replacing the blast with an estimate, trades exactness for speed. The policy question is recorded before any code change.

### Feature round 13 (2026-12-25): se_lin round 1, sea-style gate estimate (policy A)

**Policy.** After the differential analysis above, the user chose policy A: replace the exact bit-blast guard with a sea-style analytic estimate, accepting changed decisions.

**Change 1: estimate gate** (`linear_bv.cpp`, `gate_estimate`). The default guard no longer copies the query into a private manager or bit-blasts it. It prices every node reachable from the roots, before and after the plan, with sea-mlir's per-bit AND-gate model over *effective width*:

```cpp
case OP_BADD: return (7 * (k - 1 - numeral) + (numeral ? 4 : 0)) * effective(n);
case OP_BSUB: return 10 * uint64_t(significant(n));      // max operand ew + 1
case OP_EQ:   return 4 * max(1, min(w, max(significant(l), significant(r))));  // 1 per bit vs a numeral
case OP_BMUL: /* by a numeral: */ return (popcount(k) - 1) * 7 * (w - tz(k));
case OP_EXTRACT: case OP_CONCAT: case OP_ZERO_EXT: case OP_BNOT: return 0;
```

`effective()` follows sea: numerals count their bit length, `zero_extend` its argument, sums their widest operand plus `ceil(log2 k)`, and `bvand` its narrowest operand.
- Cost is O(nodes), independent of widths, and the plan is accepted iff the estimate strictly drops.
- The exact guard remains available as `arena_linear_exact_guard=true`.
- The planner is unchanged (still all-or-nothing).

**Change 2: stacked costed solve-eqs trials** (implemented in round 12's tail, `arena_solve_eqs_stack_trials`, default on). Each trial costs one candidate on top of the accepted plan, not `plan + i` from the phase start. Candidates whose equation or variable the plan rewrote wait for the next phase.

**Per-file** (Windows ARM64, se_lin, exact → estimate):

| file | exact guard | estimate | decision |
|---|---:|---:|---|
| log-slicing_bvsub_19952 | 0.98 s (858k blasted bits) | 0.23 s | accepted / accepted |
| sage_app1_bench_847 | 0.33 s | 0.11 s | rejected / rejected |
| countbitsrotate128 | 0.74 s | 0.06 s | accepted / accepted |
| maxxor128 | 0.50 s | 0.08 s | accepted / rejected (estimate unchanged) |

**Regressions.**
- `arena_linear_forms` pins `arena_linear_exact_guard=true` for its existing exact-guard cases (bit cap, guard limits, huge outputs).
- A new block checks that the default estimate decides a 20000-bit plan without blasting (`bits == 0`, gates drop) and still rejects a plan that does not pay off. Mutation (always take the exact path): the test fails.
- `arena_equation_planning` checks stacked trials (round 12 note).
- All 24 suites pass.

**f13 results** (WSL, 2 s limit; se_keep from the quiet rerun `f13b_se_keep`; the first se_keep run gave 152 timeouts with identical nodes, shared-host noise; memory sampling showed no swapping):

| config | timeouts f12 → f13 | summed time f12 → f13 | f13/f12 time geomean | arena/sea geomean f12 → f13 |
|---|---:|---:|---:|---:|
| se | 67 → 72 | 345.0 → 346.5 s | 1.019 | 1.28 → 1.28 |
| se_lin | 81 → 68 | 477.1 → 352.6 s | **0.520** | **2.85 → 1.49** |
| se_lin_la | 86 → 69 | 508.2 → 391.1 s | **0.656** | **3.16 → 1.97** |
| se_keep | 74 → 74 | 351.7 → 348.1 s | 0.838 | 1.41 → 1.28 |

**Output changes (se_lin).** 35 files differ (24 smaller, 11 larger, summed +7780 nodes):
- **Smaller.** Sydr pk2bm/master shrink by 240–340 nodes each; for example master_1095 goes 2813 → 2477 (sea 5386).
- **Larger.** Four Sydr faad files grow by 1.9k–3.4k nodes (faad_1677: 15118 → 18479; sea 24457). The estimate accepts plans that the exact blast rejected or capped. icbrteqcheck grows 251 → 287.
- **Mixed.** maxxor128 is now rejected.

These are the next tuning targets.

**Parity.** `qf_bv_small_f13.csv` gives a geomean of 1.029 against legacy simplify.

**Scatter plots** (f13; se_keep uses f13b). Columns: time, relative size `nodes_out / nodes_in` (below 1 reduced, above 1 expanded), and total nodes after simplification.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f13 se time](sea_mlir_f13_se_time.png) | ![f13 se reduction](sea_mlir_f13_se_reduction.png) | ![f13 se nodes](sea_mlir_f13_se_nodes.png) |
| se_lin | ![f13 se_lin time](sea_mlir_f13_se_lin_time.png) | ![f13 se_lin reduction](sea_mlir_f13_se_lin_reduction.png) | ![f13 se_lin nodes](sea_mlir_f13_se_lin_nodes.png) |
| se_lin_la | ![f13 se_lin_la time](sea_mlir_f13_se_lin_la_time.png) | ![f13 se_lin_la reduction](sea_mlir_f13_se_lin_la_reduction.png) | ![f13 se_lin_la nodes](sea_mlir_f13_se_lin_la_nodes.png) |
| se_keep | ![f13 se_keep time](sea_mlir_f13_se_keep_time.png) | ![f13 se_keep reduction](sea_mlir_f13_se_keep_reduction.png) | ![f13 se_keep nodes](sea_mlir_f13_se_keep_nodes.png) |

### Feature round 14 (2026-12-25): se_lin round 2, wide linear forms filled the power-of-two cache

**Diagnosis.** After round 13 the se_lin outliers were still the wide log-slicing files. A profile of `log-slicing_bvsub_19952` showed most time in `rational::power_of_two`, not in the gate estimate. `bv_linear_form.h` normalized every coefficient with `mod(k, rational::power_of_two(w))`. `power_of_two` fills a process-wide cache with every power up to `2^w`, which is quadratic in the width (≈ 20000 big integers of up to 20000 bits each).

**Change** (`bv_linear_form.h`, and `gate_estimate::mul_by_numeral` in `linear_bv.cpp`):

```cpp
// before
k = mod(k, rational::power_of_two(w));
bool negative(rational const& k, unsigned w) { return k > rational::power_of_two(w - 1); }
// after
k = mod2k(k, w);                       // truncates to the low w bits, no cache
bool negative(rational const& k, unsigned w) {
    unsigned bits = k.get_num_bits();  // k is already normalized to [0, 2^w)
    return bits != w ? bits > w : !k.is_power_of_two();
}
```

`negative()` asks whether `k > 2^(w-1)`. A normalized `k` with fewer than `w` bits is below `2^(w-1)`; with exactly `w` bits it is above, except for `2^(w-1)` itself.

**Per-file** (Windows ARM64, se_lin, best of 5):

| file | round 13 | round 14 |
|---|---:|---:|
| log-slicing_bvsub_19952 | 0.040 s | 0.026 s |
| log-slicing_shift1add | 0.052 s | 0.025 s |
| log-slicing_bvult | 0.071 s | 0.053 s |

**Regression.** `test_wide_linear_avoids_power_cache` runs `arena::linear_bv::run` directly on a 60000-bit query (`x + y = y + z`, `z = x + x`). It requires the plan to be accepted and the process to stay under 32 MB. It runs right after `test_wide_bitwise_avoids_power_cache`, before any other test can warm the process-wide cache. Mutation (restore the old header): the memory check fails. All 24 suites pass.

**f14 results** (WSL, 2 s limit; nodes are identical to f13 in every config):

| config | timeouts f13 → f14 | summed time f13 → f14 | f14/f13 time geomean | arena/sea geomean f13 → f14 |
|---|---:|---:|---:|---:|
| se | 72 → 68 | 346.5 → 341.5 s | 0.995 | 1.28 → 1.275 |
| se_lin | 68 → 73 | 352.6 → 355.6 s | **0.831** | **1.49 → 1.265** |
| se_lin_la | 69 → 68 | 391.1 → 396.7 s | 0.950 | 1.97 → 1.833 |
| se_keep | 74 → 100 | 348.1 → 440.9 s | (1.453, noise) | 1.28 → (1.583) |

- se_lin is now about as fast as se: the linear phase no longer costs a significant amount.
- The timeout changes are in the Sydr master/predicate family, which sits at the 2 s limit and flips in both directions between runs.
- se_keep was noisy again: the first f14 run gave 148 timeouts and the rerun f14b gave 100, both with nodes identical to f13. This round's change cannot affect se_keep, which does not run the linear phase. Memory sampling showed no swapping; the cause is load from other users on the shared host.

**Parity.** `qf_bv_small_f14.csv` gives a geomean of 1.042 against legacy simplify.

**Scatter plots** (f14; se_keep uses f14b).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f14 se time](sea_mlir_f14_se_time.png) | ![f14 se reduction](sea_mlir_f14_se_reduction.png) | ![f14 se nodes](sea_mlir_f14_se_nodes.png) |
| se_lin | ![f14 se_lin time](sea_mlir_f14_se_lin_time.png) | ![f14 se_lin reduction](sea_mlir_f14_se_lin_reduction.png) | ![f14 se_lin nodes](sea_mlir_f14_se_lin_nodes.png) |
| se_lin_la | ![f14 se_lin_la time](sea_mlir_f14_se_lin_la_time.png) | ![f14 se_lin_la reduction](sea_mlir_f14_se_lin_la_reduction.png) | ![f14 se_lin_la nodes](sea_mlir_f14_se_lin_la_nodes.png) |
| se_keep | ![f14 se_keep time](sea_mlir_f14_se_keep_time.png) | ![f14 se_keep reduction](sea_mlir_f14_se_keep_reduction.png) | ![f14 se_keep nodes](sea_mlir_f14_se_keep_nodes.png) |

### Feature round 15 (2026-12-25): se_lin round 3, per-root linear selection (sea-style switches)

**Idea from sea-mlir.** sea's `linEqPhase` does not accept or reject a whole linear plan. Each rewrite site is a switch between its current and its canonical form, priced by reference counts over the shared DAG. A greedy site pass and a global best-response pass choose which switches to turn on. z3's round-13 estimate still accepted the plan all-or-nothing, so one unprofitable root (as in sage) blocked every profitable one.

**Change** (`linear_bv.cpp`, estimate path only; `arena_linear_exact_guard=true` keeps the old all-or-nothing blast):
- Each changed root is a switch `{from = current root, to = plan.replacement, uses}`.
- `refs` counts references per node (`node_vector<unsigned>`, a dense per-kind vector added to `node_set.h`: `node_id::index` carries kind bits, so a vector indexed by the raw index overflowed). `total` is the summed `gate_estimate::price` of all referenced nodes.
- `inc`/`dec` only visit the cones whose counts cross zero.
- Selection: best response from all-on (≤ 8 passes), then greedy from none; the cheaper configuration wins (ties go to greedy).
- Only chosen roots are published (`publish` set). New stats: `arena-pipeline.linear-roots-kept` and `linear-roots-gated`.

**Bounded trials.** The first version cost 25% extra on Sydr faad_1677. Instrumenting `inc`/`dec` showed 2.6M nodes entering and leaving the counts on a 14k-node DAG, from two separate effects:
- The greedy pass rejected late roots whose canonical cones (~2000 nodes each) are only profitable once shared with the others. Each rejection built and freed the whole cone.
- The best-response pass, after the reorder: each flip-off trial re-referenced a root's whole original cone. Those cones form a chain, so the work is quadratic.

The fix prices a trial from the released side first; that is the exact saving. It then walks the acquired side and stops as soon as the total reaches the starting cost. Prices are nonnegative, so a stopped walk can never pay off. A trail undoes the partial walk:

```cpp
auto flip = [&](unsigned i) {
    auto& s = switches[i];
    node_id release = s.on ? s.to : s.from, acquire = s.on ? s.from : s.to;
    auto cost = total;
    for (unsigned k = 0; k < s.uses; ++k) dec(release);
    trail.reset();
    for (unsigned k = 0; k < s.uses && total < cost; ++k) {
        work.reset(); work.push_back(acquire);
        while (!work.empty() && total < cost) {
            auto n = work.back(); work.pop_back();
            trail.push_back(n);
            if (refs[n]++) continue;
            total += int64_t(estimate.price(n));
            for (auto a : b.args_view(n)) work.push_back(a);
        }
    }
    if (total < cost) { s.on = !s.on; return; }
    for (unsigned j = trail.size(); j-- > 0; )          // undo the partial walk
        if (!--refs[trail[j]]) total -= int64_t(estimate.price(trail[j]));
    for (unsigned k = 0; k < s.uses; ++k) inc(release);
};
```

faad_1677 (Windows ARM64, best of 5): round 14 0.82 s; first per-root version 1.01 s; bounded trials 0.82 s. Its best-response pass dropped from 85 ms to near zero.

A shortcut that skipped greedy whenever best response kept all switches on was measured and dropped. On sage, all-on is a single-flip local optimum, yet greedy from none finds a cheaper partial choice (1873 instead of 2202 nodes).

**Regression.** `arena_linear_forms` runs `linear_bv::run` on two roots: `a+b = b+c` (canonical form pays) and `(a+b)-(c+d)` (does not). It checks `roots_kept == 1`, `roots_gated == 1`, that the second root is untouched, and that the first is equivalent; then rolls back. Mutation (all-or-nothing: publish every switch when the total drops): fails at `roots_kept == 1 && roots_gated == 1`. All 24 suites pass.

**f15 results** (WSL, 2 s limit). The first f15 run was noisy: se_keep, which this round cannot affect, went from 100 to 164 timeouts. se_lin, se_lin_la and se_keep were rerun quietly as f15b. Rechecking the ten largest se_lin slowdowns from the noisy run against the round-14 binary showed equal times.

| config | timeouts f14 → f15 | summed time f14 → f15 | f15/f14 time geomean | arena/sea geomean |
|---|---:|---:|---:|---:|
| se | 68 → 69 | 341.5 → 347.6 s | 0.999 | 1.314 |
| se_lin (f15b) | 73 → 68 | 355.6 → 347.5 s | 1.002 | 1.288 |
| se_lin_la (f15b) | 68 → 69 | 396.7 → 381.3 s | 0.829 | 1.671 |
| se_keep (f15b vs f14b) | 100 → 77 | 440.9 → 415.6 s | 0.993 | 1.560 |

**Output changes.** se_lin: 171 files differ, 159 smaller and 12 larger, net **−62,961 nodes**. se_lin_la: 173 files differ, net −65,323.
- float_div2.c.50: 17832 → 15524 (sea 15522); c.40: 14262 → 12434 (sea 12431); c.30: 10692 → 9344 (sea 9344). The plan had been rejected whole; now its profitable roots are kept.
- Sydr master_11095: 18210 → 16995 (sea 42452). sage_37: 1912 → 1873; sage_847: 1847 → 1825.
- Largest growth: Sydr linear pk2bm_446, 2042 → 2286 (sea 2554). The estimate prefers a canonical form there that has more nodes but fewer estimated gates.

**Parity.** `qf_bv_small_f15.csv` gives a geomean of 1.032 against legacy simplify.

**Scatter plots** (f15 for se; f15b for the others).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f15 se time](sea_mlir_f15_se_time.png) | ![f15 se reduction](sea_mlir_f15_se_reduction.png) | ![f15 se nodes](sea_mlir_f15_se_nodes.png) |
| se_lin | ![f15 se_lin time](sea_mlir_f15_se_lin_time.png) | ![f15 se_lin reduction](sea_mlir_f15_se_lin_reduction.png) | ![f15 se_lin nodes](sea_mlir_f15_se_lin_nodes.png) |
| se_lin_la | ![f15 se_lin_la time](sea_mlir_f15_se_lin_la_time.png) | ![f15 se_lin_la reduction](sea_mlir_f15_se_lin_la_reduction.png) | ![f15 se_lin_la nodes](sea_mlir_f15_se_lin_la_nodes.png) |
| se_keep | ![f15 se_keep time](sea_mlir_f15_se_keep_time.png) | ![f15 se_keep reduction](sea_mlir_f15_se_keep_reduction.png) | ![f15 se_keep nodes](sea_mlir_f15_se_keep_nodes.png) |

### Feature round 16 (2026-12-25): solve-eqs, decline instead of throw, and measurement (SOLVE_EQS_DESIGN.md steps 1 and 4)

**Guidance.** SOLVE_EQS_DESIGN.md asks to measure first, then to turn validation failures in `solve_eqs_arena` into declines. Three `std::logic_error`s could terminate the CLI:

| throw | situation | now |
|---|---|---|
| `apply`: "invalid solved form" | a plugin's constructed term contains its variable | the candidate is declined (stat `declined`); its equation stays |
| `phase`: "cyclic arena equation plan" | the final plan replays acyclic choices together | a cycle member is dropped (preferring non-`must`) and the plan is reordered (stat `cycle_breaks`) |
| `phase`: "plan changed during replay" | the replayed cost differs from the costed one | counted as `replay_drift`; the replay is sound either way |

```cpp
auto term = m_plugins[p.plugin]->solve(b, p.equation, p.candidate, rule);
// The candidate's leaves were acyclic, but the constructed term is checked as well:
// an invalid solved form is declined, leaving its equation in place.
if (b.equal(p.candidate.variable, term) || occurs(p.candidate.variable, term)) {
    ++m_stats.declined;
    continue;
}
```

**Counters** (step 1): `order-calls`, `order-visits` (nodes visited by the per-item dependency walks, weighted by the term-variable loop) and `occurs-visits`. Measured with `arena-pipeline :arena_solve_eqs_drop_defs true`:

| file | time | substitutions | order calls / visits | occurs visits |
|---|---:|---:|---:|---:|
| VexRiscv-regch0-15 | 0.71 s | 2089 | 6 / 2,586,628 | 3,403,631 |
| Sydr master_10098 | 1.41 s | 449 | 9 / 84,402 | 6,661 |
| smulov2bw448 | 0.58 s | — | 129 / 1,792 | 4,608 |
| log-slicing bvashr_0250 | 0.08 s | 340 | 98 / 2,404 | 3,226 |

In VexRiscv, `occurs` and `order` take 11.6% of samples each, about 40% of the time spent in solve-eqs. Round 17 removes these quadratic walks.

**Regression.** `arena_equation_planning` registers a plugin that proposes `x := y` for `r(x, y)` but solves to `x` itself. `reduce()` completes, `declined` equals the plugin's `solve` calls, and the unrelated `z = y + 1` is still solved (one definition, models checked). Mutation (restore the throw): the test terminates with the uncaught `logic_error`. All 24 suites pass.

**f16 results.** Behavior-neutral: nodes are identical to f15 in every config. Times: se 1.001, se_lin 0.951, se_lin_la 0.993 (geomeans vs f15/f15b). se_keep 0.666 vs the f15b rerun, from host noise recovering (66 timeouts, the best so far).

**Scatter plots** (f16).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f16 se time](sea_mlir_f16_se_time.png) | ![f16 se reduction](sea_mlir_f16_se_reduction.png) | ![f16 se nodes](sea_mlir_f16_se_nodes.png) |
| se_lin | ![f16 se_lin time](sea_mlir_f16_se_lin_time.png) | ![f16 se_lin reduction](sea_mlir_f16_se_lin_reduction.png) | ![f16 se_lin nodes](sea_mlir_f16_se_lin_nodes.png) |
| se_lin_la | ![f16 se_lin_la time](sea_mlir_f16_se_lin_la_time.png) | ![f16 se_lin_la reduction](sea_mlir_f16_se_lin_la_reduction.png) | ![f16 se_lin_la nodes](sea_mlir_f16_se_lin_la_nodes.png) |
| se_keep | ![f16 se_keep time](sea_mlir_f16_se_keep_time.png) | ![f16 se_keep reduction](sea_mlir_f16_se_keep_reduction.png) | ![f16 se_keep nodes](sea_mlir_f16_se_keep_nodes.png) |

### Feature round 17 (2026-12-25): solve-eqs SCC plan ordering and occurrence signatures (SOLVE_EQS_DESIGN.md step 2)

**Problem.** Round 16's counters showed two quadratic walks in `solve_eqs_arena` on VexRiscv: `order()` ran a Kosaraju pass per plan that re-walked each item's dependency cone (2.59M visits), and `occurs()` walked whole candidate terms for every proposal (3.40M visits).

**A per-phase SCC over all candidates does not work.** The first attempt built one dependency graph over every candidate of a phase. Each equation proposes two orientations (`u := v + 1` and `v := u - 1`), which form a spurious 2-cycle, so every chain looked cyclic. A plan picks at most one proposal per slot, so the SCC belongs to a plan, not a phase.

**Design.** `order()` with `arena_solve_eqs_phase_graph` (default true) runs one iterative Tarjan pass per plan. Its vertices are plan items and DAG nodes, with these edges:

- item → its leaves;
- node → its children;
- node → item j, when the node is item j's variable.

The DFS starts from items in plan order and emits an item when its SCC completes. A nontrivial SCC is a cycle, and the phase's cycle-break loop drops one member. Starting in plan order preserves the term-variable subtlety: a term variable T that contains another plan variable w is committed before w.

```cpp
// item -> leaves, node -> children, node == variable(item j) -> j
for (unsigned i = 0; i < plan.size(); ++i)
    if (index[vertex(i)] == UNSET) tarjan(vertex(i));   // iterative; items emitted on SCC completion
if (scc.size() > 1 || self_loop(scc)) cyclic = true;    // the caller drops a loser and reorders
```

**Occurrence signatures.** Each phase computes a 256-bit signature per node: the union of its children's bits plus a key for each atom (decl id & 255) or, when term variables are present, structural hash & 255. `occurs(v, t)` prunes every subtree whose signature lacks v's key. Signatures are only valid while no replacement has happened since `candidates()`, because `args_view` resolves through `find()`. So `m_occurs` is enabled in `candidates()` and the final non-speculative `apply`, and nulled by an RAII guard during the costed trials.

```cpp
bool solve_eqs_arena::occurs(node_id v, node_id t) const {
    unsigned key = signature_key(v);
    ...
    if (m_occurs && !m_occurs->has(n, key)) continue;   // no occurrence below n
```

`candidates()` now collects first and then filters, counting `self_cyclic` candidates. The SCC self-loop also catches these, except in stacked trials that bypass `order()`.

**Results.** Windows A/B on VexRiscv: 0.596 → 0.414 s, occurs visits 3.4M → 515k, order visits 2.59M → 0. f17 (WSL): nodes are identical to f16 in every config. VexRiscv regch0-15 0.51 → 0.35 s, regch0-20 0.89 → 0.58 s, and regch0-30 newly finishes in 1.31 s (previously a timeout). The se geomean (1.056) and se_keep timeouts (66 → 125) moved with host noise:

- a local A/B with the graph on and off was identical;
- a quiet rerun f17b was also noisy (sea's own timeouts went 46 → 63, with identical nodes).

**Tests.** In `arena_equation_planning`, for graph on and off:

- an 8-equation chain (`order_visits == 0` and `graph_visits > 0` exactly when the graph is on);
- the loop `a = f(b), b = f(a)` (`cycle_breaks > 0`);
- the self-cycles `a = f(a), b = f(b) + 1` (`self_cyclic > 0`, models checked).

Mutations:

- treating every SCC as trivial trips the arena's `!reaches(to, from)` assertion;
- a signature that drops atom keys fails the `self_cyclic` check.

All 24 suites pass.

**Scatter plots** (f17).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f17 se time](sea_mlir_f17_se_time.png) | ![f17 se reduction](sea_mlir_f17_se_reduction.png) | ![f17 se nodes](sea_mlir_f17_se_nodes.png) |
| se_lin | ![f17 se_lin time](sea_mlir_f17_se_lin_time.png) | ![f17 se_lin reduction](sea_mlir_f17_se_lin_reduction.png) | ![f17 se_lin nodes](sea_mlir_f17_se_lin_nodes.png) |
| se_lin_la | ![f17 se_lin_la time](sea_mlir_f17_se_lin_la_time.png) | ![f17 se_lin_la reduction](sea_mlir_f17_se_lin_la_reduction.png) | ![f17 se_lin_la nodes](sea_mlir_f17_se_lin_la_nodes.png) |
| se_keep | ![f17 se_keep time](sea_mlir_f17_se_keep_time.png) | ![f17 se_keep reduction](sea_mlir_f17_se_keep_reduction.png) | ![f17 se_keep nodes](sea_mlir_f17_se_keep_nodes.png) |

## Lookahead rounds (18–22): differential analysis vs sea-mlir

**Configuration fix first.** sea's `Rewriter` runs lookahead unless told otherwise (`kDefaultLookahead = true`, Machine.hh:166), and sea-terms had no switch for it. So every earlier configuration compared z3 *without* lookahead against sea *with* lookahead, and the old comment "sea has no lookahead" was wrong. A sea-terms measurement patch now adds `--arena-no-lookahead` (it sets `SchedTuning::lookahead`) and prints a `rewrite.lookahead:` stats line. `scripts/sea_mlir_compare.py` passes `--arena-no-lookahead` for se, se_lin, se_keep and rewriting-only, so both tools run without lookahead there. se_lin_la runs lookahead in both and records `sea_dag_la_ran`/`sea_dag_la_chosen`. A new `se_lin_la_view` config keeps z3's round-17 lookahead for A/B. Turning sea's lookahead off changed no sea node count in se (time ratio 1.011).

**How much does sea's lookahead do?** A survey over the corpus (se_lin_la flags): 71,382 joint costings (`ran`) on 379 files, 34 admitted and chosen, all on two Sydr `hdp` files. sea's lookahead is cheap rather than productive: it is gated so tightly that it almost never runs a speculation that is not admitted.

**Code paths compared.**

| aspect | sea-mlir (`Rewriter::lookahead`, ArenaMachine.cpp) | z3 before round 18 (`query_lookahead::run`) |
|---|---|---|
| when | only for a candidate the policy *rejects alone*, and only if its rule declares `enables` (two declarations: `add.normalize` → `bv.eq.linear` at users, `cmp.ite-push` → ITE folds at the result) | every plugin lookahead candidate at every query node (≤4 per node, 128 trials per call) |
| follow-ups | deterministic: the first enabled rule in port order that changes the result, then each user (≤64) rebuilt over the replacement; ≤16 firings | depth-2 DFS over *all* candidates of the whole query after each trial |
| costing | `jointShadow`: a local delta over the replaced roots and their outputs | a canonical rebuild of the whole query (`query_view`: hash-consing every node with `std::vector` keys) per trial |
| size limit | walks per user ≤4096 ranked nodes; no query size limit | queries over 4096 nodes skip lookahead entirely (`max_query_nodes`) |
| commit | `replayChain` checks the replay; a mismatch falls back to the candidate's own view (counted per reason) | rollback, choose the best path over the whole search, replay; a mismatch throws `std::logic_error` |
| renormalization | none beyond the chain | every live ancestor of the edit, up to the roots, on every trial |

**Measured consequences (f17).** se_lin_la cost 1.597× se_lin time (geomean) for a net *increase* of 432 nodes over 225 changed files. Queries just under 4096 nodes paid 128 whole-query rebuilds for 0–3 nodes. For example, mcm_42 went from 0.015 s to 0.54 s, and nextpoweroftwo256 from 0.033 s to 0.58 s with no change in nodes. Larger queries never got lookahead.

### Feature round 18 (2026-12-25): sea-style local lookahead costing

**1. Journal delta costing.** The arena already journals every live-count change with the old count. A new `rewrite_arena::query_transitions(since, born, died)` lists the rows that became live or dead since a checkpoint, once each. A trial's cost is the weight of `born` minus the weight of `died` (gates, nodes, edges), read from the table even for replaced rows. That is linear in the trial's journal suffix, so the 4096-node cap is gone.

```cpp
auto measure = [&](rewrite_arena::checkpoint const& since) {
    a.query_transitions(since, born, died);
    cost c;
    for (auto n : born) { c.gates += weight(n); ++c.nodes; c.edges += table.arity(n.index); }
    for (auto n : died) { c.gates -= weight(n); --c.nodes; c.edges -= table.arity(n.index); }
    return c;
};
```

**2. sea-style follow-ups.** A chain continues only from a step that is *not* an improvement alone (sea: "rejected alone"). It continues only at the rows the chain made live and their live users (≤64 per row), not over the whole query.

**3. Commit where found.** An improving chain is committed in place instead of being rolled back, compared with every other path, and replayed. Scanning continues against the improved query, and passes repeat while something was committed. The replay, and with it the `logic_error`, disappears from this path. The whole-query path, still used with frozen context or `arena_query_lookahead_local=false`, now declines a mismatched replay (`fallback`) instead of throwing.

**4. Bounded renormalization of trials.** Profiling float_test_v7 (50k nodes) showed 40–78 ms trials with journals of 40–100 entries: `normalize_query_since` seeded *every* live ancestor of the edit and re-reduced all of them, including wide top-level conjunctions. It also listed every queued node's parents before trying to reduce it. Now:

- trials seed at most `arena_query_lookahead_max_ancestors` (256) ancestors and skip ancestors wider than 32 arguments;
- parents are listed only after a successful reduction;
- one unbounded `normalize_query_since` over all committed changes restores the fixpoint at the end;
- the whole-query `decide()` probe (a full normalize in a trial) is unnecessary in local mode, because the trial's delta excludes pending normalization anyway.

float_test_v7 went 2.16 → 0.97 s (0.83 s without lookahead) with identical decisions; on mcm_172 (323k nodes) the lookahead overhead went from +0.5 s to +0.25 s.

```cpp
for (unsigned i = 0; i < seeds.size() && seeds.size() - direct < max_ancestors; ++i)
    for (auto use : a.uses(seeds[i]))
        if (!bounded || a.num_args(use.parent) <= max_bounded_arity) seed(use.parent);
...
if (!reduce_node(n, result, rule) || b.equal(n, result)) { a.rollback(mark); continue; }
auto parents = a.parents(n);   // only after a reduction: listing costs the node's fanout
```

**5. Pareto admission (`arena_query_lookahead_pareto`, default true).** Without the cap, lookahead reached large queries. Gate-first lexicographic admission then accepted extract-pushing that saves gates but adds nodes; readelf_2508 went from 48,398 to 49,433 nodes. A chain is now admitted only if it increases neither gates nor live nodes:

```cpp
bool commit = delta < cost{} && (!pareto || (delta.gates <= 0 && delta.nodes <= 0));
```

On the outlier set this turned readelf +1035 into −59, hdp_2973 +238 into −10 and RWS_Example_11 1283 into 1217. It gave up a few nodes on mcm_42 (4637 → 4655, still below the old 4655) and yices_2341.

**Tests.**

- `arena_query_chains` runs every scenario with local costing on and off. The whole-query mode checks the declined replay (`fallback == 1`); local mode commits the same joint chain directly.
- `arena_query_lookahead_incremental` asserts trials ≤ 3 × commits. It now takes 48 trials for 48 commits, versus 1176 before (quadratic). Mutation (`arena_query_lookahead_local` default false): fails.
- New `arena_query_lookahead_ancestors`: rejected candidates under 1000-deep uninterpreted chains. Bounded trials must save at least half a chain per trial compared with unbounded (10,144 vs 16,112 normalization visits). Mutation (ignore the bound): fails.
- `arena_query_pipeline` checks that Pareto admission declines the gate-saving narrowing that adds a node; the gate-narrowing cases run with `pareto=false`.
- A weaker mutation (break after each commit) survives, because that test has no rejected candidates before improving ones.
- All 24 suites pass.

**f18 results.** Time ratios are geomeans of f18 over f17.

| config | time f18/f17 | timeouts | nodes vs f17 |
|---|---:|---|---|
| se | 0.961 | 70 → 70 | identical |
| se_lin | 1.035 | 65 → 68 | identical |
| se_lin_la | **0.846** | 70 → 69 | 548 smaller, 20 larger, **−38,740** |
| se_keep | 0.689 (noise recovering) | 125 → 71 | identical |

se_lin_la against se_lin in the same run:

- lookahead now costs 1.307× time (was 1.597×);
- it shrinks 404 files (−37,531 nodes) and grows 19 (it previously grew more files than it shrank);
- vs sea, z3 is smaller on 898 files and sea on 266, with summed output nodes 19.97M (z3) vs 20.65M (sea).

Parity vs legacy simplify: 1.032.

Remaining gaps for rounds 19–22:

- the lookahead overhead sits in queries over 10k nodes (22.9 of 34.5 extra seconds: float_test_v7 +0.69 s, mcm_17x +0.4–0.5 s, readelf +0.5 s);
- five files time out only with lookahead;
- 19 files still grow although every admitted chain is Pareto-improving (the final renormalization or later phases);
- sea's se_lin_la has 107 timeouts, caused by `--root-elim-estimate=trial`, not by its lookahead.

**Scatter plots** (f18).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f18 se time](sea_mlir_f18_se_time.png) | ![f18 se reduction](sea_mlir_f18_se_reduction.png) | ![f18 se nodes](sea_mlir_f18_se_nodes.png) |
| se_lin | ![f18 se_lin time](sea_mlir_f18_se_lin_time.png) | ![f18 se_lin reduction](sea_mlir_f18_se_lin_reduction.png) | ![f18 se_lin nodes](sea_mlir_f18_se_lin_nodes.png) |
| se_lin_la | ![f18 se_lin_la time](sea_mlir_f18_se_lin_la_time.png) | ![f18 se_lin_la reduction](sea_mlir_f18_se_lin_la_reduction.png) | ![f18 se_lin_la nodes](sea_mlir_f18_se_lin_la_nodes.png) |
| se_keep | ![f18 se_keep time](sea_mlir_f18_se_keep_time.png) | ![f18 se_keep reduction](sea_mlir_f18_se_keep_reduction.png) | ![f18 se_keep nodes](sea_mlir_f18_se_keep_nodes.png) |

### Feature round 19 (2026-12-25): fanout-gated trial renormalization, revisit memo, larger trial budget

**Finding: parallel-load noise.** Single-job WSL timing of the f18 lookahead outliers showed their extra cost was mostly parallel load (16 jobs inflate memory-heavy runs). The real overhead was 0-20%. Round-19 decisions use `--jobs 1` checks or same-run A/B pairs.

**1. Fanout-gated seeding (sea: a step re-examines its result and the result's users).** Timing float_test_v7 with 1024 trials showed normalization dominating (836 ms), while apply, measure and watch were negligible. The cost came from seeding every user of a high-fanout shared leaf whose live count merely changed. A bounded trial now seeds only the direct users of changed rows with at most `arena_query_lookahead_max_ancestors` (default 8, was a 256-ancestor cap) live uses. Wide ancestors wait for the final unbounded pass:

```cpp
for (unsigned i = 0; i < (bounded ? direct : seeds.size()); ++i) {
    if (bounded && a.query_uses(seeds[i]) > max_ancestors) continue;
    for (auto use : a.uses(seeds[i]))
        if (!bounded || a.num_args(use.parent) <= max_bounded_arity) seed(use.parent);
}
```

float_test_v7 at 1024 trials: 1.66 s -> 0.95 s, with identical decisions (223 accepted, gates 666,501). Without lookahead it takes 0.83-0.93 s.

**2. Revisit memo (sea: "revisits").** A rejected (node, candidate) pair waits until a commit touches its node, or a user of a touched node. Unchanged, it would be rejected again in every later pass. Stat: `lookahead-waiting`.

```cpp
if (top && rejected.count(key(n, id)) && !dirty.contains(n)) { ++outcome.waiting; continue; }
```

**3. Trial budget 128 -> 1024.** A same-run A/B on every 6th file (218 files, 8 jobs) with the new gating:

| trials | time vs 128 | nodes |
|---|---:|---|
| 128 (rerun) | 1.016 | identical |
| 512 | 1.130 | -10,001 (45 smaller, 5 larger) |
| 1024 | 1.153 (1.431 before gating) | -16,749 (46 smaller, 5 larger) |

The default is now `arena_query_lookahead_max_trials = 1024`.

**Lookahead and linear selection.** The 19 files that grow under lookahead come from an interaction with linear's gate-driven root selection, not from any single admitted chain. On pk2bm_449, nodes are: none 2055, lookahead only 2056, linear only 2057, both 2301. Lookahead removes multiplications, after which linear's gate estimate keeps 200 extra roots. This is by design (gate objective) and remains a candidate for a node-aware final selection.

**Tests.**

- `arena_query_lookahead_ancestors` has 5 variants with fresh managers. It asserts bounded savings against unbounded and that the readers' per-trial cost is gated. Mutation (remove the fanout gate): fails.
- `arena_query_lookahead_incremental` adds 8 sites whose sum has a second user. They are rejected in pass 1, untouched by later commits, and must be `waiting`. The test asserts trials <= 3 x commits + 8 (56 trials for 48 commits). Mutation (drop the memo filter): fails, with 64 trials.
- All 24 suites pass.

**f19 results** (time ratios are geomeans of f19 over f18):

| config | time f19/f18 | timeouts | nodes vs f18 |
|---|---:|---|---|
| se | 1.016 | 70 -> 66 | identical |
| se_lin | 1.008 | 68 -> 69 | identical |
| se_lin_la | **0.938** | 69 -> 91 | 264 smaller, 19 larger, **-93,414** |
| se_keep | 1.446 (load noise; no lookahead, nodes identical) | 71 -> 91 | identical |

se_lin_la against se_lin in the same run:

- lookahead costs 1.216x (f18: 1.294x);
- it shrinks 389 files by 135,114 nodes and grows 19 by 8,166;
- vs sea, z3 is smaller on 896 files and sea on 256, with summed output nodes 19.12M (z3) vs 19.82M (sea).

The 22 new se_lin_la timeouts are Sydr `master_yices_predicate` files that ran in 1-1.9 s and now exceed 2 s with 1024 trials. Their commits are spread over the whole trial stream (dense, not a stagnating tail), so the trials are productive but individually too expensive. Round 20 addresses that cost.

Parity vs legacy simplify (measured with the round-20 build): 1.046.

**Scatter plots** (f19).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f19 se time](sea_mlir_f19_se_time.png) | ![f19 se reduction](sea_mlir_f19_se_reduction.png) | ![f19 se nodes](sea_mlir_f19_se_nodes.png) |
| se_lin | ![f19 se_lin time](sea_mlir_f19_se_lin_time.png) | ![f19 se_lin reduction](sea_mlir_f19_se_lin_reduction.png) | ![f19 se_lin nodes](sea_mlir_f19_se_lin_nodes.png) |
| se_lin_la | ![f19 se_lin_la time](sea_mlir_f19_se_lin_la_time.png) | ![f19 se_lin_la reduction](sea_mlir_f19_se_lin_la_reduction.png) | ![f19 se_lin_la nodes](sea_mlir_f19_se_lin_la_nodes.png) |
| se_keep | ![f19 se_keep time](sea_mlir_f19_se_keep_time.png) | ![f19 se_keep reduction](sea_mlir_f19_se_keep_reduction.png) | ![f19 se_keep nodes](sea_mlir_f19_se_keep_nodes.png) |
### Feature round 20 (2026-12-25): cheaper lookahead trials (duplicate candidates, fanout predicates, lazy parents)

Profiling a Sydr `master_yices_predicate` file (14k nodes) at 1024 trials found three costs that sea avoids.

**1. Duplicate candidates.** For `and/or/xor(concat.., concat..)` the BV plugin offered three splits: at both sides' cuts (1), the left side's (4) and the right side's (5). When one side's cuts include the other's, a one-sided split builds the same term as the two-sided one. On mcm_52, 1013 of 1024 trials were rejected, cycling through these triples. sea declares each rule once per site. One-sided splits are now offered only when they differ:

```cpp
if (!subset(right, left)) candidates.push_back(4);
if (!subset(left, right)) candidates.push_back(5);
```

On mcm_52: 1001 -> 519 trials, 11 -> 13 accepted, gates 55,630 -> 55,582.

**2. Fanout predicates instead of parent lists.** `rewrite_arena::parents` took 24% of the profile. Lookahead listed the whole fanout of a touched row only to discard it when it exceeded 64 users. New early-exit predicates on the arena visit at most k occurrences:

```cpp
bool has_ge_parents(node_id id, unsigned k) const;   // at least k parent occurrences
bool has_eq1_parent(node_id id) const { return has_ge_parents(id, 1) && !has_ge_parents(id, 2); }
bool has_ge2_parent(node_id id) const { return has_ge_parents(id, 2); }
```

Lookahead's `few_users`, and `bv_rewriter::single_use` (previously a hand-written counting loop), use them.

**3. Lazy parents in `normalize_query`.** The whole-query sweep listed every queued node's parents before trying to reduce it. Now, as in `normalize_query_since` since round 18, parents are listed only after a successful reduction, or before the extra hook. This helps every configuration, not just lookahead.

Profile samples on the Sydr file: 1.14M -> 0.84M. Wall time at 1024 trials: 1.70 s -> 1.2-1.35 s (no lookahead: 1.05-1.10 s), with identical decisions (194 accepted, gates 214,603).

**Tests.**

- New `bv_lookahead_concat_candidates` covers aligned layouts {1}, left-refines {1,5}, right-refines {1,4} and crossing cuts {1,4,5}, and requires each offered candidate to build a distinct target. Mutation (always offer 4/5): fails.
- `rewrite_arena` checks the predicates against `parents()` across replace/pop (36 parents, none, exactly one).
- All 24 suites pass.

**f20 results** (time ratios are geomeans of f20 over f19):

| config | time f20/f19 | timeouts | nodes vs f19 |
|---|---:|---|---|
| se | 0.944 | 66 -> 67 | identical |
| se_lin | 0.987 | 69 -> 70 | identical |
| se_lin_la | **0.959** | **91 -> 71** | identical where both complete |
| se_keep | 0.926 (sea itself 85 timeouts: load) | 91 -> 104 | identical |

se_lin_la against se_lin in the same run:

- lookahead costs 1.18x (f19: 1.216x, f18: 1.294x);
- it shrinks 404 files by 163,635 nodes and grows 20 by 8,749;
- vs sea, z3 is smaller on 900 files and sea on 255, with summed output nodes 19.13M (z3) vs 19.99M (sea).

The Sydr timeouts introduced by the 1024-trial budget are gone.

**sea's lookahead in perspective.** sea declares only two enable relations: `add.normalize` enables `bv.eq.linear` at its users, and `cmp.ite-push` enables the ite folds at its result. On this corpus it chose 17 steps on each of 10 hdp files, and in every case its node count equals its no-lookahead count. The remaining hdp gap is therefore not lookahead: z3 times out on the hdp family in all configurations, including plain se, where sea takes 0.44-0.59 s. Round 21 targets that.

**Scatter plots** (f20).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f20 se time](sea_mlir_f20_se_time.png) | ![f20 se reduction](sea_mlir_f20_se_reduction.png) | ![f20 se nodes](sea_mlir_f20_se_nodes.png) |
| se_lin | ![f20 se_lin time](sea_mlir_f20_se_lin_time.png) | ![f20 se_lin reduction](sea_mlir_f20_se_lin_reduction.png) | ![f20 se_lin nodes](sea_mlir_f20_se_lin_nodes.png) |
| se_lin_la | ![f20 se_lin_la time](sea_mlir_f20_se_lin_la_time.png) | ![f20 se_lin_la reduction](sea_mlir_f20_se_lin_la_reduction.png) | ![f20 se_lin_la nodes](sea_mlir_f20_se_lin_la_nodes.png) |
| se_keep | ![f20 se_keep time](sea_mlir_f20_se_keep_time.png) | ![f20 se_keep reduction](sea_mlir_f20_se_keep_reduction.png) | ![f20 se_keep nodes](sea_mlir_f20_se_keep_nodes.png) |
### Feature round 21 (2026-12-25): merging structural copies before solving (hdp family)

In every configuration, including plain se, z3 timed out on the hdp family, while sea takes 0.44-0.6 s. Stage timers on `linear_hdp_3051` showed the time is spent in solve-eqs `reduce`, not in lookahead, linearization or sharing:

- `candidates()` took 506 ms over **9 phases**;
- a final costed phase took 0.4-0.5 s: 11 trials, each a whole-query `measure()` of about 40 ms.

**Root cause of the 9 phases.** Replacement retargets edges but does not merge congruent parents. Structurally equal "copy" rows therefore persist: signatures index rows by their construction arguments, and `b.equal` compares structure. `compatible()` rejects a choice whose variable is `b.equal` to a planned one, so each phase removed only one level of copies.

**Fix.** Before applying a phase's plan, `solve_eqs_arena::phase()` merges the variable of each unplanned choice that is a structural copy of a planned variable into that variable:

```cpp
m_arena.replace(copy, original, symbol("arena.solve_eqs.congruence"));
```

The occurrence index is disabled for a phase that merged copies. A new statistic, `arena-solve-eqs-merged-copies`, counts the merges.

On hdp_3051: phases 9 -> 4, 75 merges, 1.63 -> 1.22 s, identical output node count. With `arena_solve_eqs_cost=false` the file takes 0.66-0.74 s, so the costed final phase is the remaining hdp cost. Making `measure()` incremental is left for a later round.

**Tests.**

- The equations block of `arena_rewriter` adds copies through f(x+0) versus f(x) and requires `merged_copies == 1 && phases == 1`. Mutation (no merge): fails.
- A proof-enabled unsat sanity check works, and all 24 suites pass.

**f21 results** (time ratios are geomeans of f21 over f20). The f21 binary also contains round 22's fanout skip, which only affects se_lin_la.

| config | time f21/f20 | timeouts | nodes vs f20 |
|---|---:|---|---|
| se | 1.014 | 67 -> 61 | 77 files smaller, none larger |
| se_lin | 0.977 | 70 -> 60 | 80 smaller |
| se_lin_la | 1.005 | 71 -> 62 | 122 smaller, 27 larger |
| se_keep | 0.832 (f20 run was loaded) | 104 -> 61 | noise |

- hdp: 6-7 of 12 files now complete in each configuration (previously 0-1).
- se_lin_la against se_lin: lookahead costs 1.211x; it shrinks 409 files by 170,487 nodes and grows 26 by 27,674.
- vs sea, z3 is smaller on 906 files and sea on 257.

**Scatter plots** (f21).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f21 se time](sea_mlir_f21_se_time.png) | ![f21 se reduction](sea_mlir_f21_se_reduction.png) | ![f21 se nodes](sea_mlir_f21_se_nodes.png) |
| se_lin | ![f21 se_lin time](sea_mlir_f21_se_lin_time.png) | ![f21 se_lin reduction](sea_mlir_f21_se_lin_reduction.png) | ![f21 se_lin nodes](sea_mlir_f21_se_lin_nodes.png) |
| se_lin_la | ![f21 se_lin_la time](sea_mlir_f21_se_lin_la_time.png) | ![f21 se_lin_la reduction](sea_mlir_f21_se_lin_la_reduction.png) | ![f21 se_lin_la nodes](sea_mlir_f21_se_lin_la_nodes.png) |
| se_keep | ![f21 se_keep time](sea_mlir_f21_se_keep_time.png) | ![f21 se_keep reduction](sea_mlir_f21_se_keep_reduction.png) | ![f21 se_keep nodes](sea_mlir_f21_se_keep_nodes.png) |

Parity with legacy simplify was measured together with round 22 (see below).

### Feature round 22 (2026-12-25): fanout skip, and exporting kept definitions over current terms

**1. Fanout sites are skipped, not terminal.** A follow-up site with more than 64 users used to set `limited`, which ended the lookahead passes. It now skips the site and counts it (`arena-pipeline.lookahead-fanout`). The new test `arena_query_lookahead_fanout` (70 predicates over `extract(x+y)` plus `p(x+y)`) requires fanout > 0, no over-budget stop and status complete. Mutation (old `limited`): fails.

**2. Lookahead "growth" was stale exported definitions.** On `Sydr_master_yices_predicate_1661`, lookahead shrank the arena query (28,046 -> 27,712 nodes; gates 1.89M -> 1.53M), yet the exported goal grew from 29,992 to 33,898 nodes. Diagnosis:

- All 44 kept definitions on this file had a compound variable: Boolean atoms solved as `atom = false/true`, such as `(= (bvadd (concat ..) ..) #x00000000)`. These can never be dropped to the model trail.
- `assertion_bridge::refresh` skips retained versions, so each kept definition was exported in its solved form.
- `replace()` removes the replaced variable's own argument edges. The arguments therefore left the query; normalization and lookahead no longer saw them.
- Lookahead then rewrote the live copies of their shared descendants. The kept atoms still referenced the old structure, and the export added 5,710 unshared nodes, against 1,398 without lookahead.

The fix has two parts.

- **Query membership.** When a compound variable is solved, its arguments are registered as arena roots, which are rolled back with trials. They stay normalized, and lookahead's Pareto check and sharing account for them.
- **Export.** `solve_eqs_arena::read` exports a kept definition as `decl(current args) = current term`. It justifies this by congruence over each argument's rewrite, plus the retained assertion and the term's rewrite. The new `assertion_bridge::rewrite_justification` supplies the proofs and the dependencies of the assertions those rewrites used.
- **Fallback.** If the retained fact is not of the solved shape, or a justifying assertion was refreshed to `false` (an inconsistent goal), the previous export is kept.

On 1661 the lookahead output is now 29,555 nodes, compared with 29,979 without lookahead (previously 33,887).

**3. `arena_query_lookahead_unshared_first` (tried and removed).** It ordered top-level sites with unshared arguments first. A/B on the every-6th-file sample (218 files): time 0.98-0.99 (noise), nodes net +383 (14 files smaller, 18 larger). The option and code were removed.

**Tests.**

- New regression in the `arena_rewriter` equations block: `not(f(x) = 1)` and `x = ite(f(x) = 1, 1, 4)`. x is cyclic until the atom is defined as false, then solved as 4 in a later phase. The kept atom must be exported as `not(f(4) = 1)`.
  - `check_models` checks proofs (proof-enabled mode) and models.
  - Mutation (no argument roots): fails at `found`.
- An inconsistent incremental case in `arena_goal_pipeline` exposed the false-assertion fallback, which is now handled.
- All 24 suites pass.
- Further checks:
  - A pipeline run with proofs on yices_1661 returns unsat, agreeing with plain `check-sat`.
  - `model_validate` on 80 random QF_BV_small files under `arena-pipeline` + smt with a 10 s limit: 10 sat, 7 unsat, no invalid models or result mismatches; the remaining files timed out.

**f22 results** (time ratios are geomeans of f22 over f21; node deltas over files where both complete):

| config | time f22/f21 | timeouts | nodes vs f21 |
|---|---:|---|---|
| se | 0.997 | 61 -> 60 | **-43,208** (221 files smaller, 1 larger by 29) |
| se_lin | 0.989 | 60 -> 60 | **-59,740** (228 smaller, 3 larger) |
| se_lin_la | 0.979 | 62 -> 64 | **-97,617** (252 smaller, 29 larger by at most 29) |
| se_keep | 0.889 | 61 -> 62 | 545 smaller, 1 larger |

The changed timeouts are hdp/mcm files near the 2 s limit, which flip in both directions.

se_lin_la against se_lin:

- lookahead costs 1.204x;
- it shrinks 433 files by 177,810 nodes and **grows only 2 files by 3 nodes**, compared with 26 files grown by 27,674 nodes in f21;
- vs sea, z3 is smaller on 928 files (f21: 906) and sea on 242 (f21: 257); summed output is 19.71M (z3) vs 20.78M (sea).

**Parity with legacy simplify** (QF_BV_small, 2 s, 20 jobs; covers rounds 21 and 22): geomean arena/simplify **1.044** (round 20: 1.046); arena faster on 508 files, slower on 223. One new arena-only timeout, `float_sin2.c.125`, takes 1.10 s vs 0.95 s standalone, is unaffected by this round's changes and is load noise near the limit.

**Scatter plots** (f22).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se | ![f22 se time](sea_mlir_f22_se_time.png) | ![f22 se reduction](sea_mlir_f22_se_reduction.png) | ![f22 se nodes](sea_mlir_f22_se_nodes.png) |
| se_lin | ![f22 se_lin time](sea_mlir_f22_se_lin_time.png) | ![f22 se_lin reduction](sea_mlir_f22_se_lin_reduction.png) | ![f22 se_lin nodes](sea_mlir_f22_se_lin_nodes.png) |
| se_lin_la | ![f22 se_lin_la time](sea_mlir_f22_se_lin_la_time.png) | ![f22 se_lin_la reduction](sea_mlir_f22_se_lin_la_reduction.png) | ![f22 se_lin_la nodes](sea_mlir_f22_se_lin_la_nodes.png) |
| se_keep | ![f22 se_keep time](sea_mlir_f22_se_keep_time.png) | ![f22 se_keep reduction](sea_mlir_f22_se_keep_reduction.png) | ![f22 se_keep nodes](sea_mlir_f22_se_keep_nodes.png) |

**Lookahead rounds 18-22 in summary.**

- Lookahead cost (la/lin) went from 1.294x (f18) to 1.204x.
- The 1024-trial budget no longer causes timeouts.
- Lookahead output growth is essentially gone: 2 files grow, by 3 nodes in total.
- sea's lookahead never changed node counts on this corpus. z3's lookahead removes 177,810 nodes over 433 files.
- The remaining hdp cost is solve-eqs' costed final phase (whole-query `measure()` per trial), which is a candidate for an incremental cost.

## Round 23-25 (2026-12-26): SEA_MLIR_FEATURES rules

This round implements the recommended order of SEA_MLIR_FEATURES.md (§1-§6; see its "Implementation status").

- §1 ite trees of values compared with values or with each other (any sort, in `basic_rewriter`).
- §6 swapped ite.chain.
- §2 cmp.slice, §3 cmp.range, §4 low-zero refutation and §5 sign-extension equalities (in `bv_rewriter`).

Each rule is gated so that it adds no DAG nodes. Three measured rounds were needed:

- **f23** (rules as first written). Against f22: about −42.8K nodes per configuration, and 192 files smaller. But 42 files grew, the largest gulwani-pldi08_mccarthy91 by +232.
  - Cause: the signed cmp.slice built a new sign-bit extract.
  - Cause: the sign-extension narrowing kept a shared extension alive.
  - Fix: both are now gated, on an existing extract and on a single-use extension respectively. mccarthy91 is back to 1,965 nodes, and sage_app1_bench_681 drops to 1,775 (f22: 1,786).
- **f24** (gated rules, plus Boolean (a = b) = a → `b` and n-ary xor cancellation). Only 6 files grow, by at most 2 nodes. But se_lin gained 25 timeouts on Sydr readelf files that took 0.5 s in f22.
  - Bisect with temporary per-rule switches on `readelf_predicate_1924` (0.60 s with r1, 1.1 s now).
  - Cause: the xor rewrite moved negations into the parity. This turned xor(¬a, b) into a bare `a` = b, which solve-eqs then offered as a candidate: 185 self-cyclic candidates instead of 3, and 26 costed trials.
  - Fix: the xor rewrite now changes the term only when operands cancel or a constant folds.
  - Two smaller costs were removed as well. low_zeros is now computed only when the constant is nonzero, and stops at the first term that has too few zero bits. The slice probe caches its extract declarations instead of calling mk_func_decl.
  - The file now takes 0.60 s (r1: 0.60 s) and has a smaller output (35,100 vs 35,189 nodes).
- **f25** (final). Measured while the host was slower: sea's own time ratio f25/f22 is 1.04-1.08. The table compares arena's ratio to sea's.

| config | arena time f25/f22 | sea time f25/f22 | timeouts f22 → f25 | nodes vs f22 | files larger than in f22 |
|---|---:|---:|---|---:|---|
| se | 1.064 | 1.038 | 60 → 63 | **−43,235** (224 smaller) | 6, by 7 nodes in total |
| se_lin | 1.079 | 1.072 | 60 → 60 | **−43,157** (227 smaller) | 6, by 7 |
| se_lin_la | 1.092 | 1.080 | 64 → 68 | **−41,427** (195 smaller) | 35, by 2,113 (lookahead choices on Sydr) |
| se_keep | 1.240 | 1.062 | 62 → 72 | −25,640 (221 smaller) | 6, by 7 |

- **se_keep.** Its slowdown did not reproduce standalone. smulov2bw160 (4.1x in the run) and `vlsat3_g36` take the same time with the r1 binary and the f25 build. se_keep ran last, under the heaviest host load.
- **Against sea (se_lin_la).** z3 is smaller on 926 files and sea on 234. Summed output is 18.82M (z3) vs 19.79M (sea).
- **Largest reductions.** Sydr symbolic_memory_bst_yices files, up to −9,213 nodes, from §1 (ite chains of memory values compared with constants).

**Remaining expansion.** In both f22 and f25, about 550 files per configuration have an arena output larger than the input (f25 se: 549 files, +800K nodes in total).

- Mostly these are the legacy normal forms, worst on Noetzli bv-term-small:
  - shifts by numerals become concat/extract;
  - `bvult` becomes `not bvule`;
  - sign_extend becomes a concat of sign bits.
- They are tracked in ARENA_THEORY_COMPARE.md's scheduled rounds.

**Scatter plots** (f25).

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| rw (a2r0) | ![a2r0 rw time](sea_mlir_a2r0_rw_time.png) | ![a2r0 rw reduction](sea_mlir_a2r0_rw_reduction.png) | ![a2r0 rw nodes](sea_mlir_a2r0_rw_nodes.png) |
| se | ![f25 se time](sea_mlir_f25_se_time.png) | ![f25 se reduction](sea_mlir_f25_se_reduction.png) | ![f25 se nodes](sea_mlir_f25_se_nodes.png) |
| se_lin | ![f25 se_lin time](sea_mlir_f25_se_lin_time.png) | ![f25 se_lin reduction](sea_mlir_f25_se_lin_reduction.png) | ![f25 se_lin nodes](sea_mlir_f25_se_lin_nodes.png) |
| se_lin_la | ![f25 se_lin_la time](sea_mlir_f25_se_lin_la_time.png) | ![f25 se_lin_la reduction](sea_mlir_f25_se_lin_la_reduction.png) | ![f25 se_lin_la nodes](sea_mlir_f25_se_lin_la_nodes.png) |
| se_keep | ![f25 se_keep time](sea_mlir_f25_se_keep_time.png) | ![f25 se_keep reduction](sea_mlir_f25_se_keep_reduction.png) | ![f25 se_keep nodes](sea_mlir_f25_se_keep_nodes.png) |

The rw row is pure rewriting (`arena-simplify` against sea's DAG rewriter, no
`--config`). f25 did not run rw, so it comes from round a2r0 (2026-12-26, same
corpus and settings, WSL build of the arena2 checkout). There arena is 0.57x sea's time
(geometric mean over 1,335 files), with 5 vs 38 timeouts, and has the smaller
output on 1,046 files against 71.

**Tests.**

- sea_feature_rules in src/test/arena_rewriter.cpp covers each rule. It checks the result with the solver and requires get_num_exprs(result) <= get_num_exprs(input). It also covers the gated negative cases, values of Int and String sort, and xor cancellation.
- Mutation: disabling the §1 hook or the sign-extension rule fails the test.
- All 25 arena suites pass.
- The 150 public fixtures were re-baselined. The arithmetic changes in ARENA_THEORY_COMPARE.md r2 change 33 of them, all to smaller forms (e.g. x = y instead of x + -1*y = 0).


## arena2 (column-store port): round a2r0 (2026-12-26)

This round compares the column-store port (`ARENA2_PLAN.md`) with arena1, simplify
and sea-mlir. The harness is the same: `QF_BV_small` (1,376 files), WSL, 16 jobs,
2 s timeout, best of 2.

- `scripts/sea_mlir_compare.py --tools arena,arena2,simplify` adds the `arena2` tool.
  It runs the same configuration through `arena2-simplify` / `arena2-pipeline`.
  The parameters (`arena_linear`, `arena_query_lookahead`, ...) are shared.
- `scripts/sea_mlir_plot.py <csv> <prefix> <md> [x tag] [y label] [y tag]` now
  plots any two tools of the CSV, for example `arena arena2 arena2`.
- Binary: the WSL `~/sea/z3arena` tree synced from this checkout, base `d88db39a9`
  plus the uncommitted arena2 port (sync and build: `rsync` of `src/`, then `ninja shell`,
  31 s).
- CSVs: `~/sea/cmp/a2r0_<config>.csv`. `rw` is rewriting only (no `--config`).

**Outputs.** arena2 and arena1 produce the same node count on 1,367 of 1,368
rewriting-only files and on 1,330 of 1,337 se_lin files.
- In se_lin, arena2 is smaller on 3 files.
- In se_lin_la, arena2 is smaller on 11 of 1,277 files and larger on 6.
- In se and se_keep, arena2 is larger on 10 files each (of 1,301 and 1,323);
  these have not been examined.

**Times** (geomean of B/A over files where both finish; "> 50 ms" restricts to
files where either tool takes over 50 ms):

| config | tool | ok | timeouts | arena2/arena | arena2/arena > 50 ms | arena2/simplify | arena2/sea | arena/sea |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| rw | arena / arena2 / simplify / sea | 1371 / 1371 / 1371 / 1338 | 5 / 5 / 5 / 38 | 0.935 | 0.936 | 1.176 | 0.531 | 0.566 |
| se | arena / arena2 / simplify / sea | 1330 / 1312 / 1306 / 1318 | 46 / 64 / 70 / 58 | 1.039 | 1.076 | 1.300 | 1.262 | 1.216 |
| se_lin | arena / arena2 / simplify / sea | 1349 / 1344 / 1314 / 1333 | 27 / 32 / 62 / 43 | 1.023 | 1.053 | 1.516 | 1.267 | 1.243 |
| se_lin_la | arena / arena2 / simplify / sea | 1298 / 1285 / 1309 / 1204 | 78 / 91 / 67 / 172 | 1.038 | 1.060 | 1.667 | 1.361 | 1.320 |
| se_keep | arena / arena2 / sea | 1337 / 1332 / 1323 | 39 / 44 / 53 | 1.026 | 1.060 | - | 1.172 | 1.147 |

Node ratios (geomean, nodes out): in rw, arena2/simplify is 0.672 and arena2/sea is
0.858. In se they are 0.407 and 0.858; in se_lin, 0.411 and 0.864.

**Findings.**

1. **Rewriting only: arena2 is about 6% faster than arena1**, with identical outputs.
   - This matches the in-process differential (`ARENA2_PLAN.md` 10.5, 0.87).
   - Both remain about 2x faster than sea-mlir.
2. **Equation solving: arena2 is 2-8% slower than arena1** and times out on more
   files: 64 vs 46 in se, 32 vs 27 in se_lin.
   - Most of the large per-file slowdowns are host noise. The load average was
     about 17 on 20 cores. Seven of the worst files were rerun quietly (2 jobs,
     best of 3), and the 2.3-5x slowdowns disappeared (Sydr predicate_5377:
     0.29 s arena1, 0.24 s arena2).
   - What remains is about 10% on the largest files, the ones that time out in the
     round: minigzip predicate_704 takes 1.40 vs 1.53 s, picorv32 1.20 vs 1.32 s.
3. **Cause candidate: undo journal size.** On minigzip predicate_704,
   `arena-pipeline.peak-undo-bytes` is 19.4 MB for arena1 vs 31.0 MB for arena2.
   - Both engines write about 484k journal records, but an arena2 record was
     64 bytes: it snapshotted the whole 44-byte `node_state`.
   - That happened even when only `dirty` (invalidation), `rep` (class relabel) or
     the version changed. Arena1 records are about 40 bytes.
   - arena2 also does fewer imports (52.6k vs 82.5k) and allocations (2.65G vs
     3.79G).
   - The fix is field-level undo records (`field_undo`, 32-byte records); see
     `ARENA2_PLAN.md` 10.7. It is measured in a2r1 below.

### Round a2r1: field-level undo (2026-12-26)

Same setup as a2r0 (WSL, QF_BV_small, 1376 files, 16 jobs, 2 s, best of 2), `se`
only, after the `field_undo` change. Peak undo on minigzip predicate_704 drops
from 31.0 MB to 15.5 MB (arena1: 19.4 MB).

Quiet rerun (2 jobs, best of 3), arena1 vs arena2 seconds:

| file | arena1 | arena2 | ratio |
|---|---|---|---|
| VexRiscv regch0-30 | 1.106 | 1.176 | 1.06 |
| picorv32 check | 1.192 | 1.273 | 1.07 |
| minigzip predicate_561 | 1.243 | 1.251 | 1.01 |
| minigzip predicate_704 | 1.470 | 1.416 | 0.96 |

Full `se` round (`~/sea/cmp/a2r1_se.csv`):

| tool | ok | timeout | total time |
|---|---|---|---|
| arena | 1335 | 41 | 242.7 s |
| arena2 | 1327 | 49 | 255.4 s |
| simplify | 1292 | 84 | 159.9 s |
| sea_dag | 1308 | 68 | 204.8 s |

| pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---|---|---|---|
| arena2/arena | 1320 | 1.048 | 1.096 | 1.000 | 0 / 10 |
| arena2/simplify | 1251 | 1.380 | 1.270 | 0.419 | 1190 / 46 |
| arena2/sea_dag | 1282 | 1.241 | 1.321 | 0.859 | 1128 / 49 |
| arena/sea_dag | 1289 | 1.193 | 1.204 | 0.861 | 1135 / 49 |

Findings:
1. The journal fix halves arena2's undo footprint and closes the gap on the
   largest file (predicate_704 is now 4% faster than arena1). The timeout gap
   shrinks from 64 vs 46 to 49 vs 41.
2. The full-round ratio did not improve (1.048 vs 1.039). The round ran under
   shared-host load, so per-file ratios above about 1.2x are not reliable; the
   quiet reruns are the better signal and show 0.96-1.07x.
3. Output sizes are unchanged: 10 files are larger under arena2, the same set as
   a2r0. These remain open.

**Scatter plots, arena (x) against arena2 (y).** The rw row compares pure
rewriting (`arena-simplify` against `arena2-simplify`); the others compare the
pipelines. Points above the diagonal are files where arena is faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| rw | ![a2r0 rw arena2 time](sea_mlir_a2r0_rw_arena2_time.png) | ![a2r0 rw arena2 reduction](sea_mlir_a2r0_rw_arena2_reduction.png) | ![a2r0 rw arena2 nodes](sea_mlir_a2r0_rw_arena2_nodes.png) |
| se | ![a2r0 se arena2 time](sea_mlir_a2r0_se_arena2_time.png) | ![a2r0 se arena2 reduction](sea_mlir_a2r0_se_arena2_reduction.png) | ![a2r0 se arena2 nodes](sea_mlir_a2r0_se_arena2_nodes.png) |
| se_lin | ![a2r0 se_lin arena2 time](sea_mlir_a2r0_se_lin_arena2_time.png) | ![a2r0 se_lin arena2 reduction](sea_mlir_a2r0_se_lin_arena2_reduction.png) | ![a2r0 se_lin arena2 nodes](sea_mlir_a2r0_se_lin_arena2_nodes.png) |
| se_lin_la | ![a2r0 se_lin_la arena2 time](sea_mlir_a2r0_se_lin_la_arena2_time.png) | ![a2r0 se_lin_la arena2 reduction](sea_mlir_a2r0_se_lin_la_arena2_reduction.png) | ![a2r0 se_lin_la arena2 nodes](sea_mlir_a2r0_se_lin_la_arena2_nodes.png) |
| se_keep | ![a2r0 se_keep arena2 time](sea_mlir_a2r0_se_keep_arena2_time.png) | ![a2r0 se_keep arena2 reduction](sea_mlir_a2r0_se_keep_arena2_reduction.png) | ![a2r0 se_keep arena2 nodes](sea_mlir_a2r0_se_keep_arena2_nodes.png) |
| se (a2r1) | ![a2r1 se arena2 time](sea_mlir_a2r1_se_arena2_time.png) | ![a2r1 se arena2 reduction](sea_mlir_a2r1_se_arena2_reduction.png) | ![a2r1 se arena2 nodes](sea_mlir_a2r1_se_arena2_nodes.png) |

### Round a2r2: legacy theory rules as arena2's rule source (2026-12-26)

WSL, QF_BV_small (1376 files), `--jobs 18`, 2 s, best of 2. Pipelines `se`,
`se_lin` and `se_lin_la`. Tool `arena2v` is arena2 with
`:arena2_theory_rewriters legacy` (ARENA2_PLAN.md section 14, L-family): every
family, including bv, uses the `src/ast/rewriter` rules, while arena2 keeps its
engine, solve-eqs, linear and lookahead. CSVs:
`C:\smtlib-benchmarks\compare\sea\a2r2_{se,se_lin,se_lin_la}.csv`.

| config | tool | ok | timeout | total time |
|---|---|---:|---:|---:|
| se | arena | 1345 | 31 | 230.9 s |
| se | arena2 | 1344 | 32 | 236.3 s |
| se | arena2v | 1075 | 301 | 326.2 s |
| se | sea_dag | 1325 | 51 | 203.9 s |
| se_lin | arena | 1345 | 31 | 237.4 s |
| se_lin | arena2 | 1345 | 31 | 248.7 s |
| se_lin | arena2v | 1072 | 304 | 311.6 s |
| se_lin | sea_dag | 1328 | 48 | 224.7 s |
| se_lin_la | arena | 1306 | 70 | 221.9 s |
| se_lin_la | arena2 | 1308 | 68 | 223.0 s |
| se_lin_la | arena2v | 1075 | 301 | 327.4 s |
| se_lin_la | sea_dag | 1256 | 120 | 221.6 s |

| config | pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---:|---:|---:|---:|---|
| se | arena2/arena | 1337 | 1.027 | 1.066 | 1.000 | 0 / 10 |
| se | arena2v/arena2 | 1074 | 3.491 | 4.881 | 1.130 | 135 / 417 |
| se | arena2/sea_dag | 1307 | 1.101 | 1.118 | 0.860 | 1147 / 50 |
| se_lin | arena2/arena | 1338 | 1.010 | 1.057 | 1.000 | 3 / 0 |
| se_lin | arena2v/arena2 | 1072 | 3.145 | 4.045 | 1.130 | 105 / 450 |
| se_lin | arena2/sea_dag | 1315 | 1.098 | 1.088 | 0.865 | 1015 / 210 |
| se_lin_la | arena2/arena | 1285 | 0.975 | 0.992 | 1.000 | 12 / 5 |
| se_lin_la | arena2v/arena2 | 1073 | 2.713 | 3.332 | 1.145 | 68 / 485 |
| se_lin_la | arena2/sea_dag | 1236 | 1.083 | 1.079 | 0.868 | 946 / 202 |

Findings:
1. **The legacy bit-vector rules do not suit the arena2 pipelines.**
   - With them, arena2 times out on about 300 of 1376 files, against 31-68 with
     its own rules.
   - On files both complete, it is 2.7-3.5x slower (4-5x on files over 50 ms),
     and the output is 13-15% larger.
   - Likely causes: legacy `bv_rewriter` results such as
     `(= (bvmul #xff b) #xfd)` are not in the solved or linear forms that
     arena2's solve-eqs and `linear_bv` expect, and `BR_REWRITE*` results are
     renormalized in full.
   - This confirms ARENA2_PLAN.md section 15: keep `arena2_bv_rewriter`, and move
     linear solving into solve-eqs (15.4).
2. **arena2 against arena1** is 0.98-1.03x, with identical outputs except a few
   files (10 larger in `se`, the a2r0 set). With 18 workers on the host, per-file
   ratios under about 1.2x are within noise.
3. **arena2 against sea-mlir** is 1.08-1.10x in time, with 13-14% smaller output.
   In `se_lin_la`, arena2 times out on 68 files against sea's 120.

**Scatter plots.** Points above the diagonal are files where the x tool is
faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se: arena (x) vs arena2 | ![a2r2 se time](sea_mlir_a2r2_se_arena2_time.png) | ![a2r2 se reduction](sea_mlir_a2r2_se_arena2_reduction.png) | ![a2r2 se nodes](sea_mlir_a2r2_se_arena2_nodes.png) |
| se: arena2 (x) vs arena2v | ![a2r2 se v time](sea_mlir_a2r2_se_arena2v_time.png) | ![a2r2 se v reduction](sea_mlir_a2r2_se_arena2v_reduction.png) | ![a2r2 se v nodes](sea_mlir_a2r2_se_arena2v_nodes.png) |
| se_lin: arena (x) vs arena2 | ![a2r2 se_lin time](sea_mlir_a2r2_se_lin_arena2_time.png) | ![a2r2 se_lin reduction](sea_mlir_a2r2_se_lin_arena2_reduction.png) | ![a2r2 se_lin nodes](sea_mlir_a2r2_se_lin_arena2_nodes.png) |
| se_lin: arena2 (x) vs arena2v | ![a2r2 se_lin v time](sea_mlir_a2r2_se_lin_arena2v_time.png) | ![a2r2 se_lin v reduction](sea_mlir_a2r2_se_lin_arena2v_reduction.png) | ![a2r2 se_lin v nodes](sea_mlir_a2r2_se_lin_arena2v_nodes.png) |
| se_lin_la: arena (x) vs arena2 | ![a2r2 se_lin_la time](sea_mlir_a2r2_se_lin_la_arena2_time.png) | ![a2r2 se_lin_la reduction](sea_mlir_a2r2_se_lin_la_arena2_reduction.png) | ![a2r2 se_lin_la nodes](sea_mlir_a2r2_se_lin_la_arena2_nodes.png) |
| se_lin_la: arena2 (x) vs arena2v | ![a2r2 se_lin_la v time](sea_mlir_a2r2_se_lin_la_arena2v_time.png) | ![a2r2 se_lin_la v reduction](sea_mlir_a2r2_se_lin_la_arena2v_reduction.png) | ![a2r2 se_lin_la v nodes](sea_mlir_a2r2_se_lin_la_arena2v_nodes.png) |

### Round a2r3: full round after the a2t5-a2t8 arena2 rule changes (2026-12-26)

WSL, QF_BV_small (1376 files), `--jobs 18`, 2 s, best of 2. Pipelines `se`,
`se_lin` and `se_lin_la`; tools `arena`, `arena2`, `arena2v`
(`:arena2_theory_rewriters legacy`) and `sea_dag`.
- This is the WSL part of full measurement round k=5. The theory part is a2t9 in
  `ARENA_THEORY_COMPARE.md`.
- The WSL z3 was rebuilt from the a2t8 sources. CSVs:
  `C:\smtlib-benchmarks\compare\sea\a2r3_{se,se_lin,se_lin_la}.csv`.
- Elapsed time: 473 s, 580 s and 791 s.

| config | tool | ok | timeout | total time |
|---|---|---:|---:|---:|
| se | arena | 1331 | 45 | 217.0 s |
| se | arena2 | 1325 | 51 | 210.2 s |
| se | arena2v | 1073 | 303 | 335.3 s |
| se | sea_dag | 1325 | 51 | 215.5 s |
| se_lin | arena | 1333 | 43 | 240.1 s |
| se_lin | arena2 | 1324 | 52 | 243.1 s |
| se_lin | arena2v | 1000 | 376 | 305.8 s |
| se_lin | sea_dag | 1320 | 56 | 242.4 s |
| se_lin_la | arena | 1214 | 162 | 202.4 s |
| se_lin_la | arena2 | 1200 | 176 | 198.0 s |
| se_lin_la | arena2v | 909 | 467 | 231.0 s |
| se_lin_la | sea_dag | 1149 | 227 | 140.0 s |

| config | pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---:|---:|---:|---:|---|
| se | arena2/arena | 1318 | 0.994 | 1.026 | 1.000 | 0 / 10 |
| se | arena2v/arena2 | 1072 | 3.551 | 4.863 | 1.132 | 137 / 423 |
| se | arena2/sea_dag | 1293 | 1.067 | 1.054 | 0.860 | 1134 / 50 |
| se_lin | arena2/arena | 1313 | 1.051 | 1.097 | 1.000 | 3 / 0 |
| se_lin | arena2v/arena2 | 999 | 2.781 | 3.515 | 1.119 | 105 / 399 |
| se_lin | arena2/sea_dag | 1287 | 1.278 | 1.299 | 0.865 | 994 / 206 |
| se_lin_la | arena2/arena | 1168 | 1.013 | 1.044 | 1.000 | 4 / 3 |
| se_lin_la | arena2v/arena2 | 892 | 2.436 | 2.851 | 1.138 | 68 / 381 |
| se_lin_la | arena2/sea_dag | 1114 | 1.387 | 1.569 | 0.890 | 833 / 197 |

Findings:
1. **This round ran under heavier effective load than a2r2.**
   - Every tool times out more, including the unchanged `sea_dag`: in
     `se_lin_la`, sea 227 against 120, arena1 162 against 70, arena2 176
     against 68.
   - So the absolute numbers and the cross-round comparisons are not
     comparable with a2r2. Only within-round ratios are.
2. **arena2 against arena1** is 0.99-1.05x, against 0.98-1.03x in a2r2.
   - The a2t5-a2t8 changes target arithmetic, chains, `distinct` and option
     lookups, which QF_BV_small hardly exercises.
   - Outputs remain identical except the known 10 `se` files.
   - arena2 times out on 6-14 more files than arena1, all close to the 2 s
     limit.
3. **arena2 against sea-mlir** is 1.07x in `se` and 1.28-1.39x in
   `se_lin`/`se_lin_la` (1.08-1.10x in a2r2), with 11-14% smaller output.
   - `sea_dag` gained relatively under this load. In `se_lin_la`, sea completes
     65 fewer files, so its "both ok" set is easier.
   - The pipeline gap is the solve-eqs/linear/lookahead cost (ARENA2_PLAN.md
     section 15 R1-R2 and section 13 deferred rebuilds), not rewriting.
4. **Legacy bv rules (`arena2v`)** remain 2.4-3.6x slower with 303-467 timeouts,
   confirming a2r2 and section 15's decision to keep arena2's bv rules.

**Scatter plots.** Points above the diagonal are files where the x tool is
faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se: arena (x) vs arena2 | ![a2r3 se arena2 time](sea_mlir_a2r3_se_arena2_time.png) | ![a2r3 se arena2 reduction](sea_mlir_a2r3_se_arena2_reduction.png) | ![a2r3 se arena2 nodes](sea_mlir_a2r3_se_arena2_nodes.png) |
| se: arena2 (x) vs arena2v | ![a2r3 se arena2v time](sea_mlir_a2r3_se_arena2v_time.png) | ![a2r3 se arena2v reduction](sea_mlir_a2r3_se_arena2v_reduction.png) | ![a2r3 se arena2v nodes](sea_mlir_a2r3_se_arena2v_nodes.png) |
| se_lin: arena (x) vs arena2 | ![a2r3 se_lin arena2 time](sea_mlir_a2r3_se_lin_arena2_time.png) | ![a2r3 se_lin arena2 reduction](sea_mlir_a2r3_se_lin_arena2_reduction.png) | ![a2r3 se_lin arena2 nodes](sea_mlir_a2r3_se_lin_arena2_nodes.png) |
| se_lin: arena2 (x) vs arena2v | ![a2r3 se_lin arena2v time](sea_mlir_a2r3_se_lin_arena2v_time.png) | ![a2r3 se_lin arena2v reduction](sea_mlir_a2r3_se_lin_arena2v_reduction.png) | ![a2r3 se_lin arena2v nodes](sea_mlir_a2r3_se_lin_arena2v_nodes.png) |
| se_lin_la: arena (x) vs arena2 | ![a2r3 se_lin_la arena2 time](sea_mlir_a2r3_se_lin_la_arena2_time.png) | ![a2r3 se_lin_la arena2 reduction](sea_mlir_a2r3_se_lin_la_arena2_reduction.png) | ![a2r3 se_lin_la arena2 nodes](sea_mlir_a2r3_se_lin_la_arena2_nodes.png) |
| se_lin_la: arena2 (x) vs arena2v | ![a2r3 se_lin_la arena2v time](sea_mlir_a2r3_se_lin_la_arena2v_time.png) | ![a2r3 se_lin_la arena2v reduction](sea_mlir_a2r3_se_lin_la_arena2v_reduction.png) | ![a2r3 se_lin_la arena2v nodes](sea_mlir_a2r3_se_lin_la_arena2v_nodes.png) |

### Round a2r4: full round after the a2t10-a2t14 arena2 changes (2026-12-26)

WSL, QF_BV_small (1376 files), `--jobs 18` (about 0.3 Windows cores busy
beforehand), 2 s, best of 2. Pipelines `se`, `se_lin` and `se_lin_la`; tools
`arena`, `arena2`, `arena2v` (`:arena2_theory_rewriters legacy`) and `sea_dag`.
- This is the WSL part of full measurement round k=10. The theory part is a2t14
  in `ARENA_THEORY_COMPARE.md`.
- The WSL z3 was rebuilt from the a2t14 sources. CSVs:
  `C:\smtlib-benchmarks\compare\sea\a2r4_{se,se_lin,se_lin_la}.csv`.
- Elapsed time: 509 s, 503 s and 495 s.

| config | tool | ok | timeout | total time |
|---|---|---:|---:|---:|
| se | arena | 1326 | 50 | 213.6 s |
| se | arena2 | 1328 | 48 | 221.7 s |
| se | arena2v | 1045 | 331 | 302.9 s |
| se | sea_dag | 1320 | 56 | 214.6 s |
| se_lin | arena | 1333 | 43 | 226.6 s |
| se_lin | arena2 | 1326 | 50 | 223.6 s |
| se_lin | arena2v | 1060 | 316 | 309.2 s |
| se_lin | sea_dag | 1323 | 53 | 232.0 s |
| se_lin_la | arena | 1320 | 56 | 242.5 s |
| se_lin_la | arena2 | 1324 | 52 | 248.0 s |
| se_lin_la | arena2v | 1071 | 305 | 327.4 s |
| se_lin_la | sea_dag | 1254 | 122 | 220.0 s |

| config | pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---:|---:|---:|---:|---|
| se | arena2/arena | 1313 | 1.009 | 1.039 | 1.000 | 0 / 10 |
| se | arena2v/arena2 | 1044 | 3.440 | 4.654 | 1.132 | 133 / 408 |
| se | arena2/sea_dag | 1292 | 1.089 | 1.071 | 0.859 | 1133 / 50 |
| se_lin | arena2/arena | 1317 | 1.009 | 1.045 | 1.000 | 3 / 0 |
| se_lin | arena2v/arena2 | 1060 | 3.165 | 4.216 | 1.132 | 104 / 447 |
| se_lin | arena2/sea_dag | 1291 | 1.065 | 1.046 | 0.866 | 991 / 209 |
| se_lin_la | arena2/arena | 1312 | 0.975 | 0.995 | 1.000 | 13 / 6 |
| se_lin_la | arena2v/arena2 | 1071 | 2.645 | 3.296 | 1.145 | 68 / 489 |
| se_lin_la | arena2/sea_dag | 1242 | 1.082 | 1.079 | 0.866 | 948 / 206 |

Findings:
1. **The load was lighter than in a2r3.**
   - `sea_dag` timed out on 122 files in `se_lin_la`, against 227 in a2r3;
     arena1 on 56 (162) and arena2 on 52 (176).
   - Cross-round comparisons therefore again carry a load difference. Use the
     within-round ratios.
2. **arena2 against arena1** is 0.98-1.01x (a2r3: 0.99-1.05x), with outputs
   identical except the known 10 `se` files and 19 `se_lin_la` files.
   - In `se_lin_la`, arena2 now times out on fewer files than arena1 (52 against
     56).
   - The a2t10-a2t14 changes target arithmetic (monomials, linear children,
     difference chains, collect buffers) and option lookups, which QF_BV_small
     hardly exercises. So parity is expected.
3. **arena2 against sea-mlir** is 1.07-1.09x in all three pipelines (a2r3:
   1.07-1.39x under heavier load; a2r2: 1.08-1.10x), with 13-14% smaller output.
   - The remaining gap is solve-eqs/linear/lookahead cost (section 15 R1-R2,
     section 13), not rewriting.
4. **Legacy bv rules (`arena2v`)** remain 2.6-3.4x slower, with 305-331
   timeouts.

**Scatter plots.** Points above the diagonal are files where the x tool is
faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se: arena (x) vs arena2 | ![a2r4 se arena2 time](sea_mlir_a2r4_se_arena2_time.png) | ![a2r4 se arena2 reduction](sea_mlir_a2r4_se_arena2_reduction.png) | ![a2r4 se arena2 nodes](sea_mlir_a2r4_se_arena2_nodes.png) |
| se: arena2 (x) vs arena2v | ![a2r4 se arena2v time](sea_mlir_a2r4_se_arena2v_time.png) | ![a2r4 se arena2v reduction](sea_mlir_a2r4_se_arena2v_reduction.png) | ![a2r4 se arena2v nodes](sea_mlir_a2r4_se_arena2v_nodes.png) |
| se_lin: arena (x) vs arena2 | ![a2r4 se_lin arena2 time](sea_mlir_a2r4_se_lin_arena2_time.png) | ![a2r4 se_lin arena2 reduction](sea_mlir_a2r4_se_lin_arena2_reduction.png) | ![a2r4 se_lin arena2 nodes](sea_mlir_a2r4_se_lin_arena2_nodes.png) |
| se_lin: arena2 (x) vs arena2v | ![a2r4 se_lin arena2v time](sea_mlir_a2r4_se_lin_arena2v_time.png) | ![a2r4 se_lin arena2v reduction](sea_mlir_a2r4_se_lin_arena2v_reduction.png) | ![a2r4 se_lin arena2v nodes](sea_mlir_a2r4_se_lin_arena2v_nodes.png) |
| se_lin_la: arena (x) vs arena2 | ![a2r4 se_lin_la arena2 time](sea_mlir_a2r4_se_lin_la_arena2_time.png) | ![a2r4 se_lin_la arena2 reduction](sea_mlir_a2r4_se_lin_la_arena2_reduction.png) | ![a2r4 se_lin_la arena2 nodes](sea_mlir_a2r4_se_lin_la_arena2_nodes.png) |
| se_lin_la: arena2 (x) vs arena2v | ![a2r4 se_lin_la arena2v time](sea_mlir_a2r4_se_lin_la_arena2v_time.png) | ![a2r4 se_lin_la arena2v reduction](sea_mlir_a2r4_se_lin_la_arena2v_reduction.png) | ![a2r4 se_lin_la arena2v nodes](sea_mlir_a2r4_se_lin_la_arena2v_nodes.png) |

### Round a2r5: full round after the a2t15-a2t19 arena2 changes (2026-12-27)

WSL, QF_BV_small (1376 files), `--jobs 18` (about 1.4 Windows cores busy
beforehand), 2 s, best of 2. Pipelines `se`, `se_lin` and `se_lin_la`; tools
`arena`, `arena2`, `arena2v` (`:arena2_theory_rewriters legacy`) and `sea_dag`.
- This is the WSL part of full measurement round k=15. The theory part is a2t19
  in `ARENA_THEORY_COMPARE.md`.
- The WSL z3 was rebuilt from the a2t19 sources. CSVs:
  `C:\smtlib-benchmarks\compare\sea\a2r5_{se,se_lin,se_lin_la}.csv`.
- Elapsed time: 490 s, 507 s and 519 s; 33,024 runs.

| config | tool | ok | timeout | total time |
|---|---|---:|---:|---:|
| se | arena | 1326 | 50 | 211.2 s |
| se | arena2 | 1325 | 51 | 211.3 s |
| se | arena2v | 1043 | 333 | 304.0 s |
| se | sea_dag | 1330 | 46 | 225.3 s |
| se_lin | arena | 1328 | 48 | 223.3 s |
| se_lin | arena2 | 1323 | 53 | 215.2 s |
| se_lin | arena2v | 1068 | 308 | 314.2 s |
| se_lin | sea_dag | 1318 | 58 | 217.3 s |
| se_lin_la | arena | 1322 | 54 | 245.5 s |
| se_lin_la | arena2 | 1325 | 51 | 249.2 s |
| se_lin_la | arena2v | 1067 | 309 | 316.3 s |
| se_lin_la | sea_dag | 1259 | 117 | 236.5 s |

| config | pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---:|---:|---:|---:|---|
| se | arena2/arena | 1314 | 0.978 | 0.995 | 1.000 | 0 / 10 |
| se | arena2v/arena2 | 1041 | 3.421 | 4.637 | 1.129 | 133 / 403 |
| se | arena2/sea_dag | 1297 | 1.068 | 1.050 | 0.859 | 1139 / 50 |
| se_lin | arena2/arena | 1311 | 0.984 | 1.005 | 1.000 | 3 / 0 |
| se_lin | arena2v/arena2 | 1068 | 3.143 | 4.094 | 1.131 | 104 / 451 |
| se_lin | arena2/sea_dag | 1286 | 1.075 | 1.039 | 0.865 | 990 / 208 |
| se_lin_la | arena2/arena | 1310 | 0.961 | 0.978 | 1.000 | 13 / 6 |
| se_lin_la | arena2v/arena2 | 1066 | 2.637 | 3.300 | 1.145 | 68 / 488 |
| se_lin_la | arena2/sea_dag | 1249 | 1.061 | 1.029 | 0.866 | 956 / 204 |

Findings:
1. **arena2 against arena1 is 0.96-0.98x** (a2r4: 0.98-1.01x), with outputs
   identical except the known 10 `se` and 19 `se_lin_la` files.
   - The a2t15-a2t19 changes target `distinct`, root import, junctions and
     difference bounds. Only root import and junctions also apply to bit-vector
     goals, which may account for the small gain.
2. **arena2 against sea-mlir is 1.06-1.08x** (a2r4: 1.07-1.09x), with 13-14%
   smaller output. Over 50 ms it is 1.03-1.05x.
   - The remaining gap is solve-eqs/linear/lookahead cost (section 15 R1-R2,
     section 13), not rewriting.
3. **Legacy bv rules (`arena2v`)** remain 2.6-3.4x slower, with 308-333
   timeouts.

**Scatter plots.** Points above the diagonal are files where the x tool is
faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se: arena (x) vs arena2 | ![a2r5 se arena2 time](sea_mlir_a2r5_se_arena2_time.png) | ![a2r5 se arena2 reduction](sea_mlir_a2r5_se_arena2_reduction.png) | ![a2r5 se arena2 nodes](sea_mlir_a2r5_se_arena2_nodes.png) |
| se: arena2 (x) vs arena2v | ![a2r5 se arena2v time](sea_mlir_a2r5_se_arena2v_time.png) | ![a2r5 se arena2v reduction](sea_mlir_a2r5_se_arena2v_reduction.png) | ![a2r5 se arena2v nodes](sea_mlir_a2r5_se_arena2v_nodes.png) |
| se_lin: arena (x) vs arena2 | ![a2r5 se_lin arena2 time](sea_mlir_a2r5_se_lin_arena2_time.png) | ![a2r5 se_lin arena2 reduction](sea_mlir_a2r5_se_lin_arena2_reduction.png) | ![a2r5 se_lin arena2 nodes](sea_mlir_a2r5_se_lin_arena2_nodes.png) |
| se_lin: arena2 (x) vs arena2v | ![a2r5 se_lin arena2v time](sea_mlir_a2r5_se_lin_arena2v_time.png) | ![a2r5 se_lin arena2v reduction](sea_mlir_a2r5_se_lin_arena2v_reduction.png) | ![a2r5 se_lin arena2v nodes](sea_mlir_a2r5_se_lin_arena2v_nodes.png) |
| se_lin_la: arena (x) vs arena2 | ![a2r5 se_lin_la arena2 time](sea_mlir_a2r5_se_lin_la_arena2_time.png) | ![a2r5 se_lin_la arena2 reduction](sea_mlir_a2r5_se_lin_la_arena2_reduction.png) | ![a2r5 se_lin_la arena2 nodes](sea_mlir_a2r5_se_lin_la_arena2_nodes.png) |
| se_lin_la: arena2 (x) vs arena2v | ![a2r5 se_lin_la arena2v time](sea_mlir_a2r5_se_lin_la_arena2v_time.png) | ![a2r5 se_lin_la arena2v reduction](sea_mlir_a2r5_se_lin_la_arena2v_reduction.png) | ![a2r5 se_lin_la arena2v nodes](sea_mlir_a2r5_se_lin_la_arena2v_nodes.png) |

### Round a2r6: full round k=20 after the a2t20-a2t23 arena2 changes (2026-12-27)

WSL, QF_BV_small (1376 files), `--jobs 18`, 2 s, best of 2. Pipelines `se`, `se_lin` and
`se_lin_la`; tools `arena`, `arena2`, `arena2v` (`:arena2_theory_rewriters legacy`) and
`sea_dag`.
- This is the WSL part of full measurement round k=20. The theory part is a2t24 in
  `ARENA_THEORY_COMPARE.md`.
- The WSL z3 was rebuilt from the a2t23 sources (`files/wsl_a2r6.sh`). CSVs:
  `C:\smtlib-benchmarks\compare\sea\a2r6_{se,se_lin,se_lin_la}.csv`.
- Elapsed time: 809 s, 832 s and 915 s (a2r5: 490, 507 and 519 s); 33,024 runs.

**Host contention: absolute times and comparisons against sea-mlir are not reliable in
this round.**
- Every tool lost time together, including the external `sea_dag` baseline. Its
  timeouts rose from 46/58/117 to 111/135/233, and arena1's `se` timeouts from 50 to 98.
- The Windows side showed only about 2 busy cores before the timing phase. The extra
  load came from outside this run, on a shared host.
- Comparisons between z3 tools that ran in the same slot (arena2 against arena1)
  remain usable. Keep **a2r5 as the WSL baseline for arena2 against sea**, and repeat
  the run when the host is quiet.

| config | tool | ok | timeout | total time |
|---|---|---:|---:|---:|
| se | arena | 1278 | 98 | 218.0 s |
| se | arena2 | 1278 | 98 | 221.4 s |
| se | arena2v | 923 | 453 | 261.0 s |
| se | sea_dag | 1265 | 111 | 197.9 s |
| se_lin | arena | 1262 | 114 | 226.9 s |
| se_lin | arena2 | 1246 | 130 | 222.4 s |
| se_lin | arena2v | 919 | 457 | 249.8 s |
| se_lin | sea_dag | 1241 | 135 | 201.9 s |
| se_lin_la | arena | 1223 | 153 | 221.7 s |
| se_lin_la | arena2 | 1210 | 166 | 206.2 s |
| se_lin_la | arena2v | 908 | 468 | 255.0 s |
| se_lin_la | sea_dag | 1143 | 233 | 140.0 s |

| config | pair (B/A) | both | time gm | gm >50 ms | node gm | B smaller / larger |
|---|---|---:|---:|---:|---:|---|
| se | arena2/arena | 1248 | 1.009 | 1.050 | 1.000 | 0 / 10 |
| se | arena2v/arena2 | 919 | 3.106 | 3.950 | 1.126 | 116 / 350 |
| se | arena2/sea_dag | 1213 | 1.330 | 1.315 | 0.865 | 1057 / 50 |
| se_lin | arena2/arena | 1211 | 0.978 | 0.986 | 1.000 | 3 / 0 |
| se_lin | arena2v/arena2 | 909 | 2.998 | 3.746 | 1.132 | 91 / 381 |
| se_lin | arena2/sea_dag | 1181 | 1.270 | 1.332 | 0.872 | 899 / 195 |
| se_lin_la | arena2/arena | 1166 | 0.979 | 1.006 | 1.000 | 6 / 3 |
| se_lin_la | arena2v/arena2 | 885 | 2.466 | 2.870 | 1.134 | 68 / 376 |
| se_lin_la | arena2/sea_dag | 1115 | 1.351 | 1.466 | 0.893 | 833 / 197 |

Findings:
1. **arena2 against arena1 is 0.98-1.01x** (a2r5: 0.96-0.98x), with the same outputs
   except the known 10 `se` files and a few `se_lin`/`se_lin_la` files.
   - The a2t20-a2t23 changes target arithmetic and junctions and do not touch
     bit-vector rules, so parity is expected. The slight loss in `se` is within
     the contention noise.
2. **arena2 against sea-mlir is 1.27-1.35x** (a2r5: 1.06-1.08x). This is not a
   regression: arena1 against sea moved the same way, 1.09-1.11x to 1.30-1.38x.
   Contention slowed the z3 runs more than sea's. Output stays 11-14% smaller
   than sea's.
3. **The legacy bv rules (`arena2v`)** remain 2.5-3.1x slower than arena2.

**Scatter plots.** Points above the diagonal are files where the x tool is
faster.

| config | time | relative reduction / expansion | nodes after |
|---|---|---|---|
| se: arena (x) vs arena2 | ![a2r6 se arena2 time](sea_mlir_a2r6_se_arena2_time.png) | ![a2r6 se arena2 reduction](sea_mlir_a2r6_se_arena2_reduction.png) | ![a2r6 se arena2 nodes](sea_mlir_a2r6_se_arena2_nodes.png) |
| se: arena2 (x) vs arena2v | ![a2r6 se arena2v time](sea_mlir_a2r6_se_arena2v_time.png) | ![a2r6 se arena2v reduction](sea_mlir_a2r6_se_arena2v_reduction.png) | ![a2r6 se arena2v nodes](sea_mlir_a2r6_se_arena2v_nodes.png) |
| se_lin: arena (x) vs arena2 | ![a2r6 se_lin arena2 time](sea_mlir_a2r6_se_lin_arena2_time.png) | ![a2r6 se_lin arena2 reduction](sea_mlir_a2r6_se_lin_arena2_reduction.png) | ![a2r6 se_lin arena2 nodes](sea_mlir_a2r6_se_lin_arena2_nodes.png) |
| se_lin: arena2 (x) vs arena2v | ![a2r6 se_lin arena2v time](sea_mlir_a2r6_se_lin_arena2v_time.png) | ![a2r6 se_lin arena2v reduction](sea_mlir_a2r6_se_lin_arena2v_reduction.png) | ![a2r6 se_lin arena2v nodes](sea_mlir_a2r6_se_lin_arena2v_nodes.png) |
| se_lin_la: arena (x) vs arena2 | ![a2r6 se_lin_la arena2 time](sea_mlir_a2r6_se_lin_la_arena2_time.png) | ![a2r6 se_lin_la arena2 reduction](sea_mlir_a2r6_se_lin_la_arena2_reduction.png) | ![a2r6 se_lin_la arena2 nodes](sea_mlir_a2r6_se_lin_la_arena2_nodes.png) |
| se_lin_la: arena2 (x) vs arena2v | ![a2r6 se_lin_la arena2v time](sea_mlir_a2r6_se_lin_la_arena2v_time.png) | ![a2r6 se_lin_la arena2v reduction](sea_mlir_a2r6_se_lin_la_arena2v_reduction.png) | ![a2r6 se_lin_la arena2v nodes](sea_mlir_a2r6_se_lin_la_arena2v_nodes.png) |

## a2r7 (2026-12-27): full round k=25, partial (se and se_lin; se_lin_la abandoned)

The t29 source (default outputs equal t27) was built in WSL.
- QF_BV_small, 1,376 files, tools arena, arena2, arena2v (legacy rules) and sea_dag;
  reps 2, jobs 16.
- `se` took 516 s and `se_lin` about 600 s.
- `se_lin_la` was stopped partway at the user's request to wrap up performance testing.
  No CSV was written, so a2r5 remains its baseline.

| config | arena ok/timeout | arena2 ok/timeout | sea ok/timeout | arena2/arena time | arena2/sea time | arena2/sea nodes |
|---|---|---|---|---:|---:|---:|
| se | 1352 / 24 | 1352 / 24 | 1336 / 40 | 0.994 | 1.078 | 0.860 |
| se_lin | 1356 / 20 | 1357 / 19 | 1332 / 44 | 0.999 | 1.199 | 0.864 |

- The host was quieter than in a2r6: timeouts fell from 98 to 24 in `se`, while sea's
  own fell from 111 to 40.
- arena2 and arena1 are level, with identical nodes except 10 larger and 3 smaller files.
- arena2/sea in `se` is 1.078 (a2r5: 1.068) on time. Output is 14% smaller.
- The `se_lin` geometric mean of 1.199 is driven by small files: over 50 ms it is 1.055
  (a2r5: 1.039).
- arena2v (legacy rules) is 3.1-3.6x slower than arena2 with 13% more nodes, as in
  earlier rounds.
- CSVs: `compare\sea\a2r7_se.csv`, `a2r7_se_lin.csv`. No plots were generated for this
  partial round.

## a2r8 (2026-12-28): arena2 against sea-mlir after N7-N8.8

WSL, QF_BV_small (1,376 files), 2 s timeout, best of 2, `--jobs 16`; tools `arena2` and `sea_dag`.
- arena1 (`arena-pipeline`) was retired in N7, and the working-tree harness has no `arena2v` column, so this round compares arena2 with sea-mlir only.
- The WSL z3 was rebuilt from the current sources (`files/wsl_a2r8_build.sh`: ninja 2 min 28 s, z3 sha256 `64a0e021692c1657`). These sources equal the Windows t75 binary: N8.1-N8.7 included, N8.8 reverted.
- Run with `files/wsl_a2r8.sh`. Elapsed time: 436 s, 433 s and 339 s (8,256 runs). The host was quiet: 14% Windows CPU at the start, WSL freshly booted, no other jobs.
- CSVs: `C:\smtlib-benchmarks\compare\sea\a2r8_{se,se_lin,se_lin_la}.csv`.

| config | arena2 ok / timeout | sea ok / timeout | both | time gm | gm >50 ms | node gm | arena2 smaller / larger | summed nodes arena2 / sea |
|---|---|---|---:|---:|---:|---:|---|---|
| se | 1347 / 29 | 1336 / 40 | 1321 | 1.220 | 1.028 | 0.859 | 1159 / 50 | 22.24M / 24.79M |
| se_lin | 1348 / 28 | 1329 / 47 | 1316 | 1.232 | 1.017 | 0.864 | 1015 / 210 | 22.08M / 24.09M |
| se_lin_la | 1328 / 48 | 1257 / 119 | 1248 | 1.258 | 1.055 | 0.868 | 953 / 207 | 18.83M / 20.17M |

Time and node ratios are arena2/sea_dag geometric means over the files both tools complete. Summed nodes are over files with both counts; the input sums are 27.81M, 27.64M and 22.38M.

Against the a2r5 baseline (arena2/sea time 1.068 / 1.075 / 1.061, over 50 ms 1.050 / 1.039 / 1.029, nodes 0.859 / 0.865 / 0.866):
1. **Output size is unchanged.** It is 13-14% smaller than sea's (node gm 0.859-0.868), with the same smaller/larger counts as before.
2. **Timeouts fell** from 51/53/51 to 29/28/48. sea's own timeouts (40/47/119) show that part of this is a quieter host.
3. **Files over 50 ms improved** in `se` and `se_lin` (1.028 and 1.017, from 1.050 and 1.039); `se_lin_la` is level at 1.055. Per file against a2r5, arena2 is 0.86-0.95x there while sea moved 0.87-0.98x, so the gain is partly the host.
4. **The overall geometric mean worsened** (1.22-1.26, from 1.06-1.08). The cause is a fixed cost on tiny files, not rewriting.

Each tool's own time, a2r8 against a2r5 (geometric mean per file), banded by the a2r5 time:

| config | tool | < 5 ms | 5-50 ms | > 50 ms |
|---|---|---:|---:|---:|
| se | arena2 | 2.444 (216) | 0.919 (570) | 0.856 (534) |
| se | sea_dag | 1.018 (214) | 0.878 (604) | 0.871 (508) |
| se_lin | arena2 | 2.440 (204) | 1.021 (580) | 0.932 (535) |
| se_lin | sea_dag | 1.007 (215) | 0.947 (607) | 0.978 (493) |
| se_lin_la | arena2 | 2.432 (200) | 1.029 (512) | 0.949 (601) |
| se_lin_la | sea_dag | 0.982 (203) | 0.933 (586) | 0.936 (450) |

The regression is real and local to arena2.
- The worst files are wide bit-vectors: `pspace_shift1add.*` (29,940-bit and similar, 9 input nodes) and `log-slicing_bvadd_29740`. They went from 0.4-0.6 ms to 15-23 ms.
- Bisecting the staged Windows binaries (per `apply` of the `se` pipeline on `pspace_shift1add.29940`, 40 applies in one session): t29 0.45 ms, t66 0.30, **t67 1.78**, t68-t75 1.30-1.72. The jump is N8.1 (linear solve-eqs). On t75, `:arena_solve_eqs_linear false` restores 0.45 ms.
- Cause: the linear form reduced every bit-vector coefficient modulo 2^w and computed the modular inverse with an extended gcd against 2^w. A -1 coefficient became 2^w - 1, so a 29,940-bit equation meant arithmetic and gcd on 30,000-bit numbers for every candidate.
- Fix (N8.9, t81): coefficients are kept as the residue of least magnitude, and 2^w is built only for coefficients that large; the inverse of +-1 is itself. See the a2r9 round below for the effect.

By arena2/sea time band in a2r8 (band from the slower tool's time): under 5 ms arena2 is 0.82-0.89x (faster), 5-50 ms 1.53-1.65x and over 50 ms 1.02-1.06x. The 5-50 ms band is where arena2 still loses most, by fixed per-goal cost (pipeline setup, solve-eqs and the no-expand guard). The wide-vector files above fall in it because of the added 15-20 ms.

**Scatter plots.** sea_dag is on x and arena2 on y. Points above the diagonal are files where sea is faster or reduces more; red points time out on one side only.

| config | time | relative reduction (nodes_out / nodes_in) | nodes after |
|---|---|---|---|
| se | ![a2r8 se time](sea_mlir_a2r8_se_sea_arena2_time.png) | ![a2r8 se reduction](sea_mlir_a2r8_se_sea_arena2_reduction.png) | ![a2r8 se nodes](sea_mlir_a2r8_se_sea_arena2_nodes.png) |
| se_lin | ![a2r8 se_lin time](sea_mlir_a2r8_se_lin_sea_arena2_time.png) | ![a2r8 se_lin reduction](sea_mlir_a2r8_se_lin_sea_arena2_reduction.png) | ![a2r8 se_lin nodes](sea_mlir_a2r8_se_lin_sea_arena2_nodes.png) |
| se_lin_la | ![a2r8 se_lin_la time](sea_mlir_a2r8_se_lin_la_sea_arena2_time.png) | ![a2r8 se_lin_la reduction](sea_mlir_a2r8_se_lin_la_sea_arena2_reduction.png) | ![a2r8 se_lin_la nodes](sea_mlir_a2r8_se_lin_la_sea_arena2_nodes.png) |

## a2r9 (2026-12-28): arena2 against sea-mlir after the N8.9 fix

Setup as in a2r8: WSL, QF_BV_small (1,376 files), 2 s timeout, best of 2, `--jobs 16`, tools `arena2` and `sea_dag`.
- The WSL z3 was rebuilt with N8.9 (`files/wsl_a2r9.sh`: incremental, 5.2 s, sha256 `4501643202e81498`); its sources equal the Windows t81 binary.
- Elapsed time: 441 s, 434 s and 336 s. WSL was freshly booted (load 0.6).
- CSVs: `C:\smtlib-benchmarks\compare\sea\a2r9_{se,se_lin,se_lin_la}.csv`.

| config | arena2 ok / timeout | sea ok / timeout | both | time gm | gm >50 ms | node gm | arena2 smaller / larger | summed nodes arena2 / sea |
|---|---|---|---:|---:|---:|---:|---|---|
| se | 1348 / 28 | 1328 / 48 | 1316 | 1.078 | 1.036 | 0.859 | 1154 / 50 | 22.12M / 24.64M |
| se_lin | 1353 / 23 | 1326 / 50 | 1321 | 1.077 | 1.020 | 0.864 | 1020 / 210 | 22.33M / 24.34M |
| se_lin_la | 1333 / 43 | 1277 / 99 | 1271 | 1.080 | 1.020 | 0.862 | 972 / 210 | 20.30M / 21.92M |

The input sums are 27.65M, 27.86M and 24.63M nodes.

Across rounds (arena2/sea_dag geometric means):

| config | measure | a2r5 | a2r7 | a2r8 | a2r9 |
|---|---|---:|---:|---:|---:|
| se | time | 1.068 | 1.078 | 1.220 | 1.078 |
| se | time >50 ms | 1.050 | 1.046 | 1.028 | 1.036 |
| se | nodes | 0.859 | 0.860 | 0.859 | 0.859 |
| se_lin | time | 1.075 | 1.199 | 1.232 | 1.077 |
| se_lin | time >50 ms | 1.039 | 1.055 | 1.017 | 1.020 |
| se_lin | nodes | 0.865 | 0.864 | 0.864 | 0.864 |
| se_lin_la | time | 1.061 | - | 1.258 | 1.080 |
| se_lin_la | time >50 ms | 1.029 | - | 1.055 | 1.020 |
| se_lin_la | nodes | 0.866 | - | 0.868 | 0.862 |

Each tool's own time, a2r9 against a2r5 (geometric mean per file, banded by the a2r5 time):

| config | tool | < 5 ms | 5-50 ms | > 50 ms |
|---|---|---:|---:|---:|
| se | arena2 | 1.031 (216) | 0.895 (570) | 0.884 (535) |
| se | sea_dag | 0.995 (214) | 0.886 (604) | 0.908 (501) |
| se_lin | arena2 | 0.966 (204) | 0.943 (580) | 0.921 (538) |
| se_lin | sea_dag | 0.978 (215) | 0.930 (607) | 0.954 (492) |
| se_lin_la | arena2 | 1.011 (200) | 0.968 (512) | 0.919 (603) |
| se_lin_la | sea_dag | 0.992 (203) | 0.914 (586) | 0.923 (462) |

Findings:
1. **The N8.9 fix removes the a2r8 regression.**
   - Under 5 ms, arena2 is back to 0.97-1.03x its a2r5 time (a2r8: 2.43-2.44x).
   - The overall geometric mean returns to 1.077-1.080.
   - arena2's node counts are identical to a2r8 on every file both rounds complete (1,338, 1,345 and 1,320 files), as the exact check predicted.
2. **On files over 50 ms, arena2 is 1.02-1.04x sea**, better than a2r5 (1.03-1.05x). Against its own a2r5 times arena2 is 0.88-0.92x while sea moved 0.91-0.95x, so a few percent of this is N3b-N8 work and the rest the host.
3. **arena2 times out less than sea**: 28/23/43 against 48/50/99. In `se_lin_la`, sea alone times out on 62 files and arena2 alone on 6.
4. **Output is 13.6-14.1% smaller than sea's** (node gm 0.859-0.864), unchanged since a2r5. arena2 is smaller on 972-1,154 files and larger on 50-210.
5. **By arena2/sea time band in a2r9** (band from the slower tool's time): under 5 ms arena2 is 0.65x (faster), 5-50 ms 1.33-1.41x, over 50 ms 1.02-1.04x. The remaining gap is the per-goal fixed cost on 5-50 ms files (pipeline setup, solve-eqs passes, no-expand guard), not rewriting of large inputs.

**Scatter plots.** sea_dag is on x and arena2 on y. Points above the diagonal are files where sea is faster or reduces more; red points time out on one side only.

| config | time | relative reduction (nodes_out / nodes_in) | nodes after |
|---|---|---|---|
| se | ![a2r9 se time](sea_mlir_a2r9_se_sea_arena2_time.png) | ![a2r9 se reduction](sea_mlir_a2r9_se_sea_arena2_reduction.png) | ![a2r9 se nodes](sea_mlir_a2r9_se_sea_arena2_nodes.png) |
| se_lin | ![a2r9 se_lin time](sea_mlir_a2r9_se_lin_sea_arena2_time.png) | ![a2r9 se_lin reduction](sea_mlir_a2r9_se_lin_sea_arena2_reduction.png) | ![a2r9 se_lin nodes](sea_mlir_a2r9_se_lin_sea_arena2_nodes.png) |
| se_lin_la | ![a2r9 se_lin_la time](sea_mlir_a2r9_se_lin_la_sea_arena2_time.png) | ![a2r9 se_lin_la reduction](sea_mlir_a2r9_se_lin_la_sea_arena2_reduction.png) | ![a2r9 se_lin_la nodes](sea_mlir_a2r9_se_lin_la_sea_arena2_nodes.png) |

## a2r10 (2026-12-28): arena, legacy simplify and sea-mlir after N9.2 and the rename

Same setup as a2r9 (WSL, QF_BV_small, 1,376 files, 2 s timeout, best of 2, `--jobs 16`), with two changes:
- z3 runs two tools, `arena` and `simplify` (`--tools arena,simplify`), so each table compares three pairs: arena against sea, simplify against sea and simplify against arena.
- A fourth configuration, `rw` (no `--config`), compares rewriting alone: `arena-simplify` against `simplify` and sea's rewriting without features.

The z3 config strings are those of `scripts/sea_mlir_compare.py`. arena is `arena-pipeline` with the configuration's options (`arena-simplify` in `rw`); simplify is `(then simplify solve-eqs)` (`simplify` in `rw`).
- The WSL z3 was rebuilt from commit 74c571917 (N9.2 plus the arena2-to-arena rename; `files/wsl_a2r10.sh`, incremental 51.9 s, sha256 `1f3f247662da0ecc`).
- Elapsed: se 461 s, se_lin 461 s, se_lin_la 417 s, rw 262 s. WSL was freshly booted.
- CSVs: `C:\smtlib-benchmarks\compare\sea\a2r10_{rw,se,se_lin,se_lin_la}.csv`.

Columns: "y / x" is the ratio of the first tool to the second, so below 1 means the first tool is faster or smaller. The ok / timeout counts are for y and x. Time bands are by the slower tool's time (<5 ms / 5-50 ms / >50 ms). Node counts are the geometric mean of y/x nodes, the number of files where y is smaller / larger, and summed nodes, all over files both tools complete.

| config | y / x | y ok / timeout | x ok / timeout | both | time gm | gm >50 ms (files) | bands | node gm | y smaller / larger | summed nodes y / x |
|---|---|---|---|---:|---:|---:|---|---:|---|---|
| rw | arena / sea | 1376 / 0 | 1341 / 35 | 1340 | 0.493 | 0.365 (451) | 0.55 / 0.60 / 0.37 | 0.854 | 1045 / 78 | 25.59M / 29.16M |
| rw | simplify / sea | 1372 / 4 | 1341 / 35 | 1338 | 0.461 | 0.441 (473) | 0.47 / 0.48 / 0.44 | 1.282 | 236 / 1001 | 43.25M / 29.19M |
| rw | simplify / arena | 1372 / 4 | 1376 / 0 | 1371 | 0.936 | 1.245 (403) | 0.78 / 0.87 / 1.24 | 1.492 | 43 / 1225 | 45.44M / 27.40M |
| se | arena / sea | 1352 / 24 | 1329 / 47 | 1311 | 0.974 | 0.921 (478) | 0.65 / 1.16 / 0.92 | 0.859 | 1157 / 50 | 23.29M / 25.84M |
| se | simplify / sea | 1321 / 55 | 1329 / 47 | 1271 | 0.806 | 1.015 (613) | 0.55 / 0.69 / 1.02 | 2.143 | 243 / 1017 | 53.24M / 22.54M |
| se | simplify / arena | 1321 / 55 | 1352 / 24 | 1297 | 0.819 | 0.993 (620) | 0.79 / 0.65 / 0.99 | 2.476 | 46 / 1239 | 54.21M / 20.76M |
| se_lin | arena / sea | 1354 / 22 | 1331 / 45 | 1316 | 1.017 | 0.931 (515) | 0.68 / 1.27 / 0.93 | 0.864 | 1023 / 210 | 22.47M / 24.52M |
| se_lin | simplify / sea | 1319 / 57 | 1331 / 45 | 1273 | 0.743 | 0.939 (627) | 0.53 / 0.62 / 0.94 | 2.143 | 243 / 1019 | 52.71M / 22.41M |
| se_lin | simplify / arena | 1319 / 57 | 1354 / 22 | 1299 | 0.724 | 0.876 (660) | 0.73 / 0.55 / 0.88 | 2.462 | 42 / 1240 | 53.46M / 20.89M |
| se_lin_la | arena / sea | 1333 / 43 | 1254 / 122 | 1238 | 1.022 | 0.947 (523) | 0.68 / 1.29 / 0.95 | 0.869 | 947 / 208 | 18.62M / 19.89M |
| se_lin_la | simplify / sea | 1319 / 57 | 1254 / 122 | 1199 | 0.676 | 0.827 (578) | 0.50 / 0.59 / 0.83 | 2.229 | 219 / 969 | 47.76M / 18.51M |
| se_lin_la | simplify / arena | 1319 / 57 | 1333 / 43 | 1279 | 0.625 | 0.686 (703) | 0.74 / 0.50 / 0.69 | 2.518 | 39 / 1223 | 52.36M / 19.76M |

The summed input is 33.00M nodes over all 1,376 files. The simplify tactic is the same in the three feature configurations, so its rows differ only by noise and by which files the other tool completes.

Each tool's own time, a2r10 against a2r9 (geometric mean per file, banded by the a2r9 time; arena is arena2 in a2r9):

| config | tool | < 5 ms | 5-50 ms | > 50 ms |
|---|---|---:|---:|---:|
| se | arena | 0.993 (216) | 0.825 (617) | 0.856 (510) |
| se | sea_dag | 1.004 (228) | 0.951 (618) | 0.960 (477) |
| se_lin | arena | 1.008 (211) | 0.887 (597) | 0.907 (542) |
| se_lin | sea_dag | 0.972 (222) | 0.946 (608) | 1.005 (495) |
| se_lin_la | arena | 0.982 (199) | 0.891 (515) | 0.907 (606) |
| se_lin_la | sea_dag | 0.962 (211) | 0.985 (602) | 0.973 (435) |

Findings:
1. **arena is now level with sea on time with solve-eqs** (gm 0.974 / 1.017 / 1.022; a2r9 1.078 / 1.077 / 1.080) and faster above 50 ms (0.92-0.95; a2r9 1.02-1.04).
   - Against its own a2r9 times arena is 0.83-0.89x on 5-50 ms files and 0.86-0.91x above 50 ms, while sea moved 0.95-0.99x. That difference is N9.1/N9.2 (sharing-trial index and solve-eqs bookkeeping); the host moved a few percent, as before.
   - The 5-50 ms band remains arena's weak spot: 1.16-1.29x sea (a2r9 1.33-1.41x).
2. **arena's output is unchanged.** Node counts equal a2r9 on every se and se_lin file both rounds complete (1,343 and 1,350). In se_lin_la, 22 files differ by a few nodes (Sydr predicate and float_sqrt). This is query lookahead's sensitivity to session history, not a code change:
   - The script counts nodes with a second `apply` in the same z3 session after the timed one.
   - Repeated `apply` of the lookahead pipeline in one session gives 12,974, 13,030 and 13,031 nodes on Sydr 10217; every binary t75-t97 gives 12,974 for the first `apply` (Windows and WSL).
   - Without lookahead, repeats are identical (14,815). Lookahead therefore breaks ties by something that depends on earlier allocations (AST ids). ARENA2_PLAN N9.5 then visits the query in a structural order, which halves the affected files (63 to 28 on QF_BV_small).
3. **Legacy simplify is the fastest tool but keeps about 2.1-2.5x the nodes.**
   - With solve-eqs it is 0.68-0.81x sea's time and 0.63-0.82x arena's (geometric means), but above 50 ms it is level with sea (0.83-1.02) and with arena (0.69-0.99).
   - Its output is 2.14-2.23x sea's and 2.46-2.52x arena's (node gm); it is smaller than arena on only 39-46 files. Its summed output (48-54M) exceeds the 33.0M input; the cause was not examined in this round.
   - It times out on 55-57 files against arena's 22-43 and sea's 45-122.
4. **Rewriting alone (`rw`)**: arena-simplify takes 0.49x sea's time (0.37x above 50 ms) and simplify 0.46x. arena's output is 0.854x sea's and simplify's 1.282x sea's: simplify expands the input (43.25M against 29.19M for sea over the same files). arena-simplify against simplify: 0.94x time overall, 1.24x above 50 ms; simplify keeps 1.49x arena's nodes (node gm). Sea times out on 35 files here, arena on none.

**Scatter plots.** Each row is a configuration; each pair has three plots (time, relative reduction nodes_out / nodes_in, nodes after). The first tool named is on x. Points above the diagonal are files where the x tool is faster or smaller; red points time out on one side only.

| config | pair | time | relative reduction | nodes after |
|---|---|---|---|---|
| rw | sea (x) / arena (y) | ![a2r10 rw sea_arena time](sea_mlir_a2r10_rw_sea_arena_time.png) | ![a2r10 rw sea_arena reduction](sea_mlir_a2r10_rw_sea_arena_reduction.png) | ![a2r10 rw sea_arena nodes](sea_mlir_a2r10_rw_sea_arena_nodes.png) |
| rw | sea (x) / simplify (y) | ![a2r10 rw sea_simplify time](sea_mlir_a2r10_rw_sea_simplify_time.png) | ![a2r10 rw sea_simplify reduction](sea_mlir_a2r10_rw_sea_simplify_reduction.png) | ![a2r10 rw sea_simplify nodes](sea_mlir_a2r10_rw_sea_simplify_nodes.png) |
| rw | arena (x) / simplify (y) | ![a2r10 rw arena_simplify time](sea_mlir_a2r10_rw_arena_simplify_time.png) | ![a2r10 rw arena_simplify reduction](sea_mlir_a2r10_rw_arena_simplify_reduction.png) | ![a2r10 rw arena_simplify nodes](sea_mlir_a2r10_rw_arena_simplify_nodes.png) |
| se | sea (x) / arena (y) | ![a2r10 se sea_arena time](sea_mlir_a2r10_se_sea_arena_time.png) | ![a2r10 se sea_arena reduction](sea_mlir_a2r10_se_sea_arena_reduction.png) | ![a2r10 se sea_arena nodes](sea_mlir_a2r10_se_sea_arena_nodes.png) |
| se | sea (x) / simplify (y) | ![a2r10 se sea_simplify time](sea_mlir_a2r10_se_sea_simplify_time.png) | ![a2r10 se sea_simplify reduction](sea_mlir_a2r10_se_sea_simplify_reduction.png) | ![a2r10 se sea_simplify nodes](sea_mlir_a2r10_se_sea_simplify_nodes.png) |
| se | arena (x) / simplify (y) | ![a2r10 se arena_simplify time](sea_mlir_a2r10_se_arena_simplify_time.png) | ![a2r10 se arena_simplify reduction](sea_mlir_a2r10_se_arena_simplify_reduction.png) | ![a2r10 se arena_simplify nodes](sea_mlir_a2r10_se_arena_simplify_nodes.png) |
| se_lin | sea (x) / arena (y) | ![a2r10 se_lin sea_arena time](sea_mlir_a2r10_se_lin_sea_arena_time.png) | ![a2r10 se_lin sea_arena reduction](sea_mlir_a2r10_se_lin_sea_arena_reduction.png) | ![a2r10 se_lin sea_arena nodes](sea_mlir_a2r10_se_lin_sea_arena_nodes.png) |
| se_lin | sea (x) / simplify (y) | ![a2r10 se_lin sea_simplify time](sea_mlir_a2r10_se_lin_sea_simplify_time.png) | ![a2r10 se_lin sea_simplify reduction](sea_mlir_a2r10_se_lin_sea_simplify_reduction.png) | ![a2r10 se_lin sea_simplify nodes](sea_mlir_a2r10_se_lin_sea_simplify_nodes.png) |
| se_lin | arena (x) / simplify (y) | ![a2r10 se_lin arena_simplify time](sea_mlir_a2r10_se_lin_arena_simplify_time.png) | ![a2r10 se_lin arena_simplify reduction](sea_mlir_a2r10_se_lin_arena_simplify_reduction.png) | ![a2r10 se_lin arena_simplify nodes](sea_mlir_a2r10_se_lin_arena_simplify_nodes.png) |
| se_lin_la | sea (x) / arena (y) | ![a2r10 se_lin_la sea_arena time](sea_mlir_a2r10_se_lin_la_sea_arena_time.png) | ![a2r10 se_lin_la sea_arena reduction](sea_mlir_a2r10_se_lin_la_sea_arena_reduction.png) | ![a2r10 se_lin_la sea_arena nodes](sea_mlir_a2r10_se_lin_la_sea_arena_nodes.png) |
| se_lin_la | sea (x) / simplify (y) | ![a2r10 se_lin_la sea_simplify time](sea_mlir_a2r10_se_lin_la_sea_simplify_time.png) | ![a2r10 se_lin_la sea_simplify reduction](sea_mlir_a2r10_se_lin_la_sea_simplify_reduction.png) | ![a2r10 se_lin_la sea_simplify nodes](sea_mlir_a2r10_se_lin_la_sea_simplify_nodes.png) |
| se_lin_la | arena (x) / simplify (y) | ![a2r10 se_lin_la arena_simplify time](sea_mlir_a2r10_se_lin_la_arena_simplify_time.png) | ![a2r10 se_lin_la arena_simplify reduction](sea_mlir_a2r10_se_lin_la_arena_simplify_reduction.png) | ![a2r10 se_lin_la arena_simplify nodes](sea_mlir_a2r10_se_lin_la_arena_simplify_nodes.png) |
