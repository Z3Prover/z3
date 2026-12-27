# Arena simplifier performance

## 2026-12-23: `simplify` vs `arena-simplify` on QF_BV_small, 2 s timeout

The scatter plot (`arena_perf_qf_bv_small.png`) shows this baseline run in its left panel and the run after the profiling fixes below in its right panel.

![simplify vs arena-simplify scatter plot, before and after fixes](arena_perf_qf_bv_small.png)

### Setup

- **Source:** `arena` at `d88db39a9` plus the uncommitted arena-rewriter refactoring in the working tree (root-only normalization records, eager proof export, single expression cache, proof mode taken from the `ast_manager`).
- **Binary:** `build\z3.exe`, native ARM64 Release (Ninja, MSVC 14.52 `Hostx64/arm64`). Incremental rebuild of `shell`: 1,052 s.
- **Host:** 20-core ARMv8 Windows machine, 32 GB RAM, shared with an interactive session.
- **Inputs:** all 1,376 files of `C:\bench\inputs\QF_BV_small` (1.44 GB).
- **Method:** for each file, the first `(check-sat)` is replaced by `(check-sat-using simplify)` or `(check-sat-using arena-simplify)`. Everything after it is dropped, and the script is piped to `z3 -in -T:2`. This runs only the tactic, without the combined solver's SAT fallback: the result is sat/unsat when the goal is decided and unknown otherwise. A third, parse-only configuration drops the check entirely and measures startup plus parsing.
- **Execution:** the 4,128 jobs (files × 3 configurations) were shuffled with a fixed seed and run by 20 workers. End-to-end time was 160.6 s.
- **Timing:** per-process wall time, including z3 startup and parsing. Because all cores were busy, the absolute times are inflated by contention, which is the same for every configuration.
- **Reproduce:**

```powershell
python scripts\arena_simplify_perf.py --z3 build\z3.exe --inputs C:\bench\inputs\QF_BV_small --timeout 2 --jobs 20 --out qf_bv_small_simplify.csv
```

### Results

| | parse only | `simplify` | `arena-simplify` |
|---|---:|---:|---:|
| Completed within 2 s | 1,374 | 1,365 | 1,000 |
| Timeouts | 2 | 11 | 376 |

Neither tactic decided any goal: every completed run returned `unknown`. There were no sat/unsat disagreements.

On the 999 files both tactics completed:

| Metric | `simplify` | `arena-simplify` |
|---|---:|---:|
| Total wall time | 399.3 s | 603.1 s |
| Median wall time | 0.351 s | 0.437 s |
| Total time above the parse-only baseline | 97.5 s | 271.1 s |

- **Ratio:** the geometric mean of arena/simplify wall time is 1.37.
- **Per file:** arena-simplify was faster on 287 files and slower on 711. It was more than 1.5× slower on 432 files and more than 1.5× faster on 110.
- **Tactic cost:** subtracting the parse-only time, arena-simplify spends about 2.8× as long simplifying.

### Observations

- **Timeouts:**
  - 366 files time out only with arena-simplify; one times out only with simplify, and ten time out with both.
  - The arena-only timeouts are concentrated in a few families:

    | Family | Files |
    |---|---:|
    | `20210219-Sydr` | 155 |
    | `float_*` | 97 |
    | `brummayerbiere2`/`3`/plain | 59 |
    | `20210312-Bouvier` | 20 |
    | `mcm` | 20 |
    | `2019-Wolf-fmbench` | 12 |

  - On those files, simplify's median wall time is 0.96 s (parse alone: 0.75 s), and 60 of them finish in under 0.5 s. So the timeouts are not just large parses: arena-simplify does much more work than simplify on them.
- **Largest slowdowns among completed runs:** `float_newton`, `float_div` and `float_test` take 0.3–0.6 s with simplify and 2.1–2.5 s with arena-simplify.
- **Arena wins:** examples include `20210312-Bouvier_vlsat3_a09` (1.22 s → 0.28 s), `log-slicing_bvudiv_24` (1.13 s → 0.28 s) and `bruttomesso_simple_processor_*` (1.35 s → 0.48 s).
- **Next steps:** profiled below.

## 2026-12-23: profiling and fixes

### Method

- **Instances:** `20210219-Sydr_master_yices_predicate_3838` (2,339 assertions, 11,362 `define-fun`s) and `float_newton.6.2.i` (1 assertion, 7,836 `define-fun`s).
- **Profiler:** the RelWithDebInfo ARM64 build (`out\build\ARM64-release`, with PDB), sampled with the Visual Studio collector (`VSDiagnostics.exe`, `CpuUsageHigh`, no admin needed). Profiles were analysed with `xperf -a profile` (self time) and `xperf -a stack -butterfly` (inclusive time).
- **Tactic time:** the `:time` statistic of `check-sat-using`, i.e. without startup and parsing.

### Findings and fixes

1. **Recursive-function templates recompiled on every call** (15-21% self time). The SMT-LIB frontend registers every `define-fun` with the recfun plugin. On every rewriter call, `arena::recfun_rewriter::prepare` fetched all definitions with `get_rec_funs()`, compared each against a snapshot and recompiled every template whenever the set changed. That is 2,339 x 11,362 checks for Sydr, although the parser already expanded these macros.
   - **Fix:** the recfun plugin now keeps a definition generation counter that every definition change advances. `prepare` is O(1) and only discards templates when the generation changed. `reduce` compiles a template the first time it meets that function, and declines if definitions changed since the last refresh, which keeps the "definitions are observed at operation boundaries" contract. An interrupted compilation is not cached.
2. **Whole-cone structural hashing in every AND/OR** (26% inclusive on `float_newton`). `basic_rewriter::junction` builds fresh `structural_index`es per call, and `hash` walked each literal's entire cone. The arena is not hash-consed by default, so equal literals are found structurally.
   - **Fix:** the hash covers only the top four levels, memoized per (node, depth). Equal terms still share a bucket and `equal` still confirms matches, so the results are unchanged.
3. **Certified-kernel input construction** (19% inclusive on Sydr). For each reduction, `certified_rewrite_builder::view` ran about 20 `is_*` node tests, each re-reading the node through `find`. `input` also rebuilt seven `bool_rewriter_params`/`bv_rewriter_params` accessors, each looking up the global `rewriter` module by name (`gparams::get_module`, `get_str`).
   - **Fix:** `view` reads the declaration once and tests family and kind directly, with the same tag mapping. Certified plugins cache the options (`certified_options`) and refresh them in `prepare` and `updt_params`.

Tactic time, best of three runs on an otherwise idle machine:

| Instance | `simplify` | arena before | arena after | rlimit before -> after |
|---|---:|---:|---:|---:|
| Sydr 3838 | 0.05 s | 1.47 s | 0.47 s | 33.4M -> 2.1M |
| `float_newton.6.2.i` | 0.01 s | 1.27 s | 0.24 s | 16.4M -> 1.05M |

The "before" times are single runs taken before the fixes.

### Benchmark after the fixes

The same harness and settings (`-T:2`, 20 workers, shuffled) completed in 87.1 s end to end. Host load differed from the baseline run: on the 998 files completed in both runs, even `simplify`'s wall time fell from 398 s to 140 s. Compare ratios and timeouts within a run, not absolute times across runs.

| | parse only | `simplify` | `arena-simplify` |
|---|---:|---:|---:|
| Completed within 2 s | 1,376 | 1,370 | 1,146 (baseline: 1,000) |
| Timeouts | 0 | 6 | 230 (baseline: 376) |

There were still no sat/unsat disagreements, and no goal was decided.

On the 1,145 files both tactics completed:

| Metric | `simplify` | `arena-simplify` |
|---|---:|---:|
| Total wall time | 215.1 s | 468.3 s |
| Median wall time | 0.103 s | 0.177 s |
| Total time above the parse-only baseline | 44.1 s | 289.4 s |

- **Ratio:** the geometric mean of arena/simplify wall time is 1.73.
- **Not comparable to the baseline:** this set includes 146 harder files that previously timed out, and startup and parsing are cheaper under the lower load, which raises ratios.

Remaining arena-only timeouts by family:

| Family | Files |
|---|---:|
| `20210219-Sydr` | 113 |
| `brummayerbiere2`/`3`/plain | 54 |
| `float_*` | 22 |
| `mcm` | 20 |
| `20210312-Bouvier` | 10 |
| `2019-Wolf-fmbench` | 4 |
| `bmc-bv` | 2 |

### Remaining hotspots

- **`rewrite_arena::record_rewrite`'s cycle check `reaches`** walked the result's whole cone for every changed record (9% inclusive on `float_newton`). Reducers are now required to be well formed, so the check is a debug-only `SASSERT` and costs nothing in release builds.
- **Per-call import/export:** `rewrite_arena_bridge::import_expr` takes 8-11%. The tactic calls the rewriter once per assertion, and each call imports the assertion's cone and rolls the arena back. Only the expression cache survives between calls.
- **Repeated representative lookups:** `rewrite_arena::find`, `arena_table::header`/`contains` and `rewrite_builder::is` remain broad hotspots.
- **Heap:** about 11-14% of samples are in `ntdll` (heap). Z3's `num-allocs` statistic is not usable: `memory_manager.cpp` `synchronize_counters` adds the thread-local allocation count to the global total without resetting it.

## Certified rewriters are off by default

`rewriter.arena_certified` (default false) controls whether `arena_rewriter` loads the certified theory plugins. The measurements above ran with them always loaded, before this parameter existed, so their certified-kernel costs (for example `certified_rewrite_builder::view`) no longer apply by default. The rerun below uses the new default.

## 2026-12-23: rerun with certified rewriters off, and the five fastest arena-only timeouts

The before/after plot (`arena_perf_qf_bv_small_rerun.png`) is in the next section.

### Rerun

The setup is the same as above:
- **Harness:** `scripts\arena_simplify_perf.py`, `-T:2`, 20 workers, ARM64 Release `build\z3.exe`.
- **Build:** includes the profiling fixes, the debug-only cycle check and `rewriter.arena_certified=false`.
- **Duration:** the run took 78.0 s end to end.
- **Raw data:** results are in the session file `qf_bv_small_rerun.csv`.

| | parse only | `simplify` | `arena-simplify` |
|---|---:|---:|---:|
| Completed within 2 s | 1,376 | 1,369 | 1,203 (previous run: 1,146; baseline: 1,000) |
| Timeouts | 0 | 7 | 173 (previous run: 230; baseline: 376) |

There were again no sat/unsat disagreements. 167 files time out only with arena, and 1 only with simplify.

On the 1,202 files both tactics completed:

| Metric | `simplify` | `arena-simplify` |
|---|---:|---:|
| Total wall time | 245.0 s | 445.2 s |
| Median wall time | 0.095 s | 0.145 s |
| Total time above the parse-only baseline | 54.2 s | 245.0 s |

- **Ratio:** the geometric mean of arena/simplify wall time is 1.55, down from 1.73.

Arena-only timeouts by family:

| Family | Files |
|---|---:|
| `20210219-Sydr` | 84 |
| `brummayerbiere2` | 30 |
| `float_*` | 18 |
| `brummayerbiere3` | 13 |
| `mcm` | 12 |
| `brummayerbiere` | 5 |
| `2019-Wolf-fmbench` | 3 |
| `bmc-bv` | 2 |

### The five fastest simplify files where arena times out

Each file was rerun alone with `-st -v:10 -T:120 memory_max_size=8000`. Time is the tactic's own time.

`simplify` now reports `rewriter.steps` and `rewriter.asts-created` (`simplify_tactic.cpp`):
- **`rewriter.steps`:** `th_rewriter`'s steps; cleanup used to drop this value.
- **`rewriter.asts-created`:** growth of the AST manager's table. The rewriter cache keeps its results alive, so this approximates the ASTs it created.

These compare with arena's `normalization-visits` (rewrites attempted) and `peak-nodes` (arena rows reached).

| File | simplify time | steps | ASTs created | max mem | arena time | visits | revisits | peak nodes | max mem |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `brummayerbiere_countbitssrl032` | 0.01 s | 8,065 | 4,394 | 18 MB | 41.1 s, vector overflow | 15,309,593 | 161 | 25,166,749 | 7,253 MB |
| `brummayerbiere_countbitssrl064` | 0.03 s | 26,801 | 13,622 | 18 MB | 46.6 s, vector overflow | 15,306,713 | 161 | 25,167,325 | 7,253 MB |
| `brummayerbiere_nlzbe256` | 0.05 s | 28,715 | 13,850 | 20 MB | 16.7 s | 470,491 | 283,458 | 640,103 | 330 MB |
| `brummayerbiere2_umulov1bw256` | 0.03 s | 10,757 | 2,302 | 18 MB | 1.8 s | 2,575 | 513 | 4,106 | 20 MB |
| `brummayerbiere2_umulov2bw0256` | 0.03 s | 17,425 | 5,634 | 19 MB | 4.5 s | 199,956 | 99,206 | 299,409 | 193 MB |

The two `countbitssrl` runs stop with `reason-unknown` "Overflow encountered when expanding vector" after about 25M arena nodes. Arena does not hash-cons by default (`arena_hash_consing=false`). Rerunning with `rewriter.arena_hash_consing=true` separates sharing loss from algorithmic cost:

| File | arena time, hash-consing on | visits | peak nodes |
|---|---:|---:|---:|
| `countbitssrl032`/`064` | timeout at 60 s, 18 MB | n/a | n/a |
| `nlzbe256` | 0.4 s | 9,755 | 16,031 |
| `umulov1bw256` | 1.9 s | 2,575 | 4,105 |
| `umulov2bw0256` | 1.9 s | 6,152 | 8,958 |

### Where the time goes

The profiles were taken with VSDiagnostics plus xperf on the RelWithDebInfo ARM64 build. Percentages are inclusive shares of z3 samples.

- **`countbitssrl` (exponential extract):**
  - The input is a chain of `ite(c_i, bvlshr(v, 1), v)` and `ite(c_i, bvsub(.., ..), ..)` terms. The shift by a constant becomes `concat(0, extract(v))`.
  - Arena's `bv_rewriter::extract` (`src\ast\arena\bv_rewriter.cpp`) pushes an extract eagerly and recursively into both `ite` branches, into concat pieces and into bitwise operands, with no memo.
  - Over the shared `ite` DAG this is a tree walk, exponential in the chain length. With hash-consing on, 99% of samples are inside one `bv_rewriter::extract` call, mostly in `concat`/`mk`/`bv_numeral`; memory stays flat and the call never finishes. Without hash-consing every rebuilt term is a new node, so the arena grows to 25M nodes and overflows.
  - The legacy rewriter pushes an extract into an `ite` only one level at a time, and only when a branch is unshared or the branches are not both `ite`s (`ref_count` guard, `src\ast\rewriter\bv_rewriter.cpp:905`). It returns `BR_REWRITE2`, so its cache memoizes the recursion.
  - **Fix direction:** memoize `extract(high, low, n)` per call and add the legacy sharing guard, or return a one-level rewrite and let normalization recurse.
- **`nlzbe256` and `umulov2bw0256` (lost sharing plus large junctions):**
  - Without hash-consing, rebuilt terms are not shared, so visits are 48x and 33x higher than with it. A third (`umulov2`) to over half (`nlzbe`) of all visits are revisits.
  - Inclusive time: `basic_rewriter::junction` 82% / 42%, `structural_index::hash` 64% / 30%, `rewrite_builder::compare` 38% (nlzbe), `bv_rewriter::bitwise` + `rewrite_builder::equal` 35% (umulov2).
  - The structural index used to deduplicate AND/OR/bitwise operands rehashes unshared copies on each visit.
  - Hash-consing alone brings `nlzbe256` from 16.7 s to 0.4 s and `umulov2` to 1.9 s.
- **`umulov1bw256` (quadratic bitwise operand comparison):**
  - Only 2,575 visits, but 90% of the time is in `bv_rewriter::bitwise`, and 73-78% in `rewrite_builder::equal` called from it, with `memory::allocate`/`deallocate` at about 34%.
  - Each structural `equal` allocates its worklist. The bitwise operand loop compares operands pairwise, which is quadratic for the wide `bvand`/`bvor` terms of the 256-bit overflow circuit.
  - Hash-consing does not help (1.9 s); this needs hash-based operand deduplication, or an allocation-free `equal` that is used only after a hash match.
  - Arena's result is much smaller here: 2,058 expressions versus 34,187 for `simplify`.
- **Common low-level cost:** `rewrite_arena::imp::find`, `arena_table::contains`/`header`, the `u64_map` lookups in `structural_index`, and heap time (14-35% of samples in `ntdll`).

## 2026-12-23: hash-consing always, legacy extract strategy, cheaper comparisons

![before and after scatter plots](arena_perf_qf_bv_small_rerun.png)

Changes, each addressing a finding above:
1. **Hash-consing always.** The `arena_hash_consing` option is removed, and `rewrite_builder` always reuses construction signatures.
   - Without proofs it uses `mk_shared_*`, which may return an already rewritten row; arena accessors read that row as its result.
   - With proofs, congruence steps must name the constructed term. So it uses the new `mk_current_app`/`mk_current_var`, which reuse only unreplaced rows whose current children are exactly the requested arguments. Otherwise they build a new row and make it the signature's representative (`arena_table::prefer_signature`).
   - `rewrite_builder::mk_shared`/`mk_core` were folded into `mk`.
2. **Legacy extract strategy.** `bv_rewriter::extract` now inspects only the argument's top constructor (concat, extension, `ite`, bitwise/arithmetic).
   - It wraps the children in plain extract nodes; `extract_node` applies only constant-time folds (identity, numeral, nested extract).
   - Normalization reduces those nodes one level at a time, through its memo.
   - Pushing into an `ite` uses the legacy guard: one branch has a single use, or the branches are not both `ite`s.
3. **Allocation-free `equal` fast path.** Identical representatives, a shallow mismatch (sort, kind, arity, declaration) and identical children are decided before any worklist or visited-pair map is allocated.
4. **Hashed bitwise operand deduplication.** Once AND/OR/XOR has eight symbolic operands, `bitwise` filters duplicate and complement candidates through `structural_index`. The exact pairwise scan runs only on a possible match, which keeps XOR cancellation semantics.

Tests:
- The tests that toggled the option, and the Python arena tests that passed it, were updated.
- `lookahead_trial_isolation`'s node-budget probe now builds five distinct nodes, since five identical constructions now share one row.
- `arena_theory_plugins` gained `wide_bitwise_rules` for more than eight operands.
- All 20 arena `test-z3` selectors and the full `arena_rewriter` suite pass. The full suite now takes 127 s, down from 360-500 s.

### The five profiled files

Tactic time from `-v:10`, ARM64 Release:

| File | before | after | visits after (before) | peak nodes after (before) |
|---|---:|---:|---:|---:|
| `brummayerbiere_countbitssrl032` | 41.1 s, vector overflow | 0.01 s | 2,982 (15.3M) | 4,489 (25.2M) |
| `brummayerbiere_countbitssrl064` | 46.6 s, vector overflow | 0.06 s | 10,053 (15.3M) | 15,112 (25.2M) |
| `brummayerbiere_nlzbe256` | 16.7 s | 0.40 s | 9,755 (470,491) | 16,031 (640,103) |
| `brummayerbiere2_umulov1bw256` | 1.8 s | 0.18 s | 2,575 (2,575) | 4,105 (4,106) |
| `brummayerbiere2_umulov2bw0256` | 4.5 s | 0.24 s | 6,152 (199,956) | 8,958 (299,409) |

The last step mattered: with only changes 1-3, both `umulov` files still took 1.5-1.6 s, with 65-67% of the time in `bitwise` ? `equal`. Simplify takes 0.01-0.05 s on these files with 8K-29K rewriter steps.

The earlier profiling inputs also improved: the Sydr predicate file's tactic time went from 0.47 s to 0.33 s, and `float_newton` from 0.24 s to 0.17 s.

### Benchmark

Same harness: `-T:2`, 20 workers, 83 s end to end. Raw data is in the session file `qf_bv_small_hc.csv`.

| | parse only | `simplify` | `arena-simplify` |
|---|---:|---:|---:|
| Completed within 2 s | 1,375 | 1,367 | 1,211 (before: 1,203) |
| Timeouts | 1 | 9 | 165 (before: 173) |

There were no sat/unsat disagreements.

The host was slower than in the previous run: parse-only times were 13% higher (geometric mean), and simplify was 5-26% slower per family. That pushes files near the 2 s limit over it for both tactics. Arena-only timeouts by family, before ? after:

| Family | before | after | arena time ratio after/before (simplify) |
|---|---:|---:|---:|
| `20210219-Sydr` | 84 | 96 | 1.17 (1.13) |
| `float_*` | 20 | 22 | 1.14 (1.06) |
| `brummayerbiere2` | 30 | 16 | 0.45 (1.11) |
| `brummayerbiere3` | 14 | 5 | 0.85 (1.08) |
| `brummayerbiere` | 7 | 1 | 1.02 (1.21) |
| `mcm` | 13 | 16 | 1.08 (1.09) |
| `20210312-Bouvier` | 0 | 4 | 1.06 (1.11) |

On the 1,207 files both tactics completed:
- **Wall time:** 258.4 s for `simplify` versus 462.7 s for arena.
- **Ratio:** the geometric mean of arena/simplify is 1.55; arena is faster on 227 files.
- **Sydr/float timeouts:** the brummayerbiere families account for the gains. The extra Sydr and float timeouts track the host slowdown, since the direct Sydr and float measurements above improved. A rerun on a quiet host would separate these.
- **Next targets:** the five fastest remaining arena-only timeouts are `brummayerbiere2_smulov2bw512`, `umulov2bw0768`, `umulov2bw0640`, `float_mult1.c.50` and `float_div2.c.30`.

## 2026-12-23: round 2 - sorted operand lists, identity sets, dense import index

![before and after round 2](arena_perf_qf_bv_small_r2.png)

### The five files

These are the five fastest files where `simplify` finishes but `arena-simplify` timed out after the hash-consing round. Times are tactic wall time with `-T:60`, ARM64 Release.

| File | simplify | simplify steps / ASTs created | arena before | arena visits / peak nodes before | arena after |
|---|---:|---:|---:|---:|---:|
| `brummayerbiere2_smulov2bw512` | 0.12 s | 141,663 / 30,337 | > 60 s | - | 0.47 s |
| `brummayerbiere2_umulov2bw0640` | 0.11 s | 43,537 / 14,082 | 39.2 s | 1,237,140 / 1,854,417 | 0.33 s |
| `brummayerbiere2_umulov2bw0768` | 0.12 s | 52,241 / 16,898 | > 60 s | - | 0.42 s |
| `float_div2.c.30` | 0.11 s | 72,783 / 33,027 | 1.41 s | 42,395 / 8,305 | 0.49 s |
| `float_mult1.c.50` | 0.16 s | 79,173 / 34,730 | 1.68 s | 34,864 / 9,060 | 0.52 s |

All five now finish, but they remain 3-4x slower than `simplify`. Part of that gap is the fixed cost of importing into the arena and rolling it back (see below).

### Where the time went

Profiles were taken with VSDiagnostics and xperf on the ARM64 RelWithDebInfo build. Percentages are inclusive time.

1. **`umulov`/`smulov`: the AC sort created new nodes.**
   - **Input shape:** the inputs are 640-768 deep chains `?v_k = bvand(?v_{k-1}, bvnot(bit))`, plus a second chain over `bvnot(bvand(x_i, bvnot ?v_{i-1}))`.
   - **Shared cost:** flattening gives each prefix k operands, which is inherently quadratic in argument slots, for legacy too.
   - **The arena problem:** `bitwise` always ran `std::sort` (`bv_sort_ac` defaults to true) with `rewrite_builder::compare`. Each comparison allocated a worklist and a visited-pair map.
   - **Consequence:** reordering an already normalized list built a new node, which was renormalized. A synthetic n=128 chain took 50,020 visits; it now takes 3,020.
   - **Profile:** 69% `bitwise`, 39% sort/`compare`, 35% `structural_index::hash`.
2. **`structural_index::hash` was linear in operand count.** The depth-4 hash reached into the k-argument flattened prefix inside each `bvnot(bvand(x, bvnot ?v))` operand, making the work cubic overall.
3. **Junction and bitwise duplicate sets hashed every operand on each call.** A fresh `structural_index` per call meant up to 341 hashed nodes per literal. This was 41% of `smulov` after fixes 1-2.
4. **`float_*`: the import memo used `u_map` keyed by node index.** Importing the one large formula and rolling it back at the end of `run_scoped` spent 35% in `import_expr` and 32% in `restore`, mostly hashtable insert/erase in `rewrite_arena_bridge::remember`/`discard_removed`.

### Fixes

1. **Faster `rewrite_builder::compare`.** It follows `ast_lt`: it descends without allocation while at most one child pair differs by identity. Only several differing children fall back to the memoized traversal.
2. **Sort only unsorted lists.** `std::sort` runs only if `std::is_sorted` fails, in `bitwise`, the bv multiplication factors and `basic_rewriter::junction` disjunctions.
3. **Bounded hash fan-out.** `structural_index` hashes at most the first four children of each node (`max_fanout`).
4. **Identity-keyed duplicate sets.**
   - `bitwise` keys its duplicate/complement filter by the current representative's index.
   - `junction` uses the new `identity_index`: below eight entries it compares structurally with `equal`; above that it keys by hash-consed identity, like the legacy rewriter's pointer comparisons.
   - A depth-2 structural hash was tried and rejected: bucket collisions made `smulov` take 32 s.
5. **Dense import index.** `rewrite_arena_bridge` maps imported nodes to positions with per-kind dense vectors indexed by row instead of `u_map`.
   - `node_id.index` carries the node kind in its top three bits, so a single vector indexed by `index` would be enormous. A first attempt did exactly that and added about 1 s to every run.

Regression test: `arena_rewriter` gained `test_bitwise_prefix_chain`, a 64-bit version of the `umulov` shape, which bounds rewriter steps at 40n. It took 12,708 steps before and now takes about 1,500. All 20 focused arena selectors and the full `arena_rewriter` suite pass (117 s).

### Benchmark

Same harness: `-T:2`, 20 workers, 74 s end to end. Raw data is in the session file `qf_bv_small_r2.csv`.

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 6 (before: 9) | 100 (before: 165) |
| Both completed | 1,273 (before: 1,207) | |
| Geometric mean arena/simplify on both-completed files | 1.39 (before: 1.55) | |
| Files where arena is faster | 270 (before: 227) | |

Arena-only timeouts by family, before -> after: Sydr 96 -> 72, float 19 -> 8, brummayerbiere2 16 -> 0, mcm 14 -> 11, brummayerbiere3 5 -> 0, Bouvier 4 -> 1, Wolf 3 -> 2, bmc-bv 2 -> 2, brummayerbiere 1 -> 1. There were no sat/unsat disagreements.

### Next targets

The five fastest remaining arena-only timeouts are `bmc-bv_ex30` (simplify 0.16 s), `brummayerbiere_countbitssrl256` (0.23 s), `float_sin2.c.20` (0.40 s), `float_sin2.c.25` (0.50 s) and `float_sin.c.25` (0.50 s). The Sydr family dominates the remaining gap.

## 2026-12-24: round 3 - depth-ordered comparison, bounded ITE equality, batched imports

![before and after round 3](arena_perf_qf_bv_small_r3.png)

### The five files

These are the five fastest files where `simplify` finishes but `arena-simplify` timed out in round 2. Times are process wall time with `-T:30`, ARM64 Release. The columns compare simplify's `rewriter.steps` and `rewriter.asts-created` with arena's normalization visits and peak nodes.

| File | simplify | simplify steps / ASTs created | arena before | arena visits / allocations / comparison pairs before | arena after |
|---|---:|---:|---:|---:|---:|
| `bmc-bv_ex30` | 0.15 s | 53,673 / 26,220 | 2.17 s | 18,700 / 33,482 / 14,690,753 | 0.24 s |
| `brummayerbiere_countbitssrl256` | 0.16 s | 353,417 / 177,408 | 2.10 s | 138,499 / 207,878 / 11,711,994 | 0.61 s |
| `float_sin2.c.20` | 0.18 s | 142,017 / 63,457 | 1.63 s | 51,820 / 3,462,014 / 79,209 | 0.52 s |
| `float_sin2.c.25` | 0.22 s | 176,682 / 78,867 | 2.30 s | 64,528 / 5,318,793 / 98,971 | 0.46 s |
| `float_sin.c.25` | 0.22 s | 176,720 / 78,882 | 2.28 s | 64,466 / 5,318,730 / 98,860 | 0.47 s |

Arena visits fewer nodes than simplify steps in every case. The losses came from comparison and import overhead, not from extra rewriting.

### Where the time went

1. **`bmc-bv_ex30`: disjunction sorting walked deep unrolled terms.**
   - The profile showed 66% in `rewrite_builder::compare` under `basic_rewriter::junction`; setting `sort_disjunctions=false` alone reduced the run to 0.25 s.
   - **Why:** BMC terms are unrolled, f^k(x) against f^(k+1)(x). Legacy `ast_lt` compares depth before descending, so it decides such pairs immediately. Arena's `compare` had no depth key and walked the shared DAG pairwise.
2. **`countbitssrl256`: ITE equality walked bit-shift terms.**
   - The profile showed 67% in `rewrite_builder::equal` under `basic_rewriter::conditional`.
   - **Why:** the ITE rules call full structural `equal`, which explores same-shaped shift terms that differ only near their leaves. Legacy compares ITE branches by pointer identity.
3. **`float_sin*`: each conjunct re-imported shared subterms.**
   - The profile showed `import_expr` at 31% and `restore` at 20%. Allocations were 3.5-5.3M against a peak of 12-15k nodes.
   - **Why:** `arena-simplify` rewrites each goal formula in its own transaction. Each one imported the formula's entire DAG and rolled it back afterwards. Cache hits also re-imported the cached result's DAG every time.

### Fixes

1. **Depth in `rewrite_builder::compare`.** After kind, declaration and arity, `compare` orders by the representative row's depth before descending, like `ast_lt`.
   - Row depth is fixed when the row is created, so the order remains a strict weak ordering after edge redirection. Stale depths can only change the order, not soundness.
   - `ff_rewriter` used `compare(...) == 0` to detect a no-op; it now uses `equal`.
2. **Budgeted equality.** `rewrite_builder::equal(x, y, max_pairs)` returns false after `max_pairs` distinct structural pairs, which is conservative.
   - `basic_rewriter::conditional` uses a budget of 2: identity modulo `find` plus shallow children, close to legacy pointer equality.
   - This cut `countbitssrl256` from 1.1M to 206k comparison pairs.
3. **Batched imports.** New `arena_rewriter::begin_batch`/`end_batch` hold an arena checkpoint.
   - Inside a batch, `run_scoped` imports the input before opening the per-formula transaction. After the transaction rolls back, it also imports newly published cache results.
   - Shared subterms and cached results are therefore imported once per goal, and later cache hits are memo lookups.
   - `arena-simplify` wraps its formula loop in a batch.
   - Allocations on `float_sin2.c.20` fell from 3.46M to 90k.

Regression tests in `arena_rewriter`:
- `test_compare_depth_cutoff`: comparing h^65 against h^66 visits no memoized pairs.
- `test_batch_shared_import`: 50 formulas over a shared 200-deep term must give identical results with and without a batch, and allocate fewer than 800 rows when batched (more than 8,000 without).

All 20 focused arena selectors and the full `arena_rewriter` suite pass (117 s).

### Benchmark

Same harness: `-T:2`, 20 workers, 70 s end to end. Raw data is in the session file `qf_bv_small_r3.csv`.

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 7 (before: 6) | 40 (before: 100) |
| Both completed | 1,331 (before: 1,273) | |
| Geometric mean arena/simplify, 1,269 files completed in both rounds | 1.386 (before: 1.391) | |
| Files where arena is faster | 247 (before: 270) | |
| Files where arena is slower by more than 50 ms | 661 (before: 664) | |

Arena-only timeouts by family, before -> after: Sydr 72 -> 16, mcm 11 -> 11, float 8 -> 7, Wolf 2 -> 3, bmc-bv 2 -> 1, Bouvier 1 -> 0, brummayerbiere 1 -> 0. There were no sat/unsat disagreements.

The geometric mean barely moved: these fixes removed blowups, but the broad per-file gap is a constant factor. That is addressed in the next section.

## 2026-12-24: round 3, part 2 - per-node constant factors

![round 3 before and after the per-node fixes](arena_perf_qf_bv_small_r3b.png)

### Files

These are the ten files with the largest absolute loss among files both tactics complete in `qf_bv_small_r3.csv`, plus the five round-3 files. Times are z3's `:time`, minimum of 3 runs, `-T:30`, ARM64 Release. Before is the round-3 build.

| File | simplify | arena before | arena after |
|---|---:|---:|---:|
| `mcm_159` | 0.06 s | 0.60 s | 0.48 s |
| `mcm_163` | 0.08 s | 0.76 s | 0.60 s |
| `mcm_165` | 0.09 s | 0.86 s | 0.67 s |
| `2019-Wolf-fmbench_2019A_picorv32_mutAY` | 0.05 s | 0.54 s | 0.47 s |
| `2019-Wolf-fmbench_2019A_picorv32_mutCY` | 0.06 s | 0.62 s | 0.58 s |
| `20210219-Sydr_master_yices_predicate_10446` | 0.14 s | 0.61 s | 0.59 s |
| `20210219-Sydr_symbolic_memory_linear_hdp_predicate_3128` | 0.14 s | 0.60 s | 0.57 s |
| `20210312-Bouvier_vlsat3_a84` | 0.17 s | 0.89 s | 0.83 s |
| `20210312-Bouvier_vlsat3_g74` | 0.03 s | 0.17 s | 0.16 s |
| `float_sqrt.c.25` | 0.08 s | 0.42 s | 0.38 s |
| `bmc-bv_ex30` | 0.02 s | 0.19 s | 0.16 s |
| `brummayerbiere_countbitssrl256` | 0.08 s | 0.40 s | 0.36 s |
| `float_sin.c.25` | 0.05 s | 0.34 s | 0.33 s |
| `float_sin2.c.20` | 0.04 s | 0.26 s | 0.23 s |
| `float_sin2.c.25` | 0.05 s | 0.33 s | 0.32 s |

On `mcm_163`, simplify takes 353,653 rewriter steps and creates 145,008 ASTs. Arena makes 129,157 normalization visits and 276,551 allocations, and peaks at 177,590 nodes. It compared 1,416,084 node pairs before and 1,118,292 after. Arena visits fewer nodes than simplify steps, yet spends about 4 µs per visit.

### Where the time went

Profiles on the ARM64 RelWithDebInfo build:

- **`mcm_163`: junction dominates.** It takes 42% of arena time.
  - Disjunction sorting (`compare`) accounts for about 21% of arena time. Setting `sort_disjunctions=false` alone removes 780k comparison pairs and 0.10 s.
  - The duplicate sets for operand lists under eight entries compared each operand with full structural `equal`, about 15%.
  - `find` plus the row accessors take about 16% of all samples in exclusive time. Each comparison pair called `find` about ten times, through `get_kind`, `get_decl`, `num_args` and `depth`.
- **Wolf `mutCY`: hash-consing.** `mk_shared_app` takes 12% of samples and its signature lookup (`find_app`) 9%. Each new row probed the `std::unordered_map` twice when it was indexed: `find`, then an `emplace` that allocates before checking.
- **Plugin parameter getters:** `bool_rewriter_params(*m_params)` and the analogous bv, arith, array, seq and fpa getters were constructed on each call. In `junction` that is once per operand. Each construction copies the `rewriter` module from `gparams` under its lock.
- **Proof history when proofs are off (not fixed):** every allocation records a definition proof record and child versions. On `mcm_163` that is 655k child-version entries and 14 MB of history. Export uses these versions as its cache, so removing them is a larger redesign.

### Fixes

1. **Cheaper comparison pairs.** `equal` and `compare` read representative rows through the table directly, instead of resolving the root again in each accessor call. `rewrite_builder` was already a friend of `rewrite_arena`.
2. **Bounded duplicate checks for small sets.** `identity_index` checks small sets with `equal(x, y, 2)`. That matches the legacy pointer test plus unshared duplicates that differ at most one level down. A miss only keeps a redundant literal, as the wide sets' identity keys already do.
3. **Cached parameter views.** `rewriter_plugin::cached_params<P>` builds each generated parameter view once and rebuilds it after `updt_params` or any global parameter change. The new `gparams::generation()` counter is bumped by every `gparams::set` and `gparams::reset`, so plugins still see global changes immediately, which `structured_arena_parameters` checks. `arena_rewriter::flat_assoc` caches `flat()` the same way.
4. **Inline accessors.** `find`, `get_kind`, `get_sort`, `get_decl`, `num_args`, `depth` and `arg` are inline in `rewrite_arena.h`. They go through a typed `arena_table<rewrite_row_ext>` pointer; the row extension moved from `rewrite_arena.cpp` to the header.
5. **One probe per indexed row.** `arena_table::index_row` uses `try_emplace`.

Measured contributions:
- Fixes 3 and 4 alone changed the 15 files by less than the 10 ms timer resolution. The profile showed accessor *work* (kind switches and paged rows), not call overhead.
- Fixes 1 and 2 gave 15-20% on `mcm` and 0-8% elsewhere.
- Fix 5 gave a further 2-10%, mostly on Wolf and the round-3 files.

### Tests

`test_small_set_bounded_dedup` reduces a conjunction of six 50-deep chains that differ only at their leaves, plus a repeated operand. It requires fewer than 144 comparison pairs. With the old unbounded check it fails at that assertion, which was verified by temporarily restoring `UINT_MAX`. All 20 focused arena selectors and the full `arena_rewriter` suite pass (117 s).

### Benchmark

Same harness: `-T:2`, 20 workers, 66 s end to end. Raw data is in the session file `qf_bv_small_r3b.csv`.

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 5 (round 3: 7) | 37 (round 3: 40) |
| Geometric mean arena/simplify, 1,324 files completed in both runs | 1.343 (round 3: 1.392) | |
| Files where arena is faster | 250 (round 3: 247) | |
| Files where arena is more than 1.2x and 50 ms slower | 593 | |
| Summed time, files completed in both runs | 322.5 s | 475.5 s |

Arena-only timeouts by family: Sydr 15, mcm 11, float 7, Bouvier 2. There were no sat/unsat disagreements. The stop conditions for the perf rounds are not met yet: arena-only timeouts remain, the geometric mean is above 1.0, and 593 files are more than 1.2x and 50 ms slower.

### Next targets

- **Arena-only timeouts where simplify is fastest:** `mcm_174` (simplify 0.77 s), `mcm_173` (0.88 s), `mcm_179` (0.89 s), `mcm_172` (0.92 s) and `mcm_180` (0.94 s).
- **Shared costs:**
  - Proof-history records on every allocation with proofs off.
  - The node-allocating `std::unordered_map` signature index.
  - Disjunction sorting, which still descends deeply where `ast_lt` can rely on pointer inequality of hash-consed terms.

## 2026-12-24: round 4 - open-addressed signature index, cheaper equality checks

![round 3 part 2 before and round 4 after](arena_perf_qf_bv_small_r4.png)

### The five files

These are the five fastest-simplify arena-only timeouts in `qf_bv_small_r3b.csv`. None blows up: with a 60 s limit arena finishes all five. Times are z3's `:time`, minimum of 3 runs, ARM64 Release. "Before" is the round-3 part 2 build, measured at the start of this round for two of the files.

| File | simplify | arena before | arena after |
|---|---:|---:|---:|
| `mcm_172` | 0.20 s | | 1.39 s |
| `mcm_173` | 0.16 s | | 1.24 s |
| `mcm_174` | 0.16 s | 1.30 s | 1.15 s |
| `mcm_179` | 0.16 s | | 1.39 s |
| `mcm_180` | 0.16 s | 1.53 s | 1.37 s |

`mcm_174` measurements:

| | simplify | arena |
|---|---:|---:|
| Steps or visits | 689,585 rewriter steps | 254,756 normalization visits, 50,139 revisits |
| ASTs or nodes | 283,624 ASTs created | 549,070 allocations, 351,773 peak nodes |
| Other | | 2,380,816 comparison pairs, 1,306,497 proof child-version entries |

Wall time over a parse-only (`skip`) run is 0.18 s for simplify and 1.33 s for arena. Arena's rewriting costs about 7x legacy while visiting fewer nodes, so the remaining gap is per-node cost, not search.

### Where the time went

Profile of `mcm_174` (ARM64 RelWithDebInfo):

- **Hash-consing, 12% inclusive.** `mk_shared_app` -> `find_app` was 9.5%: the `std::unordered_map` signature index with per-key child copies.
- **Disjunction sorting and duplicate checks.** `junction` was 17% and `compare` 9%.
- **`basic_rewriter::equality`, 6%, mostly in `rewrite_builder::distinct`.**
  - Each call looked up the datatype, seq, finite_set and array family ids by string. That showed up as `internal_symbol_tables::get_str` and `string_hash`, 3.8% exclusive.
  - For every pair of different constants it built two `mk_const` ASTs to ask `are_distinct`, even for uninterpreted constants, which are never unique values.
- **Rollback, 6%:** `restore`.
- **Per-node parameters:** `gparams::get_module` was still sampled. `cross_theory_rewriter::reduce` built `rewriter_params(params)` for every application.

### Fixes

1. **Open-addressed signature index.**
   - `arena_table` keeps each row's construction-time children in `argument::original`, which `set_child` never changes.
   - The index is a linear-probing table of row IDs with cached 32-bit hashes; keys are read from the rows. It no longer allocates a map node and a key copy per row.
   - Rollback leaves tombstones. The table is rebuilt once live entries plus tombstones exceed half its capacity.
   - `arena.signature-finds` and `arena.signature-probes` statistics report lookups and inspected slots.
2. **Hash finalizer.** The first version reused the old combine function, which mixes bits only downward. Aligned declaration pointers then shared their low bits, and on `20210312-Bouvier_vlsat3_a84` each lookup scanned about 30,000 slots: 22 billion probes, 0.83 s -> 44 s. A 64-bit (fmix64) finalizer brings that file to 3.3 probes per lookup and `mcm_174` to 1.6.
3. **Cheaper `distinct`.** Family ids are cached in `rewrite_builder`, and pairs of constants only build ASTs when both declarations are interpreted.
4. **Cached rewriter parameters for the cross-theory rewriter.** `cross_theory_rewriter` uses the driver's existing `m_rewriter_params` view, which `prepare_plugins` refreshes per top-level rewrite.

Before the finalizer, fixes 1, 3 and 4 together took the `mcm` files from 1.30-1.53 s to 1.12-1.37 s (about 10-14%), and the other round-3 files by 5-15%. The finalizer did not change the `mcm` times.

### Tests

`test_signature_index_constants` runs an `arena_rewriter` batch over 20,513 `a84`-shaped formulas: `(distinct ((_ extract i 0) p) 0)` and `(= (bvand p q) 0)` over 513 constants. It requires fewer than 4 probes per signature lookup. It measures 12,230 lookups and 1.4 probes per lookup. With the old hash mixing it fails, at 19.6 probes per lookup, and the whole `arena_rewriter` suite slows from 117 s to 184 s.

All 20 focused arena selectors and the full `arena_rewriter` suite pass (115 s).

### Benchmark

Same harness: `-T:2`, 20 workers, 67 s end to end. Raw data is in the session file `qf_bv_small_r4.csv`.

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 8 (round 3 part 2: 5) | 33 (round 3 part 2: 37) |
| Arena-only timeouts | | 30 |
| Geometric mean arena/simplify, 1,333 files completed in both runs | 1.324 (round 3 part 2: 1.346) | |
| Files where arena is faster | 259 (round 3 part 2: 250) | |
| Files where arena is more than 1.2x and 50 ms slower | 572 (round 3 part 2: 593) | |

Arena-only timeouts by family: Sydr 12, mcm 11, float 6, Bouvier 1. There were no sat/unsat disagreements. The stop conditions are not met.

The five `mcm` files still time out at 2 s under 20-way load. They need about a 7x reduction in per-node cost, which the incremental fixes so far do not reach.

### Fixed import and rollback overhead

![round 4 before and after the journal fix](arena_perf_qf_bv_small_r4b.png)

A profile of `mcm_174` after the fixes above splits this overhead into:
- importing formulas into the arena (`rewrite_arena_bridge::import_expr`), 5.5%;
- rollback (`rewrite_arena::imp::restore`), 5.1%. That is 3.3% for the batch rollback in `end_batch` and about 1.9% for failed reducer attempts inside `normalize`;
- `publish_cache` (3.7%) and `export_expr` (3.5%).

Both import and rollback scale with undo-journal entries. Every allocation wrote three:
- an allocation entry;
- a proof-history entry for the row's definition proof record;
- a node-state snapshot of the brand-new row.

The snapshot is redundant, because rolling the allocation back discards the row and resets its state. The proof entry can be derived from the allocation entry: the proof-record and proof-term arrays always grow together, and the definition record stores where its child versions start (`child_begin`).

5. **One undo entry per allocation.**
   - `allocation_undo` now carries the index of the row's definition proof record.
   - Restoring it truncates the proof records, proof terms and child versions there.
   - `allocate` appends the definition record without journaling it (`append_record`).
   - Congruence and replacement records still journal their own proof and node entries through `record`.

On `20210312-Bouvier_vlsat3_a84` the peak undo journal goes from 23.1 MB to 7.7 MB, and the time from 0.80 s to 0.73 s. Over the 20 re-timed files, Wolf `mutCY` goes from 0.53 s to 0.49 s and most others by 0-7%. The `mcm_17x` files are unchanged within noise.

**Rollback of failed attempts.** One experiment skipped the rollback after a failed reducer attempt when proofs are off, keeping its nodes for hash-consed reuse as the legacy rewriter keeps its ASTs. Every file stayed within ±0.03 s of the rollback build. Rollback of failed attempts is therefore not a cost driver, and it stays: it keeps the arena and the query state minimal.

`test_allocation_undo_record` builds 100 rows and requires exactly one undo record per row. Rollback must restore undo records, proof records and history bytes exactly, and a row rebuilt afterwards must get a consistent proof version. With the old three-entry scheme it fails at the undo-count assertion. All 20 focused arena selectors and the full `arena_rewriter` suite pass (116 s).

Full benchmark after this fix (`-T:2`, 20 workers, 68 s; session file `qf_bv_small_r4b.csv`):

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 14 (before this fix: 8) | 34 (before: 33) |
| Arena-only timeouts | | 30 (before: 30) |
| Geometric mean arena/simplify, 1,322 files completed in both runs | 1.285 (before: 1.326) | |
| Files where arena is faster | 289 (before: 259) | |
| Files where arena is more than 1.2x and 50 ms slower | 560 (before: 572) | |

`simplify` is unchanged, so its timeouts rising from 8 to 14 measure host noise at the 2 s limit. Timeout counts move by a few files between runs for the same reason. There were no sat/unsat disagreements. The stop conditions are not met.

### Next targets

- **Fastest remaining arena-only timeouts:** `mcm_174` (simplify 0.83 s under load), `mcm_173` (0.93 s), `mcm_181` (0.97 s), `20210312-Bouvier_vlsat3_a84` (0.99 s) and `mcm_178` (1.00 s).
- **Remaining per-node costs on `mcm_174`:**
  - Junction sorting and duplicate checks: `junction` takes 18.6% and `compare` 10.2%.
  - `publish_cache`/`export_expr` (7%): each cached source is exported back to an AST.
  - The definition proof record and child versions per allocation (1.3 million entries) remain, although they are no longer journaled. Export uses them as its cache.
## Round 5 (2026-12-24): comparison, small-set dedup and option reads

### Spurious timeouts

The five fastest arena-only timeouts in `qf_bv_small_r4b.csv` are not real:
- `float_test_v5_r10_vr10_c1_s7608`;
- `20210219-Sydr_master_yices_predicate_3655`;
- `float_test_v7_r7_vr1_c1_s24449`;
- `20210219-Sydr_master_yices_predicate_3155`;
- `float_gaussian.c.25`.

In isolation they take 0.14-0.29 s of tactic time, and every earlier run shows them at 0.45-1.0 s. They were host stalls under 20-way load, so this round targets the persistent `mcm` timeouts instead: `mcm_172`, `173`, `174`, `179` and `180`.

### Findings on `mcm`

The `mcm` formulas are large disjunctions of conjunctions over `bvshl`/`bvadd`/`bvsub`, with macro-expanded overflow guards.

| `mcm_174` | `simplify` | `arena-simplify` |
|---|---:|---:|
| Tactic time | 0.15 s | 1.17 s |
| Rewrite steps / node visits | 689,585 | 254,756 (50,139 revisits) |
| ASTs / arena allocations | 283,624 | 549,070 (351,773 peak nodes) |
| Comparison pairs | | 2.38 million |

Turning off `sort_disjunctions` saved 0.24 s, so ordering disjunctions was the largest single cost. The 2.38 million pairs came from `compare`. It fell back to a memoized, allocating traversal whenever two operands were structurally equal down to their first differing child. Legacy `ast_lt` instead descends only into the first differing child pair, without allocating.

### Fixes

1. **Lexicographic `compare`.**
   - `compare` walks the operands like `ast_lt`, with an inline frame stack.
   - It descends into the next differing child pair only when the previous pair's subtrees are structurally equal.
   - `equal` and `compare` share an exact pair memo. The first 64 pairs are kept inline and scanned linearly; longer comparisons spill into a hash map. Short comparisons therefore no longer allocate, and the work on DAGs with many unshared duplicates stays linear.
2. **Small-set dedup by identity.**
   - `identity_index` keeps up to eight representatives inline and allocates its map only when the set grows.
   - With hash-consing, non-leaf duplicates share a representative. Only leaves, such as two `mk_var(0)` rows, still need a structural check.
3. **Cached rewriter options.**
   - `arena_rewriter` caches `max_memory`, `max_steps`, DER, ITE pulling/pushing and pattern rewriting in an `options` struct, refreshed when parameters change.
   - `step()` reads the locked global allocation size only when `max_memory` is bounded, as `th_rewriter` does.
   - `cross_theory_rewriter` takes the ITE options as Booleans instead of `rewriter_params`, whose getters scan parameter lists on every call.

Tactic time, minimum of three isolated runs (Release):

| File | `simplify` | arena, round 4 | arena, round 5 |
|---|---:|---:|---:|
| `mcm_159` | 0.06 | 0.42 | 0.35 |
| `mcm_163` | 0.07 | 0.55 | 0.43 |
| `mcm_165` | 0.09 | 0.61 | 0.50 |
| `mcm_172` | 0.18 | 1.38 | 1.13 |
| `mcm_173` | 0.16 | 1.23 | 0.98 |
| `mcm_174` | 0.16 | 1.17 | 0.92 |
| `mcm_179` | 0.16 | 1.30 | 1.06 |
| `mcm_180` | 0.16 | 1.37 | 1.08 |

The other re-timed files improved by 0-10%.

Work counters for the five target files after round 5. Each row is the fastest of three isolated `-st -v:10` runs per tactic, Release build:

| File | `simplify` time | `rewriter.steps` | `rewriter.asts-created` | arena time | visits | revisits | allocations | peak nodes | comparison pairs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mcm_172` | 0.19 s | 861,507 | 359,520 | 1.10 s | 302,861 | 66,391 | 653,328 | 413,594 | 1,766,360 |
| `mcm_173` | 0.17 s | 742,561 | 305,452 | 0.98 s | 274,636 | 54,078 | 592,256 | 379,367 | 1,549,600 |
| `mcm_174` | 0.15 s | 689,585 | 283,624 | 0.89 s | 254,756 | 50,139 | 549,070 | 351,773 | 1,425,190 |
| `mcm_179` | 0.16 s | 798,963 | 328,598 | 1.06 s | 295,683 | 58,218 | 637,807 | 408,526 | 1,687,630 |
| `mcm_180` | 0.17 s | 798,963 | 328,598 | 1.08 s | 295,682 | 58,218 | 637,806 | 408,525 | 1,687,630 |

The counts are consistent across all five files:
- Arena visits about 37% as many nodes as simplify takes steps.
- Arena allocates about 1.9x as many rows as simplify creates ASTs, and its peak arena size is about 1.2x simplify's ASTs created.
- Comparison pairs dropped by about 40% (`mcm_174`: 2.38 M to 1.43 M), but there are still about 5.6 pairs per visit.

So the remaining gap is per-node cost and allocation volume, not extra search. `mcm_179` and `mcm_180` have identical counters, so their 0.02 s difference is timing noise.

`test_compare_unshared_dag` builds DAGs with unshared duplicate subterms and checks that `compare` is a consistent order and that `identity_index` dedups hash-consed and leaf duplicates. The existing `test_dag_comparison` bound (at most 132 pairs for a 64-level shared DAG) caught an earlier variant that started memoizing only after 64 pairs. All 20 focused arena selectors and the full `arena_rewriter` suite pass (116 s).

### Benchmark

![round 4 and round 5](arena_perf_qf_bv_small_r5.png)

Full run (`-T:2`, 20 workers, 65 s; session file `qf_bv_small_r5.csv`):

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 5 (round 4: 14) | 28 (round 4: 34) |
| Arena-only timeouts | | 26 (round 4: 30) |
| Geometric mean arena/simplify, 1,345 files completed in both runs | 1.270 (round 4: 1.283) | |
| Files where arena is faster | 285 (round 4: 289) | |
| Files where arena is more than 1.2x and 50 ms slower | 579 (round 4: 592 by the same script) | |

`simplify` is unchanged, so the drop in its timeouts again reflects host load. The stop conditions are not met.

### Next targets

The `mcm` gap is now about 6x (0.92 s against 0.16 s), and the cost is spread across the whole pipeline. Shares on a `mcm_174` profile:

| Component | Share |
|---|---:|
| `reduce_core` dispatch, including mark/rollback per attempt | 29% |
| `junction` | 10% |
| `normalize`, exclusive (per-node cache and `query_uses` hash lookups) | 9% |
| `mk_shared_app` | 7.4% |
| bit-vector `collect`/`polynomial` | 6-7% |
| import | 5.5% |
| restore | 5% |
| publish and export | 7% |

## Round 6 (2026-12-24)

### Selection and counters

Round 6 took the five fastest arena-only timeouts from round 5 not addressed before: `float_sin.c.75`, `float_sin2.c.75`, `mcm_181`, `mcm_178` and `20210219-Sydr_master_yices_predicate_11872`. All five reproduce in isolation at 3-7x slower than `simplify`. Counters (`-st -v:10`, Release):

| File | `simplify` | `rewriter.steps` / `asts-created` | arena before | arena after | visits / revisits | allocations / peak nodes | query visits after |
|---|---:|---|---:|---:|---|---|---:|
| `float_sin.c.75` | 0.18 s | 523,360 / 232,976 | 1.20 s | 0.74 s | 188,149 / 51,347 | 333,007 / 165,491 | 111,025 (before: 30,333,540) |
| `float_sin2.c.75` | 0.18 s | 523,360 / 232,976 | timeout | 0.75 s | 188,149 / 51,347 | 333,007 / 165,491 | 111,025 |
| `Sydr_11872` | 0.18 s | 541,164 / 211,516 | 0.58 s | 0.56 s | 166,054 / 98,753 | 307,044 / 146,100 | 193,351 |
| `mcm_178` | 0.20 s | 936,371 / 392,757 | 1.17 s | 1.25 s | 325,378 / 71,189 | 702,045 / 445,945 | 525,342 |
| `mcm_181` | 0.18 s | 857,299 / 352,622 | 1.15 s | 1.21 s | 317,610 / 62,564 | 685,466 / 440,530 | 527,327 |

Times are the fastest of three isolated runs. The fix changes only query visits; visits, revisits, allocations and peak nodes are deterministic and unaffected. The `mcm` before/after differences are within run-to-run noise.

### Finding: quadratic query-root registration

On `float_sin.c.75`, `adjust_query` (reached through `add_root`) was the top exclusive cost (15%), followed by `restore` (8.7%). The new statistic `arena.query-visits` reported 30,333,540 query visits against a peak of only 15,899 query nodes. The goal has 4,292 formulas (a split top-level `and`) that share one DAG. Each `run_transaction` registered its formula as a root, walking up to 23k shared nodes, and rollback then undid that walk. The work was formulas × shared DAG.

### Fix

- In batch mode the query is goal-wide. `begin_batch` imports every query root and calls `add_root` once for each. `run_transaction` skips `add_root` for persistent inputs that are already batch roots. `end_batch` rolls back.
- New `rewrite_arena::is_root(node_id)` is O(1): each row keeps a `root_slots` counter, maintained by `add_root`/`remove_root`, transferred by `replace`, and journaled in `node_undo`. It replaces scans of all root slots in `basic_rewriter::single_use` and the certified `single_use`. `check_query_state` recounts root slots independently.
- Dag-aware `can_flatten`/`single_use` now see goal-wide sharing. Results are equivalent and `test_batch_shared_import` still passes.

On `float_sin.c.75` query visits drop from 30.3M to 111k and time from 1.20 s to 0.76 s (`float_sin2.c.75`: 0.75 s). Isolated reruns show `Sydr_11872` unchanged at 0.58 s and the `mcm` files unchanged at about 1.2 s.

Regressions:
- `test_batch_query_roots` uses a 500-deep shared chain and 200 formulas. It requires batched query visits below 8 × (depth + count) and the same results as unbatched runs. It fails without the fix.
- `test_root_slot_counts` checks `is_root` across repeated roots, replace, `remove_root` and rollback.

All 20 focused arena selectors and the full `arena_rewriter` suite pass (117 s).

### Benchmark

![round 5 and round 6](arena_perf_qf_bv_small_r6.png)

Full run (`-T:2`, 20 workers, 63 s; session file `qf_bv_small_r6d.csv`). Round 5 figures were recounted from `qf_bv_small_r5.csv` with the same script:

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 6 (round 5: 5) | 22 (round 5: 28) |
| Arena-only timeouts | | 20 (round 5: 26) |
| Geometric mean arena/simplify, 1,342 files completed in both runs | 1.296 (round 5: 1.270) | |
| Files where arena is faster | 249 (round 5: 285) | |
| Files where arena is more than 1.2x and 50 ms slower | 558 (round 5: 542) | |
| sat/unsat disagreements | 0 | |

Remaining arena-only timeouts:
- `mcm`: `mcm_172`, `mcm_173`, `mcm_176`, `mcm_178`, `mcm_179`, `mcm_180`, `mcm_181`, `mcm_182`, `mcm_183`.
- Sydr: `master_yices_predicate_11872` and `_12524`, `bst_hdp_predicate_3422`, and `bst_yices_predicate_2474_41`, `_2772_96`, `_2921_0`.
- float: `float_gaussian.c.75`, `float_qurt.c.20`, `float_qurt.c.25`, `float_sin.c.125`, `float_sin2.c.125`.

`float_sin.c.75` and `float_sin2.c.75` no longer time out. The geometric mean and the slow-file count moved slightly in the wrong direction, within the noise of the 20-way runs: two earlier 20-worker runs of this round's code gave 1.314 and 1.28. There is no measurable aggregate gain. This round removed a quadratic case; it did not change the per-node constant factor that dominates most files. `Sydr_11872` (0.56 s in isolation) and the listed `mcm` files (1.2-1.4 s in isolation) exceed 2 s only under 20-way load. The stop conditions are not met.

### Next targets

- Per-node bookkeeping in `normalize` (Sydr: 59% revisits). This covers `shared` node-set inserts, two `record_rewrite` calls per node (`store_node_record` and `store_normal_form`), a `query_uses` `unordered_map` lookup on every enter (batch mode could read the arena's own query counts), and `active_rewrites`/`store_completed` traffic.
- `mcm`: `reduce_core` dispatch with mark/rollback per attempt, `junction`/`compare`, and publish/export.

## Round 7 (2026-12-24)

### Selection and counters

Round 7 took the five fastest arena-only timeouts from round 6 not addressed before: `mcm_176`, `float_qurt.c.25`, `20210219-Sydr_symbolic_memory_bst_yices_predicate_2474_41`, `float_gaussian.c.75` and `float_qurt.c.20`. All five reproduce in isolation at 2.6-6.5x slower than `simplify`. Counters (`-st -v:10`, Release, fastest of three isolated runs):

| File | `simplify` | `rewriter.steps` / `asts-created` | arena before | arena after | visits / revisits | allocations / peak nodes |
|---|---:|---|---:|---:|---|---|
| `mcm_176` | 0.19 s | 871,893 / 365,667 | 1.23 s | 1.01 s | 304,013 / 67,831 | 655,700 / 415,624 |
| `float_qurt.c.25` | 0.22 s | 594,069 / 261,551 | 0.98 s | 0.79 s | 201,773 / 55,132 | 347,766 / 182,239 |
| `Sydr_2474_41` | 0.23 s | 645,884 / 250,647 | 0.60 s | 0.53 s | 171,950 / 54,298 | 362,508 / 202,209 |
| `float_gaussian.c.75` | 0.23 s | 675,811 / 293,202 | 1.00 s | 0.85 s | 228,115 / 62,282 | 407,603 / 218,627 |
| `float_qurt.c.20` | 0.24 s | 594,069 / 261,551 | 0.96 s | 0.79 s | 201,713 / 55,072 | 347,684 / 182,228 |

Visits, revisits, allocations and peak nodes are unchanged: this round only lowers the per-node constant factor. The arena visits 35-40% as many nodes as `simplify` takes rewriter steps but allocates 1.3-1.9x as many nodes as `simplify` creates ASTs, so per-visit cost dominates. `mcm_176` also reports 1,780,943 comparison pairs.

### Profile

On `float_qurt.c.25` (ARM64 RelWithDebInfo), node-classification helpers (`is`, `get_kind`, `get_decl`, `arg`, `find`) took about 28% of arena-exclusive samples. Each accessor revalidated its handle although `find` had already done so, and `is` was out of line. `normalize` exclusive time (270 samples) came mostly from inlined `unordered_map` lookups of query-use counts, and every completed child still went through a pushed and popped frame. Some BV-rewriter symbols are misattributed due to identical-code folding.

### Fixes

- (a) `rewrite_arena` accessors (`get_kind`, `get_sort`, `get_decl`, `num_args`, `arg`) are inline and read the row unchecked after a validating `find`. The new `arena_table::app_decl`/`rewrite_arena::app_decl` returns the declaration or null. `rewrite_builder::is` is inline. `numeral`/`bv_numeral` use a single `app_decl`. `bv_numeral` drops a redundant normalization, because BV numeral declarations are already normalized modulo 2^w.
- (b) `query_uses` is a dense `unsigned_vector` indexed by AST id instead of an `unordered_map`. Query roots pin their ASTs, so ids are stable.
- (c) `normalize` consumes already-completed children in an inner loop without pushing a frame. The new statistic `arena.normalization-frames` counts pushed frames.

Isolated times: (a)+(b) took Sydr 0.60 → 0.57 s, gaussian 1.00 → 0.88 s, qurt.c.20 0.96 → 0.81 s, qurt.c.25 0.98 → 0.83 s, `mcm_176` 1.23 → 1.05 s. (c) took them to 0.53 / 0.83 / 0.79 / 0.78 / 1.02 s.

Regression `test_completed_children_frames` builds `h(g(x_i + 0, ...), g2(x_i + 0, ...))` with 64 shared children. It checks the result and requires at most 4 more frames than for `h(g(...), g(...))`. It fails when the frame-free path is disabled. All 20 focused arena selectors and the full `arena_rewriter` suite pass (116 s).

### Benchmark

![round 6 and round 7](arena_perf_qf_bv_small_r7.png)

Full run (`-T:2`, 20 workers, 64 s; session file `qf_bv_small_r7.csv`), compared with `qf_bv_small_r6d.csv` using the same script:

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 7 (round 6: 6) | 16 (round 6: 22) |
| Arena-only timeouts | | 14 (round 6: 20) |
| Geometric mean arena/simplify, files completed by both | 1.253 over 1,355 files (round 6: 1.298 over 1,350) | |
| Files where arena is faster | 298 (round 6: 249) | |
| Files where arena is more than 1.2x and 50 ms slower | 499 (round 6: 558) | |
| sat/unsat disagreements (both report only `unknown`/timeout) | 0 | |

Total wall time is 358 s for `simplify` and 474 s for `arena-simplify`.

Remaining arena-only timeouts:
- `mcm`: `mcm_172`, `mcm_176`, `mcm_178`, `mcm_180`, `mcm_181`, `mcm_182`, `mcm_183`.
- Sydr: `bst_hdp_predicate_3422`, `bst_yices_predicate_2772_96`, `_2921_0`.
- float: `float_gaussian.c.75`, `float_qurt.c.25`, `float_sin.c.125`, `float_sin2.c.125`.

`float_qurt.c.20` and `Sydr_2474_41` no longer time out. The remaining selected files take 0.8-1.0 s in isolation and still exceed 2 s under 20-way load. The stop conditions are not met.

### Next targets

- `find`/header access: a per-call kind switch plus a contains/size check; consider a dense header array.
- `mcm` comparison volume (1.78M pairs on `mcm_176`) in `junction`/`compare`.
- The cross-call `cache_map` (`unordered_map<expr*, cached>`) and `batch_roots` could be indexed by id.
- `import_expr`, export and `publish_cache` costs; allocation volume relative to `simplify`.

## Round 8 (2026-12-24)

### Selection and counters

Round 8 took the five fastest arena-only timeouts from round 7 not addressed before: `20210219-Sydr_symbolic_memory_bst_hdp_predicate_3422`, `float_sin.c.125`, `mcm_182`, `float_sin2.c.125` and `20210219-Sydr_symbolic_memory_bst_yices_predicate_2921_0`. All five reproduce in isolation at 2.3-5.5x slower than `simplify`. Counters (`-st -v:10`, Release, fastest of three isolated runs; `float_sin2.c.125` has the same counters as `float_sin.c.125`):

| File | `simplify` | `rewriter.steps` / `asts-created` | arena before | arena after | visits before → after | frames before → after | allocations before → after |
|---|---:|---|---:|---:|---|---|---|
| `Sydr_3422` | 0.25 s | 635,116 / 267,392 | 0.68 s | 0.49 s | 206,413 → 167,932 | 327,241 → 196,083 | 421,814 → 278,970 |
| `float_sin.c.125` | 0.30 s | 870,020 / 387,082 | 1.10 s | 0.64 s | 312,945 → 212,261 | 401,026 → 218,304 | 554,009 → 326,694 |
| `mcm_182` | 0.35 s | 1,514,293 / 622,808 | 1.91 s | 1.50 s | 565,608 → 565,607 | 570,633 → 565,607 | 1,225,262 → 827,810 |
| `float_sin2.c.125` | 0.29 s | 870,020 / 387,082 | 1.09 s | 0.64 s | same as `float_sin.c.125` | | |
| `Sydr_2921_0` | 0.29 s | 771,808 / 297,139 | 0.66 s | 0.42 s | 211,962 → 180,370 | 322,589 → 216,529 | 446,577 → 291,946 |

Arena visits are now 19-27% of `simplify`'s rewriter steps (37% on `mcm_182`), and allocations are 0.84-1.33x the ASTs `simplify` creates.

### Profile

`mcm_182` (ARM64 RelWithDebInfo) spends 28% of samples in `reduce_core` and 11% in `normalize` outside it. Another 11.5% goes to per-formula transaction work: importing the formula, exporting results, `publish_cache` (242 exclusive samples) and `restore`. Re-importing published cache results in `run_scoped` takes 5.8%, and destroying cache entries (`cached::~cached`) a further 86 exclusive samples. On `float_sin.c.125`, `export_expr` (242), `restore` (150 + 214) and `publish_cache` (119) together are a fifth to a quarter of arena samples.

Each formula of a batch ran in its own transaction:
1. normalize;
2. export every shared result into the cross-call `unordered_map<expr*, cached>`;
3. roll the arena back;
4. import those results again for later formulas.

A later formula that hits the cache gets the imported result, but the result's children have no rewrite records. A rewrite that looks through it, such as an extract of a shared concat, normalizes the whole reimported cone again. Instrumenting `float_sin.c.125` showed no input subterm normalized twice: 84k of the 196k visits to imported terms were to re-imported cached results.

### Fix

- Without proofs, a batch keeps each formula's work. `run_transaction` commits its transaction instead of rolling back, so the rewrite records serve later formulas directly. Batch mode no longer uses the expression cache, its export/publish, or the re-import of published results. Proof mode still rolls back, because proof records index a per-call trace.
- `begin_batch` marks the arena after registering the goal's roots. If `reset_cache` invalidates kept work in a batch (for example a `recfun` definition change or `updt_params`), the next formula first rolls back to that mark. `prepare_plugins` now runs in `run_scoped`, before the transaction opens, so that rollback never crosses an open transaction. A formula that throws also marks the kept work stale.
- Shared-result marks are kept with the batch. `can_flatten` reads query uses through a request's representative, and a processed request's representative is its result, which has no query uses. Within one formula the per-normalization `shared` set covers this, but a later formula started with an empty set. In that case it decomposed shared sums that unbatched rewriting keeps, for example `(= (bvadd T #x05) y)` → `(= T (bvadd y #xfb))`. The batch now owns that set (`batch_shared`); it is cleared with the kept work, because `node_set` holds bare row indices.

The first version, without kept shared marks, changed the `(apply arena-simplify)` output on 62 of 300 sampled QF_BV_small files. On `sage_app1_bench_1146` it produced `(not (= T4_28 #x0000ffdc))` instead of `(not (= (bvadd (bvneg T4_28) #x0000ffdc) #x00000000))`; legacy `simplify` also produces the first form. With shared marks kept, that output is identical to before the change and batched results equal unbatched results. The `mcm_182` visits are unchanged; its gain comes from removing export, publish, re-import and rollback. Peak memory rises on `float_sin.c.125` (295 → 321 MB) and drops on `mcm_182` (549 → 481 MB), because the expression cache is no longer used.

Regressions:
- `test_batch_keeps_work` builds a 300-deep rewritten chain under a shared concat with 36 extract formulas. It requires batched results equal to unbatched ones, also with an `updt_params` invalidation mid-batch, and fewer than 5 × depth normalization frames: 1,348 with the fix, 2,017 without.
- `test_batch_keeps_shared_marks` checks that batched equalities over a shared `bvadd` equal unbatched ones. It fails when the batch does not keep shared marks.

All 20 focused arena selectors and the full `arena_rewriter` suite pass (117 s).

### Benchmark

![round 7 and round 8](arena_perf_qf_bv_small_r8.png)

Two full runs (`-T:2`, 20 workers). The first (`qf_bv_small_r8.csv`, 66 s) ran under heavier host load: `simplify` timed out 15 times (round 7: 7), and 11 of its 20 arena-only timeouts finished in 0.07-0.36 s in isolation. The table and plot use the second run (`qf_bv_small_r8b.csv`, 59 s):

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 6 (round 7: 7) | 9 (round 7: 16) |
| Arena-only timeouts | | 7 (round 7: 14) |
| Geometric mean arena/simplify, files completed by both | 1.160 over 1,363 files (round 7: 1.253 over 1,355; first run: 1.153) | |
| Files where arena is faster | 395 (round 7: 298) | |
| Files where arena is more than 1.2x and 50 ms slower | 350 (round 7: 499) | |
| sat/unsat disagreements (both report only `unknown`/timeout) | 0 | |

Total time per file summed is 394 s for `simplify` and 461 s for `arena-simplify`.

Remaining arena-only timeouts: `mcm_180`, `mcm_182`, `mcm_183`, `float_sin.c.125`, `float_sin2.c.125`, `20210219-Sydr_symbolic_memory_bst_yices_predicate_2921_0` and `20210219-Sydr_symbolic_memory_linear_minigzip_predicate_565`. The selected files take 0.42-1.50 s in isolation and still exceed 2 s under 20-way load. The stop conditions are not met.

### Next targets

- `mcm`: 3.46M comparison pairs on `mcm_182` (`junction`/`compare`), and BV `reduce` dispatch.
- Per-node `rewrite_builder::mk` cost: a `func_decl` lookup per created node, and heap-growing `vector<node_id>` temporaries in BV `concat`/`bitwise`/`collect`.
- `find`/header access cost.

## Round 9 (2026-12-24)

### Selection

The five arena-only timeouts in `qf_bv_small_r8b.csv` with the fastest `simplify` time. In isolation (minimum of 3 runs, `-st`):

| File | `simplify` | `arena-simplify` before | after |
|---|---:|---:|---:|
| `20210219-Sydr_symbolic_memory_linear_minigzip_predicate_565` | 0.10 s | 0.16 s | 0.14 s |
| `mcm_180` | 0.17 s | 0.76 s | 0.62 s |
| `float_sin2.c.125` | 0.31 s | 0.65 s | 0.57 s |
| `mcm_182` | 0.34 s | 1.48 s | 1.12 s |
| `20210219-Sydr_symbolic_memory_bst_yices_predicate_2921_0` | 0.29 s | 0.42 s | 0.40 s |

Node and visit counts are unchanged by this round. For example, `mcm_182` has 565,607 normalization visits and 827,810 allocations, against 1,514,293 legacy rewriter steps and 622,808 created ASTs.

### Profile (`mcm_182`)

- `end_batch` rolled back the whole kept batch: 7.15% of samples. The tactic destroys the rewriter right afterwards anyway (`cleanup_tactical`).
- Instrumenting `reduce_core` per operator showed `or`: 148 calls took 0.19-0.21 s. These are disjunctions of up to 3,773 conjunctions, and sorting them (`sort_disjunctions`) cost 1.16M structural comparisons at about 130 ns each. Legacy also sorts about 67k operands in 99 disjunctions, but `ast_lt` is a stackless pointer descent.
  - The arena's `compare` built a frame stack and pair memo whenever the first differing children had equal shallow keys. That happened in 1.05M comparisons (`arena.comparison-walks`).
  - Each comparison also re-read both operands' rows through `find`.
- `=` (115k calls, 0.17 s), `bvadd` (87k, 0.15 s) and `bvsub` (43k, 0.08 s) spent most of their time in BV polynomial collection. Every `collect` allocated a `structural_index` and an `unordered_map`, and hashed each factor 4 levels deep. `normalize_eq` built all monomials even for equations like `(= X5 (bvadd (bvshl X0 S10) (bvshl X1 S11)))`, which it then leaves unchanged.

### Fixes

- `rewrite_builder::compare` first descends through the first differing child pairs without traversal state, like `ast_lt`. It falls back to the memoized lexicographic walk only when that path reaches a structurally equal pair (an unshared duplicate). On `mcm_182`, `arena.comparison-walks` dropped from 1.05M to 0.
- `rewrite_builder::sort_nodes` reads each operand's representative, shallow key and child representatives once. It then sorts an index permutation with the same `std::sort` and comparison results, so the order is identical to sorting with `compare`. Disjunction sorting and BV AC/sum sorting use it.
- BV `collect` matches up to 8 terms linearly with `equal`. It builds the structural hash buckets only for wider sums; the first match is the same as before.
- `normalize_eq` first checks cheaply whether the summands contain a numeral, a product or two equal summands. Without any of these, `collect` neither combines terms nor finds an offset, so the equation is left unchanged without building monomials.
- `arena-simplify` discards its rewriter at the end of each application instead of rolling the batch back with `end_batch`.

On `mcm_182`, per-operator `reduce_core` time is now:

| Operator | Before | After |
|---|---:|---:|
| `or` | 0.21 s | 0.16 s |
| `=` | 0.17 s | 0.13 s |
| `bvadd` | 0.15 s | 0.12 s |
| `bvsub` | 0.08 s | 0.06 s |

### Regressions

- `test_compare_first_child_fast_path` sorts a 200-wide disjunction of `(and (f (g p_i)) q)` given in reverse order. Each comparison must descend two levels. It requires sorted output and no comparison walks, and fails with the previous `compare`.
- `test_sort_nodes_matches_compare` (`rewrite_arena`) checks that `sort_nodes` equals `std::sort` with `compare` on shuffled operands with unshared duplicates, before and after a replacement. It fails when the equal-children fallback is removed.
- `test_bv_eq_normalization_precheck` covers commuted, cancelling, offset and unchanged sum equations. Removing the equal-summand check is also caught by an existing equation-planning test.
- `test_arena_simplify_tactic_discard` applies the tactic twice and reads its statistics.

All 20 focused arena selectors, `rewrite_arena` and the full `arena_rewriter` suite pass.

### Benchmark

![round 8 and round 9](arena_perf_qf_bv_small_r9.png)

`qf_bv_small_r9.csv` (`-T:2`, 20 workers, 64 s). The host was about 8% slower than in round 8: parse time summed to 329 s (round 8: 308 s), and `simplify` summed to 425 s (round 8: 394 s).

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 7 (round 8: 6) | 8 (round 8: 9) |
| Arena-only timeouts | | 5 (round 8: 7) |
| Geometric mean arena/simplify, files completed by both | 1.13 over 1,364 files (round 8: 1.16) | |
| Files where arena is faster | 453 (round 8: 395) | |
| Files where arena is more than 1.2x and 50 ms slower | 363 (round 8: 350) | |
| sat/unsat disagreements (both report only `unknown`/timeout) | 0 | |

The slow-file count rose with the host load: summed `simplify` time also rose 8%.

Remaining arena-only timeouts:

| File | `simplify` time under 20-way load |
|---|---:|
| `mcm_178` | 1.13 s |
| `mcm_182` | 1.80 s |
| `20210219-Sydr_symbolic_memory_bst_hdp_predicate_3422` | 1.84 s |
| `float_sin.c.125` | 2.02 s |
| `float_sin2.c.175` | 2.11 s |

The stop conditions are not met.

### Next targets

- Bookkeeping without proofs. On `mcm_182` the arena records 2.03M child-version entries, 102 MB of peak undo and 68 MB of peak history, for 828k allocations. Export rebuilds terms from these proof records (`version_term`, which reaches `register_node_core`).
- Per-node constant factors. `mcm_182` arena rewriting is about 1.4 s wall against about 0.4 s for legacy, after parsing (0.68 s).
## Round 10 (2026-12-24)

### Selection

The five arena-only timeouts in `qf_bv_small_r9.csv`.

Measurements use the ARM64 Release `build\z3.exe`. Each file runs both tactics through `check-sat-using` with `-T:30 -st -v:10`, and the table keeps the fastest of 3 runs. The "before" column is the baseline taken at the start of the round. The counter columns are from the final code. On `mcm_182`, the only selected file also measured in round 9, visits, revisits, allocations and peak nodes are unchanged.

| File | `simplify` | `arena-simplify` before | after | Legacy steps | Arena visits / revisits | Legacy ASTs created | Arena peak nodes |
|---|---:|---:|---:|---:|---:|---:|---:|
| `mcm_178` | 0.21 s | 0.68 s | 0.63 s | 936,371 | 325,377 / 71,189 | 392,757 | 474,305 |
| `mcm_182` | 0.34 s | 1.18 s | 1.08 s | 1,514,293 | 565,607 / 111,773 | 622,808 | 827,810 |
| `20210219-Sydr_symbolic_memory_bst_hdp_predicate_3422` | 0.25 s | 0.38 s | 0.37 s | 635,116 | 167,932 / 64,432 | 267,392 | 278,791 |
| `float_sin.c.125` | 0.29 s | 0.54 s | 0.49 s | 870,020 | 212,261 / 74,255 | 387,082 | 326,069 |
| `float_sin2.c.175` | 0.46 s | 0.75 s | 0.65 s | 1,216,668 | 296,860 / 103,855 | 541,182 | 456,068 |

The arena makes a quarter to a third as many visits (0.24-0.37x) as the legacy rewriter takes steps. Its peak node count is close to legacy's created ASTs: 0.84-1.33 times as many. Each visit costs more.

Peak memory (`max-memory`):

| File | `simplify` | `arena-simplify` |
|---|---:|---:|
| `mcm_178` | 132 MB | 292 MB |
| `mcm_182` | 254 MB | 481 MB |
| `Sydr_3422` | 143 MB | 173 MB |
| `float_sin.c.125` | 227 MB | 321 MB |
| `float_sin2.c.175` | 371 MB | 399 MB |

### Profile

All five files were sampled on the ARM64 RelWithDebInfo build (`out\build\ARM64-release`, `CMAKE_BUILD_TYPE=RelWithDebInfo`) with the VS Diagnostics CPU collector.
- `float_sin.c.125` and `Sydr_3422` were profiled before and during the fixes.
- `mcm_178`, `mcm_182` and `float_sin2.c.175` were profiled on the final code.

Inclusive shares of all samples, final code:

| File | Tactic | `normalize` | `reduce_core` | Bool `reduce` | BV `reduce` | `rewrite_builder::mk` | Export (`version_term`) | Bookkeeping (excl.) | Hottest exclusive arena function |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `mcm_178` | 48.4% | 36.5% | 24.0% | 9.8% | 10.7% | 6.8% | 4.9% | 3.5% | `find` (6.8%) |
| `mcm_182` | 51.9% | 40.0% | 27.0% | 10.7% | 12.2% | 8.2% | 4.1% | 3.6% | `find` (6.3%) |
| `float_sin2.c.175` | 37.8% | 31.2% | 18.7% | 1.4% | 15.7% | 8.4% | 2.8% | 2.2% | `find` (3.8%) |

Bookkeeping here is the exclusive samples in `append_record`, `ensure_version`, `save_node`, `adjust_query`, the journal `save` and `record_rewrite`. On `mcm`, `junction` (7.9-8.7%) and BV `polynomial` (5.6-6.6%) carry most of the reduction time. The next exclusive arena hotspots are `compare`, `identity_index::contains`, `equal` and `is`. On `float_sin2.c.175`, `concat` is still 5.9% inclusive after the fixes.

Findings that drove the fixes (`float_sin.c.125` unless noted):

- Proof and undo bookkeeping without proofs (`append_record`, `ensure_version`, `save_node`, `adjust_query`) is about 2% of samples on `float_sin.c.125`. It is not the main cost, despite its 0.6-2.0M child-version entries and 22-68 MB of history.
- `mk_func_decl` in `rewrite_builder::mk` takes about 0.1 µs per call: 0.03 s for 275k calls on `float_sin.c.125`, about 5% of arena time.
- Timing `reduce_core` per operator, `concat` was the most expensive operator on `float_sin.c.125`: 34k calls took 0.095 s. Its arguments averaged 17. 76% of the calls returned the unchanged node, but only after scanning every argument and rebuilding the same application; legacy returns `BR_FAILED`.
- The allocator (`memory::allocate`/`reallocate`/`deallocate`) was 12.8% of all samples on `float_sin.c.125`. `concat` was its largest direct arena caller: `vector<node_id>` temporaries grew through several reallocations per call. `bitwise` built two `u_map`s per call and `distinct` one `u64_map`, and these tables allocate when constructed. BV `collect` built an `std::unordered_map`, which allocates when constructed on MSVC. Every monomial heap-allocated its factor vector.
- Fusing adjacent numerals or contiguous extracts in `concat` allocated a node at every pairwise step. `((_ repeat 64) #b0)` allocated 63 intermediate numerals.

### Fixes

- `bv_rewriter::concat_changes` checks in one pass whether a concatenation has a nested concat, adjacent numerals or adjacent contiguous extracts of one term. Without any of these, `reduce` returns `BR_FAILED`, as legacy does.
- `concat` accumulates each numeral or extract run and builds it once when the run ends.
- Stack buffers replace hot `vector<node_id>` temporaries in `concat`, `bitwise` and `junction`, and the `sort_nodes` keys. Monomial factors are an inline `sbuffer<node_id, 2>`. `sort_nodes` sorts a raw range, so it accepts any buffer.
- The hash maps in `bitwise`, `distinct` and `collect` are allocated only when used (for wide operand lists or injective descents).

### Regression

`test_concat_run_fusion` rewrites `((_ repeat 64) #b0)` and a concatenation of all 64 single-bit extracts of a 64-bit `x`. It requires the numeral and `x`, with fewer than 8 and fewer than 72 arena allocations. The pairwise fusion fails the first bound.

All 20 focused arena selectors and the full `arena_rewriter` suite pass.

### Benchmark

![round 9 and round 10](arena_perf_qf_bv_small_r10.png)

`qf_bv_small_r10.csv` (`-T:2`, 20 workers, 59 s). Host load was close to round 8: parse time summed to 307 s (round 9: 329 s).

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 7 (round 9: 7) | 5 (round 9: 8) |
| Arena-only timeouts | | 3 (round 9: 5) |
| Geometric mean arena/simplify, files completed by both | 1.12 over 1,366 files (round 9: 1.13) | |
| Files where arena is faster | 435 (round 9: 453) | |
| Files where arena is more than 1.2x and 50 ms slower | 285 (round 9: 363) | |
| sat/unsat disagreements (both report only `unknown`/timeout) | 0 | |

Total time per file summed is 395 s for `simplify` and 433 s for `arena-simplify` (round 9: 425 s and 478 s).

The remaining arena-only timeouts are `mcm_178`, `mcm_182` and `mcm_183`. The stop conditions are not met.

### Next targets

- `mcm`: `=`, `bvadd` and `and` reductions that mostly leave the node unchanged (on `mcm_178`, 52k of 64k, 48k of 54k and all 48k), and the remaining `or` sort.
- Declaration lookups in `rewrite_builder::mk`, about 5% of arena time.
- `find`, the top exclusive arena function in every profile.
## Round 11 (2026-12-24)

### Selection

`qf_bv_small_r10.csv` has three arena-only timeouts: `mcm_178`, `mcm_182` and `mcm_183`. To fill the five slots I reran the 40 files with the largest arena/simplify slowdown (more than 1.2x and 50 ms) in isolation. None reproduced: the isolated arena/simplify ratios were 0.79-1.18, and every gap was under 10 ms. So this round has three files.

Each file runs both tactics through `check-sat-using` on the ARM64 Release `build\z3.exe`, with `-T:30 -st -v:10`; the table keeps the fastest of 3 runs. "Before" was measured at the start of the round. The counters are from the final code and equal the starting counts.

| File | `simplify` | `arena-simplify` before | after | Legacy steps | Arena visits / revisits | Legacy ASTs created | Arena peak nodes | Peak memory simplify / arena |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `mcm_178` | 0.20 s | 0.64 s | 0.58 s | 936,371 | 325,377 / 71,189 | 392,757 | 474,305 | 132 / 292 MB |
| `mcm_183` | 0.34 s | 1.12 s | 0.99 s | 1,514,293 | 565,606 / 111,773 | 622,808 | 827,809 | 254 / 481 MB |
| `mcm_182` | 0.34 s | 1.07 s | 0.96 s | 1,514,293 | 565,607 / 111,773 | 622,808 | 827,810 | 254 / 481 MB |

### Profile and instrumentation (`mcm_182`)

Temporary timing in `reduce_core` split each operator's calls into those that changed the node and those that failed or returned the same node:

| Operator | Calls | Unchanged |
|---|---:|---:|
| `bvadd` | 86,976 | 86,976 |
| `and` | 86,977 | 86,977 |
| `=` | 114,956 | 92,906 |
| `or` | 148 | 99 |

Every unchanged Boolean result was still reported as a rewrite (`BR_REWRITE_FULL`) after rebuilding the same application, which costs a declaration lookup and a hash-cons lookup. Legacy reports `BR_FAILED`.

For `bvadd`, the round 10 `sum_changes` pre-check recognized only 44,100 of the 86,976 unchanged sums. The others contain a negated summand, as in `(bvadd (bvshl X0 S10) (bvneg (bvshl X1 S11)))`. They still went through full polynomial collection and rendering.

Cross-theory reduction cost 0.02 s over 566k visits and is not a target.

On the final code, RelWithDebInfo profiles (inclusive share of all samples) give:

| File | Tactic | `normalize` | `reduce_core` | Bool `reduce` | `junction` | BV `reduce` | BV `polynomial` | `rewrite_builder::mk` | Export | Bookkeeping (excl.) | `find` (excl.) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mcm_178` | 52.5% | 37.5% | 24.7% | 9.9% | 8.3% | 10.5% | 2.8% | 5.4% | 6.2% | 3.3% | 8.0% |
| `mcm_183` | 55.3% | 42.6% | 29.0% | 11.5% | 9.7% | 12.5% | 3.6% | 7.2% | 4.7% | 3.3% | 8.1% |
| `mcm_182` | 55.9% | 42.9% | 28.9% | 11.4% | 9.7% | 12.5% | 3.1% | 6.8% | 4.7% | 3.8% | 8.0% |

BV `polynomial` dropped from 5.6-6.6% in round 10 to 2.8-3.6%.

### Fixes

- `basic_rewriter::reduce` reports `BR_FAILED` when the result is the input's representative, as legacy does. `junction` and `equality` build their result with the new `rewrite_builder::mk_like`, which returns the original node when it already is that application with the same argument representatives. This skips the declaration lookup and the hash-cons probe. `not` is reduced only over `true`, `false` or a negation.
- BV `sum_changes` also recognizes sums with negated summands. At width above one, `(bvneg t)` with `t` a plain term is a monomial with coefficient -1, and `render` builds it back as `(bvneg t)`. Duplicates are checked on the negated term, so `x + -x` still changes. At width one, -1 is 1 and the negation is rewritten away.
- `mk_shared_app` and `mk_current_app` skip the hash-cons lookup when an argument is a valid, unreplaced row with no uses.
  - Why this is safe: every row's edges are in its children's use lists, and edges leave a child only when the child is replaced. Rollback removes rows together with their edges. So no row was constructed over such a child, and the lookup must miss.
  - Effect: on `mcm_182`, 48% of constructions qualify, and none of their lookups had hit. Lookups drop from 1.39M to 1.12M and probes from 2.07M to 1.67M, with identical allocations.
  - An A/B on the same build (minimum of 5 runs) showed no time difference beyond noise. A miss costs only about 1.5 probes, and the new row is still hashed when it is inserted.

### Tests

New regressions, each verified to fail when its fix is disabled:
- `test_unchanged_reduce_reports_failed`: canonical `or`/`and`/`=`/`not`, a canonical sum and a canonical sum with a negated summand reduce to `BR_FAILED` without allocating. Unordered junctions and sums, `x + x`, `x + -x` and width-1 negations still rewrite.
- `test_unused_child_skips_lookup` (`rewrite_arena`): construction over an unused child does not look up, later constructions share the row, and rollback restores the unused state. The existing `test_construction_hashcons` covers a replaced child without uses, which must still be looked up.

Changed assertions:
- `structured_arena_parameters`, `basic_ite_rules` and `test_wide_normalization` now expect `BR_FAILED` for unchanged results.
- `test_signature_index_constants` keeps its probes-per-lookup bound, but its lookup floor drops from 10,000 to 8,000. The skipped lookups leave about 9,000, and adding formulas adds none because its pairs repeat.

All 20 focused arena selectors and the full `arena_rewriter` suite (125 s) pass.

### Benchmark

![round 10 and round 11](arena_perf_qf_bv_small_r11.png)

`qf_bv_small_r11.csv` (`-T:2`, 20 workers, 58 s). Parse time summed to 304 s (round 10: 307 s).

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 8 (round 10: 7) | 5 (round 10: 5) |
| Arena-only timeouts | | 2 (round 10: 3) |
| Geometric mean arena/simplify, files completed by both | 1.10 over 1,366 files (round 10: 1.12) | |
| Files where arena is faster | 512 (round 10: 435) | |
| Files where arena is more than 1.2x and 50 ms slower | 275 (round 10: 285) | |
| sat/unsat disagreements (both report only `unknown`/timeout) | 0 | |

Total time per file summed is 395 s for `simplify` and 422 s for `arena-simplify` (round 10: 395 s and 433 s).

The remaining arena-only timeouts are `mcm_182` and `mcm_183`; in isolation they take 0.96-0.99 s against 0.34 s for `simplify`. The stop conditions are not met.

### Next targets

- `junction` on `mcm` (8-10%): the `or` sort over thousands of conjunctions and the per-operand `identity_index`.
- `find` (8% exclusive in every profile): representative hops on argument reads.
- Peak memory: the arena uses about twice the legacy peak on `mcm`, driven by 2M child-version entries and 102 MB of peak undo.

## Round 12 (2026-12-24)

### Selection

`qf_bv_small_r11.csv` had two arena-only timeouts, `mcm_182` and `mcm_183`. Isolated reruns (best of 3) of the r11 slowdowns not addressed before reproduced three more: `2019-Wolf-fmbench_2018E_picorv32-pcregs-unrolled-nomem` (0.15 s against 0.03 s), `mcm_153` and `mcm_144` (0.09 s against 0.03 s).

### Measurements (`-st -v:10`, minimum of 3 runs, before, then after)

| File | simplify steps / ASTs | arena visits / allocations | comparison pairs | arena peak MB (simplify) | time simplify | arena before | arena after |
|---|---|---|---:|---|---:|---:|---:|
| mcm_182 | 1,514,293 / 622,808 | 565,607 / 827,810 | 2,821,165 then 2,117,572 | 480.6 then 428.3 (254.1) | 0.34 | 1.03 | 0.90 |
| mcm_183 | 1,514,293 / 622,808 | 565,606 / 827,809 | 2,821,165 then 2,117,572 | 480.6 then 428.3 (254.1) | 0.34 | 1.00 | 0.89 |
| Wolf picorv32-pcregs | 162,562 / 55,956 | 74,600 / 115,602 | 70,958 then 72,041 | 91.9 then 85.2 (50.2) | 0.03 | 0.14 | 0.13 |
| mcm_153 | 149,058 / 60,567 | 53,569 / 77,159 | 201,670 then 139,194 | 52.4 then 48.9 (39.7) | 0.03 | 0.08 | 0.08 |
| mcm_144 | 149,058 / 60,567 | 53,569 / 77,159 | 201,670 then 139,194 | 52.4 then 48.9 (39.7) | 0.03 | 0.08 | 0.08 |

### Profile

The RelWithDebInfo sampling profile of `mcm_182` was misleading. It put `internal_symbol_tables::get_str` (147 exclusive samples) under arena callers, which was code folding, and `memory::reallocate` at 8.5%. Snapshotting parameter values as fields and switching the logs to pages left time unchanged. Phase timers then split the tactic on `mcm_182`: query import 0.10 s, normalization 0.77 s, export 0.09 s, cleanup 0.04 s.

Scoped timers inside normalization:
- `reduce_core`: 629 ms in total, of which BV is 278 and Boolean 244.
- `sort_nodes`: 141 ms (68,800 calls; 88 of them with 64 or more operands, up to 3,773).
- `compare`: 109 ms over 1.2M calls.
- `allocate`: 175 ms over 828k rows.
- `mk_shared_app`: 257 ms; of that, lazy signature indexing of 655k rows took 72 ms.

The journal held 2.55M entries:
- 828k allocations;
- 784k node undos, from rewrite records;
- 941k query undos, from root registration at import.

There were no proof records or edge redirections.

### Fixes

- `rewrite_builder::sort_nodes` orders by an 8-node preorder prefix of shallow keys per operand, read once; `compare` decides only when prefixes run out or reach a binder. The order is unchanged.
- `arena_table::shape` reads a row's declaration, depth, arity and argument slots in one dispatch; `compare` and the prefix builder use it.
- `paged_log<T>` (fixed 4,096-entry pages) replaces the `svector`s of the undo journal, proof journal and child-version log.
- `find_app` reports its signature hash on a miss, and `index_new_row` enters the row built next with it (`mk_shared_app`, and `mk_current_app` without a stale match).
- BV `compare` builds the signed/unsigned bound rationals only when a side is a numeral.

### Validation

New regressions:
- `test_sort_nodes_prefix_keys`: same order as `compare`; operands that differ within the prefix walk no comparison pairs, while those sharing a large first child fall back.
- `test_shared_miss_indexes_row`: the next lookup costs exactly one signature find.
- `test_paged_log`.

Mutation checks: disabling the prefix keys or the eager entry fails its regression.

`test_compare_first_child_fast_path` now expects fewer comparison pairs than operands (5 for 200, previously more than 200), still with no memoized walks.

All 20 focused arena selectors and the full `arena_rewriter` suite (117 s) pass.

### Benchmark

![round 11 and round 12](arena_perf_qf_bv_small_r12.png)

`qf_bv_small_r12.csv` (`-T:2`, 20 workers, 58 s):

| | `simplify` | `arena-simplify` |
|---|---:|---:|
| Timeouts | 5 | 4 |
| Arena-only timeouts | | 2 (`mcm_182`, `mcm_183`) |
| Geometric mean arena/simplify, files completed by both | 1.10 over 1,369 files | |
| Files where arena is faster | 506 | |
| Files where arena is more than 1.2x and 50 ms slower | 296 | |

The full run is flat against round 11 within host noise. The isolated gains are 12-13% on `mcm` and 11% less peak memory. The stop conditions are not met. The perf schedule was stopped after this round, at the user's request, in favor of the sea-mlir comparison.

## Current comparison (2026-12-24, after the sea-mlir rounds)

The sea-mlir-guided rounds (`SEA_MLIR_COMPARE.md`, rounds 1-3) changed the arena rewriter between round 12 and this comparison:

- Results produced by hash-consing are marked shared, so they are not flattened into every reader.
- `extract` is not pushed into a shared `ite`.
- Boolean projections (`bit2bool`) of shared bit-vectors inherit their sharing and are not pushed through shared wide bitwise terms.
- Powers of two wider than 1,024 bits are computed without `rational`'s global cache.

All 20 focused arena selectors and the full `arena_rewriter` suite pass.

![round 12 and current](arena_perf_qf_bv_small_r13a.png)

`qf_bv_small_r13a.csv` (`-T:2`, 20 workers, 59 s), with a second run from the same code (`qf_bv_small_sea_r3.csv`):

| | round 12 | current | current, second run |
|---|---:|---:|---:|
| `simplify` timeouts | 5 | 7 | 8 |
| `arena-simplify` timeouts | 4 | 5 | 7 |
| Arena-only timeouts | 2 (`mcm_182`, `mcm_183`) | 2 (`mcm_182`, `float_sin.c.125`) | 5 |
| Geometric mean arena/simplify, files completed by both | 1.10 (1,369) | 1.04 (1,367) | 1.04 (1,363) |
| Files where arena is faster | 506 | 557 | 565 |
| Files where arena is more than 1.2x and 50 ms slower | 296 | 251 | 248 |
| Summed time on files completed by both, simplify / arena (s) | 381.6 / 414.1 | 384.4 / 410.9 | 400.3 / 431.2 |

The geomean, the number of files where arena is faster and the number of clearly slower files all improve over round 12, and both current runs agree on them. The timeouts vary between runs for both tactics:

- All arena-only timeouts are files whose parse time alone is 1.2-1.6 s, with arena and simplify within a few hundred ms of each other: `mcm_18x`, `float_sin*` and the `Sydr` predicates.
- The second run had heavier host load: its summed simplify time is 4% higher.

Stop conditions are not yet met. Arena still has timeouts that simplify avoids, the geomean is above 1.0, and about 250 files are more than 1.2x and 50 ms slower. The perf schedule resumes from this state.
## Round 13 (2026-12-24): per-formula overhead

**Selection.** Files were ranked by isolated tactic time: `-v:10` reports `:time` for `(apply T :print false)`, best of three. Files with the worst end-to-end ratio take at most 10 ms in isolation, so their ratio is noise. The five largest gaps:

| File | simplify (s) | arena (s) | simplify steps / output | arena visits / output |
|---|---:|---:|---:|---:|
| `mcm_182` | 0.31 | 0.91 | 604,660 output | 623,864 output |
| `mcm_179` | 0.15 | 0.50 | 799k steps, 329k ASTs | 296k visits, 431k allocations, 1.01M comparison pairs |
| `Bouvier_vlsat3_a84` | 0.15 | 0.39 | 841k steps, 360,456 output | 241k visits, 240,479 output |
| `picorv32_mutAX` | 0.06 | 0.21 | 353k steps, 114,472 output | 106k visits, 175k allocations, 76,803 output |
| `float_sin.c.125` | 0.24 | 0.45 | 870k steps, 153,119 output | 212k visits, 74k revisits, 124,315 output |

**Profiles** (RelWithDebInfo, ARM64, repeated `apply`):

- `Bouvier_vlsat3_a84`, 120,000 tiny assertions:
  - batch import 19.5%;
  - `run_transaction` 620 exclusive samples;
  - `params::get_bool` 173, plus `gparams::get_module`/string lookups, all per formula.
- `mcm_179`:
  - `normalize` 61% inclusive;
  - exclusive: `ast_manager::register_node_core` 1,036, `find` 840, `ast_table::push_erase` 404;
  - export 8%.

**Fixes** (`src/ast/arena`):

1. `prepare_plugins()` ran `refresh_global_rewriter_params()` for every formula: a `gparams` module lookup, a parameter copy and seven option reads. It now refreshes only when `gparams::generation()` changed. Local parameters are still applied by `updt_params`.
2. `import_expr` returns immediately for an expression already imported. Every formula of a batch is imported by `begin_batch`, so the per-formula checkpoint and work list were redundant.

A stack-allocated import work list was measured and showed no gain; it was reverted.

**Validation:**

- All 20 focused arena selectors and the full `arena_rewriter` suite pass.
- The existing global `rewriter.max_steps` test (`src/test/arena_rewriter.cpp`, around line 1358) changes a global default between two calls on one rewriter. It fails when the generation guard never refreshes, so the cache cannot hide a global change.

**Isolated outcome** (s): `mcm_182` 0.91→0.88, `mcm_179` 0.50→0.45, `Bouvier_vlsat3_a84` 0.39→0.35, `picorv32_mutAX` 0.21→0.20, `float_sin.c.125` 0.45→0.47 (noise).

![round 13](arena_perf_qf_bv_small_r13.png)

**Full benchmark** `qf_bv_small_r13.csv` (`-T:2`, 20 workers, 65 s):

| | before (r13a) | after (r13) |
|---|---:|---:|
| `simplify` timeouts | 7 | 9 |
| `arena-simplify` timeouts | 5 | 6 |
| Arena-only timeouts | 2 | 4 (`mcm_182`, `mcm_183`, `float_sin.c.125`, `float_gaussian.c.75`) |
| Geometric mean arena/simplify, files completed by both | 1.043 (1,367) | 1.047 (1,363) |
| Files where arena is faster | 557 | 575 |
| Files where arena is more than 1.2x and 50 ms slower | 251 | 272 |
| Summed time on files completed by both, simplify / arena (s) | 384.4 / 410.9 | 401.4 / 438.2 |

The run is within host noise of the previous one: summed simplify time is 4% higher. All four arena-only timeouts parse in 1.3-1.4 s and finish within 2.0-2.14 s. `simplify` returned `unknown` within the limit on these files, or timed out on them in r13a. In isolation:

- `mcm_183` takes 0.87 s with arena vs 0.32 s with simplify;
- `float_gaussian.c.75` takes 0.39 s vs 0.21 s.

**Where the time goes now.**

- On `Bouvier` and `mutAX`, arena's output is about a third smaller than simplify's. Part of the gap pays for more simplification (`bv_rewriter::bitwise` is 13% of the Bouvier profile) rather than overhead.
- On `mcm`, hash-consing (`register_node_core`, `ast_table`), representative `find` and `junction` sorting dominate. This is the same structural cost identified in round 12.

**Next.** The stop conditions are not met. At the user's request the next schedule switches to the sea-mlir feature comparison (lookahead, solve-eqs, linear forms).