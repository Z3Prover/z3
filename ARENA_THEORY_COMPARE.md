# arena-simplify across theories: comparison log

This file tracks comparisons of `simplify` and the arena tactics on a
per-theory SMT-LIB corpus. Each round records the binary, corpus, commands,
results and plots. The optimization plan at the end is written from measured
results only.

**Status: rounds r0 and r1 measured; optimization plan written (end of file).**
r0 found crashes in the solve-eqs pipeline and a harness bug; both are fixed
in r1. The corpus still lacks the 20 logics listed under Corpus.

## Configurations

| Name | Tactic | Meaning |
|---|---|---|
| `simplify` | `simplify` | legacy rewriter, default parameters |
| `arena` | `arena-simplify` | arena rewriter, default parameters |
| `arena_se_lin` | `(using-params arena-pipeline :arena_solve_eqs_drop_defs true :arena_linear true)` | arena normalization + solve-eqs (definitions dropped to the model trail) + BV linear forms + sharing |
| `arena_se_lin_la` | `arena_se_lin` + `:arena_query_lookahead true` | adds whole-query lookahead |

These match the `se_lin` and `se_lin_la` pipeline configurations used in
[SEA_MLIR_COMPARE.md](SEA_MLIR_COMPARE.md). `arena-pipeline` handles only
ground, quantifier-free input; on other input it skips without changing
anything (see
[SOLVE_EQS_DESIGN.md](SOLVE_EQS_DESIGN.md#quantified-formulas-are-not-a-reason-to-skip-ground-substitutions)).
`arena_linear` currently acts only on BV linear forms, so on pure
arithmetic logics the two pipeline configurations mostly measure solve-eqs and
lookahead.

The three requested comparisons are:

1. `simplify` vs `arena`;
2. `arena` vs `arena_se_lin`;
3. `arena` vs `arena_se_lin_la`.

## Measurement

- Harness: [scripts/arena_theory_compare.py](scripts/arena_theory_compare.py).
  Each (file, configuration) runs in a fresh z3 process. The benchmark is
  parsed without `check-sat`/`exit`/`get-*`; then the tactic is applied with
  `(apply (then TACTIC (echo "@@N" num-exprs)) :print false)`.
- Time is the wall time between the `@@P` marker printed after parsing and
  `@@N` printed after the tactic, so parsing is excluded. One run per pair,
  not best of several.
- Timeout: **2 s** per tactic run, measured from `@@P`; the process is then
  killed. Parsing has a separate 120 s limit, and parse failures are excluded
  from comparisons.
- Size: `num-exprs` of the goal before (`nodes_in`) and after (`nodes_out`).
- Results are appended to a JSONL file; the harness resumes from it.
- Plots and tables:
  [scripts/arena_theory_compare_plot.py](scripts/arena_theory_compare_plot.py).
  For each pair it draws a log-log time scatterplot with timeout and error
  bands, and an output-size scatterplot for files both complete, colored by
  theory group (arith, strings, arrays, bv, uf/dt, fp, quantified). It also
  prints Markdown tables of status counts and per-logic geomean ratios.

Binary: a private copy of the checkout build,
`C:\smtlib-benchmarks\tools\z3-d88db39a9.exe` (build hashcode `d88db39a9`,
SHA-256 `655ab081ea3378dd908fa3f1ac8f18f6d6f8ca01a492573d161b7e87ac8096cd`).
The checkout's working tree had uncommitted arena changes when it was built.
Rebuilding `build\z3.exe` does not affect measurements until this copy is
replaced, and any replacement must be recorded in a new round.

Commands for a round (`rN` is the round name):

```powershell
python scripts\arena_theory_compare.py --out C:\smtlib-benchmarks\compare\rN.jsonl --timeout 2 --jobs 8
python scripts\arena_theory_compare_plot.py C:\smtlib-benchmarks\compare\rN.jsonl --prefix arena_theory_compare\rN > arena_theory_compare\rN.md
```

`--jobs 8` with `-memory:1024` per process fits about 8 GB. Reduce it if other
work shares the host.

## Corpus

Built by `C:\smtlib-benchmarks\tools\arena_theory_corpus.py` from the SMT-LIB
2025 non-incremental release (Zenodo record 16740866). Each archive is checked
against its MD5 and the files are stored in
`C:\smtlib-benchmarks\arena-theory-corpus\<logic>\`, with the manifest in
`arena-theory-corpus.json` and a summary in `arena-theory-corpus\index.tsv`.

Selection: inputs up to 2 MiB, in a seeded round-robin over benchmark
families (seed `arena-theory-2026-12-25`). A candidate is **accepted** when
both `simplify` and `arena-simplify` complete within 10 s and 1 GB with the
pinned binary. Up to 500 accepted inputs are kept per logic.
**Arena failures** (`simplify` completes but `arena-simplify` errors,
crashes or times out) are included in the same per-logic directories and
marked `arena-failures` in the manifest, as leads for revising the arena code.
Candidates that `simplify` itself cannot process are excluded.

Current contents: 9,857 accepted and 37 arena-failure inputs in 26 logics.

| Logic | Inputs in release | Tested | Accepted | Arena failures | Families |
|---|---:|---:|---:|---:|---:|
| QF_ABV | 15148 | 770 | 500 | 6 | 21 |
| QF_ALIA | 176 | 176 | 176 | 0 | 6 |
| QF_ANIA | 157 | 154 | 154 | 0 | 6 |
| QF_AUFBV | 75 | 73 | 73 | 0 | 6 |
| QF_AUFLIA | 1303 | 770 | 500 | 0 | 7 |
| QF_AUFNIA | 17 | 15 | 15 | 0 | 1 |
| QF_AX | 551 | 551 | 500 | 0 | 4 |
| QF_BV | 46191 | 770 | 500 | 0 | 55 |
| QF_DT | 8700 | 770 | 500 | 0 | 3 |
| QF_IDL | 2528 | 770 | 500 | 0 | 21 |
| QF_LIA | 13306 | 770 | 500 | 0 | 32 |
| QF_LIRA | 7 | 7 | 7 | 0 | 1 |
| QF_LRA | 1753 | 770 | 500 | 0 | 17 |
| QF_NIA | 25452 | 770 | 500 | 0 | 15 |
| QF_NIRA | 3 | 3 | 3 | 0 | 2 |
| QF_NRA | 12154 | 770 | 500 | 17 | 16 |
| QF_RDL | 255 | 252 | 252 | 0 | 6 |
| QF_S | 22172 | 770 | 500 | 0 | 10 |
| QF_SLIA | 84411 | 770 | 500 | 0 | 14 |
| QF_UF | 7503 | 770 | 500 | 0 | 9 |
| QF_UFBV | 2539 | 770 | 500 | 2 | 7 |
| QF_UFDT | 203 | 177 | 177 | 0 | 2 |
| QF_UFIDL | 628 | 583 | 500 | 0 | 11 |
| QF_UFLIA | 659 | 647 | 500 | 2 | 4 |
| QF_UFLRA | 1284 | 770 | 500 | 0 | 4 |
| QF_UFNIA | 635 | 615 | 500 | 10 | 7 |

Logics with fewer than 500 accepted inputs have fewer eligible inputs in the
release. The Inputs column counts every `.smt2` file in the release archive,
before the 2 MiB size limit.
QF_BV is in the corpus from an earlier run; `C:\bench\inputs\QF_BV_small`
(1,376 files) remains the main BV set.

Still to add when CPU work resumes (the builder resumes from its cache):
QF_UFDTLIA, QF_UFDTNIA, QF_FP, QF_BVFP, QF_ABVFP, QF_UFBVDT, QF_SNIA, and the
quantified logics LIA, LRA, NIA, NRA, UF, UFLIA, UFNIA, AUFLIA, ALIA, UFDT,
UFDTLIA, BV, UFBV. The quantified logics test `arena-simplify` under binders;
`arena-pipeline` skips their quantified files.

Known arena failures from corpus selection (10 s limit):

- QF_NRA: all 17 are `20161105-Sturm-MBO`; `arena-simplify` times out where
  `simplify` takes 0.1-0.5 s. The harness check reproduced one
  (`mbo_E5E19`, 61,159 input nodes): `simplify` 0.029 s, all three arena
  configurations time out at 2 s.
- QF_ABV (6), QF_UFBV (2), QF_UFLIA (2), QF_UFNIA (10): not yet examined.

## Rounds

### r0 (2026-12-25): crashes found

Binary `C:\smtlib-benchmarks\tools\z3-arena-r0.exe` (hashcode `d88db39a9`
plus the uncommitted arena tree, SHA-256
`2EA474AB4696886DDAF62416552495C44C323EB5AFFF273EECCFD180C4764D0C`), 2 s
timeout, `--jobs 10`, 39,576 runs in 717 s. Tables:
[r0.md](arena_theory_compare/r0.md).

| config | ok | timeout | crash |
|---|---:|---:|---:|
| simplify | 9892 | 2 | 0 |
| arena | 9839 | 52 | 3 |
| arena_se_lin | 9251 | 570 | 73 |
| arena_se_lin_la | 9246 | 569 | 79 |

Findings:

- **Harness bug.** When a tactic decides the goal, `then` stops before the
  `@@N` probe. These 2,058 runs were counted as crashes. The harness now
  records them as `ok` with `decided: true`, and they were rerun.
- **Stale solve-eqs paths** (exit 114 and 0xC0000409; QF_NRA 54, QF_ANIA 7,
  QF_NIA 4, QF_LIA 2, QF_BV 1 per pipeline configuration). In the costed
  phase, stacked trials keep accepted substitutions applied, which can
  rewrite a later candidate's path. The BV/arith/FF multiplication inverses
  then failed their VERIFY, the datatype inverse was null, or the walk could
  solve for the wrong node. Fixed in r1: a candidate records the node at
  each path step; if the path changed, `apply` enumerates candidates again
  from the current equation and solves only a candidate that the plugin
  still offers with the same variable and path.
- **Memouts at 1 GB** (exit 101): certora QF_UFNIA `0036`, `0048`, `0062`
  (also `arena-simplify`) and firewire/ponylink QF_UFBV (pipelines). On
  `0062`, `arena-simplify` peaks at 3.2 GB and 21.6 s against 0.93 GB and
  4.6 s for `simplify`. Not fixed yet (plan item 5).

### r1 (2026-12-26): stale-path fix and quadratic sum merge

Binary `C:\smtlib-benchmarks\tools\z3-arena-r1.exe` (hashcode `d88db39a9`
plus the uncommitted arena tree, SHA-256
`C97D989603445C56A54860EA60060EA586741F20CA4EB5BF20E8E756FE007D09`).
Changes since r0:

- the stale-path fix above;
- `arith_rewriter::collect` merges monomials through hash buckets of
  structural factor hashes instead of comparing each new monomial with
  every earlier one. On QF_LIRA `tdf.locals.nosummaries` (17k nodes) this
  was the top of the profile (`rewrite_builder::equal` and table
  accessors). The merge result is unchanged (identical output), and
  arena timeouts drop from 52 to 29.

Same settings (2 s, `--jobs 10`), 39,576 runs in about 800 s. Full
per-logic tables: [r1.md](arena_theory_compare/r1.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9889 | 5 | 0 | 410 | 68.8 | 0.0003 | 0.011 |
| arena | 9862 | 29 | 3 | 348 | 352.8 | 0.0033 | 0.088 |
| arena_se_lin | 9348 | 543 | 3 | 654 | 995.5 | 0.0090 | 0.301 |
| arena_se_lin_la | 9347 | 543 | 4 | 664 | 1004.7 | 0.0094 | 0.302 |

All remaining crashes are the 1 GB memouts listed under r0.

#### 1. simplify vs arena (defaults)

![time](arena_theory_compare/r1_simplify_vs_arena_time.png)
![nodes](arena_theory_compare/r1_simplify_vs_arena_nodes.png)

Over 9,860 files where both complete, arena takes **3.01x** the time of
`simplify` (geomean) and its output has **1.037x** the nodes. Arena is
smaller on 2,937 files and larger on 4,010.

- Time: worst on small arithmetic inputs, where the absolute times are
  milliseconds: QF_LIRA 12.7, QF_UFIDL 9.7, QF_RDL 9.2, QF_IDL 8.6,
  QF_UFDT 7.3, QF_AUFNIA 7.2, QF_LRA 6.5, QF_LIA 5.1, QF_UFLIA 4.7.
  Close to parity: QF_S 1.03, QF_SLIA 1.12, QF_AX 1.27, QF_AUFLIA 1.29.
- Nodes: arena is smaller on BV-heavy logics (QF_BV 0.80, QF_UFBV 0.84,
  QF_AUFBV 0.88, QF_RDL 0.90). It is larger on integer logics: QF_SLIA
  1.25, QF_NIRA 1.24, QF_UFLIA 1.21, QF_AUFLIA 1.19, QF_UFNIA 1.16,
  QF_ALIA 1.14.

#### 2. arena vs arena + solve-eqs + linearization

![time](arena_theory_compare/r1_arena_vs_arena_se_lin_time.png)
![nodes](arena_theory_compare/r1_arena_vs_arena_se_lin_nodes.png)

Over 9,346 files where both complete, the pipeline shrinks the output to
**0.688x** the nodes (smaller on 5,213 files, larger on 1,006) and takes
**2.59x** the time. It times out on 516 files where `arena` completes:
QF_LIA 72, QF_LRA 68, QF_NIA 66, QF_NRA 43, QF_IDL 42, QF_RDL 38,
QF_UFNIA 37, QF_BV 25. The largest reductions are QF_UFBV 0.28, QF_UF
0.44, QF_ABV 0.48 and QF_BV 0.55. The slowest are QF_ALIA (20x), QF_LIRA
(19.6x), QF_AUFNIA (6.6x), QF_LRA (4.9x) and QF_ANIA (4.3x).

#### 3. arena vs arena + solve-eqs + linearization + lookahead

![time](arena_theory_compare/r1_arena_vs_arena_se_lin_la_time.png)
![nodes](arena_theory_compare/r1_arena_vs_arena_se_lin_la_nodes.png)

Against `arena`: **2.64x** time, **0.681x** nodes. Against
`arena_se_lin`, lookahead costs 1.023x time and gives 0.990x nodes: smaller
on 206 files, larger on 4. The gains are concentrated in BV logics (QF_ABV
0.41 vs 0.48, QF_BV 0.54 vs 0.55). On the arithmetic, array and string
logics, lookahead changes almost nothing.

### r2 (2026-12-26): sea-mlir rules and comparison normal form

Binary `C:\smtlib-benchmarks\tools\z3-arena-r2.exe`, SHA-256
`3647A6964FB940ED27A3711772C6BB529509115CF75B7BF3419E3CE79A5019A3`.
Changes since r1:

- the SEA_MLIR_FEATURES rules §1-§6: `ite(c,v1,v2) = v3` for values of any
  sort (in `basic_rewriter`), swapped-arm ite chains, sliced/range
  comparisons that reuse an existing extract, sign-extension equality,
  and trailing-zero refutation;
- Boolean equality cancellation (`(a=b)=a -> b`) and n-ary xor
  cancellation; the xor is kept unless something cancels or folds;
- plan item 4: comparisons split their terms by sign,
  `sum(pos) op sum(neg) + k`, unless `arith_lhs`, `arith_ineq_lhs` or
  `eq2ineq` is set. `x = y` stays `x = y` instead of
  `(+ x (* -1 y)) = 0`.

Full tables: [r2.md](arena_theory_compare/r2.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 410 | 64.9 | 0.0003 | 0.010 |
| arena | 9858 | 33 | 3 | 354 | 354.1 | 0.0034 | 0.097 |
| arena_se_lin | 9325 | 564 | 5 | 681 | 860.0 | 0.0085 | 0.247 |
| arena_se_lin_la | 9321 | 570 | 3 | 691 | 861.5 | 0.0086 | 0.254 |

- The node ratio of arena to `simplify` drops from 1.037 to **0.950**.
  Arena is larger than `simplify` on 979 files, down from 4,010. Arena
  output is larger than its input on 2,265 files (+7.9M nodes), down from
  4,960 (+15.3M).
- Regression: pipeline timeouts rise from 543 to 564, with 175 new and
  152 fixed. 105 of the new ones are QF_UFNIA certora files. Equations
  in the new form make solve-eqs run more phases with long runs of
  costed trials, and every one of them is rejected.

### r3 (2026-12-26): rejection budget for costed solve-eqs trials

Binary `C:\smtlib-benchmarks\tools\z3-arena-r3.exe`, SHA-256
`32A9433DD251B4A4BF5B91714F3946110B8E8E5A768FE2E9DA73B18CCF48037E`.
Changes since r2:

- new parameter `arena_solve_eqs_max_rejections` (default 32, 0 =
  unlimited), the first step of plan item 1. After that many consecutive
  cost-rejected trials, solve-eqs stops the optional costed search; the
  count covers all phases of one `reduce` call. Example: certora
  `lia-splits/0022` takes 1.02 s, down from 7.6 s in r2 (0.16 s in r1),
  and its output is smaller than in r1 (11,754 vs 13,337).
  `SIMPLEBITADDER_COMPOSE_11` takes 0.85 s instead of timing out, and its
  output has 7,446 nodes vs 10,873;
- cached extract declarations and short-circuited trailing-zero/min/max
  scans in the BV rewriter.

Full tables: [r3.md](arena_theory_compare/r3.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 410 | 66.0 | 0.0003 | 0.010 |
| arena | 9868 | 23 | 3 | 354 | 300.8 | 0.0028 | 0.080 |
| arena_se_lin | 9441 | 450 | 3 | 680 | 820.1 | 0.0072 | 0.222 |
| arena_se_lin_la | 9433 | 457 | 4 | 689 | 816.7 | 0.0073 | 0.229 |

| comparison (geomean, both ok) | r1 time | r3 time | r1 nodes | r3 nodes |
|---|---:|---:|---:|---:|
| arena / simplify | 3.01 | **2.75** | 1.037 | **0.950** |
| se_lin / arena | 2.59 | **2.31** | 0.688 | **0.678** |
| se_lin_la / arena | 2.64 | **2.36** | 0.681 | **0.672** |

- Pipeline timeouts: 450, down from 543 (r1) and 564 (r2). Arena timeouts:
  23, down from 29. Total arena time is 15% below r2.
- The "crashes" are all exit code 101 (1 GB memout) on the same files
  as before: certora `lia/0048`, `lia/0062`, `lia-splits/0036`, and
  firewire/ponylink in the pipeline. This is plan item 5.
- Remaining growth: on `uf/dt` inputs, arena output is larger than the
  input on 1,183 files (17.0M -> 24.3M nodes). Arithmetic: 610 files
  (7.16M -> 7.78M). The legacy `simplify` grows 4,598 files (63.9M ->
  86.5M nodes).

Per-theory-group scatter plots (one panel per group; the diagonal marks
parity):

#### 1. simplify vs arena

![time per group](arena_theory_compare/r3_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r3_simplify_vs_arena_categories_nodes.png)

#### 2. arena vs arena + solve-eqs + linearization

![time per group](arena_theory_compare/r3_arena_vs_arena_se_lin_categories_time.png)
![nodes per group](arena_theory_compare/r3_arena_vs_arena_se_lin_categories_nodes.png)

#### 3. arena vs arena + solve-eqs + linearization + lookahead

![time per group](arena_theory_compare/r3_arena_vs_arena_se_lin_la_categories_time.png)
![nodes per group](arena_theory_compare/r3_arena_vs_arena_se_lin_la_categories_nodes.png)

Combined plots: [time](arena_theory_compare/r3_simplify_vs_arena_time.png),
[nodes](arena_theory_compare/r3_simplify_vs_arena_nodes.png). The output
growth table is at the end of [r3.md](arena_theory_compare/r3.md).
### r4 (2026-12-26): undo journal and per-formula set sizing

Binary `C:\smtlib-benchmarks\tools\z3-arena-r4.exe`, SHA-256
`FBBCA97771CB05FB3E80C3B105B5B461A5527D312D09F3713D71ECC62CEEBE8C`.
Plan item 5 (memory) and a hotspot found while profiling it. Changes since r3:

- `rewrite_arena::forget_undo` drops the undo journal and makes the current
  state permanent. Checkpoints taken before it no longer validate: a
  checkpoint at journal position 0 now carries a fresh base serial.
- `arena-simplify` starts its batch with `begin_batch(false)`. It discards
  the rewriter after the call, so it keeps no journal for imported query
  roots or for committed formulas. Such a batch cannot be ended; the
  rewriter is discarded instead. A stale batch keeps its permanent work,
  which is still equivalent to its input.
- The arena-pipeline simplifier's solver is local and is read only after
  `reduce` succeeds. `solve_eqs_arena::set_permanent` drops its outer
  transaction. With no open trial, assertions, substitutions and full
  renormalizations then drop the journal as they go. On firewire
  `tree.1.prop2_ab_reg_max`, phase 1 substituted 15k definitions and left
  23M undo records; peak memory drops from 975 MB to 125 MB.
- `normalization::active_rewrites` is a sparse hash set. As a dense
  `uint_set`, it was rebuilt for each formula and zeroed memory up to the
  newest row: quadratic over the 238k formulas of certora `lia/0062`, where
  it took 39% of the time. `arena-simplify` on that file now takes 7.9 s
  instead of 16.8 s.

Full tables: [r4.md](arena_theory_compare/r4.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 410 | 66.2 | 0.0003 | 0.010 |
| arena | 9869 | 22 | 3 | 354 | 263.1 | 0.0027 | 0.069 |
| arena_se_lin | 9444 | 448 | 2 | 680 | 815.9 | 0.0071 | 0.225 |
| arena_se_lin_la | 9443 | 449 | 2 | 691 | 823.2 | 0.0075 | 0.232 |

- Arena time is 13% below r3 (263 s vs 301 s), and arena/simplify is 2.64x
  (geomean, r3: 2.75). Node ratios are unchanged (0.949, 0.678, 0.671).
- The firewire and ponylink pipeline memouts are gone.
- The remaining memouts are the certora `lia/0048`, `lia/0062` and
  `lia-splits/0036` files. Parsing alone needs 930 MB of the 1 GB limit,
  and `simplify` adds under 70 MB. The arena still holds about 300 bytes per
  row: rows with use lists (about 100 B), proof/version records (about
  80 B), bridge maps and pins.

![time per group](arena_theory_compare/r4_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r4_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r4_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r4_arena_vs_arena_se_lin_categories_nodes.png)

### r5 (2026-12-26): arena rewriting never enlarges a goal

Binary `C:\smtlib-benchmarks\tools\z3-arena-r5.exe`, SHA-256
`4F76808C4A22FE2A521905D9BFB87DA68A910940944F467321B47BEB42EB2419`.
Size is the goal's shared DAG (`goal::num_exprs`), as the harness measures
it. The new parameter `arena_no_expand` (default true) guards both tactics.

- **arena-simplify**:
  1. Apply all rewrites. Keep the result if it is decided or its
     `num_exprs` is at most the input's.
  2. Otherwise start again from a copy of the input. Keep a formula's
     rewrite only if it adds no more nodes to the output DAG built so far
     than the original formula would. Shared structure counts once.
     - A rewrite is counted as the goal stores it: goal updates split `and`
       and `(not (or ..))` and may create negations, so its parts come from
       a scratch goal in the same proof mode.
  3. If that still grows, return the input unchanged.
  - Statistics: `arena-simplify.kept-originals`,
    `arena-simplify.goal-reverts`.
- **arena-pipeline**: copy the input goal and run the pipeline. If the
  result is a single consistent goal larger than the input, return the copy,
  with its original model converter, proofs and dependencies.
  - Statistic: `arena-pipeline.goal-reverts`.
- Why step 1 comes first: an earlier per-formula-only variant (`r5greedy`)
  lost 11 decided goals.
  - Example, Rodin `QF_AUFLIA`: `(< n d)` becomes `(not (<= d n))` and
    `(not (<= (+ n 1) d))` becomes `(<= d n)`. Each rewrite adds a node,
    but together they let `elim_redundancies` close the goal.
- Counting caveat: `num_exprs` undercounts degenerate unary associative
  applications such as `(bvxnor x)` by one. The base-commit binary does the
  same. Here the guard then treats a tie as growth, which only keeps the
  input.
- Tests and fixtures:
  - `test_arena_tactics_no_expand` covers the greedy fallback, the
    decided-goal case and the pipeline revert. Each guard branch was mutated
    to confirm the test fails.
  - 18 fixtures expected growing rewrites (`bvxnor` → `bvnot`/`bvxor`,
    rotate → concat/extract, `fp.sub` → `fp.add`/`fp.neg`, select/store →
    `ite`, factor splits, tamagotchi bits). They now record the guarded
    default and an `extra:` section with `:arena_no_expand false`, which
    still checks each rule.

Full tables: [r5.md](arena_theory_compare/r5.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 395 | 66.2 | 0.0003 | 0.010 |
| arena | 9869 | 22 | 3 | 339 | 265.9 | 0.0027 | 0.070 |
| arena_se_lin | 9442 | 450 | 2 | 666 | 809.1 | 0.0070 | 0.222 |
| arena_se_lin_la | 9439 | 453 | 2 | 676 | 811.2 | 0.0073 | 0.226 |

(In this table, decided means `nodes_out <= 1`, the same count for r4.)

Output larger than the run's own input (ok runs that did not decide the
goal):

| config | r4 files | r4 extra nodes | r5greedy files | r5 files | r5 extra nodes |
|---|---:|---:|---:|---:|---:|
| simplify | 4,598 | 22.6M | 4,598 | 4,598 | 22.6M |
| arena | 2,270 | 8.0M | 0 | 0 | 0 |
| arena_se_lin | 1,625 | 7.3M | 0 | 0 | 0 |
| arena_se_lin_la | 1,623 | 7.3M | 0 | 0 | 0 |

The r5greedy column is the per-formula variant without step 1.

- Total arena output is 70.5M nodes, down from 78.5M in r4. The pipeline
  outputs are 43.2M, down from 50.7M.
- Geomean node ratio arena/simplify is 0.916 (r4: 0.949). Pipeline vs
  arena: 0.668, and 0.662 with lookahead.
- Time is unchanged: arena/simplify 2.66x geomean (r4: 2.64x), and arena
  takes 265.9 s in total (r4: 263.1 s).
- Arena output is still larger than `simplify` output on 811 of 9,867
  files (r4: 979). The input does not grow there; `simplify` shrinks
  further.
  - QF_S, QF_LIA, QF_LRA and QF_ABV account for most of them. This is
    the remaining normal-form gap.

![time per group](arena_theory_compare/r5_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r5_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r5_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r5_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r5_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r5_arena_vs_arena_se_lin_la_categories_nodes.png)

### r6 (2026-12-26): linear-time string search

Binary `C:\smtlib-benchmarks\tools\z3-arena-r6.exe`, SHA-256
`ED3D481289F3EBA7AFF3BB9E87B3373749A221879A632397FAE03DD993AA6B4A`.
This round targets pipeline timeouts on tiny inputs.

- **Symptom**: `QF_SLIA`/`QF_S` `20250410-matching` files with 154-628
  nodes took 0.2 ms with `arena-simplify` but timed out in the pipeline.
  `sub-find-sat-2` took 11 s.
- **Cause**: solve-eqs substitutes 1 MB and 39 KB string literals into 24
  chained `str.replace` and `str.indexof` terms, which the seq rewriter
  then folds.
  - The profile shows 95% of the time in `zstring::replace` and
    `zstring::indexofu`. All `zstring` searches compared directly, at
    O(n·m) cost, and the literals contain long runs of `x`.
  - Legacy `solve-eqs; simplify` uses the same code and takes 0.9 s.
- **Change**: `replace`, `contains`, `indexofu` and `last_indexof` share
  one search.
  - Patterns longer than 8 characters use Knuth-Morris-Pratt, which is
    linear. `last_indexof` uses the same search on the reversed strings.
  - `replace` copies the prefix, replacement and suffix in bulk.
  - The semantics are unchanged, including the empty-pattern and offset
    edge cases and replacing only the first occurrence.
- **Tests** (`zstring` suite):
  - 4,000 random two-letter cases against `std::string`, covering patterns
    on both sides of the threshold, every offset and all four operations.
  - A 400k-character run with a 40k near-miss pattern. Forcing direct
    search makes this test run past 60 s.
- **Effect**: `sub-find-sat-2` takes 0.47 s instead of 11 s. 25 of the 27
  matching timeouts now finish in under 0.7 s; `sub-find-sat-5`/`-6` take
  1.8-2.5 s including parsing.
  - The remaining time on those two is copying and hashing the 1 MB result
    literals: `parameter` copies, `string_hash` and the `value()` copy.

Full tables: [r6.md](arena_theory_compare/r6.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9891 | 3 | 0 | 395 | 64.3 | 0.0003 | 0.010 |
| arena | 9869 | 22 | 3 | 339 | 269.7 | 0.0027 | 0.072 |
| arena_se_lin | 9470 | 422 | 2 | 691 | 824.6 | 0.0072 | 0.234 |
| arena_se_lin_la | 9468 | 424 | 2 | 702 | 830.0 | 0.0073 | 0.234 |

- Pipeline timeouts: 450 → 422, and 453 → 424 with lookahead.
  - 26 matching files are fixed in each configuration (13 `QF_S`, 13
    `QF_SLIA`).
  - About 5 files changed status in each direction at the 2 s boundary;
    these were already near the limit.
- Pipeline decided goals: 666 → 691.
- Growth against input is still 0 files for all arena configurations.
- Node ratios are unchanged: arena/simplify 0.916, pipeline/arena 0.656.
- Total time on ok runs rises slightly (809 s → 825 s), because the newly
  completing files add their time.

![time per group](arena_theory_compare/r6_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r6_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r6_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r6_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r6_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r6_arena_vs_arena_se_lin_la_categories_nodes.png)

### r7 (2026-12-26): quotient isolation off by default; indexed pair search

Binary `C:\smtlib-benchmarks\tools\z3-arena-r7.exe`, SHA-256
`4318C260B8D44C28900F21FFF4B905439B16832A9EF440692A6771AC1E5B54DA`.
This round targets pipeline timeouts on small integer circuits.

- **Symptom**: QF_LIA `CIRC/multiplier/MULTIPLIER_12` (517 nodes) takes
  2 ms with `arena-simplify` but times out in the pipeline. It returned its
  input unchanged after 1.9 s. Legacy `solve-eqs; simplify` reaches 497
  nodes in 0.05 s.
- **Cause**: the arithmetic `pre_process` inferred integer quotient
  solutions from each bit-decomposition equation, such as
  `b11 = (arg2 - Σ 2^i·b_i) div 2048`, keeping `t = 2048·(t div 2048)`.
  - Substituting these expands the circuit: without the growth guard the
    output is 13,123 nodes.
  - Costing rejects them one by one, which burns the time. With costing
    off, the run takes more than 30 s.
  - A bound on equation size does not help: even with 4 monomials the
    time stays at 1.4 s, because full-adder equations are small.
- **Corpus experiment** (pipeline config, quotients enabled vs disabled,
  same binary):
  - Disabled is never larger and smaller on 162 files (QF_NIA 71, QF_LIA
    55, QF_UFNIA 21, QF_UFLIA 15).
  - 43 timeouts are fixed and 8 new ones appear at the 2 s boundary.
  - Decided goals: 706 in both.
- **Changes**:
  - New parameter `arena_solve_eqs_max_quotient_terms`, default 0. Quotient
    isolation is inferred only from integer equations with at most that
    many monomials, so it is now opt-in. The parity tests enable it
    explicitly and check that the default no longer defines `x` from
    `2x + z = y`.
  - Two hotspots that made the rejected trials expensive now use indexes;
    the result is the same as before:
    - `arith_rewriter::sum` (`hoist_mul`) factored the first pair of terms
      sharing a factor by scanning all pairs. It now finds the same pair
      through a factor-hash occurrence map. `rewrite_builder::equal` fell
      from 18.5% to 8.5% of the profile.
    - `infer` rescanned every assertion for duplicates on each inferred
      equality. It now buckets assertions by a structural key that is
      symmetric for equalities. `arith_solve_eqs::pre_process` fell from
      18% to 3%.
- **Effect**: MULTIPLIER_12 takes 0.05 s and reaches 497 nodes, matching
  legacy.
- **Not fixed (found while testing)**: a `must` policy that cannot be met
  ends the process with a fail-fast (0xC0000409) instead of a catchable
  exception. This is pre-existing.

Full tables: [r7.md](arena_theory_compare/r7.md).

| config | ok | timeout | crash | decided | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 395 | 64.9 | 0.0003 | 0.010 |
| arena | 9869 | 22 | 3 | 339 | 264.6 | 0.0029 | 0.071 |
| arena_se_lin | 9509 | 383 | 2 | 691 | 836.7 | 0.0072 | 0.229 |
| arena_se_lin_la | 9510 | 382 | 2 | 702 | 846.3 | 0.0075 | 0.235 |

- Pipeline timeouts: 422 → 383, and 424 → 382 with lookahead.
  - 44 files are fixed (QF_LIA 26: CIRC and convert); 5 new ones appear at
    the 2 s boundary.
- Pipeline output is smaller than r6 on 162 files and never larger.
- Growth against input is still 0 files for all arena configurations.
- Total pipeline output nodes rise to 43.8M (from 43.2M) only because the
  44 newly completing files are now counted.
- Node ratio pipeline/arena: 0.656 (0.650 with lookahead).

![time per group](arena_theory_compare/r7_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r7_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r7_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r7_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r7_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r7_arena_vs_arena_se_lin_la_categories_nodes.png)

### r8 (2026-12-26): batched costed solve-eqs trials

Binary `C:\smtlib-benchmarks\tools\z3-arena-r8.exe`, SHA-256
`6BAEB393B55097C3A0C38424B52767EF11EDD0A7C9AFAB662F67F4E4789822E8`.
This round targets pipeline time spent costing optional substitutions one by
one.

- **Symptom**: QF_IDL bofill-scheduling `ex2600_2400_100` (4.5k nodes)
  takes 1.95 s in the pipeline. It runs 505 costed trials, of which only 7
  are rejected: almost every optional substitution pays off, yet each one
  pays for its own renormalization and a full `measure`.
- **Change**: new parameter `arena_solve_eqs_trial_batch` (default 8).
  - In stacked mode, the preferred choices of up to K slots are applied
    together in one nested trial and costed once. A slot's preferred
    choice is the written orientation first, then the one with fewer uses,
    which is how the per-slot comparison breaks ties. Slots with a `must`
    choice are never batched.
  - An accepted group (cost improves by at least `min_gain`) stays on the
    stack of accepted choices.
  - A rejected group is rolled back completely, including a stack opened
    only for it. Its slots then fall back to the unchanged per-slot trials.
  - Batching is used only when the phase has at least 4K slots with
    choices. Small phases are cheap to cost per slot and keep the finer
    choice.
  - New statistics `batches_accepted` and `batches_rejected`.
- **Effect on bofill**: 1.95 s → 0.47 s; 3,562 → 3,574 nodes (+0.3%,
  still well below its 4.5k input).
- **Corpus A/B** (batch 8 vs 1, same binary, before the 4K gate was added):
  - timeouts 385 → 311 (107 fixed, 33 new at the 2 s boundary);
  - geomean nodes 0.9978; 203 tiny files larger, 118 smaller;
  - decided 707 → 709.
- **Tests**:
  - The incremental-trials test runs with batch 1 and 8. Batch 8 must find
    the same definitions with fewer trials and at least one accepted batch.
  - The refcount-stability test materializes all assertions in its cost
    callback. With proofs enabled, its first `reduce` now fills a bounded
    per-solver cache that holds one reference to an assertion, released
    when the solver is destroyed (checked 20 → 85 → 20). The test takes its
    baseline after the first `reduce` and still requires 31 further
    reductions to add no references.

Full tables: [r8.md](arena_theory_compare/r8.md).

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 64.5 | 0.0003 | 0.009 |
| arena | 9869 | 22 | 3 | 258.1 | 0.0028 | 0.068 |
| arena_se_lin | 9565 | 327 | 2 | 822.4 | 0.0072 | 0.226 |
| arena_se_lin_la | 9565 | 327 | 2 | 830.7 | 0.0076 | 0.235 |

- Pipeline timeouts: 383 → 327, and 382 → 327 with lookahead.
  - 84 files are fixed (QF_UFNIA 28, QF_LIA 19, QF_LRA 18); 28 new ones
    appear at the 2 s boundary.
- On files completing in both rounds, pipeline time falls from 796.8 s to
  735.0 s. Output is smaller on 67 files and larger on 68, with geomean node
  ratio 0.9974.
- Growth against input is still 0 files for all arena configurations.
- Total pipeline output nodes rise to 44.6M (from 43.8M) only because the
  newly completing files are now counted.
- Node ratio pipeline/arena: 0.655 (0.648 with lookahead).

![time per group](arena_theory_compare/r8_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r8_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r8_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r8_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r8_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r8_arena_vs_arena_se_lin_la_categories_nodes.png)
### r9 (2026-12-26): budget for costed solve-eqs trials

Binary `C:\smtlib-benchmarks\tools\z3-arena-r9.exe`, SHA-256
`3EF64CF2DDEE819C63294FF9600A2226320E12814666BF192E253EBC4B87D759`.
This round targets the certora pipeline timeouts (95 of r8's 327). It also
examined the arena memouts.

- **Memouts (not fixed)**: three certora QF_UFNIA files exit with
  out-of-memory under the 1 GB cap in every arena configuration.
  - On `lia/0062` (49k asserts, 1.9 MB), parsing alone reaches about 800 MB,
    and plain `simplify` peaks at 929 MB.
  - An allocation trace shows the single 1,040 MB step comes from the AST
    manager's hash-cons table doubling (`chashtable::expand_table` in
    `ast_manager::register_node_core`) once the outputs add enough ASTs. That
    table already reached 520 MB during parsing.
  - The arena itself adds about 430 MB while importing the query. The
    no-expand guard then reverts the whole result.
  - These are a core table-growth limit at this file size, not an arena
    leak. Releasing the arena before the guard runs (kept as a small
    cleanup) does not change the peak.
- **Symptom**: certora `lia/0009` (20.5k nodes) takes 0.06 s with
  `arena-simplify`, but 1.85 s in the pipeline. With costing off it takes
  0.37 s and gives the same 17,972 nodes.
  - Profile: trial renormalization (`apply` → `normalize_query_since`,
    mostly `arith_rewriter::comparison`) takes 54%. Whole-query `measure`
    takes 21%.
  - Only 80 trials run, but each substitutes into long sums of a
    20k-node query.
- **Corpus A/B of costing** (pipeline, same binary): turning costing off
  fixes 180 timeouts but loses quality. Decided goals drop 710 → 700, the
  geomean node ratio is 1.010, and 557 files get larger.
- **Change**: new parameter `arena_solve_eqs_cost_budget` (default 4).
  - Costed trials charge their renormalization steps (counted before the
    trial rolls back) plus the measured query size.
  - Once the work exceeds the budget times the initial query size (at
    least 1,024 nodes), the phase stops costing. Its remaining slots take
    their choices as an uncosted phase would, and later phases of the call
    are uncosted.
  - The non-expansion guards of `arena-simplify` and the pipeline still
    apply. New statistic `arena-solve-eqs-cost-budget-exhausted`.
  - Budget A/B against an unlimited budget:

    | budget | timeouts | fixed | new | geomean nodes | larger | smaller | decided |
    |---:|---:|---:|---:|---:|---:|---:|---:|
    | ∞ | 336 | | | 1.0000 | | | 710 |
    | 32 | 287 | 54 | 5 | 0.9987 | 72 | 85 | 710 |
    | 8 | 234 | 111 | 9 | 0.9994 | 246 | 128 | 711 |
    | 4 | 209 | 133 | 6 | 0.9994 | 290 | 150 | 710 |
    | 2 | 198 | 142 | 4 | 0.9995 | 310 | 151 | 712 |
    | off | 168 | 180 | 13 | 1.0101 | 557 | 363 | 700 |

    Budget 4 keeps nearly all of the timeout gain of budget 2 with fewer
    files growing.
- **Effect on `lia/0009`**: 1.85 s → 0.65 s (5 trials instead of 80), still 17,972 nodes.
- **Test**: the incremental-trials test also runs with budget 1. The budget
  must run out, all 32 definitions must still be found, and fewer trials
  are used (4 instead of 64). The existing runs pin an unlimited budget.

Full tables: [r9.md](arena_theory_compare/r9.md).

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 65.1 | 0.0003 | 0.010 |
| arena | 9869 | 22 | 3 | 268.3 | 0.0029 | 0.072 |
| arena_se_lin | 9683 | 209 | 2 | 824.9 | 0.0076 | 0.226 |
| arena_se_lin_la | 9682 | 210 | 2 | 831.4 | 0.0079 | 0.234 |

- Pipeline timeouts: 327 → 209, and 327 → 210 with lookahead.
  - 124 files are fixed (QF_UFNIA 44, QF_NRA 21, QF_LRA 14, QF_RDL 11,
    QF_UFLIA 10); 6 new ones appear at the 2 s boundary.
- On files completing in both rounds, pipeline time falls from 817.8 s to
  691.5 s. Output is smaller on 150 files and larger on 290, with geomean
  node ratio 0.9994.
- Growth against input is still 0 files for all arena configurations.
- Total pipeline output nodes rise to 48.4M (from 44.6M) only because the
  124 newly completing files are now counted.
- Node ratio pipeline/arena: 0.656 (0.649 with lookahead).

![time per group](arena_theory_compare/r9_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r9_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r9_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r9_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r9_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r9_arena_vs_arena_se_lin_la_categories_nodes.png)
### r10 (2026-12-26): whole-cone hash for monomial merging

Binary `C:\smtlib-benchmarks\tools\z3-arena-r10.exe`, SHA-256
`146ADB937BA87A75799F879784E7125B83B665F1E3E2B18B378F96E4F07D2414`.
This round targets pipeline time on QF_LRA latendresse, a flux-balance
family with 18 pipeline timeouts in r9.

- **Symptom**: `shewanella-compact2` (9.8k nodes) takes 0.035 s with
  `arena-simplify` but 8.3 s in the pipeline. Legacy `solve-eqs; simplify`
  takes 0.83 s.
- **Profile**: renormalization takes 81%. Within it,
  `arith_rewriter::collect` takes 70%, two thirds of that in
  `rewrite_builder::equal`.
  - Counters: 13.6M bucket comparisons for 1.2M monomial lookups, with
    buckets of up to 308 terms.
- **Cause**: `collect` merges equal monomials through buckets keyed by the
  bounded structural hash, which covers depth 4 and fanout 4.
  - After Gaussian substitution, many factors are shared sums that are not
    flattened. Sums that agree in their first four operands collide, so each
    merge compared against every bucket mate.
  - The `hoist_mul` occurrence map used the same bounded hash.
- **Change**:
  - Monomial keys and the `hoist_mul` occurrence map now use
    `structural_index::full_hash`, a memoized hash of the whole cone (now
    public). Structurally equal terms still hash alike, so merges and
    results are unchanged.
  - New test `test_arith_sum_bucket_collisions` builds 256 terms `2·s_i`
    whose sums `s_i` share four leading operands.
    - It requires fewer than 4,096 deep comparisons. It measures 56; with
      the bounded hash restored it measures 65,280 and fails.
- **Effect on `shewanella-compact2`**: 8.3 s → 3.5 s, same result.
  - It still exceeds 2 s: the pipeline reverts the output because
    uncosted Gaussian substitution after the cost budget causes fill-in.
  - Legacy reaches 9,373 nodes. The arena's fallback order (rank and
    orientation, not occurrence count) is the next target for this family.

Full tables: [r10.md](arena_theory_compare/r10.md).

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 63.4 | 0.0003 | 0.009 |
| arena | 9870 | 21 | 3 | 254.5 | 0.0027 | 0.067 |
| arena_se_lin | 9699 | 193 | 2 | 818.0 | 0.0073 | 0.225 |
| arena_se_lin_la | 9694 | 198 | 2 | 816.3 | 0.0075 | 0.230 |

- Pipeline timeouts: 209 → 193, and 210 → 198 with lookahead.
  - 16 files are fixed (certora 6, parity 2, Bouvier 2); no new timeouts.
  - `arena-simplify` fixes one Averest file.
- Output is identical to r9 on every file that completes in both rounds.
- Time on those files: arena 268.3 s → 252.6 s; pipeline 824.9 s → 787.2 s.
- Growth against input is still 0 files for all arena configurations.

![time per group](arena_theory_compare/r10_simplify_vs_arena_categories_time.png)
![nodes per group](arena_theory_compare/r10_simplify_vs_arena_categories_nodes.png)
![pipeline time per group](arena_theory_compare/r10_arena_vs_arena_se_lin_categories_time.png)
![pipeline nodes per group](arena_theory_compare/r10_arena_vs_arena_se_lin_categories_nodes.png)
![pipeline+lookahead time per group](arena_theory_compare/r10_arena_vs_arena_se_lin_la_categories_time.png)
![pipeline+lookahead nodes per group](arena_theory_compare/r10_arena_vs_arena_se_lin_la_categories_nodes.png)
### a2t1 (2026-12-26): arena2, the column-store port, against arena1

Binary `C:\smtlib-benchmarks\tools\z3-arena2-r1.exe`, SHA-256
`84495F9B714C3E45EC4A7B2E88F2C148B6A56C09FF44CAFA4F7E3916676AFF8A`.
- It is a copy of the checkout build with arena2 (`ARENA2_PLAN.md`, including the
  `field_undo` journal), on top of the working tree's arena1 changes since r10.
- All seven configurations ran from this one binary, in one invocation
  (`--jobs 8`, 2 s, 24.7 min).
- The arena1 rows therefore differ from r10: the binary and the host load
  differ. Compare arena1 and arena2 within this round, not against r10.

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9890 | 4 | 0 | 77.6 | 0.0003 | 0.011 |
| arena | 9864 | 27 | 3 | 293.1 | 0.0028 | 0.074 |
| arena2 | 9865 | 26 | 3 | 255.1 | 0.0023 | 0.057 |
| arena_se_lin | 9654 | 238 | 2 | 851.1 | 0.0075 | 0.232 |
| arena2_se_lin | 9641 | 250 | 3 | 786.2 | 0.0066 | 0.207 |
| arena_se_lin_la | 9652 | 240 | 2 | 861.4 | 0.0079 | 0.240 |
| arena2_se_lin_la | 9642 | 249 | 3 | 799.2 | 0.0068 | 0.215 |

arena2 against arena1 (B/A over files where both complete):

| pair | both ok | time (geomean) | B >2x slower / faster | nodes (geomean) | B larger / smaller | only A ok / only B ok |
|---|---:|---:|---|---:|---|---|
| arena2 / arena (rw) | 9864 | 0.88 | 71 / 211 | 1.000 | 6 (+83 nodes) / 2 (−3) | 0 / 1 |
| arena2_se_lin / arena_se_lin | 9623 | 0.90 | 83 / 198 | 1.000 | 10 (+36) / 21 (−184) | 31 / 18 |
| arena2_se_lin_la / arena_se_lin_la | 9623 | 0.90 | 87 / 209 | 1.000 | 10 (+36) / 21 (−184) | 29 / 19 |
| arena2 / simplify (rw) | 9863 | 2.35 | 4809 / 80 | 0.916 | 811 / 6219 | 27 / 2 |

- **Rewriting.** arena2 is 12% faster than arena1 (summed time 255 vs 293 s) with
  the same outputs, up to 8 files. Against `simplify` it is 2.35x slower, where
  arena1 is 2.67x, and gives the same node ratio (0.916).
- **Pipelines.** arena2 is 10% faster with equal output. It has 12 more timeouts
  (250 vs 238), and the per-file only-ok sets swap in both directions (31 vs 18).
  This pattern matches the QF_BV corpus (a2r1), where the largest files carry
  the remaining equation-solving gap.
- **Crashes.** The three crashes are the same certora QF_UFNIA files for both
  engines, with exit 101 after parsing (`lia/0048`, `lia/0062`,
  `lia-splits/0036`), so they are not arena2-specific. arena2's pipelines crash
  on all three; arena1's pipelines crash on two.

Full tables: [a2t1.md](arena_theory_compare/a2t1.md).

| pair | time | nodes |
|---|---|---|
| rw: arena vs arena2 | ![a2t1 rw time](arena_theory_compare/a2t1_arena_vs_arena2_categories_time.png) | ![a2t1 rw nodes](arena_theory_compare/a2t1_arena_vs_arena2_categories_nodes.png) |
| rw: simplify vs arena2 | ![a2t1 rw simplify time](arena_theory_compare/a2t1_simplify_vs_arena2_categories_time.png) | ![a2t1 rw simplify nodes](arena_theory_compare/a2t1_simplify_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t1 se_lin time](arena_theory_compare/a2t1_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t1 se_lin nodes](arena_theory_compare/a2t1_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t1 se_lin_la time](arena_theory_compare/a2t1_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t1 se_lin_la nodes](arena_theory_compare/a2t1_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |

### a2t2 (2026-12-26): arena2 reduces associative chains once

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t2.exe`, SHA-256
`EDFAD9DD9EB2FAF54BF2CA7C2D9390C6269377F40FEDB44A505E11EEE7ED8B82`.
Rewriting only: configurations `simplify`, `arena` and `arena2`, `--jobs 8`, 2 s,
4.7 min. The arena1 code is unchanged from a2t1.

- **Gap.** In a2t1, arena2 rewriting was 2.35x slower than `simplify`, with
  QF_RDL at 7.87x and QF_IDL at 6.42x.
  - Outliers: `ParallelPrefixSum_safe_blmc007` took 0.010 s with `simplify` and
    1.87 s with arena2; `DLX1C4` took 0.011 s and 1.59 s.
  - Both outliers made about 10.5M `compare` descents.
- **Cause.** arena2 reduced a nested chain of one associative operator (`or`,
  `and`, `+`, bv `+`/`and`/`or`/`xor`) at every level. Each level re-flattened and
  re-sorted (`sort_disjunctions`) the whole chain below it, which is quadratic in
  the chain length. `rewriter_tpl` skips intermediate single-use children of the
  same associative operator (`rewriter_def.h`, `flat_assoc`), so it reduces the
  chain once.
- **Changes**, in arena2 only:
  1. `normalize` (`arena2_rewriter.cpp`) does the same: a flattenable child of
     the same `flat_assoc` operator is rebuilt but neither reduced nor memoized.
     The parent flattens it and reduces the chain once.
  2. `rewrite_arena::is_settled`: a node is settled if its root is itself and no
     class has moved (a monotone count of `replace` moves).
     - `rewrite_builder::equal` returns false for two distinct settled nodes,
       because they are hash-consed and structurally different.
     - `distinct` calls `ast_manager::are_distinct` on settled nodes and on
       constant `expr`s directly, instead of allocating `mk_const`.
  3. New statistics `arena.comparison-descents` and `arena.equality-pairs` split
     the former `arena.comparison-pairs`.
- **Outliers after the change:**

  | file | before (s) | after (s) |
  |---|---:|---:|
  | `ParallelPrefixSum_safe_blmc007` | 1.86 | 0.22 |
  | `DLX1C4` | 1.17 | 0.06 |
  | `skdmxa-3x3-18` | 1.01 | 0.38 |
  | `jobshop54-4-27` | 1.05 | 0.65 |

  All 13 `test-arena2` suites pass.

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9892 | 2 | 0 | 59.1 | 0.0003 | 0.009 |
| arena | 9870 | 21 | 3 | 250.4 | 0.0026 | 0.065 |
| arena2 | 9874 | 4 | 16 | 167.2 | 0.0018 | 0.043 |

| pair | both ok | time (geomean) | B >2x slower / faster | nodes (geomean) | B larger / smaller | only A ok / only B ok |
|---|---:|---:|---|---:|---|---|
| arena2 / arena (rw) | 9870 | 0.79 | 24 / 674 | 1.000 | 199 / 227 | 0 / 4 |
| arena2 / simplify (rw) | 9872 | 2.11 | 4426 / 85 | 0.916 | 810 / 6214 | 20 / 2 |

arena2 / simplify time by logic (geometric mean of the ratio; a2t2 nodes is
arena2 / simplify nodes):

| logic | a2t1 | a2t2 | a2t2 nodes |
|---|---:|---:|---:|
| QF_RDL | 7.87 | 6.83 | 0.695 |
| QF_IDL | 6.42 | 5.40 | 0.850 |
| QF_UFIDL | 5.96 | 3.98 | 0.740 |
| QF_LIRA | 5.94 | 6.58 | 0.998 |
| QF_UFDT | 4.59 | 4.25 | 0.556 |
| QF_LRA | 4.33 | 3.95 | 0.934 |
| QF_LIA | 3.64 | 3.26 | 1.011 |
| QF_UFLRA | 3.18 | 2.45 | 0.867 |
| QF_UFLIA | 2.99 | 1.90 | 0.936 |
| QF_UFBV | 2.86 | 2.75 | 0.840 |
| QF_UF | 2.28 | 1.96 | 0.995 |
| QF_BV | 1.65 | 1.48 | 0.777 |
| **all** | 2.35 | 2.11 | 0.916 |

- **Timeouts.** arena2 has 4, down from 26. Summed time is 167 s, down from 255 s
  in a2t1. arena2 against arena1 is now 0.79x, from 0.88x.
- **Crashes**: 16, up from 3.
  - All 13 new ones were timeouts for both engines in a2t1: 5 `QF_ABV/stp/grep*`,
    one `dwp_formulas` file and 7 certora `QF_UFNIA/lia`.
  - They now reach the harness's 1 GB memory limit (exit 101, out of memory)
    before 2 s.
  - On `grep0095`, arena2 took 250 s and 6.9 GB before the change and takes
    6.0 s and 4.3 GB after (`peak-history-bytes` 572 MB, 172k peak nodes). This is
    the next target.
- **Output**: 9,443 files are unchanged from a2t1. 225 are smaller (−8,385
  nodes) and 197 larger (+4,303). Reducing a chain once gives a different, mostly
  smaller, normal form.
- **Fixed cost**: arena2's median is 1.8 ms against 0.3 ms for `simplify`. Small
  goals dominate the geometric mean, so the per-goal setup is a target as well.

Full tables: [a2t2.md](arena_theory_compare/a2t2.md).

| pair | time | nodes |
|---|---|---|
| rw: arena vs arena2 | ![a2t2 rw time](arena_theory_compare/a2t2_arena_vs_arena2_categories_time.png) | ![a2t2 rw nodes](arena_theory_compare/a2t2_arena_vs_arena2_categories_nodes.png) |
| rw: simplify vs arena2 | ![a2t2 rw simplify time](arena_theory_compare/a2t2_simplify_vs_arena2_categories_time.png) | ![a2t2 rw simplify nodes](arena_theory_compare/a2t2_simplify_vs_arena2_categories_nodes.png) |

### a2t3 (2026-12-26): legacy theory rewriters as an arena2 rule source (ARENA2_PLAN §14)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t3.exe`, SHA-256
`D041D791EFD78C84F841D13657D0E44F7F6F37A564092A088F718AE31028C43B`.
This is a full round (measurement round k=0 of the 5-round cycle): ten
configurations over the 9,894-file corpus, 98,940 runs, 2 s timeout.

- **Workers.** The first 17,500 runs used `--jobs 8`. The remaining 81,440 used
  `--jobs 18`: the host has 20 logical cores, and other processes used about 1.5.
  The harness resumed from the JSONL.
  - Absolute times carry more contention than in a2t2. The medians are higher
    for every configuration: `simplify` 0.4 ms against 0.3 ms, arena2 2.5 ms
    against 1.8 ms.
  - Compare ratios within this round, not absolute times against a2t2.
- **Change.** §14's L-family adapter (`arena2_legacy_rewriter.{h,cpp}`).
  - Parameter `arena2_theory_rewriters` takes `arena` (default), `legacy`, or
    `|legacy:fam,...|`.
  - For each family it wraps the `ast/rewriter` theory rewriter's
    `mk_app_core` / `mk_eq_core` (basic, arith, bv, array, datatype, seq, fpa,
    char, pb, datalog_relation) as an arena2 plugin. It exports arguments
    through `export_term` and imports results.
  - arena2's scheduling, sharing, solve-eqs and proofs are unchanged.
  - New configurations `arena2L`, `arena2L_se_lin` and `arena2L_se_lin_la` set
    `:arena2_theory_rewriters legacy`.
  - The default `arena` source is code-identical to a2t2; all 13 `test-arena2`
    suites pass.
- **Soundness sample.** 76 files from 26 logics, checked with
  `(check-sat)` after `skip`, `arena2L` and `arena2L_se_lin`. No file gives
  sat under one configuration and unsat under another. Two files differ only
  in which configuration times out.

| config | ok | timeout | crash | total s (ok runs) | median s | p90 s |
|---|---:|---:|---:|---:|---:|---:|
| simplify | 9843 | 11 | 0 | 90.2 | 0.0004 | 0.015 |
| arena | 9816 | 38 | 0 | 396.3 | 0.0035 | 0.098 |
| arena2 | 9819 | 31 | 4 | 275.4 | 0.0025 | 0.071 |
| arena2L | 9824 | 27 | 3 | 263.5 | 0.0022 | 0.065 |
| arena_se_lin | 9554 | 300 | 0 | 941.1 | 0.0091 | 0.284 |
| arena2_se_lin | 9552 | 302 | 0 | 886.2 | 0.0078 | 0.258 |
| arena2L_se_lin | 9470 | 382 | 2 | 912.7 | 0.0078 | 0.279 |
| arena_se_lin_la | 9559 | 295 | 0 | 952.0 | 0.0089 | 0.289 |
| arena2_se_lin_la | 9552 | 300 | 2 | 896.8 | 0.0078 | 0.264 |
| arena2L_se_lin_la | 9459 | 393 | 2 | 897.0 | 0.0076 | 0.276 |

"parse failure" (40 per configuration, the same files throughout) is omitted.

| pair | both ok | time (geomean) | B >2x slower / faster | nodes (geomean) | B larger / smaller | only A ok / only B ok |
|---|---:|---:|---|---:|---|---|
| arena2 / arena (rw) | 9815 | 0.82 | 414 / 1337 | 1.000 | 196 / 225 | 1 / 4 |
| arena2 / simplify (rw) | 9817 | 2.34 | 4644 / 192 | 0.916 | 803 / 6171 | 26 / 2 |
| arena / simplify (rw) | 9814 | 2.87 | 5188 / 135 | 0.916 | 805 / 6181 | 29 / 2 |
| arena2L / simplify (rw) | 9823 | 2.17 | 4533 / 114 | 0.911 | 121 / 4630 | 20 / 1 |
| arena2L / arena2 (rw) | 9816 | 0.93 | 776 / 1209 | 0.995 | 3645 / 998 | 3 / 8 |
| arena2_se_lin / arena_se_lin | 9517 | 0.89 | 380 / 713 | 1.000 | 10 / 21 | 37 / 35 |
| arena2_se_lin_la / arena_se_lin_la | 9522 | 0.90 | 341 / 675 | 1.000 | 10 / 21 | 37 / 30 |
| arena2L_se_lin / arena2_se_lin | 9406 | 1.04 | 1004 / 793 | 1.020 | 3940 / 1055 | 146 / 64 |
| arena2L_se_lin_la / arena2_se_lin_la | 9399 | 1.02 | 903 / 782 | 1.032 | 3965 / 1012 | 153 / 60 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses):

| logic | arena2 | arena2L | arena2L / arena2 |
|---|---:|---:|---:|
| QF_RDL | 7.72 (0.695) | 5.00 (0.884) | 0.65 (1.272) |
| QF_IDL | 6.57 (0.850) | 5.30 (0.908) | 0.81 (1.067) |
| QF_UFIDL | 4.97 (0.740) | 4.65 (0.723) | 0.94 (0.977) |
| QF_LRA | 4.73 (0.934) | 3.87 (0.956) | 0.82 (1.024) |
| QF_UFDT | 4.48 (0.556) | 3.97 (0.556) | 0.89 (1.000) |
| QF_LIA | 3.56 (1.020) | 2.53 (0.941) | 0.71 (0.923) |
| QF_UFBV | 3.07 (0.840) | 3.38 (0.888) | 1.10 (1.058) |
| QF_UFLRA | 2.95 (0.867) | 2.74 (0.892) | 0.93 (1.028) |
| QF_UFLIA | 2.55 (0.936) | 2.08 (0.952) | 0.82 (1.017) |
| QF_UF | 2.45 (0.995) | 2.40 (0.997) | 0.98 (1.002) |
| QF_NIA | 1.95 (0.900) | 1.55 (0.957) | 0.79 (1.063) |
| QF_NRA | 1.89 (0.855) | 1.49 (0.903) | 0.79 (1.055) |
| QF_ABV | 1.92 (1.059) | 2.23 (0.969) | 1.17 (0.915) |
| QF_BV | 1.46 (0.777) | 1.85 (0.787) | 1.28 (1.013) |
| **all** | 2.34 (0.916) | 2.17 (0.911) | 0.93 (0.995) |

- **Legacy arithmetic is cheaper per call, but output is larger.** With the
  `ast/rewriter` rules, arena2 rewrites faster in every arithmetic logic: QF_RDL
  0.65x, QF_LIA 0.71x, QF_LRA/IDL about 0.8x.
  - Arena2's own arithmetic plugin does more normalization. QF_RDL output is
    27% larger with the legacy rules, and 3,645 files are larger against 998
    smaller.
  - So part of the arithmetic rw gap against `simplify` is extra normal-form
    work. The rest is overhead in arena2's driver: even arena2L is 5.0x slower
    than `simplify` on QF_RDL with the same rule source.
  - The next rw round should profile the driver (export/import per call, the
    per-goal setup) on QF_RDL/IDL under arena2L, where rule cost is no longer
    the confound.
- **Legacy bit-vector rules are slower:** QF_BV 1.28x, QF_ABV 1.17x, QF_UFBV
  1.10x. The legacy `bv_rewriter` returns `BR_REWRITE*` results that arena2
  revisits in full, and exporting arguments rebuilds `expr`s. Arena2's bv plugin
  stays the better source.
- **The pipelines lose with the legacy rules:** se_lin 1.04x, se_lin_la 1.02x,
  and about 80-90 more timeouts. arena2's solve-eqs and linear stages rely on the
  arena2 normal form; for example, `(= (bvadd b 1 2) (bvmul 2 b))` becomes
  `(= b 3)` with arena2 and `(= (bvmul #xff b) #xfd)` with the legacy rules.
  Legacy rules are therefore not a whole-engine replacement.
  - Per-family mixing is the useful experiment: `|legacy:arith|` for rw, with
    arena2's bv and basic plugins.
- **Unchanged from a2t2.** arena2 against arena1 is 0.82x in rw and 0.89-0.90x
  in the pipelines, with identical node counts. arena2 against `simplify` is
  2.34x (a2t2: 2.11x); arena1 against `simplify` in the same round is 2.87x, so
  the change from a2t2 reflects the heavier load.
- **Crashes**: arena2 has 4 (a2t2: 16) and arena2L 3.
  - The out-of-memory files from a2t2 now mostly time out first under 18
    workers.
  - The memory blowup (`grep0095`, certora) remains a target and needs a
    load-independent check.

Full tables: [a2t3.md](arena_theory_compare/a2t3.md).

| pair | time | nodes |
|---|---|---|
| rw: arena vs arena2 | ![a2t3 rw time](arena_theory_compare/a2t3_arena_vs_arena2_categories_time.png) | ![a2t3 rw nodes](arena_theory_compare/a2t3_arena_vs_arena2_categories_nodes.png) |
| rw: simplify vs arena2 | ![a2t3 rw simplify time](arena_theory_compare/a2t3_simplify_vs_arena2_categories_time.png) | ![a2t3 rw simplify nodes](arena_theory_compare/a2t3_simplify_vs_arena2_categories_nodes.png) |
| rw: simplify vs arena2L | ![a2t3 rw simplify L time](arena_theory_compare/a2t3_simplify_vs_arena2L_categories_time.png) | ![a2t3 rw simplify L nodes](arena_theory_compare/a2t3_simplify_vs_arena2L_categories_nodes.png) |
| rw: arena2 vs arena2L | ![a2t3 rw L time](arena_theory_compare/a2t3_arena2_vs_arena2L_categories_time.png) | ![a2t3 rw L nodes](arena_theory_compare/a2t3_arena2_vs_arena2L_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t3 se_lin time](arena_theory_compare/a2t3_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t3 se_lin nodes](arena_theory_compare/a2t3_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin: arena2 vs arena2L | ![a2t3 se_lin L time](arena_theory_compare/a2t3_arena2_se_lin_vs_arena2L_se_lin_categories_time.png) | ![a2t3 se_lin L nodes](arena_theory_compare/a2t3_arena2_se_lin_vs_arena2L_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t3 se_lin_la time](arena_theory_compare/a2t3_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t3 se_lin_la nodes](arena_theory_compare/a2t3_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
| se_lin_la: arena2 vs arena2L | ![a2t3 se_lin_la L time](arena_theory_compare/a2t3_arena2_se_lin_la_vs_arena2L_se_lin_la_categories_time.png) | ![a2t3 se_lin_la L nodes](arena_theory_compare/a2t3_arena2_se_lin_la_vs_arena2L_se_lin_la_categories_nodes.png) |

### a2p1 (2026-12-26): profile of the arena2 rw gap (ARENA2_PLAN.md 16.3 P0/P1)

This is a profile round, not a measurement round: it runs no timing campaign
(39 single runs).
- Binary `C:\smtlib-benchmarks\tools\z3-arena2-t4.exe`, SHA-256
  `704D023833D0340B5F61A342BD8ACE9CAFD8CA05DFE2ABDF97DF5457C2C99C47`. It is a2t3
  plus profiling only:
  - new counters `arena.reduce-{failed,done,rewrite}` and
    `arena.cross-theory-hits`;
  - per-family reduce time behind `:arena2_profile true`;
  - `arena2-simplify.{setup,rewrite,teardown,guard}-ms` phase timers.
- The rewriting is unchanged, and all 13 `test-arena2` suites pass.
- Profile set (P0, `scripts/arena2_profile.py` over `a2t3.jsonl`): for QF_RDL,
  QF_IDL, QF_UFIDL, QF_LRA, QF_UFDT and QF_LIA, the three files at the median
  arena2/simplify ratio and the three with the largest excess time; plus QF_BV
  controls.
- Full table: [a2p1.md](arena_theory_compare/a2p1.md).

Representative rows (quiet host; "simplify" and "arena2" are a2t3 times):

| file | simplify ms | arena2 ms | setup | rewrite | teardown | visits | BR_FAILED | BR_REWRITE | revisits | top family ms / calls / failed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| QF_RDL `skdmxa-3x3-20.base` | 107.9 | 1531.9 | 18.4 | 340.6 | 22.1 | 122,159 | 26,078 | 96,081 | 40,585 | arith 113.9 / 95,273 / 16 |
| QF_IDL `jobshop50-4-25-25-2-4-24` | 164.9 | 1585.6 | 34.7 | 477.2 | 10.0 | 277,210 | 39,610 | 237,600 | 118,300 | arith 348.5 / 237,609 / 9 |
| QF_LRA `Canberra...Loop_7` | 42.1 | 344.6 | 11.3 | 171.1 | 5.4 | 68,068 | 9,092 | 58,951 | 22,331 | arith 109.9 / 51,772 / 3 |
| QF_UFIDL `vlsat3_f87` | 68.3 | 684.8 | 22.3 | 160.3 | 4.6 | 157,882 | 51,941 | 105,941 | 51,098 | basic 51.5 / 102,196 / 51,098 |
| QF_UFDT `vlsat3_k57` | 47.1 | 220.6 | 20.8 | 111.9 | 3.9 | 150,953 | 109,379 | 41,574 | 41,574 | basic 55.7 / 150,145 / 108,571 |
| QF_LIA `ParallelPrefixSum_safe_blmc008` | 16.0 | 330.5 | 20.1 | 255.3 | 19.5 | 52,630 | 34,753 | 17,877 | 6,254 | basic 40.2 / 35,188 / 34,566 |

Quiet reruns with the harness's own timing (best of 3, simplify / arena2 ms):

| file | a2t3 (18 workers) | quiet |
|---|---|---|
| `skdmxa-3x3-20.base` | 107.9 / 1531.9 | 38.8 / 384.9 |
| `jobshop50-4-25-25-2-4-24` | 164.9 / 1585.6 | 74.6 / 520.5 |
| `ecoliMILPglycerolYices3-90000` | 14.0 / 479.1 | 3.5 / 35.4 |
| `ibm_cache_full_q_unbounded16` | 10.4 / 428.2 | 5.5 / 82.1 |
| `vlsat3_k48` | 0.0 / 275.1 | 25.1 / 121.1 |
| `cooking11` | 2.2 / 19.2 | 1.2 / 9.9 |

Findings:
1. **Where the time goes.** Over the profile set:
   - rewrite phase 87%, setup 7%, teardown 4%, goal guard 1.5%;
   - plugin `reduce` is 49% of the total, so the engine (traversal, frames,
     revisits, journal, query) takes about 38%.
   - Quiet arena2 time equals the sum of the phases, so nothing significant
     happens outside the tactic.
2. **Load sensitivity.**
   - Under the 18-worker a2t3 load, arena2 slowed 3-14x and `simplify` only 2-4x
     (ecoli: arena2 13.5x, simplify 4x).
   - arena2 is limited by allocation and memory bandwidth (16.2 H8). High worker
     counts therefore bias the absolute arena2/simplify ratio against arena2.
   - Quiet ratios on these files are still 5-15x, so the gap is real.
3. **Arithmetic rules return a result to be renormalized for almost every
   atom.**
   - On QF_IDL `jobshop50`, 237,600 of 237,609 arith calls return `BR_REWRITE*`,
     and revisits are 43% of visits.
   - A single atom `(<= (+ a (* -1 b)) 1)` (7 nodes) costs 10 reduce calls, 6
     rewrites and 2 revisits, producing `(<= a (+ b 1))`. `simplify` makes one
     pass.
   - The cost is per comparison (collect, hash, render) plus the
     renormalization of results built from already normalized parts (H4, H6).
     It is not the scheduling order, so section 12's banked scheduler would not
     remove it.
4. **Wasted calls on UF/DT.**
   - 34% of all reduce calls are `BR_FAILED`, each with an arena mark and
     rollback.
   - On QF_UFDT, 72% of basic calls fail and every datatype call fails.
   - On QF_LIA `ParallelPrefixSum`, 98% of basic calls fail.
   - This is H5: a fast path for nodes that no rule can change.
5. **Setup and teardown** are 11% together, which matters for the many small
   goals (H1, H2).

Decision (ARENA2_PLAN.md 16.3 P3), next rounds in order:
- **F4 + F7:** arith `comparison` and sum results built over normalized children
  return `BR_DONE`, with a direct fast path for difference atoms. Targets: QF_IDL,
  QF_RDL, QF_LRA, QF_LIA.
- **F3:** a "no rule applies" fast path. Targets: QF_UFDT, QF_UFIDL, QF_LIA.
- **F6 / F1:** allocation and setup.
- Section 12's scheduler is deferred: revisits come from rule results, not from
  scheduling order.
### a2t5 (2026-12-26): arithmetic comparisons are final when rendered (ARENA2_PLAN.md 16.4 F4)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t5.exe`, SHA-256
`DF8BE6065174DA2E1B3896FBCB8542A7EE00792D9701D2B64016287082F55AFB`.
This is measurement round k=1, a focused round.
- **Scope:** logics QF_IDL, QF_RDL, QF_LRA, QF_LIA and QF_UFIDL, with QF_BV as a
  control (2,752 files).
- **Rerun:** `arena2`, `arena2_se_lin` and `arena2_se_lin_la` (8,256 runs), plus a
  same-load A/B on QF_IDL/QF_RDL (1,504 runs). Total 9,760 runs, `--jobs 18`
  (about 1.2 cores busy beforehand), 2 s.
- **Baselines:** the `simplify`, `arena`, `arena_se_lin` and `arena_se_lin_la`
  rows are copied from a2t3. All tables cover only the six selected logics.
- (a2t4 was not a theory round: binary t4 is the a2p1 profile build.)

**Change.** The a2p1 profile showed that the arith plugin returned `BR_REWRITE_FULL`
for almost every comparison. The engine then renormalized the result: the new
`+` and `(* c x)` nodes, then the comparison itself, which collected the same terms
again (one IDL atom took 10 reduce calls).
- `comparison()` now returns `BR_DONE` for results built by `render` over
  collected monomials of normalized factors:
  - the generic form, the sign-split form and the isolated equality;
  - not when factors were coerced with `to_int`, nor for zero products, factor
    disjunctions or `eq2ineq`.
- `-` and unary minus results, which come from `collect`+`render` without
  factoring, and numeral results are final too.
- `+` and `*` keep `BR_REWRITE_FULL`, because `sum()` factors and `product()`
  distributes.
- The parameter `arena2_arith_done` (default true) restores the old behavior for
  A/B rounds. Harness configurations `arena2_base` / `arena2_variant` plus
  `--variant` run such A/Bs under the same load.
- The single atom `(<= (+ a (* -1 b)) 1)` now takes 7 reduce calls with no revisit
  (was 10 with 2), with the same output.
- All 13 `test-arena2` suites pass.

**Same-load A/B** (`arena2_base` against `arena2_variant :arena2_arith_done false`,
same binary, interleaved):

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing |
|---|---:|---:|---|---|---:|
| QF_IDL | 500 | 0.816 | 130, 0.795 | 16.8 s / 20.9 s | 0 |
| QF_RDL | 252 | 0.801 | 97, 0.771 | 17.2 s / 21.4 s | 0 |
| **both** | 752 | 0.811 | 227, 0.785 | 34.0 s / 42.4 s | 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t3) | 2710 | 2 | 0 | 2752 | 27.0 | 1.56 | 23.3 |
| arena (a2t3) | 2710 | 2 | 0 | 2752 | 218.0 | 15.72 | 208.8 |
| arena2 | 2752 | 0 | 0 | 2752 | 97.1 | 11.55 | 102.0 |
| arena_se_lin (a2t3) | 2590 | 122 | 0 | 2752 | 454.0 | 35.84 | 568.2 |
| arena2_se_lin | 2685 | 67 | 0 | 2752 | 440.0 | 35.51 | 477.3 |
| arena_se_lin_la (a2t3) | 2597 | 115 | 0 | 2752 | 467.0 | 36.36 | 571.3 |
| arena2_se_lin_la | 2682 | 70 | 0 | 2752 | 435.4 | 35.62 | 468.9 |

The 40 a2t3 "parse failure" files (QF_LIA) are ok in this round, presumably
parse timeouts under a2t3's heavier load. They appear as "only B ok" below.

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). This round reran only arena2; the simplify and arena rows are from
a2t3:

| logic | a2t3 arena2 / simplify | a2t5 arena2 / simplify | a2t5 arena2 / arena (rw) | a2t5 arena2_se_lin / arena_se_lin |
|---|---:|---:|---:|---:|
| QF_RDL | 7.72 (0.695) | 4.99 (0.695) | 0.52 | 0.81 |
| QF_IDL | 6.57 (0.850) | 4.72 (0.850) | 0.52 | 0.79 |
| QF_UFIDL | 4.97 (0.740) | 4.36 (0.740) | 0.58 | 0.83 |
| QF_LRA | 4.73 (0.934) | 4.05 (0.934) | 0.69 | 0.83 |
| QF_LIA | 3.56 (1.020) | 4.07 (1.020) | 0.87 | 1.13 |
| QF_BV (control) | 1.46 (0.777) | 1.96 (0.777) | 1.00 | 1.19 |
| **all six** | | 3.77 (0.839) | 0.69 | 0.93 |

Findings:
1. **The A/B is the reliable measure:** 0.81x time on QF_IDL/QF_RDL (0.79x on
   files over 50 ms), with byte-identical node counts on all 752 files.
2. **Cross-round ratios are confounded by load.**
   - The QF_BV control, which this change cannot affect (no arithmetic
     comparisons), is 1.34x slower against `simplify` than in a2t3 (1.96 against
     1.46). This round ran 18 concurrent arena2 pipeline jobs.
   - So the arena2/simplify drop in QF_RDL (7.72 to 4.99) and QF_IDL (6.57 to
     4.72) understates the gain, and the QF_LIA increase (3.56 to 4.07) is within
     the control's inflation.
   - The same load effect was seen in a2p1: arena2 is allocation-bound and
     degrades more under contention.
3. **Outputs unchanged.** Node ratios are identical to a2t3 in every logic and
   configuration. Pipelines have identical nodes against arena1 (1.000), and
   time out on 67-70 files against arena1's 115-122.
4. **Remaining gap on QF_RDL/IDL:** still about 5x `simplify` in rw.
   - Next: the a2p1 fast path for difference atoms (F7) and for `+`/`*` results
     that are already canonical.
   - Then the no-rule fast path (F3) for the 34% `BR_FAILED` calls.
   - A quiet single-file check (`jobshop50`: 525 to 432 ms; `skdmxa-3x3-20`: 390
     to 368 ms) agrees with the A/B.

Full tables: [a2t5.md](arena_theory_compare/a2t5.md).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t5 rw simplify time](arena_theory_compare/a2t5_simplify_vs_arena2_categories_time.png) | ![a2t5 rw simplify nodes](arena_theory_compare/a2t5_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t5 rw time](arena_theory_compare/a2t5_arena_vs_arena2_categories_time.png) | ![a2t5 rw nodes](arena_theory_compare/a2t5_arena_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t5 se_lin time](arena_theory_compare/a2t5_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t5 se_lin nodes](arena_theory_compare/a2t5_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t5 se_lin_la time](arena_theory_compare/a2t5_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t5 se_lin_la nodes](arena_theory_compare/a2t5_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
### a2t6 (2026-12-26): associative chains are flattened once (ARENA2_PLAN.md 16.4)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t6.exe`, SHA-256
`2FA20C3CFC9792158800D196DE94909505AC8E0FC893820C66140145B7FEBEB5`.
This is measurement round k=2, a focused round: a same-load A/B only, on
QF_LRA, QF_RDL, QF_IDL, QF_LIA, QF_BV, QF_UF, QF_UFLIA and QF_NRA (3,771 files,
7,542 runs, `--jobs 18`, 2 s). The change touches every logic with `and`, `or`,
`+` or `*` chains; these eight cover the largest a2t3 rw gaps plus BV/UF/NRA
controls.

**Profile first.** Per-operator profiling (`arena2.op.<family>.<decl>.{calls,failed,ms}`)
showed plugin reduce is only 16-41% of the rewrite phase on the costliest files,
so the engine itself was timed (`:arena2_profile true` now also reports
`arena2.engine.{enter,children,rebuild,reduce,finish}-ms`):

| file | rewrite ms | enter | children | rebuild | reduce | finish |
|---|---:|---:|---:|---:|---:|---:|
| ParallelPrefixSum_safe_blmc008 | 273 | 3.5 | 9.1 | **155.1** | 82.8 | 6.2 |
| skdmxa-3x3-20 | 371 | 4.9 | 12.6 | **209.7** | 110.2 | 6.4 |
| jobshop50-4-25-25-2-4-24 | 363 | 4.6 | 15.4 | 38.2 | 252.1 | 9.9 |
| vlsat3_k57 | 169 | 4.5 | 12.1 | 5.4 | 95.2 | 7.3 |

`rebuild` (`finish_application`: `mk_app` plus associative flattening) dominated
the two chain-heavy files. The a2t2 chain skip already reduces an associative
chain only at its top, but every link was still *flattened* before being handed
up, and the top then flattened the whole chain again: walking each sub-chain once
per link is quadratic in the chain length.

**Change.** A link that the chain skip hands to its parent (same flattenable
associative operator, not a revisit candidate) is rebuilt without flattening; only
the chain's top flattens. Parameter `arena2_flatten_once` (default true) restores
per-link flattening for A/B rounds. All 13 `test-arena2` suites pass. Quiet
single-file rewrite phase: ParallelPrefixSum 279 to 162 ms, skdmxa 348 to 181 ms,
jobshop50 and vlsat3 unchanged.

**Same-load A/B** (`arena2_base` against `arena2_variant :arena2_flatten_once false`):

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing |
|---|---:|---:|---|---|---:|
| QF_BV | 500 | 0.879 | 45, 0.910 | 6.7 s / 7.2 s | 4 |
| QF_IDL | 500 | 0.912 | 122, 0.906 | 18.3 s / 19.5 s | 0 |
| QF_LIA | 500 | 0.947 | 78, 0.884 | 11.6 s / 12.7 s | 0 |
| QF_LRA | 500 | 0.957 | 55, 0.980 | 10.0 s / 10.3 s | 0 |
| QF_NRA | 517 | 0.970 | 40, 1.009 | 5.4 s / 5.4 s | 0 |
| QF_RDL | 252 | 0.864 | 85, 0.767 | 14.1 s / 19.0 s | 0 |
| QF_UF | 500 | 0.914 | 9, 0.925 | 2.6 s / 2.8 s | 2 |
| QF_UFLIA | 499 | 0.850 | 40, 0.983 | 9.0 s / 9.3 s | 0 |
| **all eight** | 3768 | 0.914 | 474, 0.899 | 77.7 s / 86.2 s | 6 |

Findings:
1. **0.91x overall, 0.77x on QF_RDL files over 50 ms**, with no new timeouts (3
   UFLIA files time out in both arms). Summed time drops 10%.
2. **Six outputs differ slightly** (QF_BV Y86_std and three dualexecution files,
   QF_UF gensys_brn939/icl931; within ?1.2%, both directions). Flattening
   descends only into `can_flatten` children, which depends on sharing; an
   unflattened link is a different intermediate node, so a few chain shapes
   differ. `check-sat` after arena2 with and without the change agrees on all
   six (2 unsat, 4 sat).
3. **Remaining engine cost** is `reduce`: jobshop50 (arith `-` at 2 us/call) and
   vlsat3 (binary `distinct` at ~1 us/call, rewritten to `not (=)` and revisited).
   Those are the next candidates (F7, and a direct `distinct` rule).

Raw data: `C:\smtlib-benchmarks\compare\a2t6ab.jsonl`.

### a2t7 (2026-12-26): per-node option lookups, small numerals and atom differences (ARENA2_PLAN.md 16.4)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t7.exe`, SHA-256
`7795C1D3C7F52D37D258B28DB7A6C99473E83800E4C036F7ECB2DB53D87C48E5`.
This is measurement round k=3, a focused round.
- **Scope:** QF_IDL, QF_RDL, QF_LRA, QF_LIA, QF_UFIDL and QF_UF, with QF_BV as a
  control (3,252 files).
- **Rerun:** `arena2` with t7 and, concurrently over the same files, `arena2`
  with the a2t6 binary t6 as a same-load reference (`--jobs 9` each, 18 workers
  in total; about 1.1 cores busy beforehand), 2 s. Total 6,504 runs.
- **Baselines:** the `simplify` and `arena` rows were measured in a2t3 and copied
  into `a2t7.jsonl`. All tables cover only the seven selected logics.
- The caches below cannot be disabled by a parameter, so this A/B compares two
  binaries under the same load rather than one binary with a toggle.

**Change.** The a2t6 operator profile left arith `-` at 1.9 us per call on
jobshop50 (59K calls, 113 ms), each a binary `(- x y)` over variables.
- **Option snapshots.** The arith and basic plugins read options through
  generated getters (`arith_params().sort_sums()`, `m_arena_params->factor()`,
  `bool_params().flat()`, ...), and each getter scans the local parameter list
  and the global module with string comparisons. That is about 4 lookups per `-`
  and 10 per comparison. The options are now copied into plain fields, refreshed
  only when local parameters or `gparams::generation()` change. The engine's
  per-node `lookahead`/`query_lookahead` test is cached the same way.
- **Atom differences.** `(- x y)` over two distinct atoms (no numeral, `+`, `-`,
  `*` or unary minus at the top, same sort) builds `(+ x (* -1 y))` directly,
  sorted under `sort_sums`. That is exactly what `collect`+`render` produce,
  without monomial vectors, rationals or sorting. Parameter `arena2_sub_atoms`
  (default true) disables it.
- **Small numerals.** `rewrite_builder::number` looked up the parameterized
  `OP_NUM` declaration (a rational parameter) on every call. Declarations for
  integral values in [-16, 16] are now cached per Int/Real and pinned; only the
  declarations are cached, never nodes, so rollback is unaffected.
  - The first build used `rational::is_small()` alone, which also holds for small
    fractions such as 1/2 (truncated by `get_int64`). `test-arena2` caught it:
    an equivalence check failed and 4 of 40 outputs differed. The cache now
    requires `is_int()`.
- All 13 `test-arena2` suites pass. Output equals t6 on 40 spot-checked files,
  and on all 3,252 measured files by node count. Quiet rewrite phase: jobshop50
  353 to 295 ms, skdmxa-3x3-20 182 to 158 ms (its `-` dropped from 31 to 22 ms).

**Same-load A/B** (t7 against t6, both `arena2`):

| logic | files | time t7/t6 (geomean) | files >50 ms: n, geomean | summed time t7 / t6 | outputs differing | non-ok t7 / t6 |
|---|---:|---:|---|---|---:|---|
| QF_BV (control) | 500 | 1.024 | 38, 0.967 | 6.3 s / 6.4 s | 0 | 0 / 0 |
| QF_IDL | 500 | 0.908 | 100, 0.905 | 16.2 s / 17.5 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.957 | 72, 0.973 | 10.7 s / 10.9 s | 0 | 0 / 0 |
| QF_LRA | 500 | 0.990 | 51, 0.910 | 9.2 s / 9.7 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.910 | 82, 0.887 | 12.5 s / 13.9 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.960 | 9, 1.000 | 2.5 s / 2.5 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 1.047 | 85, 0.959 | 15.6 s / 15.9 s | 0 | 0 / 0 |
| **all seven** | 3252 | 0.974 | 437, 0.931 | 72.9 s / 76.8 s | 0 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t3) | 3210 | 2 | 0 | 3252 | 27.7 | 1.12 | 19.1 |
| arena (a2t3) | 3210 | 2 | 0 | 3252 | 224.4 | 12.14 | 176.2 |
| arena2 | 3252 | 0 | 0 | 3252 | 72.9 | 6.48 | 64.7 |
| arena2 with t6 (same load) | 3252 | 0 | 0 | 3252 | 76.8 | 6.64 | 67.5 |

The 40 QF_LIA files that a2t3 recorded as parse failures (`simplify` and `arena`)
are ok here, as in a2t5.

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t3:

| logic | a2t3 arena2 / simplify | a2t7 arena2 / simplify | a2t7 arena2 / arena |
|---|---:|---:|---:|
| QF_RDL | 7.72 (0.695) | 3.50 (0.695) | 0.37 |
| QF_IDL | 6.57 (0.850) | 3.53 (0.850) | 0.39 |
| QF_UFIDL | 4.97 (0.740) | 3.49 (0.740) | 0.47 |
| QF_LRA | 4.73 (0.934) | 2.99 (0.934) | 0.51 |
| QF_LIA | 3.56 (1.020) | 3.33 (1.020) | 0.71 |
| QF_UF | 2.45 (0.995) | 1.76 (0.995) | 0.57 |
| QF_BV (control) | 1.46 (0.777) | 1.65 (0.777) | 0.85 |
| **all seven** | | 2.71 (0.862) | 0.54 |

Findings:
1. **The A/B gain is modest:** 0.93x on files over 50 ms and 0.91x on QF_IDL and
   QF_RDL, with identical outputs and no timeouts. QF_BV, which uses neither
   change, is flat.
2. **Cumulative a2t5-a2t7 effect.** arena2/simplify on QF_RDL/IDL dropped from
   about 7 in a2t3 to 3.5. This is partly F4 (0.81x), flatten-once (0.86-0.91x)
   and this round (0.91x), and partly the lighter load: this round ran 18 arena2
   workers, as a2t5 did, and the QF_BV control is 1.13x a2t3's ratio, against
   1.34x in a2t5.
3. **Constructing nodes is now the floor.** jobshop50's `-` still costs about
   1.4 us per call for one numeral and two `mk_app`s (hash-consing plus arena
   insertion), and comparisons cost about 1.5 us. A further step must avoid
   materializing intermediate linear terms: a comparison over `(- x y)` children
   could collect the children directly instead of normalizing each `-` first
   (section 13's deferred rebuild applied to linear subterms).

Full tables: [a2t7.md](arena_theory_compare/a2t7.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t7.jsonl` and `a2t7ref.jsonl` (t6).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t7 rw simplify time](arena_theory_compare/a2t7_simplify_vs_arena2_categories_time.png) | ![a2t7 rw simplify nodes](arena_theory_compare/a2t7_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t7 rw time](arena_theory_compare/a2t7_arena_vs_arena2_categories_time.png) | ![a2t7 rw nodes](arena_theory_compare/a2t7_arena_vs_arena2_categories_nodes.png) |

### a2t8 (2026-12-26): binary `distinct` over uninterpreted terms is final (ARENA2_PLAN.md 16.4)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t8.exe`, SHA-256
`2281A60FD425732AE56EEDA1EAAE38467D692B59AE4AF2F9F37AF69BC6E40830`.
This is measurement round k=4, a focused round.
- **Scope:** QF_UFDT, QF_DT, QF_UF and QF_UFLIA, with QF_AUFLIA as a control
  (2,179 files).
- **Rerun:** a same-binary A/B, `arena2_base` against
  `arena2_variant :arena2_distinct_done false` (4,352 runs, `--jobs 17`; about 2.6
  cores busy beforehand), 2 s.
- **Baselines:** the `simplify` and `arena` rows were measured in a2t3 and copied
  into `a2t8.jsonl`. The `arena2` rows in the tables are the `arena2_base` runs.
  All tables cover only the five selected logics.

**Profile.** QF_UFDT had the largest remaining non-arithmetic gap in a2t3 (4.48x
`simplify`). On the vlsat3 files that dominate it, the reduce step was mostly
binary `distinct`:
- `(distinct (u p1) (u p2))` costs about 1 us per call (37-43K calls per file);
- its result `not (= ..)` was returned as `BR_REWRITE_FULL`, so the engine revisited
  both new nodes, and every `=` and `not` reduce in that pass failed (`basic.not`:
  42,630 calls, 42,630 failed).

**Change.** Binary `distinct` returns `BR_DONE` when its result is
`not (= x y)` with x and y uninterpreted applications (declaration family
`null_family_id`) of an uninterpreted or datatype sort.
- No rule can apply to that result: basic `equality()` has already run, and
  datatype `reduce_eq` needs constructors on both sides.
- Other sorts (arith, bv, Bool, ...) keep `BR_REWRITE_FULL`, since their `reduce_eq`
  can still change the equality.
- Parameter `arena2_distinct_done` (default true) restores the revisit.
- All 13 `test-arena2` suites pass. Outputs are byte-identical with and without
  the change on 16 profiled files.
- Quiet rewrite phase on the vlsat3 files: 0.57-0.75x (vlsat3_k48 133 to 86 ms).

**Same-load A/B** (new = `arena2_base`, old = `arena2_variant`):

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_AUFLIA (control) | 500 | 0.914 | 0, - | 0.3 s / 0.3 s | 0 | 0 / 0 |
| QF_DT | 500 | 0.879 | 88, 0.816 | 8.6 s / 10.5 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.987 | 6, 1.016 | 2.2 s / 2.2 s | 0 | 0 / 0 |
| QF_UFDT | 177 | 0.823 | 66, 0.787 | 6.5 s / 8.0 s | 0 | 0 / 0 |
| QF_UFLIA | 499 | 0.946 | 38, 0.951 | 8.1 s / 8.4 s | 0 | 2 / 3 |
| **all five** | 2176 | 0.921 | 198, 0.836 | 25.8 s / 29.3 s | 0 | 2 / 3 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t3) | 2178 | 1 | 0 | 2179 | 13.8 | 0.19 | 14.0 |
| arena (a2t3) | 2176 | 3 | 0 | 2179 | 69.0 | 2.60 | 94.1 |
| arena2 | 2177 | 2 | 0 | 2179 | 27.7 | 1.04 | 37.0 |
| arena2 without the change (same load) | 2176 | 3 | 0 | 2179 | 29.3 | 1.08 | 45.3 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t3:

| logic | a2t3 arena2 / simplify | a2t8 arena2 / simplify | a2t8 arena2 / arena (rw) |
|---|---:|---:|---:|
| QF_UFDT | 4.48 (0.556) | 2.75 (0.556) | 0.41 |
| QF_DT | 2.07 (0.815) | 1.54 (0.815) | 0.59 |
| QF_UF | 2.45 (0.995) | 1.65 (0.995) | 0.54 |
| QF_UFLIA | 2.55 (0.936) | 1.55 (0.922) | 0.42 |
| QF_AUFLIA (control) | 1.13 (0.990) | 1.09 (1.016) | 0.96 |
| **all five** | | 1.52 (0.895) | 0.58 |

Findings:
1. **0.84x on files over 50 ms**, 0.79x on QF_UFDT and 0.82x on QF_DT, with
   identical outputs on all 2,176 paired files and one fewer timeout.
2. **The a2t3 comparison overstates this round alone.** UFDT went from 4.48 to
   2.75 against `simplify`, but a2t6-a2t7 (option snapshots, flatten-once)
   contribute, and so does the lighter load than in a2t3.
   - QF_UF and QF_UFLIA (1.65/1.55, from 2.45/2.55) barely use this rule
     (0.99/0.95 in the A/B), so their drop comes from those earlier rounds.
   - The node-ratio differences in QF_UFLIA/QF_AUFLIA come from a2t3's arena2
     rows, not from this change.
3. **Next on UF/DT:** `cross.reduce` is called on every node and always fails
   (151K calls on vlsat3_k63, about 5 ms). After it, the engine's per-node
   overhead remains: frames, cache probes and the plugin dispatch around
   `config.reduce` (reduce step 94 ms against 57 ms in operators). That is the
   F3 no-rule fast path.

Full tables: [a2t8.md](arena_theory_compare/a2t8.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t8.jsonl` (`a2t8plot.jsonl` without the A/B
configurations, for plotting).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t8 rw simplify time](arena_theory_compare/a2t8_simplify_vs_arena2_categories_time.png) | ![a2t8 rw simplify nodes](arena_theory_compare/a2t8_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t8 rw time](arena_theory_compare/a2t8_arena_vs_arena2_categories_time.png) | ![a2t8 rw nodes](arena_theory_compare/a2t8_arena_vs_arena2_categories_nodes.png) |

### a2t9 (2026-12-26): full round after a2t5-a2t8 (measurement round k=5)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t9.exe` (the a2t8 build), SHA-256
`2281A60FD425732AE56EEDA1EAAE38467D692B59AE4AF2F9F37AF69BC6E40830`.
This is the fifth measurement round, a full one. It replaces a2t3 as the baseline
for later focused rounds.
- **Scope:** the whole corpus (9,894 files) and all ten configurations: `simplify`,
  `arena`, `arena_se_lin`, `arena_se_lin_la`, `arena2`, `arena2_se_lin`,
  `arena2_se_lin_la`, `arena2L`, `arena2L_se_lin` and `arena2L_se_lin_la`.
- **Runs:** 98,940 runs, `--jobs 18` (about 1.1 cores busy beforehand), 2 s, 21.6
  minutes. The WSL QF_BV_small part is a2r3 in `SEA_MLIR_COMPARE.md`.
- **Compared with a2t3:** a2t3 ran partly with 8 and partly with 18 workers; a2t9
  ran with 18 throughout. Every configuration was measured under the same load
  within each round, so within-round ratios are comparable. Ratios across rounds
  still carry the load difference.
- **Changes since a2t3:**
  - F4: arith `BR_DONE` (a2t5);
  - flatten-once (a2t6);
  - option snapshots, small numerals and atom `-` (a2t7);
  - final binary `distinct` (a2t8).

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9888 | 6 | 0 | 9894 | 87.7 | 0.51 | 13.5 |
| arena | 9861 | 30 | 3 | 9894 | 344.2 | 3.96 | 88.0 |
| arena_se_lin | 9644 | 248 | 2 | 9894 | 953.1 | 9.76 | 282.9 |
| arena_se_lin_la | 9643 | 250 | 1 | 9894 | 958.4 | 10.21 | 283.1 |
| arena2 | 9871 | 19 | 4 | 9894 | 213.0 | 2.50 | 56.6 |
| arena2_se_lin | 9634 | 257 | 3 | 9894 | 862.5 | 8.42 | 252.5 |
| arena2_se_lin_la | 9634 | 257 | 3 | 9894 | 861.8 | 8.52 | 255.4 |
| arena2L | 9874 | 16 | 4 | 9894 | 226.5 | 2.20 | 54.8 |
| arena2L_se_lin | 9557 | 333 | 4 | 9894 | 901.6 | 8.34 | 265.7 |
| arena2L_se_lin_la | 9552 | 338 | 4 | 9894 | 892.0 | 8.24 | 263.5 |

In a2t3, arena2 timed out on 31 files (19 now), `arena2_se_lin` on 302 (257),
`arena` on 38 (30) and `simplify` on 11 (6).

Rewriting time ratio by logic (geometric mean as in [a2t9.md](arena_theory_compare/a2t9.md);
a2t3 / a2t9, with the a2t9 nodes ratio in parentheses):

| logic | arena2 / simplify | arena2 / arena (rw) |
|---|---:|---:|
| QF_ABV | 1.92 / 1.81 (1.055) | 0.80 / 0.75 |
| QF_ALIA | 2.14 / 1.85 (0.987) | 0.85 / 0.71 |
| QF_ANIA | 1.69 / 1.58 (1.001) | 0.88 / 0.81 |
| QF_AUFBV | 1.73 / 1.54 (0.843) | 0.82 / 0.74 |
| QF_AUFLIA | 1.13 / 1.12 (1.016) | 1.00 / 0.97 |
| QF_AUFNIA | 3.74 / 3.30 (1.000) | 0.85 / 0.67 |
| QF_AX | 1.22 / 1.22 (1.000) | 0.94 / 0.93 |
| QF_BV | 1.46 / 1.55 (0.777) | 0.75 / 0.76 |
| QF_DT | 2.07 / 1.96 (0.815) | 0.79 / 0.76 |
| QF_IDL | 6.57 / 4.36 (0.850) | 0.73 / 0.57 |
| QF_LIA | 3.56 / 3.55 (1.011) | 0.76 / 0.68 |
| QF_LIRA | 4.33 / 6.58 (0.998) | 0.71 / 0.88 |
| QF_LRA | 4.73 / 3.88 (0.934) | 0.80 / 0.66 |
| QF_NIA | 1.95 / 1.94 (0.900) | 0.92 / 0.84 |
| QF_NIRA | 4.79 / 4.91 (0.996) | 0.91 / 0.87 |
| QF_NRA | 1.89 / 2.06 (0.854) | 0.89 / 0.84 |
| QF_RDL | 7.72 / 4.16 (0.695) | 0.81 / 0.46 |
| QF_S | 1.01 / 0.99 (1.109) | 0.98 / 0.98 |
| QF_SLIA | 1.10 / 1.12 (1.224) | 0.96 / 0.94 |
| QF_UF | 2.45 / 2.28 (0.995) | 0.79 / 0.78 |
| QF_UFBV | 3.07 / 2.77 (0.840) | 0.73 / 0.69 |
| QF_UFDT | 4.48 / 3.89 (0.556) | 0.66 / 0.57 |
| QF_UFIDL | 4.97 / 4.06 (0.740) | 0.66 / 0.61 |
| QF_UFLIA | 2.55 / 2.10 (0.922) | 0.70 / 0.54 |
| QF_UFLRA | 2.95 / 2.30 (0.867) | 0.81 / 0.67 |
| QF_UFNIA | 2.38 / 2.23 (0.955) | 0.82 / 0.80 |
| **all** | 2.34 / 2.13 (0.916) | 0.82 / 0.74 |

Pipelines and the legacy rule source (all logics; time ratio a2t3 / a2t9, a2t9
nodes ratio, a2t9 files where B is >2x slower / >2x faster):

| pair | time | nodes | >2x slower / faster |
|---|---:|---:|---|
| arena2_se_lin / arena_se_lin | 0.89 / 0.88 | 1.000 | 35 / 25 |
| arena2_se_lin_la / arena_se_lin_la | 0.90 / 0.86 | 1.000 | 31 / 22 |
| arena2L / arena2 | 0.93 / 0.96 | 0.996 | 3 / 6 |
| arena2L_se_lin / arena2_se_lin | 1.04 / 1.02 | 1.023 | 139 / 62 |
| arena2L_se_lin_la / arena2_se_lin_la | 1.02 / 1.01 | 1.034 | 146 / 64 |

Findings:
1. **The rw gap narrowed most where the focused rounds aimed.** arena2/simplify
   on QF_RDL went from 7.72 to 4.16 and on QF_IDL from 6.57 to 4.36. QF_UFIDL,
   QF_LRA, QF_UFLRA and QF_UFLIA dropped 18-23%, and QF_UFDT 13%. Overall it is
   2.13 (2.34), and arena2 is now 0.74x arena1's rw time (0.82x).
2. **Untouched logics stayed level**, which supports the improvements being
   real rather than load effects: QF_AX 1.22/1.22, QF_S 0.99, QF_LIA
   3.56/3.55. QF_BV and QF_NRA are slightly worse (1.46 to 1.55, 1.89 to 2.06),
   and QF_LIRA (7 files) is noisy.
3. **Pipelines** gained less (`arena2_se_lin` against arena1 0.89 to 0.88), since
   solve-eqs and the linear solver dominate them. They time out on 257 files
   against arena1's 248, so arena2's pipelines now time out slightly more often
   than arena1's.
4. **Legacy rule source (section 14):** `arena2L` is 0.96x arena2 in rw, so
   the arena2 rule improvements narrowed its 0.93x advantage. Its pipelines remain
   1.01-1.02x slower, with 76-81 more timeouts.
5. **Remaining largest gaps:** QF_LIRA/QF_NIRA (6.6/4.9, few files), QF_IDL/RDL/UFIDL
   (about 4.1-4.4), QF_LRA (3.9), QF_UFDT (3.9) and QF_LIA (3.6). The next
   rounds target the per-node engine overhead (F3) and linear children of
   comparisons.

Full tables: [a2t9.md](arena_theory_compare/a2t9.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t9.jsonl`.

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t9 rw simplify time](arena_theory_compare/a2t9_simplify_vs_arena2_categories_time.png) | ![a2t9 rw simplify nodes](arena_theory_compare/a2t9_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t9 rw time](arena_theory_compare/a2t9_arena_vs_arena2_categories_time.png) | ![a2t9 rw nodes](arena_theory_compare/a2t9_arena_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t9 se_lin time](arena_theory_compare/a2t9_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t9 se_lin nodes](arena_theory_compare/a2t9_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t9 se_lin_la time](arena_theory_compare/a2t9_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t9 se_lin_la nodes](arena_theory_compare/a2t9_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
| rw: arena2 vs arena2L | ![a2t9 legacy time](arena_theory_compare/a2t9_arena2_vs_arena2L_categories_time.png) | ![a2t9 legacy nodes](arena_theory_compare/a2t9_arena2_vs_arena2L_categories_nodes.png) |

### a2t10 (2026-12-26): monomials stored inline in the arith rewriter (ARENA2_PLAN.md 16.4 F6)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t10.exe`, SHA-256
`048C05EB52EEE3F55236D23305D2FE33BE9D47D30A0CF66727573893C16A3E5E`.
This is measurement round k=6, a focused round, the first after the full round a2t9.
- **Scope:** QF_IDL, QF_RDL, QF_LRA, QF_LIA, QF_NIA, QF_NRA and QF_UFLRA, with QF_UF
  as a control (3,769 files).
- **Rerun:** `arena2` with t10 and, concurrently over the same files, `arena2` with
  the a2t9 binary t9 as a same-load reference (`--jobs 9` each; about 1.2 cores
  busy beforehand), 2 s. Total 7,538 runs.
- **Baselines:** the `simplify` and `arena` rows were measured in a2t9 and copied
  into `a2t10.jsonl`. All tables cover only the eight selected logics.

**Profile.** The operator profile previously hid arithmetic comparisons:
`scripts/arena2_profile.py` parsed statistic names with `[\w.\-]+`, which drops
keys such as `arena2.op.arith.>=`. With the parser fixed, jobshop50 shows 59K `-`
at 1.26 us and 59K comparisons (`<=`, `>=`) at about 1.1 us, both under profiling.
- Each call collects monomials with `collect`, partitions them and renders the
  result with `render`.
- Each monomial held a heap-allocated `vector` of factors, and each list of
  monomials (`terms`, `nonconstant`, `left_terms`, `right_terms`, ...) was a heap
  `vector`. That is 8-10 allocations per comparison.

**Change.**
- `monomial::factors` is now `sbuffer<node_id, 2>`, with the factor stack in
  `collect` inline as well.
- Monomial lists are `buffer<monomial, true, 4>`: up to four monomials inline,
  destructors kept for rationals.
- The two `erase` call sites use a small shift helper; the few conversions to
  `vector<node_id>` copy explicitly.
- No rule or result changes. All 13 `test-arena2` suites pass, and outputs are
  byte-identical to t9 on 32 spot-checked files.
- Quiet rewrite phase on those 32 files: geometric mean 0.91x (BradleyMannaSipma
  226 to 192 ms, skdmxa-3x3-13 127 to 106 ms, the QF_BV files 0.95-1.00x).

**Same-load A/B** (t10 against t9, both `arena2`):

| logic | files | time t10/t9 (geomean) | files >50 ms: n, geomean | summed time t10 / t9 | outputs differing | non-ok t10 / t9 |
|---|---:|---:|---|---|---:|---|
| QF_IDL | 500 | 0.957 | 89, 0.896 | 14.5 s / 15.5 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.948 | 72, 0.893 | 10.1 s / 10.9 s | 0 | 0 / 0 |
| QF_LRA | 500 | 0.941 | 46, 0.923 | 8.6 s / 9.2 s | 0 | 0 / 0 |
| QF_NIA | 500 | 0.899 | 11, 0.874 | 2.9 s / 3.3 s | 0 | 0 / 0 |
| QF_NRA | 517 | 0.938 | 42, 0.902 | 4.7 s / 5.0 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.943 | 69, 0.929 | 11.2 s / 11.6 s | 0 | 0 / 0 |
| QF_UF (control) | 500 | 1.019 | 9, 0.979 | 2.4 s / 2.4 s | 0 | 0 / 0 |
| QF_UFLRA | 500 | 0.947 | 1, 0.770 | 2.1 s / 2.3 s | 0 | 0 / 0 |
| **all eight** | 3769 | 0.949 | 339, 0.907 | 56.5 s / 60.3 s | 0 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t9) | 3769 | 0 | 0 | 3769 | 16.4 | 0.76 | 10.2 |
| arena (a2t9) | 3768 | 1 | 0 | 3769 | 140.7 | 7.06 | 90.1 |
| arena2 | 3769 | 0 | 0 | 3769 | 56.5 | 3.78 | 42.3 |
| arena2 with t9 (same load) | 3769 | 0 | 0 | 3769 | 60.3 | 3.79 | 44.1 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t9:

| logic | a2t9 arena2 / simplify | a2t10 arena2 / simplify | a2t10 arena2 / arena (rw) |
|---|---:|---:|---:|
| QF_IDL | 4.36 (0.850) | 3.49 (0.850) | 0.46 |
| QF_RDL | 4.16 (0.695) | 3.46 (0.695) | 0.39 |
| QF_LRA | 3.88 (0.934) | 3.16 (0.934) | 0.54 |
| QF_LIA | 3.55 (1.011) | 2.68 (1.011) | 0.51 |
| QF_NIA | 1.94 (0.900) | 1.74 (0.900) | 0.75 |
| QF_NRA | 2.06 (0.854) | 1.72 (0.854) | 0.70 |
| QF_UFLRA | 2.30 (0.867) | 1.89 (0.867) | 0.55 |
| QF_UF (control) | 2.28 (0.995) | 1.94 (0.995) | 0.67 |
| **all eight** | | 2.35 (0.897) | 0.57 |

Findings:
1. **The A/B gain is 0.95x overall and 0.91x on files over 50 ms**, spread
   evenly across the arithmetic logics (0.87-0.93x on large files), with
   identical outputs and no timeouts. QF_UF, which has no arithmetic, is flat.
2. **The drop against a2t9 is mostly load.** The QF_UF control falls from 2.28
   to 1.94 although the A/B shows no change, because a2t9 ran ten
   configurations, including the pipelines, on 18 workers. Read the a2t9 to
   a2t10 change in each logic against the control's 0.85x, not as the gain.
3. **Next for arithmetic:** a comparison still builds an intermediate `(+ x (* -1 y))`
   for each `-` child, which the comparison then splits into `x >= y + c`.
   Collecting `-`/`+` children directly in comparisons (section 13's deferred
   rebuild applied to linear terms) would avoid building those intermediate
   nodes.

Full tables: [a2t10.md](arena_theory_compare/a2t10.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t10.jsonl` and `a2t10ref.jsonl` (t9).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t10 rw simplify time](arena_theory_compare/a2t10_simplify_vs_arena2_categories_time.png) | ![a2t10 rw simplify nodes](arena_theory_compare/a2t10_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t10 rw time](arena_theory_compare/a2t10_arena_vs_arena2_categories_time.png) | ![a2t10 rw nodes](arena_theory_compare/a2t10_arena_vs_arena2_categories_nodes.png) |

### a2t11 (2026-12-26): comparisons collect their differences directly (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t11.exe`, SHA-256
`4CCE0BA4CAC6F2014A99E1B992E9920A6372281B749BA8DF7D553503EADC6F07`.
This is measurement round k=7, a focused round.
- **Scope:** QF_IDL, QF_RDL, QF_LRA, QF_LIA, QF_UFIDL, QF_NIA and QF_UFLIA, with
  QF_BV as a control (3,754 files).
- **Rerun:** a same-binary A/B, `arena2_base` against
  `arena2_variant :arena2_defer_linear false` (7,504 runs, `--jobs 18`; about
  1.2 cores busy beforehand), 2 s.
- **Fair A/B:** both arms with an explicit setting (`:arena2_defer_linear true`
  against `false`), concurrently with `--jobs 9` each, on QF_RDL, QF_IDL and
  QF_ANIA (1,812 runs).
- **Total:** 9,316 runs. The `simplify` and `arena` rows were measured in a2t9 and
  copied into `a2t11.jsonl`. The `arena2` rows are the `arena2_base` runs. All
  tables cover only the selected logics.

**Change.** In QF_IDL/QF_RDL, comparisons are mostly `(>= (- x y) c)`.
- Before, the engine first reduced the `-` child to `(+ x (* -1 y))`; the
  comparison then collected the same monomials and built the split form
  `(>= x (+ y c))`. The intermediate sum, product and numeral were discarded.
- Now a `-` whose parent is an arithmetic comparison (`<=`, `>=`, `<`, `>`, or `=`
  over Int/Real) is handed up unreduced and not memoized, like the a2t2 chain
  links. The comparison's `collect` reads through it directly.
- Conditions: the difference must be flattenable (`can_flatten`) both before and
  after rebuilding its children, so `collect` does not treat a shared node as an
  atom.
- The deferral is off whenever another rule could see the comparison first or keep
  the difference: `arena_factor`, certified producers, lookahead, application
  reducers, `pull_cheap_ite`, `push_ite_arith`, proofs. It is also off under the
  parameter `arena2_defer_linear=false`.
- `-` never hoists factors and `sort_sums` is false by default, so `collect`
  produces the same monomials in the same order with or without the intermediate
  sum.
- All 13 `test-arena2` suites pass. Quiet A/B on 32 files: geometric mean 0.92x
  (jobshop 0.66-0.76x, skdmxa 0.79x), byte-identical outputs except one QF_UFLIA
  file (below).

**A/B with a parameter only in the variant arm** (the first run):

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_BV (control) | 500 | 0.877 | 38, 0.902 | 6.1 s / 6.5 s | 0 | 0 / 0 |
| QF_IDL | 500 | 1.002 | 85, 0.892 | 13.3 s / 14.4 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.965 | 66, 0.963 | 9.5 s / 9.7 s | 0 | 0 / 0 |
| QF_LRA | 500 | 0.927 | 44, 0.958 | 8.1 s / 8.2 s | 0 | 0 / 0 |
| QF_NIA | 500 | 0.868 | 10, 0.899 | 2.4 s / 2.7 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.866 | 65, 0.760 | 9.1 s / 11.2 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 0.959 | 79, 0.989 | 13.9 s / 13.9 s | 0 | 0 / 0 |
| QF_UFLIA | 499 | 0.979 | 37, 0.981 | 7.7 s / 7.8 s | 2 (both larger) | 2 / 3 |
| **all eight** | 3751 | 0.933 | 424, 0.913 | 70.3 s / 74.3 s | 2 | 2 / 3 |

**The control exposes a measurement bias.** QF_BV has no arithmetic comparisons,
yet its variant arm is 0.88-0.90x as fast as the base.
- Generated parameter getters scan the local parameter list on every call, and the
  bv rewriter still reads its options through them (a2t7 snapshot only the arith
  and basic options).
- An arm with an extra setting is therefore slower everywhere, so this kind of A/B
  overstates the change. The same bias affects a2t5 (no control) and a2t8 (its
  QF_AUFLIA control was 0.914x).
- `arena_theory_compare.py` now takes `--base`, so both arms carry an explicit
  setting.

**Fair A/B** (both arms explicit, run concurrently):

| logic | files | time on/off (geomean) | files >50 ms: n, geomean | summed time on / off | outputs differing | non-ok on / off |
|---|---:|---:|---|---|---:|---|
| QF_ANIA (control) | 154 | 1.159 | 0, - | 0.3 s / 0.3 s | 0 | 0 / 0 |
| QF_IDL | 500 | 0.884 | 90, 0.857 | 13.6 s / 15.1 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.899 | 62, 0.812 | 9.2 s / 10.9 s | 0 | 0 / 0 |
| **all three** | 906 | 0.930 | 152, 0.839 | 23.1 s / 26.3 s | 0 | 0 / 0 |

QF_ANIA's 1.16x is over sub-millisecond files only (none above 50 ms).

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t9) | 3751 | 3 | 0 | 3754 | 29.4 | 1.21 | 17.0 |
| arena (a2t9) | 3749 | 5 | 0 | 3754 | 199.1 | 10.50 | 138.3 |
| arena2 | 3752 | 0 | 2 | 3754 | 72.1 | 4.38 | 56.0 |
| arena2 `:arena2_defer_linear false` | 3751 | 1 | 2 | 3754 | 74.3 | 4.70 | 56.4 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t9; read them against the
QF_BV control, as in a2t10:

| logic | a2t9 arena2 / simplify | a2t11 arena2 / simplify | a2t11 arena2 / arena (rw) |
|---|---:|---:|---:|
| QF_IDL | 4.36 (0.850) | 3.19 (0.850) | 0.42 |
| QF_RDL | 4.16 (0.695) | 2.87 (0.695) | 0.32 |
| QF_UFIDL | 4.06 (0.740) | 2.88 (0.740) | 0.43 |
| QF_LRA | 3.88 (0.934) | 2.88 (0.934) | 0.49 |
| QF_LIA | 3.55 (1.011) | 2.42 (1.011) | 0.46 |
| QF_NIA | 1.94 (0.900) | 1.60 (0.900) | 0.69 |
| QF_UFLIA | 2.10 (0.922) | 1.55 (0.922) | 0.40 |
| QF_BV (control) | 1.55 (0.777) | 1.25 (0.777) | 0.61 |
| **all eight** | | 2.17 (0.859) | 0.48 |

Findings:
1. **The fair A/B gives 0.84x on files over 50 ms** (QF_IDL 0.86x, QF_RDL 0.81x),
   with identical outputs on all 752 IDL/RDL files.
2. **Two QF_UFLIA outputs differ**, both slightly larger. In the old path, the
   rendered `(+ (* c x) -K)` hash-consed to a node shared elsewhere, so the
   comparison treated it as an atom and isolated against it:
   `(= (+ (* c x) -K) (f ..))`. Collected through the unshared `-`, the result is
   the split form `(= (* c x) (+ (f ..) K))`. Both are equivalent: the same
   monomials, without the sharing cut. `check-sat` on that file times out
   (120 s) in both variants.
3. **Earlier same-binary A/Bs overstated their gains** by roughly the control's
   0.9x: a2t5 (F4, 0.81x reported) and a2t8 (`distinct`, 0.84x reported; QF_UFDT
   0.79x against the 0.91x control). Their direction stands, since the outputs and
   per-file profiles agree. Snapshotting the bv options would remove the bias
   and speed up bv.
4. **Cross-round ratios** again fall more than the A/B shows: QF_BV moves from 1.55
   to 1.25 with no change, because a2t9 ran all ten configurations.

Full tables: [a2t11.md](arena_theory_compare/a2t11.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t11.jsonl` (A/B), `a2t11plot.jsonl`, and
`a2t11on.jsonl`/`a2t11off.jsonl` (fair A/B).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t11 rw simplify time](arena_theory_compare/a2t11_simplify_vs_arena2_categories_time.png) | ![a2t11 rw simplify nodes](arena_theory_compare/a2t11_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t11 rw time](arena_theory_compare/a2t11_arena_vs_arena2_categories_time.png) | ![a2t11 rw nodes](arena_theory_compare/a2t11_arena_vs_arena2_categories_nodes.png) |

### a2t12 (2026-12-26): snapshot the remaining plugin options (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t12.exe`, SHA-256
`06FA14AD5540FCB14403C1471DCD6C1B5243B3FE71118A617A36F063845753DC`.
This is measurement round k=8, a focused round.
- **Scope:** the bv logics QF_BV, QF_UFBV, QF_ABV and QF_AUFBV, plus QF_AX (array),
  QF_S and QF_SLIA (seq), QF_NIA (polynomial options) and QF_LRA as a control
  (4,081 files).
- **A/B:** t12 against t11, run concurrently with `--jobs 9` each (about 1.1 cores
  busy beforehand), 2 s; 8,162 runs.
- **Bias probe:** a same-binary run of t12 on QF_BV and QF_UFBV, with
  `arena2_variant :arena2_defer_linear false` against a plain `arena2_base`
  (2,004 runs).
- **Total:** 10,166 runs. That is slightly over the 10K budget, because of the
  probe.
- The `simplify` and `arena` rows are from a2t9, copied into `a2t12.jsonl`.

**Change.** a2t11 showed that generated parameter getters scan the local parameter
list on every call. Any A/B arm carrying an extra setting was therefore slower,
most visibly in bv.
- The bv, array, seq and fpa plugins now snapshot the options they read per node,
  following the a2t7 arith/basic pattern:
  - bv: `bv_extract_prop`, `elim_sign_ext`, `bv_sort_ac`, `mul2concat`,
    `hi_div0`, `bit2bool`, `split_concat_eq`, `bv_not_simpl`, `flat` and
    `arena_lookahead_max_nodes`;
  - array: the select/store expansion options and `arena_private_store`;
  - seq: `coalesce_chars`;
  - fpa: `hi_fp_unspecified`.
- arith also snapshots `hoist_mul`, `som` and `som_blowup`.
- The snapshots refresh through a shared `rewriter_plugin::options_stale`, which
  checks the local and global parameter generations.
- No rule changed. All 13 `test-arena2` suites pass.

**A/B t12 against t11:**

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_ABV | 506 | 0.999 | 18, 0.873 | 5.1 s / 5.4 s | 0 | 0 / 0 |
| QF_AUFBV | 73 | 0.987 | 23, 0.955 | 5.9 s / 6.2 s | 0 | 1 / 1 |
| QF_AX | 500 | 1.011 | 0, - | 0.5 s / 0.4 s | 0 | 0 / 0 |
| QF_BV | 500 | 1.010 | 41, 0.950 | 6.6 s / 6.6 s | 0 | 0 / 0 |
| QF_LRA | 500 | 1.004 | 53, 1.015 | 9.1 s / 9.0 s | 0 | 0 / 0 |
| QF_NIA | 500 | 1.020 | 8, 0.982 | 2.5 s / 2.5 s | 0 | 0 / 0 |
| QF_S | 500 | 1.000 | 15, 0.990 | 3.3 s / 3.3 s | 0 | 0 / 0 |
| QF_SLIA | 500 | 0.996 | 10, 0.982 | 2.2 s / 2.3 s | 0 | 0 / 0 |
| QF_UFBV | 502 | 1.021 | 60, 1.019 | 10.8 s / 10.7 s | 0 | 2 / 2 |
| **all nine** | 4081 | 1.007 | 228, 0.982 | 45.8 s / 46.3 s | 0 | 3 / 3 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t9) | 4078 | 3 | 0 | 4081 | 31.6 | 0.35 | 8.4 |
| arena (a2t9) | 4070 | 11 | 0 | 4081 | 70.7 | 1.83 | 42.0 |
| arena2 (t12) | 4078 | 3 | 0 | 4081 | 45.8 | 1.06 | 25.2 |
| arena2 (t11) | 4078 | 3 | 0 | 4081 | 46.3 | 1.06 | 25.4 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t9:

| logic | a2t12 arena2 (t11) / simplify | a2t12 arena2 (t12) / simplify | a2t12 arena2 / arena (rw) |
|---|---:|---:|---:|
| logic | a2t12 arena2 (t11) / simplify | a2t12 arena2 (t12) / simplify | a2t12 arena2 / arena (rw) |
|---|---:|---:|---:|
| QF_ABV | 1.69 (1.055) | 1.68 (1.055) | 0.70 |
| QF_AUFBV | 1.81 (0.843) | 1.79 (0.843) | 0.86 |
| QF_AX | 1.24 (1.000) | 1.25 (1.000) | 0.95 |
| QF_BV | 1.30 (0.777) | 1.31 (0.777) | 0.64 |
| QF_LRA | 3.24 (0.934) | 3.25 (0.934) | 0.55 |
| QF_NIA | 1.62 (0.900) | 1.65 (0.900) | 0.71 |
| QF_S | 0.97 (1.109) | 0.97 (1.109) | 0.96 |
| QF_SLIA | 1.06 (1.224) | 1.06 (1.224) | 0.89 |
| QF_UFBV | 2.70 (0.840) | 2.75 (0.840) | 0.69 |
| **all nine** | 1.59 (0.968) | 1.60 (0.968) | 0.75 |

**Bias probe** (t12, variant arm with an extra parameter against a plain base):

| logic | files | variant/base (geomean) | files >50 ms: n, geomean |
|---|---:|---:|---|
| QF_BV | 500 | 0.983 | 47, 1.026 |
| QF_UFBV | 500 | 1.018 | 52, 0.954 |

In a2t11, the same probe on QF_BV gave 0.877 (0.902 over 50 ms).

Findings:
1. **The A/B bias is gone.** A variant-only parameter is now within noise on bv,
   so same-binary `--variant` A/Bs are fair again for every plugin family.
   `--base` is still recommended.
2. **The speed effect is small:** 0.98x on files over 50 ms (QF_ABV 0.87x on 18
   files, QF_BV 0.95x on 41 files) and 1.01x overall. Outputs are identical on
   all 4,078 files that both arms completed.
   - Default-option getter scans are cheap, because the local list is empty.
   - The cost appeared only when a setting was present, which is the case in
     every `using-params` call and in the experiments.
3. **The remaining rw gaps are in arithmetic:** QF_LRA 3.25x and QF_UFBV 2.75x
   against simplify. bv (QF_BV 1.31x) and seq (QF_S 0.97x) are close to
   simplify.

Full tables: [a2t12.md](arena_theory_compare/a2t12.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t12.jsonl` (t12), `a2t12ref.jsonl` (t11) and
`a2t12bias.jsonl` (probe).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t12 rw simplify time](arena_theory_compare/a2t12_simplify_vs_arena2_categories_time.png) | ![a2t12 rw simplify nodes](arena_theory_compare/a2t12_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t12 rw time](arena_theory_compare/a2t12_arena_vs_arena2_categories_time.png) | ![a2t12 rw nodes](arena_theory_compare/a2t12_arena_vs_arena2_categories_nodes.png) |

### a2t13 (2026-12-26): collect left-nested difference chains once (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t13.exe`, SHA-256
`045B098DF1710A7C126706358416A639E65D3C20DBFDC6E405C463AE9068168B`.
This is measurement round k=9, a focused round.
- **Scope:** QF_LRA, QF_LIA, QF_IDL, QF_RDL, QF_UFLRA, QF_UFIDL and QF_NRA, plus
  QF_BV as a control (3,769 files).
- **A/B:** t13 against t12, run concurrently with `--jobs 9` each, 2 s; 7,538 runs.
  The host had 3.4 cores busy beforehand, so 18 jobs slightly oversubscribed it;
  both arms shared that load.
- **Fair A/B:** same binary, both arms explicit (`:arena2_defer_sub_chain true`
  against `false`), `--jobs 18` with 0.8 cores busy, on QF_RDL, QF_IDL and QF_LRA
  (2,504 runs).
- **Total:** 10,042 runs. That is slightly over the 10K budget, because of the
  fair A/B.
- The `simplify` and `arena` rows were measured in a2t9. All tables cover only the
  selected logics.

**Profile.** The largest QF_LRA gaps against simplify (10-20x) are TM temporal
planning files.
- Their equalities are left-nested difference chains,
  `(= (- (- (- (- r25 r26) r763) r764) ...) 0)`, up to 25 deep.
- Each inner `-` was reduced to a sum, then recollected and rerendered by the
  next level, which is quadratic in the chain length.
- In `p6-zenonumeric_s7`, 1,009 `-` reductions took 12.6 ms of a 52 ms rewrite.
- a2t11 deferred only a `-` directly under a comparison.

**Change.**
- The a2t11 deferral (`defer_linear`) now also accepts a `-` whose parent is an
  arithmetic `-`. The whole chain is handed up unreduced and collected once, by
  the comparison or by the topmost `-`.
- The parent `-` reduces by `collect` plus `render`. `collect` already reads
  through flattenable `-` nodes at any argument position, with the sign of that
  position.
- `+` parents are left out: `sum()` hoists factors and tries the algebraic
  evaluator before collecting.
- New parameter `arena2_defer_sub_chain` (default true). It requires
  `arena2_defer_linear` and its gating.
- All 13 `test-arena2` suites pass.
- Effect on TM files (best of 3, profiled):
  - `p6-zenonumeric_s7`: 45.6 ms to 31.2 ms (`-` reductions 1,009 to 7);
  - `p5-zenonumeric_s5`: 23.5 ms to 16.6 ms.

**A/B t13 against t12:**

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_BV | 500 | 1.034 | 41, 0.961 | 6.4 s / 6.4 s | 0 | 0 / 0 |
| QF_IDL | 500 | 1.027 | 85, 1.073 | 14.5 s / 13.9 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.923 | 74, 0.987 | 10.1 s / 10.3 s | 0 | 0 / 0 |
| QF_LRA | 500 | 1.005 | 48, 1.003 | 8.6 s / 8.6 s | 0 | 0 / 0 |
| QF_NRA | 517 | 0.997 | 37, 0.999 | 4.4 s / 4.5 s | 0 | 0 / 0 |
| QF_RDL | 252 | 1.045 | 65, 1.093 | 10.1 s / 9.4 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 1.006 | 90, 0.994 | 14.6 s / 14.7 s | 0 | 0 / 0 |
| QF_UFLRA | 500 | 1.011 | 1, 1.118 | 2.1 s / 2.1 s | 10 | 0 / 0 |
| **all eight** | 3769 | 1.003 | 441, 1.020 | 70.8 s / 70.0 s | 10 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t9) | 3766 | 3 | 0 | 3769 | 24.2 | 1.26 | 16.5 |
| arena (a2t9) | 3768 | 1 | 0 | 3769 | 191.9 | 10.25 | 128.3 |
| arena2 (t13) | 3769 | 0 | 0 | 3769 | 70.8 | 4.67 | 55.8 |
| arena2 (t12) | 3769 | 0 | 0 | 3769 | 70.0 | 4.66 | 56.1 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t9:

| logic | arena2 (t12) / simplify | arena2 (t13) / simplify | arena2 (t13) / arena (rw) |
|---|---:|---:|---:|
| QF_BV | 1.29 (0.777) | 1.33 (0.777) | 0.65 |
| QF_IDL | 3.20 (0.850) | 3.29 (0.850) | 0.43 |
| QF_LIA | 2.62 (1.011) | 2.42 (1.011) | 0.46 |
| QF_LRA | 3.05 (0.934) | 3.06 (0.934) | 0.52 |
| QF_NRA | 1.69 (0.854) | 1.69 (0.854) | 0.69 |
| QF_RDL | 2.88 (0.695) | 3.01 (0.695) | 0.34 |
| QF_UFIDL | 2.91 (0.740) | 2.93 (0.740) | 0.44 |
| QF_UFLRA | 1.83 (0.866) | 1.85 (0.866) | 0.54 |
| **all eight** | 2.29 (0.846) | 2.30 (0.846) | 0.51 |

**Fair same-binary A/B** (on/off, geometric mean): QF_LRA 0.949 (500 files; 0.959
on the 53 over 50 ms), QF_IDL 0.992 (0.988), QF_RDL 1.057 (1.019). Outputs are
identical.

Findings:
1. **The difference chains benefit:**
   - TM files run at 0.52-0.74x (for example `p7-zenonumeric_s6`: 70 ms to
     36 ms);
   - QF_LRA overall 0.95x in the fair A/B;
   - QF_LIA overall 0.92x in the concurrent A/B.
2. **QF_RDL/IDL movements are noise.** No QF_RDL file contains a nested `-`, so
   the new path never fires there: the 1.06x/1.09x readings are load noise
   between runs. QF_RDL is the noisiest logic in earlier rounds too.
3. **Ten QF_UFLRA outputs are 1-2 nodes smaller.** This is the a2t11 sharing cut:
   a rendered intermediate sum used to hash-cons to a node shared elsewhere.
   `check-sat` agrees with the deferral on and off (unsat/sat on two of the
   files).
4. **QF_LRA's median gap (3.06x) is not chain-shaped.** The profiled LassoRanker
   files spend their time in `+` (13K calls) and `=` (9K calls) over shared sums,
   with rebuild at 19%. The next candidates are deferring `-` under `+` with an
   exactness argument for hoisting, and the cost of `=` over sums.

Full tables: [a2t13.md](arena_theory_compare/a2t13.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t13.jsonl` (t13), `a2t13ref.jsonl` (t12) and
`a2t13fair.jsonl` (fair A/B).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t13 rw simplify time](arena_theory_compare/a2t13_simplify_vs_arena2_categories_time.png) | ![a2t13 rw simplify nodes](arena_theory_compare/a2t13_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t13 rw time](arena_theory_compare/a2t13_arena_vs_arena2_categories_time.png) | ![a2t13 rw nodes](arena_theory_compare/a2t13_arena_vs_arena2_categories_nodes.png) |

### a2t14 (2026-12-26): full round k=10, inline collect/render buffers

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t14.exe`, SHA-256
`1FDE25B8664DF1875C006FE27F20AA3557050A6ADD0E17A38A5E9C9DDB1CF4A7`.
This is measurement round k=10, a full one. It replaces a2t9 as the baseline for
later focused rounds.
- **Scope:** the whole corpus (9,894 files) and all ten configurations.
- **Runs:** 98,940 runs, `--jobs 18` (about 1.2 cores busy beforehand), 2 s, 18.5
  minutes.
- The WSL QF_BV_small part is a2r4 in `SEA_MLIR_COMPARE.md`.

**Change in this round (a2t14).**
- Arithmetic `collect` keeps its work list inline (`buffer<item, true, 8>`), and
  `render` keeps its argument and factor lists inline (`sbuffer`). Every sum,
  difference and comparison used to allocate them on the heap.
- No rule changed. All 13 `test-arena2` suites pass.
- Quiet best-of-5 rewrite times against t13:
  - LassoRanker `sas2` 79.6 to 68.6 ms (0.86);
  - LassoRanker `elmhes` 0.86;
  - latendresse `ecoliFBA` 0.84;
  - tropical-matrix 0.94;
  - TM `p6` 0.93;
  - geometric mean 0.88.

**Changes since a2t9:**
- a2t10: inline monomials;
- a2t11: comparisons collect `-` children (`arena2_defer_linear`);
- a2t12: plugin option snapshots;
- a2t13: `-` chains collected once (`arena2_defer_sub_chain`);
- a2t14: inline `collect`/`render` buffers.

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9887 | 7 | 0 | 9894 | 82.8 | 0.48 | 13.3 |
| arena | 9865 | 26 | 3 | 9894 | 346.1 | 3.89 | 89.5 |
| arena_se_lin | 9654 | 239 | 1 | 9894 | 940.3 | 9.74 | 272.1 |
| arena_se_lin_la | 9652 | 241 | 1 | 9894 | 943.8 | 10.20 | 269.9 |
| arena2 | 9876 | 15 | 3 | 9894 | 185.2 | 2.10 | 49.2 |
| arena2_se_lin | 9671 | 220 | 3 | 9894 | 822.2 | 7.77 | 234.9 |
| arena2_se_lin_la | 9670 | 221 | 3 | 9894 | 823.0 | 7.72 | 234.3 |
| arena2L | 9874 | 16 | 4 | 9894 | 200.1 | 2.02 | 51.0 |
| arena2L_se_lin | 9556 | 334 | 4 | 9894 | 850.0 | 7.99 | 251.1 |
| arena2L_se_lin_la | 9550 | 340 | 4 | 9894 | 837.5 | 8.05 | 246.9 |

In a2t9, arena2 timed out on 19 files (15 now), `arena2_se_lin` on 257 (220),
`arena_se_lin` on 248 (239) and `arena2L_se_lin` on 333 (334).

Rewriting time ratio by logic (geometric mean; a2t9 / a2t14, with the a2t14 nodes
ratio in parentheses):

| logic | arena2 / simplify | arena2 / arena (rw) |
|---|---:|---:|
| QF_ABV | 1.81 / 1.79 (1.055) | 0.75 / 0.76 |
| QF_ALIA | 1.85 / 1.71 (0.987) | 0.71 / 0.69 |
| QF_ANIA | 1.58 / 1.53 (1.001) | 0.81 / 0.78 |
| QF_AUFBV | 1.54 / 1.74 (0.847) | 0.74 / 0.92 |
| QF_AUFLIA | 1.12 / 1.12 (1.016) | 0.97 / 0.94 |
| QF_AUFNIA | 3.30 / 3.83 (1.000) | 0.67 / 0.73 |
| QF_AX | 1.22 / 1.24 (1.000) | 0.93 / 0.93 |
| QF_BV | 1.55 / 1.62 (0.777) | 0.76 / 0.78 |
| QF_DT | 1.96 / 1.89 (0.815) | 0.76 / 0.72 |
| QF_IDL | 4.36 / 3.73 (0.850) | 0.57 / 0.49 |
| QF_LIA | 3.55 / 2.84 (1.011) | 0.68 / 0.56 |
| QF_LIRA | 6.58 / 5.52 (0.998) | 0.88 / 0.67 |
| QF_LRA | 3.88 / 3.19 (0.934) | 0.66 / 0.56 |
| QF_NIA | 1.94 / 1.71 (0.900) | 0.84 / 0.75 |
| QF_NIRA | 4.91 / 3.28 (0.996) | 0.87 / 0.66 |
| QF_NRA | 2.06 / 1.80 (0.854) | 0.84 / 0.76 |
| QF_RDL | 4.16 / 3.05 (0.695) | 0.46 / 0.32 |
| QF_S | 0.99 / 1.00 (1.109) | 0.98 / 0.97 |
| QF_SLIA | 1.12 / 1.08 (1.224) | 0.94 / 0.94 |
| QF_UF | 2.28 / 2.19 (0.995) | 0.78 / 0.74 |
| QF_UFBV | 2.77 / 2.75 (0.840) | 0.69 / 0.71 |
| QF_UFDT | 3.89 / 3.35 (0.556) | 0.57 / 0.52 |
| QF_UFIDL | 4.06 / 3.69 (0.740) | 0.61 / 0.52 |
| QF_UFLIA | 2.10 / 1.75 (0.922) | 0.54 / 0.47 |
| QF_UFLRA | 2.30 / 2.25 (0.866) | 0.67 / 0.60 |
| QF_UFNIA | 2.23 / 1.91 (0.954) | 0.80 / 0.76 |
| **all** | 2.13 / 1.97 (0.916) | 0.74 / 0.69 |

Pipelines and the legacy rule source (all logics; time ratio a2t9 / a2t14, a2t14
nodes ratio, and the number of files where the first configuration is more than
2x slower / faster, among files over 50 ms):

| pair | time | nodes | >2x slower / faster, files >50 ms (a2t9) | same (a2t14) |
|---|---:|---:|---|---|
| arena2_se_lin / arena_se_lin | 0.88 / 0.83 | 1.000 | 58 / 167 | 49 / 200 |
| arena2_se_lin_la / arena_se_lin_la | 0.86 / 0.81 | 1.000 | 50 / 159 | 37 / 239 |
| arena2L / arena2 | 0.96 / 0.99 | 1.003 | 184 / 184 | 220 / 158 |
| arena2L_se_lin / arena2_se_lin | 1.02 / 1.08 | 1.022 | 363 / 307 | 400 / 226 |
| arena2L_se_lin_la / arena2_se_lin_la | 1.01 / 1.07 | 1.033 | 339 / 277 | 337 / 227 |

Findings:
1. **The arithmetic rw gaps narrowed again:**
   - QF_RDL 4.16 to 3.05, QF_IDL 4.36 to 3.73, QF_LRA 3.88 to 3.19, QF_LIA 3.55
     to 2.84, QF_UFLIA 2.10 to 1.75, QF_NIRA 4.91 to 3.28;
   - QF_UFDT 3.89 to 3.35;
   - overall 2.13 to 1.97 against simplify, and arena2 is now 0.69x arena1's rw
     time (0.74x).
   - Logics with no targeted change stay level, which supports these gains being
     real: QF_AX 1.24, QF_S 1.00, QF_UFBV 2.75, QF_ABV 1.79.
2. **QF_BV (1.55 to 1.62), QF_AUFBV (1.54 to 1.74, 73 files) and QF_AUFNIA (15
   files) are slightly worse.** These are small-file or few-file logics, where
   2 s-timeout ratios are noise-prone.
   - The a2t12 A/B showed bv unchanged against t11.
   - simplify's total time fell 6% against a2t9 (87.7 s to 82.8 s): the runs had
     less load, and ratios at sub-millisecond times favor the faster tool.
3. **The pipelines now run at 0.83x (se_lin) and 0.81x (se_lin_la) of arena1**
   (a2t9: 0.88/0.86).
   - Timeouts fell from 257 to 220, now below arena1's 239/241.
   - Among files over 50 ms, arena2 is more than 2x faster on 200-239 files and
     more than 2x slower on 37-49.
4. **The legacy rule source fell further behind.** `arena2L` is 0.99x arena2 in
   rw, and its pipelines are 1.07-1.08x slower with 114-119 more timeouts. The
   arena2 rules are now the better default.
5. **Remaining largest gaps:**
   - QF_LIRA 5.52 (7 files);
   - QF_AUFNIA 3.83 (15 files);
   - QF_IDL 3.73, QF_UFIDL 3.69, QF_UFDT 3.35, QF_NIRA 3.28, QF_LRA 3.19,
     QF_RDL 3.05, QF_LIA 2.84 and QF_UFBV 2.75.

Full tables: [a2t14.md](arena_theory_compare/a2t14.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t14.jsonl`.

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t14 rw simplify time](arena_theory_compare/a2t14_simplify_vs_arena2_categories_time.png) | ![a2t14 rw simplify nodes](arena_theory_compare/a2t14_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t14 rw time](arena_theory_compare/a2t14_arena_vs_arena2_categories_time.png) | ![a2t14 rw nodes](arena_theory_compare/a2t14_arena_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t14 se_lin time](arena_theory_compare/a2t14_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t14 se_lin nodes](arena_theory_compare/a2t14_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t14 se_lin_la time](arena_theory_compare/a2t14_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t14 se_lin_la nodes](arena_theory_compare/a2t14_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
| rw: arena2 vs arena2L | ![a2t14 legacy time](arena_theory_compare/a2t14_arena2_vs_arena2L_categories_time.png) | ![a2t14 legacy nodes](arena_theory_compare/a2t14_arena2_vs_arena2L_categories_nodes.png) |

### a2t15 (2026-12-26): binary `distinct` over Int/Real atoms is final (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t15.exe`, SHA-256
`BD6BF41B1C67432E81D233766F97DFEDCE36CE56A6B9066F77A2A15B01B2EA68`.
This is measurement round k=11, a focused round.
- **Scope:** QF_IDL, QF_UFIDL, QF_LIA, QF_UFLIA, QF_LRA, QF_UFLRA, QF_RDL and
  QF_AUFLIA, plus QF_BV as a control (4,254 files).
- **A/B:** t15 against t14, run concurrently with `--jobs 9` each (about 1.7 cores
  busy beforehand), 2 s; 8,508 runs.
- **Baseline:** the `simplify` and `arena` rows were measured in a2t14, the full
  round, under that round's heavier load. Ratios against them are lower than in
  a2t14 itself; compare t15 with t14 within this round.
- All tables cover only the selected logics.

**Profile.** Most of the remaining QF_IDL/QF_UFIDL excess is in the Bouvier vlsat
files (40 of the 60 files with the largest excess).
- They assert 17-35K binary `distinct` atoms over Int constants.
- `distinct` builds `(not (= y x))` and returns `BR_REWRITE_FULL`. The engine
  then reduces the new `=` (arith `collect`/`render`, which returns the same
  node) and visits the `not` (no rule).
- The a2t8 shortcut (`final_difference`) covered only uninterpreted and datatype
  sorts.

**Change.**
- `basic_rewriter::final_difference` also accepts `(not (= x y))` over Int/Real
  when both arguments are uninterpreted applications. Equal arguments and
  numeral pairs are decided before this point.
- With default options, arith's `comparison()` returns that equality unchanged:
  the split form puts the +1 term left and the -1 term right; one-factor atoms
  are not `nonnegative`; and `gcd_rounding` and `elim_to_real` do not apply.
- The option snapshot (`arith_difference_done`) turns the shortcut off under any
  option that would change the form: `arith_lhs`, `eq2ineq`, `sort_eq`,
  `arena_arith_eq_isolate`, `arena_factor`, or a rule source other than arena2.
  It is also off under the new parameter `arena2_arith_distinct_done=false`.
- All 13 `test-arena2` suites pass.
- Profiled best of 3, off to on:
  - `vlsat3_c30` 119.7 to 68.3 ms;
  - `vlsat3_l50` 133.8 to 87.1 ms;
  - `vlsat3_l18` 151.2 to 115.8 ms;
  - `=` visits fall by 33-35K per file, and the `not` visits disappear.

**A/B t15 against t14:**

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_AUFLIA | 500 | 1.002 | 0, - | 0.2 s / 0.3 s | 0 | 0 / 0 |
| QF_BV | 500 | 1.013 | 40, 0.977 | 6.6 s / 6.6 s | 0 | 0 / 0 |
| QF_IDL | 500 | 1.000 | 83, 0.964 | 12.4 s / 12.7 s | 0 | 0 / 0 |
| QF_LIA | 500 | 1.032 | 74, 0.981 | 9.3 s / 9.3 s | 0 | 0 / 0 |
| QF_LRA | 500 | 1.003 | 42, 1.025 | 7.5 s / 7.4 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.976 | 62, 0.997 | 8.5 s / 8.4 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 0.961 | 88, 0.834 | 11.8 s / 13.9 s | 0 | 0 / 0 |
| QF_UFLIA | 502 | 0.993 | 41, 0.896 | 8.7 s / 9.1 s | 0 | 2 / 2 |
| QF_UFLRA | 500 | 0.984 | 2, 1.041 | 2.0 s / 2.1 s | 0 | 0 / 0 |
| **all nine** | 4254 | 0.997 | 432, 0.944 | 67.0 s / 69.7 s | 0 | 2 / 2 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t14) | 4251 | 3 | 0 | 4254 | 29.4 | 0.94 | 14.8 |
| arena (a2t14) | 4250 | 4 | 0 | 4254 | 208.3 | 7.88 | 125.5 |
| arena2 (t15) | 4252 | 0 | 2 | 4254 | 67.0 | 3.29 | 45.3 |
| arena2 (t14) | 4252 | 0 | 2 | 4254 | 69.7 | 3.29 | 47.1 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t14:

| logic | arena2 (t14) / simplify | arena2 (t15) / simplify | arena2 (t15) / arena (rw) |
|---|---:|---:|---:|
| QF_AUFLIA | 1.08 (1.016) | 1.08 (1.016) | 0.90 |
| QF_BV | 1.37 (0.777) | 1.39 (0.777) | 0.67 |
| QF_IDL | 2.69 (0.850) | 2.69 (0.850) | 0.35 |
| QF_LIA | 2.47 (1.011) | 2.54 (1.011) | 0.50 |
| QF_LRA | 2.52 (0.934) | 2.52 (0.934) | 0.44 |
| QF_RDL | 2.50 (0.695) | 2.44 (0.695) | 0.26 |
| QF_UFIDL | 2.81 (0.740) | 2.70 (0.740) | 0.38 |
| QF_UFLIA | 1.50 (0.922) | 1.49 (0.922) | 0.40 |
| QF_UFLRA | 1.92 (0.866) | 1.89 (0.866) | 0.50 |
| **all nine** | 1.97 (0.872) | 1.96 (0.872) | 0.48 |

Findings:
1. **Bouvier files run at 0.78x (QF_IDL, 29 files) and 0.80x (QF_UFIDL, 141
   files).** QF_UFIDL files over 50 ms run at 0.83x, and QF_UFLIA files over
   50 ms at 0.90x. Outputs are identical on all 4,252 files that both binaries
   completed.
2. **Controls and logics without binary Int `distinct` stay within noise:**
   QF_BV 0.98x, QF_LRA 1.03x and QF_RDL 1.00x over 50 ms.
3. **Summed arena2 time** over the nine logics falls from 69.7 s to 67.0 s.

Full tables: [a2t15.md](arena_theory_compare/a2t15.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t15.jsonl` (t15) and `a2t15ref.jsonl` (t14).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t15 rw simplify time](arena_theory_compare/a2t15_simplify_vs_arena2_categories_time.png) | ![a2t15 rw simplify nodes](arena_theory_compare/a2t15_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t15 rw time](arena_theory_compare/a2t15_arena_vs_arena2_categories_time.png) | ![a2t15 rw nodes](arena_theory_compare/a2t15_arena_vs_arena2_categories_nodes.png) |

### a2t16 (2026-12-26): skip root `distinct` atoms the no-expand guard would revert (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t16.exe`, SHA-256
`45175B38B79E2FEFE69CF03B9C2D5BBAD0674DC0A3CD702F5F4E842348295F20`.
This is measurement round k=12, a focused round.
- **Scope:** QF_UFDT, QF_IDL, QF_UFIDL, QF_DT, QF_UF, QF_LIA and QF_UFLIA, with
  QF_LRA as a control (3,679 files).
- **A/B:** t16 against t15, run concurrently with `--jobs 9` each (about 1.7 cores
  busy beforehand), 2 s; 7,358 runs.
- **Baseline:** the `simplify` and `arena` rows were measured in a2t14. All tables
  cover only the selected logics.

**Profile.** The QF_UFDT gap (3.35x against simplify in a2t14) is entirely Bouvier
vlsat files.
- They assert 25-43K root-level binary `distinct` atoms. After a2t15, the
  `distinct` reduction itself cost about 1.1 us per call.
- Behind that sits a larger waste. Every such root is rewritten to
  `(not (= y x))`, which is one node larger, and the no-expand guard
  (`arena_no_expand`, `choose_non_expanding`) then keeps the original.
  `arena-simplify.kept-originals` equals the number of `distinct` roots
  (`vlsat3_k71`: 42,553).
- So the rewrite and the guard's per-formula node counting were pure overhead.
- A new setup split (`arena2-simplify.setup.{alloc,roots,import}-ms`) shows
  that the batch import of the roots costs 10-19% of arena2's time in every
  logic. It is a candidate for a later round.

**Change.**
1. **`arena_rewriter::expanding_root`** recognizes a root binary `distinct`
   whose arena2 rewrite is the single final step `(not (= y x))`: two different
   uninterpreted applications of a non-Bool sort accepted by `final_difference`
   (uninterpreted, datatype, or Int/Real under the a2t15 option gate). It is
   off with legacy rule sources, certified producers, lookahead or proofs.
2. **`arena2-simplify` skips rewriting such roots when `arena_no_expand` is
   on.** The guard would keep the original in any case, unless the whole goal
   shrinks; then the old path kept `not(=)` and the new one keeps the one node
   smaller `distinct`.
   - Parameter `arena2_skip_expanding_roots` (default true).
   - New statistic `arena2-simplify.skipped-roots`.
3. **`distinct` with one difference** returns it directly instead of building a
   one-literal conjunction through `junction` and its three identity indexes
   (`arena2_distinct_single`). This cuts the reduction's own cost by 10-28%.

All 13 `test-arena2` suites pass. Profiled best of 3, total arena2 time, off to
on:
- `vlsat3_k71` 142.2 to 51.2 ms;
- `vlsat3_e79` 62.3 to 12.4 ms;
- `vlsat3_c30` 91.5 to 24.0 ms;
- `vlsat3_l50` 108.7 to 46.9 ms.

**A/B t16 against t15:**

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_DT | 500 | 0.683 | 77, 0.296 | 3.2 s / 9.5 s | 0 | 0 / 0 |
| QF_IDL | 500 | 0.954 | 80, 0.831 | 11.6 s / 12.6 s | 0 | 0 / 0 |
| QF_LIA | 500 | 1.001 | 68, 0.972 | 8.9 s / 9.0 s | 1 | 0 / 0 |
| QF_LRA | 500 | 0.985 | 43, 1.021 | 7.4 s / 7.4 s | 0 | 0 / 0 |
| QF_UF | 500 | 1.005 | 9, 1.011 | 2.5 s / 2.4 s | 0 | 0 / 0 |
| QF_UFDT | 177 | 0.342 | 55, 0.309 | 2.4 s / 7.1 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 0.823 | 79, 0.521 | 7.5 s / 11.6 s | 0 | 0 / 0 |
| QF_UFLIA | 502 | 0.953 | 43, 1.061 | 9.7 s / 9.7 s | 0 | 2 / 2 |
| **all eight** | 3679 | 0.866 | 454, 0.612 | 53.2 s / 69.3 s | 1 | 2 / 2 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t14) | 3679 | 0 | 0 | 3679 | 25.4 | 0.96 | 16.4 |
| arena (a2t14) | 3675 | 4 | 0 | 3679 | 184.1 | 9.26 | 140.4 |
| arena2 (t16) | 3677 | 2 | 0 | 3679 | 53.2 | 3.41 | 36.9 |
| arena2 (t15) | 3677 | 0 | 2 | 3679 | 69.3 | 3.84 | 58.6 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t14:

| logic | arena2 (t15) / simplify | arena2 (t16) / simplify | arena2 (t16) / arena (rw) |
|---|---:|---:|---:|
| QF_DT | 1.67 (0.815) | 1.14 (0.815) | 0.43 |
| QF_IDL | 2.76 (0.850) | 2.63 (0.850) | 0.35 |
| QF_LIA | 2.43 (1.011) | 2.43 (1.011) | 0.48 |
| QF_LRA | 2.50 (0.934) | 2.46 (0.934) | 0.43 |
| QF_UF | 1.88 (0.995) | 1.89 (0.995) | 0.64 |
| QF_UFDT | 2.96 (0.556) | 1.01 (0.556) | 0.16 |
| QF_UFIDL | 2.80 (0.740) | 2.31 (0.740) | 0.32 |
| QF_UFLIA | 1.53 (0.922) | 1.45 (0.922) | 0.39 |
| **all eight** | 2.20 (0.870) | 1.90 (0.870) | 0.40 |

Findings:
1. **The largest gain so far.** Bouvier files run at 0.30x (QF_DT, 161 files),
   0.34x (QF_UFDT, 174), 0.39x (QF_IDL, 29) and 0.48x (QF_UFIDL, 141).
   - arena2/simplify on QF_UFDT drops from 2.96 to 1.01 within this round, and
     QF_DT from 1.67 to 1.14.
   - Summed arena2 time over the eight logics falls from 69.3 s to 53.2 s.
2. **Outputs are identical except one QF_LIA file** (Dartagnan
   `terminator_01-O0`). Its goal shrinks overall, so the old path kept
   `not (= x y)` and the new one keeps the one node smaller `(distinct x y)`.
   `check-sat` agrees (sat).
3. **The controls stay within noise:** QF_LRA 1.02x and QF_UF 1.01x over 50 ms.
4. **Both binaries time out on 2 QF_UFLIA files.** t15 reported them as crashes
   and t16 as timeouts (the harness classifies a kill near the limit either
   way).

Full tables: [a2t16.md](arena_theory_compare/a2t16.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t16.jsonl` (t16) and `a2t16ref.jsonl` (t15).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t16 rw simplify time](arena_theory_compare/a2t16_simplify_vs_arena2_categories_time.png) | ![a2t16 rw simplify nodes](arena_theory_compare/a2t16_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t16 rw time](arena_theory_compare/a2t16_arena_vs_arena2_categories_time.png) | ![a2t16 rw nodes](arena_theory_compare/a2t16_arena_vs_arena2_categories_nodes.png) |

### a2t17 (2026-12-27): cheaper batch import of query roots (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t17.exe`, SHA-256
`9E2BDAC7B3B3C37BB3469EB806022349E6C9BAE3DFEE6E3E6CC474D0EC48CB13`.
This is measurement round k=13, a focused round.
- **Scope:** QF_UFDT, QF_DT, QF_UFIDL, QF_IDL, QF_LRA, QF_LIA, QF_RDL, QF_UF, QF_S
  and QF_BV (4,429 files). The change affects setup in every logic.
- **A/B:** t17 against t16, run concurrently with `--jobs 9` each (about 1.9 cores
  busy beforehand), 2 s; 8,858 runs.
- **Baseline:** the `simplify` and `arena` rows were measured in a2t14.

**Profile.** a2t16's setup split showed that importing the goal's roots costs
10-19% of arena2's time in every logic. A temporary instrumented build of
`vlsat3_k71` (85K nodes, 42K roots) attributed it as follows:
- `ast_manager::contains` membership check per imported root: 6.2 ms;
- arena node allocation and import: 10.5 ms;
- bridge position walk: 2.1 ms;
- `std::unordered_set<expr*>` insert into `batch_roots`: 3.3 ms;
- `add_root`: 2.3 ms.

**Change.**
1. **Trusted import.** `rewrite_arena_bridge::import_expr` and `import_original`
   take a `trusted` flag that skips the manager's AST-table membership check.
   `begin_batch` sets it for the query roots, which are goal formulas owned by
   the manager. Other callers keep the check.
2. **Root set by expression ID.** `batch_roots` is a `uint_set` keyed by
   `expr::get_id()` instead of a hash set of pointers.
3. **Unjournaled import.** `rewrite_arena::suspend_undo` makes `save()`
   return early. `begin_batch` uses it when undo is not kept and no scope is
   open, since the batch discards the journal anyway (`arena2_unjournaled_import`,
   default true). This contributes about 5% of import time.

All 13 `test-arena2` suites pass. Profiled median of 7, t16 to t17:
- `vlsat3_k71`: import 21.9 to 12.4 ms, setup 23.5 to 13.9 ms, teardown 3.7
  to 2.0 ms;
- `sas2 ... Lasso_4-lexTemplate`: import 5.8 to 4.7 ms; rewrite unchanged.

**A/B t17 against t16:**

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_BV | 500 | 0.979 | 43, 0.914 | 6.2 s / 6.5 s | 0 | 0 / 0 |
| QF_DT | 500 | 0.890 | 6, 0.709 | 2.2 s / 3.0 s | 0 | 0 / 0 |
| QF_IDL | 500 | 0.938 | 66, 0.889 | 11.3 s / 12.3 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.962 | 64, 0.919 | 8.6 s / 9.3 s | 0 | 0 / 0 |
| QF_LRA | 500 | 0.977 | 45, 0.901 | 7.3 s / 7.8 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.957 | 64, 0.907 | 8.6 s / 9.1 s | 0 | 0 / 0 |
| QF_S | 500 | 1.001 | 15, 0.998 | 3.2 s / 3.2 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.966 | 10, 0.884 | 2.3 s / 2.5 s | 0 | 0 / 0 |
| QF_UFDT | 177 | 0.682 | 5, 0.762 | 1.5 s / 2.2 s | 0 | 0 / 0 |
| QF_UFIDL | 500 | 0.973 | 32, 0.873 | 6.5 s / 6.8 s | 0 | 0 / 0 |
| **all ten** | 4429 | 0.947 | 350, 0.900 | 57.7 s / 62.7 s | 0 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t14) | 4426 | 3 | 0 | 4429 | 31.6 | 1.08 | 17.8 |
| arena (a2t14) | 4428 | 1 | 0 | 4429 | 227.5 | 8.72 | 138.8 |
| arena2 (t17) | 4429 | 0 | 0 | 4429 | 57.7 | 3.23 | 35.3 |
| arena2 (t16) | 4429 | 0 | 0 | 4429 | 62.7 | 3.36 | 37.9 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t14:

| logic | arena2 (t16) / simplify | arena2 (t17) / simplify | arena2 (t17) / arena (rw) |
|---|---:|---:|---:|
| QF_BV | 1.36 (0.809) | 1.33 (0.809) | 0.64 |
| QF_DT | 1.11 (0.815) | 0.98 (0.815) | 0.37 |
| QF_IDL | 2.66 (0.850) | 2.49 (0.850) | 0.33 |
| QF_LIA | 2.54 (1.011) | 2.44 (1.011) | 0.48 |
| QF_LRA | 2.53 (0.934) | 2.47 (0.934) | 0.43 |
| QF_RDL | 2.60 (0.695) | 2.49 (0.695) | 0.26 |
| QF_S | 1.01 (1.109) | 1.01 (1.109) | 0.98 |
| QF_UF | 1.91 (0.995) | 1.85 (0.995) | 0.62 |
| QF_UFDT | 0.89 (0.556) | 0.61 (0.556) | 0.10 |
| QF_UFIDL | 2.05 (0.740) | 2.00 (0.740) | 0.28 |
| **all ten** | 1.77 (0.870) | 1.68 (0.870) | 0.43 |

Findings:
1. **Every logic gets faster or stays the same:** 0.947 overall and 0.900 on files
   over 50 ms. Summed arena2 time falls from 62.7 s to 57.7 s. QF_UFDT gains the
   most (0.68), because its root count is the largest relative to rewrite work.
   QF_S is flat (1.00).
2. **Outputs are identical in all 4,429 files.** Both binaries finish every file.
3. **arena2 against simplify over these ten logics falls from 1.77 to 1.68.**
   QF_DT (0.98) and QF_UFDT (0.61) are now faster than simplify. The arithmetic
   logics (IDL, LIA, LRA, RDL: 2.4-2.5) remain the main rw gap.

Full tables: [a2t17.md](arena_theory_compare/a2t17.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t17.jsonl` (t17) and `a2t17ref.jsonl` (t16).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t17 rw simplify time](arena_theory_compare/a2t17_simplify_vs_arena2_categories_time.png) | ![a2t17 rw simplify nodes](arena_theory_compare/a2t17_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t17 rw time](arena_theory_compare/a2t17_arena_vs_arena2_categories_time.png) | ![a2t17 rw nodes](arena_theory_compare/a2t17_arena_vs_arena2_categories_nodes.png) |

### a2t18 (2026-12-27): rebuilt `and`/`or` junctions are final (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t18.exe`, SHA-256
`C6EC09D0DCC164AF66213816751CB5137FD2A8624C816069DD619814AB09B3AA`.
This is measurement round k=14, a focused round. Only `arena2` was rerun. The
`simplify` and `arena` rows are baselines from a2t14, and all tables cover only the
selected logics.

**Profile.** `scripts/arena2_profile.py` on the a2t17 median/excess files of the
arithmetic logics shows `basic.or` as the largest single reduction on the IDL/RDL
scheduling files:
- `tempo-width-5` (QF_RDL): 73,980 `or` calls, 65.6 ms of a 195 ms rewrite;
- `scen08` (QF_IDL): 49,552 calls, 45.1 ms of 180 ms.

About half the calls fail: `tempo-width-5` has 38,165 `or` terms, and 35,815 calls
succeed (`arena.reduce-rewrite`). Arena2 sorts disjunction operands
(`sort_disjunctions`). That builds a new `or`, which the engine reduces again only
to get the same node back.

**Change.** `basic_rewriter::junction` reports when its result is final, and
`reduce` returns `BR_DONE` for it (`arena2_junction_done`, default true). The
result is final when:
- it is a junction rebuilt by `mk_like` (not the `elim_and` form);
- no operand was flattened, so the operands are the node's reduced children
  (cross-theory reductions run before basic and see the same operands);
- no remaining operand has the junction's own operator.

The last condition came from the first build. The engine hands same-operator children
up unreduced as chain links for the parent to flatten. If the parent's `can_flatten`
check then fails, such an operand stays unreduced, and only the revisit had reduced it.
In `iso_brn922` this left five `false` operands under an `or`.

All 13 `test-arena2` suites pass. Profiled median of 5, t17 to t18 (rewrite ms):
- `tempo-width-5` 194.6 to 144.8 (`or` calls 73,980 to 38,165);
- `scen08` 179.5 to 147.1;
- `skdmxa-3x3-16` 105.1 to 100.8;
- `jobshop50-4-25-25-2-4-24` unchanged (207.6 / 205.9; its `or` calls do not drop).

**Runs.**
1. **First build** against t17 on nine logics (QF_IDL, QF_RDL, QF_UFIDL, QF_LRA,
   QF_LIA, QF_UFLIA, QF_UF, QF_BV, QF_AX), run concurrently with `--jobs 9` each
   (about 2.1 cores busy beforehand): 8,508 runs. Six outputs differed by 3-9
   nodes (five QF_UF, one QF_BV), which exposed the chain-link case above. With the
   fix, all six match `arena2_junction_done=false` byte for byte.
2. **Fixed build** on QF_UF, QF_IDL and QF_RDL with `--jobs 18` (about 2.2 cores
   busy beforehand): 1,252 runs, compared against the concurrent t17 run. The total
   worker count matches (18), but the runs were not interleaved.

Total: 9,760 runs.

First build (t18v1) against t17, nine logics:

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_AX | 500 | 1.002 | 0, nan | 0.4 s / 0.4 s | 0 | 0 / 0 |
| QF_BV | 500 | 0.978 | 40, 0.939 | 6.0 s / 6.3 s | 1 | 0 / 0 |
| QF_IDL | 500 | 0.957 | 63, 0.921 | 10.9 s / 11.2 s | 0 | 0 / 0 |
| QF_LIA | 500 | 0.955 | 59, 0.940 | 8.3 s / 8.5 s | 0 | 0 / 0 |
| QF_LRA | 500 | 0.966 | 39, 0.912 | 6.9 s / 7.4 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.973 | 61, 0.965 | 8.6 s / 8.6 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.968 | 8, 0.768 | 2.0 s / 2.2 s | 5 | 0 / 0 |
| QF_UFIDL | 500 | 1.010 | 25, 0.901 | 6.2 s / 6.3 s | 0 | 0 / 0 |
| QF_UFLIA | 502 | 0.969 | 40, 0.939 | 7.4 s / 7.5 s | 0 | 2 / 3 |
| **all nine** | 4254 | 0.975 | 335, 0.930 | 56.6 s / 58.5 s | 6 | 2 / 3 |

Fixed build against t17:

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_IDL | 500 | 0.917 | 63, 0.850 | 10.2 s / 11.2 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.854 | 61, 0.872 | 7.8 s / 8.6 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.967 | 8, 0.795 | 2.0 s / 2.2 s | 0 | 0 / 0 |
| **all three** | 1252 | 0.923 | 132, 0.857 | 20.0 s / 22.1 s | 0 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t14) | 1252 | 0 | 0 | 1252 | 8.5 | 1.50 | 18.9 |
| arena (a2t14) | 1252 | 0 | 0 | 1252 | 83.7 | 13.86 | 160.2 |
| arena2 (t18) | 1252 | 0 | 0 | 1252 | 20.0 | 4.73 | 45.1 |
| arena2 (t18 first build) | 1252 | 0 | 0 | 1252 | 21.5 | 4.56 | 50.5 |
| arena2 (t17) | 1252 | 0 | 0 | 1252 | 22.1 | 4.82 | 53.3 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t14:

| logic | arena2 (t17) / simplify | arena2 (t18) / simplify | arena2 (t18) / arena (rw) |
|---|---:|---:|---:|
| QF_IDL | 2.48 (0.850) | 2.28 (0.850) | 0.30 |
| QF_RDL | 2.47 (0.695) | 2.11 (0.695) | 0.22 |
| QF_UF | 1.80 (0.995) | 1.74 (0.995) | 0.59 |
| **all three** | 2.18 (0.869) | 2.01 (0.869) | 0.37 |

Findings:
1. **The RDL/IDL scheduling families gain most.** QF_RDL runs at 0.854x (summed
   8.6 s to 7.8 s) and QF_IDL at 0.917x. Against simplify, QF_RDL falls from 2.47 to
   2.11 and QF_IDL from 2.48 to 2.28.
2. **The fixed build's outputs are identical** on all 1,252 rerun files and on the
   six files that differed in the first build. The first build's run shows that the
   gain is broad: 0.975 over nine logics (0.930 over 50 ms), with QF_AX flat.
3. **The first build changed output size, not satisfiability.** It left `false`
   operands that the revisit would have dropped. That is why the operator condition
   is checked in `junction` itself, rather than relying on the engine's chain-link
   test.

Full tables: [a2t18.md](arena_theory_compare/a2t18.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t18.jsonl` (fixed t18), `a2t18v1.jsonl` (first
build) and `a2t18ref.jsonl` (t17).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t18 rw simplify time](arena_theory_compare/a2t18_simplify_vs_arena2_categories_time.png) | ![a2t18 rw simplify nodes](arena_theory_compare/a2t18_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t18 rw time](arena_theory_compare/a2t18_arena_vs_arena2_categories_time.png) | ![a2t18 rw nodes](arena_theory_compare/a2t18_arena_vs_arena2_categories_nodes.png) |

### a2t19 (2026-12-27): full round k=15, difference-bound comparisons

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t19.exe`, SHA-256
`AD5DE488A33FDB323595970F5825D1E4C1AF0665C0AC6C3E6FF8B8BDAE650D0C`.
This is measurement round k=15, a full one. It replaces a2t14 as the baseline for
later focused rounds.
- **Scope:** the whole corpus (9,894 files) and all ten configurations.
- **Runs:** 98,940 runs, `--jobs 18` (about 1.8 cores busy beforehand), 2 s, 16.5
  minutes.
- The WSL QF_BV_small part is a2r5 in `SEA_MLIR_COMPARE.md` (33,024 runs).

**Change in this round (a2t19).**
- **Profile:** on `jobshop50-4-25-25-2-4-24` (QF_IDL), arithmetic `>=` takes
  41.9 ms for 39,600 calls. Every call is a difference bound `(>= (- x y) c)`, and
  each one collects monomials into a term list and then renders them.
- **Change:** `arith_rewriter::difference_bound` builds `(op (- x y) c)` over two
  distinct atoms directly, as `x op y + c` (`x op y` for c = 0), with Int strict
  bounds tightened. This is exactly the split form of `comparison()`: the two terms
  have opposite signs, so no sign rule or `special_comparison` applies.
  - It does not apply to equalities, `arith_lhs`, `arith_ineq_lhs`, or Real atoms
    that `elim_to_real` would convert.
  - Parameter `arena2_difference_bound`, default true.
- All 13 `test-arena2` suites pass. Outputs are identical with the option on and
  off on 60 random QF_IDL/RDL/LRA/LIA/UFIDL files. `jobshop50` rewrite time:
  211.5 to 191.7 ms (median of 5).

**Changes since a2t14:**
- a2t15: binary `distinct` over Int/Real atoms is final;
- a2t16: skip root `distinct` atoms that the no-expand guard reverts;
- a2t17: cheaper batch import of query roots;
- a2t18: rebuilt `and`/`or` junctions are final;
- a2t19: difference-bound comparisons.

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9889 | 5 | 0 | 9894 | 77.8 | 0.46 | 12.7 |
| arena | 9868 | 23 | 3 | 9894 | 323.4 | 3.83 | 84.5 |
| arena_se_lin | 9670 | 222 | 2 | 9894 | 927.1 | 9.89 | 270.0 |
| arena_se_lin_la | 9667 | 225 | 2 | 9894 | 934.4 | 9.93 | 274.5 |
| arena2 | 9879 | 7 | 8 | 9894 | 143.0 | 1.91 | 31.9 |
| arena2_se_lin | 9686 | 205 | 3 | 9894 | 793.5 | 7.58 | 220.6 |
| arena2_se_lin_la | 9684 | 207 | 3 | 9894 | 805.4 | 7.76 | 225.6 |
| arena2L | 9873 | 13 | 8 | 9894 | 169.0 | 1.83 | 42.9 |
| arena2L_se_lin | 9564 | 326 | 4 | 9894 | 823.0 | 7.91 | 239.8 |
| arena2L_se_lin_la | 9560 | 330 | 4 | 9894 | 808.9 | 7.83 | 236.6 |

Timeouts in a2t14 (now): arena2 15 (7), `arena2_se_lin` 220 (205), `arena2_se_lin_la`
221 (207), `arena_se_lin` 239 (222), `arena2L` 16 (13), `arena2L_se_lin` 334 (326).

Rewriting time ratio by logic (geometric mean; a2t14 / a2t19, with the a2t19 nodes
ratio in parentheses):

| logic | arena2 / simplify | arena2 / arena (rw) |
|---|---:|---:|
| QF_ABV | 1.79 / 1.82 (1.076) | 0.76 / 0.70 |
| QF_ALIA | 1.71 / 1.70 (0.987) | 0.69 / 0.68 |
| QF_ANIA | 1.53 / 1.41 (1.000) | 0.78 / 0.74 |
| QF_AUFBV | 1.74 / 1.54 (0.843) | 0.92 / 0.82 |
| QF_AUFLIA | 1.12 / 1.08 (1.016) | 0.94 / 0.96 |
| QF_AUFNIA | 3.83 / 2.79 (1.000) | 0.73 / 0.58 |
| QF_AX | 1.24 / 1.23 (1.000) | 0.93 / 0.93 |
| QF_BV | 1.62 / 1.45 (0.809) | 0.78 / 0.72 |
| QF_DT | 1.89 / 1.22 (0.815) | 0.72 / 0.46 |
| QF_IDL | 3.73 / 3.17 (0.850) | 0.49 / 0.40 |
| QF_LIA | 2.84 / 2.82 (1.011) | 0.56 / 0.55 |
| QF_LIRA | 5.52 / 5.49 (0.998) | 0.67 / 0.72 |
| QF_LRA | 3.19 / 3.03 (0.934) | 0.56 / 0.52 |
| QF_NIA | 1.71 / 1.62 (0.900) | 0.75 / 0.72 |
| QF_NIRA | 3.28 / 3.61 (0.996) | 0.66 / 0.74 |
| QF_NRA | 1.80 / 1.84 (0.854) | 0.76 / 0.71 |
| QF_RDL | 3.05 / 2.71 (0.695) | 0.32 / 0.30 |
| QF_S | 1.00 / 1.00 (1.109) | 0.97 / 0.97 |
| QF_SLIA | 1.08 / 1.09 (1.224) | 0.94 / 0.93 |
| QF_UF | 2.19 / 2.06 (0.995) | 0.74 / 0.72 |
| QF_UFBV | 2.75 / 2.62 (0.840) | 0.71 / 0.67 |
| QF_UFDT | 3.35 / 0.73 (0.556) | 0.52 / 0.12 |
| QF_UFIDL | 3.69 / 2.57 (0.740) | 0.52 / 0.35 |
| QF_UFLIA | 1.75 / 1.51 (0.922) | 0.47 / 0.42 |
| QF_UFLRA | 2.25 / 1.91 (0.866) | 0.60 / 0.52 |
| QF_UFNIA | 1.91 / 1.80 (0.954) | 0.76 / 0.75 |
| **all** | 1.97 / 1.75 (0.918) | 0.69 / 0.61 |

Pipelines and the legacy rule source (all logics; time ratio a2t14 / a2t19, a2t19
nodes ratio, and the number of files where the first configuration is more than
2x slower / faster, among files over 50 ms):

| pair | time | nodes | >2x slower / faster, files >50 ms (a2t14) | same (a2t19) |
|---|---:|---:|---|---|
| arena2_se_lin / arena_se_lin | 0.83 / 0.82 | 1.000 | 49 / 200 | 22 / 162 |
| arena2_se_lin_la / arena_se_lin_la | 0.81 / 0.82 | 1.000 | 37 / 239 | 16 / 156 |
| arena2L / arena2 | 0.99 / 1.07 | 1.003 | 220 / 158 | 344 / 100 |
| arena2L_se_lin / arena2_se_lin | 1.08 / 1.08 | 1.023 | 400 / 226 | 347 / 150 |
| arena2L_se_lin_la / arena2_se_lin_la | 1.07 / 1.05 | 1.033 | 337 / 227 | 321 / 189 |

Findings:
1. **arena2 rw against simplify fell from 1.97 to 1.75, and against arena1 from
   0.69 to 0.61.** arena2's summed rw time fell from 185.2 s to 143.0 s, and its
   p90 from 49.2 to 31.9 ms. The largest gains:
   - QF_UFDT 3.35 to 0.73, now faster than simplify; QF_DT 1.89 to 1.22 (a2t15-a2t17);
   - QF_UFIDL 3.69 to 2.57, QF_IDL 3.73 to 3.17, QF_RDL 3.05 to 2.71 (a2t15, a2t18,
     a2t19);
   - QF_UFLRA 2.25 to 1.91, QF_UFLIA 1.75 to 1.51, QF_LRA 3.19 to 3.03.
   - Logics with no targeted change stay level: QF_AX 1.23, QF_S 1.00, QF_SLIA 1.09,
     QF_LIA 2.82, QF_ABV 1.82.
   - simplify's own total fell 6% (82.8 s to 77.8 s): the load was slightly lighter
     again.
2. **The pipelines stay at 0.82x of arena1, with fewer timeouts.** `arena2_se_lin`
   times out on 205 files (arena1: 222). More than 2x faster / slower among files
   over 50 ms: 162/22 and 156/16, against 200/49 and 239/37 in a2t14. Fewer files
   fall into either tail.
3. **arena2 "crashes" rose from 3 to 8.** All are certora QF_UFNIA files with exit
   code 101: Z3's memory-out at the harness limit of 1,024 MB.
   - Five of them timed out in a2t14 and now reach the memory limit within 2 s.
   - The other three already exceeded it in a2t14, as arena1 still does.
   - The rewriter does not crash.
4. **Outputs:** arena2 output sizes differ from a2t14 on 20 files, all smaller.
   - QF_ANIA: 18 files, GrandProduct, 1 node each;
   - QF_LIA: 1 (`terminator_01-O0`);
   - QF_UFNIA: 1.
   - All of them match t18 and come from a2t16's root `distinct` change; t19 on
     and off agree on them.
5. **The legacy rule source fell further behind:** `arena2L` rw is 1.07x arena2
   (0.99 in a2t14), because the a2t15-a2t19 changes apply only to the arena2 rules.
6. **Remaining largest gaps:**
   - QF_LIRA 5.49 (7 files), QF_NIRA 3.61 (3 files), QF_AUFNIA 2.79 (15 files);
   - QF_IDL 3.17, QF_LRA 3.03, QF_LIA 2.82, QF_RDL 2.71, QF_UFBV 2.62 and QF_UFIDL
     2.57.

Full tables: [a2t19.md](arena_theory_compare/a2t19.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t19.jsonl`.

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t19 rw simplify time](arena_theory_compare/a2t19_simplify_vs_arena2_categories_time.png) | ![a2t19 rw simplify nodes](arena_theory_compare/a2t19_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t19 rw time](arena_theory_compare/a2t19_arena_vs_arena2_categories_time.png) | ![a2t19 rw nodes](arena_theory_compare/a2t19_arena_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t19 se_lin time](arena_theory_compare/a2t19_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t19 se_lin nodes](arena_theory_compare/a2t19_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t19 se_lin_la time](arena_theory_compare/a2t19_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t19 se_lin_la nodes](arena_theory_compare/a2t19_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
| rw: arena2 vs arena2L | ![a2t19 legacy time](arena_theory_compare/a2t19_arena2_vs_arena2L_categories_time.png) | ![a2t19 legacy nodes](arena_theory_compare/a2t19_arena2_vs_arena2L_categories_nodes.png) |

### a2t20 (2026-12-27): reduce `and`/`or` before building them (ARENA2_PLAN.md 16)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t20.exe`, SHA-256
`E34EF03116F63DB181B505917A1BE9BCFD9C2A35B44C4295B22950D41F1E6A47`.
This is measurement round k=16, a focused round. Only `arena2` was rerun. The
`simplify` and `arena` rows are baselines from a2t19, and all tables cover only the
selected logics.

**Profile.** After a2t18/a2t19, the engine's rebuild phase is 35-48 ms of a
150-210 ms rewrite on the IDL/RDL scheduling files. A temporary instrumented build
(since reverted) split `rewrite_arena::mk_app` on `tempo-width-5`:
- 134,956 calls create 93,502 new nodes;
- `ast_manager::mk_app` takes 23 ms and arena import/allocation 20 ms;
- argument checks take 4 ms.

The arena holds 154,612 nodes against 61,110 normalization frames. The difference
from `rewriter_tpl`: it reduces `(f, args)` before building anything and builds
`f(args)` only when no rule applies. Arena2 builds `f(new args)` first and then
reduces it. So every junction that is re-sorted or simplified leaves an
intermediate node behind.

**Change.** A new `rewriter_plugin::reduce_args(decl, args, result)`, default
`BR_FAILED`, reduces an application over argument nodes without building it.
- The basic plugin implements it for `and`/`or` with the existing `junction`.
- `normalize` flattens the new arguments exactly as `finish_application` does and
  calls it. It builds the node only when no argument changed or no rule applied.
- A result equal to `decl(args)` counts as unchanged. `BR_DONE` finishes and
  `BR_REWRITE_FULL` schedules a revisit. When a revisit is refused, the old path
  is restored after rolling back.
- It is off with proofs, lookahead, certified producers, an external application
  reducer and for chain links (`arena2_reduce_args`, default true).
- Cross-theory reduction never applies to `and`/`or`: its only general rule needs
  a non-Bool `ite` operand.
- The argument collection lives in a separate non-inlined member function, so
  `normalize()`'s loop is unchanged when the rule does not apply.

All 13 `test-arena2` suites pass. Outputs are identical with the option on and off
on 48 random files (QF_IDL, QF_RDL, QF_UF, QF_LIA, QF_BV, QF_UFDT), and identical
on all 1,252 rerun files.

Plain timing, median of 9, t19 / t20 / t20 with the option off, in ms:
- `tempo-width-5`: 147.7 / 108.4 / 151.0 (allocations 154,612 to 118,797, rebuild
  36.5 to 8.8 ms);
- `scen08`: 147.1 / 121.5 / 149.3;
- `normalized-j3025_7` (QF_LIA, no junction rewrites): 114.2 / 112.4 / 113.8;
- `80_80_27_17` (QF_LIA): 71.7 / 69.2 / 69.9.

**Stale first pin.** The first pinned t20 still contained the instrumented
`rewrite_arena::mk_app`. The source had been restored from a backup that kept its
old timestamp, so ninja did not recompile it.
- Its concurrent A/B against t19 (nine logics, `--jobs 9` each, about 2.3 cores
  busy beforehand, 8,508 runs) measured 1.037: the timers' cost, not the change.
- That data is kept as `a2t20stale.jsonl`, and its outputs were identical.
- The binary was rebuilt after touching the file, checked for the instrumentation,
  and pinned again.
- Within the budget, the rebuilt t20 then ran on QF_RDL, QF_IDL and QF_UF with
  `--jobs 18` (about 1.7 cores busy beforehand): 1,252 runs. It is compared
  against the concurrent t19 run (`a2t20ref.jsonl`): both used 18 workers in
  total, but the runs were not interleaved.

Total: 9,760 runs.

| logic | files | time new/old (geomean) | files >50 ms: n, geomean | summed time new / old | outputs differing | non-ok new / old |
|---|---:|---:|---|---|---:|---|
| QF_IDL | 500 | 0.957 | 55, 0.911 | 9.7 s / 10.4 s | 0 | 0 / 0 |
| QF_RDL | 252 | 0.885 | 58, 0.933 | 7.1 s / 7.5 s | 0 | 0 / 0 |
| QF_UF | 500 | 0.955 | 6, 0.992 | 1.9 s / 2.0 s | 0 | 0 / 0 |
| **all three** | 1252 | 0.941 | 119, 0.926 | 18.7 s / 19.9 s | 0 | 0 / 0 |

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify (a2t19) | 1252 | 0 | 0 | 1252 | 7.1 | 1.28 | 14.8 |
| arena (a2t19) | 1252 | 0 | 0 | 1252 | 73.1 | 12.47 | 141.6 |
| arena2 (t20) | 1252 | 0 | 0 | 1252 | 18.7 | 4.35 | 44.0 |
| arena2 (t20, stale build) | 1252 | 0 | 0 | 1252 | 21.1 | 4.52 | 45.0 |
| arena2 (t19) | 1252 | 0 | 0 | 1252 | 19.9 | 4.59 | 47.4 |

Rewriting time ratio against `simplify` by logic (geometric mean; nodes ratio in
parentheses). The simplify and arena rows are from a2t19:

| logic | arena2 (t19) / simplify | arena2 (t20) / simplify | arena2 (t20) / arena (rw) |
|---|---:|---:|---:|
| QF_IDL | 2.66 (0.850) | 2.55 (0.850) | 0.33 |
| QF_RDL | 2.66 (0.695) | 2.36 (0.695) | 0.26 |
| QF_UF | 1.79 (0.995) | 1.71 (0.995) | 0.60 |
| **all three** | 2.27 (0.869) | 2.14 (0.869) | 0.40 |

Findings:
1. **QF_RDL runs at 0.885x and QF_IDL at 0.957x, with identical outputs.**
   Against simplify, QF_RDL falls from 2.66 to 2.36 and QF_IDL from 2.66 to 2.55.
   QF_UF is 0.955x.
2. **Files without junction rewrites are unaffected** (QF_LIA `j3025_7`,
   `80_80_27_17`), once the instrumented object was rebuilt.
3. **The same pattern applies to other operators.** Comparisons over rewritten
   differences and arithmetic sums still build `f(new args)` first. `comparison()`
   already takes `(kind, lhs, rhs)`, so `reduce_args` can extend to it.

Full tables: [a2t20.md](arena_theory_compare/a2t20.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t20.jsonl` (t20), `a2t20ref.jsonl` (t19) and
`a2t20stale.jsonl` (stale first pin).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t20 rw simplify time](arena_theory_compare/a2t20_simplify_vs_arena2_categories_time.png) | ![a2t20 rw simplify nodes](arena_theory_compare/a2t20_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t20 rw time](arena_theory_compare/a2t20_arena_vs_arena2_categories_time.png) | ![a2t20 rw nodes](arena_theory_compare/a2t20_arena_vs_arena2_categories_nodes.png) |

### a2t21 (2026-12-27): reduce arithmetic comparisons before building them (neutral, kept off)

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t21.exe`, SHA-256 prefix `AC3AB185`,
measured with the new option on. This is measurement round k=17, a focused round.
Only `arena2` was rerun, against t20 (`a2t21ref.jsonl`) on the same host, with two
concurrent `--jobs 9` runs. The `simplify`/`arena` rows are baselines from a2t19.

**Change.** The arith plugin implements `rewriter_plugin::reduce_args` for binary
`<=`, `>=`, `<`, `>` with the existing `comparison` reducer, so the engine reduces
a comparison over its new arguments without first building it
(`arena2_reduce_args_arith`). It is off with factoring, `pull_cheap_ite`, proofs
and the other a2t20 exclusions.

**Result.** It does not pay off:

| logic | files | t21/t20 rewrite time (geo. mean) |
|---|---:|---:|
| QF_IDL | 500 | 0.976 |
| QF_LIA | 500 | 1.053 |
| QF_LRA | 500 | 1.106 |
| QF_RDL | 252 | 1.004 |
| all | 1,752 | 1.038 |

- All 1,752 pairs are `ok`, with identical output node counts. Out of 79 random
  arithmetic files (IDL/RDL/LRA/LIA/UFLIA/UFIDL/NIA/NRA/LIRA/AUFLIA), on/off
  outputs are byte-identical.
- The LRA excess is contention noise. Plain medians of 9 runs on the six LRA files
  with the worst ratio (up to 2.19x) put t21 within +-5% of t20; for example,
  `ecoliMILPglycerolYices3-50000` is 26.6 vs 27.4 ms.
- Why it is neutral: the rule fires only when a comparison's children changed. In
  the corpus, comparison children are mostly already normal or deferred `-` terms
  (a2t11 `defer_linear`), so an unchanged comparison never reaches the new path.
  Allocations are identical on `tempo-width-5`, `scen08`, `jobshop50` and
  `skdmxa`; on `normalized-j3025_7` they drop 147,731 to 147,350 (-0.3%).
- Kept as an opt-in experiment (`:arena2_reduce_args_arith true`), default off. Unlike
  `and`/`or` (a2t20), comparisons rarely leave intermediates behind, so the
  remaining arithmetic gap is not in the build-then-reduce order.

Runs: 3,504 (1,752 per binary).
Status, pair and scatter tables (t21 with the option on; the simplify/arena rows are
baselines from a2t19 and cover only these four logics): [a2t21.md](arena_theory_compare/a2t21.md).

### a2t22 (2026-12-27): revisit reads are not extra uses; rendered sums/products are final

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t22.exe`, SHA-256
`ED78700A5B1A7008FC7323DBAB4BE6DF316E42F731BB1E4A2A5544ABA2171AF7`.
This is measurement round k=18, a focused round, run after a load check (13-18% host CPU).
- Only `arena2` was rerun, as a concurrent A/B against t20 (`a2t22ref.jsonl`), each run
  with `--jobs 9`.
- Logics: QF_LRA, QF_LIA, QF_NIA, QF_NRA, QF_IDL, QF_RDL and QF_UFLIA, plus QF_BV and
  QF_UF as controls.
- The `simplify`/`arena` rows are the baseline from a2t19. All tables cover only these
  logics.
- Runs: 8,542 (4,271 per binary).

**Profile.** LassoRanker (QF_LRA) is the widest gap to simplify, at 5.7x in a2t19. On
`p-46.t2.c_Iteration2_Lasso_6`, 77 of the 125 ms rewrite are reductions:
- 25,936 `+` reductions (38 ms) and 14,812 `=` reductions;
- 17,576 revisits.

`sum()` and `product()` always returned `BR_REWRITE_FULL`, so every rebuilt sum or
product was reduced twice.

**Finding: a sharing-accounting bug.** It dates back to the first pinned arena2 binary
(t2). Making sums final changed some outputs, and tracing them exposed it:
- A revisit candidate reread its children through the engine's `completed()` path.
  That path marked an already-produced result as **shared**, as if a second parent
  used it.
- A shared product cannot be flattened. So `(>= (+ (* 4 x) (* -5 y) (* z 0)) 0)`
  normalized to `(>= (+ (* 4 x) (* (- 5) y)) 0)`. `comparison` collected `(* -5 y)` as
  an opaque atom with coefficient +1, so the sign split could not apply.
- The intended normal form, which arena2 produces when the sum's terms do not shrink,
  is `(>= (* 4 x) (* 5 y))`.
- So the result depended on the rewrite path: outputs changed on a second pass, and
  identical atoms could stay distinct in one goal.
- `finish()` already ignores candidate frames for this accounting; `completed()` did
  not.

**Changes.**
- `arena2_revisit_reads` (engine, default true): a revisit candidate rereading a
  produced result is not another use.
- `arena2_sum_done` (arith, default true): a sum or product that `render()` builds over
  collected terms, with no hoisting, distribution or new power, returns `BR_DONE`, as
  SUB/UMINUS already did.

**Validation.**
- The 13 `test-arena2` suites pass.
- Toggling each option on 137 random files (14 logics) changed 6 and 2 outputs. Z3
  proved all of them equivalent to the previous output (`unsat` on the negated
  equality). One huge certora file produced no goal in time, so it was not checked.

**Result.**

| logic | files | t22/t20 time | files >50 ms: ratio (n) | changed outputs | node ratio of changed | arena2/simplify t20 -> t22 |
|---|---:|---:|---:|---:|---:|---|
| QF_BV | 500 | 0.982 | 0.947 (35) | 18 | 1.002 | 1.315 -> 1.290 |
| QF_IDL | 500 | 0.963 | 0.980 (60) | 9 | 1.000 | 3.250 -> 3.130 |
| QF_LIA | 500 | 0.975 | 0.992 (59) | 33 | 0.987 | 3.608 -> 3.519 |
| QF_LRA | 500 | 0.966 | 0.890 (39) | 43 | 0.969 | 3.306 -> 3.195 |
| QF_NIA | 500 | 0.994 | 0.957 (9) | 110 | 0.951 | 2.647 -> 2.631 |
| QF_NRA | 517 | 0.959 | 0.914 (32) | 1 | 0.965 | 2.577 -> 2.470 |
| QF_RDL | 252 | 0.965 | 0.997 (57) | 0 | - | 2.925 -> 2.824 |
| QF_UF | 500 | 1.016 | 0.989 (5) | 0 | - | 3.328 -> 3.381 |
| QF_UFLIA | 500 | 0.972 | 1.043 (36) | 0 | - | 3.326 -> 3.234 |
| all | 4,269 | 0.977 | | 214 | | |

The last column uses the A/B pair's own simplify ratios, computed over files where all
three runs are `ok`. These differ from the plot tables, which compare each binary against
the a2t19 simplify rows over all `ok` pairs.

- **Speed:** both binaries had the same 2 crashes: exit 101 memouts at 1024 MB on two
  certora QF_UFLIA files. LassoRanker plain medians: `p-46` 126.0 -> 101.0 ms and
  `Canberra` 135.4 -> 106.3 ms, about 0.8x, nearly all from `arena2_sum_done`.
- **Output size:** changed outputs are smaller (NIA -4.9%, LRA -3.1%). Another 24
  changed files (8 QF_BV, 16 arithmetic) were proved equivalent between t22 and t20.
- **Remaining gap:** a separate DAG-aware choice remains. A product reused by another
  root, such as `(* -5 y)` in two assertions, stays opaque to `collect`. So one goal
  can still hold both `(>= (* 4 x) (* 5 y))` and `(>= (+ (* 4 x) (* (- 5) y)) 0)`.
  Simplify, which is not DAG-aware, splits both. Candidate next step: always split
  coefficient monomials `(* c t)` in `collect`, since that duplicates nothing.

Status, pair and scatter tables: [a2t22.md](arena_theory_compare/a2t22.md).

### a2t23 (2026-12-27): shared coefficient products are read as monomials

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t23.exe`, SHA-256
`0B44908AC418491CF23051F2AFF5D9E00DEDA914F2CDF134711B68FFBCD9E0DD`.
This is measurement round k=19, a focused round, run after a load check (11-19% host CPU).
- Only `arena2` was rerun, as a concurrent A/B against t22 (`a2t23ref.jsonl`), each run
  with `--jobs 9`.
- Logics: QF_LRA, QF_LIA, QF_NIA, QF_NRA, QF_UFLRA and QF_UFLIA, plus QF_IDL and QF_BV
  as controls.
- The `simplify`/`arena` rows are the baseline from a2t19. All tables cover only these
  logics.
- Runs: 8,038 (4,019 per binary).

**Change.** `arena2_coefficient_monomials` (arith, default true). `collect` and
`product` split a binary `(* c t)` with numeral `c` into coefficient `c` of `t`, even
when the product is DAG-shared (`can_flatten` false).
- This duplicates nothing.
- Before, a reused coefficient product, typically `(* -1 x)`/`(* c x)` built once and
  read by many sums, stayed an opaque atom. Its sums could then neither merge like terms
  nor split by sign.
- Larger shared products and shared sums keep DAG-aware treatment. So a sum literally
  reused by another root still stays opaque, e.g. `(>= (+ (* 4 x) (* (- 5) y)) 0)` when
  that exact sum is also produced elsewhere.

**Validation.**
- The 13 `test-arena2` suites pass.
- On 137 random files (14 logics), 16 outputs changed, mostly much smaller: for example
  `15-20.slack` 8,247 -> 4,852 printed chars and `password_ground` 290K -> 245K.
- Z3 proved all 16 equivalent to the previous output. The large Gulwani NRA goal needed
  a 300 s limit. The equivalence query now includes the file's `set-logic`, so a Real
  `define-fun` with an integer literal parses.

**Result.**

| logic | files | t23/t22 time | files >50 ms: ratio (n) | changed outputs | node ratio of changed | arena2/simplify nodes t22 -> t23 |
|---|---:|---:|---:|---:|---:|---|
| QF_BV | 500 | 0.983 | 0.999 (36) | 0 | - | 0.777 -> 0.777 |
| QF_IDL | 500 | 1.044 | 0.969 (57) | 0 | - | 0.850 -> 0.850 |
| QF_LIA | 500 | 1.012 | 1.024 (61) | 172 | 0.887 | 1.010 -> 0.969 |
| QF_LRA | 500 | 1.015 | 1.040 (41) | 113 | 0.867 | 0.931 -> 0.901 |
| QF_NIA | 500 | 0.971 | 0.957 (7) | 146 | 0.943 | 0.890 -> 0.875 |
| QF_NRA | 517 | 0.987 | 1.075 (29) | 173 | 0.924 | 0.854 -> 0.831 |
| QF_UFLIA | 502 | 0.999 | 1.024 (37) | 49 | 1.000 | 0.922 -> 0.922 |
| QF_UFLRA | 500 | 1.035 | - (0) | 139 | 0.999 | 0.866 -> 0.866 |
| all | 4,017 | 1.005 | | 792 | | 0.885 -> 0.872 |

- **Speed is neutral** (1.005). QF_IDL's 1.044 is noise: no IDL output changed.
- **Output size:** arena2 output for QF_LIA was larger than simplify's in a2t22 (1.010)
  and is now smaller (0.969). QF_LRA goes from 0.931 to 0.901 and QF_NRA from 0.854 to
  0.831.
- Both binaries timed out on the same two files.
- **Rewrite time against simplify** (plot tables) is unchanged on aggregate, 1.80 ->
  1.82, within noise. The rewrite-time gap is still the scheduling/reduction cost, not
  output quality.

Status, pair and scatter tables: [a2t23.md](arena_theory_compare/a2t23.md).

### a2t24 (2026-12-27): full round k=20, no new change

Binary `C:\smtlib-benchmarks\tools\z3-arena2-t24.exe`, SHA-256
`0B44908AC418491CF23051F2AFF5D9E00DEDA914F2CDF134711B68FFBCD9E0DD`. It is byte-identical
to t23.
This is measurement round k=20, a full one. It replaces a2t19 as the baseline for later
focused rounds.
- **Scope:** the whole corpus (9,894 files) and all ten configurations. The run used the
  harness's default config list, which also includes `arena2_base`/`arena2_variant`;
  see the noise floor below.
- **Runs:** 118,728 runs, `--jobs 18` (about 11% host CPU beforehand), 2 s, 23.2
  minutes. The ten standard configurations are 98,940 of these.
- The WSL QF_BV_small part is a2r6 in `SEA_MLIR_COMPARE.md` (33,024 runs).
- **No new change** in this round: measuring the a2t20-a2t23 changes together without
  mixing in another one keeps the new baseline clean.

**Changes since a2t19:**
- a2t20: `and`/`or` reduced over their new arguments before building;
- a2t21: the same for comparisons, neutral and off by default;
- a2t22: revisit rereads are no longer extra uses, and rendered sums/products are
  final;
- a2t23: shared coefficient products are read as monomials.

**Load.** The host was busier than in a2t19:
- simplify's summed time rose 13% (77.8 to 88.2 s);
- arena1 timeouts rose from 23 to 31, and `arena_se_lin` timeouts from 222 to 242.

Ratios against simplify absorb most of this. Timeout counts and absolute times do not.

**Same-binary noise floor.** Without `--variant`, the `arena2_base` and
`arena2_variant` rows rerun t24's `arena2` twice under the same load. Over 9,875 files
their geometric-mean ratio is 0.976. So differences under about 3% in a focused A/B are
noise. These rows are kept separately in `a2t24_ab.jsonl`.

| config | ok | timeout | crash | total | total s (ok runs) | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| simplify | 9890 | 4 | 0 | 9894 | 88.2 | 0.45 | 13.1 |
| arena | 9860 | 31 | 3 | 9894 | 330.9 | 3.86 | 87.6 |
| arena_se_lin | 9650 | 242 | 2 | 9894 | 929.8 | 9.64 | 264.9 |
| arena_se_lin_la | 9650 | 242 | 2 | 9894 | 946.0 | 9.70 | 281.5 |
| arena2 | 9870 | 17 | 7 | 9894 | 144.8 | 1.86 | 33.6 |
| arena2_se_lin | 9658 | 233 | 3 | 9894 | 800.1 | 7.59 | 229.8 |
| arena2_se_lin_la | 9653 | 238 | 3 | 9894 | 804.3 | 7.78 | 231.7 |
| arena2L | 9872 | 14 | 8 | 9894 | 199.4 | 1.96 | 46.8 |
| arena2L_se_lin | 9549 | 341 | 4 | 9894 | 856.0 | 8.21 | 259.3 |
| arena2L_se_lin_la | 9549 | 341 | 4 | 9894 | 855.1 | 8.23 | 261.0 |

Timeouts in a2t19 (now): simplify 5 (4), arena 23 (31), `arena_se_lin` 222 (242),
`arena2` 7 (17), `arena2_se_lin` 205 (233), `arena2_se_lin_la` 207 (238), `arena2L` 13
(14), `arena2L_se_lin` 326 (341).

Rewriting time ratio by logic (geometric mean, from the plot tables; a2t19 / a2t24, with
the a2t24 nodes ratio in parentheses):

| logic | arena2 / simplify | arena2 / arena (rw) |
|---|---:|---:|
| QF_ABV | 1.82 / 1.73 (1.055) | 0.70 / 0.72 |
| QF_ALIA | 1.70 / 1.71 (0.971) | 0.68 / 0.67 |
| QF_ANIA | 1.41 / 1.43 (1.000) | 0.74 / 0.72 |
| QF_AUFBV | 1.54 / 1.44 (0.847) | 0.82 / 0.73 |
| QF_AUFLIA | 1.08 / 1.08 (1.016) | 0.96 / 0.94 |
| QF_AUFNIA | 2.79 / 3.14 (1.000) | 0.58 / 0.72 |
| QF_AX | 1.23 / 1.20 (1.000) | 0.93 / 0.93 |
| QF_BV | 1.45 / 1.55 (0.777) | 0.72 / 0.73 |
| QF_DT | 1.22 / 1.22 (0.815) | 0.46 / 0.47 |
| QF_IDL | 3.17 / 2.96 (0.850) | 0.40 / 0.40 |
| QF_LIA | 2.82 / 2.64 (0.969) | 0.55 / 0.53 |
| QF_LIRA | 5.49 / 3.86 (0.998) | 0.72 / 0.71 |
| QF_LRA | 3.03 / 3.07 (0.901) | 0.52 / 0.50 |
| QF_NIA | 1.62 / 1.61 (0.875) | 0.72 / 0.70 |
| QF_NIRA | 3.61 / 2.84 (0.996) | 0.74 / 0.95 |
| QF_NRA | 1.84 / 1.71 (0.831) | 0.71 / 0.71 |
| QF_RDL | 2.71 / 2.60 (0.695) | 0.30 / 0.30 |
| QF_S | 1.00 / 1.01 (1.109) | 0.97 / 0.97 |
| QF_SLIA | 1.09 / 1.08 (1.224) | 0.93 / 0.90 |
| QF_UF | 2.06 / 1.99 (0.995) | 0.72 / 0.70 |
| QF_UFBV | 2.62 / 2.67 (0.840) | 0.67 / 0.68 |
| QF_UFDT | 0.73 / 1.16 (0.556) | 0.12 / 0.16 |
| QF_UFIDL | 2.57 / 2.44 (0.740) | 0.35 / 0.34 |
| QF_UFLIA | 1.51 / 1.57 (0.922) | 0.42 / 0.44 |
| QF_UFLRA | 1.91 / 1.82 (0.866) | 0.52 / 0.52 |
| QF_UFNIA | 1.80 / 1.97 (0.954) | 0.75 / 0.78 |
| **all** | 1.75 / 1.74 (0.909) | 0.61 / 0.61 |

Pipelines and the legacy rule source (all logics; time ratio a2t19 / a2t24 and the
a2t24 nodes ratio):

| pair | time | nodes |
|---|---:|---:|
| arena2_se_lin / arena_se_lin | 0.82 / 0.82 | 0.989 |
| arena2_se_lin_la / arena_se_lin_la | 0.82 / 0.83 | 0.989 |
| arena2L / arena2 | 1.07 / 1.11 | 1.010 |
| arena2L_se_lin / arena2_se_lin | 1.08 / 1.09 | 1.032 |
| arena2L_se_lin_la / arena2_se_lin_la | 1.05 / 1.08 | 1.043 |

Findings:
1. **The arena2 rw ratio against simplify is level overall, 1.75 to 1.74**, but
   moves where the a2t20-a2t23 changes apply:
   - QF_IDL 3.17 to 2.96, QF_LIA 2.82 to 2.64, QF_RDL 2.71 to 2.60, QF_NRA 1.84 to
     1.71, QF_UFLRA 1.91 to 1.82, QF_UFIDL 2.57 to 2.44, QF_LIRA 5.49 to 3.86 (7
     files);
   - against arena1: 0.61 overall, unchanged.
   - The focused rounds measured 0.89-0.98x on the targeted logics. Against simplify
     that shows up as 4-7%, under heavier load.
2. **The QF_UFDT regression (0.73 to 1.16) is noise.** UFDT files take milliseconds:
   arena2 sums to 4 s over 177 files.
   - simplify's own UFDT times halved between the two runs (0.48x). arena2's UFDT
     geometric mean against a2t19 improved (0.65x).
   - The largest arena2 outliers do not reproduce. `vlsat3_e94` took 5.6 ms in a2t19
     and 200.8 ms in a2t24 in the run, but timed directly t19 takes 12.8 ms and t23
     12.9 ms.
   - Treat QF_BV (1.45 to 1.55), QF_UFNIA (1.80 to 1.97) and QF_AUFNIA (15 files)
     the same way until a focused, same-load A/B confirms them.
3. **arena2 output is smaller:** the nodes ratio against simplify is 0.909 (a2t19:
   0.918).
   - 991 outputs changed: 824 smaller and 167 larger. Of the larger ones, 49 are
     QF_UFNIA, 32 QF_LIA and 28 QF_UFLIA.
   - QF_LIA output is now smaller than simplify's (0.969).
   - a2t22/a2t23 proved sampled changed outputs equivalent. The larger outputs were
     not individually checked. Inspecting a sample of them is a follow-up item.
4. **arena2 timeouts 7 to 17, crashes 8 to 7.**
   - The added timeouts are certora QF_UFNIA/UFLIA and ponylink QF_AUFBV/UFBV files.
     They are near the 2 s limit, and the load was heavier.
   - The crashes are exit 101 memouts at 1,024 MB on certora QF_UFNIA, as in a2t19.
5. **The pipelines stay at 0.82-0.83x of arena1.** Their output is now 1.1% smaller
   (0.989), from the arithmetic changes.
6. **The legacy rule source fell further behind:** `arena2L` rw is 1.11x arena2
   (1.07), because the a2t20-a2t23 changes apply only to the arena2 rules.

Full tables: [a2t24.md](arena_theory_compare/a2t24.md). Raw data:
`C:\smtlib-benchmarks\compare\a2t24.jsonl` (ten configurations) and
`a2t24_ab.jsonl` (the noise-floor pair).

| pair | time | nodes |
|---|---|---|
| rw: simplify vs arena2 | ![a2t24 rw simplify time](arena_theory_compare/a2t24_simplify_vs_arena2_categories_time.png) | ![a2t24 rw simplify nodes](arena_theory_compare/a2t24_simplify_vs_arena2_categories_nodes.png) |
| rw: arena vs arena2 | ![a2t24 rw time](arena_theory_compare/a2t24_arena_vs_arena2_categories_time.png) | ![a2t24 rw nodes](arena_theory_compare/a2t24_arena_vs_arena2_categories_nodes.png) |
| se_lin: arena vs arena2 | ![a2t24 se_lin time](arena_theory_compare/a2t24_arena_se_lin_vs_arena2_se_lin_categories_time.png) | ![a2t24 se_lin nodes](arena_theory_compare/a2t24_arena_se_lin_vs_arena2_se_lin_categories_nodes.png) |
| se_lin_la: arena vs arena2 | ![a2t24 se_lin_la time](arena_theory_compare/a2t24_arena_se_lin_la_vs_arena2_se_lin_la_categories_time.png) | ![a2t24 se_lin_la nodes](arena_theory_compare/a2t24_arena_se_lin_la_vs_arena2_se_lin_la_categories_nodes.png) |
| rw: arena2 vs arena2L | ![a2t24 legacy time](arena_theory_compare/a2t24_arena2_vs_arena2L_categories_time.png) | ![a2t24 legacy nodes](arena_theory_compare/a2t24_arena2_vs_arena2L_categories_nodes.png) |

### a2t25 (2026-12-27): same-sign comparisons move one non-unit term across (arena2_same_sign_split)

Binary `z3-arena2-t25.exe` (SHA256 D915336EBB9AB70BE55B3FBBBF32F1E29526EE76C7108FFB1A915D8038F21AA1).
This was a focused round (k=21), with the baseline taken from a2t24.
- Configs: `arena2` t25 against t24 ref.
- Logics: UFNIA, LIA, UFLIA, NRA, UFLRA, NIA, LRA and BV; 4,029 files each, 8,058 runs.
- Jobs 9+9 at about 10% host load.

Why: a2t24 made 167 outputs larger than a2t19. A recurring cause was the split form of
`comparison()`: when every term has the same sign and the bound is zero, it emitted
`(sum) op 0`. For example, Chua `(<= (* c x) y)` became a larger sum, and UFNIA
`(= (* 32 x) ...)` became `(= (+ ...) 0)`.

Change (`arena2_same_sign_split`, default on): if the right side is empty, the bound is
zero and there are at least two left terms, move the last term with a non-unit
coefficient to the right, with its coefficient negated.

Validation:
- `test-arena2`: 13/13 PASS.
- Changed outputs were proved equivalent against t24:
  - 7 of 8 changed outputs in a 137-file sample. The eighth, a BV
    `stall_bv_formula` diff, was a 20 s timeout artifact; with 120 s the outputs are
    identical.
  - 6 of the 15 outputs that grew larger (QF_LIA dillig/problem_017, four QF_NRA).

| measure | t25 / t24 |
|---|---|
| time, all files (geomean) | 0.987 (noise floor 0.976) |
| time, QF_LRA | 0.941 |
| time, QF_NIA | 0.964 |
| outputs changed | 245: 230 smaller, 15 larger (+1 to +25 nodes) |
| node ratio of changed files | 0.976-1.0 |
| a2t24-grown files back to at most a2t19 size | 61 of 168 |
| nodes vs simplify, QF_LRA | 0.901 to 0.900 (others flat) |
| status pairs | 4,017 ok/ok; the same crash/timeout set |

Plots: [a2t25.md](arena_theory_compare/a2t25.md).

### a2t26 (2026-12-27): bit-vector add/sub chains are collected once (arena2_defer_bv_chain)

Binary `z3-arena2-t26.exe` (SHA256 B3D21645D72BE9568CFEDBC224BF16B7370FB80E814CF8FC23DD0FB2C554C374).
This was a focused round (k=22).
- Configs: `arena2` t26 and the t25 reference, run concurrently at about 10% host load
  with jobs 9+9.
- Logics: QF_BV, QF_ABV, QF_UFBV and QF_AUFBV, with QF_LIA and QF_UF as controls;
  2,581 files, 5,162 runs.
- The `simplify` and `arena` rows are the baseline from a2t24 (a heavier load). The
  tables cover only these six logics.

Why: rewrite time in QF_BV was 1.94x simplify in a2t24. The worst small file,
`sage/app2/bench_1297` (1,968 input nodes), took 73 ms against simplify's 3.7 ms.
`:arena2_profile` attributed 50 of 56 ms to `bvadd`/`bvsub`, in 663 and 246 calls.

The input nests long, single-use chains such as
`(bvsub (bvsub (bvsub (bvadd ...) v3) v3) v72)`. `bvadd` under `bvadd` was already handed
up as a chain link, but `bvsub` is not associative. Each level therefore reduced its
child and then collected the whole rendered sum again, which is quadratic in the chain
length.

Change (`arena2_defer_bv_chain`, default on): this is the bit-vector analogue of a2t13's
`arena2_defer_sub_chain`. A single-use `bvadd`/`bvsub` child of a `bvadd`/`bvsub`
parent is passed up unreduced and not memoized. BV `collect` reads through flattenable
sums and differences, so the parent collects the chain once. The option is off whenever
`arena2_defer_linear` is off (proofs, certified mode, lookahead, factoring, ITE motion)
and under `push_ite_bv`.

`bench_1297` rewrite time dropped from 61.9 to 6.9 ms (harness: 69.4 to 10.2 ms), and
normalization visits from 4,045 to 3,627.

Validation:
- `test-arena2`: 13/13 PASS.
- Six outputs changed. Five were proved equivalent to t25: three Sydr, dwp and
  opStructure_MBA_6. The 1-node sha512 change returned unknown at 120 s.

| config (selected logics) | ok | timeout | crash | total | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|
| simplify (a2t24) | 2578 | 3 | 0 | 2581 | 1.22 | 15.25 |
| arena (a2t24) | 2569 | 12 | 0 | 2581 | 7.20 | 66.44 |
| arena2 t25 | 2578 | 3 | 0 | 2581 | 3.63 | 35.88 |
| arena2 t26 | 2577 | 4 | 0 | 2581 | 3.83 | 37.23 |

The extra t26 timeout is `ponylink-slaveTXlen` (QF_AUFBV), which took 1.97 s on t25.
Timed directly, it takes 1.37 s on both binaries.

| logic | t26/t25 time | files over 50 ms | rw arena2/simplify t25 to t26 | nodes vs simplify |
|---|---:|---|---|---:|
| QF_BV | 0.976 | 44 files, 0.932 | 1.571 to 1.534 | 0.777 |
| QF_UFBV | 0.975 | 40 files, 0.893 | 2.905 to 2.831 | 0.840 |
| QF_AUFBV | 0.984 | 19 files, 0.965 | 1.992 to 1.961 | 0.847 |
| QF_ABV | 0.996 | 10 files, 0.936 | 2.323 to 2.314 | 1.055 |
| QF_LIA (control) | 0.978 | 56 files, 0.992 | 3.450 to 3.375 | 0.969 |
| QF_UF (control) | 1.013 | 5 files, 0.922 | 4.065 to 4.119 | 0.995 |
| all | 0.988 | 174 files, 0.945 | 2.698 to 2.665 | 0.920 |

The rw arena2/simplify column uses the per-file ratio floor of 0.1 ms. The plot file's
pair tables use the a2t24 simplify/arena rows: arena2/arena is 0.61 on QF_BV and 0.63 on
QF_UFBV.

Plots: [a2t26.md](arena_theory_compare/a2t26.md).

### a2t27 (2026-12-27): bit-vector offset sums are unchanged without collect (arena2_bv_offset_sum)

Binary `z3-arena2-t27.exe` (SHA256 80EAE62F8EC322184A8E03AED22E579F20C47E175C30580785E3AADBDECD7FCC).
This was a focused round (k=23).
- Configs: `arena2` t27 and the t26 reference, run concurrently at 10-16% host load
  with jobs 8+8.
- Logics: QF_BV, QF_ABV, QF_UFBV and QF_AUFBV, with QF_LIA and QF_UF as controls;
  2,581 files, 5,162 runs.
- The `simplify` and `arena` rows are the baseline from a2t24. The tables cover only
  these six logics.

Why: uclid `catchconv` files remained about 6x slower than simplify after a2t26. For
`convert-jpg2gif-query-1438`, `:arena2_profile` attributed 101 ms as follows:
- BV `=`: 28 ms over 17,246 calls;
- `bvadd`: 26 ms over 13,699 calls, of which only 825 failed.

The input consists of about 13.8K root equations, mostly `(= x y)` (5,134) and
`(= x (bvadd y c))` (4,677). The BV `sum_changes` precheck treated any numeral summand
as a change. Each `x + c` therefore went through `collect` and `render`, with rational
monomials, only to render the identical node.

Change (`arena2_bv_offset_sum`, default on): `sum_changes` also accepts exactly one
nonzero numeral among the distinct plain summands, respecting `bv_sort_ac` order. Such a
sum renders back to itself in place, so `reduce` now fails cheaply. On query-1438:
- failed `bvadd` reductions rise from 825 to 9,845;
- `bvadd` time drops from 26 to 15-20 ms;
- rewrite time drops from 99-103 to 82-95 ms; query-1167 drops from 64-69 to 55-57 ms.

Rejected experiment: an exact fast path in `normalize_eq` for `x = y + c` over
uninterpreted constants. It reproduced the same orientation, but BV `=` time stayed at
about 25 ms over 8,021 calls on the isolated 4,073-equation subset. The cost is building
the reoriented `(= y (bvadd x -c))`, not the monomial collect. It was removed.

Validation:
- `test-arena2`: 13/13 PASS.
- Outputs with the option on and off are identical on 41 + 60 BV/ABV/UFBV files. The
  one textual diff, a Certora QF_UFBV file, was a 20 s print timeout on a huge goal;
  `num-exprs` is 28,934 either way.
- No output node counts changed in the A/B.

| config (selected logics) | ok | timeout | crash | total | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|
| simplify (a2t24) | 2578 | 3 | 0 | 2581 | 1.22 | 15.25 |
| arena (a2t24) | 2569 | 12 | 0 | 2581 | 7.20 | 66.44 |
| arena2 t26 | 2578 | 3 | 0 | 2581 | 3.88 | 36.56 |
| arena2 t27 | 2577 | 4 | 0 | 2581 | 3.68 | 36.30 |

The extra timeout is the `ponylink-slaveTXlen-sat` variant, 1.95 s on t26. Timed
directly it takes 1.31 s on t26 and 1.29 s on t27.

| logic | t27/t26 time | files over 50 ms | rw arena2/simplify t26 to t27 |
|---|---:|---|---|
| QF_BV | 0.946 | 39 files, 0.951 | 1.553 to 1.470 |
| QF_ABV | 0.966 | 13 files, 0.813 | 2.552 to 2.468 |
| QF_UFBV | 0.984 | 42 files, 0.987 | 2.845 to 2.800 |
| QF_AUFBV | 1.080 (noise) | 15 files, 0.998 | 1.675 to 1.810 |
| QF_LIA (control) | 0.963 | 63 files, 0.986 | 3.621 to 3.487 |
| QF_UF (control) | 0.991 | 5 files, 1.039 | 3.963 to 3.927 |
| all | 0.973 | 177 files, 0.967 | 2.730 to 2.665 |

- uclid catchconv plus sage (27 files): 0.819.
- The QF_AUFBV excess is noise. Direct timings of picorv32_mutCX, 204_gcc, VexRiscv and
  ponylink are equal across binaries.
- The control QF_LIA at 0.963 indicates about 3% load drift between the two runs.

In the plot file's pair tables (simplify/arena rows from a2t24), arena2/simplify is 1.27
on QF_BV and 2.46 on QF_UFBV, and arena2/arena is 0.60 and 0.63.

Plots: [a2t27.md](arena_theory_compare/a2t27.md).

### a2t28 (2026-12-27): keep existing disjunctions unsorted (arena2_sort_changed_only, measured, opt-in)

Binary `z3-arena2-t28.exe` (SHA256 EA3B358BEF0206658B3752B5334B1BC0B2D8405715D6F86448566D883B115D11).
In this pinned binary the option was on by default. After this measurement the option
was made opt-in (default false), so default outputs equal t27.

This was a focused round (k=24).
- Configs: `arena2` t28 and the t27 reference, run concurrently at about 10% host load
  with jobs 8+8.
- Logics: QF_UF, QF_IDL, QF_RDL, QF_UFIDL, QF_LIA, QF_UFLIA, QF_BV, QF_DT and QF_AX;
  4,254 files, 8,508 runs.
- The `simplify` and `arena` rows are the baseline from a2t24. The tables cover only
  these nine logics.

Why: QF_UF rewrite time is 3.7x simplify, highest on the clause-heavy NEQ (8.5x), SEQ,
PEQ and QG-classification families. On `NEQ015_size6`, `:arena2_profile` attributed
26 ms of 86 ms to 24,843 `or` reductions.

Toggling options located the cost:
- With `sort_disjunctions false`, rewrite time drops from 59 to 35 ms. Legacy
  `simplify` pays nothing for the same option (189 vs 187 ms wall).
- Sorting reorders about 20,000 existing two-literal clauses into new nodes:
  `reduce-done` rises from 174 to 20,100, with 20K extra allocations and 80K
  equality-check pairs.
- Each reorder costs about 1 us in arena2: compare, a new node and row, the engine's
  equality check and cache stores. In legacy, `mk_or` is cheap.
- An already-sorted pre-check in `sort_nodes` gained nothing (58.9 vs 57.5 ms) and was
  reverted. The cost is building the reordered node, not sorting.

Change (`arena2_sort_changed_only`): in `junction`, an existing disjunction whose
operands neither flatten nor drop is not sorted. A disjunction that is built anyway,
from `reduce_args` or after a change, is still sorted. `NEQ015`: 59 to 36.5 ms.

| config (selected logics) | ok | timeout | crash | total | median ms | p90 ms |
|---|---:|---:|---:|---:|---:|---:|
| arena2 t27 | 4252 | 2 | 0 | 4254 | 2.15 | 31.32 |
| arena2 t28 (option on) | 4252 | 2 | 0 | 4254 | 2.07 | 30.67 |

| logic | t28/t27 time | files over 50 ms | rw arena2/simplify | nodes vs simplify | outputs changed |
|---|---:|---|---|---|---:|
| QF_UF | 0.949 | 5 files, 0.643 | 3.716 to 3.528 | 0.9952 to 1.0004 | 79, all larger |
| QF_UFIDL | 0.954 | 23 files, 0.887 | 2.722 to 2.598 | 0.7401 | 0 |
| QF_BV | 0.967 | 38 files, 0.992 | 1.463 to 1.414 | 0.7769 to 0.7770 | 3, larger |
| QF_DT | 0.971 | 2 files, 0.826 | 1.242 to 1.207 | 0.8145 | 0 |
| QF_RDL | 0.978 | 57 files, 1.008 | 2.429 to 2.377 | 0.6951 | 0 |
| QF_AX | 0.995 | none | 2.599 to 2.585 | 0.9999 | 0 |
| QF_IDL | 1.004 | 62 files, 0.926 | 3.108 to 3.120 | 0.8499 | 0 |
| QF_LIA | 1.011 | 62 files, 0.945 | 3.355 to 3.394 | 0.9692 to 0.9694 | 40, larger |
| QF_UFLIA | 1.003 | 39 files, 0.959 | 3.548 to 3.559 | 0.9217 | 0 |
| all | 0.982 | 288 files, 0.949 | 2.541 to 2.494 | 0.8662 to 0.8668 | 122, all larger |

QF_UF time ratio by family: NEQ 0.755, CLEARSY 0.905, SEQ 0.917, PEQ 0.975,
QG-classification 1.009.

The 122 larger outputs are clauses that appear in different operand orders and that
sorting had merged by hash-consing. QG-classification grows by up to 8.7%
(`iso_icl1046`). This trades output size for speed, against the direction of a2t25.
The option therefore stays opt-in (default false).
- Tests: `test-arena2` 13/13 PASS at the final default.
- New unit check: with the option on, `(or p1 p0)` is kept and `(or p1 p0 p1)` is sorted.
- Follow-up: make reordering cheaper rather than skipping it, for example by sorting
  existing clauses during import or in `reduce_args` before the node is built, or by a
  cheaper fresh-node path in the engine.

Plots (t28 with the option on): [a2t28.md](arena_theory_compare/a2t28.md).

### a2t29 (2026-12-27): full round k=25, no new change

Binary `z3-arena2-t29.exe` (SHA256 142D8CF7ADA986028F22A5251C231892B909EA956FD3B3E12E94E0B699114295).
Its default outputs equal t27; it also carries the opt-in a2t28 code.
- Full theory corpus, the 10 configurations (`simplify`, `arena`, `arena2`, `arena2L`
  and their `_se_lin`/`_se_lin_la` variants).
- 98,940 runs, jobs 16 at about 16% host load, 1,155 s.
- The noise-floor pair (`arena2_base`/`arena2_variant`) was not rerun.

| config | ok | timeout | crash |
|---|---:|---:|---:|
| simplify | 9891 | 3 | 0 |
| arena | 9868 | 23 | 3 |
| arena2 | 9879 | 5 | 10 |
| arena2L | 9875 | 9 | 10 |
| arena_se_lin / _la | 9661 / 9660 | 231 / 232 | 2 / 2 |
| arena2_se_lin / _la | 9672 / 9667 | 219 / 224 | 3 / 3 |
| arena2L_se_lin / _la | 9564 / 9563 | 326 / 327 | 4 / 4 |

| pair (all logics) | a2t24 time | a2t29 time | nodes |
|---|---:|---:|---:|
| rw arena2 / simplify | 1.74 | 1.72 | 0.909 |
| rw arena2 / arena | 0.61 | 0.61 | 0.992 |
| se_lin arena2 / arena | 0.82 | 0.83 | 0.989 |
| se_lin_la arena2 / arena | 0.83 | 0.82 | 0.989 |
| rw arena2L / arena2 | 1.11 | 1.12 | 1.011 |

Findings:
- rw arena2/simplify by logic, a2t24 to a2t29:
  - improved: QF_UFLIA 1.57 to 1.41, QF_UFNIA 1.97 to 1.81, QF_UFLRA 1.82 to 1.70,
    QF_UFDT 1.16 to 1.03, QF_LRA 3.07 to 2.94, QF_AUFBV 1.44 to 1.36, QF_ABV 1.73 to 1.68;
  - level: QF_IDL 2.95, QF_BV 1.56, QF_NRA 1.73;
  - higher: QF_RDL 2.73 (2.60), QF_LIA 2.72 (2.64), QF_UFBV 2.80 (2.67). The tiny
    QF_LIRA/QF_NIRA (7 and 3 files) are noise.
- The focused-round BV gains of a2t26/a2t27 do not show in the full-round QF_BV row,
  which is dominated by sub-millisecond files under a different load. Same-binary A/B
  results remain the reliable measure for those changes.
- Output nodes are unchanged (0.909 overall). The a2t25/a2t26/a2t27 output changes are
  below the per-logic precision of the geometric mean.
- Crashes: three new arena2 crashes (exit 101, memory limit) on certora QF_UFNIA lia
  0001/0054 and Bendik-Certora UFLIA 25959. All three were 2 s timeouts in a2t24 and
  now reach the 1 GB limit first. `arena` times out on the same files.
- a2t29 is the baseline for later focused rounds.

Plots: [a2t29.md](arena_theory_compare/a2t29.md).

### a2t30 (2026-12-27): round N1, `link` becomes an `unsigned` head (16.4 F9)

`z3-arena2-t30.exe` (SHA A6307FC3...) against `z3-arena2-t29.exe`.
- `arena2` config only; QF_BV and QF_LIA (1,000 files); `--timeout 2 --jobs 16`
  at about 1.5 busy cores.
- Three interleaved repetitions per binary, 6,000 runs. The per-file minimum
  time is compared.

| logic | files | time t30/t29 (gm) | files > 50 ms | gm > 50 ms | sum t29 / t30 (s) | outputs differing |
|---|---:|---:|---:|---:|---|---:|
| QF_BV | 500 | 0.903 | 30 | 0.976 | 5.34 / 5.06 | 0 |
| QF_LIA | 500 | 0.999 | 47 | 0.972 | 7.43 / 7.34 | 0 |
| all | 1000 | 0.950 | 77 | 0.974 | 12.77 / 12.40 | 0 |

Findings:
- Outputs are identical.
- Times on files over 50 ms are within the noise floor (0.976). The QF_BV
  overall ratio is dominated by sub-millisecond files clamped at 1 ms.
- The change is adopted for its simplicity and 4 bytes per id slot, not as a
  measured speedup.

### a2n3 (2026-12-27): round N3, rule source per family (default `mixed`)

**A/B per family.**
- Binary: `z3-arena2-t31.exe` (= t30, SHA A6307FC3).
- Arms: `arena2_base` with `:arena2_theory_rewriters |arena|` against
  `arena2_variant` with `|legacy:<family>|`, both on the same binary under the same
  load. Each family runs rw on its logics and `se_lin` on one pipeline logic.
- Two repetitions, compared by per-file minimum time. `--timeout 2 --jobs 16`
  at about 1.4 busy cores.

| family | arm | logics | files | time legacy/arena2 | > 50 ms | nodes | larger / smaller | timeouts arena2 ? legacy |
|---|---|---|---:|---:|---|---:|---|---|
| basic | rw | QF_UF, QF_UFLIA | 1000 | 1.026 | 38 files 0.956 | 1.0012 | 94 / 20 | 0 ? 0 |
| basic | se_lin | QF_UF | 489 | 1.126 | 69 files **1.440** | 1.0426 | 102 / 41 | 0 ? **11** |
| array | rw | QF_AX, QF_ALIA | 676 | 1.013 | none | 1.0000 | 0 / 0 | 0 ? 0 |
| array | se_lin | QF_ALIA | 176 | 1.036 | 13 files **1.219** | 1.0000 | 2 / 0 | 0 ? 0 |
| datatype | rw | QF_DT, QF_UFDT | 677 | 1.005 | none | 1.0000 | 0 / 0 | 0 ? 0 |
| datatype | se_lin | QF_UFDT | 177 | 1.031 | 132 files 0.990 | 1.0000 | 0 / 0 | 0 ? 0 |
| seq | rw | QF_S, QF_SLIA | 1000 | 0.993 | 25 files **0.007** | **0.9257** | 129 / 259 | 0 ? 0 |
| seq | se_lin | QF_SLIA | 487 | 1.236 | 4 files 1.010 | 0.9349 | 102 / 90 | 12 ? 13 |

**QF_DT `se_lin` confirmation** (same binary, 1,000 runs): legacy datatype rules
against arena2's are 1.033 overall and 0.985 on 140 files over 50 ms, with
summed time 48.27 s against 48.02 s.

**Decisions** (19.2 rule, plus user decisions for strings, fpa, pb and dl):
- **legacy:** datatype; seq/char (user decision); fpa, pb and
  datalog_relation (user decision, no corpus).
- **arena2:**
  - basic (legacy is 1.44x in the pipeline with 11 more timeouts, and outputs
    grow 4%);
  - array (legacy is 1.22x in the pipeline on the larger files);
  - bv (15.1);
  - arith (decided in N3b, 19.9).

**Why legacy seq rewriting wins:** arena2's sequence plugin takes about 0.25 s on
the `20250410-matching` sub-find/sub-matching files, against about 1 ms for the
legacy rules with identical output. Overall, legacy outputs are 7% smaller.

**Known seq pipeline regression:** `QF_SLIA big/18568.corecstrs.readable` times
out in `se_lin` (arena2 rules: 2 ms).
- After arena2's solve-eqs substitutes the definition chain, a 375-character
  constant meets `(str.++ T4_6 "//" T3_6)` under an `ite`.
- The legacy `seq_rewriter` splits the equation over every length position
  (`(>= (+ 375 (* -1 (str.len T3_6))) k)` for each k) and re-expands each
  piece, rebuilding the long literals each time: the work grows with the cube
  of the constant's length.
- Legacy `solve-eqs` followed by `simplify` on the same input takes 0.05 s,
  because it does not substitute into the `ite`.

**Gate** (`z3-arena2-t32.exe`, SHA 245BA9EA, default `mixed`, against t30
default `arena`; plain configs, one repetition):

| logic | config | time t32/t30 | > 50 ms | nodes | larger / smaller | timeouts |
|---|---|---:|---|---:|---|---|
| QF_BV, QF_UF, QF_LIA (controls) | arena2 | 1.02-1.06 | 0.98-1.00 | 1.0000 | 0 / 0 | unchanged |
| QF_DT | arena2 / se_lin | 1.055 / 1.084 | - / 1.093 (load; see confirmation) | 1.0000 | 0 / 0 | 0 ? 0 |
| QF_UFDT | arena2 / se_lin | 1.052 / 1.024 | - / 1.043 | 1.0000 | 0 / 0 | 0 ? 0 |
| QF_S | arena2 | 1.067 | 15 files 0.011 | 0.8868 | 45 / 167 | 0 ? 0 |
| QF_S | se_lin | 1.861 | 6 files 1.745 | 0.8279 | 185 / 107 | 14 ? 16 |
| QF_SLIA | arena2 | 0.954 | 10 files 0.012 | 0.9664 | 84 / 92 | 0 ? 0 |
| QF_SLIA | se_lin | 1.313 | 4 files 1.193 | 0.9349 | 102 / 90 | 11 ? 13 |

- The control logics have identical outputs.
- The string pipeline is slower on small files and has 2 more timeouts per logic.
  This is accepted per the user's decision to use the legacy string rules.
- **Run budget exceeded:** the round used about 27,500 runs (A/B 2 x 8,412,
  gate 9,708, confirmation 1,000) against the 10,000 target. The A/B was repeated
  because each repetition took about a minute.
- test-arena2 13/13. `arena2_seq_rewriter` now pins the `arena` rule source,
  because it tests arena2's own sequence plugin until N4.

### a2n3b (2026-12-27): round N3b.2, sign split in the legacy `arith_rewriter`

R0 shadow comparison: `arena2_base` = `mixed` against `arena2_variant` =
`mixed` + `legacy:arith`, rw, `--timeout 2 --jobs 16`.

| run | binary | change | failures (legacy arm) | nodes IDL / LIA / LRA / RDL |
|---|---|---|---|---|
| r0 | t33 (31265463) | none | 0 | 1.060 / 1.049 / 1.050 / 1.271 |
| r1 | t34 (1E57E445) | `arith_split_sign` | 32 crashes, 4 timeouts | 0.996 / 1.008 / 0.964 / 0.987 |
| r2 | t35 (4379E0D2) | sides in sum normal form | 0 | 0.996 / 1.007 / 0.966 / 0.987 |

r1's crashes (QF_LRA `uart-*`) and timeouts (QF_LIA `wisa*`) came from a
`BR_DONE` result that was not in sum normal form (the constant was last). It
reused an already-rewritten arena node, and the arena's
`std::invalid_argument` terminated the process. Details are in
`ARENA2_PLAN.md` 19.9 (N3b.2).

r2 rewrite time, legacy against arena2: IDL 1.330, LIA 0.959, LRA 1.030,
RDL 1.575.
### a2n3b.3: legacy arith keeps strict comparisons (2026-12-27)

`arith_keep_strict` (default off; on in the arena2 legacy adapter until
2027-01-01, when the option was removed: arena uses legacy `(not (>= a b))`). Binary
`z3-arena2-t36.exe` (SHA F4A0E060); same command as a2n3b r2 with `--out
a2n3b_r3.jsonl`; 3,504 runs, 24 s, 0 failures.

| logic | nodes legacy/arena2 (r2 -> r3) | files larger / smaller (r2 -> r3) | time legacy/arena2 |
|---|---:|---|---:|
| QF_IDL | 0.9964 -> 0.9959 | 93/243 -> 112/187 | 1.383 |
| QF_LIA | 1.0066 -> 1.0067 | 95/98 -> 63/54 | 1.047 |
| QF_LRA | 0.9656 -> 0.9435 | 133/195 -> 78/175 | 0.947 |
| QF_RDL | 0.9865 -> 0.9775 | 85/59 -> 0/144 | 1.492 |

### a2n3b.4: legacy arith puts numerals on the right (2026-12-27)

`arith_numeral_right` (default off; on in the arena2 legacy adapter). Binary
`z3-arena2-t37.exe` (SHA 3F921CD3); same command as a2n3b r3 with `--out
a2n3b_r4.jsonl`; 3,504 runs, 27 s, 0 failures. Identity sample: 50 random
files per logic (seed 7), printed goals compared as text.

| logic | nodes legacy/arena2 (r3 -> r4) | files larger / smaller (r3 -> r4) | time legacy/arena2 | identical output, 50-file sample (t36 -> t37) |
|---|---:|---|---:|---|
| QF_IDL | 0.9959 -> 0.9959 | 112/187 -> 112/187 | 1.372 | 10 -> 10 |
| QF_LIA | 1.0067 -> 1.0051 | 63/54 -> 59/59 | 1.041 | 16 -> 16 |
| QF_LRA | 0.9435 -> 0.9435 | 78/175 -> 74/178 | 0.996 | 16 -> 20 |
| QF_RDL | 0.9775 -> 0.9775 | 0/144 -> 0/144 | 1.534 | 0 -> 0 |

### a2n3b.6: binary distinct final under legacy arith (2026-12-27)

`z3-arena2-t38.exe` (SHA 0008D232); same command as a2n3b r2 with `--out
a2n3b_r5.jsonl`; 3,504 runs, 25 s, 0 failures. Output identical to t37 on a
400-run sample (both arms) and on `vlsat3_c77`/`c85`.

| logic | time legacy/arena2 (r4 -> r5) | nodes legacy/arena2 |
|---|---:|---:|
| QF_IDL | 1.372 -> 1.269 | 0.9959 |
| QF_LIA | 1.041 -> 1.027 | 1.0051 |
| QF_LRA | 0.996 -> 0.978 | 0.9435 |
| QF_RDL | 1.534 -> 1.492 | 0.9775 |

### a2n3b.7: deferred differences under legacy inequalities (2026-12-27)

`z3-arena2-t39.exe` (SHA FA5BFF72); same command as a2n3b r2 with `--out
a2n3b_r6.jsonl`; 3,504 runs, 24 s, 0 failures. Output identical to t38 on the
full four-logic corpus for the legacy-arith arm (1,752 files) and on a 200-file
sample for the arena2-arith arm.

| logic | time legacy/arena2 (r5 -> r6) | nodes legacy/arena2 |
|---|---:|---:|
| QF_IDL | 1.269 -> 1.217 | 0.9959 |
| QF_LIA | 1.027 -> 1.034 | 1.0051 |
| QF_LRA | 0.978 -> 0.989 | 0.9435 |
| QF_RDL | 1.492 -> 1.319 | 0.9775 |

### a2n3b.8: legacy arith results normalized in the adapter (2026-12-27)

`z3-arena2-t40.exe` (SHA 6C291F0B), option `arena2_legacy_final` (default true);
same command as a2n3b r2 with `--out a2n3b_r7.jsonl`; 3,504 runs, 23 s, 0
failures. Output identical to t39 on the full legacy-arm corpus (1,752 files) and
a 200-file arena2-arm sample.

| logic | time legacy/arena2 (r6 -> r7) | nodes legacy/arena2 |
|---|---:|---:|
| QF_IDL | 1.217 -> 1.215 | 0.9959 |
| QF_LIA | 1.034 -> 1.015 | 1.0051 |
| QF_LRA | 0.989 -> 0.994 | 0.9435 |
| QF_RDL | 1.319 -> 1.313 | 0.9775 |

### a2n3b.9: legacy arith by default, arena2 arith deleted (2026-12-27)

`z3-arena2-t41.exe` (SHA 84D08303). Identity against t40's legacy-arith arm on
IDL/LIA/LRA/RDL: 1,752/1,752 identical (3,504 runs). Other arithmetic logics,
t40 default (arena2 arith) against t41 default, config `arena2`, `--timeout 2
--jobs 16`, outputs `a2n3b9_t40.jsonl` / `a2n3b9_t41.jsonl` (6,038 runs):

| logic | files | failures t40 / t41 | nodes t41/t40 | files larger / smaller | time t41/t40 |
|---|---:|---|---:|---|---:|
| QF_AUFLIA | 500 | 0 / 0 | 0.9983 | 9 / 14 | 0.991 |
| QF_NIA | 500 | 0 / 0 | 0.9972 | 46 / 131 | 1.282 |
| QF_NRA | 517 | 0 / 0 | 0.9983 | 116 / 153 | 0.842 |
| QF_SLIA | 500 | 0 / 0 | 0.9604 | 20 / 31 | 1.045 |
| QF_UFLIA | 502 | 2 / 2 | 0.9971 | 39 / 135 | 1.110 |
| QF_UFLRA | 500 | 0 / 0 | 1.0018 | 65 / 126 | 1.083 |

### a2n4: unused arena2 theory plugins removed (2026-12-27)

Binary `z3-arena2-t42.exe` (SHA 0F02FFBD) against t41. seq, char, datatype,
datalog_relation, fpa and pb (and arith since a2n3b.9) always use the legacy
rewriters; the custom arena2 plugins are deleted.

| gate | files | runs | identical | time |
|---|---:|---:|---:|---:|
| t41 default vs t42 default (QF_S, QF_SLIA, QF_DT, QF_UFDT all; QF_LIA, QF_BV, QF_AUFLIA, QF_NRA 60 each) | 1,917 | 3,834 | 1,917 | 42 s |
| t41 `legacy:arith,datatype,seq,char,fpa,pb,datalog_relation` vs t42 `arena` (100 per string/DT logic, 60 per other) | 640 | 1,280 | 639 | 33 s |

The single routing difference (`QF_BV/uclid_contrib_smtcomp09/stall_bv_formula.smt2`)
times out at 20 s on both binaries; its partial output also varies between two
t42 runs. The `arena2L*` and `arena2v` comparison configurations are removed.

### a2n6g: finite_set through the legacy rewriter (2026-12-27)

Binary `z3-arena2-t62.exe` (SHA 60C4E972) against t61 (N6.p). arena2's own
`finite_set_rewriter` is deleted; the finite_set family uses the legacy
`finite_set_rewriter`, with the two rules only arena2 had behind
`rewriter.finite_set_arena_rules` (default off, on in the arena2 adapter).
Gate `gate6g.py` over the a2t29-seeded corpus, 12 jobs (CPU load 33% of 20
logical cores beforehand), receipt `compare\a2n6g_gate_a2t29.json`.

| gate | files | runs | identical | time |
|---|---:|---:|---:|---:|
| t61 default vs t62 default; t61 certified vs t62 certified | 1,175 | 4,700 | 1,170 / 1,170 | 139.6 s |

Every default difference is a known timeout/error file (grep0095, the two
ponylink files, Certora 3106, certora 0048). The certified differences are
these files minus grep0095 plus the accepted `picorv32_mutBX` certified case,
which is also the single new error/timeout. Certified/default time ratio 1.089;
t62/t61 certified 1.005. Replay extraction `fstar_n6g`: 1,144 PASS; only
r1053/r1076/r1077 artifacts change, by node numbering.

### a2n6h: recfun through the legacy rewriter (2026-12-27)

Binary `z3-arena2-t64.exe` (SHA ABA85223) against t62 (N6.g). arena2's own
`recfun_rewriter` is deleted; the recfun family uses the legacy
`recfun_rewriter`, with non-recursive unfolding at any arguments behind
`rewriter.recfun_arena_rules` (default off, on in the arena2 adapter).
Gate `gate6h.py` over the a2t29-seeded corpus, 16 jobs (CPU load 5% of 20
logical cores beforehand), receipt `compare\a2n6h_gate_a2t29.json`.

| gate | files | runs | identical | time |
|---|---:|---:|---:|---:|
| t62 default vs t64 default; t62 certified vs t64 certified | 1,175 | 4,700 | 1,170 / 1,168 | 114.6 s |

Every difference is a known timeout/error file (grep0095, the two ponylink
files, Certora 3106, certora 0048) or one of the accepted certified
`picorv32_mutAX`/`mutBX` cases, which are the two new errors/timeouts. Time
ratios were not captured in this run. Replay extraction `fstar_n6h`: 1,144
PASS; only the recfun rows r1127, r1128, r1129 and r1132 change.

### a2n6i: ff through the legacy rewriter (2026-12-27)

Binary `z3-arena2-t65.exe` (SHA BB6FA004) against t64 (N6.h). arena2's own
`ff_rewriter` is deleted; the ff family and the certified ff adapter's
candidate producer use the legacy `ff_rewriter`. Gate `gate6i.py` over the
a2t29-seeded corpus, 16 jobs (CPU load 5% of 20 logical cores beforehand),
receipt `compare\a2n6i_gate_a2t29.json`.

| gate | files | runs | identical | time |
|---|---:|---:|---:|---:|
| t64 default vs t65 default; t64 certified vs t65 certified | 1,175 | 4,700 | 1,170 / 1,168 | 112.1 s |

Every difference is a known timeout/error file (grep0095, the two ponylink
files, Certora 3106, certora 0048) or one of the accepted certified
`picorv32_mutAX`/`mutBX` cases, which are the two new errors/timeouts.
Certified/default time ratio 1.068; t65/t64 certified 1.003. Replay
extraction `fstar_n6i`: 1,144 PASS, no artifact changes.

### a2n7: arena1 retired (2026-12-27)

t66 (00A390EA, arena1 no longer built; `maximize_bv_sharing_rw` on arena2) versus t65, 1,175 files / 4,700 runs, jobs 16, 114.7 s, receipt `a2n7_gate_a2t29.json`.

| measure | value |
|---|---|
| default identical t65/t66 | 1170 / 1175 |
| cert t66 == cert t65 | 1168 / 1175 |
| cert new errors/timeouts | 2 (accepted picorv32 mutAX/mutBX) |
| time cert/default | 1.081 |
| time cert t66/t65 | 1.000 |
| default check-sat, 60 BV files | 0 diffs, time 1.000 |

Diffs are the known timeout files (grep0095, two ponylink, Certora 3106, certora 0048). Replay extraction `fstar_n7`: 1,144 PASS, identical to N6.i.

### a2n8.1: linear solve-eqs (2026-12-27)

t67 (F369ECDE). A/B on the solve-eqs pipeline (`arena2_se_lin_base` / `_variant`, `:arena_solve_eqs_linear false` / `true`, timeout 2 s, jobs 16):

| logic | timeouts off / on | outputs changed | time on/off |
|---|---|---|---|
| QF_BV | 5 / 7 | 0 | 1.032 |
| QF_IDL | 17 / 16 | 0 | 1.007 |
| QF_LIA | 24 / 24 | 0 | 1.001 |
| QF_LRA | 16 / 16 | 0 | 0.980 |
| QF_UFBV | 10 / 10 | 0 | 1.004 |
| QF_BV, legacy bv rules | 42 / 42 | 0 | 1.041 |
| QF_UFBV, legacy bv rules | 14 / 14 | 0 | 0.982 |

The timeout flips are files at 1.7-1.95 s; rerun alone, both arms take the same time. Results in `a2n8_1_selin.jsonl` and `a2n8_1_selin_legacybv.jsonl`. Standard gate t66 vs t67: default 1170/1175, cert 1168/1175, cert/default 1.077, t67/t66 cert 0.991 (`a2n8_1_gate_a2t29.json`).

Legacy bv rules give 42 QF_BV pipeline timeouts against 7 with arena2's bv rules; linear solving does not explain that gap.

### a2n8.2: memory-limit crashes (2026-12-27)

`arena_memory_budget` (decline at 75% of the memory limit) and on-demand own-assertion use counts in solve-eqs. A/B under `--memory 1024 --timeout 10`, QF_UFNIA/UFLIA/AUFBV (1,085 files), jobs 8.

| config | t67 crash | t69 crash | crash -> ok | ok both, identical output | time t69/t67 |
|---|---|---|---|---|---|
| arena2 | 11 | 0 | 11 | 1,074 / 1,074 | 0.967 |
| arena2_se_lin | 14 | 0 | 12 (2 -> timeout) | 1,056 / 1,056 | 0.959 |

Peak memory: `lia/0054` arena2-simplify 1,380 MB (simplify 955 MB, budget 768 MB); picorv32 mutBX solve-eqs-arena2 2,483 MB -> 243 MB, 26 s -> 14 s. Standard gate (no limit) t67 vs t69: default 1170/1175, cert 1167/1175 (extra: a timeout near 20 s), cert t69/t67 1.003.

### a2n8.3: arithmetic cost tier for lookahead (2026-12-27)

t70 (4023A708), arena2 se_lin_la (`arena2_se_lin` + `:arena_query_lookahead true`) with `:arena_lookahead_arith` off (base) and on (variant), 5,392 runs, timeout 2 s, jobs 16, 90.8 s.

| logic | files | output changed | time variant/base | not ok base/variant |
|---|---|---|---|---|
| QF_NIA | 500 | 0 | 1.006 | 1/1 |
| QF_NRA | 517 | 0 | 0.992 | 2/2 |
| QF_UFNIA | 510 | 10 (all smaller) | 1.019 | 62/61 |
| QF_ANIA | 154 | 0 | 0.984 | 0/0 |
| QF_AUFNIA | 15 | 0 | 0.995 | 0/0 |
| QF_LIA (control) | 500 | 0 | 0.988 | 24/25 |
| QF_LRA (control) | 500 | 0 | 1.015 | 17/17 |

Changed files: distinct nonlinear products 506 -> 438. check-sat (20 s per arm): 2 more solved, one faster (12.7 -> 1.1 s), two slower (5.7 -> 13.5 s, 6.7 -> 8.1 s), no conflicting answers. Standard gate t69 vs t70: default 1170/1175, cert 1167/1175, known diffs; t70/t69 cert 0.993.

### a2n8.4: duplicate-clause merging without reorder rebuilds (2026-12-27)

t72 (B5F381E4). `arena2_merge_clauses` (default true) merges disjunctions through an order-insensitive key when `arena2_sort_changed_only` (a2t28) keeps them unsorted. 2 s timeout, 16 jobs.

| comparison | runs | outputs larger | outputs smaller | nodes | time |
|---|---:|---:|---:|---:|---:|
| a2t28: sorted default vs kept, no merge (t28) | 8,508 | 122 | 0 | 1.0007 | 0.982 (QF_UF 0.949) |
| t71 (kept clauses indexed only): default vs kept + merge | 8,508 | 4 | 0 | 1.00000 | 1.002 |
| t72: default vs kept + merge | 8,508 | 0 | 0 | 1.00000 | 1.002 (QF_UF 0.911) |
| t72 QF_UF: kept, no merge vs kept + merge (8 jobs) | 1,000 | 0 | 79 | 0.99756 | 1.045 |

QF_UF families, t72 default vs kept + merge: NEQ 0.756, Rodin 0.712, CLEARSY 0.938, SEQ 0.931, PEQ 0.955, Goel 1.054, QG-classification 1.112 (0.277 to 0.308 s over 89 files).
Gate t70 vs t72 (option off): default 1171/1175, cert 1168/1175, known diffs, cert t72/t70 1.006.

### a2n8.5: arithmetic comparison fast path (2026-12-28)

t73 (2C124FED) versus t72, `arena2-simplify`, 13 arithmetic logics, 5,464 files, paired runs, jobs 16, receipt `a2n8_5_exact.json`. Outputs are byte-identical on every file.

| logic | files | t72 s | t73 s | t73/t72 |
|---|---:|---:|---:|---:|
| QF_IDL | 500 | 13.45 | 12.77 | 0.950 |
| QF_LRA | 500 | 7.33 | 7.01 | 0.956 |
| QF_UFIDL | 500 | 6.92 | 6.66 | 0.963 |
| QF_LIA | 500 | 10.25 | 10.01 | 0.977 |
| QF_RDL | 252 | 10.59 | 10.38 | 0.980 |
| QF_UFNIA | 509 | 71.43 | 70.31 | 0.984 |
| QF_UFLIA | 502 | 17.41 | 17.30 | 0.994 |
| all 13 | 5,464 | | | 0.980 |

Gap before the change (t72, `a2n8_5_base.jsonl`), rewrite time arena2/simplify: QF_IDL 4.01, QF_LIA 3.14, QF_LRA 4.90, QF_RDL 3.76. Worst files per family, median of 3 runs (ms):

| family | simplify | simplify + arena arith options | arena2 |
|---|---:|---:|---:|
| jobshop (QF_IDL) | 115.8 | 147.0 | 310.5 |
| skdmxa2 (QF_RDL) | 39.3 | 48.9 | 185.7 |
| pb2010 (QF_LIA) | 23.7 | 30.5 | 104.6 |
| LassoRanker (QF_LRA) | 23.0 | 37.7 | 125.5 |
| asp (QF_IDL) | 62.0 | 69.0 | 170.4 |
| parity (QF_IDL) | 7.8 | 13.2 | 84.0 |
| scheduling (QF_RDL) | 29.6 | 43.3 | 91.9 |

Gate t72 vs t73: default 1170/1175, cert 1168/1175 (known diffs), cert t73/t72 0.998. Replay extraction `fstar_n8_5`: 1,144 PASS, artifacts identical to N7.

### a2n8.6: per-goal setup (2026-12-28)

Phase cost per goal on the 201 QF_BV files where `simplify` takes under 1 ms (t73, `:arena2_profile`, mean of 40 files): arena2 1.14 ms per file against `simplify` 0.29 ms.

| phase | ms per goal |
|---|---:|
| rewriter and plugin registry allocation | 0.054 |
| query roots | 0.010 |
| import | 0.102 |
| rewrite | 0.694 |
| teardown | 0.046 |
| no-expand guard | 0.024 |

t74 (EF7FA48C, parameter snapshots) versus t73, 4,008 files in eight logics, paired, jobs 16: 0 output differences in default and certified mode; time 0.979 default, 0.989 certified. Gate t73 vs t74: default 1169/1175, cert 1167/1175 (known diffs plus Certora `63058_..._22`, which timed out on t74 only in the gate; rerun 5 times per binary and mode with the gate's `run()` at `-T:20`: 0/20 timeouts, 14.4-15.9 s on both binaries, identical outputs, a load flip seen 8 times in 7 earlier gates), cert t74/t73 0.995.

### a2n8.7: kept clause order by default (2026-12-28)

t75 (94A48620) with `arena2_sort_changed_only` off versus on (the new default), 9 logics, 8,508 runs, jobs 16, `a2n8_7_ab.jsonl`:

| logic | files | off s | on s | on/off | nodes on/off |
|---|---:|---:|---:|---:|---:|
| QF_UF | 500 | 2.30 | 2.11 | 0.919 | 1.00000 |
| QF_UFIDL | 500 | 5.73 | 5.55 | 0.968 | 1.00000 |
| QF_BV | 500 | 6.24 | 6.09 | 0.977 | 1.00000 |
| QF_RDL | 252 | 11.19 | 11.03 | 0.986 | 1.00000 |
| QF_DT | 500 | 2.26 | 2.24 | 0.991 | 1.00000 |
| QF_LIA | 500 | 9.47 | 9.49 | 1.002 | 1.00000 |
| QF_IDL | 500 | 13.34 | 13.71 | 1.028 | 1.00000 |
| QF_AX | 500 | 0.44 | 0.46 | 1.033 | 1.00000 |
| QF_UFLIA | 500 | 9.95 | 10.66 | 1.072 | 1.00000 |
| all | 4,252 ok pairs | | | 1.007 | 1.00000 |

No output grows. Alone, the slowest UFLIA files cost 0.988-1.047 (median of 5). Gate t74 vs t75: default output changes on 212 files and certified on 373 (clause order), none newly erroring or timing out; cert t75/t74 1.001. Replay `fstar_n8_7`: 1,144 PASS, pulse 1,108 ACCEPT / 36 PARTIAL, outcomes and controls identical to N6.p.

### a2n8.8: incremental goal-size measure, not adopted (2026-12-28)

Summed `arena2-simplify.guard-ms` over 945 files (40 per logic, seed 88), each variant against t75 in the same slot (jobs 16):

| binary | variant | variant ms | t75 ms | ratio |
|---|---|---:|---:|---:|
| t76 D68CFD1C | hash sets, every node marked | 721 | 436 | 1.65 |
| t77 8B7FEF9A | sorted vectors, shared nodes marked | 576 | 513 | 1.12 |
| t78 C1BED463 | + fallback without common formulas | 549 | 476 | 1.15 |
| t79 F86AECE0 | + majority threshold, cached before size | 605 | 452 | 1.34 |
| t80 015024EE | + O(k) mark classification (3 reps) | 522 | 439 | 1.19 |

The guard is 3.1% of arena2-simplify time at t75. Per file (t80 vs t75, minimum of 3, jobs 8) the gains total 14.3 ms (Certora UFBV 2068 11.84 -> 5.46 ms) and the losses 82.4 ms over many goals (pb2010 j3025_7 2.3 -> 4.0 ms alone). Reverted to t75's `num_exprs` before and after; the rebuilt binary has 0 output differences against t75 in 1,200 runs. See ARENA2_PLAN.md N8.8.

### a2n8.9: wide bit-vector linear solve-eqs cost (2026-12-28)

Found by SEA_MLIR_COMPARE a2r8: on QF_BV_small files under 5 ms, arena2 was 2.4x slower than in a2r5 (wide-vector files at 15-23 ms instead of 0.4-0.6 ms). The cause was N8.1's modulo-2^w coefficient arithmetic and modular inverse on 30,000-bit widths. t81 keeps residues of least magnitude, which is exact. Gate t75 vs t81: known diffs only, cert time 1.000. Exact check: 4,333 runs, 0 deterministic differences. Extraction identical. See ARENA2_PLAN.md N8.9 and SEA_MLIR_COMPARE a2r9.

### a2n9.1: incremental sharing-trial cost (2026-12-28)

`compress_bv` now prices a trial from the classes it changes instead of measuring the whole query. The result is exact: 0 mismatches against `measure()` in 5,709 VERIFY runs. On the 601 QF_BV_small files of 5-50 ms (Windows, per `apply`), t83/t81 is 0.950 and t83/sea 1.225 (t81 1.290); fft goes from 37 to 15 ms. Gate t81 vs t83: known diffs, cert 0.999. Exact check: no deterministic output difference. Extraction identical. See ARENA2_PLAN.md N9.1.

### a2n10.1: `squash_store` imported from legacy (2026-12-28)

t84 adds legacy's `squash_store` to `arena2_array_rewriter` (rule `arena.array.squash-store`), guarded by `can_flatten` so a shared store chain is never copied. On 1,924 array-logic corpus files `arena2-simplify` is unchanged; `arena2-pipeline` changes 24 outputs, all smaller (total 0.982, best 0.927), time within noise (1.03). Gate t83 vs t84: known diffs plus four squash diffs, cert 0.999. Extraction identical. See ARENA2_PLAN.md N10.1.

### a2n10.2 and a2n10.3: value-index selects and `map` rules (2026-12-28)

t85 expands `select` over `store` when both indices are values that `distinct` cannot separate; t86 imports legacy's `map` rules (store/lambda/not-not/flattening/dedup/complement/`a & !(a & b)`), flattening only private maps. Neither changes any output on the corpus (3,601 and 1,924 files), times 0.985 and 0.995; gates show only known diffs; extraction identical. See ARENA2_PLAN.md N10.2/N10.3.

### a2n10.4 and a2n10.5: array equality and sharing-dependent select rules (2026-12-28)

t87 imports legacy's array equality rules (extensionality for const/lambda, pointwise store splitting over constant arrays with the domain guards, lambda expansion for uninterpreted index domains, `expand_nested_stores`): no corpus output changes. t94 imports `expand_select_store` over a private base and pushes select into an ite only after a bounded lookahead shows progress: 3 pipeline outputs change, all smaller. Legacy's own condition (t88) shrank ex40 to 0.31 and fifo32ia06k07 to 0.13 but grew 29 of 40 changed outputs and added two timeouts. Gates show known diffs only; extraction identical. See ARENA2_PLAN.md N10.4/N10.5.

### a2n9.2: solve-eqs definition bookkeeping (2026-12-28)

Output-identical speedup of arena2 solve-eqs (t96): a temporary root keeps a solved term's query count from dropping to zero between retaining its equation and substituting it, which walked whole definition chains (1.89M to 42k query visits on bruttomesso lfsr), and the occurrence index uses dense arrays and CSR edge lists instead of per-edge hash maps. 0 output diffs over 9,894 corpus files; aggregate pipeline time 0.956; QF_BV_small 5-50 ms band 0.929 (bruttomesso 0.749). The occurs filter itself measured 0.6 ms. See ARENA2_PLAN.md N9.2.

### a2n9.3/a2n9.4: sharing-trial setup (2026-12-28)

Output-identical changes to arena bit-vector sharing (`compress_bv`):
- t98: an operand index lets each trial visit only the operand lists that contain both members of its pair. Verified against the old full scan on 5,709 runs.
- t99: a round whose query has no n-ary sum or product skips the full structural `measure`; its trials cannot change anything. On mcm_182 this took 205 of 235 ms of sharing time.

Exact checks over the corpus bit-vector logics plus QF_BV_small (2,957 files each): 0 output diffs. Aggregate pipeline time t98/t97 0.987, t99/t98 0.977. Large mcm files are 0.83-0.86x t98. The QF_BV_small 5-50 ms band is 1.002 and 0.992. See ARENA2_PLAN.md N9.3/N9.4.

### a2n9.5/a2n9.6: lookahead order and occurrence index (2026-12-28)

- **t100 (lookahead only):** local query lookahead visits the query in preorder from the roots instead of in query-update order. Arena node ids are recycled AST ids, so the old order depended on earlier commands in the session.
  - Files whose second `apply` differs from the first: 63 to 28 of about 1,346 on QF_BV_small.
  - Output against t99 on the first `apply`: node gm 1.0006.
  - Lookahead is off by default, so default outputs are unchanged.
- **t101:** the solve-eqs occurrence index computes structural hashes in one dense pass and keeps its buckets in a sorted array.
  - Exact over 11,270 files with 0 output diffs; aggregate pipeline time 0.979.
  - QF_BV_small 5-50 ms band 0.966 (bruttomesso 0.931).

See ARENA2_PLAN.md N9.5/N9.6.

### Profiles behind the plan (r1 binary, ARM64 RelWithDebInfo)

Sampled with VSDiagnostics/xperf on files at the median of each
comparison's time ratio; percentages are inclusive.

- **QF_IDL `15.1.schur.lp`** (70,851 nodes; simplify 7 ms, arena 82 ms):
  - normalization 64%, of which `reduce_core` 33% (and/or `junction` with
    its identity index 13%) and traversal/transaction bookkeeping about 20%;
  - importing the goal into the arena 17%;
  - vector reallocation 9%;
  - destroying the arena 4%;
  - heap calls in `ntdll` plus kernel page faults account for about a
    quarter of all samples.
- **QF_LRA `ecoliMILPglycerolYices3-50000`** (pipeline times out even at
  60 s): `solve_eqs_arena::apply` ? `normalize_query_since` takes 83%.
  - Each costed trial substitutes one variable into long linear sums, then
    renormalizes them: `comparison`/`collect`/`render` 50%.
  - Heap allocation is 18%, mostly per-monomial factor vectors.
  - Numeral construction through `arith_decl_plugin::mk_num_decl` is 5.5%.
  - `measure` takes 6%.
- **QF_ALIA `pointer-invalid-10`** (1,106 nodes; arena 7 ms, pipeline
  190 ms): the same pattern. Trial renormalization takes 79%, `measure`
  9%, numerals 5%, and `params::get_bool` 3% on the hot path.
- **QF_UFLIA output growth** (`xs-06-09-3-5-5-3`): arena moves every
  comparison to `sum <= k` form, e.g. `(>= (+ arg1 (* (- 1) fmt0)) 0)` where
  `simplify` keeps `(>= arg1 fmt0)`. The extra `(* -1 x)` products explain
  most of the 1.2x node ratio on integer logics.

## Optimization plan

Ordered by measured impact. Each item names the comparison it targets, the
cause found above, the change and its validation cone.

1. **Partly done in r3 (rejection budget). Bound the cost of costed solve-eqs trials (comparisons 2 and 3).**
   - Problem: this accounts for most of the 543 pipeline timeouts and the
     2.6x pipeline time. On arithmetic logics a trial renormalizes every
     sum that contains the variable; the phase allows up to 1,024 trials,
     and the phase repeats.
   - Change:
     - charge trials an effort budget measured in renormalized nodes, not a
       trial count;
     - for arithmetic candidates, estimate the gain from occurrence counts
       and term size, as legacy `solve-eqs` does, and run real trials only
       when the estimate is ambiguous;
     - stop the costed phase once the budget is exhausted and fall back to
       the uncosted plan.
   - Validate: `arena_rewriter` equations block, `solve_context_eqs_arena`,
     a sea-mlir parity sample, and the r2 pipeline timeouts for QF_LIA,
     QF_LRA, QF_NIA, QF_NRA, QF_IDL and QF_RDL.
   - Expected: most pipeline timeouts become completions; geomean pipeline
     time on arithmetic drops below 2x.
2. **Allocation in the arithmetic rewriter (all comparisons).**
   - Problem: `collect`/`render` allocate a `vector<node_id>` and a
     `rational` per monomial, and numerals go through `mk_num_decl`.
   - Change:
     - keep monomial factors in one flat buffer reused across calls;
     - cache numeral nodes per (value, sort) in `rewrite_builder`;
     - move the remaining `params::get_bool` calls on the hot path into
       the `cached_params` accessors.
   - Validate: `arena_rewriter`, `arena_factor_rewriter`,
     `arena_theory_plugins`, `bv_canonical_sums`.
   - Expected: 15-25% less time in pipeline normalization, and 5-10% less
     in `arena-simplify` on arithmetic logics.
3. **Fixed per-node overhead of `arena-simplify` (comparison 1).**
   - Problem: arena takes 3x the time of `simplify`, up to 9x on IDL/RDL.
   - Change:
     - size the arena tables and logs from the goal's DAG size before
       importing (reallocation 9%, page faults);
     - reuse the junction identity index between and/or nodes instead of
       rebuilding it for each one;
     - take the bridge import's shared-term lookups off the general
       signature path for nodes that are already hash-consed ASTs;
     - free the call-local arena in bulk instead of row by row.
   - Validate: `rewrite_arena`, `arena_rewriter`, `arena_bv_sharing`; time
     on the QF_IDL/QF_RDL/QF_LRA r2 subsets.
   - Expected: about 1.5x faster `arena-simplify` on small arithmetic
     inputs.
4. **Done in r2. Comparison normal form on integer logics (comparison 1).**
   - Problem: arena output has 1.2x the nodes on QF_UFLIA/AUFLIA/ALIA/NIA.
   - Change:
     - follow the legacy default (`arith_lhs=false`): keep variables on both
       sides when that avoids `(* -1 x)` products;
     - move only constants;
     - keep the current form when `arith_lhs` is set.
   - Validate: `arena_rewriter` arithmetic fixtures and the legacy-parity
     checks; nodes on the r2 integer subsets.
   - Expected: integer-logic node ratio at or below 1.0.
5. **Partly done in r4 (undo journal; firewire/ponylink fixed). Memory on large certora/firewire inputs (comparisons 1-3).**
   - Problem: QF_UFNIA `0036`/`0048`/`0062` and QF_UFBV firewire/ponylink
     exceed 1 GB, where `simplify` uses 0.93 GB on `0062`.
   - Change: measure undo/history bytes and peak rows (`arena.*` statistics)
     on these files; then cap the retained history in the non-proof
     `arena-simplify` batch, which discards the arena afterwards anyway,
     and release processed rows.
   - Validate: `rewrite_arena` rollback tests and `arena_rewriter`.
   - Expected: peak memory within 1.5x of `simplify`.
6. **Lookahead outside BV (comparison 3).**
   - Problem: lookahead adds 2% time for 1% fewer nodes; nearly all of the
     gain is on BV logics.
   - Change: skip lookahead on queries without BV terms (or without
     candidate rewrites in its plugins), until it has rules for arithmetic
     and arrays.
   - Validate: `arena_rewriter` lookahead block; sea-mlir lookahead
     parity.
   - Expected: lookahead overhead close to zero outside BV.

Each item is measured as a new round `rN` with a pinned binary, using the
same commands and corpus.
