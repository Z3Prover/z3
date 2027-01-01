# QF_BV equation-solving rounds

## CoZ3 baseline review

The comparisons pair results by SMT-LIB path. All four reports use the raw
QF_BV archive, `-T:5 -st model_validate=true`, the Ramon hard kill
`--limit-time 10`, and the 128-worker configuration. The legacy and arena runs
are on different revisions; their differences identify cases to investigate,
not an isolated estimate of the effect of changing only solve-eqs.

| Simplifier | Legacy -> arena CoZ3 runs | Solved (legacy -> arena) | Gained / lost | Capped seconds (legacy -> arena) |
| --- | --- | ---: | ---: | ---: |
| Legacy | [1569][1569] -> [1584][1584] | 41,040 -> 40,574 | 435 / 901 | 42,634.95 -> 44,992.62 |
| Arena | [1578][1578] -> [1583][1583] | 41,078 -> 40,939 | 409 / 548 | 42,724.30 -> 43,129.17 |

Both pairs cover 46,191 paths with no SAT/UNSAT disagreements. Sage2 accounts
for 706 losses and 243 gains with legacy simplify; with arena simplify it
accounts for 356 losses and 283 gains. Samba goes the other way under legacy
simplify (131 gained, 101 lost), but not arena simplify (69 gained, 109 lost).
Don't treat every timeout swap as preprocessing cost: compare equation
candidate work and downstream solver statistics before changing heuristics.
Catchconv lost six solves in the legacy-simplify pair, and the previous
instrumented run identified per-phase use recounting there.

The local panel is fixed before testing any candidate: take files solved in
run 1569 in strictly more than 2 seconds, sort by SHA-256 of
`b"arena-solve-eqs-v1\0"` followed by the UTF-8 archive path, and take the
first 1,000 of 1,979 eligible files. Its LF-terminated path list has SHA-256
`050dd074eb3553c44f806c8254e602ac4a3776e89f6b7c3fcfddc94c8ddd8d46`.
By construction it favors legacy's solved set; the full-corpus gains above
cannot be estimated from this panel. The scatter below uses **published CoZ3
times**, not fresh measurements. On the panel, run 1584 solved 787/1,000
without a disagreement, using 3,343.91 capped seconds versus 3,287.44.

![Published CoZ3 wall times on the fixed 1,000-case cohort](arena_solve_eqs_coz3.png)

## Source-guided experiments

1. **Build only the use index the proposals need.** Legacy
   [`collect_num_occs`](src/ast/simplifiers/solve_eqs.cpp) counts uninterpreted
   constants on a shared DAG. The arena also counts compound terms for its
   term-substitution policy. Round 1 avoids constructing that index when all
   proposals name constants; it keeps exact assertion-slot counts and uses
   compound matching whenever a compound proposal is present.
2. **Apply cheap occurrence filters before exact reachability.** Sea-MLIR's
   [`Engine::Impl`][sea] tests fanout before traversing ancestors outside the
   defining conjunct. Z3 can similarly enforce its existing `max_occs` policy
   using the exact DAG edge/root census before paying for the per-assertion
   reachability matrix. Preserve required choices, duplicate edges and roots,
   and the option to drop reconstructible definitions.
3. **Reduce trial work after measuring it.** Legacy `extract_subst` selects
   dependency-safe substitutions and normalizes them once in dependency
   order. Sea-MLIR's [`planDelta`][sea-cost] marks ancestors of the changed
   variables and uses speculative reference-count deltas. Measure trial,
   full-query normalization and ordering counters on the panel before
   choosing between a narrower cost measurement and reusing the phase
   baseline. Do not replace exact cost acceptance with an unvalidated estimate.

Local comparisons use the same source for legacy and initial arena modes, and
pair each experimental binary against its immediate baseline. Alternate the
order per input, cap aggregate times at five seconds, and report hard kills,
errors, SAT/UNSAT disagreements and common-solved ratios separately. After
every third completed round, dispatch a full QF_BV CoZ3 run at the published
candidate revision with the same settings as run 1584.

## Reproducing the local panel

The harness requires Python 3.14 for streaming `.tar.zst` extraction and
Pillow to render the scatter plots. With the Zenodo archive saved at the path
below, freeze the panel and compare both modes of the same Release binary
(initial source revision `e7c8b3d4ed3baa5d6ef0dc5ccef06a93e5c0e1bb`):

```powershell
$work = 'build\arena-solve-eqs'
python scripts\arena_solve_eqs_bench.py prepare $work
python scripts\arena_solve_eqs_bench.py extract $work "$work\QF_BV.tar.zst"
python scripts\arena_solve_eqs_bench.py run $work "$work\baseline.json" --z3 "$work\baseline-z3.exe" --mode legacy --z3 "$work\baseline-z3.exe" --mode arena --jobs 10
```

Use `--mode arena` on both sides for subsequent binary comparisons. Keep each
binary frozen until it has served as the preceding baseline. The harness
records its SHA-256 alongside the cohort hash, per-case results and elapsed
wall time.

The Zenodo archive verified against its published MD5 and has SHA-256
`c6b7010feac048f5ef6c455f7454de519cd07d7c4642da6a41465f92e3a8b560`.
The first extraction attempt was stopped after reaching 928 files; using a
buffered Zstandard stream, the retry authenticated the archive and extracted
all 1,000 files in 85.56 s. This is staging time, not solver time.

## Same-revision local baseline

Windows x64, MSVC Release, Ninja, 12 compile jobs and 10 pair workers.
The incremental baseline build refreshed 922 build edges in 381.10 s of
Ninja time. The paired run took 615.30 s wall time. Both modes used the same
`e7c8b3d4e` binary, SHA-256
`3a5e4ff286a7548763707f8c72bfa22b331b4081611551e9dff0ff5595403bc0`.

| Metric | Legacy solve-eqs | Arena solve-eqs |
| --- | ---: | ---: |
| SAT / UNSAT | 752 / 200 | 654 / 171 |
| Solver timeouts | 48 | 175 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 3,008.62 | 3,099.02 |

Arena gained 18 solves and lost 145 without a SAT/UNSAT disagreement. The
time ratio for cases both solved was 0.888 (geometric mean). Sage2 contributed
88 losses and 16 gains; Samba contributed 36 losses and no gains. The 892
arena runs that emitted equation statistics accounted for 129.69 million
use-index visits, 38.66 million ground-check visits, and 2,355 evaluated cost
trials. The use-index count is exposed twice (once under each of the atom and
term keys) and is counted only once here. Missing counters on some timeouts
make these totals lower bounds.

![Local paired baseline on the fixed 1,000-case cohort](arena_solve_eqs_baseline.png)

## Round 1: Skip the unused compound use index

Parent `e7c8b3d4e`, candidate `arena_solve_eqs.cpp` Git blob
`6a37b7ae6283a2176a268ee74dff4685a135fd33`, candidate binary SHA-256
`2307d1255857412f96c65bdf94f0ab47fa67c831b7475d23005b2765beae51d6`.
The incremental `shell` / `test-arena` build took 13.62 s.
`rewrite_arena`, `arena_rewriter` and `arena_theory_plugins` passed in 6.78 s
wall, covering shared atom and compound counts, occurrence limits and proof
paths. The paired run took 618.60 s wall at 10 workers.

| Metric | Arena baseline | Round 1 |
| --- | ---: | ---: |
| Solved | 841 | 837 |
| Solver timeouts | 159 | 163 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 3,064.46 | 3,063.59 |

21 gains, 25 losses, no SAT/UNSAT disagreements. The common-solved time ratio
was 0.9965; all 816 common solves had identical equation counters. Even the
unchanged arena binary solved 841 here versus 825 in the earlier baseline
pair. Keep the simpler atom-only path for the next comparison, but do not
claim an end-to-end speedup from this result.

A standalone `-st` replay of Samba `bin_eventlogadm_vc344385` produced
901,953 use-index visits in 31 phases and only four cost trials in each
binary. Both returned SAT with the same downstream SAT counters and peak
memory (331.21 MB); the single-run wall times were 3.913 s and 3.991 s.
This case motivates skipping exact use counting for ineligible proposals,
not tuning the cost trial limit.

![Round 1 paired wall times on the fixed cohort](arena_solve_eqs_r1.png)

## Round 2: Filter by DAG occurrences before reachability

Applied `solve_eqs.max_occs` using the same parent-edge and root-slot census
before exact use counting, preserving required and compound proposals. The
candidate `arena_solve_eqs.cpp` blob is
`e44deb07879dac9c450e682d1b8aebd25301d29d` and the candidate binary SHA-256 is
`86618b66e2c233a882f801fa53534fa111b941b87d65029354c5c1424ff9f91a`.
The incremental build took 36.20 s; the same three suites passed in 7.20 s,
including a regression that verifies early exit when all proposals are
ineligible and confirms that required proposals still run.

| Metric | Round 1 | Round 2 |
| --- | ---: | ---: |
| Solved | 490 | 502 |
| Solver timeouts | 510 | 498 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 4,257.58 | 4,245.12 |

This paired run took 274.93 s wall with 32 workers. It gained 36 solves and
lost 24, without a SAT/UNSAT disagreement. The common-solved time ratio was
0.9999. All 466 common solves had unchanged counters, including 43.46 million
use-index visits and 1,234 cost trials. The 32-worker baseline timed out much
more often than round 1's 10-worker baseline, so the solve-count shift is not
evidence of a solver speedup. Keep the exact early filter as groundwork, but
return to fewer workers and target use-index work even in mixed phases:
avoid propagating reachability through query branches that lead to no
remaining candidate use. The counters do not justify changing trial policy.

![Round 2 paired wall times on the fixed cohort](arena_solve_eqs_r2.png)

## Round 3: Restrict reachability to candidate-use branches

Mark parent edges that count a surviving candidate's use or can reach one.
Propagate assertion bits only along those edges and store rows only for their
parents. Root-slot counts, duplicate operand edges and exclusion of the
defining slot are unchanged. This borrows Sea-MLIR's use of ancestors to
limit work without changing Z3's ranking or exact counts.

The candidate `arena_solve_eqs.cpp` blob is
`9582e298fc57562f116bb93e8a5b318deb8a284d` and candidate binary SHA-256 is
`83cf1a0accdd83f8fc9e699ea3b22f1aed349eb8388bb36f8e0ab7edbe59b3e6`.
The incremental build took 28.11 s, and five suites passed in 7.14 s
(`rewrite_arena`, `arena_rewriter`, `arena_theory_plugins`, `arena_bv_sharing`,
`arena_seq_rewriter`). The shared-DAG regression went from 4,112 to 1,744
visits, and the wide-query regression from 425,974 to 153,598.

| Metric | Round 2 | Round 3 |
| --- | ---: | ---: |
| Solved | 797 | 815 |
| Solver timeouts | 203 | 185 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 3,175.79 | 3,153.34 |
| Use-index visits on the 779 common solves | 95,312,443 | 35,629,059 |

The 10-worker paired run took 638.86 s wall. Round 3 gained 36 solves and
lost 18, with no SAT/UNSAT disagreements. The common-solved time ratio was
0.9939, and the recorded equation counters other than use-index visits
matched on every common solve. Retained: 62.6% fewer use-index visits is a
clear work reduction, while the wall-time improvement is modest. Samba
contributed nine gains and no losses.

![Round 3 paired wall times on the fixed cohort](arena_solve_eqs_r3.png)

The [full QF_BV CoZ3 run](https://github.com/Z3Prover/bench/actions/runs/53062308649)
was dispatched with `perf/arena-solve-eqs` pinned to
`0e2fd131556844ee42851b7f32e4f1e6634c030a`, using `-T:5 -st model_validate=true
tactic.arena_solve_eqs=true`, Ramon `--limit-time 10`, and 128 workers. It
completed successfully and published [run 1587][1587] (report SHA-256
`eba41929…6fcd3`).

### CoZ3 run 1587 (round 3) against earlier runs

| Comparison | Files | Gains | Losses | Capped s before → after | Solved-time ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1584 → 1587, full QF_BV | 46,191 | 112 | 117 | 44,992.6 → 45,088.6 | 1.0295 |
| 1584 → 1587, frozen cohort | 1,000 | 29 | 26 | 3,343.9 → 3,324.8 | 0.9952 |
| 1569 (legacy) → 1587, full QF_BV | 46,191 | 427 | 898 | 42,634.9 → 45,088.6 | 1.0386 |
| 1583 → 1587, full QF_BV | 46,191 | 558 | 928 | 43,129.2 → 45,088.6 | 1.0405 |

Run 1587 solved 40,569 files, against 40,574 for run 1584 and 41,040 for legacy
run 1569; no comparison has a SAT/UNSAT disagreement. At full scale, rounds 1-3
are neutral against run 1584: Sage2 accounts for 83 gains and 89 losses, and
Samba nets +5. The cohort comparison with legacy is biased by construction
(the cohort contains only files run 1569 solved) and is omitted. The legacy gap
of about 470 solves remains, still dominated by Sage2 (709 losses, 240 gains).
The round 3 work reduction did not yet translate into full-corpus solves,
which motivated profiling solve-eqs-arena's own time in round 4.

![CoZ3 run 1584 against run 1587 on the frozen cohort](arena_solve_eqs_coz3_r3.png)

## Round 4: Incremental renormalization of committed phases

Round 3 left the fastest legacy-only solves (Sage2 `bench_3608`, 0.93 s legacy)
as SAT-search luck: both engines eliminated the same 20 variables and reached
the same bit-blasted size, and a rerun solved it faster with arena (4.07 s
against 5.47 s). The preprocessing step itself was the measurable gap. On the
cases with the most equation work, `solve-eqs-arena` took 2.42 s (zipcpu,
29 phases), 1.20 s (Samba `vc344389`, 30 phases) and 1.67 s (catchconv 1619,
14 phases), against 0.31 s, 0.15 s and 0.19 s for legacy `solve-eqs`.
Parameter ablation ruled out costing (`arena_solve_eqs_cost=false` saved only
0.2 s on zipcpu). Temporary phase timers on zipcpu attributed 0.91 s to
`candidates()` and 1.08 s to the full-query `normalize_query` after each
committed phase; trial renormalizations took 0.02 s.

Legacy `solve_eqs` substitutes once and normalizes once per pass. The arena
already had `normalize_query_since`, which restores a normalization fixpoint
from the edits since a checkpoint; costed trials used it, but committed
phases renormalized the whole query. Round 4 records a checkpoint after every
completed nonspeculative `normalize()` (the query is a fixpoint there) and
commits the next phase incrementally from it. Safeguards:

- normalization that stopped at a false root records no checkpoint;
- a costing probe that finds the phase start is not a fixpoint drops it;
- an invalid checkpoint (journal forgotten, rolled back or scope changed)
  falls back to full renormalization;
- permanent solvers keep the journal through the commit and forget it after
  normalizing;
- after the phase loop, one full normalization closes the call, and if it
  still rewrites, phases resume.

`rewrite_arena::is_valid` checks a checkpoint without throwing, the parameter
`rewriter.arena_solve_eqs_incremental_phase` (default true) switches the
behavior, and the statistic `arena-solve-eqs-incremental-phases` counts
incremental commits. A new regression runs a four-phase chain with batching
off, transactional and permanent, and requires identical results, phase
counts and valid models with and without the incremental path.

On zipcpu the committed normalization fell from 1.08 s to 0.60 s and the step
from 2.36 s to 1.98 s, with identical output size and substitutions. Samba
`vc344389` fell from 1.20 s to 1.13 s; catchconv 1619 from 1.67 s to 1.43 s.

The candidate `arena_solve_eqs.cpp` blob is
`6427b2aaa7bcd6eefd069e4daf12271609ad49e5` and candidate binary SHA-256 is
`8ba0e7d706b0d75bdee76bf4ca9338ab7a0867203e2c0cac0a7e0ebf9ae3e10d`.
The incremental build took 47.18 s, and the five suites passed in 7.28 s.

| Metric | Round 3 | Round 4 |
| --- | ---: | ---: |
| Solved | 815 | 825 |
| Solver timeouts | 185 | 175 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 3,146.31 | 3,124.65 |
| Incremental phases on the 774 common solves | 0 | 6,660 |

The 10-worker paired run took 633.78 s wall. Round 4 gained 51 solves
(Sage2 30, Samba 17) and lost 41 (Sage2 25, Samba 10), with no SAT/UNSAT
disagreements and a common-solved time ratio of 0.9917. On the common solves,
phases and substitutions are unchanged; other work counters moved by less
than 0.5%. Retained. The round 3 arm reproduced its earlier 815 solves.
`candidates()` is now about half of the remaining step time on zipcpu and is
the next target.

![Round 4 paired wall times on the fixed cohort](arena_solve_eqs_r4.png)

## Round 5: Legacy phase bound

After round 4, per-phase logging on zipcpu explained the long phase tails.
Phase 1 planned 3,353 of 3,662 choices, but phases 4-26 each saw the same
35 choices and planned exactly three definitions of one unrolled step. The
next step's definitions were offered by the plugin but removed by
`solve_eqs.max_occs`, which the QF_BV preamble sets to 2. Eliminating step *k*
lowers the DAG occurrence count of step *k-1*, so the chain is peeled one step
per whole-query phase. Samba `vc344389` showed the same shape in phases 20-30
(one to ten substitutions each), while catchconv 1619 finished in 14 phases.

Legacy `solve_eqs::reduce` applies the same `max_occs` check but stops its
substitution loop after 20 rounds (`count < 20`). Round 5 adds
`rewriter.arena_solve_eqs_max_phases` (default 20, 0 unlimited) and stops phases
at the bound while no symbol must still be eliminated; required eliminations
and `check_must` are unaffected. A regression checks that a one-phase bound
stops a two-phase chain and that a required symbol overrides it.

Spot checks: zipcpu went from 29 to 20 phases (1.98 s to 1.36 s, 3,543 to
3,493 substitutions), Samba `vc344389` from 30 to 20 (1.13 s to 0.97 s, 6,793
to 6,757), and catchconv 1619 was unchanged.

The candidate `arena_solve_eqs.cpp` blob is
`82c9b280e278586e42ed5fd02e076388a9d24bc4` and candidate binary SHA-256 is
`a9a7674fe5ff06ab89dd7522230f0948f4e46748162b528d2e754f17ae86a5bb`.
The incremental build took 50.99 s, and the five suites passed in 7.34 s.

| Metric | Round 4 | Round 5 |
| --- | ---: | ---: |
| Solved | 854 | 849 |
| Solver timeouts | 146 | 151 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 3,000.08 | 3,002.80 |
| Phases on the 825 common solves | 7,129 | 6,944 |
| Substitutions on the 825 common solves | 1,320,644 | 1,320,242 |
| Solved among the 84 files reaching the bound | 70 | 73 |

The 10-worker paired run took 606.83 s wall. Round 5 gained 24 solves and
lost 29 (Sage2 17/20, Samba 5/4), with no SAT/UNSAT disagreements and a
common-solved time ratio of 0.9918. Use-index visits on the common solves fell
3.3% and ground visits 3.9%. The round 4 arm solved 854 here against 825 in its
own run with the same binary and worker count, confirming that differences of
this size are host noise. Retained as neutral on the cohort: it removes
pathological phase tails, matches legacy's bound, and the affected files
gained three solves; no overall speedup is claimed.

![Round 5 paired wall times on the fixed cohort](arena_solve_eqs_r5.png)

## Round 6: Trust recorded normalization fixpoints

A cohort-wide diagnostic with the round 5 binary (16 workers, `-T:5 -v:10`,
first solve-eqs step only) measured 207.7 s of `solve-eqs-arena` against 30.3 s
of legacy `solve-eqs`; 225 files spent over 0.25 s longer in the arena step.
The largest gap was Sydr `bst/yices/predicate_2772_96` (1.82 s against 0.04 s),
where two phases and 139 substitutions cost 0.80 s. Stage timers attributed
0.18 s to the initial normalization, 0.27 s to committed phase normalization,
0.12 s to cost measurement, 0.065 s to a full-normalization probe before
costed trials and about 0.1 s to the closing full normalization added in
round 4.

Both full passes only verify that the query is already a normalization
fixpoint. Across the cohort, 695 costing probes ran on a recorded valid
fixpoint and none rewrote, and none of 885 closing passes rewrote. Round 6
trusts a valid recorded fixpoint for costed trials and drops the closing pass.
The parameter `rewriter.arena_solve_eqs_verify_fixpoint` (default false)
restores both checks, and the round 4 regression now also requires identical
results with verification enabled.

The candidate `arena_solve_eqs.cpp` blob is
`7711c5db777ef78e68666148fc64091f989bff59` and candidate binary SHA-256 is
`dba03ce750d5645a004f279b73d0d4f6fa4173d7c8983f7ad97173038b4f007a`.
The incremental build took 46.33 s, and the five suites passed in 6.91 s.
Sydr `predicate_2772_96` went from 1.12 s to 1.01 s with identical output;
zipcpu, Samba `vc344389` and catchconv 1619 were unchanged.

| Metric | Round 5 | Round 6 |
| --- | ---: | ---: |
| Solved | 854 | 869 |
| Solver timeouts | 146 | 131 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 2,976.26 | 2,953.06 |

The 10-worker paired run took 598.90 s wall. Round 6 gained 31 solves (Sage2
25, Samba 3) and lost 16 (Sage2 15), with no SAT/UNSAT disagreements. Every
recorded equation counter matched on all 838 common solves, so the outputs are
unchanged; the common-solved time ratio was 1.0018. Retained: it removes two
whole-query passes that never rewrote on the cohort. The solve-count
difference is within the host noise measured in round 5.

![Round 6 paired wall times on the fixed cohort](arena_solve_eqs_r6.png)

The second [full QF_BV CoZ3 run](https://github.com/Z3Prover/bench/actions/runs/53070966040)
(tag `arena-qfbv-solve-eqs-r6-56b7fedd`) was dispatched with
`perf/arena-solve-eqs` pinned to `56b7fedd5a1dd03db3dbb305b944ebc17d9a7bce`,
using the same options as run 1587: `-T:5 -st model_validate=true
tactic.arena_solve_eqs=true`, Ramon `--limit-time 10`, 128 workers on
`rise-runner-2`.

### CoZ3 run 1588 (round 6)

The run produced [run 1588][1588] (report SHA-256
`4abc04c0d7540c0cb33a10f1d9352c9b2c0db42a655961a20a4d343fdf285c24`). None of the
comparisons below have SAT/UNSAT disagreements.

| Comparison | Paired | Solved before → after | Gains / losses | Capped s before → after | Solved-time ratio |
| --- | ---: | --- | --- | --- | ---: |
| 1587 → 1588, full | 46,191 | 40,569 → 40,617 | +215 / −167 | 45,088.6 → 44,861.4 | 0.9951 |
| 1587 → 1588, cohort | 1,000 | 790 → 814 | +61 / −37 | 3,324.8 → 3,300.6 | 0.9871 |
| 1584 → 1588, full | 46,191 | 40,574 → 40,617 | +240 / −197 | 44,992.6 → 44,861.4 | 1.0246 |
| 1569 legacy → 1588, full | 46,191 | 41,040 → 40,617 | +434 / −857 | 42,634.9 → 44,861.4 | 1.0335 |

On the full corpus, round 6 solves 48 more than round 3 and 43 more than the
original `solve-eqs-arena` baseline (run 1584). Most of the net gain is in
Samba (+73/−42). Sage2 is flat (+108/−112). The gap to legacy `solve-eqs`
narrows from 471 to 423 solves, and 709 of the 857 losses are still Sage2. On
the cohort, the runs differ by 24 solves, about the same as the paired local
host noise, so this report does not attribute the gain to one specific round.

![CoZ3 run 1587 against run 1588 on the frozen cohort](arena_solve_eqs_coz3_r6.png)

## Round 7: Dense structural hashes in use counting

A cohort-wide stage profile of the round 6 step (16 workers, `-T:4`, first
`solve-eqs-arena` call) measured 191.4 s of `reduce`:

| Stage | Seconds |
| --- | ---: |
| `candidates()` | 76.4 |
| Committed phase normalization | 59.5 |
| Initial normalization | 22.9 |
| Cost measurement | 9.0 |
| Speculative normalization | 7.3 |
| Definition dropping | 1.4 |

Import and export outside `reduce` took 4.6 s and 6.7 s. Inside `candidates()`,
use counting took 36.2 s, plugin extraction 22.5 s, the free-variable check
11.2 s and the occurs/leaf checks 4.2 s. Section timers in `count_uses` on
ChannelRouting, catchconv 1615 and zipcpu showed the reachability matrix
(0.21/0.12/0.06 s), the structural hashing for term candidates
(0.07/0.06/0.10 s) and the CSR grouping (0.03/0.04/0.07 s) as the main parts.

The hashing pass computed every census node's hash in a dense array and also
inserted each one into a `node_index_map`, only so that `structural_hash`
could look up the term representatives and candidate variables. Round 7 reads
those hashes from the dense array and keeps the memo for nodes outside the
census. The hash formula and all results are unchanged.

The candidate `arena_solve_eqs.cpp` blob is
`a26dbf051ae310c7ed00ee4cdbbf335429e23f0a` and candidate binary SHA-256 is
`3f44318bb83568b3e3a7e4853d7a8278c2f34ad63a4fb8a90f860d40213bc60e`.
The incremental build took 25.63 s, and the five suites passed in 6.80 s.
Spot checks had identical outputs, with the step going from 1.26 s to 1.19 s on
ChannelRouting and from 1.23 s to 1.16 s on zipcpu.

| Metric | Round 6 | Round 7 |
| --- | ---: | ---: |
| Solved | 852 | 868 |
| Solver timeouts | 148 | 132 |
| Hard timeouts / errors | 0 / 0 | 0 / 0 |
| Capped seconds | 2,980.85 | 2,945.96 |

The 10-worker paired run took 598.46 s wall. Round 7 gained 30 solves (Sage2
22, Samba 5) and lost 14 (Sage2 12), with no SAT/UNSAT disagreements and a
common-solved time ratio of 0.9938. Every recorded counter matched on all 838
common solves. The round 6 arm solved 852 here against 869 in its own run, so
the solve-count gain is host noise. Retained as an exact work reduction.

![Round 7 paired wall times on the fixed cohort](arena_solve_eqs_r7.png)

## Round 8: Skip the free-variable walk for binder-free arenas

`candidates()` checks every assertion for free bound variables before
extracting equations from it. The round 7 profile measured 11.2 s for this
check across the cohort, and the paired round 7 arm recorded 33.8 M
`ground-visits` on its common solves. QF_BV queries contain no bound
variables, so this walk can never reject anything for them.

`rewrite_arena` now records when a bound-variable node is allocated, and
`has_vars()` exposes that flag. `allocate()` is the only place the arena
inserts nodes. The flag is never cleared on rollback, which keeps it
conservative. When no such node exists, every term is closed, so
`candidates()` skips the walk. Quantified queries still run the walk with the
round 3 per-phase sharing bound. A new regression checks both cases: the QF
chain has zero visits, and the same chain with one quantified assertion has
2,600 bounded visits.

The candidate `arena_solve_eqs.cpp` blob is
`e41ec9f8f7a1173dccc2d6a7f027c2c5f5c5b734` and candidate binary SHA-256 is
`d08bfeb91d0459a0c1b1ccb33c4d524b6cae906cea7134cfd8a072500154c023`.
The five arena suites passed (`arena_rewriter` 6.31 s). The build wall time
was not separately timed this round.

| Metric | Round 7 | Round 8 |
| --- | ---: | ---: |
| Solved | 860 | 853 |
| Capped seconds | 2,989.97 | 3,010.40 |

The 10-worker paired run took 606.21 s wall. Round 8 gained 18 solves and
lost 25, with no SAT/UNSAT disagreements and a common-solved time ratio of
1.0039. On all 835 common solves, every counter except the removed
`ground-visits` matched exactly. The round 7 arm's own count moved from 868
to 860 between runs, so the 7-solve difference is within host noise. The
saving (about 0.4% of capped time) is too small to resolve at this noise
level. Retained as an exact work reduction.

![Round 8 paired wall times on the fixed cohort](arena_solve_eqs_r8.png)

## Round 9: Reuse the BV plugin's visited set

A per-plugin profile of the round 8 binary (20 workers, `-T:4`, all 1,000
cohort files) measured the following inside `candidates()`:

| Stage | Seconds |
| --- | ---: |
| `count_uses` | 39.3 |
| BV plugin `get_candidates` | 21.1 |
| occurs/leaf checks | 4.6 |
| Basic plugin | 2.5 |
| Other theory plugins | 2.4 |

The BV plugin spent 21.1 s producing only 408,290 candidates (the basic plugin
produced 9.76 M in 2.5 s). On Bouvier `vlsat3_g50` it took 0.26 s and produced
no BV candidates at all. For each side of each equation,
`bv_solve_eqs::get_candidates` built a fresh dense `node_set`, whose bit
vector is sized by the highest node index. Each equation therefore cleared
memory proportional to the whole arena, whatever the size of its walk. The
`sparse_node_set` comment in `arena_node_set.h` describes this hazard.

Round 9 keeps one scratch set in the plugin and clears it by erasing only the
nodes each walk marked. A scope guard also clears it when the walk is
cancelled. The traversal and candidates are unchanged. In a rerun of the
probe, BV plugin time fell from 21.1 s to 7.6 s with the same 408,290
candidates. The arith and finite-field plugins use the same pattern but
return immediately for bit-vector equations, so they are out of scope here.

The candidate `arena_solve_eqs_plugin.cpp` blob is
`e9a8d600dfcdbe61170b8e352fc97706d4e7ae88` and candidate binary SHA-256 is
`fd824a218f22e8a7b16475c1fe37b0adb6268dc34839212f21f03a3b387e18cd`.
The incremental build took 12.6 s, and the five arena suites passed in 6.7 s.

| Metric | Round 8 | Round 9 |
| --- | ---: | ---: |
| Solved | 855 | 851 |
| Capped seconds | 2,968.93 | 2,980.59 |

The 10-worker paired run took 601.13 s wall. Round 9 gained 19 solves and
lost 23, with no SAT/UNSAT disagreements and a common-solved time ratio of
0.9965. Every recorded counter matched on all 832 common solves. The saved
13.5 s of cohort CPU is below the paired run's solve-count noise. Retained as
an exact work reduction.

![Round 9 paired wall times on the fixed cohort](arena_solve_eqs_r9.png)

The third [full QF_BV CoZ3 run](https://github.com/Z3Prover/bench/actions/runs/53077172667)
(tag `arena-qfbv-solve-eqs-r9-2531a878`) was dispatched with
`perf/arena-solve-eqs` pinned to `2531a8782ae54da10006bb75298fda21d276b14c`,
using the same options as runs 1587 and 1588: `-T:5 -st model_validate=true
tactic.arena_solve_eqs=true`, Ramon `--limit-time 10`, 128 workers on
`rise-runner-2`.

### CoZ3 run 1589 (round 9)

The run produced [run 1589][1589] (report SHA-256
`fd7932a8707a4376e2b88e8e8f22238220d0b0ebbc0002114e80247ecd4de0de`). None of
the comparisons below have SAT/UNSAT disagreements.

| Comparison | Paired | Solved before → after | Gains / losses | Capped s before → after | Solved-time ratio |
| --- | ---: | --- | --- | --- | ---: |
| 1588 → 1589, full | 46,191 | 40,617 → 40,602 | +71 / −86 | 44,861.4 → 44,893.4 | 1.0061 |
| 1588 → 1589, cohort | 1,000 | 814 → 805 | +10 / −19 | 3,300.6 → 3,309.6 | 0.9997 |
| 1584 → 1589, full | 46,191 | 40,574 → 40,602 | +240 / −212 | 44,992.6 → 44,893.4 | 1.0306 |
| 1569 legacy → 1589, full | 46,191 | 41,040 → 40,602 | +427 / −865 | 42,634.9 → 44,893.4 | 1.0398 |

Rounds 7–9 are exact work reductions: every recorded counter matched their
baselines on the local cohort. The 15-solve difference from run 1588 (Sage2
+53/−66) therefore comes from runner timing, not from changed elimination
decisions. This run does not show the speedup of about 1% that the local
profiles measured. Against the original `solve-eqs-arena` baseline (run 1584),
the branch still solves 28 more, and the gap to legacy `solve-eqs` is 438.
Sage2 accounts for 714 of the 865 losses against legacy.

![CoZ3 run 1588 against run 1589 on the frozen cohort](arena_solve_eqs_coz3_r9.png)

## Round 10: Per-node ids in use counting

A section profile of `count_uses` on the round 9 binary (20 workers, `-T:4`,
all 1,000 cohort files, 8,524 calls) measured 40.0 s in total:

| Section | Seconds |
| --- | ---: |
| Edge arrays (CSR, atom and term ids) | 13.1 |
| Census DFS | 7.7 |
| Reachability matrix | 6.1 |
| Structural hashing | 5.4 |
| Candidate id lookup and buckets | 4.6 |
| Grouping and `max_occs` filter | 1.5 |
| Active-edge selection | 1.0 |
| Own-assertion uses | 0.5 |

The edge pass derived the child's atom id (`is_variable` plus a `u_map`
insert) and term id (`find` plus a `node_vector` lookup) once per incoming
edge, and stored both in two further per-edge arrays. Every child and root is
a numbered census node. Round 10 computes both ids once per node and reads
them through the edge's child position. This changes only the order of the
internal dense ids, which affects neither the totals, the buckets nor any
result. In the probe, the edge pass fell from 13.1 s to 10.0 s and
`count_uses` as a whole from 40.0 s to 34.2 s. A cheap `args_view` left no
worthwhile saving from caching children between the census and edge passes.

The candidate `arena_solve_eqs.cpp` blob is
`b91a0ebc7cc96e7705cd3826de784356a03b2ebf` and candidate binary SHA-256 is
`a7efdd78f3574d79c186f9d7e1d3efde04daf018fc34dbcb51e42b05ba1832c1`.
The incremental build took 12.8 s, and the five arena suites passed in 6.7 s.

| Metric | Round 9 | Round 10 |
| --- | ---: | ---: |
| Solved | 862 | 865 |
| Capped seconds | 2,978.50 | 2,974.88 |

The 10-worker paired run took 601.32 s wall. Round 10 gained 26 solves and
lost 23, with no SAT/UNSAT disagreements and a common-solved time ratio of
0.993. Every recorded counter matched on all 839 common solves. Retained as
an exact work reduction.

![Round 10 paired wall times on the fixed cohort](arena_solve_eqs_r10.png)

## Round 11: Sage2 diagnosis and cost-model ablation (negative)

Sage2 dominates the remaining gap to legacy `solve-eqs`: 714 of run 1589's
865 full-corpus losses against run 1569, and 127 of its 195 cohort losses.
This round sampled 16 of the 83 cohort Sage2 files that legacy solved in run
1569 but neither run 1589 nor the local round 10 arm solved. Each was run
locally with the round 10 binary at `-T:20`, in both modes.

* **Elimination counts mostly match.** Many files end with the same total
  as legacy. For example, `bench_2835` has 19 eliminations in legacy and
  2 arena plus 17 from a later legacy `solve-eqs` pass. It also has
  identical bit-blasted sizes (11,156 gates after canonicalization, 34,190
  guard bits, 8,037 SAT variables). Only the SAT search differs (87,529
  against 14,768 conflicts). `bench_6882` is an exception: there the arena
  plus the later pass eliminate 1,067 against legacy's 1,119, with 6
  cost rejections.
* **Only the normal form differs.** `(apply (then simplify propagate-values
  solve-eqs[-arena]))` on `bench_2835` yields goals of the same size that
  differ in two ways. The arena orders `bvadd` summands in its structural
  order (descending coefficients, constant last), where legacy puts the
  constant first with ascending coefficients. It also writes extracted bit
  tests as `(not ((_ bit2bool 7) x))`, where legacy writes
  `(= ((_ extract 7 7) x) #b0)`.
* **Re-parsing removes legacy's advantage.** Re-solving both printed goals
  with 3 seeds gave 11.0 s/timeouts for the legacy goal and 8.4–14.1 s for
  the arena goal. Rewriting the arena goal's bit tests to extracts changed
  nothing. The printed formulas are therefore not the cause. Legacy's
  in-process advantage depends on AST creation order, which the arena's
  canonical forms change.
* **The search is heavily seed-dependent.** Across 4 seeds, `bench_2835` took
  2.1–12.9 s in legacy and 13.0 s to a 20 s timeout in the arena.
  `bench_6882` took 1.1–3.3 s against 1.3 s to timeout. `bench_13495`
  reversed the pattern (legacy 3.0–18.2 s, arena 2.5–8.7 s).

The `bvadd` order is the arena BV rewriter's shared canonical form, used by
arena simplify and the certified sorting producers. It is outside this
solve-eqs campaign's change cone, and the re-parse test did not establish that
legacy order itself is faster.

The sampled losses with cost rejections (`bench_6882`, `bench_3608`,
`bench_16463`) ran much faster with `arena_solve_eqs_cost=false` (19.98 s→1.24 s,
7.18 s→1.79 s, 13.45 s→5.82 s). The harness gained an optional per-arm `--opt`, and
the same round 10 binary was paired against itself with and without the cost
model (10 workers):

| Metric | Cost model (default) | `arena_solve_eqs_cost=false` |
| --- | ---: | ---: |
| Solved | 867 | 846 |
| Capped seconds | 2,950.75 | 2,984.06 |

The 598.6 s paired run gained 39 solves (Sage2 28) and lost 60 (Sage2 48),
with no SAT/UNSAT disagreements and a common-solved time ratio of 0.9912.
Disabling the cost model is a net loss, so the default is retained and no
solver source changed this round.

![Round 11 cost-model ablation on the fixed cohort](arena_solve_eqs_r11.png)

## Campaign status

The campaign stops after round 11 because no sound, measurable improvement
remains within its scope.

* Against the original `solve-eqs-arena` (run 1584), the latest full CoZ3 run
  (1589, round 9) solves 40,602 against 40,574 (+240/−212), with no SAT/UNSAT
  disagreements. The round 6 run (1588) reached 40,617.
* Rounds 7–10 were exact work reductions. In local section profiles they
  removed about 11 s of free-variable walks, 13.5 s of BV candidate
  extraction, 5.8 s of use counting and the round 7 hashing work across the
  1,000-file cohort. Every counter matched, but these savings of about 1% are
  below the noise of both the cohort and CoZ3.
* The remaining `candidates()` and `count_uses` sections are each under
  about 10 s per cohort pass.
* The gap to legacy `solve-eqs` (438 in run 1589) is mostly Sage2. Round 11
  ties it to seed-sensitive SAT search on circuits of equal size, and to the
  arena BV rewriter's canonical forms rather than to elimination decisions.
  Aligning those forms (`bvadd` summand order, bit tests as `bit2bool`) would
  change shared arena simplify and certified sorting behavior. It needs its
  own campaign with proof and producer validation, not a solve-eqs change.
* Disabling the cost model, the one parameter-level option the Sage2 sample
  suggested, lost 21 cohort solves.

## Other arena features: elim-unconstrained and linear equations

This follow-up checks the two other arena preprocessing features against their
legacy counterparts. Work is on branch `perf/arena-features`.

| Feature | Switch | Legacy counterpart |
| --- | --- | --- |
| `elim-unconstrained-arena` | `tactic.arena_elim_uncnstr=true` | `elim-uncnstr` |
| Arena linear forms (`arena::linear_bv`) | `rewriter.arena_linear=true` (pipeline only); new `arena-linear` step | `bv-canonical-sums` |

### Symmetric cohort

The solve-eqs cohort was selected on legacy run 1569's solves, which biases
it toward legacy: a first four-arm run there put legacy 48–136 solves ahead
of every arena arm. The feature cohort in `build\arena-features` is therefore
symmetric: a seeded sample of 1,000 of the 4,208 files that at least one of
runs 1569/1578/1584/1586/1589 solved, and that took more than 2 s in at least
one of them. All local runs use `-T:5`, a 10 s hard timeout, 10 workers and
`model_validate=true`. Capped time is `min(t, 5)` over all 1,000 files.

### elim-unconstrained-arena: parity

On spear/samba losses, the arena and legacy outputs were identical up to the
names of fresh constants. The arena's LIFO worklist created `k!N` in reverse
order, which changes the bit-blaster's variable order. Commit `34c1566b`
seeds the worklist in the legacy rewriter's order (assertions in order,
post-order, arguments left to right) and drains it FIFO. The output then
differs from legacy in 5 lines, and the `query_order` regression fails
without the fix. Many spear files are bimodal across seeds (about 3.6 s vs
5.5 s), so both orders fall within noise:

| Arm | Solved | Capped s | vs legacy | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Legacy | 815 | 2,660.5 | — | — |
| Arena elim, LIFO | 818 | 2,611.6 | +45/−42 | 0.989 |
| Arena elim, legacy order | 812 | 2,666.0 | +46/−49 | 0.996 |

![elim-unconstrained-arena against legacy on the feature cohort](arena_features_elim.png)

Full-corpus CoZ3 runs at `34c1566b` (46,191 files) confirm parity:

| Run | Configuration | Solved |
| --- | --- | ---: |
| [1590] | legacy | 41,006 |
| [1591] | `tactic.arena_elim_uncnstr=true` | 41,014 |

Run 1591 gains 250 and loses 242 against 1590 (Sage2 +143/−131, samba
+71/−77), with no SAT/UNSAT disagreements. The common-solved time ratio is
1.0035 and capped time differs by 0.13%. For scale, legacy runs 1569 and 1590
at different revisions differ by +123/−157. On the feature cohort, CoZ3 gives
legacy 787 and elim 777 solves (+52/−62, ratio 0.991).

### Linear equations in the arena pipeline: behind legacy

| Arm | Solved | Capped s |
| --- | ---: | ---: |
| Legacy | 818 | 2,651.6 |
| `qfbv.preamble.arena_pipeline.enabled=true` | 676 | 3,022.5 |
| Pipeline with `arena_linear=true` | 670 | 3,051.9 |

The pipeline gains 75 and loses 217 against legacy, 200 of the losses in
Sage2. Linear forms inside the pipeline are neutral (+49/−55). On 24 Sage2
losses at `-T:10`, legacy solves 24 (median 0.7 s), the pipeline 4, and the
pipeline with `max_occs=2` 8. In `bench_2957`, the pipeline's unbounded
solve-eqs substitutes word-level concat definitions that legacy keeps
(`max_occs=2`). elim-unconstrained then eliminates nothing (legacy: 40), gates
grow from 23,823 to 33,367, and the printed goal doubles in size. The
pipeline stays off by default. Linear forms are instead measured as a
standalone preamble step.

![arena-pipeline against the legacy preamble](arena_features_pipeline.png)

### Standalone `arena-linear`: parity after four fixes

`arena-linear` runs `arena::linear_bv` on the goal's ground, quantifier-free
formulas. It is a preamble scope placed before canonical sums, off by default
(`tactic.qfbv.preamble.arena_linear.enabled`). The measured arm enables it
and disables canonical sums (`...canonical_sums.enabled=false`).

Each file below was diagnosed by diffing
`(apply (then <preamble> arena-linear))` against
`(apply (then <preamble> bv-canonical-sums))`.

1. **Sum shape and leaf order.** The pipeline planner builds left-nested
   binary chains, so hash-consing reuses prefixes, and orders leaves by query
   traversal. Canonical sums emits flat n-ary sums with leaves in original
   AST-id order, and `max-bv-sharing` then chooses the association. For
   imported terms the arena node index is the AST id. The new
   `arena_linear_legacy_shape` option orders leaves by the caller's original
   ids and builds flat n-ary sums. With it, `Sage2/bench_9254` becomes
   byte-identical to canonical sums and drops from 8.3 s to 0.29 s.
2. **Term creation order.** `rewrite_arena::mk_app` creates real ASTs, so
   planning in the goal's manager shifted the ids and the recycled free ids
   that later steps order by. `bench_3521` had identical printed output but
   took 5.7 s against 0.4 s. Like canonical sums' guard, the step now plans in
   a private manager. It translates back only the accepted result, with leaf
   keys mapped to the original ids.
3. **Guard.** The analytic per-root gate estimate kept one root's old form in
   `bench_9422`, and accepted rewrites that legacy's bit-blast guard rejects in
   `bench_17237` and `bench_15501` (exact: 24,973→25,417 gates; estimate:
   240,097→68,065). Under the legacy shape the decision is now for the whole
   goal, and the standalone step uses `arena_linear_exact_guard` by default,
   without the node and form-entry caps. All three files match legacy again
   (about 1.1 s instead of timeouts).
4. **Overhead.** The exact guard blasted every root. Over a 60-file sample the
   step cost 13.6 s against 10.1 s for canonical sums, and spear files paid
   about 0.2 s each. The guard now blasts only changed roots, as
   `mark_roots` does, and goals without `bvadd`/`bvsub` skip the translation.
   The step now costs 10.2 s against 9.97 s.

The pipeline keeps its existing defaults, and all new behavior is behind these
parameters.

| Binary | Legacy | Arena-linear | vs legacy | Capped s (legacy → arena) |
| --- | ---: | ---: | ---: | --- |
| `lin1` (pipeline shape) | 803 | 633 | +55/−225 | 2,734.6 → 3,265.8 |
| `lin2` (fix 1) | 814 | 793 | +42/−63 | 2,719.8 → 2,617.1 |
| `lin3` (fixes 1–3) | 803 | 787 | +23/−39 | 2,751.3 → 2,818.9 |
| `lin3`, repeat | 813 | 798 | +21/−36 | 2,696.3 → 2,757.2 |
| `lin4` (fixes 1–4) | 811 | 810 | +27/−28 | 2,637.7 → 2,668.5 |

Several Sage2 files are nondeterministic with the same binary and options.
Legacy `bench_9733` took 1.1 s, then a timeout, then 1.1 s. So single-run
differences of 20–30 files in either direction are noise: the two `lin3`
runs differ by +35/−25 on legacy alone. The consistent `lin3` gap came from
the overhead that fix 4 removes. `lin4` is at parity (810 vs 811), with a
common-solved time ratio of 1.020.

![arena-linear, first version, against canonical sums](arena_features_linear1.png)
![arena-linear with the legacy shape against canonical sums](arena_features_linear.png)

CoZ3 runs of `arena-linear` in place of canonical sums are dispatched at
`105cd721` (fixes 1–3) and `bccc9239` (fixes 1–4).

[1569]: https://github.com/Z3Prover/coz3/blob/main/run-1569-arena-qfbv-simplify-6c9e7201-stats.md
[1578]: https://github.com/Z3Prover/coz3/blob/main/run-1578-arena-qfbv-arena-simplify-a09f1133-stats.md
[1583]: https://github.com/Z3Prover/coz3/blob/main/run-1583-arena-qfbv-arena-simplify-solve-eqs-stats.md
[1584]: https://github.com/Z3Prover/coz3/blob/main/run-1584-arena-qfbv-solve-eqs-arena-stats.md
[1587]: https://github.com/Z3Prover/coz3/blob/main/run-1587-arena-qfbv-solve-eqs-r3-0e2fd131-stats.md
[1588]: https://github.com/Z3Prover/coz3/blob/main/run-1588-arena-qfbv-solve-eqs-r6-56b7fedd-stats.md
[1589]: https://github.com/Z3Prover/coz3/blob/main/run-1589-arena-qfbv-solve-eqs-r9-2531a878-stats.md
[1590]: https://github.com/Z3Prover/coz3/blob/main/run-1590-arena-qfbv-features-legacy-34c1566b-stats.md
[1591]: https://github.com/Z3Prover/coz3/blob/main/run-1591-arena-qfbv-features-elim-uncnstr-arena-34c1566b-stats.md
[sea]: https://github.com/seahorn/sea-mlir/blob/b0cfe0524f2cda6f6e144f7e7871fcf24f5e33cc/lib/Expr/ArenaSolveEqs.cpp#L709-L831
[sea-cost]: https://github.com/seahorn/sea-mlir/blob/b0cfe0524f2cda6f6e144f7e7871fcf24f5e33cc/lib/Expr/ArenaSolveEqs.cpp#L943
