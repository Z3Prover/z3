# Arena build and validation profile

Update this report before **every push to `arena`**. Preserve dated measurements,
identify the validated source, refresh the visualization and record both
implemented improvements and remaining bottlenecks. A passing scoped test or
cached proof is not evidence that a complete fresh campaign passed.

## Measurement conventions

Times are elapsed seconds unless stated otherwise, not CPU-seconds. Proof
closures are complete, but their modules may reuse valid checked caches.
Parallel worker durations must not be added as if they were sequential wall
time. Report failed attempts separately from successful gates.

The measurements below use the native Linux checkout and caches, F*
2026.12.06, the pinned checkout-built Z3 proof backend, and GCC 15. Native C++,
F*/SMT and control-compilation pools share an eight-worker ceiling. Compiler,
source and binary identities are recorded in the associated replay/provenance
receipts; Windows CRLF bytes are not substituted for canonical Git/native bytes.

`arena_unit_tests/run.py` writes `<log>.timing.json` for logged commands, including
nonzero exits. Each sidecar records the program, UTC start, monotonic elapsed
time and return code. This separates future verification, Cherry extraction
and C compilation measurements instead of attributing their combined time to
one component. A cached preparation's saved verification time describes the
original successful gate, not the current cache lookup.

## Completed local validation: 2026-12-14, fourth integration

Validated source: `4f3f402776b64437bc67e34e2e56cda27ffdbc0d`.
Fixed incoming tips: arena1 `803eebe84`, arena2 `4e9e8c79b`,
arena3 `78083696f`, arena4 `159a6ecf4`.
Result: **652 ACCEPT, 489 PARTIAL, 4 unsupported, zero REJECT**.
The 32 measured gains are 20 PB, ten sequence and two absolute-value rows,
not the sum of incoming branch snapshot totals. All 2915 runtime/harness
tests passed with four skips; all 2087 independent compiled controls passed.
Round 106 preserves all 105 prior measured dictionaries exactly. All 358
replay/checker source hashes and 84 producer/source/artifact hashes were attested
against canonical Git/native bytes.

The integration lock was acquired at **22:18:14.750 UTC**. The final
supplementary proof/fixture gate completed before report generation at
**23:10:06 UTC**. Thus local integration/validation took approximately
52 minutes, including merging, diagnostics, failed experiments and overlap.
Publication occurs after this report snapshot; no predicted deployment
duration is included in the fourth-round measurements.

### Successful gates and explicitly nested subphases

| Phase | Seconds | Scope and cache interpretation |
|---|---:|---|
| Producer verification | 36.49 | Complete 62-source closure, four workers, valid warm cache; not 62 cold proofs |
| Genuine producer regeneration | 34.42 | Full generation; 21 files transferred; 84 provenance hashes checked |
| Native CMake configure | 1.32 | Canonical Linux sources; genuine metadata gate |
| Native incremental build | 40.99 | Release shell, test-z3 and libz3; four workers |
| Eight affected native suites | 0.12 | Includes the new certified PB producer suite |
| Full native `/a` suite | 97.50 | Four workers; its one proof-checker dump was archived outside the source tree |
| Producer-builder regressions | 0.24 | All 18 passed on the canonical regenerated snapshot |
| Focused harness regressions | 6.17 | All 32 timing, dependency, mirror, registration and scoped-acceptance tests |
| Production proof gate | 583.43 | Complete 307-source closure; four workers; scheduler itself reported 576.58 s |
| Supplementary theory/test gate | 1610.21 | Complete 232-source closure; all 35 sources outside production included |
| Supplementary static/theory fixtures | 325.16 | All 47 roots; same main cache, subsequent to the supplementary closure |
| Private control-cache production preparation | 42.82 | Physical snapshot of 380 valid checked files, followed by genuine 307-source validation |
| Private fixture-theory preparation | 55.82 | Complete 308-source fixture dependency closure |
| Private static fixture preparation | 418.33 | All 39 immediate replay fixtures; separate cache and output from the legacy gate |
| Main independent control library | 91.88 | Fresh verify/extract/compile and all 1699 main runtime controls |
| Final native matrix extraction | 2.94 | All 1145 rows |
| Full Pulse campaign | 366.48 | Includes the following three subphases; do not add them again |
| Of which: all fixture verification | 200.36 | Warm static fixtures plus the changed full-matrix fixture |
| Of which: changed matrix fixture alone | 182.37 | Nested within the preceding verification row |
| Of which: Cherry extraction | 32.54 | Timed independently from verification and GCC |
| Of which: validation-library GCC | 124.25 | O1 with explicit sibling/tail-call optimization; native release flags unchanged |
| Runtime/harness unittest process | 5.41 | 2915 tests, four skips; runner reported 5.226 s internally |
| Required CLI/Python smoke process | 0.19 | Native sat/model, CLI help and build-rooted native Python |
| Report generation and transfer | 16.77 | Source-byte attestation, preserved history and six generated assets |
| Visual-report regressions | 0.31 | 13 tests; one optional browser-dependency skip |

The other five independent library task durations were 67.21 s (25 field),
66.30 s (20 set), 65.62 s (191 BV), 52.72 s (83 array) and 51.87 s (69 PB).
These tasks overlap in a four-worker pool and include verification, extraction,
compilation and runtime controls; their durations are not additional serial
round time. No compiled control binaries were reused in this integration.

### Timing visualization

Each bar is one measured gate's elapsed time. Some gates overlap, and
warm preparation repeats genuinely validated work in a separate cache;
this is **not a partition of the round clock or a CPU utilization chart**.
The Pulse bar includes its own verification/extraction/compiler subphases.

```mermaid
xychart-beta
    title "Fourth integration - selected elapsed gate times"
    x-axis ["Producer proof", "Generation", "Native build", "Native all", "Production", "Legacy theory", "47 fixtures", "Private fixtures", "Main controls", "Full Pulse"]
    y-axis "Seconds (overlapping gates)" 0 --> 1700
    bar [36.49, 34.42, 40.99, 97.50, 583.43, 1610.21, 325.16, 418.33, 91.88, 366.48]
```

The supplementary theory gate remains the largest measured local gate:
**26m50s**, versus 41 s for native incremental compilation. More native
compiler workers cannot remove this proof critical path. During its tail,
one observed `Z3.Document.SoundnessTests` F* process consumed approximately
one CPU and 2,829,728 KiB RSS (about 2.70 GiB); this is a sample, not a peak.
Do not attribute the entire legacy gate to this module or entirely to SMT.

### Fresh supplementary declaration hotspots

These modules' checked artifacts were written during this successful legacy
gate. The listed declaration times include typechecking and normalization,
not only solver time. Cached profile text is not used as a claim about a
later warm run.

| Declaration | Seconds |
|---|---:|
| `Z3.Proof.CheckerTests.focused_arithmetic_rewrite_checked` | 285.854 |
| `Z3.Quantifier.NnfReplayTests.c2_epsilon_certified` | 106.713 |
| `Z3.Document.SoundnessTests.nonnegative_integer_products` | 88.547 |
| `Z3.Arith.Integer.DivisionSoundnessTests.d1_positives` | 87.850 |
| `Z3.Arith.Integer.DivisionSoundnessTests.d2_certified` | 70.271 |
| `Z3.Document.SoundnessTests.nonpositive_integer_products` | 69.190 |
| `Z3.Document.SoundnessTests.both_nonpositive_integer_products` | 63.552 |

Source/interface changes, including canonical absolute-value semantics, cause
legitimate revalidation. A complete gate containing warm modules is neither a
fully cold build nor a zero-cost cache hit. The final Pulse campaign also
differs from the prior 167.80 s warm campaign: its changed matrix fixture
needed 182.37 s, versus the previous campaign's 19.41 s for all fixture
verification. GCC used 124.25 s versus 110.54 s on a smaller prior source.
These are different inputs/cache states, not controlled compiler regressions
or solver-speed comparisons.

### Accepted fix and rejected experiments

The new sequence equality producer exposed a timeout in the existing
`controls_search` conjunction. Both complete producer attempts failed:
35.12 s initially and 32.94 s after constructing flatter request records.
Flattening did not solve the goal and was reverted.

A local `norm [nbe; delta; iota; zeta; primops]` followed by ordinary SMT
proves the identical conjunction. NBE followed only by `trivial` failed:
abstract machine-integer operations/zero remained in the reduct. The
successful whole-module isolated probe took 46.17 s. A matched private
prefix, differing only in the proof tactic, produced:

| Proof strategy | Elapsed seconds | Outcome |
|---|---:|---|
| Original `assert_norm` | 18.82 | SMT timeout; declaration 17.935 s |
| Goal-local NBE then SMT | 30.23 | Passed; declaration 29.179 s |

This is **timeout-to-pass evidence, not a performance speedup**. It preserves
every positive/malformed search assertion, the original contracts, fuel and
resource limits. It does not enable global NBE; the previous round's rejected
global-NBE experiment remains rejected. Genuine complete producer verification,
generation and native validation followed the committed local fix.

An early 18-test producer-builder probe on the Windows-mounted, not-yet-
regenerated snapshot failed six provenance guards in 3.80 s. It was not used
as evidence. After genuine regeneration, the canonical Linux run passed all
18 in 0.24 s. Physical CRLF/stale metadata are not bypassed by editing hashes.

The previously measured **44.9% compiler-CPU reduction** for O1 plus explicit
tail-call optimization remains a controlled third-round result, not a newly
remeasured fourth-round percentage. The policy was retained for replay/control
libraries, with actual flags in receipts; all six fresh libraries and the
full native matrix passed. Native solver/producer release flags are unchanged.

### What to improve next, by ownership

| Owner | Evidence and concrete next work |
|---|---|
| Build orchestration | The legacy gate and private controls ran independently with four workers each, separate caches and separate log/output directories. Keep this overlap, but measure a staged handoff of already verified fixture caches after writers finish to avoid repeating 39 fixture roots in two caches. Retain genuine complete-closure validation and digest checks; never copy into an active writer's cache or force a stamp. |
| Build orchestration | Record cache-hit/miss reasons and critical-path module durations. Prioritize costly ready modules using measured dependency paths rather than lexicographic order, and measure startup-saving batches without delaying newly ready dependencies. |
| F* source | Target the 286 s focused arithmetic test, epsilon certificate and repeated product/division ground checks. Factor shared closed inputs and reusable normal forms; split independent computational assertions into small proved pieces while retaining all assertions and explicit semantic links. Stable interfaces can limit legitimate invalidation breadth. |
| F* source | Apply normalization locally and measure it. The search fix needs ordinary SMT for opaque machine-integer facts; neither request flattening nor NBE-only discharge worked. Do not copy its tactic blindly to the document/product tests. |
| F* system | Expose dependency loading, normalizer, typechecker, SMT, extraction, wall/CPU/RSS and cache telemetry separately. The CPU-heavy single-module tail warrants investigating normalizer sharing, proof-irrelevant refinement expansion and safe intra-module parallelism; these are investigation targets, not diagnosed bugs or promised speedups. |
| F* system | Investigate verified normalization support for abstract machine-integer constants/operators and signature-scoped artifact fingerprints. Preserve semantic/provenance checks; opaque reduction and cache invalidation are not reasons to admit goals or trust stale implementations. |

Fourth-round evidence is retained under `/root/arena-pilot-round4` and its
`-retry1`/`-retry2` siblings, `/root/arena-seq-profile-round4`,
`/root/arena-replay-round4`, `/root/arena-fixtures-round4` and
`/root/arena-controls-round4`. Failed and superseded attempts were retained.

For completeness, the previous completed third-round publication was verified:
publisher `49405191606` took 65 s; exact CoZ3 commit
`2eadf370e7b18c354a09c163b1a26516c606ed87` deployed in Pages run
`49405512384` (97 s build, 48 s deploy). All three exact live asset hashes
matched. These are **prior deployment measurements**, not fourth-round timings.

## Completed baseline: 2026-12-14, second integration

Published revision: `fdf18584861cde2074355cb7aab16a8b4fdb0a6c`.
Validated source: `bf9a128d7`.
Result: **595 ACCEPT, 546 PARTIAL, 4 unsupported, zero REJECT**;
2595 runtime/harness tests completed with 4 skips; all 1634 independent
compiled controls passed. Native, producer and complete affected proof gates
passed. The progress report retains all 92 earlier measured rounds.

The round ran from 19:05:22.147 UTC to 20:37:41.781 UTC: **92m19.63s
end to end**. This includes merges, diagnostics, failed/superseded attempts,
orchestration and GitHub deployment; it is not the native build duration.

### Successful local gate measurements

| Phase | Seconds | Scope and interpretation |
|---|---:|---|
| Producer proof verification | 45.40 | Complete 58-source closure; four workers; warm cache |
| Genuine producer regeneration | 39.17 | Full generation; 78 provenance entries checked |
| Native incremental build | >=48.45 | Final Ninja command timeline ends at 48,445 ms; full CMake/frontend elapsed was not captured |
| Native regression suites | 0.23 | Seven affected suites; four workers |
| Production proof verification | 193.03 | Complete 295-source closure; successful measured gate, not a later cache-hit time |
| Additional theory/test verification | 1281.53 | Complete 231-source closure; 34 sources outside production; eight workers |
| Static/theory fixture preverification | 208.06 | 42 roots; corrected main control fixture subsequently reverified |
| Final native matrix extraction | 2.84 | All 1145 rows |
| Final full Pulse campaign | 376.51 | Includes the following verification subphase; do not add it again |
| Of which: F* fixture verification | 159.80 | Includes the generated full-matrix fixture and static replay roots |
| Remaining full-campaign time | 216.71 | Extraction, C compilation, preparation and runtime overhead; not individually timed in this baseline |
| Independent main compiled controls | 101.11 | Reverify, Cherry extraction, GCC build and 1394 runtime checks |
| Runtime/harness unittest process | 3.49 | 2595 tests, 4 skips |
| Report generation and transfer | 14.51 | Source-byte attestation; six report/visual artifacts |
| Visual-report tests | 0.30 | 13 tests, one optional browser-dependency skip |

The other 240 independent controls reused unchanged compiled libraries and
were rerun successfully. Their earlier compilation/control task times were
87.50 s (finite field), 86.58 s (finite set), 88.77 s (BV), and 64.95 s
(array), with overlap in a four-worker pool. The final reuse receipts
explicitly distinguish reuse from compilation.

### Where the recorded successful gate time went

This pie covers approximately **37m46s of selected successful local gates**.
It excludes the incompletely timed native build, earlier failed/repeated
attempts, original compilation of reused controls and deployment. It is not
a partition of the 92-minute round clock or a CPU utilization chart.

```mermaid
pie showData
    title Second integration - recorded successful local gates (seconds)
    "Additional theory/test closure" : 1281.53
    "Static/theory fixtures" : 208.06
    "Production proof closure" : 193.03
    "Full Pulse campaign" : 376.51
    "Independent main controls" : 101.11
    "Producer verification and generation" : 84.58
    "Extraction, tests and reports" : 21.37
```

The additional theory/test closure alone accounts for about **57%** of this
recorded subtotal. Native incremental compilation is not the main measured
bottleneck. The full campaign's 216.71-second residual is substantial, but
the old measurements do not identify how much belongs to extraction versus
GCC; command sidecars address that attribution gap.

### Fresh declaration-level hotspots

These are F* `process_one_decl` profile times from the fresh legacy-test
verification in this baseline. They include declaration typechecking and
normalization, not exclusively SMT solving, and are not additive to the
closure time above.

| Declaration | Seconds |
|---|---:|
| `Z3.Document.SoundnessTests.nonnegative_integer_products` | 62.277 |
| `Z3.Arith.Integer.DivisionSoundnessTests.d2_certified` | 62.000 |
| `Z3.Document.SoundnessTests.positive_integer_products` | 55.796 |
| `Z3.Document.SoundnessTests.nonpositive_integer_products` | 53.547 |
| `Z3.Arith.Integer.DivisionSoundnessTests.d1_positives` | 50.687 |
| `Z3.Document.SoundnessTests.both_nonpositive_integer_products` | 46.947 |
| `Z3.Document.SoundnessTests.negative_integer_products` | 46.380 |
| `Z3.Document.SoundnessTests.both_negative_integer_products` | 45.190 |

CPU-active normalization was observed in the document and division test
modules. Inspect the computational fixtures and unfolding before treating
these as SMT search problems. Cached F* output can replay old profile lines;
do not sum replayed profiles or infer current proof velocity from them.

### Improvements already implemented

| Improvement | Evidence | Classification |
|---|---|---|
| Explicit overflow packet bindings | 83.823 s -> 0.820 s | Successful fresh declaration verifications; same contract |
| Factored ternary soundness reasoning | 293.693 s -> 3.718 s | Successful fresh declaration verifications; same contract |
| Explicit NAND packet bindings | 25.374 s -> 0.626 s | Successful fresh declaration verifications; same contract |
| Explicit modular-idempotence steps in `lemma_difference_sem` | 92.975 s timeout -> 1.826 s isolated pass, followed by complete production validation | Timeout recovery, not a successful-before speed comparison |
| Shared closed double-complement fixture | Removes the observed repeated normalization timeout while retaining malformed-factor controls | Computational factoring, not weakened rejection coverage |
| Native Linux source/cache staging | Byte-checked mirrors and warm checked files reused | Avoids Windows-mounted proof/dependency I/O; no fabricated speedup ratio |
| Early independent control checks and disjoint IDs | Detects stale width bounds and rejects registration collisions before publication | Avoids completing campaigns with already-known invalid fixtures |

No admissions, weakened contracts/provenance or general resource-limit
increases were used. Overflow/NAND local limits were reduced from 200 to 20.
The first integration's 1142.88-second producer closure and this baseline's
45.40-second warm closure have different cache states and source counts;
they are **not** a controlled proof-speed comparison.

### Retries and deployment

The finite-field timeout, stale concat-width negative control, and a
stale checked-file extraction rejection required diagnosis or retries.
One full campaign was stopped after its fixture was proven obsolete;
only the later complete successful replay supports the published counts.
Their complete elapsed costs were not all captured and are not invented here.

The publisher job took 70 s. Downstream Pages build and deploy jobs took
92 s and 139 s respectively, with additional scheduling/orchestration time.
All three live HTTP assets matched the published Git blobs and SHA256 hashes.
Deployment latency is tracked separately from local build/verification work.

## Validated integration: 2026-12-14, third round

Merged source: `7e1c382d7`; fixed incoming tips are `arena1` `50395a2a6`,
`arena2` `eaf9564e8`, `arena3` `7c1de664e`, and `arena4` `382be9701`.
The first complete combined validation passed at `a8c0b1782`:
**620 ACCEPT, 521 PARTIAL, 4 unsupported, zero REJECT**; all 1837
independent controls passed, and the runtime/harness suite completed
2743 tests with 4 skips.
Final validated source:
`e5bafc831753936610e745bd1ac5e924d38a43ce`.
Its complete optimized campaign retained those outcomes and test counts.
All 352 replay/checker source hashes matched committed Git bytes; round 100
preserves all 99 preceding round dictionaries exactly. The native C++ build
receipt identifies `a8c0b1782`: the later change only affects validation
compilation/profiling, and an exact Git diff confirmed unchanged native and
F* proof sources.

The integration started at 20:39:49.199 UTC; the final Pulse stamp is
22:00:17.125 UTC, **80m27.93s later**. This includes merging, proof work,
diagnostics, optimization experiments and orchestration. The immediately
following runtime suite, report generation and deployment are separate;
publication is verified after the push, not predicted in this report.

| Phase | Status / measured seconds |
|---|---|
| Complete 60-source producer verification, four workers | Passed, 56.90 s |
| Genuine full producer regeneration | Passed, 42.54 s; 80 provenance entries |
| Complete merged 303-source production proof closure, four workers | Passed, 526.59 s verification; 531.25 s outer preparation |
| Native CMake configure, four-worker build, seven affected suites | Passed, 2.58 s / 51.15 s / 0.36 s |
| Complete 232-source additional theory/test closure, four workers | Passed, 1692.05 s; includes 35 sources outside production |
| Static fixtures and changed theory regression modules, four workers | All 45 roots passed, 399.40 s |
| Isolated control prerequisite validation | Passed: copied-cache 303-source production gate/setup 51.79 s; complete 304-source fixture-theory closure 52.39 s; 37 static fixture roots 336.51 s |
| Complete native matrix extraction | Passed, 3.41 s; all 1145 rows |
| Initial complete full Pulse campaign, `-O2` | Passed, 521.49 s: fixture verification 210.41 s, Cherry extraction 43.74 s, GCC compilation 257.66 s; remaining time includes preparation and runtime |
| Initial runtime/harness suite | Passed, 2743 tests with 4 skips; process 4.77 s |
| Independent compiled controls | All 1837 passed; five groups freshly verified, extracted and compiled |
| Final committed-source native matrix extraction | Passed, 3.57 s; all 1145 rows |
| Final complete full Pulse campaign, `-O1` + explicit tail calls | Passed, 167.80 s: fixture verification 19.41 s, Cherry extraction 27.29 s, GCC compilation 110.54 s |
| Final runtime/harness suite | Passed, 2743 tests with 4 skips; process 4.36 s |
| Basic SMT solving, CLI help and native build-rooted Python | Passed, 0.46 s |
| Report generation, hash attestation and transfer | Passed, 15.45 s; six artifacts, all 99 historical rounds retained |
| Visual-report tests | Passed, 13 tests with one optional browser-dependency skip; unittest 0.25 s |

Producer verification and production verification use separate caches with
four workers each, within the eight-worker ceiling. After the native build,
spare workers validated a copied private cache and completed all controls
without waiting for the unrelated long-running legacy proof tests. The full
replay then reused that validated private cache; the main proof cache retains
one writer. Copying checked files does not establish validity: the private
complete-closure gates ran before using them.

The final 167.80-second campaign is not a controlled 521.49-to-167.80
compiler-only comparison: verified fixture-cache reuse reduced verification
from 210.41 s to 19.41 s, and extraction ran under different conditions.
The matched compilation experiment below isolates compiler CPU savings.

### Instrumented overlap timeline

The timeline shows elapsed phases in UTC, not summed CPU work. Producer
verification and the initial 303-source production gate predate command
sidecars and appear in the table rather than with invented start times.
Diagnostics and orchestration gaps are not represented as solver work.
The initial replay-proof start is derived from its measured duration and
the immediately following extraction start; a shared graph-log filename
was overwritten by the parallel static-fixture scan, not reused as timing
evidence. Proof caches and checker outputs remained separate.

```mermaid
gantt
    title Third integration - instrumented local phases (UTC)
    dateFormat YYYY-MM-DDTHH:mm:ss
    axisFormat %H:%M
    section Native
    Configure build and seven suites :done, n1, 2026-12-14T21:06:09, 54s
    section Parallel proofs and controls
    Additional theory and tests 232 sources :done, p1, 2026-12-14T21:06:45, 1692s
    Main static fixtures 45 roots :done, p2, 2026-12-14T21:34:57, 399s
    Private production proof 303 sources :done, p3, 2026-12-14T21:22:14, 48s
    Private fixture theory 304 sources :done, p4, 2026-12-14T21:23:04, 52s
    Private static fixtures 37 roots :done, p5, 2026-12-14T21:23:56, 337s
    Five control compilation chains :done, p6, 2026-12-14T21:29:36, 149s
    section Initial full replay
    Fixture verification :done, b1, 2026-12-14T21:32:57, 210s
    Cherry extraction :done, b2, 2026-12-14T21:36:27, 44s
    GCC O2 :done, b3, 2026-12-14T21:37:11, 258s
    section Final committed source
    Cached fixture verification :done, f1, 2026-12-14T21:57:37, 19s
    Cherry extraction :done, f2, 2026-12-14T21:57:57, 27s
    GCC O1 with tail calls :done, f3, 2026-12-14T21:58:24, 111s
```

### Fresh third-round proof hotspots

These are declaration typechecking/normalization times from the newly
verified document/division test modules, not exclusively SMT time:

| Declaration | Seconds |
|---|---:|
| `Document.SoundnessTests.nonnegative_integer_products` | 84.315 |
| `DivisionSoundnessTests.d2_certified` | 84.063 |
| `Document.SoundnessTests.nonpositive_integer_products` | 76.007 |
| `Document.SoundnessTests.integer_constant_product_certified` | 75.184 |
| `DivisionSoundnessTests.d1_positives` | 74.222 |
| `Document.SoundnessTests.positive_integer_products` | 68.521 |
| `Document.SoundnessTests.both_nonpositive_integer_products` | 55.242 |
| `Document.SoundnessTests.negative_integer_products` | 51.958 |

The complete additional closure remains the longest measured proof gate,
at 28m12.05s. Its four-worker schedule, updated dependencies and workload
differ from the baseline's eight-worker run; these declarations are not
a controlled regression comparison. CPU-active fixture normalization was
also observed in `ArenaArithTests`. More compiler workers cannot shorten
one serial declaration normalization or one large GCC translation unit.

### Compiled-control attribution

These are elapsed group task times, with up to four groups overlapping.
All runtime results matched the expected positive/negative outcomes.

| Group | Controls | Verification | Cherry extraction | GCC compilation | Complete task |
|---|---:|---:|---:|---:|---:|
| Main | 1534 | 2.54 s | 12.75 s | 97.83 s | 113.75 s |
| Finite field | 25 | 2.20 s | 10.38 s | 70.75 s | 83.64 s |
| Finite set | 20 | 2.36 s | 10.45 s | 69.47 s | 82.58 s |
| BV | 191 | 2.27 s | 10.48 s | 71.95 s | 85.03 s |
| Both array implementations | 67 | 2.20 s | 8.14 s | 56.42 s | 66.81 s |

GCC accounts for about **86%** of the main group's elapsed chain, versus
about 2% for verification. This measured compilation hotspot motivated the
following bounded experiment, not higher SMT limits. Do not sum group
durations as campaign wall time.

### Adopted validation-library compilation improvement

The replay harness now compiles validation libraries with
`-O1 -foptimize-sibling-calls`, retaining C11, PIC, shared-library mode and
`CHERRY_DEBUG`. Explicit sibling-call optimization preserves tail-call
optimization rather than relying on the higher optimization level.
Requested compiler flags are recorded in `results.json`.
**Native solver/producer release build flags are unchanged.**

Two concurrent fresh compiles used the identical verified main-control C
source, GCC 15 and identical remaining flags/includes. Both resulting
libraries passed all 1534 main controls:

| Matched main-control compilation | `-O2` | `-O1` + explicit tail calls |
|---|---:|---:|
| Elapsed seconds | 81.92 | 45.40 |
| Child user + system CPU-seconds | 81.41 | 44.84 |
| Peak RSS, KiB | 636152 | 617436 |

This is **44.9% less compiler CPU**, not a comparison of cached proofs.
All five candidate control libraries passed all 1837 controls. The complete
candidate replay also matched all 1141 replayable native rows and 1534 main
controls exactly. Compiling its identical full-fixture C took 113.15 s,
versus 257.66 s for the initial `-O2` campaign; those wall measurements had
different overlapping work, so the matched CPU experiment is stronger
evidence for attributing the improvement to compiler options.

There is a measured runtime tradeoff. Seven alternating-order warmed samples
of ten complete native-matrix traversals each had median elapsed times of
2.319 s (`-O2`) and 2.944 s (`-O1` plus tail calls), including ctypes and
fixture construction. Replay latency increased about **27%**, or **62.5 ms
per complete 1141-case traversal**. This small validation-runtime cost is
outweighed by roughly 145 s saved in the observed full-fixture compilation.
Do not compare cross-round `pulse_ms` as a controlled solver-speed measurement
across this compiler-option change.

The final committed-source full campaign subsequently passed in 167.80 s,
including 110.54 s compilation, with all 620 ACCEPT / 521 PARTIAL outcomes
unchanged and no REJECT. The source-rooted 2743-test suite also passed.
Detailed C/binary hashes, all control/equivalence results, CPU/RSS and throughput
samples are retained under `/root/arena-gcc-experiment-round3` and
`/root/arena-gcc-pair-round3`.

### Bounded normalizer experiment

The identical private prefix of `Z3.Document.SoundnessTests` through
`nonnegative_integer_products` was checked in two fresh private root caches
with existing verified dependencies. Two experiment workers overlapped the
four-worker additional-proof gate; neither canonical sources nor the main
cache were written.

| Mode | Seconds | Result |
|---|---:|---|
| Default normalization | 87.68 | Passed |
| Global `--use_nbe true` | 176.06 | Failed with three assertion errors, including one SMT query timeout |

This checks **one original fixture, not the complete module**. The private
source SHA256 was
`1ecdbe68d4efc9c7e6d291f1079bc8b1f1c381364a2d6531d75d2334a01e55e4`.
The NBE attempt left residual checker expressions rather than discharging the
assertions under the existing limits. No global NBE switch or resource increase
was adopted. This is a rejected optimization experiment, not a speedup or a
failure of the canonical proof gate. Receipts and diagnostic logs are under
`/root/arena-profile-experiments-round3`.

## Analysis and prioritized next improvements

### Build and orchestration

1. **Measure and shorten the critical path.** Preserve command start times and
   elapsed durations, then distinguish overlap from serialization. Preflight
   changed compiled controls before the expensive full fixture/campaign.
   Record native configure/build elapsed directly instead of reconstructing it.
2. **Keep incremental work incremental.** Reuse compatible CMake/Ninja outputs
   and native Linux proof caches. Regenerate producers only when their inputs
   change; do not rebuild unchanged C++ or rerun successful checks without an
   input-identity or validation-cone reason.
3. **Avoid cache contention.** Allocate a shared worker budget across ready
   dependency nodes. Never run two writers against the same checked cache.
   Use isolated extraction/control outputs and attest every reused input.
4. **Keep the measured validation-only compilation improvement.** Next test
   bounded fixture shards or incremental compilation for the large generated
   C translation unit, retaining one complete provenance-bound campaign and
   tail-call requirements. Compare extraction independently; changing native
   C++ release flags would not address the measured validation-C hotspot.

### F* source organization and proofs

1. **Prioritize document/division computational tests.** Factor repeated closed
   inputs and expensive reductions; use smaller equivalent computational
   fixtures plus separately proved equivalence. Compare normalizer modes in
   bounded private experiments. Do not silently drop cases or weaken assertions.
2. **Make arithmetic/packet reasoning explicit.** Reuse the demonstrated
   projection, guard and modular-fact approach. Narrow unfolding/fact scopes
   and split lemmas rather than increasing fuel or SMT limits.
3. **Reduce legitimate invalidation breadth.** Keep proof bodies behind stable
   interfaces and expose only necessary computational definitions. Batch
   finalized source edits before full replay so a late fixture fix does not
   invalidate an otherwise expensive campaign.
4. **Track remaining historical proof hotspots separately.** First-integration
   fresh profiles also identified `extended_binary_six_sound` (222.063 s) and
   `extended_comparison_bindings` (95.471 s). Re-measure fresh changed work
   before claiming they dominate a later warm-cache round.

### F* system opportunities

1. **Expose actionable timing and cache telemetry.** Distinguish current work
   from replayed profile text and split dependency loading, normalization,
   typechecking, SMT, extraction and serialization, with wall/CPU/peak-memory
   data and cache-miss reasons.
2. **Investigate normalizer sharing.** The repeated closed document/product
   tests suggest evaluating reusable normal forms or memoization, avoiding
   needless expansion of ghost proof terms. This is a hypothesis to profile,
   not a diagnosed F* bug or a promised speedup.
3. **Improve incremental artifact stability where measurements justify it.**
   Investigate deterministic checked artifacts and signature-scoped dependency
   fingerprints without accepting stale implementations. Preserve the harness's
   complete source/tool/checked-digest provenance gate.
4. **Profile generated fixture extraction independently.** Explore preserving
   verified module boundaries and sharing repeated fixture construction during
   Cherry extraction. Validate semantics, tail-call requirements and complete
   positive/negative controls before adopting a system change.

## Evidence and update checklist

The completed baseline is reproducible from the published baseline revision's
`arena_unit_tests/results.json` and `certification_rounds.json` snapshots and
the dated receipt in `ArenaCertified.md`. Detailed local receipts are retained
under `/root/arena-pilot-round2`, `/root/arena-replay-round2`,
`/root/arena-controls-round2` and `/root/arena-proof-round2`; native command
timelines are in `/root/arena-build/.ninja_log`.

The third integration's committed `results.json` records its actual compiler
flags and final source identity. Producer receipts are under
`/root/arena-pilot-round3`; initial native, production, additional-proof and
baseline replay receipts are under `/root/arena-replay-round3`; independent
controls/private-cache verification are under `/root/arena-controls-round3`;
the final optimized campaign and report receipt are under
`/root/arena-replay-round3-final`. Compiler and normalizer experiments have
their separate directories identified above. Successful original receipts
were retained rather than overwritten by the optimized final campaign.

For each push, record the source/tool identities, actual validation cone,
cache state and shared parallelism; phase times and a refreshed visualization;
successes, skips, failures and retries; measured hotspot improvements with
comparable before/after conditions; unmeasured costs and remaining hypotheses.
Keep deployment timing distinct, and confirm the published report/visuals
before marking publication live.

## 2026-12-14: arena1 PB acceptance and local arena integration

Published source: `77618992255611c33c2fd009e5f02b0ace90d20a`, on `arena1`.
Ten integral PB rows changed from PARTIAL to real native-DAG ACCEPT 0;
all 29 scoped controls passed. The complete 16-source PB dispatcher closure
took 34.59s on four workers. Its environment/lookup/cube/final proof steps
took 509/157/25/65ms; the cube uses zero unfolding fuel. Small semantic and
environment lemmas avoid a large universal SMT expansion. Twelve focused
harness tests and incremental native compilation passed. The initial local
alias-resolution failure was corrected before the successful closure.

Before publication, the complete 299-source production preparation took
30.22s and three scoped fixtures took 287.95s with the warm private cache.
Native-DAG replay took 0.0246-0.0445ms per row. All 413 recorded inputs matched
staged Git bytes. Bench `49408804910`, Pages `49409016412` and all three exact
live progress assets passed publication verification; deployment is not
included in the proof timings.

The post-push pull of arena `d8084dceb` invalidated production dependencies.
The following successful **local integration** measurements retain 630
combined ACCEPTs and all historical evidence; they do not claim a new full
matrix campaign or another ten conversions. The native build used eight
workers, then the proof gate used four; these pools did not overlap. Three
affected native suites and 76 source-rooted harness/generator tests passed.
Real PB-only regeneration took 9.08s/8.70s for implementation/controls and
retained the incoming producer hashes. All 421 final recorded inputs match
both worktree and staged Git bytes.

| Successful integration phase | Seconds | Evidence |
|---|---:|---|
| Production preparation, including verification orchestration | 1061.83 | Final replay receipt; complete 305-source implementation closure |
| Production verifier subprocess, included above | 1056.36 | `dependency-verification.log.timing.json`; do not add twice |
| Three scoped fixtures, including dependency scan | 323.14 | Final replay receipt; same production gate and strict options |
| Cherry extraction | 83.83 | `extraction.log.timing.json` |
| GCC 15 replay compilation | 26.63 | `compile.log.timing.json`; incoming `-O1 -foptimize-sibling-calls`, `CHERRY_DEBUG` retained |
| Warmed ten-row native-DAG replay | 0.0321-0.0590ms/row | Final receipt; includes construction and checker traversal |

```mermaid
pie showData
    title Local arena1 integration - selected non-overlapping phases (seconds)
    "Production preparation" : 1061.83
    "Scoped fixtures" : 323.14
    "Cherry extraction" : 83.83
    "Replay C compilation" : 26.63
```

Production preparation is about 71% of this selected subtotal. The verifier
completed with `Z3.Bv.Soundness`; the receipts do not provide independent
per-module wall times, so cached declaration profiles must not be used to
attribute the entire gate to that module. These phase totals are not the
whole round clock: native builds, data reconciliation, initial dependency
discovery, audits, publication and waiting are not all individually timed.
Do not repeat unrelated suites or bypass the complete-closure/source-byte
gate to improve the apparent timing. Preserve interface-safe small lemmas
and warm native-Linux caches for the next scoped batch.

### PB-2 native producer-only round

Ten new report-linked PB schemas reuse the byte-identical bounded exhaustive
kernel and generated artifacts. No proof input, ABI or replay source changed:
F* regeneration, production preparation, Cherry compilation and full matrix
replay were not rerun. This is cone exclusion, not a claimed timing improvement
for those phases. The incremental native build used eight workers. Its
54 direct/public positives, eight fallbacks and two affected integration
suites passed; all ten report fixtures passed with `engine=arena`. The final
coupled integration rerun took 0.03s after updating two expected residual PB
forms to their new canonical ORs. Build/extraction wall times were not measured.
Historical real replay timing and byte-provenance receipts remain unchanged.

### PB-2 publication and post-push integration

Producer milestone `e5ca659a4` was published from arena1. Concurrent publishers
initially canceled downstream Pages before deployment: serializing only the
Git push was insufficient. Bench fix `a40df3c` retains its existing global
publisher lock until all three live assets match the selected source bytes,
and optionally skips unrelated NFV history refresh. All eleven focused
publication tests pass. Publisher 49421169930, exact-head Pages 49421303758
and independent committed/live comparisons passed for CoZ3 `db26cb0e9622`.

The required post-push pull of arena `22d4b7b1d` retains 652 ACCEPTs, four
scoped receipts, all 110 prior unique frames and a local integration snapshot
(111 frames). Its native canonical PB tags 500-504 and Shannon semantics
coexist with the retained historical 550-552 bounded protocol, whose proof
implementation was renamed without other changes. Incoming complete producer
metadata matches its actual bytes and is retained unchanged.

| Successful integration phase | Seconds | Evidence |
|---|---:|---|
| Complete 309-source production preparation | 1196.81 | First pass; successful gate retained through the fixture-only repair |
| Production verifier subprocess, included above | 1190.47 | Archived successful dependency timing; do not add twice |
| Four scoped fixtures, including dependency scan | 463.32 | Final successful replay; includes delegated canonical PB controls |
| Cherry extraction | 107.55 | Final extraction timing sidecar |
| GCC 15 replay compilation | 30.09 | Final compile timing sidecar |
| Warmed twenty-row native-DAG replay | 0.0155-0.0898ms/row | Fresh arena extraction and runtime; all 98 controls pass |

```mermaid
pie showData
    title Local PB-2 integration - selected non-overlapping phases (seconds)
    "Production preparation" : 1196.81
    "Four scoped fixtures" : 463.32
    "Cherry extraction" : 107.55
    "Replay C compilation" : 30.09
```

The first fixture attempt failed strict warning 241 because the combined PB
fixture imported `ArenaPbTests` outside the selected fixture roots. Adding that
root and a regression test repaired the dependency closure; the 309-source
success stamp was reused, not bypassed or re-created by hand. Preserve the
failed fixture receipt alongside the successful replay. The 1196.81s above
is the retained verified gate, not another charge for the cache-hit retry.
All 427 final recorded inputs match staged Git and worktree bytes. Three
affected native suites, 72 lightweight harness tests and the added focused
fixture-selection regression pass. The complete-matrix runtime suite was
not run. The twenty refreshed PB ACCEPTs were already present in incoming
evidence: this integration claims no new acceptance conversions.

## 2026-12-14: arena1 FS-3 acceptance

Validated base: `125433d58`; round `fs-fs3-10` (replay timestamps are UTC).
Rows 1067 and 1069-1077 are ten genuine PARTIAL-to-ACCEPT 0 conversions.
The complete finite-set preservation selection passes all 34 native fixtures,
all 34 actual native-DAG replays and all 48 controls. Nine focused harness
tests pass. No unrelated native suites, bindings or full-matrix replay ran.
The retained mixed snapshot is **662 ACCEPT / 479 PARTIAL / 4 unsupported**,
with five scoped receipts and 112 historical frames.

| Successful measured phase | Seconds | Evidence |
|---|---:|---|
| Incremental native exporter build, eight workers | 36.20 | `arena-accept-fs3\native-build.log.timing.json` |
| Complete 18-source equality semantic closure, four workers | 4.34 | Final diagnostic, separate from production preparation |
| Complete 311-source production preparation | 31.80 | Warm private cache; verifier subprocess 29.91s is included |
| Three scoped Pulse fixtures, including dependency scan | 315.72 | Scan 85.01s; replay/control/native-case fixture roots are dependent |
| Cherry extraction | 83.06 | Successful extraction timing sidecar |
| GCC 15 replay compilation | 29.81 | Successful compile timing sidecar |
| Warmed ten-gain native-DAG replay | 0.0389-0.1203ms/row | Median of five warmed calls; all 48 controls pass |

```mermaid
pie showData
    title FS-3 replay - non-overlapping successful phases (seconds)
    "Production preparation" : 31.80
    "Three scoped fixtures" : 315.72
    "Cherry extraction" : 83.06
    "Replay C compilation" : 29.81
```

The new proof is not the build hotspot: ground normalization is 307ms,
the finite-maximum law 116ms, its syntax bridge 51ms, dispatch 586ms and
the final wrapper 54ms. Small extensionality, environment-independence,
Boolean-list and extrema lemmas avoid broad unfolding; global fuel and SMT
limits were not increased. Remaining time is dominated by dependency scanning
and roughly 75s per Pulse fixture invocation, plus extraction. Investigate
Pulse startup/source resolution before changing these fast semantic proofs.
Development diagnostics and the two-root Pulse preflight are archived
separately, not hidden inside or added to the successful phase table.

The native exporter now carries actual bounded datatype constructor/accessor
metadata for the boxed filter case. Canonicalization checks the native family
before interpreting tags 600-604, which overlap finite-set range/filter tags.
The extrema proof constructs a maximum from the finite set's membership list;
it does not assume a filter rewrite or sample integer valuations.

The original 34-row receipt, generated sources, library and archived native
executable remain unchanged in `build\arena-accept-fs3-replay`.
`build\arena-accept-fs3-gains` links a ten-row subset to that exact receipt;
the attested library was independently invoked again for all 34 rows and
48 controls before selection. This avoids recompiling identical proofs just
to exclude 24 preservation rows from the gain count. Producer artifacts
and all unselected report rows remain unchanged.

The scoped update wrote its report/receipts before WSL rendering encountered
missing Pillow. Only the dashboard renderer was retried with the existing
Windows Python, successfully producing all 112 frames; no dependency was
installed and neither proof gate nor the scoped update was repeated.
