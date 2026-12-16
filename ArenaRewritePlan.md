# Arena rewrite implementation and benchmark plan

## Invariants and acceptance

Internalize inputs and contextual definitions through the bridge before
normalization. Plugins inspect and construct arena nodes only. Extract/cache
expressions and proofs after normalization. Unsupported rules leave their source
unchanged; registering a family is not a claim of full legacy parity.

Every added rule needs a focused semantic regression, including its guards and
relevant parameter controls. Certified status additionally requires the strict
F* semantic theorem, generated code and provenance gate; native proof labels are
not certificates. Preserve undo, cancellation, binder isolation and per-insertion
cache rollback. Benchmark equivalence timeouts are unverified, not proofs.

## Benchmark-driven workflow

`arena-simplify` is a tactic boundary around `arena::arena_rewriter`, parallel to
the legacy `simplify` tactic, preserving goal proofs and unsat-core dependencies.
It does not replace the default simplifier or introduce a legacy fallback.

Build shell/libz3/Python bindings and run:

```powershell
$env:PYTHONPATH = (Resolve-Path .\build\python).Path
@'
import builtins, unittest
from pathlib import Path
builtins.Z3_LIB_DIRS = [str(Path('build').resolve())]
suite = unittest.defaultTestLoader.discover(r'examples\python', pattern='test_arena_rewriter.py')
result = unittest.TextTestRunner().run(suite)
raise SystemExit(not result.wasSuccessful())
'@ | python -
python scripts\arena_bench.py examples\SMT-LIB2\arena --output build\arena-pilot\comparison.jsonl --emit-gaps build\arena-pilot\gaps
python scripts\arena_bench.py --fetch-public build\arena-pilot\corpus --output build\arena-pilot\public.jsonl --emit-gaps build\arena-pilot\public-gaps
python scripts\arena_bench.py C:\benchmarks\QF_BV C:\benchmarks\QF_SLIA C:\benchmarks\QF_NIA --output build\arena-pilot\external.jsonl --emit-gaps build\arena-pilot\external-gaps
```

Pin the native-library directory before importing Python bindings: on Windows,
an older installed DLL can otherwise win the default search ahead of PYTHONPATH.
The benchmark runner pins both checkout bindings and the native-library directory.

Each file runs in a separate process with tactic/equivalence time budgets and an
outer wall-clock bound. Incremental inputs are skipped rather than silently
comparing only their final assertion stack. For unlabelled files use `--logic`.
JSONL records the input/native-library SHA-256, checkout library version, operator histograms,
unique DAG sizes, elapsed tactic times and independent equivalence results for
both outputs and both cross-simplifications. Emitted SMT-LIB gap files retain the
original and all four outputs.

`public-corpus.json` pins 8 QF_BV and 8 QF_NIA samples from
`Z3Prover/z3test@5e26b0497f00582fbd9ee9dc0e1cc787684f25f5` and 6 QF_SLIA
submissions from `SMT-LIB/benchmark-submission@0a11c0ffd3e235b638bccbc715acbc6db3404211`.
The optional downloader verifies each file's SHA-256 and retains its original
metadata/license text; downloaded benchmarks and run artifacts stay outside
source control. This is a small deterministic smoke sample, not the full corpus.

Mine `simplify(arena(f))` for missing arena reductions and
`arena(simplify(f))` for additional arena opportunities. A smaller DAG is a
candidate, not automatically a solver improvement; inspect normal forms,
bit-blast cost, sharing and solver behavior before selecting a rule. Different
normal forms without size reductions may also expose gaps. Minimize examples
and re-run the corpus after each gap fix. Check failures separately from timeouts
and solver `unknown`; never silently include failed files in success counts.
The runner exits unsuccessfully for counterexamples, execution failures, any
unverified equivalence obligation, or a run with no successfully checked inputs.

## Non-confluent BV lookahead integration (result-local stage implemented, opt-in)

The requested local sea-mlir checkout was absent. The following is based on the
public implementation pinned to commit
`75cfa00eb66052c22c42989c7f26d00379c2cf61`:

- [`tryRulesCosted`, ArenaMachine.cpp:3376-3525](https://github.com/seahorn/sea-mlir/blob/75cfa00eb66052c22c42989c7f26d00379c2cf61/lib/Expr/ArenaMachine.cpp#L3376-L3525)
  matches alternatives, estimates or speculatively builds their costs, and asks
  a scheduler to choose. A rejected single step can be replaced by an admitted
  multi-step view; the winning chain is replayed and its actual cost checked.
- [`lookahead`, ArenaMachine.cpp:2930-3097](https://github.com/seahorn/sea-mlir/blob/75cfa00eb66052c22c42989c7f26d00379c2cf61/lib/Expr/ArenaMachine.cpp#L2930-L3097)
  follows explicit rule `enables` edges at results and selected direct users,
  under separate step/user/walk budgets. It does not perform unrestricted
  equality saturation. Joint shadow costing accounts for eliminated roots and
  shared uses; replay disagreement falls back to the single-step candidate.

### Stage 1: implemented result-local alternatives

`lookahead_rewriter.h/.cpp` implements trial, local normalization, costing and
winner replay. `rewriter_plugin::get_candidates` returns stable rule IDs;
`apply_candidate` rematches the original node. Descriptors retain no speculative
node handles. Matching must be read-only and candidate construction must not
mutate existing nodes or persistent plugin state.

The engine first evaluates ordinary certified-first/native normalization as its
baseline, then tries each alternative in a separate arena rollback scope. Its
iterative memo is private to that trial. Existing operands form an immutable frontier,
and only newly constructed Boolean/BV expressions receive deterministic native
followups. Trials neither consult nor insert AST-cache entries, bindings,
substitution dependencies or bridge materializations. Enclosing binder/substitution
normalization remains in the ordinary driver. Graphs containing embedded binders
are conservatively skipped; BV nodes under an enclosing binder are supported.

The current search is **one speculative rule plus bounded deterministic
followups**, not recursive branching or sea-mlir's explicit `enables` graph.
BV candidates cover extraction through bitwise/low arithmetic operations,
bitwise partitioning at all concat boundaries or either operand's boundaries,
power-of-two multiplication as concat/extract, and common-factor AND/OR forms.
Different concat partitions are genuinely competing alternatives. A speculative
form may temporarily grow and only become smaller after followup simplification.

Scoring deduplicates structural DAG signatures independently of arena hash-consing
and compares `(estimated BV gates, DAG nodes, edges)`. Multiplication uses a
width-squared estimate; addition/bitwise/negation/equality use width-based
estimates. Wiring is free. These are heuristics, not an actual bit-blast cost
model. Acceptance requires strict improvement over **both** the original node
and its ordinary normalized baseline. Stable ascending rule IDs break candidate
ties; equal-cost candidates never displace the ordinary baseline. Cost traversal
is separately bounded to four times the trial node budget.

After all trials roll back, the winner is reconstructed and normalized again.
The engine checks its guard, rule label, sort, complete structural DAG fingerprint and cost
against the selected trial. Declaration/sort pins make fingerprint identities
stable without retaining rolled-back nodes. Failed replay rolls back arena state
and the shared proof-trace suffix before falling back to ordinary reduction.
Only successful replay contributes actual rewrite/congruence/transitivity
recipes; proof objects and expressions are still extracted after normalization.
Persistent sessions use their ordinary combined rewrite journal entry for the
replayed result. No proof objects are built for losing alternatives.

| Parameter | Default | Meaning |
|---|---:|---|
| `arena_lookahead` | false | Enable result-local search in the facade, smart constructors and persistent sessions |
| `arena_lookahead_max_candidates` | 4 | Maximum stable rule descriptors tried per node |
| `arena_lookahead_max_steps` | 64 | Maximum normalization visits per trial |
| `arena_lookahead_max_nodes` | 256 | Maximum additional live arena nodes, enforced before allocation |
| `arena_lookahead_max_depth` | 16 | Maximum new-node/rewrite nesting depth |

Any zero budget disables trials. Exhausting a local budget restores the trial
and keeps ordinary reduction; cancellation propagates through the existing
operation boundary. Manager resource charges are never refunded. The arena's
private operational allocation quota is restored on every exit and does not
change logical undo state. Parameter changes use existing lazy cache
invalidation. Scoring never reads external fanout or query roots, so it adds no
untracked policy dependency to ordinary result caches.

The facade/tactic expose cumulative `arena-lookahead.tried`, `.accepted`,
`.over-budget` and `.replay-mismatches` counters. Trials, including subsequently
rolled-back operations, remain counted. Statistics can be reset independently
of result caches.

```python
z3.With(z3.Tactic('arena-simplify'), arena_lookahead=True)(goal)
```

### Stage 2: query-aware alternatives and scheduling (implemented, opt-in)

The current checkout already has `query_lookahead.h/.cpp`, `query_view` and
the `arena_query_lookahead` session/pipeline option. It costs registered,
reachable query roots and guards replay with current use/root counts,
structural shape and the joint query cost. Bounded multi-action trials
rebuild their site watches after each committed state; rejected trials use
arena rollback. Frozen assertion prefixes are represented explicitly.
This infrastructure was delivered after the original pilot below, not by
the default-rule changes in this round.

This is not a calibrated bit-blast cost model or an explicit rule `enables`
graph. In particular, having the scheduler does not restore wide products
already lost during ordinary normalization. Priority 3 still needs
benchmark-derived retention/reconstruction candidates and joint-cost
validation. Dormant physical edges remain distinct from query fanout;
ordinary content-cache entries must not acquire untracked query-policy
dependencies.

### Lookahead validation

Focused native regressions exhaust widths 1-4 with proofs on/off, check exact
results and rewrite-proof side conditions, and test low-extraction carry guards,
competing misaligned concat partitions, bound variables, no-improvement
rejection, cache hits and parameter invalidation, and persistent-session push/pop.
Direct engine probes reverse descriptor enumeration, reject changed replay costs
and equal-cost/different-shape replay, exhaust an actual allocation quota and
cyclic-followup fuel, interrupt replay after recording a proof recipe, and reuse
rolled-back row indices. Rejected trials preserve node/undo counts and proof-trace
marks; warmed direct probes allocate no ASTs and perform no materialization.
The Python regression exercises public parameters, statistics retention across
tactic cleanup and `arena_bench.py --lookahead`. Another 200 deterministic random
mixed BV expressions pass equivalence checks, half with proof production enabled.

The 25-input enabled run discharges all 100 equivalence checks. It is not evidence
for enabling the feature by default. Before doing so, add larger held-out inputs,
warm/cold timings, memory, actual bit-blast costs, shared-user/multi-root quality
metrics, and more interruption points. Query-aware costing and rule-to-rule
speculative chains remain future work.

## Missing-rule priorities and measured results

### Reproducible pilot results

Ran the 22 pinned public files plus the three structural regression seeds:

```powershell
python scripts\arena_bench.py examples\SMT-LIB2\arena build\arena-pilot\corpus --output build\arena-pilot\arena-after-gaps.jsonl --emit-gaps build\arena-pilot\gaps-after --timeout 10 --verify-timeout 30
```

All 25 inputs completed. All 100 original/output XOR checks returned `unsat`:
arena, legacy, legacy-after-arena and arena-after-legacy for every input. An
initial three-second verification budget timed out on a NIA Calypto input; the
final thirty-second budget discharged it. There are no unverified final records.

Counts below sum per-input unique expression DAG nodes, not arena allocations,
AST construction events or estimated bit-blast gates. "Before" already includes
the new theory plugins, but precedes the mined BV/string gap fixes.

| Logic | Inputs | Arena before | Arena after | Legacy | Positive legacy-after-arena gaps, before / after |
|---|---:|---:|---:|---:|---:|
| QF_BV | 9 | 1,324 | 1,319 | 1,336 | 4 / 2 |
| QF_SLIA | 7 | 206 | 195 | 208 | 3 / 0 |
| QF_NIA | 9 | 1,106 | 1,106 | 1,323 | 0 / 0 |

Artifacts are `build\arena-pilot\arena-before-gaps.jsonl`,
`arena-after-gaps.jsonl`, and the corresponding `gaps-before`/`gaps-after`
directories. The pre-lookahead library SHA-256 is
`2ecac188ae86b42cb4ea599b87c9d8d6862fc46566c3e88b1d823a93dd4605aa`;
the embedded Git description identifies the preceding commit, not the uncommitted
plugin changes. Gap snapshots contain all five forms, including changes without
positive size deltas. Public input provenance/hashes are in `public-corpus.json`.

This is not a speedup result. Median single-invocation times, including fresh
tactic construction, were approximately 1.20/1.28/1.13 ms for arena and
0.23/0.20/0.24 ms for legacy on BV/SLIA/NIA. These tiny, single-run, shared-machine
measurements expose arena overhead, not statistically reliable throughput or
end-to-end solver performance. Measure repeated warm and cold runs, import/export,
proof modes, memory and actual solving on larger held-out inputs before tuning.

### Mined rules implemented

| Native module | Added reduction | Observed effect / guard |
|---|---|---|
| `bv_rewriter.cpp` | Compare literal concat fields against the corresponding numeral slices; discard matching fields | Byte-add input: 54 -> 47 nodes; conflicting fields yield false, nonadjacent symbolic fields are repacked |
| `bv_rewriter.cpp` | Propagate low extraction through ADD/MUL/NEG with numeral/concat/extension operands | Smaller-width arithmetic without enabling unrestricted extraction propagation; see the non-confluent regression below |
| `bv_rewriter.cpp` | Constant AND masks selecting only known-zero low multiplication bits yield zero | BV structural seed: 17 -> 13; trailing-zero counts combine literal factors and remain bounded by the width |
| `seq_rewriter.cpp` | Contains through literal runs of a symbolic concat | Only succeeds when a contiguous constant run contains the constant needle |
| `seq_rewriter.cpp` | `to_int(from_int(n)) -> ite(n >= 0, n, -1)` | SLIA structural seed: 25 -> 19 with the contains rule; negative inputs are preserved correctly |
| `seq_rewriter.cpp` | Remove nested star/plus within outer union/star closure | Public REln sample: 18 -> 17; closure walk capped at 4,096 visits |
| `seq_rewriter.cpp` | Merge adjacent literal regex concatenands | With closure normalization, public RElnc sample: 35 -> 31, versus legacy's 33 |

Focused regressions cover proof modes, guards, small-width semantic checks,
negative integer conversion, nested regexes, parameter controls and expression
allocation barriers. The integrated suites and strict certification results are
listed in `ArenaPorting.md`; the seven Python regressions also cover benchmark
command scanning, incremental-input rejection and failure on solver `unknown`.

### Remaining priorities

The pilot measurements below are historical. The implementation status was
re-audited on 2026-12-15 against `017708dfa` plus this round's changes; they
are not new corpus measurements.

| Priority / module | Evidence and missing behavior | Implementation and acceptance |
|---|---|---|
| 1. BV equality normalization | Native implementation added in this round; historical Buchwald measurements remain 474 / 427 until remeasured | Shared modular monomial collection cancels common terms and combines offsets. Unit-sign isolation minimizes extra coefficient operations with structural tie-breaking; even coefficients are never divided. Irredundant equations without cancellation/offsets retain their shape for costed equation planning |
| 2. Disjoint BV field packing | Native implementation added in this round; historical byte-add measurements remain 47 / 42 until remeasured | OR/XOR packing uses bounded support intervals through concat, numerals and literal AND masks. Overlaps, unsupported/shared concat frontiers and the 4096-visit cap retain ordinary rewriting. Small-width exhaustive checks cover proofs on/off; partial masks, signed-fill controls and a 131072-bit allocation-bounded case are included |
| 3. BV extraction/multiplication alternatives | Calypto `problem_14.smt2` changed from arena 15 / legacy-after-arena 1 to 20 / 20 after low extraction propagation; joint query scheduling now exists | Still open: narrowing products separately prevents coalescing slices from equivalent products of different widths. Add retained-wide/narrowed/concat reconstruction candidates to the existing trial/replay machinery and measure joint cost; do not count disappearance of a cross-pipeline gap as proof of improvement |
| 4. Arithmetic equality shape | SLIA seed remains arena 19 versus legacy 17, although legacy-after-arena stays 19. Arena uses `len(s)-n=-4` and `ite(...)-n=0`; legacy uses isolated equalities | Compare zero-RHS polynomial and isolated-term forms with sharing-aware cost. Preserve useful monomial normalization; make direction/parameter policy explicit rather than introducing a rewrite cycle |
| 5. Symbolic string/regex coverage | The small public sample has no remaining positive cross-pipeline size gap, not full parity | Add loops/powers and bounded derivatives, symbolic length/contains cancellation and conversion bounds, then maps/folds and regex replacement. Keep Unicode/undefined-operation and evaluation-budget guards; mine substantially larger held-out SLIA inputs first |
| 6. Other theory families and certificates | Initial native coverage is deliberately partial | Follow each family row in `ArenaPorting.md`; add native semantic/allocation/undo tests first, then independent F* source/plan checks and universal soundness proofs before claiming new certified coverage |

The two positive final gaps total 52 nodes, but neither that sum nor the smaller
aggregate arena DAG establishes broad parity. The Calypto example and SLIA seed
show why direct comparison, both cross-pipelines and non-size metrics are needed.

#### Current implementation and validation cone

`src\test\arena_rewriter.cpp::prioritized_bv_gaps` covers the new default
rules, exact normal forms, exhaustive widths 2-4, noninvertible coefficients,
nonlinear common terms, contradictory offsets, OR/XOR packing, disabled AC
sorting, overlap/sign-fill controls, literal masks and wide sparse fields.
The existing costed equation-planning tests remain intact: no arbitrary
isolation may preempt custom variable-selection costs. The current-goal
integration expectation now reflects cheap cancellation while preserving its
immutable prefix.

`fstar\theories\bv\Z3.Bv.PriorityTests.fst` exercises the production checker
on the new equality and field-packing shapes, wrong offsets/field order,
even-coefficient cancellation refusal and malformed declarations. Wide cases
exercise the production `Linear.check_equality` and `Slice.check` engines;
small closed cases exercise the public dispatcher, including refusals.
Its complete 109-source verification closure passes with two workers
(56.09 seconds verification; 81.16 seconds command wall time with dependency
discovery and source auditing), using the existing Windows F* cache. The two
new paired public fixtures and `.out` files live in
`arena_rewriter_unit_tests`; their 15-case BV selection is the public-path
regression cone. Native validation selects `arena_rewriter` and
`arena_theory_plugins`, not all solver/theory tests.

The report/graphics track these as separate `BV-N` native evidence, not new
matrix IDs or measured Pulse ACCEPTs. Priorities 3-6 remain staged work:
retained-wide product alternatives, sharing-aware arithmetic shape policy,
held-out-driven symbolic sequence
expansion, and family-specific native/proof ports. No corpus speedup or
whole-family parity is inferred from this focused round.

### Additional arena-derived opportunities

The Yurichev BV `t2.smt2` case is 788 nodes after legacy, 787 after arena-on-legacy,
and 719 with direct arena rewriting. A local pattern changes
`x + (2^w-1)*y` into `-y + x`, exposing cheaper negation/sharing. Retain this
candidate when comparing unary negation, multiplication and De Morgan forms;
the best pipeline cannot be inferred from its one-node cross delta alone.

The two AProVE NIA inputs `aproveSMT1333000487120247408.smt2` and
`aproveSMT4818931831757362735.smt2` shrink by one node after arena-on-legacy
(604 -> 603 and 520 -> 519). Minimization identifies opposite comparison
orientations: `1 >= b` and `b <= 1` normalize identically and become one
constraint. This uses existing arena comparison normalization, not a newly
invented arithmetic theorem. Extend canonical-orientation/sharing checks across
relations and roots, and consider avoiding duplicate predicates before goal
export; do not misclassify duplicate elimination as a new nonlinear rule.

Broader family parity is tracked in `ArenaPorting.md`; verified schemas and
their exact trust boundary are tracked in `ArenaCertified.md`. The preceding
mining results use the default deterministic rewriter. Result-local lookahead is
implemented but disabled by default; its separate experiment follows.

## Enabled-lookahead pilot

```powershell
python scripts\arena_bench.py examples\SMT-LIB2\arena build\arena-pilot\corpus --lookahead --output build\arena-pilot\arena-lookahead-validated.jsonl --emit-gaps build\arena-pilot\lookahead-validated-gaps --timeout 10 --verify-timeout 30
```

All 25 inputs complete and all 100 equivalence checks return unsat. The enabled
BV DAG total is **1,375**, versus **1,319** with lookahead off; SLIA/NIA totals
remain 195/1,106. The Buchwald sample changes 474 -> 470 and byte-add 47 -> 46,
but Yurichev `t2.smt2` grows 719 -> 780, primarily through extra numeral nodes.
There are still two positive legacy-after-arena size gaps. The Calypto
multiplication/slice normal-form issue is not resolved by these initial candidates.

For all three changed BV samples, direct `bit-blast` produces identical Boolean
operator counts before/after: 28,234 (Buchwald), 430 (byte-add) and 89,814
(Yurichev). Thus the heuristic's local gate improvement is **not** an observed
bit-blast improvement on this corpus. This is precisely why the feature remains
opt-in: local cost omits external sharing and its simple operator estimates can
disagree with actual blasting. Calibrate numeral-aware and constant-multiplier
costs, add larger-budget packing measurements and query-aware sharing before
considering default enablement. These samples establish equivalence and search
behavior, not a performance improvement.
