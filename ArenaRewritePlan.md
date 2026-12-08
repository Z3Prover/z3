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

## Non-confluent BV lookahead integration (planned, not enabled)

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

### Stage 1: result-local alternatives

1. Add an optional candidate-enumeration hook to `rewriter_plugin`, initially
   for BV, alongside the existing deterministic `reduce`. Leave canonical and
   certified-first dispatch unchanged by default. Candidates describe rule IDs,
   existing operand bindings, guards and replayable construction actions, not
   handles to speculative nodes that will be rolled back.
2. Introduce a candidate scope over `rewrite_arena::mark/rollback`, with isolated
   normalizer memo/shift/dependency state. Reuse already-internalized bindings,
   substitutions and cached arena results; do not call the bridge or reconstruct
   expressions inside trials. Rejecting a trial must discard every associated
   node-keyed memo entry and recipe before arena indices are reused.
3. Give rules explicit result-followup metadata, and bound candidates per node,
   depth, steps and newly allocated nodes. Start with extract/concat versus
   bitwise propagation, multiplication-by-powers-of-two versus shifts, and
   algebraic factoring versus expansion. Allow temporary growth only inside a
   bounded trial; require the complete selected chain to improve a well-founded
   lexicographic potential (estimated BV gates, reachable DAG nodes/edges,
   deterministic structural order). Resource accounting is not refunded.
4. Record only replayable rule paths while exploring. After rollback, rebuild
   and recheck the winner; emit its actual steps into shared `proof_trace` and
   compose them by transitivity. Never extract proofs for losing alternatives,
   and never retain rolled-back endpoint IDs. A changed guard/cost rejects the
   replay and retains the deterministic baseline.
5. Gate the feature behind a new opt-in parameter, initially disabled. Include
   policy/budget settings in configuration invalidation. Keep initial scoring
   independent of external fanout so AST result caches remain valid for the same
   binding/substitution context.

### Stage 2: query-aware alternatives and scheduling

Use the persistent `rewrite_session` root set, current reachable-query uses and
joint cost deltas before considering parent-user chains. Dormant arena edges
are not query fanout, and a single subtree's size is not a shared-query delta.
Use explicit root registration for any AST-call query costing. Add undo-aware
fanout/frontier watchers and committed-event wake-ups; never treat the existing
content cache as a policy-dependency cache. Keep this policy out of ordinary
context-keyed memoization until roots/use-count dependencies are represented or
the policy-sensitive entries are disabled. Rejected trials must restore roots,
use lists, signature indexes, watchers, queues, proof recipes and cache inserts.

### Lookahead validation

Compare alternatives in reversed enumeration order and require deterministic
ties; exhaust small BV widths and check proof endpoints. Test chains that first
grow and then shrink, non-confluent cycles, shared-user and multi-root examples,
no-improvement rejection, stale guards, cancellation at every allocation stage,
rollback/index reuse and cache preservation. Report candidates tried, estimated,
replayed, rejected, over budget and replay mismatches, plus gate/DAG deltas and
wall time. Enable by default only after held-out SMT-LIB evidence shows benefit.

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
directories. The final library SHA-256 is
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
listed in `ArenaPorting.md`; the six Python regressions also cover benchmark
command scanning, incremental-input rejection and failure on solver `unknown`.

### Remaining priorities

| Priority / module | Evidence and missing behavior | Implementation and acceptance |
|---|---|---|
| 1. BV equality normalization | Buchwald `...Mulh_u32.0005.smt2`: arena 474, legacy-after-arena 427. E.g. `3 + c == 1 + a + b` still becomes `c == (2^w-2) + a + b` only in legacy | Collect modular additive constants/common terms across equality, orient deterministically, and preserve noninvertible even coefficients. Exhaust small widths; do not divide by an even coefficient without the necessary congruence guards |
| 2. Disjoint BV field packing | Byte-add input: arena 47, legacy-after-arena 42. Four OR-ed zero-padded byte fields can become one concat | Derive bounded known-zero intervals and merge only disjoint fields. Test overlaps, signed fills, partial fields and huge widths; avoid constructing width-sized bitmaps |
| 3. BV extraction/multiplication alternatives | Calypto `problem_14.smt2` changed from arena 15 / legacy-after-arena 1 to 20 / 20 after low extraction propagation | This is a normal-form regression, not a solved gap: narrowing products separately prevents later coalescing of slices from equivalent products of different widths. Use the planned trial/replay machinery to compare retained wide products, narrowed products and concat reconstruction using joint cost; do not count disappearance of a cross-pipeline gap as proof of improvement |
| 4. Arithmetic equality shape | SLIA seed remains arena 19 versus legacy 17, although legacy-after-arena stays 19. Arena uses `len(s)-n=-4` and `ite(...)-n=0`; legacy uses isolated equalities | Compare zero-RHS polynomial and isolated-term forms with sharing-aware cost. Preserve useful monomial normalization; make direction/parameter policy explicit rather than introducing a rewrite cycle |
| 5. Symbolic string/regex coverage | The small public sample has no remaining positive cross-pipeline size gap, not full parity | Add loops/powers and bounded derivatives, symbolic length/contains cancellation and conversion bounds, then maps/folds and regex replacement. Keep Unicode/undefined-operation and evaluation-budget guards; mine substantially larger held-out SLIA inputs first |
| 6. Other theory families and certificates | Initial native coverage is deliberately partial | Follow each family row in `ArenaPorting.md`; add native semantic/allocation/undo tests first, then independent F* source/plan checks and universal soundness proofs before claiming new certified coverage |

The two positive final gaps total 52 nodes, but neither that sum nor the smaller
aggregate arena DAG establishes broad parity. The Calypto example and SLIA seed
show why direct comparison, both cross-pipelines and non-size metrics are needed.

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
their exact trust boundary are tracked in `ArenaCertified.md`. Lookahead remains
a design, disabled and unimplemented; no benchmark result here uses it.
