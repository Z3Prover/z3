# Arena rewriter parity investigation and plan

## Scope and answer

Baseline investigation: `arena` at
`ae13e20091f42d8d56623db16218c1937e141264`. The investigation below describes
that revision; the implementation follow-up and validation receipt are recorded
at the end. Neither stage makes new whole-matrix certification claims.

**No: the present arena pass is not comprehensive relative to `th_rewriter`.**
It has native implementations for the same theory families, but registration
parity is not rule, option, normal-form, driver, or equation-extraction parity.
At baseline, the legacy Tamagotchi rule had no corresponding arena driver
hook. Some of its inputs instead take arena's different BV1-to-Boolean route.
Several legacy floating-point operations are not reduced by the arena plugin.
Baseline arena solve-eqs had only basic and BV extraction plugins.

There are five distinct questions:

| Contract | What must be compared |
|---|---|
| Semantic correctness | Each output is equivalent to its input, with valid proof/dependency handling. |
| Rule applicability | The same guarded pattern is recognized, including boundary and negative cases. |
| Normal form | The same representation is produced where a downstream consumer needs it; otherwise document equivalent alternatives. |
| Driver/API behavior | Revisiting generated terms, binders/patterns, substitutions, caches, limits, cancellation, and parameter updates. |
| Certification | The producer/checker actually covers the applicable signature, rather than merely labeling a native rewrite. |

Equal printed outputs establish none of the universal claims above. Different
printed outputs do not by themselves establish a correctness bug.

## What the existing matrix establishes

`ArenaCertified.md:1105-1138` explicitly allows multi-step normalization,
named nondefault options, and different defaults/orderings. It excludes
traversal, caching, lookahead and solve-eqs from rewrite-law accounting.
A tick is evidence for the stated guarded schema, not complete branch coverage.
The current full-campaign receipt (`ArenaCertified.md:13-20`) is historical
evidence for 1145 selected rows, not a census of every C++ reducer branch.

The concrete fixtures are `(source, expected)` pairs, not necessarily
`(legacy output, arena output)` pairs. `arena_unit_tests/fixtures.py:1-5,24-27`
defines that contract. `arena_unit_tests/native.cpp:1008-1063` selects native
helpers, local legacy reducers, certified producers, or a full theory rewriter.
Normally the expected term is itself normalized by the selected rewriter;
`fixture_exact` is an exception. Matching also permits normal-form keys
(`native.cpp:1064-1078`). Thus a successful row need not be a one-local-step
rewrite, a same-input differential comparison, or a test of the public tactic.

There is also stale introductory prose at `ArenaCertified.md:1138-1140`:
it says the certified registry contains only Basic/Arithmetic/BV. The actual
registry additionally includes Array, Datatype, FF, PB, Seq and FiniteSet
(`src/ast/arena/arena_rewriter.cpp:107-122`). Do not use that paragraph as the
producer inventory; reconcile it separately without rewriting historical
campaign evidence.

### Is this only one bottom-up pass?

Not a single visit to each original node. The AST-facing arena traversal
normalizes children, invokes a reducer, and revisits a changed result according
to `BR_DONE` versus the bounded/full rewrite statuses
(`src/ast/arena/arena_rewriter.cpp:426-594`). It also handles substitution,
scope-sensitive caches and binder annotations.

The shared query engine has a different scheduling contract:
`normalize_query` queues reachable nodes, enqueues affected parents/new cones,
and repeats whole-cone completion sweeps while changes remain
(`arena_rewriter.cpp:725-794`). Neither mechanism can discover an absent
driver rule or plugin branch. More repetitions are not a parity fix.
`arena-simplify` invokes the AST facade separately for each goal assertion and
eliminates redundant goals; it is not the solve-eqs/sharing pipeline
(`src/tactic/core/arena_simplify_tactic.cpp:43-70`).

## Driver gaps, including Tamagotchi

Legacy dispatch is more than "choose the plugin for the declaration family".
Compare `src/ast/rewriter/th_rewriter.cpp:152-243,655-732` with
`src/ast/arena/arena_rewriter.cpp:169-203`.

| Legacy driver behavior | Arena assessment and regression |
|---|---|
| Tamagotchi: `((x = #b1) = p)` becomes `x = ite(p,#b1,#b0)`; zero swaps the branches, and either equality side is recognized | `apply_tamagotchi` at `th_rewriter.cpp:152-171,725` is absent from arena dispatch. `tamagotchi_bit_one`, `tamagotchi_bit_zero`, `tamagotchi_swapped` exercise it; the first also disables `bit2bool`. |
| Width restriction | The legacy helper `is_eq_bit` recognizes literal one-bit values only (`bv_rewriter.cpp:3158-3177`). `tamagotchi_width_guard` keeps width two outside that schema. |
| BV-valued ITE special reduction | Legacy explicitly calls `bv_rewriter::mk_ite_core` from basic dispatch. Arena basic ITE dispatch has no corresponding result-sort hook. `driver_bv_ite_extension`, `driver_bv_ite_identity`, `driver_bv_ite_bits`. |
| Extended BV/integer equality | Legacy calls `mk_eq_bv2int` after sort-based equality dispatch. No corresponding driver fallback exists in arena. `driver_bv2int_equality`; the matrix already marks this legacy-only at `ArenaCertified.md:1997`. |
| Push arithmetic/BV ITEs, then pull cheap ITEs | These are legacy post-plugin driver operations, including some uninterpreted binary predicates. Arena has no generic counterparts. All three options default to false (`src/params/rewriter_params.hpp:21-23`), despite the initial member values in the legacy implementation. `driver_push_ite_arith`, `driver_push_ite_bv`, `driver_pull_ite_predicate`, `driver_pull_ite_aligned` include explicit enabled-option pairs. |
| Sequence/regex reductions under Boolean connectors | Legacy forwards AND/OR/NOT to the sequence reducer before Boolean reduction. Arena dispatches the basic family to its basic plugin. `driver_regex_boolean`. |
| Sequence-aware arithmetic bounds | Legacy forwards LE/GE to sequence `mk_le_core` before arithmetic dispatch. Arena's sort/family dispatch does not include that handoff. `driver_sequence_length_bound`. |
| Optional quantifier pushing | Legacy has the internal `push_quantifiers` parameter, beyond DER and unused-variable elimination. It is not exposed by the public tactic parameter descriptors. `binder_forall_conjunction` records default behavior only; enabled-mode parity needs a native API regression. |

Arena does have its own BV1 equality rule:
`src/ast/arena/bv_rewriter.cpp:466-470` lowers comparison with a one-bit numeral
to `bit2bool` or its negation when enabled. This is not Tamagotchi's BV-valued
ITE normal form. Porting the latter needs a deliberate precedence/normal-form
decision, including `bit2bool=false`, to avoid oscillation between encodings.
Preserve operand-order, zero/one, width and proof controls.

## Theory-plugin coverage

Both registries contain Basic, Arithmetic, BV, Array, Datatype, FPA, Datalog,
PB, Seq, Char, Recfun, FF and FiniteSet
(`th_rewriter.cpp:46-60,230-256`;
`arena_rewriter.cpp:94-106`). The following is an investigation map, not a
claim that every branch in the "present" column is equivalent.

| Family | Present arena functionality / remaining parity work |
|---|---|
| Basic/Boolean | Junctions, equality, ITE, XOR, distinct. Compare normalization/default options and driver interactions separately. `basic_rewriter.cpp:79-98,134-223`. |
| Arithmetic/polynomial | Native arithmetic, comparisons, division/modulo, coercions, powers and selected transcendental identities are substantial. Algebraic values and every polynomial option/guard still need an explicit differential census; broad coverage is not complete coverage. `arith_rewriter.cpp:849-935`. |
| BV | Arithmetic, structure, bitwise, comparisons, shifts, conversions and overflow are present. Cross-theory equality and BV-result ITE dispatch remain distinct missing hooks. `bv_rewriter.cpp:429-489,602-726`. |
| Array | Select/store/map/as-array, set encodings and selected equalities are present. Compare lambda reads, multidimensional indices, sort/store ordering and nondefault expansion controls. `array_rewriter.cpp:31-201`. |
| Datatype | Constructor/recognizer/selector/update rules exist. Wrong-constructor selectors must remain underspecified, not be given an invented field value. Fixtures distinguish constructor projection from this guard. |
| FPA | Concrete arithmetic, predicates, negation/absolute value and literal equality exist. Arena lacks the legacy min/max, FP-constructor, conversion, IEEE-BV, to-real and internal wrapper dispatch branches. Also compare symbolic rules within shared operators. `arena/fpa_rewriter.cpp:42-126` versus `rewriter/fpa_rewriter.cpp:39-104`. |
| Seq/regex | String/sequence constants, concat/length, extraction, search, replacement, conversions and bounded regex normalization/membership exist. Symbolic and connector/arithmetic interactions are not exhausted by those cases. `seq_rewriter.cpp:112-170,279-472`. |
| Char | Literal conversions, comparisons, digit tests and a conversion round trip exist. Add invalid/out-of-range and symbolic conversion guards when extending coverage. `char_rewriter.cpp:14-61`. |
| PB | Cardinality/weighted normalization exists, with a generated subset. Compare rational/integer coefficients, complements and arity boundaries independently. |
| FF | Native field arithmetic exists; field equation isolation is a different plugin and is missing. |
| FiniteSet | Native and generated rules exist; carrier sorts, higher-order operations and parameter/signature restrictions still need branch-by-branch accounting. |
| Recfun | Arena prepares templates and unfolds admitted applications, including ground recursive calls; its value and body guards matter. `recfun_rewriter.cpp:106-132`. |
| Datalog/finite domain | Native LT/equality handling exists; it needs API-constructed fixtures for the family-specific declarations. The plugin exports no SMT2 operator/sort names (`src/ast/dl_decl_plugin.cpp:630-634`). The SMT2 corpus below does not claim coverage of it. |

Other files under `ast/rewriter` such as `pb2bv`, `enum2bv`, factoring and
label rewriting are specialized transformations, not automatically part of
`th_rewriter` dispatch. Inventory their actual callers/postconditions before
including them in a replacement target. Likewise `arena_backend`'s admitted
ground Bool/BV fallback path is not a test of unrestricted arena coverage.

## Equation solving: plugins to port

`src/ast/arena/solve_eqs_plugin.cpp:15-162` registers exactly
`basic_solve_eqs` and `bv_solve_eqs`. Its BV plugin already follows nested
invertible add/sub/neg/not/xor/odd-multiply paths, so "port BV" is not the main
missing item. The legacy registry is
`src/ast/simplifiers/extract_eqs.cpp:747-753`: arithmetic, basic, BV, array, FF.

| Priority | Port / close gap | Required invariants and focused tests |
|---|---|---|
| 1 | Finish basic conditional extraction | Legacy basic extraction handles ITE definitions and complementary AND/OR guarded definitions, not just asserted equality/literals. Preserve `ite_solver`, Boolean-admission policy, residual constraints and the legacy proof restriction. `extract_eqs.cpp:78-145`; `solve_eqs_conditional_definition`, `solve_eqs_guarded_disjunction`. |
| 1 | Int/Real arithmetic extraction | Isolate additive variables, unit-sign integer coefficients and nonzero real coefficients; handle `to_real` equations. Add a preprocessing interface for bound-manager/nonzero evidence, rather than treating local simplification as equation solving. `extract_eqs.cpp:229-461`; `solve_eqs_arith_linear`, `solve_eqs_arith_nonzero_factor`, `solve_eqs_arith_equal_bounds`. |
| 2 | Finite-field extraction | Isolate linear variables using literal nonzero coefficients and modular inverses at the actual prime modulus. Keep zero-coefficient and unsupported/composite-modulus controls. `extract_eqs.cpp:645-745`; `solve_eqs_finite_field`. |
| 3 | Array pointwise definitions | Turn admitted quantified definitions into lambdas; guarded definitions need a fresh residual array. Preserve exact bound-variable order, occurs checks, nested-quantifier restrictions, and UF-argument/alias guards. `extract_eqs.cpp:468-639`; `solve_eqs_array_pointwise`, `solve_eqs_array_guarded_definition`, `solve_eqs_array_uf_guard`. |
| Later arithmetic phase | Context-derived equalities and modulo elimination | Equal upper/lower bounds and nonzero factors require dependencies from other assertions. Modulo elimination introduces fresh witnesses and must retain necessary range constraints and model reconstruction. Do not implement as an unconditional local inverse. |
| Ongoing | BV/basic policies and API contracts | Preserve odd/even coefficient distinction, SCC cycle handling, frozen constants, required elimination, term/constant policy, limits, costs, proofs and dependency trails. `solve_eqs_bv_odd_coefficient`, `solve_eqs_bv_even_coefficient_guard`. |

The current arena plugin protocol supplies candidates, term leaves and solved
terms; it does not supply the legacy global `pre_process` hook
(`src/ast/arena/solve_eqs_plugin.h`;
`src/ast/simplifiers/extract_eqs.cpp:436-449,586-588`). Context-sensitive ports
need explicit evidence/dependency plumbing. Do not silently import the AST
extractors as a fallback and call the result an arena-native port.

The simplifier adapter already exports substitutions to model reconstruction,
preserves proofs/dependencies, and keeps frozen uninterpreted constants
(`src/ast/simplifiers/solve_eqs_arena.h:158-208`). A new plugin must integrate
with that mechanism, not merely remove an equation. Datatype, sequence and
finite-set extraction would be extensions, not missing registered legacy
`extract_eqs` plugins.

## Implementation sequence and acceptance criteria

1. **Keep the new public-path corpus as the baseline.** Classify each
   difference as missing applicability, intentional form/default, goal-level
   cleanup, option handling, or a correctness concern. Add an exact fixture for
   each new guard before implementing it. Do not infer semantic equivalence
   merely from a snapshot comparison.
2. **Close driver gaps first.** Choose a BV1 canonical-form policy; implement
   Tamagotchi/extended BV equality and BV-result ITE dispatch, then generic
   push/pull and sequence handoffs. Ensure generated terms are revisited without
   loops, and test shared/unshared inputs and proof-enabled paths. Keep current
   intentional arena-only representations behind an explicit compatibility
   choice if exact legacy normal forms are required.
3. **Complete a branch/parameter inventory by family.** Start with the concrete
   FPA gaps and algebraic arithmetic, then symbolic sequence/array behavior.
   Record legacy source branch, arena implementation, option defaults, positive
   and negative witnesses, and proof/producer scope separately. One dispatch
   `case` or matrix tick is not the unit of completion.
4. **Port equation extraction in the order above.** Add only the evidence API
   needed by each phase. Exercise `solve-eqs` versus `solve-eqs-arena` and model
   reconstruction, incremental frozen prefixes and dependency/proof modes.
5. **Validate each implementation cone.** Build `test-z3` for native changes;
   run `arena_rewriter` and the affected theory/plugin suites, plus these
   public tactic fixtures. Sharing/lifecycle changes can require all five
   `rewrite_arena`, `arena_rewriter`, `arena_bv_sharing`,
   `arena_seq_rewriter`, `arena_theory_plugins` suites. Producer changes also
   require their full local verification closure, real regeneration and native
   adapter tests. Do not run full proof/matrix campaigns just for these
   documentation/SMT2 additions.

Completion means either a tested corresponding rule/guard or an explicitly
documented unsupported/intentional difference for every inventoried branch
and relevant option. Default promotion additionally needs representative
performance and proof/cancellation testing; this investigation does not do it.

## Public SMT2 regression corpus

`arena_rewriter_unit_tests` contains small named `.smt2` cases and matching
`.out` stdout snapshots. Every input contains `(apply simplify)` followed by
`(apply arena-simplify)` on the same assertions. `apply` displays the result
without replacing the assertion stack, so the second tactic does not consume
the first tactic's rewritten goal. Echo labels identify each result.
Selected files then add a matched nondefault-option pair or the
`solve-eqs`/`arena-pipeline` comparison.

At baseline, `solve-eqs-arena` was registered as a simplifier, not an `apply` tactic
(`src/ast/simplifiers/solve_eqs_arena.h:234-239`). The public `arena-pipeline`
tactic uses that adapter with additional normalization/sharing. These extra
results are integration probes, not isolated extractor comparisons:
normalization can itself expose an equation to the basic plugin. Direct
extractor parity still needs the native tests described above.
Moreover, the current pipeline adapter skips the whole suffix when it
contains a nonground formula or quantifier
(`src/ast/simplifiers/solve_eqs_arena.h:126-133`).
The quantified-array probes therefore expose this admission boundary as well
as motivating the missing array extractor; they cannot isolate the extractor
behind that boundary.

The snapshots intentionally retain differences. They are behavioral regression
tests, not an assertion that the two tactics already agree, not a semantic
equivalence checker, and not an exhaustive rule matrix. The corpus includes
negative/unsupported guards, not only cases expected to reduce.

From the repository root in PowerShell:

```powershell
.\build\z3.exe .\arena_rewriter_unit_tests\tamagotchi_bit_one.smt2
python .\arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe
python .\arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe --case "tamagotchi*"
# Deliberate baseline regeneration only:
python .\arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe --update
```

The runner captures stdout, rejects parser/tactic errors, stderr and timeouts,
and compares against `<stem>.out`. It normalizes CRLF to LF only.
Its difference count concerns the default pair only; inspect the labeled
extra results for option and equation-extractor differences. No Python Z3
bindings or external dependencies are needed.

## Implementation follow-up

The native driver now handles Tamagotchi BV1 tests (including the projected
`bit2bool` form), unsigned BV-to-integer equalities, BV ITE identity/common
concat prefixes, and the exercised optional ITE push/aligned-pull cases.
Lambda selection uses depth-aware arena substitution, including capture
avoidance beneath nested binders. Algebraic constant arithmetic honors its
evaluator option. FP constructors, literal min/max, IEEE/Real conversions and
symbolic subtraction reduce natively; NaN conversions and opposite signed-zero
min/max retain unsupported fallback. Odd BV numeral coefficients can be
inverted against literal endpoints without introducing symbolic oscillation.

Equation extraction now includes conditional/basic, arithmetic, array and
finite-field plugins alongside BV extraction. Arithmetic supports invertible
linear paths, equal nonstrict bounds, and Real products with context-proved
nonzero factors. Array pointwise/guarded definitions preserve UF-argument and
array-alias blocking, bound-index checks and occurs checks. FF paths use the
actual modulus and require invertible coefficients. Shared DAG traversal is
deduplicated, and bound matching is indexed rather than comparing all pairs.
Context-derived arithmetic/array inferences carry premise dependencies and
remain disabled in proof mode, pending inference-proof support.

A standalone `(apply solve-eqs-arena)` tactic exposes extraction without the
pipeline's quantifier admission gate. The pipeline remains quantifier-free.
Extractor fixtures now include direct tactic comparisons; they do not depend
on the pipeline as a proxy for quantified-array support.

Native regressions check semantics, exact reduction shapes, idempotence,
proof replay, capture avoidance, model reconstruction, bound dependencies,
and scope pop/retry. Negative public fixtures include missing nonzero evidence,
UF array aliases, even BV coefficients, wrong-constructor selectors and
unsupported FP cases. Equivalent arithmetic/equality normal forms and stronger
arena simplifications remain intentionally different.

### Validation receipt

Baseline: 87 public fixtures, zero execution/snapshot failures and 41
default-pair textual differences; final baseline replay took 7.42 seconds.
The baseline ARM64 Release shell build took 1556.35 seconds.

Implementation source base remains `ae13e2009`, with owned dirty changes under
`src/ast/arena`, `src/tactic/core`, two native test files, this plan and
`arena_rewriter_unit_tests`. Unrelated untracked `arena-z3-share.md` and
`fstar/Z3BvEquality.fst` are preserved. No generated producer or provenance
artifacts changed.

Toolchain: existing CMake/Ninja Release build, MSVC 14.52.37025 Hostx64/ARM64,
four build workers; native tests use two workers. Commands:

```powershell
& $env:ComSpec /c 'call "C:\Program Files\Microsoft Visual Studio\18\Enterprise\VC\Auxiliary\Build\vcvarsamd64_arm64.bat" >nul && cmake --build build --target shell test-z3 --parallel 4'
.\build\test-z3.exe /j:2 rewrite_arena arena_rewriter arena_bv_sharing arena_seq_rewriter arena_theory_plugins
python .\arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe --update
python .\arena_rewriter_unit_tests\run.py --z3 .\build\z3.exe
git diff --check
```

The five shared native suites passed (11.2 seconds); added model/lifecycle
regressions passed in `arena_rewriter` (10.59 seconds). Snapshot generation
passed for 91 fixtures (5.85 seconds). Of the original 87 cases, default-pair
textual differences fell from 41 to 32; the new array-alias guard adds one
expected difference, for 33 of 91. This is not a semantic failure count.
Final incremental build and replay passed; the five suites passed again in
11.0 seconds, all 91 snapshots matched, and `git diff --check` was clean.

Remaining work is broader branch/option parity, context inference proofs, and
any unsupported driver/theory signatures identified by further focused probes;
this is not an exhaustive port of every legacy reducer branch.

### Shared value-distinctness follow-up

On base `0e65dab3e`, `rewrite_builder::are_distinct` now centralizes sufficient
disequality checks. It handles numeric/Boolean and theory-plugin leaf values,
different datatype constructors, and recursively distinguishable constructor
fields, sequence units, finite-set singletons and constant arrays. Traversal
is iterative, memoizes expanded pairs, honors resource limits and resolves
current arena representatives. Unknown symbolic pairs return false; ordinary
uninterpreted functions are not assumed injective. No whole-term AST export
is needed, and there is no persistent cache to invalidate after rollback.

Array index comparison, basic equality/`distinct`, and datatype equality use
the helper. New native regressions cover nested/symbolic constructor fields,
strings and structured values, unknown controls, cancellation and replacement/
rollback in proof-on/off modes. The two new paired public fixtures are
`array_select_store_datatype_distinct` and `datatype_distinct_values`; both
exhibited missing reductions with the previous executable and now match legacy
output, including disabled select/store expansion.

The existing ARM64 Release `shell test-z3` targets rebuilt with four workers.
All five shared arena suites passed with two workers in 10.74 s end-to-end
(10.6 s runner wall time); the final incremental build took 12.33 s.
All 98 public snapshots matched; after the allocation-light traversal
refinement, the four distinctness fixtures matched again. These warm timings
exclude the earlier test-construction compile retry. Generated producers,
F* contracts and historical certification measurements are unchanged.

### Structured parameter and builder API follow-up

On base `a8fb0afc6`, `src\params\arena_params.hpp` declares structured common,
equation, linear and sharing controls. Arena consumers and native certified
adapters use typed accessors; existing Boolean/arithmetic/polynomial/BV options
reuse their existing parameter classes. Defaults and names are preserved,
including the explicit opt-in for full Boolean ITE expansion. Standard
`rewriter`-module settings now provide fallback, and explicit local values win.
The model-reconstructing simplifier's drop-definitions default is flagged so
an explicit global or local setting can override it.

The value predicate is now named `rewrite_builder::distinct`, paired with
`equal`; all native callers and tests were renamed. Array-backed set operations
use a single flat dispatch with a shared map constructor. Arena cancellation
checks use `ast_manager::inc()` without changing resource accounting.
Focused regressions, shared/certified selections and all 98 public snapshots
passed; exact selectors, timings and retry scope are in `ARENA_PROFILE.md`.

### Floating-point reducer follow-up

On base `4af44d6d0`, the missing active legacy FP branches were ported into
`arena\fpa_rewriter.cpp`: literal bit-pattern/real/FP/signed-BV/unsigned-BV
conversions, scaled real conversions in both argument orders, rounded signed/
unsigned BV conversion including internal aliases, optional hardware NaN
encoding, BV-to-rounding-mode decoding, wrapper reconstruction, symbolic
comparison direction/infinity rules, classification of real/integer conversions
and literal ITE branches, zero-multiplicand FMA lowering, and addition ordering.
No whole-term AST import/export is used by these reductions.

NaNs, distinct signed zeros, unknown rounding modes, out-of-range conversions,
opposite-zero min/max fallback and large-exponent guards are retained.
Unspecified conversions remain symbolic unless `hi_fp_unspecified` is enabled.
Wrapper reconstruction requires correctly positioned, adjacent extracts of the
same full-width source; matching widths alone are insufficient. Addition uses
the arena's structural ordering rather than legacy expression-allocation IDs.

The dedicated `arena_fpa_rewriter` selector covers direct native reductions,
zero import/export/materialization counters, proof-on/off extraction and
rollback. It also checks 2,160 concrete integer/classification boundary
instances against `mpf_manager` across four formats and all five rounding modes.
Keeping the new cases in their own manager avoids perturbing allocation-order-
sensitive fixtures in unrelated theory tests. `arena_theory_plugins` and
`arena_rewriter` also passed.

Nineteen `fp_port_*` SMT2/output pairs were added; the pre-port probe demonstrated
16 default-pair gaps. All 26 FP snapshots now replay successfully. Four new
pairs retain equivalent differences: BV equality orientation, integer strict
inequality normalization, and assertion ordering. These are not missing FP
reductions; two older FP pairs already differed textually. Snapshot agreement
and native proof checks are not new certified-producer or Pulse acceptance.
The dated matrix cells remain historical; the native applicability follow-up
is also recorded in `ArenaCertified.md`. Timings and retries are recorded in
`ARENA_PROFILE.md`.

### FP boundary, fallback and proof-object regressions

On base `64d97dc2c`, sixteen `fp_edge_*` source/output pairs extend the public FP
selection to 42 fixtures. They exercise all rounding modes, conversion ties and
range limits, precision loss, tiny-format overflow/underflow and signed zeros,
IEEE special encodings, exceptional/zero-addend FMA, and literal-branch ITE
classification. Controls preserve unknown rounding modes, unspecified
conversions, opposite-zero min/max, mixed symbolic ITE classification and
unsafe symbolic identities; these are not promises of additional reductions.

The native `arena_fpa_rewriter` suite adds independent expected rounding
results, signed-zero/subnormal checks, negative-factor FMA cases and eleven
fallback controls. Successful reductions retain proof-on/off, side-condition,
rollback and zero import/export/materialization checks. Full-driver fallback
checks require an unchanged term and, with proofs enabled, a reflexivity
proof. The driver's step counter includes visits, not just successful rewrites.

`arena_proofs` now checks 48 native proof objects and exports 28 new FP
examples, each requiring its rewrite equality to normalize to `true`. These
cover conversions (including the public-parser-supported internal aliases),
comparison direction/infinities, classification and FMA. All 56 new saved
SMT2 files replayed: inputs returned `sat`, negated proof equalities `unsat`.
BV-to-rounding-mode decoding and `bv_wrap` retain in-process native proof
coverage only: their internal operators are not exposed by the SMT2 parser.

The generator also refreshed the earlier twenty native proof objects and
their manifest counters. Existing dated F*/OCaml/native replay receipts remain
historical, tied to their recorded revisions/hashes; in particular, the
polynomial equality's current serialized normal form differs. No saved native
proof AST was replayed through an external checker, and no certified/Pulse
acceptance or matrix count was changed. The 42 public snapshots have ten
legacy/arena textual differences, including four new equality/arithmetic/add
ordering differences, not snapshot failures. Exact commands, timings and
test-construction corrections are in `ARENA_PROFILE.md`.

Before publication, test commit `c7596be70` was integrated with concurrent
`origin/arena` `a19a20355`. The upstream literal FP subtraction fix and shared
pre-dispatch were preserved. A rebuilt `shell test-z3` passed the FP,
proof-object and shared-arena selectors, all 42 FP snapshots, and all 56 saved
FP SMT2 replays. Only the intersecting native/public cone was rerun; upstream
certification campaigns and their measured visuals remain historical evidence.

### Opt-in syntactic factor plugin

On base `9b0bb9256`, `arena::factor_rewriter` ports the legacy syntactic
common-factor and product-sign reductions over Int/Real arena nodes. It is
composed with the arithmetic plugin, preserving the one-plugin-per-family
registration contract and certified-first dispatch. Enable it using the
structured `arena_factor` parameter (default `false`), for example
`(apply (using-params arena-simplify :arena_factor true))`.
This is not general polynomial factorization.

The port flattens signed sums/products, extracts common factors with
multiplicity, and builds zero-factor/sign cases for equality and all four
inequalities. Stable arena ordering replaces the legacy pointer-map order;
`BR_REWRITE_FULL` normalizes the generated Boolean/arithmetic expressions.
No AST import/export or legacy reducer calls occur in the implementation.
Cancellation uses `ast_manager::inc()`.

Validation: `arena_factor_rewriter`, `arena_rewriter`,
`arena_theory_plugins`, and six paired `factor_*` snapshots passed. Tests
compare against the legacy reducer semantically in both proof modes and both
numeric sorts; check zero import/export/materialization, rollback, defaults,
parameter updates/cache invalidation, global/local precedence and typed
binders. The new comparison tests distinguish equality from `<=` despite
their overlapping family-local operator numbers. This is native proof-checker
evidence, not a new F*/producer/Pulse certification campaign; dated matrix
cells remain unchanged. Timings and corrected attempts are in `ARENA_PROFILE.md`.
