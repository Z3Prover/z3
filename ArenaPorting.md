# Arena rewriter porting inventory

This inventory distinguishes **native rule coverage** from full legacy parity
and from F*-certified coverage (`ArenaCertified.md`). All native reducers operate
on arena handles; they do not call the corresponding AST rewriter as a fallback.
`arena-simplify` exposes the AST boundary as an opt-in tactic; ordinary `simplify`
and existing `th_rewriter` call sites are unchanged. Unsupported operators remain
unchanged. Proof labels alone do not certify new native rules.

## Existing families

| Family / legacy implementation | Native arena implementation | Ported | Remaining |
|---|---|---|---|
| Basic / `bool_rewriter` | `basic_rewriter.h/.cpp` | Boolean constants, NOT, junction flattening/idempotence/complements/absorption, equality, ITE, implication, XOR, distinct, relevant Boolean ordering/flattening switches | Broader legacy pattern/parameter parity; contextual ITE propagation and DAG-aware choices |
| Arithmetic / `arith_rewriter` | `arith_rewriter.h/.cpp` | Rational Int/Real folding, polynomial normalization, coefficient/monomial merging, bounded distribution/factoring, comparisons and integer rounding, div/mod/rem, powers, elementary transcendental identities, Int/Real conversions | Algebraic-number payload evaluation; broader divisibility/comparison/ITE normalization and exact parameter parity |
| Arrays / `array_rewriter` | `array_rewriter.h/.cpp` | Select/store identities, numeric/Boolean index discrimination, constant arrays, maps/as-array, select-over-ITE, store overwrite/store-back and configured ordering, selected array equalities | Full multidimensional/store-chain/equality normalization and sharing-sensitive legacy heuristics |
| Bit-vectors / `bv_rewriter` | `bv_rewriter.h/.cpp` | Modular constants/polynomials, Boolean BV operators, concat/extract/extensions/repeat, comparisons, shifts/rotates, div/rem, integer conversions, bit constructors/predicates and overflow; low arithmetic extraction over trimmable operands, known-low-zero multiplication masks and constant-field concat equality; modular additive equality cancellation and bounded default disjoint OR/XOR field packing; opt-in costed extraction, competing concat partitions, power-of-two multiplication and AND/OR factoring; query-root-aware guarded multi-action trials/replay | Retained-wide product alternatives, calibrated bit-blast cost, broader shared-user opportunities and legacy rule/parameter parity (see `ArenaRewritePlan.md`) |
| Quantifiers / legacy binder/DER support | `arena_der_rewriter.h/.cpp`, `quantifier_rewriter.h/.cpp` | Arena-only unused-declaration elimination, capture-avoiding shifts, lambda reductions, annotations and destructive equality resolution | Broader contextual quantifier transformations; not a separate theory plugin |

## Added native families

| Family / legacy implementation | Native arena implementation | Ported | Remaining |
|---|---|---|---|
| Strings, sequences and regex / `seq_rewriter` | `seq_rewriter.h/.cpp` | Concat flattening, empty elimination and constant coalescing; constant length/extract/at and in-range nth; contains/prefix/suffix/index and last-index, including contains through literal concat runs; replace/replace-all; integer, signed/unsigned BV and code conversions, including guarded integer/string round trips; ASCII digit/lexical predicates; generic empty/unit identities; regex closure normalization, adjacent literal merging and selected structural/range identities; bounded constant membership for literal/range/concat/union/intersection/difference/complement/star/plus/option; `coalesce_chars` | Regex loops/powers/derivatives/reversal/XOR and regex replacement; sequence maps/folds; advanced symbolic cancellation, regex and length propagation. Out-of-range nth and exhausted evaluation budgets remain symbolic; not full legacy parity |
| Characters / `char_rewriter` | `char_rewriter.h/.cpp` | Constant ordering, ASCII digit predicates, Int/BV conversions, selected ordering bounds, equality and `from_bv(to_bv(c))` | Full symbolic character/range normalization; out-of-alphabet BV-to-character applications remain unchanged |
| Floating point / `fpa_rewriter` | `fpa_rewriter.h/.cpp` | Literal arithmetic (add/sub/mul/div/rem/FMA/sqrt/round-to-integral), negation/absolute value, comparisons/classifiers; selected symbolic negation/absolute-value/NaN/self-comparison rules; SMT equality and rounding-mode equality | Conversions, bit-field construction, min/max and broader symbolic arithmetic |
| Finite domains / `dl_rewriter` | `dl_rewriter.h/.cpp` | Literal finite-domain ordering/equality, strict self-comparison and zero bounds | Relational-algebra operators |
| Pseudo-Booleans / `pb_rewriter` | `pb_rewriter.h/.cpp` | Constant/zero-coefficient removal; signed-coefficient interval bounds; singleton constraints and adjusted weighted residual constraints | Duplicate/complement merging, coefficient normalization and broader Boolean expansion |
| Recursive functions / `recfun_rewriter` | `recfun_rewriter.h/.cpp` | Quantifier-free definition compilation before reduction; arena argument substitution, nonrecursive unfolding and budgeted recursion for supported ground literal/constructor arguments | Quantified bodies, symbolic decreasing-constructor recursion, other literal families and full legacy termination analysis |
| Finite sets / `finite_set_rewriter` | `finite_set_rewriter.h/.cpp` | Empty/idempotent/absorption/difference/subset rules; membership through singleton/union/intersection/difference/range; empty/singleton/range size; empty/singleton map/filter and singleton equality | Bounded-filter quantifier/equality rules, map/filter distribution, range intersections and broader normalization |
| Finite fields / `ff_rewriter` | `ff_rewriter.h/.cpp` | Modular literal folding; add/multiply flattening and neutral/absorbing constants; negation/double negation, literal positional bitsum and equality | Coefficient/monomial collection, additive cancellation and affine equality solving |
| Datatypes / `datatype_rewriter` | `datatype_rewriter.h/.cpp` | Constructor selectors/recognizers, field updates and recognizers through updates; single-constructor accessor/update identities, constructor disjointness and injective equality | Symbolic recognizer canonicalization and subterm reasoning |

The legacy source is `datatype_rewriter.h`, not `dt_rewriter.h`. These plugins
are integrated into the default native registry. Remaining items are not silently delegated to legacy
rewriters. Performance and missing-rule priorities come from the reproducible
SMT-LIB comparison described in `ArenaRewritePlan.md`.

Optional families are registered when their declaration plugin is installed.
The boundary-level `rewriter_plugin::prepare` hook refreshes mutable definitions
before cache lookup and before reduction, and reports actual context changes for
lazy cache invalidation. Recursive-function templates retain declaration/variable
structure, not arena handles; per-operation recursion budgets are not reset by
recursive visits. No expression bodies are imported during reduction.

## Validation and scope

Use the native unit modules explicitly as well as `test-z3 /a`; run proof-enabled
cases, allocation barriers, cancellation/rollback and unsupported-operation
preservation. The Python arena tactic tests exercise model equivalence, proof
production and unsat-core labels. Benchmark seeds cover QF_BV, QF_SLIA and
QF_NIA; small curated/public samples are gap-discovery smoke tests, not evidence
of full SMT-LIB or theory parity. Record equivalence `unknown` separately.

Integrated validation passes all five arena unit modules, **151 regular unit
tests**, and **20 native proof examples**. The unchanged strict F* harness verifies
the expanded certified sources and byte-identical extraction; native tests check
548 BV certified instances plus 72 new Basic/Arithmetic instances and 28 fallback
controls. CLI/model/help and Python solver smokes pass. The optional determinism
linter was not run: clang-tidy and its compiled plugin are unavailable locally.
The extra legacy `finite_set_rewriter` suite also passes. The extra `finite_set`
solver suite fails at `src\test\finite_set.cpp:420`: its four-element cardinality
case returns unsat instead of sat. The same input fails with explicit
`(then simplify smt)`, without `arena-simplify`; that legacy solver path is
unchanged here. This failure is recorded separately from the passing native
arena finite-set regressions, not hidden in the regular-suite count.

The default (no-lookahead) pinned 25-input comparison proves all **100** equivalence obligations
and leaves two positive legacy-after-arena size gaps, both BV. Direct arena
outputs total 1,319/195/1,106 DAG nodes for BV/SLIA/NIA, respectively, versus
1,336/208/1,323 for legacy. These are size measurements, not speed claims:
arena tactic setup/reduction is slower on this small sample. Details, a measured
normal-form regression and remaining-rule priorities are in `ArenaRewritePlan.md`.

Result-local lookahead is implemented behind `arena_lookahead=true`, with bounded
trial construction/normalization, strict local cost improvement, isolated memo
state, undo-safe guarded replay and deferred winner proofs. Validation includes
seven Python regressions and 200 mixed BV composition checks alongside the passing
regular suite and native proof tests. The enabled 25-input run also proves all
100 equivalences, but grows the BV DAG total to 1,375 without reducing observed
bit-blast Boolean sizes. It remains experimental and disabled by default;
query-aware shared-user costing and multi-candidate speculative chains remain
unimplemented.
