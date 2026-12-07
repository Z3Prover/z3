# Certified arena rewrite progress

This report tracks migration from native arena rewriting to generated,
F*-verified rule producers. It covers the requested BV identity, structural,
comparison, shift, conversion, overflow and division groups. Certification of
a group does not imply complete parity with every native rule or parameter.

## Architecture and acceptance criteria

`arena_rewriter` owns separate family-indexed native and certified registries.
Certified `reduce` runs first; success bypasses native reduction. Failure rolls
back that attempt's allocations before fallback. Equality additionally tries
the operand sort family's certified equality hook.

Generated reducers inspect fresh node views and return construction plans.
`certified_rewrite_builder` interprets plans without calling native rewriters.
The BV reducer filters candidates through an independent applicability/binding
checker and its universal source/plan soundness theorem. Candidates without a
semantic certificate fail closed and retain native fallback.
The source application's declaration name annotates `replace`; proof objects
are built only during node-local proof reconstruction. Internal rule IDs are
not proof-label names.

A rule is complete only when its matching/plan checks and semantic schema are
strictly verified in F*, its generated C passes provenance checks, and native
tests establish the actual source/result identity, proof reconstruction and
rollback behavior. A plan-range refinement alone is **not** semantic
certification.

## Previously completed pilot

| Module | Certified schema | Status |
|---|---|---|
| Basic | Boolean double negation | Complete |
| Arithmetic | Binary Int/Real zero elimination | Complete |
| Arithmetic | Positive Int32 coefficient/bound rounding, with representable result | Complete |
| BV | Full-width extraction | Complete |

The pilot's strict F* verification, stateless C11 build, two arena suites,
SMT/CLI/Python smoke tests and byte-identical extraction passed before this
expansion. Rounding excludes the unrepresentable `a=1, b=INT32_MIN` result.

## BV expansion inventory

The planned expansion below is **complete**. The full gated inventory passes
**548 of 548 direct certified native applications**, with zero missing cases,
plus ten configured-div0 controls. This completes the planned schemas, not every
legacy BV rewrite. The batch sections retain the earlier measurements as history.

| Group | Implemented certified coverage | Unported native patterns |
|---|---|---|
| Identities | Double complement/negation; zero-length extensions; add/subtract zero; multiply one/zero; shifts by zero; rotations by width multiples; repeat once | General literal evaluation |
| Bitwise/constants | AND/OR idempotence; self-XOR; zero/all-ones identities and absorbers; complementary operands; NOT of zero/all-ones; NAND/NOR/XNOR expansion | General numeral combinations; full n-ary duplicate/complement cancellation and sorting |
| Polynomial organization | First-child associative flattening of add/multiply; subtraction to add-negation; negation distribution over addition | Arbitrary-position flattening; coefficient collection, monomial merging/sorting, factoring and `mul2concat` |
| Slicing/concat | Nested extracts; extracts of concat including crossing slices; adjacent extract merging; first-child concat flattening; extract through ITE and selected operators | Numeral concat/extract folding and arbitrary-position concat merging |
| Extensions/repeat | Same-kind fusion; sign extension of a positive zero extension; expansion to concat/fill; low and crossing extracts; repetition expansion | General numeral extension folding |
| Comparisons/equality | Signed/unsigned reflexivity and bound cases; strict/greater normalization; negated equality; concat equality splitting; width-one equality | General numeral comparison/equality folding |
| Shifts/rotates | Symbolic constant logical shifts; oversized logical/arithmetic shifts; constant rotations and extended rotations | Nonzero constant arithmetic-shift evaluation; arbitrary-size rotate-amount literals |
| Bit predicates/constructors | Bit2bool through extract/NOT/concat/ITE/bitwise operators/MKBV; MKBV expansion; comparison and reduction-bit constructors; carry/XOR3 expansion | General numeral bit evaluation |
| Int/BV conversions | Int2bv round trips at equal/narrow/wider widths; distribution over add/multiply/subtract/negation; signed-to-int sign case; unsigned concat-to-int | General numeral conversion folding |
| Division/remainder | Divisor one/minus-one/zero; unsigned powers of two; regular-to-internal division; configured div0 conditional lowering | General constant quotient/remainder evaluation and further algebraic simplifications |
| Overflow | Negation/division overflow; unsigned add/subtract; signed add/subtract sign formulas; widened unsigned/signed multiplication predicates | General constant evaluation |

All groups retain native fallback for unported patterns. No legacy AST rewriter
is invoked by the generated producer or plan interpreter.

### Verified identity batch

Selected-operand plans (kind 1, rule 101) now have connected certificates for
zero-length zero/sign extension (operators 18/19), repeat once (27), zero shift
amount or zero operand including ASHR (20--22), unary rotations by width
multiples (23/24), and numeral extended rotations by width multiples (25/26).
The five split modules strictly passed, as did 40 ghost positive fixtures at
widths 1/4/65/256 and five exact-binding mutation rejections. These changes are
integrated into the root proof sources; guarded regeneration, ABI/provenance
checks and the native build pass. The former first gap, heterogeneous concat
flattening, is now certified. Diagnostics collect all missing cases before
the final `missing == 0` assertion. Native fallback never counts as success.

### Full native inventory and extract/extension batch

Before the extract/extension batch, the original 493 positive cases yielded
369 certified successes and 124 missing certificates. Forty additional cases
cover NAND/NOR/XNOR, zero-operand shifts,
extended rotations by width multiples, repeat expansion and nested sign/sign
extension. The first resulting inventory yielded 401 successes and 132 missing cases.
After integrating the extract/extension batch it yields **443 successes and 90
missing cases out of 533**, plus ten passing configured-div0 checks. Successful cases validate
the actual source/result, declaration-name annotation, deferred proof conditions,
arena invariants and rollback. Missing cases allocate no nodes and remain failed;
the suite deliberately fails its aggregate acceptance assertion. The initial
full inventory exposed existing coverage beyond the first gap; the subsequent
42 successes follow the new proof integration.

The additional 42 accepted applications cover nested extraction, low extraction
through extensions, adjacent-extract merging, extension fusion including
sign/sign, sign-over-positive-zero-extension, and Int/BV round trips at equal,
narrower and wider widths. Repeat expansion and concat flattening were accepted
in the subsequent batch below; other unconnected patterns remain fail-closed.

Kind-7 extraction and kind-8 extension connections are strictly verified in
staging, including 13 positive and eight rejection fixtures. The complete
Extended module passed in 579.092 seconds and the facade in 25.504 seconds.
Minimal metadata, operand, source and existing-plan projections reduce the
previous 60.28-second timeout to a 0.00-second composition goal, without changing
limits or semantic contracts. The two root sources are byte-identical to the
verified staged artifacts, and the matching production caches are integrated.
The first production extraction rejected reachable unbounded-integer arithmetic
(`UInt32.v`) in `extraction_checked`. The repair replaces
reachable geometry with guarded UInt32 comparisons, additions and subtractions;
the proof chain, BV producer, existing fixtures and ten new signed-limit/wrap
controls pass strictly. BV-producer C extraction also passes.
The complete eleven-module production verification, C extraction, ABI/provenance
checks and shell/test/library/Python build now pass. The native storage suite
passes; the certified suite validates all 443 accepted applications and fails
only its aggregate assertion for the remaining 90 missing certificates.

### Concat/repeat batch

Heterogeneous concat flattening (100) and repeat expansion (118) pass the complete
strict proof chain, producer verification, 16 positive and 16 rejection fixtures,
and C extraction (31.476 seconds). The verified Model/Extended sources and matching
caches are integrated. Production generation, ABI/provenance checks, native build,
storage tests and accepted source/result/proof/rollback controls pass.
The native suite now also exercises heterogeneous arity-four concat flattening
to an arity-five result and repeat-five expansion, covering variadic argument
tables and source-tail traversal. These two additional cases raise the final
acceptance inventory to 535. The batch adds ten successful native applications:
four concat-flatten cases, four repeat-three cases and both variadic controls.
The measured inventory at that stage was **453 passing / 82 missing out of 535**.

### Remaining structural/shift/predicate batch

The next staged batch connects the 34 structural, 15 shift/rotation and 18
comparison/reduction/equality cases: 67 of the 82 previous gaps. The complete
strict proof chain, 22 positive/30 rejection fixtures and mandatory C extraction
pass. Verified Model/Extended/facade sources and matching caches are integrated.
The production eleven-module verification, C extraction, ABI/provenance checks,
native build and storage suite pass. All 67 expected applications are accepted,
bringing the native inventory to **520 passing / 24 missing out of 544**.
Successful applications pass source/result, proof, declaration-name, invariant
and rollback checks; the certified suite fails only its zero-missing assertion.

The final proof scope also includes the draft low-bit ADD/MUL/NEG extraction
variants of recipe 111. Nine native cases at widths 4/65/256 now exercise these
variants, raising the acceptance inventory to 544. At that stage they remained
fail-closed alongside the final bit2bool/MKBV cases.
Bit2bool through extraction now explicitly checks that the factor width fits
`INT32_MAX`; a wide rejection and ordinary-width preservation control cover it.

### Final bit predicates, constructors and low-arithmetic batch

The final batch connects all 24 remaining applications: 15 bit2bool/MKBV cases
and nine low-bit ADD/MUL/NEG extractions. Recipes 120/121/123/124/125/126 preserve
the original LSB-indexed Boolean operands, exact extraction index, heterogeneous
concat child widths, ITE condition/branch IDs, arbitrary-arity bitwise operands
and the reversed BV1-ITE concat used to construct MKBV. Recipe 111 handles low
extraction through arbitrary-arity ADD/MUL and unary NEG. The independent runtime
checker binds every emitted field and checks the geometry and policy conditions;
the universal theorem proves actual source/plan equality over faithful snapshots.

The complete strict proof chain, 11 positive/16 rejection fixtures, public
fixtures and mandatory C extraction pass. Fresh staged verification took
24.765 seconds for Model, 163.368 for Common, 332.203 for Extra, 625.497 for
Extended, 36.740 for the facade, 40.536 for the producer and 40.903 for PilotTests;
full producer C extraction took 30.087 seconds. Production replay uses validated
dependency caches, not unchecked assumptions.

Four further native controls cover MKBV4, bit selection from MKBV4 and
heterogeneous variadic concat, and bit selection through n-ary XOR. The final
inventory is **548 certified successes, zero missing**. Production generation,
shared ABI/provenance, C11 compilation, storage and direct producer suites pass.
Every accepted case passes actual source/result, declaration-name, deferred-proof,
invariant and rollback checks. Parameter/fallback controls and the ten separate
configured-div0 parity cases also pass. No fallback counts as certified success.

## Guards and parameter preservation

- BV values and identities are width-indexed; ordinary BV literals are not
  restricted to 32 or 64 bits. Literal views expose zero/one/all-ones,
  signed-min/max and power-of-two classifications.
- Machine-sized literal payloads are used only for recognized shift/rotate
  amounts. Other amounts remain native fallback.
- Identity matches use current representative handles; structurally equal
  terms stored under different handles can still require native fallback.
- Width/index addition is checked before generated machine arithmetic.
  Generated declaration indices/counts must also fit Z3's signed integer
  parameter representation. Widened multiplication recipes require room for
  the doubled declaration width.
- New extraction plans cap the operand width at `INT32_MAX`, validate indices
  and preserve the output width. Extension plans cap child width plus count at
  `INT32_MAX`, matching native signed-size addition. Repeat expansion checks
  positive representable count, nonoverflowing count times child width, and
  exact output width. Existing-node identities do not impose a global BV-width
  cap because they construct no indexed or resized application.
- `flat`, `bv_extract_prop`, `elim_sign_ext`, `bv_not_simpl`, `bit2bool` and
  `split_concat_eq` continue to gate their transformations.
- `hi_div0` preserves the native distinction between hardware total division
  and configured div0-function lowering. Signed divisor-one handling excludes
  width one, where the one bit represents minus one.

## Source modules

| File | Responsibility |
|---|---|
| `fstar\Z3ArenaPilot.fst` | Shared views/plans and the original pilot checker/lemmas |
| `fstar\Z3ArenaBvRewriter.fst` | Generated BV matching, guarded plan selection and producer refinements |
| `fstar\Z3ArenaBvSemantics.fst` | Expanded semantic proof development |
| `fstar\Z3ArenaBvCertificateModel.fst` | Snapshot semantics, applicability/binding checks and plan interpretation |
| `fstar\Z3ArenaBvCertificateCommon.fst` | Shared projections and basic certificate proofs |
| `fstar\Z3ArenaBvCertificateExtra.fst` | Extra structural, comparison, conversion and shift connections |
| `fstar\Z3ArenaBvCertificateExtended.fst` | Extended rule connections |
| `fstar\Z3ArenaBvCertificates.fst` | Stable public certificate API and soundness dispatch |
| `src\ast\arena\certified_bv_rewriter.cpp` | Family adapter and operand-theory equality hook |
| `src\ast\arena\certified_rewrite_builder.cpp` | Fresh metadata and construction-plan interpretation |
| `src\test\arena_rewriter.cpp` | Direct producer, source/result, proof, rollback and fallback tests |
| `fstar\tools\build_arena_pilot.py` | Strict verification, C extraction, shared ABI/provenance checks and reproducibility |

## Proof verification performance

The certificate decomposition above is **strictly verified**. A profile of 828
completed monolithic proof queries found individual goals taking 39.39 seconds
in overflow, 20.78 seconds in equality, 16.72 seconds in argument-list value
reconstruction and 14.10 seconds in shift projections. These measurements are
per goal, not whole-module runtimes.

The refactor separates stable snapshot/plan semantics and common bookkeeping
from independently cached rule-group proofs. Shape, operand and source/plan
projection lemmas expose only the facts needed by each value-level law;
composition proofs use bounded local unfolding rather than repeatedly opening
the whole faithful snapshot and plan interpreter. Semantic contracts and strict
verification remain unchanged: no admitted goals or numeric-kind approvals.

The generator now lists dependencies bottom-up, records each module's wall
time, and retains SMT query statistics in `build\arena-pilot\verification.log`.
F* already reuses valid unchanged checked modules without new SMT queries.
The eleven-module pipeline passed strict verification, C extraction, ABI and
provenance checks. The native shell, test, library and Python targets built,
and the arena storage suite passed. The final strict native producer test
validates all 548 expected applications directly, with zero missing certificates.
It still does not accept native fallback as certified success.

| Split module | Fresh strict verification |
|---|---|
| Model | 12.49 seconds |
| Common | 157.21 seconds |
| Extra | 339.91 seconds |
| Extended | 236.75 seconds |
| Public facade | 11.50 seconds |

The former complement-projection goal canceled after 85--95 seconds. Exact
numeral bindings and separate fidelity, source, basic-plan and constant
projections reduce the composition goal to 0.00 seconds; the largest supporting
source-projection goal takes 1.12 seconds. Cached replay of all five modules
passes without SMT queries, with roughly 25--35 seconds of loading overhead per
invocation. The improvement is localized proof robustness and incremental
reuse, not elimination of all fresh-verification cost.

## Trust boundary

F* establishes local rule schemas and producer obligations, not the entire
arena implementation. Faithful native views, construction-plan interpretation
(including variable-length argument traversal), arena mutation, proof
reconstruction, extraction and C compilation remain explicit trusted parts.
Operator-name annotations alone do not certify arbitrary rewrite leaves.

## Validation log

| Check | Expansion status |
|---|---|
| Shared-view and producer safety verification | Candidate geometry guards, wide signed/unsigned concat controls and independent certificate-binding mutations strictly passed |
| Expanded semantic schemas and producer linkage | 200 value-level lemmas and all planned identities, structural, conversion, comparison, shift, overflow, division, bit2bool/MKBV and low-arithmetic certificates strictly verified/extracted/integrated |
| Generated C/header ABI and provenance | Complete eleven-module verification/extraction/ABI/provenance pipeline passes with the guarded UInt32 checker repair |
| Native build and direct producer tests | Guarded build and storage suite passed; all 548/548 gated applications pass, zero missing |
| Deferred proofs and rollback | All 548 successful gated cases pass; negative controls allocate no nodes and roll back cleanly |
| Parameter/fallback controls | Disabled-parameter controls and ten configured-div0 parity cases pass in the gated inventory |
| Full native unit suite | `build\test-z3.exe /a /j:8`: 148 passed, zero failed, 25.6 seconds |
| Native proof examples | All 20 regenerated examples pass; archived equivalence inputs are unchanged and all 20 replay as `unsat` |
| Byte-identical regeneration | Generator `--check` passed for all eight C/header files and source/generated-file provenance |
| SMT, CLI and Python smoke tests | Passed |

Git attributes preserve the exact verified bytes of provenance inputs and
generated files across checkouts. Extractor-produced EOF blank lines are retained
instead of hand-editing generated C or churning verified proof sources.
The delivery branch is `arena`; its history identifies the published revision.

The first expanded control-test run hit SMT resource limits on locally bound
request records. Closed top-level fixtures preserve the same assertions and
strict verification now passes. The generated draft compiles as C11.
The new producer gate and certificate-mutation controls also strictly verify;
the controls use a closed top-level result fixture to avoid SMT unfolding
timeouts. Arbitrary-size Int numerals are not interpreted using an unavailable
Int32 payload; a large-literal conversion regression has been added.
The repeat-count geometry guard initially exposed an eager-normalization
`Division_by_zero` in F*. An explicit zero-count conditional preserves the
same intended applicability and avoids evaluating the division at zero.
Producer verification and the added zero-count, overflow, width-mismatch and
wide-construction controls strictly pass.

SMT equivalence checks for wide division, overflow predicates and
mixed Int/BV round trips exceeded the test oracle's resource limit. These
adapter cases are tested exhaustively at widths 1 and 4, and with zero, one,
signed maximum/minimum and all-ones values at widths 65 and 256. Boundary
sampling is not a universal proof: the corresponding F* semantic certificate
remains required. Other symbolic cases use the existing SMT equivalence oracle.
