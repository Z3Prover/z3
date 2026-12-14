# Certified arena rewrite progress

This report tracks migration from native arena rewriting to generated,
F*-verified rule producers. The matrix compares all theory rewriters; generated
certification currently covers Basic/Arithmetic schemas and BV identity,
structural, comparison, shift, conversion, overflow and division groups.
The first sequence/regex producer batch adds 18 checked algebraic schemas;
its evidence and intentionally partial matrix coverage are tracked in the
[sequence certification batch table](#sequence-certification-batches).
Certification of a group does not imply complete parity with every native
rule or parameter.




Rounds retain their measured branch snapshots. The arithmetic-polynomial and
15-rule BV milestones were verified in parallel; apparent regressions between
those historical snapshots are not removal of proofs. The merged replay
below measures their combined coverage.
Producer snapshots likewise record the evidence available in each report;
the final report-only integration restores the independently verified
symbolic arithmetic producer ticks without changing the tested checker.

## Table of contents

- [Proof progress](#proof-progress)
  - [Progress visualization](#progress-visualization)
  - [Measured rewrite unit tests](#measured-rewrite-unit-tests)
  - [Scoped proof-acceptance milestones](#scoped-proof-acceptance-milestones)
- [Per-rule implementation and certification matrix](#per-rule-implementation-and-certification-matrix)
  - [Basic / Boolean rewrites](#basic--boolean-rewrites)
  - [Arithmetic / polynomial rewrites](#arithmetic--polynomial-rewrites)
    - [Generated identities](#generated-identities)
    - [Generated literals, scalar distribution, and rounding](#generated-literals-scalar-distribution-and-rounding)
    - [Broader native polynomial rules](#broader-native-polynomial-rules)
    - [Comparisons and equality](#comparisons-and-equality)
    - [Division, modulus, remainder, divisibility](#division-modulus-remainder-divisibility)
    - [Casts, integrality, absolute value](#casts-integrality-absolute-value)
    - [Powers](#powers)
    - [Trigonometric, hyperbolic, exponential/logarithmic rules](#trigonometric-hyperbolic-exponentiallogarithmic-rules)
    - [Arithmetic-family indexed integer operations and complex rules](#arithmetic-family-indexed-integer-operations-and-complex-rules)
    - [Arithmetic evidence and certification boundary](#arithmetic-evidence-and-certification-boundary)
  - [Bit-vector rewrites](#bit-vector-rewrites)
    - [Arithmetic and polynomial organization](#arithmetic-and-polynomial-organization)
    - [Bitwise operations](#bitwise-operations)
    - [Extract, concat, extensions and repeat](#extract-concat-extensions-and-repeat)
    - [Signed and unsigned comparisons](#signed-and-unsigned-comparisons)
    - [BV equality](#bv-equality)
    - [Shifts and rotations](#shifts-and-rotations)
    - [Bit predicates and Boolean/BV constructors](#bit-predicates-and-booleanbv-constructors)
    - [Integer/BV conversions](#integerbv-conversions)
    - [Division, remainder and modulo](#division-remainder-and-modulo)
    - [Overflow predicates](#overflow-predicates)
    - [BV-result ITE and distinct helper hooks](#bv-result-ite-and-distinct-helper-hooks)
    - [Certification and fixture linkage](#certification-and-fixture-linkage)
  - [Arrays and array-backed sets](#arrays-and-array-backed-sets)
  - [Strings, sequences, regular expressions, and characters](#strings-sequences-regular-expressions-and-characters)
    - [Sequence certification batches](#sequence-certification-batches)
    - [Independent sequence checker milestones](#independent-sequence-checker-milestones)
    - [Seq-9: scalar-result checking and extraction containment](#seq-9-scalar-result-checking-and-extraction-containment)
    - [Seq-10: concat-aware predicates and certified leading containment](#seq-10-concat-aware-predicates-and-certified-leading-containment)
    - [F* compilation checkpoint](#f-compilation-checkpoint)
    - [Certification stages](#certification-stages)
    - [Sequence construction, length, and power](#sequence-construction-length-and-power)
    - [Sequence extraction](#sequence-extraction)
    - [Sequence `at`, `nth`, and `nth_i`](#sequence-at-nth-and-nth_i)
    - [Sequence containment](#sequence-containment)
    - [Sequence prefix and suffix](#sequence-prefix-and-suffix)
    - [Sequence first and last index](#sequence-first-and-last-index)
    - [Sequence replacement](#sequence-replacement)
    - [Sequence map, indexed map, and folds](#sequence-map-indexed-map-and-folds)
    - [String comparisons and conversions](#string-comparisons-and-conversions)
    - [Sequence equality and compact ground utilities](#sequence-equality-and-compact-ground-utilities)
    - [Regex concatenation](#regex-concatenation)
    - [Regex union, intersection, complement, difference, and XOR](#regex-union-intersection-complement-difference-and-xor)
    - [Regex closures, loops, powers, and ranges](#regex-closures-loops-powers-and-ranges)
    - [Regex reversal and derivative interfaces](#regex-reversal-and-derivative-interfaces)
    - [Regex membership and Boolean combinations](#regex-membership-and-boolean-combinations)
    - [Regex replacement inverse-image helper](#regex-replacement-inverse-image-helper)
    - [Regex equality and emptiness](#regex-equality-and-emptiness)
    - [Sequence fallback and public character-condition utility](#sequence-fallback-and-public-character-condition-utility)
    - [Characters](#characters)
    - [Excluded inactive sequence/character code](#excluded-inactive-sequencecharacter-code)
  - [Floating point and rounding modes](#floating-point-and-rounding-modes)
  - [Finite sets (not array-backed sets)](#finite-sets-not-array-backed-sets)
  - [Finite fields](#finite-fields)
  - [Pseudo-Booleans / cardinality constraints](#pseudo-booleans--cardinality-constraints)
  - [Datatypes](#datatypes)
  - [Finite domains and recursive functions](#finite-domains-and-recursive-functions)
  - [Binders, lambdas, and destructive equality resolution](#binders-lambdas-and-destructive-equality-resolution)
- [Checker integration and remaining gaps](#checker-integration-and-remaining-gaps)
  - [Integration with master's sort-indexed checker](#integration-with-masters-sort-indexed-checker)
    - [Arithmetic certification plan and progress](#arithmetic-certification-plan-and-progress)
  - [Lean SUCCESS / F* PARTIAL gap audit](#lean-success--f-partial-gap-audit)
    - [Measured outcome](#measured-outcome)
    - [Direct ports and supporting leaves](#direct-ports-and-supporting-leaves)
    - [Baseline rules without a successful complete checker](#baseline-rules-without-a-successful-complete-checker)
  - [Signed bit-vector theory: verified production milestone](#signed-bit-vector-theory-verified-production-milestone)
    - [Generated zero-dividend remainder milestone](#generated-zero-dividend-remainder-milestone)
    - [BV theory extension plan and progress](#bv-theory-extension-plan-and-progress)
- [External proof-checker evidence](#external-proof-checker-evidence)
  - [External Bool/BV proof replay](#external-boolbv-proof-replay)
  - [In-repository Lean proof replay](#in-repository-lean-proof-replay)
- [Architecture and trust boundary](#architecture-and-trust-boundary)
  - [Architecture and acceptance criteria](#architecture-and-acceptance-criteria)
  - [Guards and parameter preservation](#guards-and-parameter-preservation)
  - [Source modules](#source-modules)
  - [Proof verification performance](#proof-verification-performance)
  - [Trust boundary](#trust-boundary)
- [Historical implementation campaigns](#historical-implementation-campaigns)
  - [Previously completed pilot](#previously-completed-pilot)
  - [Basic and Arithmetic identity expansion](#basic-and-arithmetic-identity-expansion)
    - [Basic (Boolean operands/results only)](#basic-boolean-operandsresults-only)
    - [Arithmetic (both Int and Real)](#arithmetic-both-int-and-real)
  - [BV expansion inventory](#bv-expansion-inventory)
    - [Certified BV rule schemas](#certified-bv-rule-schemas)
    - [Verified identity batch](#verified-identity-batch)
    - [Full native inventory and extract/extension batch](#full-native-inventory-and-extractextension-batch)
    - [Concat/repeat batch](#concatrepeat-batch)
    - [Remaining structural/shift/predicate batch](#remaining-structuralshiftpredicate-batch)
    - [Final bit predicates, constructors and low-arithmetic batch](#final-bit-predicates-constructors-and-low-arithmetic-batch)
  - [Arithmetic and BV executable/proof-checker expansion (pre-merge validation)](#arithmetic-and-bv-executableproof-checker-expansion-pre-merge-validation)
    - [Proof certificates are measured separately](#proof-certificates-are-measured-separately)
    - [Validation and measured coverage](#validation-and-measured-coverage)
  - [Validation log](#validation-log)

## Proof progress

<!-- arena-progress:start -->
### Progress visualization

[![Latest theory-clustered proof progress](doc/arena-progress/progress.svg)](doc/arena-progress/replay.html)

[Interactive replay: open/download the HTML](doc/arena-progress/replay.html)
includes play/pause, round selection, theory filtering, search and per-rule
details. Open the downloaded file locally or serve it as a web page; GitHub's
file preview does not execute its controls. The file is self-contained and
makes no network requests.

<details>
<summary>Animated replay of the recorded certification rounds</summary>

![Recorded proof progress over time](doc/arena-progress/progress.gif)

</details>

Each core is one matrix rule, clustered by theory. Core color shows F* replay
coverage; gold diamonds/squares distinguish fully/partially certified
implementations. Left/right arcs show Carcara/sea-arena-lean's dated snapshot;
gray arcs denote missing or stale proof-artifact evidence. These external
results are not an external-checker time series. Missing historical producer
snapshots are unknown, not zero certification. A satellite aggregates a rule's
latest pending leaf occurrences; historical pending counts were not retained.
Links connect rules only to those aggregates, not to invented dependencies.
These are schema/fixture measurements, not exhaustive operand coverage.

The SVG, GIF and HTML are regenerated by `arena_unit_tests\run.py update`
and `arena_unit_tests\external.py report` from the checked-in round/result
snapshots. Install the rendering dependency with
`python -m pip install -r scripts\requirements-arena-progress.txt`.
Give each fresh replay a new `run.py update --round` label, even when coverage
is unchanged, so its timestamp remains recorded. Repeating an update on the
same snapshot is idempotent.
Producer-only milestones use `scripts\arena_progress.py --producer-round <name>
--producer-note <evidence>`; these retain and label the older F* replay timestamp
instead of claiming that proof replay was rerun.
<!-- arena-progress:end -->

<!-- arena-unit-tests:start -->
### Measured rewrite unit tests

Measured 2026-12-14T16:01:30.877967+00:00 against base revision `f7999016b7947f343e8ddf9df5e07ae0ebf30386` and the source/binary hashes in `arena_unit_tests\results.json`.

Each matrix row has a named `test_rNNNN` in `arena_unit_tests\test_rules.py`. The fixtures cover one representative guarded instance per row, not all branches. Native extraction checks the independently specified target (separately normalized unless an exact retained form is required), native proof structure, and the actual source/result conclusion. Targets allow alpha-renaming and, outside exact mode, associative/commutative ordering. Original native proofs and transported proof fixtures are saved under `build\arena_unit_tests\native`.

**New column:** `ACCEPT 0` means both the Pulse equality-calculus traversal/root check and every semantic rewrite-leaf check passed. `PARTIAL n` means the same structure/root checks passed but n leaf occurrences remain undischarged. Pending leaves are not semantic acceptance, and the count expands shared DAG occurrences. `MISMATCH` is an incorrect native result; `NATIVE ERROR` is a native exception; `UNAVAILABLE` means no well-sorted input is representable through the tested entry points. No checker time is reported when no proof was extracted. Replay does not change producer-certification ticks; new certified-unit-test ticks require a matching native result and zero pending leaves.

Semantic leaves use the existing Pulse focused arithmetic/BV entry points, then `Z3.Proof.Checker.check_node` with an empty datatype schema. Their existing typed theory/model assumptions still apply. Unsupported operators/sorts remain opaque and distinct; datatype schemas are not transported. Open binder leaves may remain pending. Thus PARTIAL describes this replay adapter's coverage, not an assertion that no other checker path can establish the rule. The C++ AST/proof transport and Cherry/C toolchain are trusted, not newly proved by these tests. Fresh refutation of the SMT input is never substituted for proof replay.

Nine sequence-helper rows and 4 legacy local-reducer rows exercise the actual native helper/reducer and wrap its returned equality in a rewrite leaf; those helpers do not themselves return proofs. Their `proof_origin` is recorded separately from ordinary driver-extracted and certified-producer proofs. Such leaves still require semantic checking and are not accepted merely for having a rewrite label.

**Timing:** milliseconds are medians of 5 warmed calls, including fixture construction, Pulse traversal, semantic leaf checks, and Python ctypes overhead; F* verification and C compilation are excluded. This is checker execution latency, not end-to-end solver time or a performance threshold. The generated fixture/control/adapter verification took 346.23 s; dependency verification took 437.73 s. Runtime: `Linux-6.18.64.2-microsoft-standard-WSL2-x86_64-with-glibc2.43`; compiler: `gcc-15 (Ubuntu 15.2.0-16ubuntu1) 15.2.0`. F*: `F* 2026.12.06`; SMT: `Z3 version 5.5.0 - 64 bit - build hashcode 5b7ff75a075667444aac8538cd84f7d77255f9c8`. Verification uses strict warnings and an SMT resource-limit factor of 16, without admitting modules or disabling proof obligations.

| Theory | Rows | Native matches | Proofs replayed | ACCEPT | PARTIAL | No replay | Sum ms |
|---|---:|---:|---:|---:|---:|---:|---:|
