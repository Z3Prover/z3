# Sequence proof-checker gap plan

The measured starting point is 359 whole-matrix ACCEPTs, including 14
sequence/regex rows (eleven added by Seq-5). Producer certification is a separate
track (66 Seq/regex schemas initially; 67 after Seq-9); a producer tick does not
discharge a checker leaf.

## Executable milestones

| Milestone | Target new ACCEPT rows | Implementation and proof foundation | Status |
|---|---:|---|---|
| Seq-6: regex Boolean algebra | At least 10 | Extend canonical typed AST transport and `Z3.Regex.RewriteDispatch` for union, intersection, complement, difference and XOR. Prove language equivalence from primitive meanings, including malformed-declaration and wrong-target controls. | Complete: 19 new ACCEPT rows |
| Seq-7: sequence construction and boundaries | At least 10 | Add independent typed sequence checking for empty/unary concatenation, empty/negative/full-window/unit extraction and empty/negative/unit access. Reuse list semantics and established boundary lemmas; do not constrain out-of-bounds element access. | Complete: 14 new ACCEPT rows |
| Seq-8: sequence algebra | At least 10 | Certify concat reassociation, empty/nonpositive/unit/nested powers, bounded power expansion and replacement identities from list semantics. Preserve the native symbolic multiplication step in nested-power proofs. | Complete: 11 new ACCEPT rows |
| Seq-9: scalar results and native transport | At least 10 | Prove length and containment/prefix/suffix rewrites with typed scalar reflection, align native binary integer transport, and extend the certified producer with same-source extraction containment. | Complete: 11 new ACCEPT rows and one producer schema |
| Seq-10: concat-aware predicates | At least 10 | Prove singleton containment, concat distribution, prefix/suffix cancellation and unit-equality obligations; extend the producer with leading-pair containment. | Complete: 13 new ACCEPT rows and one additional partial producer |
| Seq-11: length-aware traversal | At least 10 | Prove concat-prefix skipping, reached-unit access, exact-length exhaustion and redundant outer extraction from primitive list bounds. Extend the producer with both redundant-outer-extract schemas. | Complete: 12 new ACCEPT rows and two complete producer schemas |

For each milestone, count newly ACCEPTed matrix rows against the preceding
published measurement, not test instances, operand orientations or producer
schemas. Check unmodified native endpoint/leaf ASTs before an expensive full
campaign; helper-built fixtures alone can agree on an incorrect transport tag.
Verify the complete local proof closure and affected checker clients,
build the native exporter with the available core budget, then run a complete
matching native/Pulse campaign. Require at least ten new ACCEPT rows and no
coverage regressions. Update `ArenaCertified.md`, its dated history and all
SVG/GIF/HTML visualizations before committing and pushing. Preserve external
checker results and historical rounds. Trigger and check the bench publisher
after every successful arena push.

### Seq-6 evidence

The first full native/Pulse campaign independently ACCEPTed nineteen new regex
rows: r0851-r0856, r0858, r0868-r0871, r0874-r0875, r0877 and r0879-r0883.
There were no lost ACCEPTs. Whole-matrix coverage increased 359 -> 387; the
other nine gains (r0205-r0213) are previously landed arithmetic work.
All 451 compiled controls passed, including 50 new Boolean-regex positives
and eight negatives. The complete 18-source semantic closure and 231-source
production checker closure passed strict verification. The artifact suite
passed 1,618 tests with four unsupported-input skips. The matching integrated
replay retains the concurrent array-producer milestone and all historical rounds.
Sequence/regex coverage increases 14 -> 33 of 418 matrix rows.
Published milestone: `1aba5143e`.

### Seq-7 evidence

The complete replay independently ACCEPTs fourteen new sequence rows:
r0584-r0585, r0607-r0608, r0613-r0615, r0638-r0641, r0644-r0645 and r0795.
The extra equality fixture uses empty-concat rewriting, checked congruence
and reflexivity; it does not certify the complete equality-normalization
algorithm or add a producer tick. No non-sequence gains or lost ACCEPTs occur.
Whole-matrix coverage increases 387 -> 401; sequence/regex coverage increases
33 -> 47 of 418 rows. All 515 compiled controls pass, including fifty new
positive and twelve negative boundary cases over String and integer sequences,
and two equality-context controls through the actual kernel fallback.
The complete 14-source sequence semantic closure and expanded 233-source
production checker closure pass strict verification. Native extraction passes
1,141 cases with the same four unsupported inputs. Generic empty-sequence
transport now validates and preserves its legitimate sort parameter.
The first artifact audit also caught seven increased PARTIAL leaf counts:
transport tags 200-202 collided with datatype schema tags. Sequence/regex
transport now reserves 400-416, with direct equality-context regression controls.
The final matching replay preserves every previously accepted row and every
existing pending count; no baseline is raised. Historical branch snapshots
are retained unchanged, including the concurrent datatype-producer milestone.
A separate full replay records their merged state rather than rewriting either
branch's evidence. Sequence implementation checkpoint: `e6057ae18`.
The final artifact/runtime suite passes 1,682 tests with four unsupported-input
skips; reporting, history and external-adapter tests also pass.

The final integration also preserves the independently published BV-conversion
milestone (`a250ccf34`). Its fourteen gains are not sequence gains. The combined
full campaign records 415 whole-matrix ACCEPTs, still 47 Seq/regex ACCEPTs,
235 verified production sources, 556 compiled controls and 1,723 passing
artifact/runtime tests with four unsupported-input skips. Against each branch's
published baseline there are no lost ACCEPTs or increased pending counts.
All 68 producer source/generated hashes and existing external results are retained;
Seq/regex producer coverage remains 66 schemas.

### Seq-8 evidence

The first complete native/Pulse replay independently ACCEPTs eleven new rows:
r0586, r0598-r0600, r0603, r0725-r0728, r0730 and r0951. Whole-matrix
coverage increases 415 -> 426, and sequence/regex coverage increases
47 -> 58 of 418 rows, with no lost ACCEPTs or increased pending counts.
All 235 production proof sources, 22 fixture modules, 1,141 native cases and
600 compiled controls pass. The new algebra fixture adds 28 positive and
16 negative controls across String and integer sequences. Producer coverage
remains 66 Seq/regex schemas; no new external checker run is claimed.

The regex gain r0951 uses replacement-identity checking plus congruence inside
membership; it does not certify general membership simplification.
Nested-power semantics and the symbolic multiplication intermediate are
proved, but r0601 still has one pending leaf and is not counted as an ACCEPT.
Implementation checkpoint: `8ed8e3e0f`. The concurrent fifteen-row BV
overflow publication (`ca1533d69`) is retained by merge `fd2b73639`;
its gains are not sequence gains. The fresh complete combined replay records
**441 ACCEPT / 700 PARTIAL / 4 UNSUPPORTED**, still **58 Seq/regex ACCEPTs**,
with all **239 production proof sources**, **23 fixture modules** and
**692 compiled controls** passing. The matching artifact/runtime suite runs
**1,859 tests**, with four expected unsupported-input skips. Against both the
published BV baseline and the owned sequence replay, no ACCEPT is lost and no
pending count increases. All 68 producer hashes, frozen historical rounds and
external-result columns are retained. The final publication updates the measured
history and SVG/GIF/HTML visualizations together.

### Compilation checkpoint before the next coverage round

The BV fixtures now use the narrow, fully verified
`Z3.Checker.BvRewrite` Pulse interface and shared `ArenaBvBuilders`
constructors instead of importing other expensive tests. The actual dependency
graph confirms that linear, bitwise and slice verification is independent:
none imports another heavy BV fixture, `InMemory`, or Seq/regex modules.
NBE is enabled for all three computational fixtures. All assertions, contracts,
controls and resource limits are retained.

A forced recheck of the original linear fixture with NBE takes **106.06s**;
the earlier **10.49s cache hit is not a proof-checking measurement**.
The changed fixtures have approximately **108/36/202s** of profiled
declaration checking for linear/bitwise/slice. They no longer form a serial
dependency chain. The merged upstream work also separates model-free BV
geometry/numeric lemmas from quantified model proofs.

The complete combined checkpoint verifies **253 proof sources**, **24 fixture
modules**, **1,141 native cases**, **761 compiled controls** and **1,929
artifact/runtime tests** (four expected skips). It retains **455 ACCEPT / 686
PARTIAL / 4 UNSUPPORTED**, with every status and pending count exactly equal to
the published arithmetic baseline `efdc0aaff`. The fourteen retained arithmetic
gains are not new sequence gains; Seq/regex remains **58/418** and this
optimization adds **zero ACCEPTs**. The report and visual history record that
distinction explicitly.

The 52 reporting/provenance tests and native/Python/help smoke checks pass.
The checker-scope suite has one existing prioritization-test failure, reproduced
with the published manifest too: duplicated BV semantics entries split the
mock priority batch. It is not counted as a passing test or changed here.
Resume the two-minute coverage schedule after publication, starting with the
remaining dependency-ordered backlog below.

### Seq-9 evidence

The complete native/Pulse replay independently ACCEPTs eleven new rows:
r0588-r0589, r0596, r0601, r0663-r0664, r0666-r0667 and r0684-r0686.
Sequence/regex coverage increases **58 -> 69 of 418 rows**. Scalar checking
uses primitive sequence/integer/Boolean meanings, closed-term typed reflection
and 34 positive plus 20 negative controls across String and integer sequences.
The native binary Int tags are 2/17, not the general arithmetic tags 23/24;
independent native-shaped fixtures now exercise that distinction. This also
resolves the old r0601 nested-power gap rather than counting a proved helper
whose native intermediate still fails checking.

The first matching integrated campaign verifies 257 production proof sources
and 25 fixture modules, passes 1,141 native cases and 827 compiled controls,
and runs 1,995 artifact/runtime tests with four expected skips. It records
**467 ACCEPT / 674 PARTIAL / 4 UNSUPPORTED**, with no lost ACCEPTs or increased
pending counts against `d5721e091` or the retained arithmetic baseline
`7700a97df`. Implementation checkpoint: `520124c89`.

The certified producer simultaneously gains the generic
`contains(s, extract(s,i,n)) -> true` schema, increasing **66 -> 67**.
The proof covers arbitrary element types and signed extraction bounds from
primitive list semantics. Full producer verification/regeneration and direct
native tests pass in both proof modes, with same-source positives and
wrong-source/metadata refusals. The ghost integer valuation does not change
the C ABI. No ordinary non-certified arena implementation or external checker
success is claimed.

The final integration retains the newer guarded-division/modulo milestone
`9a40e0ca0` in merge `92837ed2b`. Its fresh complete replay records **470
ACCEPT / 671 PARTIAL / 4 UNSUPPORTED**, still **69 Seq/regex ACCEPTs**,
and passes all **257** production proof sources, **25** fixture modules,
**839** compiled controls and **2,007** artifact/runtime tests (four expected
skips). Every prior ACCEPT and pending-count improvement is retained against
both published baselines. All 68 producer hashes, historical frames and
external-result columns are preserved, and all progress visualizations are
updated together. The 158 native unit tests, current producer and SMT/Python/help
smoke checks, and 52 reporting/provenance tests also pass (four optional skips).

### Seq-10 evidence

The matching complete replay independently ACCEPTs thirteen new rows:
r0668-r0669, r0671, r0674-r0675, r0691, r0693-r0696, r0793, r0798 and r0818.
Sequence/regex coverage increases **69 -> 82 of 418 rows**. The checker uses
primitive list/Boolean meanings, strict typed ASTs and closed-term reflection.
All 19 native rewrite leaves in the initial ten target rows pass independently;
unit injectivity and one-vs-two-unit equality checking discharge three more
matrix fixtures. Ground integer equality reuses the existing arithmetic checker.
The additional 32 positive/20 negative controls cover String/integer sequences,
wrong metadata/children/targets, open terms and nested-sequence elements.

The certified producer simultaneously gains the exact binary pattern
`contains(a ++ (b ++ c), a ++ b) -> true`, proved for arbitrary element types.
The broad structural-window row is **partial**, not a new complete schema:
fully certified Seq/regex producer coverage stays **67**. Native validation
passes **334** Seq/regex applications and **108** fallback controls in both
proof modes. All **70** producer source/generated hashes match the verified
regeneration. The complete integrated replay and full artifact/runtime audit
preserve every published ACCEPT and pending-count
improvement, including the concurrent arithmetic updates. Exact control/test
counts and integrated outcomes appear in the latest measured report round.
All 158 native unit tests, required smoke checks and 52 reporting/provenance
tests pass (four optional skips). The new history frame and all SVG/GIF/HTML
visualizations distinguish the thirteen checker gains from the partial producer.
Implementation checkpoint: `86e772a41`.

### Seq-11 evidence

The complete native/Pulse replay independently ACCEPTs twelve new rows:
r0619-r0621, r0628-r0629, r0634-r0636 and r0646-r0649.
Sequence/regex coverage increases **82 -> 94 of 418 rows**, with no lost
ACCEPTs or increased pending counts. `Z3.Seq.TraversalLaws` proves prefix
skipping, extraction length bounds and redundant outer windows directly from
lists, following the signed/clipped substring convention in `StrFuns.lean`.
`Z3.Seq.TraversalDispatch` uses the existing primitive sequence/integer model
and closed-sequence typed reflection. It checks nonnegative residual offsets
before skipping; arbitrary signed symbolic residuals are refused.

All **15 unmodified native rewrite leaves** in the twelve target rows pass
preflight. The native `0 + len(B)` intermediate is retained after consuming
a unit; existing arithmetic checking discharges the following simplification.
The complete **20-source** traversal closure, actual checker/replay clients,
and **28 positive / 20 negative** controls pass strict verification without
resource increases. The matching full campaign passes the **complete production
closure**, **31** fixture modules and **1,141** native cases, retaining
four unsupported inputs. Exact integrated controls and artifact/runtime totals
appear in the latest measured report round.

The certified producer gains both complete outer-extract identities
`extract(extract(s,p,n),0,len(s))` and `extract(extract(s,p,n),0,n)`, including
negative inner offsets/counts. Fully certified Seq/regex producer coverage
increases **67 -> 69 schemas**, covering **37 full matrix rows**; row r0669
remains among the **20 partial rows**. Producer proofs share the
generic list-bound theorem, not checker answers or assumed rewrite equations.
All **71** retained producer source/generated-file hashes are unchanged.
Verified finite-field-only regeneration adds two proof sources and their
C/header files, and refreshes the generator's registration hash, for **76**
matching provenance entries.
Native validation passes **346** Seq/regex applications and **120** fallback
controls in both proof modes. The complete native suite and SMT/Python/help
smoke checks pass. Historical rounds from both concurrent branches and
external-result columns are retained. The final merged replay preserves the
finite-set publication as well as all twelve sequence gains.
Implementation checkpoint: `6f4a9ed1c`.

The merged finite-field normalizer exposed a missing typed transport: its
double-negation proof had two pending leaves instead of one. Exact field
moduli, numerals and operator tags now reach the existing proved polynomial
checker. The real proof ACCEPTs with four positive/eight negative regression
controls; finite-field gains do not count toward the Seq-11 milestone.

## Remaining dependency-ordered backlog

| Gap | Required semantic work before acceptance |
|---|---|
| Length arithmetic and in-bounds element access | Seq-11 checks length-sum prefix skipping, reached-unit `at` and exact-length exhaustion. Add literal/nested arithmetic normalization and typed `nth`/`nth_i` projections with explicit bounds; keep `nth_u` uninterpreted. |
| Remaining contains, prefix, suffix and membership | Seq-10 adds singleton containment and binary concat/prefix/suffix cancellation proofs. Extend these bounded structural patterns to general vector traversal, checked contextual premises and singleton-language membership; distinguish String from arbitrary element sorts. |
| Remaining concat normalization and literal folding | Reassociation and empty-concat flattening are checked by Seq-8; literal folding still needs String code-point transport and ordering evidence. |
| Nested slicing, compact powers and concat traversal | Seq-11 checks the two redundant outer windows and bounded binary prefix traversal. Add general window composition, prefix extraction/reassembly, minimum/maximum bounds and compact powers with overflow-free host-side indices; do not generalize these patterns to the full traversal algorithms. |
| First/last occurrence search | Certified search with starting-offset clipping, the `-1` failure convention and first/last-occurrence extremality; do not assume an occurrence is minimal. |
| Sequence equality and compact ground utilities | Seq-10 checks unit injectivity and one-vs-two-unit contradictions. Add general endpoint cancellation, length-split disjunctions, exact ground equality and budgeted expansion using the checked length/literal foundation. |
| String/character comparisons and conversions | Lexicographic order, code-point limits, numeric parsing/printing and invalid-input conventions; preserve the distinction between characters and arbitrary sequence elements. |
| Regex loops, ranges and reverse | Repetition bounds, alphabet/code-point limits and congruence with complete language semantics. |
| Nullability, derivatives, inclusion and ground matching | Certified recursive algorithms and termination/budget evidence, not assumed analysis answers. |
| General replacement, conversion, map and folds | Seq-8 covers basic first-replacement identities only; retain the remaining search, replacement-all, higher-order/array and boundary work. |
| Contextual rewriting and open terms | Explicit checked premises and context dependencies, capture-avoiding lifting under binders, then discrimination-tree indexing; never certify an ambient-context assumption as an unconditional rewrite. |

These are not counted as complete or ACCEPTed merely by appearing in the plan.
