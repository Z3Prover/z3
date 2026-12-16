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
| Seq-12: clipped windows and length bounds | At least 10 | Prove numeric window composition, prefix-window clipping/reassembly, shared offset/count skipping, nonpositive length arithmetic and nested-concat length reflection. Extend the producer with own-length and positive-scaled-length exhaustion. | Complete: 10 new ACCEPT rows and four guarded producer schemas |
| Seq-13: literal content and bounded ground evaluation | 11 | Transport exact Z3 character code points; prove literal/unit conversion, compact powers and lengths, extraction and `at` from primitive list semantics. Extend certified producers with binary empty/unit concat lengths and numeral powers of empty/unit sequences. | Complete: 115/418 ACCEPT; six guarded producer schemas; full matching replay and artifact tests pass |
| Seq-14: first/last occurrence search | 12 | Follow Lean `StrFuns.indexOf`: primitive first/last occurrence recursion, offset clipping, empty/self needles and length impossibility; reflect exact native search declarations. Add guarded search-boundary producers without changing the packet ABI. | Complete: 127/418 ACCEPT; five guarded producer schemas; full matching replay and artifact tests pass |
| Seq-15: bounded ground predicates and compact equality | 10 | Reflect containment/prefix and compact ground equality from primitive list meanings and canonical-character injectivity. Prove known concat-chunk containment and prefix extension past unknown suffixes. Certify symmetric empty-versus-unit equality from sequence lengths. | Complete: 137/418 ACCEPT; one symmetric producer schema; full matching replay and artifact tests pass |
| Seq-16: conditional length and typed element access | 11 | Reflect exact conditional lengths, exhausted conditional slices, bounded unit/literal/power/concat access and public `nth` expansion. Keep interpreted out-of-range and `nth_u` values separate and sort-indexed. Certify selection of the second unit from direct or right-nested concat prefixes. | Complete: 148/418 ACCEPT; one guarded producer schema; full matching replay and artifact tests pass |
| Seq-17: lexicographic order and character projection | 12 | Follow the list order in Lean `TotalOrder.lean`; prove strict/weak lexicographic duality and boundary rules by induction. Reflect bounded character codes, `from_code`/`to_code` and decimal-digit tests from primitive code-point meanings. Add guarded lexicographic producer cases; cover r0769-r0779 and r0994 without conflating String and arbitrary sequences. | Complete: 160/418 ACCEPT; three guarded producer schemas; full matching replay and artifact tests pass |
| Seq-18: clipped lengths, nested windows and emptiness | 10 | Extend the primitive `drop`/`take` substring semantics in Lean `StrFuns.lean` to recognized prefix/suffix windows, symbolic emptiness and power-length reasoning. Reflect original native leaves and certify guarded length-clipping producers. | Complete: 170/418 ACCEPT; one new partial producer schema; full matching replay and artifact tests pass |
| Seq-19: typed maps and elementary folds | 10 | Use finite-list map, indexed-map and fold meanings, and Lean `StrFuns.substr`'s signed `drop`/`take` specification, for r0594-r0595, r0604, r0747-r0749, r0752-r0753 and r0758-r0759. Initially reflect exact closed Int-sequence/function signatures and certify map-length producers. Preserve fallback for unsupported element sorts, shifted lambdas and out-of-range mapped `nth_i`. | Complete: 180/418 ACCEPT; two complete polymorphic length producer schemas; full matching replay and 3,512 artifact/runtime tests pass |
| Seq-20: regex reversal and required constructor expansions | 11 | Use primitive reversed-word language membership and Lean `Regex.L`/EBA singleton classes. Target r0901, r0905, r0920-r0921, r0923-r0927 and r0929-r0930, including native plus/option expansion leaves. Add guarded double-reverse and empty/full reverse producers; retain fallback for loops, literal reversal and unsupported nested normalization. | Complete: 191/418 ACCEPT; three reversal producer schemas; full matching replay and 3,632 artifact/runtime tests pass |
| Seq-21: bounded regex loops, powers and reversal normalization | 10 | Use primitive finite repetition and Lean `Regex.loopL`/`powL`. Target r0906-r0910, r0913-r0914, r0916, r0922 and r0928. Prove nested exact repetition by power composition, authenticate loop parameters and numeral-bound forms, and certify inverted/zero/one/empty-body bounded loops. Retain fallback for negative expression bounds and unsupported nested unbounded loops. | Complete: 201/418 ACCEPT; four bounded-loop producer schemas, three full and one partial new producer rows; full matching replay and 3,841 artifact/runtime tests pass |
| Seq-22: regex closure absorption and conditionals | 10 | Target r0888-r0891, r0893-r0897 and r0900 using primitive star/plus repetition, union membership and conditional selection. Prove star-union-plus absorption and star of a universal-prefix language; independently reflect the exact native leaves. Certify star(allchar) and nested-plus producers with strict packet guards. Keep n-ary normalization r0892 outside this batch. | Complete: 211/418 ACCEPT (past 50%); two closure producer schemas; full matching replay and 3,930 artifact/runtime tests pass |
| Seq-23: primitive membership and Boolean composition | 10 | Target r0936-r0938, r0957 and r0960-r0965 from primitive language membership, singleton equality, zero repetitions and Boolean operations. Authenticate the native membership declaration, including element sorts; reflect actual unary-wrapper leaves rather than changing fixtures. Add certified empty-subject star/option membership producers. Preserve incoming r0986, r0990-r0993 and r0995-r0999 separately from owned gains. | Complete: 231/418 ACCEPT, including ten inherited character gains; two producer schemas and one full producer row; matching strict replay passes |
| Seq-24: structural membership, nullability and explicit witnesses | 10 | Target r0935, r0943-r0948, r0954, r0956 and r0958 from Lean `Regex.L` concatenation/union/complement and primitive list/conditional meanings. Reflect exact native prefix/suffix, ITE and nullability leaves. Add two sort-linked singleton-in-union producer orientations. Preserve incoming algebra rows r0832/r0834-r0835/r0838-r0841/r0849 as inherited, not owned gains. | Complete: 249/418 ACCEPT, including eight inherited algebra gains; two producer schemas and one partial producer row; matching strict replay passes |
| Seq-25: character ranges and structural regex emptiness | 10 | Target r0917-r0919, r0976-r0981 and r0984 from Lean `Regex.L`, character-class predicates and `SeqRewriter.reduceIsEmpty_sound`. Prove concrete/symbolic nonsingleton endpoint rejection, equal/inverted ranges, extensional emptiness of union/concat, explicit nonempty witnesses and distributed intersection. Certify star/singleton nonemptiness producers. Preserve fallback for general inclusion, derivatives and contextual bounds; retain nonempty-alphabet evidence for all-character regexes. | Complete: 269/418 Strings, 893 total ACCEPTs; ten owned gains, two producer schemas and one partial producer row; all matching replay, artifact/report and visual gates pass |
| Seq-26: loop composition and emptiness | 10 | Target r0842-r0847, r0911-r0912 and r0982-r0983. Prove count-interval convolution from power addition, positive powers of unbounded repetition, bounded repetition of plus, positive-lower nested unbounded loops and zero/positive loop emptiness. Certify zero-minimum bounded/unbounded loop nonemptiness through equality dispatch. Authenticate parameter arities, carriers and shared bodies; retain invalid bounds, zero-outer nested cases and unsigned-overflow fallback. Defer signed expression bounds. | Complete: 279/418 Strings, 903 total ACCEPTs; ten owned gains, two producer schemas and one partial producer row; matching full replay, artifact/report and visual gates pass |
| Seq-27: singleton constructors and concrete character classes | 12 | Target r0830-r0831, r0859, r0862-r0864, r0876 and r0931-r0933, with additional concrete-reversal gains r0825-r0826. Derive singleton concatenation, conditional singleton lowering and reversal from primitive list/language semantics. Check concrete range Boolean algebra by proved finite-boundary predicate comparison over valid String characters, including non-singleton membership under complement. Certify binary singleton concatenation and reversal of singleton units; retain unsupported literal transport, symbolic range endpoints and budget fallback. | Complete: 291/418 Strings, 915 total ACCEPTs; twelve owned gains, two producer schemas and two full producer rows; matching full replay, artifact/report and visual gates pass |
| Seq-28: partial word normalization and comparison | 14 | Target r0587, r0688, r0690, r0692 and r0810-r0815; also closes r0701 and r0821-r0823 on their actual native leaves. Expand authenticated literals/units/concats into bounded partial words, prove shared-prefix/suffix cancellation and unit equality/prefix decomposition, and retain unknown word chunks. Normalize comparison obligations without assuming distinct symbolic elements. Certify binary shared-prefix/shared-suffix sequence equality producers with exact carriers/links and existing equality plans. Retain unsupported carriers, unknown comparisons and budget fallback. | Complete: 305/418 Strings, 929 total ACCEPTs; fourteen owned gains, two producer schemas and one additional partial producer row; matching full replay and artifact/report gates pass |
| Seq-29: first and global replacement | 15 | Target r0724, r0731-r0733, r0735-r0738 and r0741-r0742; also closes r0739/r0743-r0744 and replacement congruence under membership r0950/r0952. Prove primitive leftmost first replacement and nonoverlapping global replacement; relate singleton global replacement to Lean `StrFuns.replaceAllChar`. Reuse partial words without assuming symbolic elements distinct. Certify global-replacement empty-needle, same-needle/replacement and empty-source/empty-replacement selection producers, authenticating the native opcode and canonical checker declaration. Retain unresolved matches, unsupported carriers and exhausted budgets. | Complete: 320/418 Strings, 944 total ACCEPTs; fifteen owned gains, three producer schemas and three full producer rows; matching full replay and all 3,072 compiled controls pass |
| Seq-30: integer decimal conversions | 10 | Target r0783-r0786, r0789-r0791, r0805 and r0816-r0817. Reuse the proved `StringToInt` digit core and connect it to the primitive ASCII meanings in Lean `SeqRegular/Decimal.lean`. Prove concrete parsing/printing, integer and short-word round trips, trailing digits, leading zero and canonical printed-word equality; authenticate the original nested native ITE leaves. Certify negative-integer printing and empty-string parsing with existing plans and strict packet guards. Keep signed/unsigned BV conversions separate. | Complete: 330/418 Strings, 954 total ACCEPTs; ten owned gains, two restricted producer schemas and two additional partial producer rows; matching full replay, all 3,112 compiled controls and 163 full native tests pass |
| Seq-31: shifted maps, typed folds and replacement boundaries | 10 | Target r0605, r0687, r0697-r0698 and r0763-r0768. Prove signed extract/mapi composition, append/map and identity folds, constant increments, indexed sums and Boolean conjunction from primitive list/fold meanings. Certify sort-linked first-replacement prefix/suffix producers. Keep unguarded mapped access r0655-r0656 PARTIAL. | Complete: 393/418 Strings, 1,091 total ACCEPTs; ten owned gains, two producer schemas and two full producer rows; matching full/scoped replay, 4,769 runtime tests, 164 bounded native suites and actual-asset/provenance audits pass |
| Seq-32: explicit derivatives, final checker completion phase | 1; user-approved final publication exception | Authenticate the exact native derivative declaration and prove bounded ground-word derivatives from primitive left-quotient membership and Lean `derivative_correct`. Certify the independent polymorphic unit-prefix arena producer, retaining wrong-head, namesake, shape, carrier and bound refusals. | Complete: r0934 ACCEPT, 416/418 Strings, 1,116 total ACCEPTs; one producer schema and one partial producer row; full/scoped replay and all 3,337 global controls pass. The user explicitly approved publishing this final one-row milestone. |

The mandatory post-Seq-21 merge of arena `24ced64a4` into published
`36b47844d` retains **201/418 Strings ACCEPTs** and **815 total ACCEPTs**.
Its incoming FP arithmetic producers are not owned sequence gains. Full
matching replay, the eight-source FP-only producer closure, five affected
native suites, ten explicit public-arena FP proof replays and 3,841
artifact/runtime tests pass. Both parents' 176 frozen histories are retained.

Seq-22 is published as `e2897134f`, with ten new regex ACCEPTs,
**211/418 Strings** and two full producer rows. Its required pull of arena
`2132e4d42` adds bounded typed Basic producers, not owned sequence gains.
The four-source Basic closure, six native suites, exact identity of all fresh
DAG artifacts and unchanged 70/398 replay/proof hashes pass. The attested
checker executes again on 1,141 DAGs and 2,658 controls with identical pending
counts. The integration preserves the original 13:32:46 UTC full-proof
receipt, 185 frozen histories and an explicitly producer-only visual frame.

For each milestone, count newly ACCEPTed matrix rows against the preceding
published measurement, not test instances, operand orientations or producer
schemas. Check unmodified native endpoint/leaf ASTs before an expensive full
campaign; helper-built fixtures alone can agree on an incorrect transport tag.
Verify the complete local proof closure and affected checker clients,
build the native exporter with the available core budget, then run a complete
matching native/Pulse campaign. Require at least ten new ACCEPT rows and no
coverage regressions. Update `ArenaCertified.md`, its dated history and all
SVG/GIF/HTML visualizations before committing and pushing. Preserve external
checker results and historical rounds. Publish new milestones to `arena4` only;
immediately fetch and merge `origin/arena` after each push before starting the
next milestone. The existing bench publisher hardcodes `arena`, so it does not
publish `arena4` assets and must not be presented as an arena4 deployment.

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

### Seq-12 evidence

The complete source-matching campaign ACCEPTs ten new Seq/regex rows:
r0590, r0609, r0612, r0618, r0622, r0624-r0625, r0631, r0633 and r0643.
Coverage increases **94 -> 104/418**, with no lost ACCEPTs or increased pending
counts across all 1,145 matrix rows against published Seq-11 `aa12b9361`.
Whole-matrix coverage is **543 ACCEPT / 598 PARTIAL / 4 unsupported**.
All 25 original native rewrite leaves pass the focused preflight. The complete
**42-source** window/producer test closure, **279-source** production closure,
**32 fixtures**, **1,093 compiled controls** and **2,256 artifact/runtime tests**
pass; progress-snapshot tests run after refreshing the measured history.

The certified producer now recognizes extraction/access exhaustion at its own
length and positive machine-representable integer multiples of that length,
without changing the packet ABI. Four guarded schemas increase **69 -> 73**;
matrix coverage is **37 full / 21 partial** producer rows. Row r0612 is newly
partial, not fully certified for arbitrary flattened products. Real producer
regeneration, all **76** source/artifact hashes and three affected native suites
pass, with **72** hashes unchanged. Direct native validation checks **366**
Seq/regex applications and **132** fallback controls. SMT/Python/help smoke
checks pass. Native extraction retains 1,141 passing cases and four unsupported
inputs. The 56 new controls comprise 32 positives and 24 negatives.

The window proofs use primitive list/integer meanings. Native subtraction
intermediates are retained rather than replaced by final arithmetic forms.
Both old one-level and new flattened length endpoints remain accepted.
Prefix access covers truncated/empty sources, and `nth_u` stays unconstrained.
Small helper lemmas reduced measured composition/shared-offset proof checks
from approximately 4.3s/7.2s to 0.4s/0.3s without changing proof budgets.
SVG/GIF/HTML record both the ten checker gains and four guarded producer
schemas; external columns and all prior frozen history entries are retained.

### Seq-13 evidence

The complete source-matching campaign ACCEPTs eleven new Seq/regex rows:
r0582-r0583, r0592, r0602, r0606, r0610, r0616-r0617, r0637, r0642 and r0792.
Coverage increases **104 -> 115/418**, with no lost ACCEPTs or increased pending
counts across all 1,145 rows against Seq-12 `14e213e99`. Whole-matrix coverage
is **554 ACCEPT / 587 PARTIAL / 4 unsupported**. Concrete-string equality
(r0792) is an additional full-replay gain beyond the ten focused target rows.

The **37-source** ground/producer proof closure, **281-source** production
closure, **33 fixtures**, **1,143 compiled controls** and **2,306 artifact/runtime
tests** pass. The 50 new controls comprise 26 positives and 24 negatives,
including code-point boundaries 0/196607, non-BMP characters, malformed metadata,
wrong targets, open terms and expansion fallback. Exact literal-content transport
and primitive list meanings justify bounded evaluation of concat, numeral power,
extraction, `at` and length; no desired rewrite equations are assumed.
Evaluation is limited to 512 elements and depth 16; unknown pieces retain fallback.

Certified producers add four binary empty/unit concat-length signatures and
numeral powers of empty/unit sequences, increasing **73 -> 79 guarded schemas**
without changing the packet ABI. Exponents are representable signed Int32.
Seq matrix producer coverage is **37 full / 22 partial** rows: r0592 is newly
partial, not fully certified for arbitrary literal contents, nested compact
pieces or arbitrary-precision exponents. Regeneration, all **76** provenance
entries and three native suites pass; **71** hashes are unchanged. Native tests
check **422** Seq/regex applications and **144** fallbacks. Extraction retains
1,141 passing cases and four unsupported inputs.

All 87 producer-control propositions and eleven theorem names are preserved.
Closed `GTot bool` computations prevent `assert_norm` from expanding the reducer
over abstract local requests; the longest control proof is 1.3 seconds without
admissions, increased limits or NBE changes. SVG/GIF/HTML show both eleven
checker ACCEPTs and six producer schemas; progress-snapshot tests run after
the refresh. Frozen history and external columns remain unchanged.

### Seq-14 evidence

The complete source-matching campaign ACCEPTs twelve new Seq/regex rows:
r0702-r0706, r0709, r0711, r0714 and r0718-r0721. Coverage increases
**115 -> 127/418** against published Seq-13 `b4ad9c4d4`. Whole-matrix results
are **583 ACCEPT / 558 PARTIAL / 4 unsupported**. Neither that baseline nor
integrated arena `f8bdc579e` loses ACCEPTs or increases pending counts.
Restored Seq-12/Seq-13 gains relative to the incoming arena campaign are
integration gains, not additional Seq-14 improvements.

The complete **47-source** focused closure, all **13 original native leaves**
across twelve rows, **291 production sources**, **35 fixtures**, **1,328
compiled controls** and **2,500 artifact/runtime tests** pass. The 49 new
controls comprise 24 positives and 25 negatives, including overlapping
occurrences, offset boundaries, non-BMP/surrogate characters, unknown-source
extraction bounds, malformed metadata and incorrect last-index spelling.
Native String last-index uses `seq.last_indexof`. Primitive list recursion
encodes first/last extremality; no proposed rewrite equation is an assumption.

Five guarded producer schemas increase **79 -> 84** without changing the
packet ABI: negative offset, empty needle at zero, self first-search at zero
or a positive numeral offset, and self last-search. Matrix producer coverage
is **40 full / 24 partial** rows. Rows r0705/r0706/r0719 gain full coverage;
r0704/r0709 remain partial because numeral packets require signed Int32.
Unsupported shapes and larger numerals retain fallback. Real regeneration
and all **78** provenance entries pass, with two new primitive-search sources
and **71** preceding hashes retained. Three native suites pass, including
**458** Seq/regex applications and **172** fallback controls. Native extraction
retains 1,141 passing cases and four unsupported inputs; checkout-pinned
SMT/Python/help smoke checks pass. SVG/GIF/HTML show both checker and producer
gains while preserving all 87 preceding frozen history entries and external
columns. Deferred progress-snapshot checks run after the refresh.

### Seq-15 evidence

The complete source-matching campaign ACCEPTs ten new Seq/regex rows:
r0662, r0665, r0683, r0689, r0794, r0796-r0797 and r0801-r0803.
Coverage increases **127 -> 137/418** against published Seq-14 `382be9701`;
whole-matrix results are **593 ACCEPT / 548 PARTIAL / 4 unsupported**.
No ACCEPTs or pending-count improvements are lost against either Seq-14 or
integrated arena `f8bdc579e`.

`Z3.Seq.GroundPredicateDispatch` proves containment, prefix and compact
equality from primitive lists, following Lean `StrFuns.lean` prefix/infix
meanings. Character comparisons use exact canonical-character injectivity;
different computed lengths prove disequality without comparing unknown
elements. Recursive lemmas extend known-prefix truth past unknown suffixes
and known-chunk containment through arbitrary surrounding concat pieces.
The actual nested-binary-concat fixture uses the existing proved flattening
operation. The 512-element/depth-16 evaluation and 512-node expression
budgets are unchanged; larger or noncanonical content retains fallback.

The complete **47-source** focused closure, **eleven original native leaves**
(including one existing reflexivity leaf), **293 production sources**,
**36 fixtures**, **1,376 compiled controls** and **2,548 artifact/runtime tests**
pass. The 48 new controls comprise 24 positives and 24 negatives, covering
wrong results, malformed declarations, code-point limits, unknown pieces,
open terms and budget fallback. The actual pure fixture is also verified
directly and replayed from `ArenaControls`, following the existing non-Pulse
scalar-test pattern.

One symmetric empty-versus-unit equality producer schema increases **84 -> 85**,
with **41 full / 24 partial** matrix rows; r0794 is newly fully certified.
Both orientations follow from empty length zero and unit length one, not
assumed element distinctness. Wrong links, metadata and sorts retain fallback.
Real regeneration and all **78** provenance entries pass, with **74** preceding
hashes unchanged. Three native suites pass, including **466** Seq/regex
applications and **180** fallback controls. Native extraction retains 1,141
passing cases and four unsupported inputs; checkout-pinned SMT/Python/help
smoke checks pass. SVG/GIF/HTML distinguish the ten checker gains and one
producer schema, preserving all 88 preceding frozen history entries and
external columns. Deferred progress-snapshot checks run after the refresh.

### Post-Seq-15 integration receipt

After publishing Seq-15 at `159a6ecf4`, the immediate required pull integrates
arena `fdf185848`. Fresh combined-source replay passes **617 ACCEPT /
524 PARTIAL / 4 unsupported**, retaining **137/418 Seq/regex ACCEPTs** and every
ACCEPT/pending-count improvement from both parents. This is integration
evidence, not another ten-rule Seq milestone.

The complete **60-source producer closure**, real regeneration, all **80**
provenance entries, **301 production sources**, **38 fixtures**, **1,491 compiled
controls**, **2,680 artifact/runtime tests**, eight-worker native build and five
affected native suites pass. Pinned SMT/Python/help smoke checks pass.
All **95** preceding frozen history entries and external columns are retained;
a separate matching integration frame updates SVG/GIF/HTML. Progress/provenance
checks follow the refresh. Keep this merge local until the next qualifying
milestone push; the next round starts only after the cooldown and a fresh arena
fetch/integration.

### Pre-Seq-16 integration receipt

The next required pull integrates arena `d8084dceb` into `a8a915dee`.
Complete matching replay passes **630 ACCEPT / 511 PARTIAL / 4 unsupported**
with no ACCEPT losses or pending-count increases against either parent.
Seq/regex remains **137/418**: inherited arithmetic/finite-set improvements
do not count toward Seq-16's ten-rule publication threshold.

The complete **60-source producer closure**, real regeneration, **80**
producer/source hashes, **305 production sources**, **40 fixtures**,
**1,582 compiled controls**, **2,779 artifact/runtime tests**, eight-worker
native build and five affected native suites pass. Both parents' **102**
frozen historical entries and external columns are retained, with a separate
matching integration frame in SVG/GIF/HTML. All **70 reporting/provenance
checks** pass, with four optional skips; pinned SMT/Python/help smokes pass.
Production verification takes **811.23 seconds**; fixture
verification takes **525.39 seconds**. Byte-equivalent LF formatting precedes
the matching campaign, not a change to proof semantics or resource limits.
Keep this integration local until the next qualifying milestone push.

### Seq-16 evidence

The complete source-matching campaign ACCEPTs eleven new sequence rows:
r0591, r0611, r0650-r0651, r0653-r0654 and r0657-r0661. Coverage increases
**137 -> 148/418** against published Seq-15 `159a6ecf4`; whole-matrix results
are **641 ACCEPT / 500 PARTIAL / 4 unsupported**. No ACCEPT is lost and no
pending count increases against Seq-15, local integration `12b620be2`, or
integrated arena `d8084dceb`. The 37 inherited non-sequence gains since
Seq-15 are not counted toward this milestone.

`Z3.Seq.ConditionalDispatch` proves equal-branch conditional lengths,
exhausted extraction/`at`, and binary concat hoisting from primitive list
and conditional meanings. `Z3.Seq.ElementDispatch` proves bounded element
selection and the public `nth` guard from those same meanings, following
Lean's `StrFuns.substr`/`strAt` clipping conventions and derived list lookup.
Internal out-of-bounds access and `nth_u` are independent arbitrary functions
indexed by sequence sort. `nth_u` gains conditional congruence only; it is
never evaluated as in-range list access. Conditional branches, declarations,
sorts and all existing evaluation budgets remain checked.

One guarded second-unit prefix producer schema increases **85 -> 86**.
It checks direct binary/ternary or canonical right-nested binary concat,
literal index one, two leading units and every descriptor link and sort.
An arbitrary remaining tail is permitted; unknown or conditional leading
pieces and unsupported indices retain fallback. Producer matrix coverage is
**41 full / 25 partial** rows: r0659 is newly partial, not fully certified.

All **21 original native rewrite leaves**, **26 positive/34 negative new
controls**, the complete **68-source focused checker closure**, **62-source
producer closure**, **309 production sources**, **41 fixtures**, **1,642
compiled controls** and **2,839 artifact/runtime tests** pass. Real producer
regeneration uses the unchanged default resource factor; all 18 existing
search controls remain in smaller normalization groups. All **82** producer
hashes match worktree and index, and all **18** generated C/header files
match the already-tested native code. Three affected native suites pass,
including **486** Seq/regex applications and **220** fallback controls.
Native extraction retains 1,141 passing cases and four unsupported inputs.
The campaign records **1,294.69 seconds** for production dependency
verification and **496.41 seconds** for fixture verification; these are not
controlled cold-build comparisons.

The publication refresh distinguishes eleven checker gains from one producer
schema and retains all **103** preceding frozen history entries and external
columns. All **70** final reporting/provenance checks pass, with four optional
skips; pinned SMT/Python/help smokes pass. No arena-only Pages dispatch or
arena4 deployment is claimed.

### Post-Seq-16 integration receipt

After publishing Seq-16 at `646f1d298`, the required immediate pull integrates
arena `be24e0491`. Complete matching replay passes **677 ACCEPT / 464 PARTIAL /
4 unsupported**, with no lost ACCEPTs or increased pending counts against
either parent. Seq/regex remains **148/418**; the 36 inherited non-sequence
gains are not another sequence milestone.

The complete **64-source producer closure**, real regeneration, all **86**
producer/source hashes, **315 production sources**, **44 fixtures**, **1,844
compiled controls**, native build and seven affected native suites pass.
The **3,062 artifact/runtime tests** complete successfully with four optional
skips. Recorded production/fixture verification times are **795.86/539.23
seconds**, not controlled cold-build measurements. Both parents' **118**
frozen history entries, producer marks and external columns are retained;
a separate matching integration frame updates SVG/GIF/HTML. All **73**
reporting/provenance checks pass, with four optional skips; pinned
SMT/Python/help smokes pass.

Keep the integration local until the next qualifying ten-rule sequence
milestone. The known checker-scope priority-batch failure remains separate,
not rerun or claimed passing. No push to `arena` or arena-only Pages dispatch
is performed.

### Pre-Seq-17 integration receipt

The next required startup pull integrates arena `ae13e2009` into local merge
`80d3f786e`. Complete matching replay passes **687 ACCEPT / 454 PARTIAL /
4 unsupported**, with no lost ACCEPTs or increased pending counts against
either parent. Seq/regex stays **148/418**; the ten inherited Boolean-array
gains are not new sequence rules.

All **86** retained producer/generated hashes are unchanged, so producer
regeneration is not repeated. The changed native exporter is rebuilt;
both affected array/core suites and native extraction (1,141 passing cases,
four unsupported inputs) pass. Strict verification covers **317 production
sources**, **45 fixtures** and **1,910 compiled controls**. The **3,135
artifact/runtime tests** complete successfully with four optional skips.
Recorded production/fixture verification takes **383.28/288.20 seconds**;
these are incremental measurements, not controlled cold-build comparisons.
Both parents' **122 frozen history entries** and external columns are retained
in a separate integration frame. All **73** reporting/provenance checks pass,
with four optional skips; pinned SMT/Python/help smokes pass.
Keep this merge local until the next qualifying
sequence milestone, then continue the remaining dependency-ordered gap
within this already-started round.

### Seq-17 completion receipt

The complete source-matching campaign ACCEPTs **12 genuine new sequence/character
rows**, r0769-r0779 and r0994, against published Seq-16 `646f1d298`.
Coverage increases **148 -> 160/418**; whole-matrix results are **699 ACCEPT /
442 PARTIAL / 4 unsupported**. No ACCEPT is lost and no pending count increases
against Seq-16, local integration `f66f3ac55`, or integrated arena `ae13e2009`.
Inherited non-sequence gains do not count toward this milestone.

Strict and weak lexicographic orders are independently recursive, following
Lean `TotalOrder.lean`, with duality and boundary equations proved by induction.
The independent checker reflects primitive bounded character codes,
`from_code`, `to_code`, `char.to_int` and singleton ASCII digit tests.
Codes 0 through 196607 include surrogate-valued codes. String operators require
the exact String sort; malformed declarations and arbitrary sequence sorts
retain fallback. Existing depth, element and endpoint budgets are unchanged.

Three guarded producer schemas increase **86 -> 89**: strict self-comparison,
weak self-comparison, and strict comparison with empty on the right.
Producer coverage becomes **44 full / 25 partial** rows; r0772, r0774 and r0775
are newly full. Descriptor links, arities, parameters, IDs and opaque operand
sort identities remain checked; the existing Boolean-plan ABI is reused.

All **30 positive/35 negative new controls**, the complete **68-source producer
closure**, default-budget real regeneration, **321 production sources**,
**46 fixtures**, **1,975 compiled controls** and **3,200 artifact/runtime tests**
pass, with four optional artifact skips. Four affected native suites pass,
including **498** Seq/regex applications and **230** fallback controls.
All **90 producer**, **56 replay** and **321 dependency** raw/index hashes
match, retaining 82 unchanged parent producer hashes and auditing 20 generated
C/header outputs. Recorded production/fixture verification takes
**416.99/279.81 seconds**, not a controlled cold-build comparison.

SVG/GIF/HTML distinguish twelve checker gains and three producer schemas,
preserving **123 frozen history entries** and external columns. Publication
goes only to arena4 and is followed immediately by the required arena merge;
no arena-only Pages dispatch or arena4 deployment is claimed. The known
checker-scope priority-batch failure remains separate.

### Post-Seq-17 integration receipt

The required post-push pull integrates arena `0e65dab3e` into published Seq-17
`75b15dce0`. Complete combined-source replay passes **712 ACCEPT / 429 PARTIAL /
4 unsupported**, retaining **160/418** sequence ACCEPTs, **89 producer schemas**
and **44 full / 25 partial** sequence producer rows. Both-parent audits find
no lost ACCEPTs or increased pending counts. The thirteen inherited
non-sequence gains are not another owned sequence milestone.

The complete **68-source producer closure**, default-budget regeneration and
**208-source changed model/checker-test closure** pass. All **90 producer**,
**56 replay** and **325 dependency** hashes match raw files and staged blobs;
all 20 generated C/header outputs retain their tested identities.
Full native extraction passes **1,141 cases**, with four unsupported inputs.
Seven native suites and **96 public-tactic golden fixtures** pass; the latter
retain 36 documented default-pair textual differences, not universal legacy
normal-form parity. Two affected native suites pass again after the literal
subtraction repair.

Integration validation caught two coupled issues, neither hidden by changing
pending baselines. Pinning r0342 explicitly to the arena engine prevents the
retired, incorrect NOT-of-n-ary-XOR tick from routing its corrected XOR fixture
through the legacy normal form; the frozen historical row label is retained.
Literal floating-point subtraction again uses the existing direct evaluator
before symbolic expansion, preserving r1001's one pending leaf instead of
three. Finite and infinity subtraction regressions pass for all five rounding
modes with proofs enabled and disabled; symbolic expansion is retained.

Strict checking covers **325 production sources**, **46 fixtures** and
**2,007 compiled controls**. All **3,232 artifact/runtime tests** pass with four
optional skips. Recorded production/fixture verification takes
**389.90/238.77 seconds**, not a controlled cold-build comparison; preceding
failed validation attempts are not included in these successful-phase times.
The matching integration frame preserves **129 frozen parent histories** and
external columns, extending SVG/GIF/HTML to 130 frames. All **73 final
reporting/provenance checks** pass, with four optional skips; SVG/XML,
GIF frame count, actual HTML JavaScript syntax and pinned SMT/Python/help
smokes pass. Keep this merge local
until the next qualifying sequence milestone; no push to `arena`, arena-only
Pages dispatch or arena4 deployment is claimed. The known checker-scope
priority-batch failure remains separate, not rerun or claimed passing.

### Seq-18 evidence

The owned baseline is published Seq-17 `75b15dce0`, with **160/418** sequence
ACCEPTs. The startup pull freezes arena `64d97dc2c` in merge `9daa369c0`.
Seven native suites, 117 golden fixtures and 1,141 native cases pass; four
inputs remain unsupported and no native pending count increases. The 40
documented default-pair textual differences are not universal legacy parity.
Retained producer provenance is unchanged by this pull.

Full matching replay independently ACCEPTs **ten new Strings-section rows**:
r0597, r0623, r0626-r0627, r0630, r0632, r0804 and r0806-r0808.
Coverage increases **160 -> 170/418** against the published owned milestone,
validated integration `d750df253` and frozen startup merge `9daa369c0`.
Whole-matrix results are **722 ACCEPT / 419 PARTIAL / 4 unsupported**, with
no lost ACCEPTs or increased pending counts against any baseline.

Twelve finite-list boundary lemmas follow Lean `StrFuns.lean`'s signed-index
`drop`/`take` specification. Independent typed reflection retains the actual
native arithmetic intermediates and gives comparisons, Boolean connectors
and sequence/integer ITEs their primitive meanings. The complete **55-source
focused closure** and ten original native proof trees pass, followed by
**329 production sources**, **47 fixture modules** and **2,047 compiled
controls**. The new fixture adds 28 positives and 12 negatives across String
and arbitrary integer sequences without changing budgets or NBE/BV isolation.

The new guarded clipped-length producer increases **89 -> 90 schemas** and
**44 full / 25 partial -> 44 full / 26 partial** producer rows. Only the
nonnegative Int32-count subset of r0597 is certified; symbolic counts, larger
numerals and nonzero offsets retain fallback. The count node is reused and
the packet ABI is unchanged. The fixture explicitly selects the generated
producer. Its primitive proof, positive/rejection controls, default-budget
real regeneration and all seven native suites pass, including **510**
Seq/regex applications and **250** fallback controls.

Fresh native extraction passes **1,141 cases**, with four unsupported inputs;
all **3,232 artifact/runtime tests** pass with four optional skips.
Production/fixture verification takes **405.54/282.93 seconds**, not a
controlled cold-build comparison. SVG/GIF/HTML show ten checker gains and
one partial producer schema while preserving 130 frozen histories and
external columns. Publish only arena4, then immediately integrate arena.
The known checker-scope priority-batch failure remains separate; no Pages
deployment is claimed.

### Post-Seq-18 integration evidence

The mandatory post-push pull combines published Seq-18 `4586e8016` with arena
`3f49bc264`. Full matching replay passes **745 ACCEPT / 396 PARTIAL / 4
unsupported**, retaining **170/418** sequence ACCEPTs and all ten Seq-18 gains.
The 23 additional whole-matrix ACCEPTs are inherited non-sequence coverage,
not another owned milestone. Neither parent's ACCEPTs or pending counts regress.

The complete **343-source production closure**, **49 fixture modules** and
**2,181 compiled controls** pass. Eight native suites, 48 native arena proofs,
133 public-tactic goldens and 1,141 extracted cases pass. The 44 documented
default-pair textual differences are not universal legacy parity.
All **3,380 Linux artifact/runtime tests** pass with four optional skips.
Producer regeneration verifies its complete **86-source closure** and all
**109 source/generated hashes**. The newly hashed verifier is pinned LF so
worktree and staged Git bytes agree; no proof or generated C behavior changes.

SVG/GIF/HTML retain **142 frozen parent histories** and add one integration
frame. Production/fixture verification takes **848.25/531.38 seconds**;
these are measured phases, not a controlled cold-build comparison.
All **74 reporting/provenance checks** pass with four optional skips;
SVG/XML, the 143-frame GIF, actual HTML JavaScript syntax and pinned
SMT/Python-DLL/help smokes pass.
Keep this integration local until the next qualifying sequence milestone.
The known checker-scope priority-batch failure remains separate, not rerun
or claimed passing; no arena push or arena4 Pages deployment is claimed.

### Seq-19 evidence

The combined `1d118561b` / arena `a399887c8` sources pass full replay:
**759 ACCEPT / 382 PARTIAL / 4 unsupported**. Exactly ten sequence rows
improve against published owned milestone `4586e8016`:
**r0594, r0595, r0604, r0747-r0749, r0752-r0753, r0758-r0759**.
Sequence coverage increases **170 -> 180/418**. Inherited non-sequence
coverage is not counted toward this milestone.

The independent checker derives map/extract, map/mapi length, map
empty/unit/concat, mapi empty/unit and elementary nonindexed folds from
primitive finite lists and functional array selection. Signed extraction
uses the `drop`/`take` specification in Lean `StrFuns.substr`. It accepts
only exact closed Int-sequence and Int-valued function declarations, with
512-node endpoint budgets. Thirty-two new compiled controls include wrong
functions, operands, indices, declarations, open terms and unsupported sorts.
Indexed folds, shifted lambdas, compositions, other checker carriers and
out-of-range mapped `nth_i` remain unsupported; r0759's fixture covers the
nonindexed fold, not every indexed variant named by the matrix row.

Two certified polymorphic producers prove **len(map) / len(mapi)**,
including different input/output element sorts, without changing the shared
packet ABI. They increase **90 -> 92 schemas** and **44 full / 26 partial ->
46 full / 26 partial** sequence producer rows. Fixtures r0594/r0595 require
the generated producer, not native fallback. Native tests cover String/Int
inputs, Bool outputs, symbolic/large-negative starts, proof reconstruction
and an opaque namesake. Eight native suites pass with **522 certified
sequence applications / 254 fallback controls**.

The complete **359-source production closure**, **50 fixture modules** and
**2,272 compiled controls** pass. Fresh native extraction passes 1,141 cases
with four unsupported; all **3,512 Linux artifact/runtime tests** pass with
four optional skips. Full default-budget producer regeneration verifies
**90 sources / 113 hashes**; non-sequence generated C and every generated
header remain byte-identical. No budgets, NBE or BV isolation are relaxed.
Production/fixture verification takes **676.56 / 469.08 seconds**; the new
higher-order fixture itself takes **2.21 seconds**, within that parallel
fixture phase, not additive to it. Cherry extraction/C compilation take
**33.04 / 117.45 seconds**. These are warm-cache phase measurements, not a
controlled cold-build comparison.

SVG/GIF/HTML distinguish ten checker gains and two complete producer gains,
retaining 149 frozen parent histories. Publish only arena4 and immediately
integrate arena afterward. The known checker-scope priority-batch failure
remains separate; no arena4 Pages deployment is claimed.

All **74 report/provenance checks** pass with four optional skips. The
**113 producer / 61 replay / 359 dependency** hashes match both raw files
and staged Git blobs; neither parent's ACCEPTs or pending counts regress.
SVG/XML, the **150-frame GIF**, actual inline HTML JavaScript syntax and
checkout-pinned SMT/Python-DLL/help smokes pass.

### Post-Seq-19 integration evidence

The mandatory pull combines published `f376c7bd2` and arena `81a330c61`.
Full matching replay passes **771 ACCEPT / 370 PARTIAL / four unsupported**,
retaining **180/418** sequence ACCEPTs with no lost ACCEPT or increased
pending count against either parent. Twelve inherited non-sequence gains
are not counted as another owned milestone.

All **417 production/producer closure files** match staged bytes before
verification. The complete **365-source production closure**, **52 fixture
modules**, **2,338 compiled controls**, **94-source default-budget producer
closure** and **117 producer hashes** pass. Eight native suites and fresh
native extraction pass; all **3,592 Linux artifact/runtime tests** pass with
four optional skips. Higher-order sequences, incoming FP reflection and
every independent binder engine remain enabled.

SVG/GIF/HTML preserve **156 frozen histories** and add an integration frame.
Production/fixture verification takes **468.99 / 195.69 seconds**; producer
verification takes **324.60 seconds**, excluding extraction. These are
warm-cache phase measurements, not controlled cold-build comparisons.
All **74 report/provenance checks** pass with four optional skips; the
**117 producer / 63 replay / 365 dependency** hashes match worktree and
staged bytes. SVG/XML, the **157-frame GIF**, actual inline HTML JavaScript
syntax and pinned SMT/Python-DLL/help smokes pass.
Keep the integration local until the next qualifying milestone, preserve
the separate priority-batch failure and do not claim arena4 Pages deployment.

### Seq-20 evidence

Against published `f376c7bd2`, exactly eleven rows newly ACCEPT:
**r0901, r0905, r0920-r0921, r0923-r0927, r0929-r0930**.
Coverage increases **180 -> 191/418**; full replay records **782 ACCEPT /
359 PARTIAL / four unsupported**. Neither validated parent's ACCEPTs or
pending counts regress. The preceding twelve inherited non-sequence gains
are not counted toward this milestone.

Primitive reversed-word languages and singleton EBA classes justify the
new reflection; no rewrite equations are assumed. The certified arena
producer simultaneously adds double reverse and empty/universal reversal,
raising producer schemas **92 -> 95** and sequence producer rows
**46 full / 26 partial -> 47 full / 27 partial**. The broad r0930 producer
mark is limited to empty/universal; r0929 requires the generated producer.

Focused checker/producer closures of **20/39 sources**, the **421-file
staged-byte preflight**, **96-source default-budget regeneration**,
eight native suites and fresh extraction pass. Full replay verifies
**367 production dependencies**, **53 fixture modules** and **2,378 controls**;
all **3,632 artifact/runtime tests** pass. Native coverage is **534 certified
sequence applications / 266 fallback controls**. A mistakenly reflexive
non-regex refusal was replaced with distinct Boolean atoms after the global
Boolean checker correctly accepted it; the failed attempt remains separate.

Production verification takes **511.87 seconds** and is reused with identical
hashes on the corrected run; final fixture verification takes **197.64 seconds**.
Full producer proof checking takes **63.16 seconds**. The failed/corrected
campaigns take **1,064.39 / 533.97 seconds**, not a cold-build comparison.
The refreshed visualization preserves **157 frozen histories** and separates
eleven checker gains from three producer schemas. Loops, literal/singleton
reverse and general nested normalization remain backlog; r0922 still needs
concat/star commutation in its actual native DAG.

All **74 report/provenance checks** pass with four optional skips. The
**119 producer / 64 replay / 367 dependency** hashes match worktree and staged
bytes. SVG/XML, the **158-frame GIF**, actual inline HTML JavaScript and pinned
SMT/Python-DLL/help smokes pass. Publication remains arena4-only, followed
immediately by the required arena integration.

### Post-Seq-20 integration evidence

The mandatory pull combines published Seq-20 `15c556053` with arena `86627ea88`.
Full matching replay passes **785 ACCEPT / 356 PARTIAL / four unsupported**,
retaining **191/418** sequence ACCEPTs. No parent ACCEPT or pending count
regresses. Additional r0222-r0224 ACCEPTs are inherited arithmetic, not
another owned milestone.

The **423-file staged-byte preflight**, **96-source default-budget producer
closure**, eight native suites and fresh extraction pass. Combined replay
checks **369 production sources**, **53 fixture modules** and **2,378 controls**;
all **3,639 artifact/runtime tests** pass with four optional skips. Incoming
checker-scope tests pass on Linux, including the formerly failing priority
case: **53 tests / 16 optional skips**.

Production/fixture verification takes **663.74 / 418.93 seconds**. Producer
proof checking takes **181.10 seconds** within **362.53 seconds** of generation;
native build/tests take **48.53 / 20.11 seconds**. Full replay takes
**1,457.17 seconds**. Preserve all **160 frozen histories**, distinguish inherited
arithmetic from owned sequence gains, and retain integration locally until
the next qualifying milestone.

The **119 producer / 65 replay / 369 dependency** hashes match staged and
worktree bytes. All **81 focused reporting/provenance checks** pass with four
optional skips. Both-parent preservation, SVG/XML, the **161-frame GIF**,
actual inline HTML JavaScript and pinned SMT/Python-DLL/help smokes pass.

### Seq-23 evidence

The combined `6219b98a1` / arena `917db5278` source set plus this milestone
passes full matching replay: **855 ACCEPT / 286 PARTIAL / four unsupported**.
Exactly ten owned rows newly ACCEPT against both the last published sequence
baseline and the incoming parent: **r0936-r0938, r0957 and r0960-r0965**.
Ten incoming character gains, **r0986, r0990-r0993 and r0995-r0999**, are
preserved but excluded from that milestone count. Strings coverage is
**231/418**, with no parent ACCEPT lost or pending count increased.

The checker follows primitive membership and Boolean language meanings in
Lean `Regex.L`, with zero repetitions justified directly rather than assumed
nullable answers. Native transport tag 442 authenticates genuine membership;
same-name uninterpreted functions remain opaque. Exact source/target
declarations, sorts, parameters, roots, 512-node budgets and closed scopes
remain checked. Actual unary-wrapper proof leaves are handled without
changing source/expected formulas or normalization options.

The typed theorem uses an external primitive Boolean interpretation and
explicit agreement with typed evaluation on closed Boolean expressions.
It does not impose primitive semantics on the evaluator's open-term default:
the initial campaign was superseded before counting results when that
vacuous-precondition risk was found. The corrected complete 24-source closure
passes; the earlier combined 63-source checker/producer/control closure also
passes. All **1,006 tracked F* proof/interface/fixture files** match staged
bytes after correction; the complete production/producer closure has
**469 files**.

Default-budget producer generation verifies **113 sources**, with
**142 producer hashes**. Empty-subject star and option add two schemas
(**101 -> 103**) and the full r0957 producer row (**52 -> 53 full**,
**28 partial unchanged**). Four affected native suites pass, including
**570 sequence/regex applications and 314 fallback controls**. Fresh complete
native extraction, **402 production dependencies**, **60 fixture modules**
and **2,750 compiled controls** pass. Only generated sequence C changes;
all other kernels remain matched to a validated parent.

The refreshed visualization preserves all **189 frozen parent histories**,
separates ten owned ACCEPTs from ten inherited character gains, and visibly
records the two producer schemas. Publication remains arena4-only; its assets
are not a claim of deployment by the arena-pinned Pages workflow.

Seq-23 is published as `e36f3678a`. Its required pull of arena `0b8debde1`
adds bounded typed Basic producer implementation coverage, not owned sequence
gains or another producer schema. Six native suites and 134 public-tactic
snapshots pass. Three native artifacts (r0025/r0221/r0487) changed, so a fresh
complete 402-source / 60-fixture / 2,750-control strict campaign replaces the
attempted retained replay. It preserves 855 total and 231/418 Strings ACCEPTs,
with zero pending leaves on the three changed proofs and no parent regression.
All 194 parent histories and exact generated kernels are preserved; the new
195-frame integration history records the actual 15:29:23 UTC replay.
The integration-only merge remains local until the next qualifying milestone.

### Seq-24 evidence

The combined `89ca90d41` / arena `3dc59d737` source set plus this milestone
passes full matching replay at **2026-12-15 17:19:48 UTC**:
**873 ACCEPT / 268 PARTIAL / four unsupported**. Exactly ten owned rows
newly ACCEPT against both parents: **r0935, r0943-r0948, r0954, r0956 and
r0958**. Eight inherited algebra gains, **r0832, r0834-r0835, r0838-r0841
and r0849**, are excluded from that count. Strings coverage increases
**231 -> 249/418**, with no parent ACCEPT lost or pending count increased.

The new structural membership checker derives concat nullability, singleton
prefix/suffix, conditional singletons and explicit empty-word membership
witnesses from Lean `Regex.L` and primitive list/Boolean/integer meanings.
Its bounded witness search preserves unknown results rather than assuming
nullable, derivative, ground-matching or contextual answers. Exact
declarations, carrier sorts, parameters, closed endpoints and 512-node
budgets remain. The typed-value bridge retains explicit closed-term
coherence and Boolean projection injectivity.

Complete focused checker/producer verification passes for **65 sources**;
the corrected conditional checker has a complete **28-source** closure.
All **20 positive / 20 negative** structural controls pass, including native
`if` declaration spelling, refusal of `ite` namesakes, String/Int carriers
and wrong scope/sort/operand/target controls. An earlier full campaign
honestly found only seven owned gains because the checker constructed the
wrong ITE name. Its receipt remains separate; only the corrected full
campaign supplies the ten-rule milestone.

Certified singleton-in-union membership in either orientation adds
**103 -> 105 producer schemas** and the **partial** r0954 producer row:
**53 full / 28 partial -> 53 full / 29 partial Strings rows**. This does
not certify the broad ground union matcher. Primitive union and singleton
meanings prove the producer; no rewrite equation is assumed. The default
**113-source producer** verifies and regenerates with **142 provenance
hashes**; only generated sequence C changes relative to the parents.
Four affected native suites pass, including **578 sequence/regex certified
applications and 326 fallback controls** in both proof modes.

The final **473-file staged-byte preflight**, fresh **1,141 native proofs**,
**406 proof dependencies**, **62 fixture modules** and **2,832 compiled
controls** pass. The measured reporting update preserves **199 frozen
parent histories** and external columns; SVG/GIF/HTML distinguish ten owned
checker gains, eight inherited gains and two producer schemas. Publication
is arena4-only, not deployment by the arena-pinned Pages publisher.

All **4,130 source-rooted artifact/runtime tests** and **82 targeted
reporting/provenance tests** pass, with four optional skips in each suite.
The exact staged/worktree hash audit, both-parent preservation, 200-frame
GIF/SVG and actual inline HTML JavaScript syntax checks pass.

## Seq-25: range and emptiness milestone

Complete source-matching compiled replay at **2026-12-15 20:35:56 UTC**
passes **893 ACCEPT / 248 PARTIAL / four unsupported**, **269/418 Strings**.
Owned gains are exactly **r0917-r0919, r0976-r0981 and r0984**, beyond the
validated **259** baseline; inherited gains are excluded. Both r0984
distribution/union leaves pass. Every previous ACCEPT is retained and
pending counts never increase.

The checker uses primitive language/Boolean meanings, bounded String
characters and explicit nonempty witnesses; generic `Seq Int` elements
remain unbounded. Two star/singleton producer schemas bring the total to
**107**, with **53 full / 30 partial Strings rows**. Row r0978 remains
partial and runs the certified native engine. The equality adapter and
fixture-router fixes are covered by actual arena calls, both orientations,
both sequence carriers and both proof modes.

The **34-source focused closure**, **113-source producer regeneration**,
**477-file staged preflight**, **410 proof dependencies**, **64 fixture
modules**, **2,912 compiled controls**, four affected native suites and
all **140 public fixtures** pass. New controls **35000-35039** retain
20 positive/20 refusal cases. All **4,217 artifact/runtime** and **83
reporting/provenance** tests pass, with four optional skips in each.
Exact **142/76/410** producer/replay/dependency hashes match staged bytes.
Both-parent preservation, **210 frozen histories**, the **211-frame**
SVG/GIF/HTML and actual inline JavaScript/data checks pass.

Published Seq-25 is **98daa082e** on `arena4`. Its mandatory pull integrates
arena **017708dfa**, preserving **893 total / 269 Strings ACCEPTs** and all
211 histories. The standalone arithmetic/BV foundations pass their complete
eight-source closure; they add no owned sequence ACCEPTs. The incoming
renderer separates 35 native/semantic badges from checker coverage.
All **1,141 native DAGs / 2,912 controls** are freshly executed against the
unchanged source-matching library; **87 reporting/provenance tests** pass
(four optional skips). No producer, native or checker dependency changed,
so original proof/extraction/compile receipts remain historical rather than
being relabeled as fresh builds. Exact both-parent/source/visual audits pass.
The integration-only merge remains local until the next milestone.

## Seq-26: loop composition and emptiness milestone

Fresh complete replay at **2026-12-15 21:57:12 UTC** records **903 ACCEPT /
238 PARTIAL / four unsupported**, **279/418 Strings**. The ten owned gains
are exactly **r0842-r0847, r0911-r0912 and r0982-r0983**, beyond validated
baseline `b2d4d6afb`; inherited progress is excluded. All earlier ACCEPTs
remain and pending counts do not increase.

Primitive count intervals, power addition and count splitting justify the
six concatenation rules, bounded repetition of plus, positive-outer nested
unbounded loops and zero/positive-lower emptiness. Native intermediate plus
expansion is checked, not bypassed. The mathematical laws are generic over
the sequence element carrier and need no nonempty-alphabet assumption.
Canonical metadata, scopes, 512-node budgets and unsigned-overflow guards
remain. Signed expression bounds and zero-outer nested flattening are deferred.

Two real bounded/unbounded zero-minimum nonemptiness producer schemas bring
the separate total to **109**, with **53 full / 31 partial Strings rows**.
Row r0982 uses the certified engine and stays partial: native upper bounds
represented by negative signed parameters retain fallback. Carrier links
are checked by exact regex sort identity, not the overloaded loop `.high`.
Both equality orientations, carriers and proof modes pass direct and actual
arena tests, including maximum signed-bound success and unsigned-limit refusal.

The 34-source dispatcher and 71-source producer/test closures, genuine full
generation, four native suites, 140 public fixtures, 481-file staged preflight,
414 complete checker dependencies, 65 fixture modules and all **2,952 controls**
pass. New controls **36000-36039** retain 20 positives and 20 refusals.
All **4,257 artifact/runtime** and **87 reporting/provenance** tests pass
(four optional skips each). Exact staged/worktree **144/77/414** producer/
replay/dependency hashes, both-parent ACCEPT/pending preservation, unchanged
external columns, 211 frozen histories, the **212-frame** SVG/GIF/HTML and
actual inline JavaScript/data pass final publication audits. Only generated
sequence C changes; other kernels and ABI remain unchanged.

## Seq-27: singleton constructors and concrete character classes

Complete source-matching compiled replay at **2026-12-15 23:09:50 UTC**
records **915 ACCEPT / 226 PARTIAL / four unsupported**, **291/418 Strings**.
The twelve genuinely owned gains over `7237d9d6a` are **825-826, 830-831,
859, 862-864, 876 and 931-933**. The ten planned rows pass; the same checked
list interpreter also closes the concrete concat/unit/literal reversal and
bounded-power reversal fixtures. This is not a claim for general symbolic
power reversal or unrestricted word evaluation.

`SingletonLaws` proves singleton-language reversal by list involution.
`SingletonDispatch` authenticates singleton constructors and conditionals,
lowers singleton choices into sequence choices, and derives concatenation,
reversed concat order and bounded evaluated-word reversal. Primitive sequence,
conditional and language models are used, not assumed rewrite equations.
The implementation normalizes the trailing empty list in binary concat
explicitly. `CharacterPredicates` proves constant membership between successive
finite interval boundaries and a bounded equivalence search.
`CharacterClassDispatch` preserves a separate Boolean for every non-singleton
word, including empty words under complement. Its numeric alphabet is restricted
to String characters; the singleton producer/checker remains carrier-generic.
This follows the complement distinction in Lean `RE.rangeOf?_sound` rather
than treating regex complement as character-only complement.

Two certified producer schemas implement binary singleton concat and reversal
of a singleton unit: **109 -> 111 schemas**, **53 -> 55 full / 31 partial
Strings rows**. Rows **830 and 932** use the certified engine. Packet and
native tests check exact carriers, links, IDs, canonical metadata, String and
`Seq Int`, both proof modes and public arena entry points. Unsupported
conditional producers, symbolic range endpoints and exhausted budgets retain
fallback; r0982 remains partial.

The complete **79-source focused closure**, **119-source producer closure**,
real C extraction, **491-file staged-byte preflight**, **422 checker
dependencies**, **66 fixture modules** and **2,992 compiled controls** pass.
Controls **37000-37039** contain 20 positives and 20 refusals. Four native
suites, all 140 public fixtures, **4,297 artifact/runtime tests** and
**87 reporting/provenance tests** pass; the last two suites each retain four
optional skips. All 1,145 source/expected formulas and rewrite options are
unchanged. Exact **148/78/422** producer/replay/dependency hashes identify the
measured source. The new **213-frame** SVG/GIF/HTML distinguishes twelve
checker gains from two producer diamonds and preserves 212 frozen histories.
No new external replay or arena4 Pages deployment is claimed.

## Seq-28: partial words and certified equality cancellation

Complete source-matching compiled replay at **2026-12-16 00:18:19 UTC**
records **929 ACCEPT / 212 PARTIAL / four unsupported**, **305/418 Strings**.
Fourteen owned gains over `84abf18d6` are **r0587, r0688, r0690, r0692,
r0701, r0810-r0815 and r0821-r0823**. The ten planned rows pass; the same
algorithm also discharges shared-tail cancellation and the actual r0701
conditional singleton-prefix fixture. This does not certify general
maximum/minimum-length comparison. No incoming arena gain is counted.
All previous ACCEPTs and pending counts are preserved, with byte-identical
source/expected formulas and rewrite options for all 1,145 cases.

`WordLaws` proves generic list prefix/suffix cancellation and prefix
decomposition at two cons cells, following Lean `NSeq/Word.lean`'s word and
unit-head equality lemmas. `WordDispatch` expands canonical literals, units
and concats into bounded partial words containing singleton letters and opaque
whole-word chunks. It independently normalizes equality and prefix conditions,
retaining unresolved symbolic-element equalities. Its suffix proof cancels a
whole final piece; it never reverses the internal content of an opaque chunk.
Only canonical Char values are range-bounded; integer sequence elements remain
unbounded. Unsupported carriers, open terms and exhausted budgets refuse.

The separate carrier-generic producer implements binary shared-prefix and
shared-suffix equality cancellation with exact snapshot, sort, arity, parameter,
child-link and sentinel guards. It reuses equality plan 310 without an ABI
change: **111 -> 113 schemas**, **55 full / 31 -> 32 partial Strings producer
rows**. Row **r0810** uses **engine=certified**. Its producer tick remains
partial because the report row also includes broader vector cancellation.
Packet controls and native/public tests cover both orientations, String and
`Seq Int`, both proof modes and forged metadata.

The complete **26-source dispatcher** and **73-source producer/control**
closures pass. Genuine full generation verifies **123 producer sources**;
the **497-file staged-byte preflight**, **426 checker dependencies**,
**67 fixture modules** and all **3,032 compiled controls** pass. New controls
**38000-38039** provide 20 positives and 20 refusals, including wrong residual
words, changed element obligations, invalid characters, malformed declarations
and unbounded integer values above the character range. Four affected native
suites and all 140 public fixtures pass. Exact **152/79/426**
producer/replay/dependency hashes identify the measured source.

All **4,337 artifact/runtime** and **87 reporting/provenance tests** pass,
with four optional skips each. The **214-frame** SVG/GIF/HTML separates
fourteen checker gains from two schemas covering one additional partial
producer row, preserving 213 frozen histories.
No new external replay or arena4 Pages deployment is claimed.

## Seq-29: primitive first/global replacement and native declarations

Complete source-matching compiled replay at **2026-12-16 02:05:39 UTC**
records **944 ACCEPT / 197 PARTIAL / four unsupported**, **320/418 Strings**.
Fifteen owned gains over `a0f54faa5` are **r0724, r0731-r0733, r0735-r0739,
r0741-r0744, r0950 and r0952**. The two membership rows use checked replacement
congruence, not a new general membership algorithm. No incoming arena gain is
counted. All prior ACCEPTs and pending-count improvements are preserved.

`ReplacementLaws` defines leftmost nonoverlapping global replacement from
primitive list prefix/drop recursion, with an empty-needle no-op, and proves
its termination, identities and singleton-character morphism. Lean
`StrFuns.lean` supplies first replacement and `replaceAllChar`; its latter
specification is singleton-only, not an arbitrary-needle replacement theorem.
`ReplacementDispatch` normalizes bounded partial words, retaining symbolic
first/global residuals when matches are unresolved. Only proven mismatches
permit skipping a source element; symbolic elements are never assumed distinct.
The existing depth/size/scan budgets and unsupported-carrier refusals remain.

Three carrier-generic selection producers advance **113 -> 116 schemas**
and **55 -> 58 full / 32 partial Strings producer rows**. They certify empty
needle, identical needle/replacement and empty source with empty replacement.
Rows **r0737/r0738/r0741** use **engine=certified**. Exact snapshot links,
carriers, arities and parameter guards reuse the existing plan/ABI.
The broader empty-source/symbolic-replacement producer is explicitly refused:
the native equivalence oracle returns **UNKNOWN, incomplete theory nseq**,
not a counterexample. The independent mathematical/checker law is retained.

The first full replay passes fourteen gains; native r0744 then exposes that
the transported declaration is **`str.replace_all` even for `Seq Int`**.
Final authentication follows the actual native declaration, not the parser's
generic-sequence spelling. The 40 controls now construct that declaration
independently of the checker helper and refuse the forged generic alias.
The corrected **30-source closure**, **430 production dependencies**,
**68 fixture modules** and all **3,072 compiled controls** pass. Controls
**39000-39039** cover 20 positives and 20 refusals, first versus global
replacement, nonoverlap, symbolic residuals, unbounded integer elements and
forged declarations.

Genuine full **127-source producer regeneration**, the **503-file staged-byte
preflight**, four affected native suites and 140 public fixtures pass.
Exact **156/80/430** producer/replay/dependency hashes identify the final source.
All 1,145 source/expected formulas and options are unchanged; final native
artifacts exactly match the first Seq-29 extraction. The new canonical opcode
intentionally changes affected DAG declarations relative to Seq-28.
The first replay and both oracle/name-correction receipts are retained.
All **4,377 artifact/runtime** and **87 reporting/provenance tests** pass,
with four optional skips each.
The **215-frame** visualization separates fifteen checker gains from three
new full producer rows and preserves 214 frozen histories.
No new external replay or arena4 Pages deployment is claimed.

## Post-Seq-29 mandatory arena integration

Published **`9a0543993`** is followed immediately by the required pull of arena
**`f6a17ee84`**. Its BV equality/field-packing implementations, new registered
fixture and four native supplemental badges are inherited, not owned Strings
gains. Both parents' evidence survives the profile/GIF/HTML conflict resolution.
The complete **109-source fixture closure**, five native suites and all
**142 public fixtures** pass.

Fresh native proofs change only **r0352/r0355**, while all 1,145
formulas/expected results/options/engines, **80 replay sources**, **430 checker
dependencies** and **156 producer hashes** remain unchanged. The retained
library shortcut is correctly refused on changed artifacts. A fresh complete
matching replay at **2026-12-16 02:55:19 UTC** preserves **944 total ACCEPTs**,
**320/418 Strings**, all **3,072 controls** and every pending-count improvement.
It verifies **430 production sources** and **68 fixtures**; both BV rows remain
ACCEPT. Producer coverage stays **116 schemas / 58 full / 32 partial**.
The **216-frame** combined history retains **215 frozen parent entries**.
All **4,377 artifact/runtime** and **88 reporting/provenance tests** pass
with four expected skips each.
This integration-only commit is local; the next milestone starts from this
combined baseline and must add at least ten genuinely new owned ACCEPTs.

## Seq-30 decimal conversion milestone

The fresh source-matching compiled campaign at **2026-12-16 06:30:50 UTC**
reaches **954 ACCEPT / 187 PARTIAL / four unsupported**, **330/418 Strings**.
The ten owned gains beyond both integration parents are **r0783-r0786,
r0789-r0791, r0805 and r0816-r0817**. All previous ACCEPTs and pending-count
improvements survive. The complete **436-source production closure**,
**69 fixture modules** and **3,112 compiled controls** pass.

`DecimalLaws` derives ASCII conversion laws from the primitive digit
printer/parser, aligned with Lean `SeqRegular/Decimal.lean` and
`Conversions.lean`; no accepted rewrite equation is assumed. The checker
handles concrete conversions, integer/short-word round trips, trailing
digits, leading zero and printed-word equality, retaining exact native ITEs.
Actual r0784/r0790/r0791 proofs require canonical `seq.empty`, not an empty
String-literal node. The correction and its normalized primitive empty-word
proof pass the complete **36-source implementation closure** and all
**40 independent positive/refusal controls** at unchanged resource limits.
The earlier seven-gain campaign is preserved rather than misreported as ten.

The genuine producer adds negative-integer printing and empty-string parsing:
**118 sequence/regex schemas**, **58 full / 34 partial** Strings producer
rows. Rows r0783/r0785 are only **partial** because their actual matrix
examples are positive printing and nonempty parsing. Existing plans,
packet/metadata/sort guards and fallback behavior remain intact. All
**162 producer hashes** match the verified generated C.
The four affected native suites, **143 public fixtures**, checkout Python
bindings/CLI smokes and the full **163-test native suite** pass.
History/visual publication keeps these producer changes separate from the
ten owned checker gains and from inherited supplemental badges.
The actual **217-frame GIF / SVG / HTML** preserve **216 frozen parent
histories**. All **4,417 artifact/runtime tests** and **88 reporting/provenance
tests** pass with four expected skips each; the complete source/ABI,
ownership, history and actual-asset audit passes.

## Remaining dependency-ordered backlog

### Seq-32 local derivative replay: two bounds-blocked rows

The complete source-matching replay in `build/arena4-seq32-full-attempt1`
passes at **2026-12-16 20:16:59 UTC**: **1,116 ACCEPT / 29 PARTIAL /
zero unsupported**, **416/418 Strings** and **3,337 passing global
controls**. Relative to validated `b752f29d7`, the only newly accepted
row is **r0934**. All prior ACCEPTs and pending bounds are preserved;
inherited gains are zero. The user explicitly approved a final one-row
publication exception to `arena4`; the ordinary ten-owned-row threshold
remains unchanged for other milestones.

The independent checker follows Lean `Derivatives.lean`'s
`derivative_correct`: derivative membership is primitive left quotient.
It authenticates native tag 449 and the entire canonical declaration,
then checks singleton ground words within the existing 32-character
bound. Its scoped native replay passes r0934 and 27 exact controls.
The independent arena producer handles the structural polymorphic
`to_re(unit(head) ++ tail)` case with the identical head node. String
and integer-sequence public native positives/refusals pass. This adds
one schema and one **partial**, not full, producer row:
**121 schemas / 60 full / 35 partial Strings rows**.

The complete producer/test closure and genuine generation pass with
173 exact provenance files and unchanged shared ABI. Strict checking
covers 518 production dependencies, four scoped fixture modules and
82 full fixture modules. The full campaign authenticates and retains
the preceding scoped production-gate receipt; it does not relabel
unchanged cached proofs as fresh verification.

Final validation passes **4,488 compiled runtime tests** without skips,
**138 reporting/routing/history/external-adapter tests** with two expected
skips, and **19 renderer tests** with one expected skip. Exact worktree,
artifact and actual-asset audits pass: 729 hashes, 173 producer provenance
files, 6,824 unchanged native artifacts and only r0934's intended transport
change. All 321 frozen history records, external columns and 43 supplemental
badges survive; actual SVG/GIF/HTML are regenerated for 322 rounds.

| Remaining matrix rows | Required next semantic work |
|---|---|
| r0655-r0656 | Authenticate an in-bounds premise from proof context before applying map/mapi access commutation. Preserve arbitrary primitive out-of-range values and keep the original unguarded fixtures PARTIAL; do not assume the rewrite equation or change its meaning. |

No ordinary unguarded sequence/regex matrix gap remains. Even accepting
both bounded-access rows could not yield ten new owned rows from this
baseline. Do not count inherited coverage, producer schemas, control
instances or supplemental badges toward the publication threshold.
The user explicitly authorized publishing this final one-row milestone,
then merging `origin/arena`. That exception does not certify bounds or
turn producer/control counts into ACCEPT gains.

### Producer-first continuation after checker exhaustion

The user directed further work on certified rules when checker gaps run
dry. After the approved Seq-32 publication, mandatory arena integration,
source-matching validation and cooldown, select coherent missing sequence
or regex producer families from the matrix. Prefer independently proved
polymorphic structural rules and reuse the stable arena packet ABI.
Require primitive-semantic proofs, genuine generation, exact source/tool
provenance, packet refusals, public native integration tests and matching
checker replay. Make producer schemas and full/partial producer rows
visible in all three reports and actual SVG/GIF/HTML; do not count them
as new checker ACCEPTs or weaken the r0655-r0656 bounds requirement.

### Historical R42 integration replay: three remaining rows

The source-matching full replay in `build/arena4-r42-integration-full`
passes at **2026-12-16 18:12:44 UTC**: **1,115 ACCEPT / 30 PARTIAL /
zero unsupported**, including **415/418 Strings** and **3,310 global
controls**. Every ACCEPT and pending-count bound from local `e10039ba5`
and incoming arena `3aec4db16` is preserved. The nine inherited Strings
gains are **r0700, r0782, r0799, r0819-r0820, r0824, r0942, r0949 and
r0987**; r0196 and r0250 are inherited non-Strings gains. There are
**zero new owned gains**, so this integration does not qualify for a push.

| Remaining matrix rows | Next semantic work |
|---|---|
| r0655-r0656 | Keep PARTIAL without authenticated in-bounds premises. Arbitrary primitive out-of-range `nth_i` values refute unconditional map/mapi commutation. Do not alter the fixture meaning or constrain those values to force ACCEPT. |
| r0934 | Authenticate delegated regex derivative semantics and its exact native transport from primitive language meanings. An opaque declaration name is not a derivative certificate. |

Producer coverage remains **120 schemas / 60 full / 34 partial Strings
rows**. All **171 producer file contracts** are unchanged; the genuine
incoming generation/tool receipt is retained, not relabeled as fresh
generation. The complete **516-source production closure / 81 fixture
modules** passes. All nine affected scoped campaigns pass serially,
with at most four workers: **131 overlapping row invocations / 2,414
overlapping controls**, matching the full replay's sources, outcomes,
pending bounds and native artifact hashes. The dated baselines below are
historical, not the current backlog.

Final source-rooted validation passes **4,461 compiled runtime tests**
without skips, **129 reporting/routing/history/external-adapter tests**
with two expected skips, and **19 renderer tests** with one expected skip.
The history preserves **320 exact frozen parent records** plus one
measured integration frame; actual SVG/GIF/HTML are regenerated for
**321 rounds**. These checks do not create owned ACCEPT or producer gains.

Only one remaining row is a normal unguarded semantic/transport gap.
Ten genuinely new owned Strings conversions cannot be obtained from this
three-row backlog under the existing semantics. Do not count inherited
improvements, supplemental controls or producer signatures toward that
threshold. Finish the required integration locally and honor its cooldown
before new work; do not push an integration-only commit.

### Historical post-Seq-31 arena integration: 12 remaining rows

The current-source full replay in
`build/arena-seq31-integration-certified3` records **1,104 ACCEPT /
40 PARTIAL / one unsupported**, including **406/418 Strings**, at
**2026-12-16 17:08:58 UTC**. All **3,310 global control invocations** pass;
the catalog includes 42 retained decimal aliases, not 42 unique coverage
improvements. Every parent ACCEPT and previous pending-count bound is
preserved. The required integration joins published Seq-31 `1c32aad2c`
with arena `ce364242b`. All seven affected scoped preservation campaigns
pass, followed by fresh execution of their unchanged compiled libraries
after a test-only namespace-registry correction. This is integration
progress, not a new owned milestone.

The thirteen inherited Strings gains are **r0652, r0679-r0682, r0699,
r0734, r0892, r0966, r0975, r0985 and r0988-r0989**. They contribute
**zero owned gains** toward the next ten-row milestone. Producer coverage
remains **120 schemas / 60 full / 34 partial Strings rows**: all 171
authenticated producer files are unchanged, retaining their genuine
generation receipt rather than claiming fresh generation.

The scoped libraries cover **91 overlapping case invocations / 2,204
overlapping controls**, not additional unique ACCEPT rows. Their original
proof/compilation receipts remain unchanged; separate reexecution receipts
authenticate the exact non-runtime test-source delta against the final full
baseline. The final artifact/runtime suite passes **4,461 tests / one skip**;
reporting/routing/history tests pass **48 / two skips**, and renderer tests
pass **19 / one skip**. The history retains 306 frozen parent records plus
one integration frame. The two dispatch entry points intentionally reuse
47000-series IDs; range uniqueness is checked independently within each.

| Remaining matrix rows | Next semantic work |
|---|---|
| r0655-r0656 | Keep PARTIAL without authenticated in-bounds premises. Primitive out-of-range `nth_i` values refute unconditional map/mapi commutation; do not constrain those values to force acceptance. |
| r0700 | Prove the suffix condition for deleting a singleton's first occurrence, including the native Boolean/conditional leaves. |
| r0782 | Connect signed BV conversion's sign test, optional minus sign and negated unsigned conversion to primitive signed/unsigned meanings. |
| r0799 | Authenticate the actual singleton value-distinctness evidence; different opaque AST IDs do not prove unequal values. |
| r0819-r0820, r0824 | Prove length-forced empty pieces, unit-run nonoverlap and justified prefix/suffix multiset splitting, preserving unresolved comparisons. |
| r0934, r0942, r0949 | Authenticate delegated derivative semantics, symbolic singleton range bounds and the exact `can_be_member` rejection witness. Do not recognize an opaque derivative by its name. |
| r0987 | Establish nonempty feasible character ranges from authenticated constraints and the native character domain, not an assumed rewrite equation. |

These are twelve matrix gaps, not twelve safe unconditional equations.
After completing integration validation, retain its commit locally and wait
at least 120 seconds before another owned round. The next publication still
requires ten genuinely new owned Strings ACCEPTs, primitive-semantic producer
progress and the matching strict replay/report/visual gates. If fewer than ten
sound conversions can be established from the remaining rules, report the
specific semantic or transport blockers rather than weakening a contract,
counting inherited gains or relabeling PARTIAL results.

### Seq-31 validated replay: 25 remaining rows

The full source-matching compiled replay in `build/arena-seq31-certified`
passes at **2026-12-16 14:14:20 UTC**: **1,091 ACCEPT / 53 PARTIAL /
one unsupported**, **393/418 Strings**, and all **3,268 global controls**.
The exact ten new owned ACCEPTs are **r0605, r0687, r0697-r0698 and
r0763-r0768**. No inherited gains are counted, no earlier ACCEPT is lost
and no previous pending count increases. The integrated 383-row baseline
and completed earlier milestones below remain historical evidence.

The two new certified first-replacement boundary producers independently
raise coverage to **120 sequence/regex schemas / 60 full / 34 partial
Strings producer rows**. Genuine generation takes **322.141 seconds** and
all **171 authenticated file hashes** match without an ABI change.
The native build, four affected arena suites, public String/SeqInt paths,
wrong-replacement refusal and SMT/Python/help smoke tests pass.

Strict diagnostics cover the 30-source indexed-map closure plus fixture,
80-source boundary closure and complete **32-source typed-fold closure**.
The full gate covers **504 production sources / 81 fixture modules** and
genuine C compilation/execution. Explicit checked pointwise proof functions
support primitive fold inductions; narrow reflection lemmas compose under
existing proof-local fuel settings, without assumed rewrite equations or
larger limits. The Int-sequence fold input has separately modeled SeqInt,
Int and Bool accumulators, not an unrestricted higher-order carrier.
The five indexed-map and 27 fold/boundary controls now execute globally.
Failed/interrupted diagnostics remain recorded; the Pulse-reserved test
identifier and open-local test normalization failures were fixed without
changing checker contracts, guards or limits.

| Remaining matrix rows | Semantic work |
|---|---|
| r0655-r0656 | Retain PARTIAL without authenticated in-bounds premises: empty input and a constant mapped function refute universal map/mapi commutation with unconstrained out-of-range `nth_i` values. Do not constrain those values or assume the rewrite. |
| r0652, r0679-r0682, r0699-r0700, r0734 | Guarded suffix access, public containment alternatives and terminal replacement-window ITEs. |
| r0782, r0799, r0819-r0820, r0824 | Symbolic signed BV conversion, singleton distinctness, length-forced empty pieces, nonoverlapping unit runs and multiset-split equality. |
| r0892, r0934, r0942, r0949, r0966, r0975 | Nested union/star normalization, derivative delegation, symbolic ranges, membership rejection, bounded `at` singletons and ground bisimulation. |
| r0985, r0987-r0989 | Eligible ITE lifting, feasible character ranges, trivial character conditions and defining-equality substitution with checked context. |

The affected family-local campaign also passes: **ten matching ACCEPT rows /
546 overlapping controls / 11 strict fixtures**. All **4,769 artifact/runtime
tests** pass with three skips. Reporting/provenance runs pass on Windows
(119 tests / 27 skips) and WSL (100 overlapping tests / 20 skips). The bounded
native `/a /j:4` run passes all **164 suites**. The first plain `/a` run's
unintended eight-job default is recorded explicitly in `ARENA_PROFILE.md`.
The actual **282-frame GIF / SVG / HTML** preserve all **281 frozen parent
records**; the audit checks all ten changed orange-to-green cores, every
native artifact hash, producer ABI/provenance, external columns and HTML JS.

These are exactly **25 PARTIAL Strings rows**, not unrestricted producer
schemas. Complete the qualifying `arena4` push,
immediately integrate `origin/arena`, revalidate and observe the 120-second
cooldown before selecting another owned round. Do not reopen compilation
optimization or restart completed milestones.

### Current c3ac94c6f integration: 35 remaining rows

The source-matching full replay of local `d27ad371b` merged with arena
`c3ac94c6f` passes at **2026-12-16 10:33:24 UTC** in
`build/arena-next-post-sync-certified`: **1,081 ACCEPT / 63 PARTIAL /
one unsupported**, **383/418 Strings**, and **3,236 global controls**.
The accepted set is the exact parent union. Strings rows
r0670/r0672/r0673/r0857/r0915 are inherited improvements, not owned
milestone gains. The 169-input genuine incoming producer receipt is retained
byte-for-byte; there is no new generation or new producer-schema claim.

All **498 production sources / 81 fixture modules** pass the full gate.
The separate five-source transcendental test closure and thirteen paired
public Boolean/ITE fixtures also pass. All four intersecting compiled
campaigns match the full matrix: algebra **12 ACCEPT / 315 controls**,
loop algebra **10 ACCEPT / 550 controls**, replacement/preimage
**10 ACCEPT / 578 controls**, and analytic **29 ACCEPT / two PARTIAL /
157 controls**. These control catalogs overlap and are not additive
unique coverage. The actual **281-frame GIF / SVG / HTML** preserve
all **280 frozen parent histories** and explicitly label **zero owned /
five inherited Strings gains**. All **4,716 artifact/runtime tests** and
**94 reporting/provenance tests** pass with one and four expected skips
respectively. The staged-source, native-input, producer/ABI, ownership,
parent-prose, frozen-history and actual-asset preservation audit passes.
This integration remains local until the next qualifying owned milestone.

| Remaining matrix rows | Semantic work |
|---|---|
| r0605, r0655-r0656, r0687, r0763-r0768 | Shifted indexed maps, guarded mapped access, concat-edge folds, map/fold decomposition, indexed sums and idempotent updates. Candidate coherent ten-row round after integration validation and cooldown; no owned round has started. |
| r0652, r0679-r0682, r0697-r0700, r0734 | Guarded suffix access, public contains alternatives, self-replacement prefix/suffix identities and terminal replacement-window ITEs. |
| r0782, r0799, r0819-r0820, r0824 | Symbolic signed BV conversion, singleton distinctness, length-forced empty pieces, nonoverlapping unit runs and multiset-split equality. |
| r0892, r0934, r0942, r0949, r0966, r0975 | Nested union/star normalization, derivative delegation, symbolic ranges, membership rejection, bounded `at` singletons and ground bisimulation. |
| r0985, r0987-r0989 | Eligible ITE lifting, feasible character ranges, trivial character conditions and defining-equality substitution with checked context. |

These are exactly the **35 non-ACCEPT Strings rows** in the fresh full
replay, not 35 unrestricted producer schemas. Preserve the completed
milestones, primitive semantics, Lean specifications, independent checker,
refusal guards and resource limits. The next push still requires at least
ten genuinely new owned Strings ACCEPTs beyond this merged baseline.

The following 40-row section records the previous, completed integration.

### Post-Seq-30 merged baseline and remaining 40 rows

The required integration of arena `a095c06b0` into published Seq-30
`55e02b3d8` has a complete compiled replay in
`build/arena-seq30-post-push-certified4` at **09:03:32 UTC**:
**1,057 ACCEPT / 87 PARTIAL /
one unsupported**, **378/418 Strings**, and **3,234 global controls**.
The ACCEPT set is exactly the two-parent union, with no pending-count
regressions: **48 incoming-only Strings gains** are inherited, while owned
r0784/r0790/r0791 survive beyond the incoming parent. This integration
adds **zero new owned milestone gains**. Sequence/regex producers remain
**118 schemas / 58 full / 34 partial** Strings rows; combined genuine
producer generation covers **169 source hashes**.

Final post-calibration source-matching full replay passes, as do the
additional **410 incoming arithmetic scope-local controls**. The scoped
preimage campaign exposed one valid overlap:
NumericDispatch locally refuses a 33-zero decimal literal, while the
integrated DecimalDispatch correctly proves its integer value is zero.
The original local-refusal proof and AST remain; the integrated calibration
now expects ACCEPT, and an additional wrong-result control must refuse.
The repaired preimage scope passes **522 controls / ten selected ACCEPTs**;
fresh loop replay passes **527 controls / ten selected ACCEPTs**.
This is integration validation, not an additional accepted matrix row.
The actual **264-frame GIF / SVG / HTML** preserve **263 frozen parent
histories** and label the integration **0 new owned; 48 inherited Strings**.
All **4,713 artifact/runtime** and **93 reporting/provenance tests** pass
with one and four expected skips respectively. The final staged-source,
producer/ABI, ownership, frozen-history and actual-asset audit passes.
Its native-input comparison explicitly preserves incoming width-normalized
r0278, legacy-div0 r0527 and newly representable BV r0288/r0296/r0340;
all other native inputs/expectations remain unchanged.

| Remaining matrix rows | Semantic work |
|---|---|
| r0605, r0655-r0656, r0687, r0763-r0768 | Shifted indexed maps, guarded mapped access, concat-edge folds, map/fold decomposition, indexed sums and idempotent updates. Candidate coherent ten-row round; rederive after the next required fetch and completed integration/cooldown. |
| r0652, r0670, r0672-r0673, r0679-r0682, r0697-r0700, r0734 | Guarded suffix access, compact boundary pruning, public contains alternatives, self-replacement prefix/suffix identities and terminal replacement-window ITEs. |
| r0782, r0799, r0819-r0820, r0824 | Symbolic signed BV conversion, singleton distinctness, length-forced empty pieces, nonoverlapping unit runs and multiset-split equality. |
| r0857, r0892, r0915, r0934, r0942, r0949, r0966, r0975 | Sorted regex-set merging, nested union/star normalization, negative expression loops, derivative delegation, symbolic ranges, membership rejection, bounded `at` singletons and ground bisimulation. |
| r0985, r0987-r0989 | Eligible ITE lifting, feasible character ranges, trivial character conditions and defining-equality substitution with checked context. |

These are the **40 non-ACCEPT Strings rows** in the last complete merged
replay, not forty promised independent producer schemas. Completed Seq-11
through Seq-30 milestones are not restarted. Primitive semantics and Lean
specifications, genuine producer work, independent ACCEPT evidence,
refusal guards and explicit scope/budget checks remain prerequisites.
Commit this integration locally only; the next push requires at least ten
new owned Strings ACCEPTs beyond the then-current merged baseline.

### Historical post-Seq-24 baseline and broader semantic obligations

The required post-Seq-24 pull of arena `c2af5dc29` into `97f175c58`
passes fresh complete replay at **2026-12-15 18:44:46 UTC**:
**883 ACCEPT / 258 PARTIAL / four unsupported**, **259/418 Strings**.
Its ten structural-regex gains are inherited, not a second owned milestone.
Both parents retain all ACCEPTs and never increase pending counts.
Both checker families remain; the owned 40 membership controls move to
34000-34039 to avoid the incoming structural family's 33000-33039 IDs.
All **408 dependencies / 63 fixture modules / 2,872 controls** pass.
The full producer regenerates for the combined Array/sequence source set;
the sequence count stays **105 schemas / 53 full / 29 partial rows**.
All six native suites and 140 public fixtures pass. A capability-driven
r0150 engine-switch regression is fixed by explicitly retaining its legacy
engine, with all six native artifacts identical to the published baseline.
The **210-frame** merged history preserves **209** parent entries; this
integration-only commit remains local until the next qualifying milestone.
Final **4,177 artifact/runtime** and **83 reporting/provenance** tests pass
(four optional skips each), as do exact index/worktree source hashes,
parent-identical generated kernels, SVG/XML/GIF and actual inline HTML JS.

| Gap | Required semantic work before acceptance |
|---|---|
| Length arithmetic and in-bounds element access | Seq-16 adds exact equal-branch conditional lengths, bounded typed `nth`/`nth_i` selection, public guards and conditional congruence. Extend beyond the existing evaluation budgets to symbolic bounds and general vector traversal; keep `nth_u` independent and uninterpreted. |
| Remaining contains, prefix, suffix and membership | Seq-28 adds partial-word prefix comparison, shared-prefix cancellation and aligned literal/unit decomposition. Extend to general suffix reflection, checked contextual premises and singleton-language membership; distinguish String from arbitrary element sorts. |
| Remaining concat normalization and literal folding | Seq-28 checks bounded partial literal coalescing among unknown concat pieces (r0587). Add general certified producer literal packets, larger compact representations and ordering evidence. |
| Nested slicing, compact powers and concat traversal | Seq-12 adds numeric window composition, bounded leading-unit windows and prefix reassembly. Add signed symbolic suffix/prefix trims, general minimum/maximum bounds and compact powers with overflow-free host-side indices; the full traversal algorithms remain unproved. |
| Remaining first/last occurrence search | Seq-14 proves primitive first/last recursion, offset clipping, empty/self needles, extraction bounds, length impossibility and bounded canonical-character search. Extend to symbolic concat skipping, contextual occurrence bounds and general element equality; preserve the `-1` failure convention and extremality. |
| Sequence equality and compact ground utilities | Seq-28 checks bounded shared-endpoint cancellation, unit/literal alignment and residual-empty conditions, and certifies binary common-prefix/common-suffix producers. Add general vector producers, length-split disjunctions and larger partially symbolic compact utilities using the checked length/literal foundation. |
| Remaining string/character comparisons and conversions | Seq-17 covers primitive lexicographic self/empty/duality rules, bounded ground order, code-point conversions and singleton ASCII digit tests. Add numeric parsing/printing, remaining character operations and contextual comparison evidence; retain invalid-input conventions and the distinction between characters and arbitrary sequence elements. |
| Regex loops, ranges and reverse | Seq-27 adds singleton concat/conditional lowering, concrete and structural singleton reversal, and concrete range Boolean algebra; Seq-26 adds interval concatenation and nested repetition. Next prove signed expression bounds, remaining constructor normalization, general symbolic power reversal and symbolic endpoint comparisons; retain complete language semantics and explicit normalization budgets. |
| Nullability, derivatives, inclusion and ground matching | Seq-26 adds zero/positive-lower loop emptiness to Seq-25's structural emptiness and witnesses. Nullable/derivative recursion, inclusion and ground matching still need certified algorithms and termination/budget evidence, not assumed analysis answers. |
| General replacement and conversion | Seq-29 adds primitive nonoverlapping global replacement, bounded first/global partial-word normalization and three selection producers. Next address terminal-window conditionals r0734, self-global replacement conditionals r0740, contextual matches, larger compact inputs and numeric conversion. Preserve unresolved-match and budget fallback. |
| Remaining higher-order maps and folds | Seq-19 adds closed Int map/mapi and elementary nonindexed folds, plus polymorphic certified map lengths. Extend checker carriers, indexed folds, shifted-index extraction/concat, lambda identities/compositions and checked beta/scoping; do not assume out-of-range mapped `nth_i` commutation. |
| Contextual rewriting and open terms | Explicit checked premises and context dependencies, capture-avoiding lifting under binders, then discrimination-tree indexing; never certify an ambient-context assumption as an unconditional rewrite. |

These are not counted as complete or ACCEPTed merely by appearing in the plan.
