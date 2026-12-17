# Z3 development instructions

## Keep each round small and reproducible

Read this file first. Check the branch, upstream and working tree before editing.
For follow-up work, consult recent session history and the existing progress
section instead of rediscovering completed work. On `arena`, use `Arena.md`,
`ArenaCertified.md` and `ARENA_FIXIT.md` for architecture, evidence and open issues.
Read the relevant implementation and tests, not every report or theory.

Choose one coherent change, its expected behavioral improvement, and its
validation cone before starting. Batch related edits and independent reads.
Reuse known toolchain locations and successful commands; probe again only when
the host, configuration or failure gives a reason. Do not install dependencies
speculatively. Do not start a second build or scheduled iteration while the first
is still using the same outputs.

Before every push to `arena`, update `ARENA_PROFILE.md` with the measured build
and validation timings for that push, a timing visualization, observed hotspots
and implemented improvements. Distinguish cold work, warm-cache reuse, retries,
overlapping tasks and end-to-end elapsed time. Retain dated baselines and source
identities; do not invent missing timings or sum overlapping worker durations.
Use command timing sidecars (`*.log.timing.json`) and phase receipts to separate
F* verification, extraction, C compilation, native builds and runtime tests.
Analyze opportunities in build orchestration, F* sources and F* itself without
weakening proof contracts, dependency closures, cache/provenance checks or limits.

## Validate only the cone of influence

The cone includes changed behavior, direct callers, shared invariants and proof
dependencies, not just changed filenames. State the selected targets/tests and
why they cover the change. Start with a regression that distinguishes the fix,
then run the smallest relevant existing selection.

Assert the exact nonempty row set before calling scoped `run.extract`.
An empty `args.rows` selects the entire matrix, not zero rows; a reversed or
empty range can accidentally widen validation. Keep failed setup receipts and
their timings distinct from successful proof/replay commands.

Keep retained native fixture IDs compact; do not recursively prepend
`retained_` across rounds. Preserve original IDs in explicit provenance mappings.
On Windows, require all six expected artifacts for each native PASS: an
overlong output path can otherwise leave a successful status without files.

| Change | Required local validation |
|---|---|
| Instructions or prose only | `git diff --check`; check referenced commands/paths. No solver build, F*, bindings or unit tests. |
| Arena lifecycle, sharing, rollback or construction | Build `test-z3`; select affected `rewrite_arena`, `arena_rewriter`, `arena_bv_sharing`, `arena_seq_rewriter`, `arena_theory_plugins` suites. Shared invariants may require all five. |
| One theory reducer or tactic | Its native suite plus affected arena integration/proof cases; exercise the actual public path if changed. |
| Certified producer or F* contract | Changed module/test roots, their complete local proof closure and affected clients; regeneration and native adapter checks when generated inputs change. Include `arena_certified_expansion` when relevant. |
| Python/API/benchmark harness | Source-rooted relevant unittest class/methods; build the library/bindings only when needed. |
| Matrix extraction or external proof adapter | Relevant `arena_unit_tests` harness tests and selected row IDs; real checker replay for the changed transport. |
| Build, packaging or CI | Validate the affected configuration/target or workflow commands. Sanitizers only when memory/lifetime behavior or sanitizer gates are in scope. |

Do not run `test-z3 /a`, repository-wide Python discovery, every proof checker,
full matrix campaigns, CLI help, or unrelated language-binding/model smoke tests
by default. Use broader suites only for a demonstrated shared dependency, a
targeted failure that leaves wider uncertainty, or an explicit full-validation
request. Once the relevant checks pass, finish the round (commit/push when
requested); do not repeat unchanged checks just to fill a round. After a merge,
rerun checks for changes intersecting the cone, not every previously successful
command.

`src\test\main.cpp` is the selector authority. `/a` omits extra tests such as
`arena_proofs`, argument-taking `arena_unit_tests`, `finite_set` and
`finite_set_rewriter`; request those explicitly when relevant.
For source-rooted `arena_unit_tests.test_rules` selections, set `PYTHONPATH` to
`arena_unit_tests`: that module imports `run` directly.

Keep `arena_unit_tests/certification_rounds.json` compact: use
`run.write_certification_history(history)` for checker updates, producer rounds
and session helpers. Preserve the schema, every historical object, receipt and
artifact hash; compare parsed history before/after any layout migration.
Do not reintroduce `indent=2`, truncate evidence or rewrite Git history to fit
the 100MiB regular-blob ceiling. Storage work is not an acceptance gain.
Validate changed history behavior with `test_rules.CertificationHistoryStorage`
and the targeted `scripts/tests/test_arena_progress.py` suite.

Near the blob ceiling, forecast both alternating tracks before expensive work.
The usual4MiB acceptance reserve is conservative, not the actual blob limit.
If it would reject a fitting round, use the latest comparable acceptance frame's
compact encoded size plus the largest growth between the last four acceptance
frames and64KiB padding. Record the calculation and require remaining headroom
to exceed it; retain the final actual encoded-size audit below100MiB.
Never obtain room by dropping historical objects, changing schema or weakening
artifact/proof/provenance checks. Storage forecasts are not acceptance gains.

## Incremental native builds and multicore execution

Use CMake with Ninja for new build directories; reuse an existing compatible
configuration rather than cleaning, switching generators or rebuilding from
scratch. Z3 needs Python 3 and a C++20 compiler. `README-CMake.md` documents options.
Set `$jobs` to the available CPU budget, reduced for memory pressure and other
users/processes; detected cores are a ceiling, not an entitlement on a shared host.

```powershell
# New build only, from a configured C++ developer shell:
cmake -GNinja -S . -B build -DCMAKE_BUILD_TYPE=Release -DZ3_BUILD_TEST_EXECUTABLES=ON
# Request only the targets used by this change:
cmake --build build --target test-z3 --parallel $jobs
# Example for a sharing/rollback change; adjust selectors and worker budget:
.\build\test-z3.exe /j:4 rewrite_arena arena_rewriter arena_bv_sharing
```

Build `shell` when using the executable, `libz3` when using the library, and
`build_z3_python_bindings` when configured Python bindings are needed. The shell
links component objects directly: rebuilding only `libz3` does not update `z3`.
For Python configure `-DZ3_BUILD_PYTHON_BINDINGS=ON`, pin both `PYTHONPATH` and the
loaded Z3 library to this checkout, and run unittest discovery with
`-s examples\python -p test_arena_rewriter.py` or narrower source-rooted selectors.
Verify the imported module/library if results suggest a stale or system build.

Use the actual executable location for the generator/configuration; multi-config
builds may put it under `build\Release`. On Linux/macOS use native paths and
executables without `.exe`; determine the CPU budget on that host.
On Windows keep `vcvars64.bat` setup and compiler/build commands in the same
`cmd.exe` process. In WSL use compatible C and C++ compilers (e.g. Clang for both),
not mixed compiler flags.

Budget parallelism across concurrent C++, F*/SMT, test and external-checker
workers; do not give each pool all cores. Parallelize independent tests and ready
proof modules, not dependency chains. Give independent worktrees separate build,
cache and extraction directories; never let two writers share those outputs.

Long native builds can take tens of minutes: allow at least 30 minutes for a
fresh full build, 10 minutes for test compilation, and 5 minutes for unit tests.
Do not cancel progressing builds merely because a tool wait expires. Retain the
returned process/session ID, wait for completion notification, and read that
output rather than relaunching or repeatedly polling.

## F*/Pulse: small roots, complete dependencies, warm caches

Use `fstar\README.md` and the relevant backend's build tool for toolchain identity.
The certified arena Custard-C pilot and OCaml/Cherry checkers have different F*
requirements; do not assume one installation supports all backends. Select an
explicit checkout-built SMT executable and its actual `--z3version`. Prefer a
native Linux solver for Linux F*/Pulse; Windows/WSL solver pipes have stalled.
Keep high-I/O Linux builds/toolchains on WSL's native filesystem, not `/mnt/c`.
The Cherry backend in F* 2026.12.06 requires GCC 15+ on x86-64/AArch64 for
guaranteed tail calls. Use `run.py pulse --cc gcc-15` with a compatible installed
compiler; do not select Clang or disable the runtime's guaranteed-tail-call gate.

For validation-only replay libraries, use `run.py pulse --c-opt 0` to reduce
generated C compilation time. Keep all proof, provenance and compiled runtime
checks; this changes C optimization, not verification. The CLI default remains
`--c-opt 1`. Measure actual runtime again with the intended optimization level
before making performance claims, and record the selected level in the profile.

For a focused proof round, obtain the complete local closure of changed roots
and affected test/client roots using `checker_scope.dependency_command` and
`checker_scope.verification_closure` in `fstar\tools`. The latter also includes
local `.fst` implementations behind `.fsti` interfaces. Verify that selected
closure with `verify_checker.py` (source arguments are relative to `fstar`):

```text
python fstar\tools\verify_checker.py --fstar <fstar-exe> --cache-dir <backend-cache> --smt <checkout-z3> --z3version <actual-version> --jobs <J> <complete-local-closure...>
```

Do not pass only changed files when they omit required dependencies. The
scheduler uses F*'s `--dep full` checked dependency graph, not guessed manifest
order. An interface change can affect many clients; a proof-body-only change
usually does not require rechecking unrelated interface clients. Required local
implementations must still pass before extraction.

Before an expensive replay, run dependency discovery on every changed Pulse
fixture to catch syntax errors together. Separate model-free AST shape lemmas,
small list/value facts and quantified semantic composition; measure a real
uncached body check before claiming a proof speedup. Do not raise limits to hide
a hard bridge. Authenticate native encodings as emitted: regex epsilon may be
`str.to_re ""`, not only `str.to_re (seq.empty)`. Prove both from primitive
ground-word semantics rather than changing the fixture to conceal the mismatch.

For fold or mixed sequence/regex bridges, isolate constructor/sort/scope facts,
primitive projection values and the final semantic composition. Explicitly
export needed model components into fuel0 wrappers instead of unfolding whole
quantified models. Prove fold summaries by small list inductions; keep separate
mixed-binder valuations rather than strengthening existing models with accepted
equations. This reduces the guarded singleton-at composition from16.286s to1.470s
at unchanged limits. Retain arbitrary out-of-range nth values and authenticate
epsilon, unary OR wrappers and canonical operand orders exactly as emitted.

For indexed folds, export the explicitly quantified ternary-function fact and
the rewrite-result shape before final fuel0 composition. Do not rely on nested
quantifier inference or ask the final bridge to rediscover impossible branches.
Keep scalar arithmetic composition model-free; the resulting indexed-fold
bridge checks in0.117s at unchanged limits, instead of a stalled diagnostic.

For real/FP bridges, separate root/field or exact-unrounded-point lemmas from
one-step AST interpretation getters and final composition. Preserve NaN,
infinity and signed-zero distinctions. If an old primitive model is too weak,
use a separate faithful profile; never add the accepted rewrite as a premise
or canonicalize operand order in the interpretation to manufacture a proof.

The `floating-point-integer` replay family checks the bounded3/4-format integer
conversion profile across all five rounding modes. Keep its eight additional
native mode DAGs in `native_variants`, with distinct replay indices separate
from controls; they are not eight new matrix rows. Report native-DAG gains and
matrix-row gains separately and require a compiled PARTIAL baseline for each.
Retain the complete FloatingPointTests/PrimitiveTests/FloatingIntegerTests
fixture chain, directed overflow saturation, signed infinity and arbitrary
unsupported/unspecified conversions.

For symbolic zero-factor FMA, preserve the native finite guard and signed-zero
selection. Split finite multiplication from NaN/infinity, then compose primitive
predicate/ITE getters; keep finite rounding arbitrary. The guarded bridge checks
in87ms at unchanged limits. Its ten signed-zero/mode DAGs are one matrix row
plus nine variants, not ten row gains. The algebraic-FP route needs five fixture
roots; integer-FP preservation additionally needs FloatingIntegerTests.

The literal-one zero-FMA route uses a separate exact-rounding profile: only
representable +1 in FP(3,4), with an authenticated one of five modes, is fixed.
The original free-rounding model/checker and every other rounding choice stay
unchanged. Prove literal encoding/ratio, zero-plus-one, guarded FMA and final
AST composition separately; never assume the accepted FMA equation. Preserve
the finite guard, reject symbolic/forged modes, and retain the original-profile
refusal control. Rows1024/1025 each have nine mode/sign variants with disjoint
replay indices; mixed scopes must authenticate each selected row's full recipe.

Arbitrary-index constant/store equality uses the separate Array.CarrierDispatch
profile and `array-function` replay family. Preserve arbitrary inhabited index
types, including singleton domains: requiring both the old and stored values
to equal a constant is unsound for singleton U. Check every native DAG leaf,
including Lambda expansion/contraction, scoped constant reads and extensional
forall equality. Split index lookup, primitive normalization and quantified
composition; the final bridge checks in266ms at unchanged limits. Row580 has
nine literal/UF value-position variants with distinct replay indices, not nine
new matrix rows. Authenticate their legacy/exact route, complete recipe and
four fixture roots. Compose the existing integer-function interpreter for
closed native `int.function` values; authenticate IDs/descriptors, not names.
`BaseSort` takes a string, not an integer identifier.

Measure staging separately from proofs. A diagnostic body-only retry may reuse
a previously discovered complete closure only when every non-target source and
its native mirror still match that receipt byte-for-byte; refresh only selected
edited bodies, retain strict F* cache checks and recheck all source hashes after
verification. This reduced measured Windows/WSL staging from51.389s to0.552s.
An interface/import/root change requires fresh dependency discovery. Diagnostic
receipts never authorize replay or replace full production staging, complete
implementation verification or source/tool/checked-file stamp validation.

Replay preparation mirrors registered proof sources byte-exactly into its
private native Linux cache before dependency discovery, then verifies the
complete implementation closure there. Keep fixture includes on that mirror:
adding mounted repository proof directories back to F*'s search path can make
dependency discovery dominate the build. Preserve source/checked-file hashes,
success-only stamps and post-verification source stability checks.

Select `run.py pulse --acceptance-family <family>` explicitly for a scoped
preservation run. Restricting extraction rows alone still selects the common
control library, not that family's controls. Check `replay_scope`, exact control
IDs/results and source hashes in the receipt before claiming scoped validation.
Keep failed or incorrectly scoped receipts separately rather than replacing
them with the successful retry.

`run.py pulse` already calls production preparation. After focused proof checks,
normally invoke it directly; run preparation separately only to isolate a gate.
Never replace its source/tool/checked-file validation with saved metadata.
Scoped fixture checks must explicitly list imported fixture test modules:
`verify_fixtures` orders listed roots but does not add missing transitive roots.
Apply the same rule to the default full campaign: a chain can pass in its
scoped catalog yet fail there under strict Warning241. Keep equality,
replacement and extended-search roots ahead of the numeric forwarding chain.
Scoped Python control catalogs must match the selected Pulse module's actual
dispatcher. Adding IDs alone does not add forwarding branches: update those
branches and their explicit fixture roots, preserve IDs/outcomes, then exercise
the compiled library rather than counting classifier verification as runtime.
For mixed snapshots, also preserve incoming-only scoped report notes and their
TOC headings: the scoped updater rebuilds that prose from local receipt entries.
It can also remove whole incoming-only report sections. Reapply only selected
row ticks/timings, the progress block and the new scoped note to the frozen parent
report; audit every other parent report section as well as cases and frames.
Account for the renderer's canonical organization/TOC in the final comparison.

When a scoped family routes through `ArenaControls`, retain its complete
default fixture dependency list: selecting a few controls does not remove that
module's imports. A shared checker-interface change makes otherwise untouched
fixture caches stale under Warning241. Verify those clients, but still extract
only the selected rows and run only that family's controls, not a full matrix.

On warm replay, `dependency_verification_seconds` retains the last successful
production-proof stamp's duration; it is not that run's preparation wall time.
Use fresh command timing sidecars and distinguish cache authentication, retained
proof time and unpartitioned pipeline remainder instead of adding them together.

Sequence equality acceptance uses `--acceptance-family sequence-equality`,
`ArenaSequenceEqualityTests`, 151 compiled controls, five explicit fixture roots
and the complete 494-source production closure. Keep controls family-local.
Prove tokenization, concat cancellation, element comparisons and Boolean
normalization separately; the 32-source proof closure checks in 7.80s at existing
fuel3/ifuel1/rlimit50. Only canonical primitive meanings/literal distinctness
belong in its model, never accepted rewrite equations. Keep unknown atoms,
malformed declarations, open variables and bounded-work refusals conservative.
Finite-word containment reuses the proved prefix checker and primitive literal
distinctness; unknown element comparisons remain pending. Its structural helper
uses rlimit 10, and rows 670/672/673 are included in this canonical family.
Singleton containment distributes over concatenation: remove only elements
proved distinct from the queried unit, preserving unknown atoms and comparisons.
Absence of the known first needle element excludes a nonempty needle. These
structural helpers use rlimit 10 without strengthening the primitive model.

Sequence replacement acceptance uses `--acceptance-family sequence-replacement`,
148 compiled controls, six explicit fixture roots and a 416-source production
closure. Use per-position singleton-membership markers before eliminating a
replacement under extraction: both single-unit endpoints must be provably
different from the queried unit. Split containment decoding from its semantic
model; a separate shape lemma reduces the bridge from timeout to 503ms at
unchanged limits. Current `replace_all` exports have `interp=None`; never
authenticate their semantics by declaration name.

Extended sequence search uses `--acceptance-family sequence-search-extended`,
248 compiled controls, eight explicit fixture roots and a 418-source production
closure. Freeze actual intermediate ITE/sequence-equality/length leaves, not
just final normal forms. Separate declaration-shape, primitive Boolean-meaning
and semantic-case lemmas: this reduces the large dispatcher from 53.615s to
692ms and the complete 40-source focused check from 64.94s to 21.13s at unchanged
fuel3/ifuel1/rlimit50. Explicitly apply concat right-identity before unit-head
reasoning; pattern-match singleton/list witnesses instead of using nonexistent
`FStar.Classical.choose`. Never add accepted equations to the primitive model.

For certified equality fixtures, authenticate the selected theory dispatcher:
Array equality must call the Array producer's `reduce_eq`, not Basic `reduce`.
Before counting new declines, run retained positive controls through that same
route. If routing changes, compile an authenticated old-classifier baseline
with the corrected route too; never count a dispatcher repair as producer gains.
Keep all original calibration receipts and historical replay source bindings.

Two-coordinate `as-array` reads require the attested node's
`function_domain2`, not just the array's second index sort. Rule 14 authenticates
function arity against dimensions, both function-domain identities, both select
indices and the result sort before emitting `f(i,j)`. Regenerate the C/header
together after ABI changes; keep unary reads and three-coordinate refusal.

Binary `map` reads (report row 555, rule 13) authenticate both input arrays'
index domains and each mapped-function domain against that operand's **range**.
Here `function_domain2` is the second operand's value sort, not the second
index sort used by `as-array`. Keep unary arity explicit in its semantic lemma,
prove binary pointwise reads separately, and retain ternary-map/three-index
refusals. Seed producer checked files from its `cache` subdirectory, not the
parent build directory; changed sources still require complete verification.

Binary constant-array maps (row 563, rule 9) also authenticate both constant
constructors and value-sort links. In this request, `p.i` is the second array
and `p.other0` its constant value; do not reuse the map-read request's index/
second-operand fields. Keep unary arity explicit, prove binary constant
pointwise meaning separately, and refuse mixed nonconstant inputs and arity3.

Boolean Array OR producers (rows 567/568, rules 24/25) authenticate the basic
declaration, arity, both Boolean function domains/range and nested operand links;
never recognize operators by name. Keep the existing AND rules/contracts
separate. Decode declaration shape without semantic models, then instantiate
tiny primitive OR/NOT pointwise lemmas and compose through a fuel-zero wrapper.
Baseline both certified and default public paths: an old public MISMATCH that
becomes PASS is an intentional public gain, not an unchanged-artifact control.
Retain the failed expectation probe, original raw outputs and same-route AND
calibration controls; do not relabel existing matrix marks or ACCEPT counts.

For commuted nested Boolean complements (row 569, rule 27), retain the actual
source operand order in exported metadata. Hydrate unused child views rather
than swapping request/source links to reuse another rule: the primitive model
must describe the real AST. Separate shape, pointwise composition and a
fuel-zero wrapper; these obligations verify in 362ms/85ms/19ms at existing limits.

Direct Boolean Array idempotence (row 567, rule 26) authenticates both mapped
Boolean domains/range, canonical AND/OR, arity, array sorts and identical operand
links. Keep it separate from nested-duplicate rules. Use concrete global fixture
values in `assert_norm`: local record aliases left 20-44s SMT obligations where
direct normalization discharges the same refusal checks in under 300ms.
Proof-body-only changes still require genuine regeneration, but do not rebuild
or rerun native tests when the generated C/header and all native inputs are
byte-identical to the already validated build; audit that identity explicitly.
Capture those input hashes alongside the validated binary before proof-only
retries, rather than discovering after regeneration that the binding is missing.

Replacement-all acceptance uses `--acceptance-family sequence-replace-all`.
Native primitive tag 447 has canonical name `str.replace_all` even for generic
sequences; authenticate zero parameters, ternary arity and all sequence sorts.
Read actual native exports before constructing controls: a guessed canonical
spelling can make fixtures pass while real DAGs remain PARTIAL. Recompile the
unchanged checker on repaired exports and attribute zero gains to transport.
Use nonoverlapping finite-list semantics, preserve the nullable-source guard
for self replacement, and leave undecidable matches/fuel exhaustion residual.
Separate model-free shape facts from semantic composition rather than raising
proof limits. Retain the numeric controls and all explicit fixture roots.

For higher-order sequence proofs, separate model-free output views and sorts
from primitive projection lemmas and list induction. A shape predicate alone
may still leave expensive unfolding in a quantified dispatcher: expose its
branch-specific consequences in small lemmas before semantic reasoning.
Compose the final list equalities in a model-free, fuel-zero helper, then
return the AST equality through a narrow bridge. This reduces the higher-order
dispatcher from a failed 379s to a verified 35.7s, with a 13ms equality helper
and 131ms bridge, without raising limits or assuming rewrite equations.
Keep captured functions and offsets closed and preserve de Bruijn argument order.

For one-character replacement/regex preimages, prove replacement-as-map and
language inverse images independently of the AST model. Decode authenticated
literals, bounded finite ranges, allchar, concatenation, union, star and loops
into a small semantic representation; include every actual intermediate DAG
leaf, such as union reassociation/reordering and literal concatenation. Isolate
range decoding shape, interval semantics and the primitive model bridge:
these verify in 43ms / 49ms / 110ms and reduce the failed 105s decoder proof
to 34s without raising limits. Use `--acceptance-family regex-replace-preimage`
and explicitly retain its twelve fixture roots and prior 461 control outcomes.
If already-published exporter changes left historical typed hashes stale,
retain that failed probe, require all other historical hashes to match, and
freeze/replay current typed bytes exactly. Inherited drift earns no new gains.

For modular polynomial proofs, establish product-residue and four-sum-residue
normalization over arbitrary integers before combining them with ring identities.
Prove left, right and two-sided distribution separately, then compose their
contracts. This avoids mixing all nonlinear and modulo obligations in one query:
the failed 48.767s BV distribution step becomes about 0.94s across its helpers,
with unchanged fuel and resource limits. Verify the complete focused
implementation closure before retrying an invalidated production stamp.

For membership dispatch proofs, give each recognizer branch its own semantic
helper. Decode concatenation/nullable output shapes without a model; then expose
input membership, language composition and output Boolean projections explicitly.
Pass the selected nullable body to a pointwise language bridge instead of
carrying a match-generated forall over every possible branch. The measured
359.6s monolith becomes a 0.327s composition step plus about 91.6s of helpers;
retain those helper costs when reporting the improvement.

For commuted nested Boolean-map duplicates, retain the original nested node
instead of reconstructing or sorting its operands. Authenticate both mapped
functions, both Boolean domains, array signatures and the shared-child links;
AND/OR must match. Reuse existing child views and keep the request ABI unchanged.
Small model-free shape, pointwise and fuel-zero wrapper proofs verify in
276ms / 77ms / 18ms. Check both nested operand orders and proof modes, forged
functions at either level and mixed-operator refusals through the native path.

String/numeric acceptance uses `--acceptance-family sequence-numeric` and
`ArenaSequenceNumericTests`, retaining all 248 earlier sequence controls and
nine explicit fixture roots. Primitive export tags 443-446 authenticate the
native sequence family, unary arity, zero parameters, sorts and BV widths;
names alone are insufficient. If transport changes, independently compile
the unchanged old checker against the corrected exports before counting gains.
Keep original raw/graph bytes separate from intentionally changed typed exports.
Reuse `Z3.Seq.StringToInt` digit/round-trip proofs; split model-free declaration
and conditional shape facts from primitive meanings and typed composition.
Fixture-only fixes reuse the authenticated production cache, not a native rebuild.
Before proving a newly reached existing dependency, compare its checkout bytes
with Git. Resolve CRLF-only differences before verification when it is outside
producer attestations; otherwise preserve the genuine producer byte contract.
Never silently normalize an already attested source or relabel its receipt:
changed proof bytes require fresh verification and replay against those bytes.

Independent structural-regex acceptance uses `--acceptance-family regex-structural`,
`ArenaRegexStructuralTests`, and controls 33000-33039, retaining the complete
regex-algebra/closure/membership controls and their explicit fixture roots.
Authenticate canonical variadic declarations before applying unary identities.
Model the general variadic folds and primitive constructors, never the accepted
rewrite equations. Split empty-word, equality and conditional shape facts from
language lemmas instead of increasing fuel or resource limits. Freeze actual
baseline DAGs and confirm byte-identical new extraction; checker-only acceptance
does not require a native rebuild or producer regeneration.

Ground-regex acceptance uses `--acceptance-family regex-ground`,
`ArenaRegexGroundTests` and IDs 34000-34047, retaining all 332 earlier regex
controls and eleven explicit fixture roots. Inspect the actual native DAG:
difference can rewrite to intersection/complement before its membership leaf;
a passing direct source fixture does not establish that leaf's acceptance.
Preserve raw Windows artifacts separately from historical Linux LF evidence,
and compare both exact fresh before/after bytes and historical canonical hashes.

In executable F* normalization, guard expensive recursive calls with explicit
`if`, not `&&` arguments that can evaluate eagerly. Keep semantic Boolean helper
lemmas separate from witness recursion. Bound search shapes as well as fuel:
flat concatenation operands and fixed-positive-width repetition witnesses
avoid combinatorial splits; unsupported/failed searches must remain unknown.
Ground words cap at 32 characters, endpoints at 512 nodes and loop upper
bounds at eight. Split closed fixture groups and keep resource limits unchanged.
The complete 48-control ground fixture checks in 4.735s after the eager-search
failure; retain the failed and nine-ACCEPT provisional receipts honestly.

Regex language acceptance uses `--acceptance-family regex-language`,
`ArenaRegexLanguageTests`, IDs 35000-35047, all 380 retained regex controls and
twelve explicit fixture roots. Register a new semantic implementation in both
`checker_modules.json` and `run.py prepare`'s production roots; confirm its
interface/body hashes occur in the actual replay receipt, not merely a warm
cache. The complete closure is 410 sources. Keep accepted-sort/closed-scope,
constructor-shape and primitive-value lemmas separate from semantic proofs.
An explicit accepted-sort theorem reduced the typed bridge from timeout to
524ms at unchanged limits. Use semantic `Z3.Seq.Semantics.reverse` directly for
bounded concrete words: it is not definitionally `FStar.List.Tot.rev`.
After fixture failures, isolate that fixture against verified dependencies
before extraction/C compilation; retain failed receipts and refresh native
extraction's harness-source binding after any fixture edit.

Regex interval/word acceptance uses `--acceptance-family regex-interval-word`,
`ArenaRegexIntervalWordTests`, IDs 36000-36047, all 428 earlier regex controls,
thirteen explicit fixture roots and the complete 412-source production gate.
Replay the current checker on the selected actual DAGs before implementation:
the ten compiled PARTIAL1 baselines distinguish new acceptance from stale
historical labels. Keep native artifacts and producer identities exact.
An opaque exported derivative with `interp=None` is not authenticated by its
name; leave that transport outside a checker-only batch.

Separate language-congruence transfer from interval arithmetic. Pass only the
needed primitive model to constructor/member/equality helpers, rather than
instantiating every regex, word and Boolean meaning at unrelated expressions.
This reduces interval transfer from timeout to 150ms, conditional membership
from 7.818s to 480ms and the 38-source focused closure from 31.25s to 21.00s,
without changing proof limits. Preserve standard integer equality and Boolean/
sequence conditional meanings; never assume the accepted membership equations.
The first 174.475s pipeline includes fresh 412-source verification, unlike a
warm-cache-only replay; compare phase receipts, not misleading total ratios.
Keep new interval/word controls family-local, following arithmetic-power:
do not add them to the global `CONTROLS` catalog without adding corresponding
`ArenaControls.run` routes. No global dispatcher change is needed for a
family-local gate. Verify the thirteen scoped fixture checked artifacts
exist; a zero exit status alone is not a cache-completeness check.

Regex loop/algebra acceptance uses `--acceptance-family regex-loop-algebra`,
527 family-local compiled controls, fourteen explicit fixture roots and a
420-source production gate. Retain all 476 interval/word-era controls and the
unchanged global catalog. Derive loop concatenation from power addition using
explicit repetition-count witnesses and arithmetic count splitting; keep
bounded, lower-bounded, star and single-repetition meanings separate.
Decode declaration shapes without the semantic model, then transfer language
equivalence. This reduces the nonempty-word bridge from 36.156s to 276ms,
the suffix-intersection bridge from 8.294s to 637ms and the complete 36-source
focused closure from 51.89s to 10.00s at unchanged fuel3/ifuel1/rlimit50.
The extra shape lemmas take 636ms/781ms; no final lemma exceeds 1.856s.
When wrapping `FStar.Classical.exists_elim`, pass an explicit witness lambda:
its callback receives a witness refined by the existential predicate.
Only primitive meanings belong in the model, never accepted rewrite equations.

An exploratory global import pulled in unrelated legacy fixture normalization;
do not widen this scoped milestone to that graph. Blanket `--use_nbe true`
failed on a sequence fixture: never apply it globally without per-root proof.
The configured `--warn_error +241` still emitted warnings 241/247 and returned
zero for an uncached dependency. Inspect logs and actual checked artifacts,
not the flag's name, before claiming complete cached verification.

Finite-set-only producer edits can use `build_arena_pilot.py --finite-set-only`
with the same explicit compiler, SMT backend, and warm build directory. This
checks the finite-set implementation/test closure, preserves the legacy ABI,
and rejects changes to retained sources or generated artifacts. Retained
producer evidence keeps its original tool provenance. Use the full generator
for a shared-protocol or other-producer change; never bypass its hash checks.

FS-2's private extension adds a second classifier entry and the finite-set
semantic interface/implementation to that closure (seven sources total).
It covers symbolic Int ranges and restricted Int map/filter/size/singleton
equality laws. Verify and extract both `transport` and `classify_extension`;
do not omit the semantic implementation or hand-edit the shared Protocol.
Range cardinality is proved from a finite fresh-insertion construction, with
exact membership and count, not an assumed size formula. Keep map-intersection
and map-difference fallback: only images of union distribute unconditionally.
Separate packet-shape proofs from set-law proofs and use a zero-fuel wrapper.
The newly hashed finite-set semantic sources are pinned LF in `.gitattributes`.
Before committing, compare metadata hashes against staged Git blobs as well as
worktree bytes: Windows CRLF may otherwise pass locally and fail on Linux.

FS-3 adds `classify_equality` and the existing equality-dispatch semantic
implementation; the generator discovers their complete 23-source closure.
Finite-set/full generation stages byte-exact proof sources under the private
build directory, then uses the dependency-graph scheduler with `--jobs`.
Put that build directory on native Linux storage in WSL. Source changes during
verification reject publication, and removed staged sources are pruned.
Retain all three finite-set entries and the unchanged shared ABI. Closed
computational fixtures should use concrete word literals and top-level packet
definitions: symbolic local records made refusal normalization take 152 seconds
and produce enormous diagnostics. Keep shape/reduction lemmas separate; the
final wrapper remains zero-fuel. The warmed complete closure checks in 3.80s;
byte-for-byte regeneration/provenance validation takes 21.91s on this host.

Array-only producer edits use `build_arena_pilot.py --array-only` with a private
warm output/cache. Its independent ABI needs only the array interface,
implementation and tests; retain the exact existing producer hashes and their
provenance, including finite sets. Switching scopes records the preceding
complete metadata as the retention parent; repeated generation of the same
scope keeps that parent stable. Never claim a restricted array signature as
full row coverage, or loosen sort/link/option guards to match a fixture.

After merging producer streams, compare every verified parent receipt against
current source/output bytes before choosing regeneration scope. A parent whose
only mismatches belong to the selected theory can be the retention base for the
existing scoped builder; its unselected hashes must all match exactly. Do not
hand-edit hashes or retain any unselected mismatch. For the `a6b3653ea` merge,
the incoming receipt differed only in four selected Array files: choosing it
would avoid cold verification of unrelated BV certificates. The completed full
generation cost 1,857s; do not repeat that route merely because the other
parent's unselected sequence inputs differ.

When adopting an incoming producer receipt, derive its complete identity set
from that parent's metadata. Authenticate added dependencies as well as changed
and retained paths; the preceding receipt's file count is not an invariant.

Array generation now uses the same byte-exact native Linux source mirror,
complete dependency closure and `--jobs` scheduler as finite sets. Split closed
positive, link, shape, policy and nested refusal goals instead of grouping large
normalization conjunctions. A-3 adds exactly two Bool/Int coordinates; preserve
both domain/index links, the actual last store value and the private-store,
expansion and sorting guards. A-4 parameterizes the semantic index carrier:
one/two-coordinate indexed scalar rules also accept opaque native kind 3.
Distinct AST IDs never prove opaque values unequal; require a known-distinct
literal coordinate or retain the equality ITE. Three-dimensional scalar rules
still decline. A-4 leaves Boolean-map `single` guards Bool/Int-only;
A-5 separately broadens the one-coordinate Boolean/as-array signatures below.
Store order is declaration-ID structural order, not numeric
literal order: create fixture numerals in an explicit order and preserve the
same input in frozen-binary before/after comparisons.

For closed refusal controls, name packets at top level and split each policy
into its own lemma. A local record alias made one Array control fail after
61.205s; four closed lemmas pass in 0.056-3.631s at unchanged limits.
Capture `CalledProcessError.stdout` and `.stderr` in private build wrappers;
a traceback alone hides the actual verifier failure. Preserve failed receipts.

A-5 reuses the already generic equality-carrier proofs for unary as-array
reads and one-coordinate Boolean maps/union/difference/subset over native
opaque kind 3. Keep the Bool/Int-only store-equality guard and multidimensional
Boolean refusal. Its ten signatures cover eight real rows: 567 and 569 each
have two operand orders, not two extra rows. Count no new matrix marks/ACCEPTs.
Array equality fixtures now try the Array producer first, then Basic on refusal,
matching production. Older harnesses used different routes: freeze unchanged
classifiers under the corrected route too; never count a routing repair as gains.

Freeze engine-specific normal forms: legacy subset lowers through an empty
difference, while arena uses an intersection equality. A prior public mismatch
is a real normalization gain, not an unchanged DAG. Compare all legacy raw
artifacts, and separately retain already-passing public artifacts.
Run generator regressions after generation, not concurrently: they consume
the current provenance and correctly reject pending unselected source edits.

A-6 broadens Boolean maps/union/difference/subset to the existing one/two-
coordinate `indexed` predicate, superseding A-5's multidimensional Boolean
refusal. Reuse unchanged generic pointwise proofs and the native adapter;
keep all same-array/domain/operator guards, three-coordinate fallback,
Bool/Int store equality and unary as-array restrictions. Its ten frozen
declines cover seven existing rows, including two nested operand orders and
one additional mixed-index signature, not ten new rows or replay ACCEPTs.
The native suite exercises opaque/opaque, opaque/Bool and Int/opaque tuples
in both proof modes. Root newly constructed sorts before further AST
allocation; do not put multiple allocating sort constructors in a range's
initializer list. Authenticate unchanged production proofs without rebuilding
the compiled checker for a producer-only change.

For a metadata/history-only merge, first establish that every published proof,
native, runtime and harness input is unchanged, including proof-root definitions.
Then validate the existing successful stamp's complete source/checked digests,
tools and resource identity directly; do not restage all sources or rediscover
an unchanged closure. The 406-source empty-cone check takes 8.662s versus
34.507s with staging/discovery. Changed sources, roots or tool identities still
require the normal complete-closure path; never relabel retained verification
as a fresh proof run.

Byte preflight accepts raw bytes already equal to staged bytes, including
deliberately retained CRLF files. Only otherwise compare a CRLF-to-LF view
before normalizing a new input. Do not blanket-normalize retained attestations.
Run this preflight before expensive verification and extraction, not only at
publication: post-proof newline conversion invalidates the source receipt.
Include newly attested unchanged native headers, not only edited files.
Pin newly attested canonical-LF headers in `.gitattributes` before the first
build. A late newline-only touch of `dl_decl_plugin.h` invalidates hundreds of
Ninja dependents; do not hide that cost or repeat the normalization each round.

After a native-only integration, unchanged source/harness identities permit
reuse of the successful proof cache and compiled replay library. Rebuild only
affected native targets, freshly extract the selected DAGs, compare every raw
artifact byte, then reexecute the exact authenticated library and controls.
Do not claim new proof/extraction/compilation work for retained evidence.
If tracked public fixtures appear missing, check this worktree's sparse
patterns before inventing a runner; materialize their directory and select
only affected cases with `arena_rewriter_unit_tests/run.py --case`.

A-2 extends that private Array ABI with unary read/map/as-array, literal store
ordering, one intervening shadowed store and binary Boolean map/set laws.
These remain partial Bool/Int-index signatures. Preserve `sort_store` and the
arena's structural comparison order, not an assumed numeric ordering of Bool
literals. Shadowed-store elimination does not require `sort_store`. Reflect
Boolean map operators from checked basic declarations, never names, and retain
fallback for OR/n-ary normalization and other unsupported signatures. Separate
packet-shape obligations from pointwise Boolean reasoning; the wrapper uses
zero unfolding fuel. Native tests must construct well-typed map declarations:
the associative basic AND declaration is binary, not a three-argument function.

Datatype-only producer edits use `build_arena_pilot.py --datatype-only` under
the same retained-provenance rules. Verify the private interface,
implementation and tests as a complete dependency closure. Constructor field
lists are unbounded by a fixed transport packet: reflect checked declaration
signatures and selected-field links, and enforce native resource limits in
field loops. Wrong-constructor accessors and unsafe multi-constructor update
projections must retain fallback rather than inventing a selector value.

Finite-field-only producer edits use `build_arena_pilot.py --finite-field-only`.
Its private checker/test closure is two sources; retain all other producers and
their exact provenance. FF-1 exhaustively checks primes 2/3/5/7 with at most three
field atoms, sixteen packet nodes and depth eight. These are partial signatures,
not arbitrary-prime certification. Keep source/target sort and operator links,
canonical residues, topological/depth guards and unsupported fallback intact.
Enumerating every valuation is the certificate; do not replace it with samples
or a fresh satisfiability check, or count this producer evidence as Pulse ACCEPT.

PB-only producer work uses `build_arena_pilot.py --pb-only` with its independent
two-source closure and private warm cache. Retain the shared ABI and every other
producer hash. The current kernel exhaustively enumerates three Boolean atoms,
32 shared nodes, depth 12, eight weighted terms and scaled magnitudes up to 128;
these are partial signatures, not native proof-DAG ACCEPTs. Separate structural
machine/signed-sum correspondence from Boolean-cube introduction and use a
zero-fuel final wrapper: automatic expansion previously made the final universal
goal overflow, while the split implementation verifies in about 19 seconds.
Custard C rejects runtime partial applications; use fully applied valuation
calls, keeping higher-order Boolean-cube helpers ghost-only. Run
`arena_certified_pb`, `arena_theory_plugins` and `arena_certified_expansion`,
plus selected report fixtures, not a full Pulse campaign for producer-only work.

FP-only producer work uses `build_arena_pilot.py --floating-point-only`.
It verifies the complete eight-source implementation/test closure, including
`FloatingPoint.Value.fst` and both private FP producer modules, in a byte-exact
native Linux mirror with bounded `--jobs`. Keep the private fixed-word ABIs,
shared ABI and retained producer
hashes distinct. FP-1 covers twelve partial structural/special-value signatures,
not new replay ACCEPTs or finite arithmetic/conversions. Native candidates need
checked plugin declarations and endpoint links; unsupported cases must roll
back and retain fallback. Test `arena_certified_fp`, `arena_fpa_rewriter`,
`arena_theory_plugins`, `arena_certified_expansion`, `arena_rewriter` and the
selected direct/public report fixtures. Separate packet-shape facts from IEEE
semantics, prune irrelevant definitions with `using_facts_from`, and compose
the proof at zero fuel; do not combine every guard into one postcondition.

FP-2's separate `Z3.Arena.FloatingPoint.Arithmetic` producer adds special-value
add/sub/mul/div/FMA/sqrt/round/rem, symbolic subtraction and NaN FMA propagation
at rows 1000-1007, 1019 and 1022. It leaves FP-1's ABI/generated bytes intact.
Finite rounding stays unconstrained; all uncovered signatures retain fallback.
The adapter may propose an existing NaN operand when the ordinary FMA candidate
reducer declines, but the authenticated packet must still pass the real kernel.
Separate compact special-code bridges, primitive-value semantics, operand links
and final composition rather than importing the full replay syntax/checker.

Force `engine=arena` for public-path preservation: some retained FP fixtures
explicitly select `legacy`, even when the new producer supports that formula.
Compare actual DAG/artifact hashes against prior checked evidence and replay
only changed public DAGs, retaining unchanged production stamps and historical
measurements. A matching result or an unchanged default-engine DAG alone does
not establish that a different public-path DAG was checked.

FP arithmetic acceptance uses the independent
`FloatingPoint.ArithmeticDispatch`, not a change to FP-1 producer provenance.
Native tags 922-929 authenticate arithmetic declarations, rounding/operand/result
sorts, arities and parameters. Its special-value semantics leaves finite
rounding unconstrained, shares addition's primitive for subtraction, and proves
NaN FMA propagation. Do not infer finite-arithmetic coverage from the special
native fixtures at 1000-1007. Preserve the 256-node/closed-sort guards and all
124 FP controls within the existing 24000-series namespace. Use the same
`--acceptance-family floating-point` path and complete implementation closure.
Hide irrelevant primitive case splits during shape/composition proofs; the
small arithmetic lemmas verify below 0.25s without changing fuel or limits.

The imported `arithmetic-power` preservation family has its own fixture/control
library. Its 25000-series IDs overlap the global native-binder controls: keep
them family-scoped, not registered in `CONTROLS` or substituted for binder
controls. Preserve all 96 binder controls. Run different scoped libraries
sequentially against one cache, reusing an unchanged successful production
stamp rather than repeating the full gate for each control family.

The checked Boolean fallback reuses that kernel's Boolean fragment: at most
three opaque Boolean atoms, 32 shared packet nodes and depth 12. Native Basic
rules propose candidates; exhaustive source/target equivalence is the
certificate. Keep exact declaration/arity/sort checks, structural no-op
rejection and refusal/exception rollback. Forward effective public Boolean
options to both ordinary and certified candidate reducers. Such caller-only
C++ changes need their native cone and real certified fixtures, not regeneration
when all attested kernel/provenance bytes are unchanged. Restricted Boolean
signatures earn partial producer marks, never new replay ACCEPTs.

Binary Boolean `distinct` uses the existing Boolean encoder for its operands,
not independent opaque equality atoms. Keep matching sorts and the shared
three-atom,32-node,depth12 limits. Check native results exactly; when public
options expand Boolean ITEs, compare that public path semantically while
retaining the exact direct-producer assertion. Caller-only C++ changes with
unchanged replay harness and complete proof identities need no fresh replay.

The non-Boolean Choice kernel has a separate Boolean guard encoder. Encode
binary Boolean `distinct` there as XOR of the existing operands, not an
independent opaque guard; otherwise p/q/r plus `distinct(p,q)` falsely needs
four atoms. Keep matching Boolean operand sorts, exact arity, parameter,
three-atom,32-node,depth12, four-leaf and64-visit bounds. Preserve the inner
choice single-use/privacy checks. Validate direct exact root rewrites and the
public path. Ternary Boolean `distinct` is false by pigeonhole, but recursively
encode all three operands before emitting false: never bypass atom, packet-node,
depth, cancellation, sort or parameter checks because the result is constant.
Four-argument Boolean and non-Boolean distinct guards, except the binary
uninterpreted-sort case below, remain opaque, not generalized pigeonhole cases;
include their over-budget refusal controls. Keep the existing
binary signatures and all six exact artifacts per retained native fixture.
These caller-only gains do not change matrix producer ticks or replay ACCEPTs.

Choice guard equality over matching uninterpreted sorts shares independent
symmetric relation atoms keyed by canonical endpoint IDs, using one atom
counter with opaque Boolean guards. Do not assign each table a separate
three-atom allowance, infer disequality from distinct IDs, or expand equality
over an ITE. Other carrier equalities remain opaque in this separate encoder.
Retain atom/depth/packet-node bounds and inner-choice single-use/privacy checks;
include different relation pairs, unsupported sorts and a shared ITE beneath
a UF in refusal controls. The direct exact and public semantic paths both
need coverage; authenticate unchanged proofs instead of replaying them.

Binary `distinct` over matching uninterpreted sorts negates that same symmetric
equality atom; do not allocate another atom for reversed operands or the other
polarity. This follows equality's complement, not disequality from AST IDs.
Keep other carriers and higher arities opaque, the shared three-atom allowance,
32-node/depth12 limits and inner-choice privacy. Include independent pairs,
extra Boolean atoms, packet/depth overflow, unsupported carriers and a shared
choice beneath a UF as refusals. Preserve all earlier equality guard artifacts.

Choice guard relations also admit matching array sorts to that same symmetric
equality/complement map. Do not infer array disequality from AST IDs, inspect
stores/selects, distribute equality over ITEs, or add another atom allowance.
Uninterpreted and array relations share the Boolean three-atom budget. Retain
old Int refusals and test mixed-carrier/independent pairs, higher-arity array
distinct, Boolean/packet/depth overflow and a shared ITE beneath an array-valued
UF. Top-level Boolean equality support does not cover this separate encoder.
Validate exact direct and semantic public paths plus session privacy; authenticate
unchanged proof/kernel/harness identities instead of rerunning F*/Pulse.

Choice guard relations also admit matching datatype sorts through that same
opaque relation map. Do not inspect constructors/selectors or assume injectivity
or disjointness; preserve the existing uninterpreted and array paths. Keep one
shared Boolean/relation atom budget across carriers. Include both U/datatype
and array/datatype over-budget refusals, higher-arity datatype distinct, packet/
depth overflow and a shared ITE beneath a datatype-valued UF. Validate the
direct exact/public semantic paths and session privacy; no F* rebuild/replay
is needed when proof, producer and harness identities authenticate unchanged.

Choice guard relations also admit matching `FiniteSet` sorts as opaque
symmetric equality/complement atoms. Preserve uninterpreted, array and datatype
relations and their shared Boolean/atom budget. Do not inspect membership,
cardinality or set operators, or infer disequality from AST IDs. Test all three
mixed-carrier over-budget cases, independent pairs, extra Boolean atoms,
depth/packet overflow, higher-arity distinct and a shared ITE beneath a
finite-set-valued UF. Validate Basic's direct/public paths and session privacy;
keep the finite-set producer/adapter unchanged. Authenticate unchanged proof,
producer and harness bytes instead of rebuilding F*/Pulse.

Choice guard relations also admit matching `RoundingMode` sorts as opaque
symmetric equality/complement atoms. Preserve all earlier carriers and the
shared three-atom allowance; do not evaluate rounding modes or FP arithmetic.
Cover mixed budgets with uninterpreted, array, datatype and finite-set atoms,
independent pairs, extra Boolean atoms, depth/packet bounds, ternary distinct
and shared-ITE privacy. Keep the existing FP producer/adapter unchanged.

Choice guard relations also admit matching floating-point sorts as opaque
SMT equality/complement atoms. This does not evaluate floating-point values:
SMT `=` is not `fp.eq`, and NaN/signed-zero distinctions must remain intact.
Keep one shared Boolean/relation atom budget across all carriers and widths.
Cover separate `fp.eq` and SMT-equality atoms, mixed FP32/FP64 pairs, earlier
carrier budgets, depth/packet/arity limits and shared-ITE privacy. Validate
Basic's direct/public paths and session privacy; authenticate unchanged
proof/kernel/harness identities instead of running unrelated FP proofs.

Within Choice's existing opaque-carrier allowlist, identical SMT equality
operands encode true before allocating a relation atom; binary DISTINCT
complements that constant. Do not move this shortcut before the carrier,
sort or declaration guards, add carriers, infer disequality from distinct IDs,
or apply it to fp.eq (NaN is not IEEE-reflexive). Test paired reflexive guards,
cross-carrier constants, four-atom/independent/mixed pairs, depth/packet/arity
bounds, unsupported Int and shared-ITE-under-UF privacy. Preserve all earlier
relation signatures and authenticate unchanged proof/producer/harness bytes.

Choice guard relations admit matching finite-field sorts as opaque symmetric
SMT equality/complement atoms, including the existing reflexive shortcut.
This is Basic relation handling, not field arithmetic: do not inspect moduli,
numerals or field operators, add algebraic assumptions, or change primitive
models. Preserve every earlier carrier and one shared three-atom allowance.
Cover mixed budgets across carriers and two moduli, independent pairs,
depth/packet/arity bounds and shared-ITE privacy. Keep unsupported Int and
fp.eq refusals. Validate Basic's direct/public paths and session privacy;
authenticate unchanged proof/producer/harness bytes without F*/Pulse replay.

For the opposite-common-leaf else-ITE rule,
`ite(c,a,ite(p,b,a)) -> ite(or(c,not(p)),a,b)`, propose the candidate only
under ite_extra_rules, elim_ite and !elim_and. Require the inner else-ITE
to be private/single-use and not another root. The existing Choice packet
must validate it with unchanged32-node/depth12/three-atom bounds; do not
add a new primitive axiom or bypass rollback. Cover direct exact/public
semantic paths, parameter gates, extra atoms, depth/packet bounds, opaque
relations, unrelated leaves, shared inner choices and an inner root.
Authenticate unchanged proof/producer/harness identities, not fresh F*/Pulse.

Complementary-condition Choice pruning handles
`ite(c,ite(not(c),a,b),d) -> ite(c,b,d)` and the mirrored else-ITE case.
Match the exact complemented condition, require a private single-use inner ITE
that is not another root, and retain ite_extra_rules/elim_ite/!elim_and gates.
The existing bounded Choice packet must certify the candidate; preserve all
atom/depth/node/leaf/visited limits and refusal rollback. Test both positions
with atomic/AND/OR/XOR guards, plus unrelated guards, shared inner choices,
retained inner roots, option gates and packet/depth/atom overflow. Authenticate
unchanged proof/kernel/harness bytes rather than running unrelated proofs.
Use Basic direct/public tests and the affected arena integration; when the
retained tactic-switch merge first enters a native build, include
`tactic_unused_params`. Authenticate unchanged proof/harness identities without
fresh F*/Pulse verification or replay for this caller-only extension.

Sibling Choice factoring handles
`ite(c,ite(p,a,b),ite(p,a,d)) -> ite(p,a,ite(c,b,d))` and the common-else mirror.
Require identical inner guards, one exact shared value and two private
single-use inner ITEs, neither retained as another root. Keep the existing
ite_extra_rules/elim_ite/!elim_and gates and bounded Choice certification.
Construct the residual ITE before the outer ITE to keep arena allocation order
explicit. Cover both common-value positions, mismatched guards/values,
privacy/root checks for each inner ITE, option gates and packet/depth/atom
overflow. A sharing control must keep the actual factoring shape; observing
one inner ITE in the outer guard tests privacy without losing that shape.
Use Basic exact direct/public semantic tests and arena session privacy.
Authenticate unchanged proof/producer/harness bytes, not fresh F*/Pulse replay.

Sibling Choice factoring also permits an else-ITE guard that is exactly NOT
of the then-ITE guard. Swap the inspected else branches before checking the
common value; do not infer general Boolean equivalence or relax either inner
ITE's privacy/root guard. For example,
`ite(c,ite(p,a,b),ite(not(p),d,a)) -> ite(p,a,ite(c,b,d))`.
Keep the common-else mirror and same-guard route, option gates, packet limits
and rollback. Test atomic/negated/AND/EQ guards and both common-value positions,
each inner ITE's sharing/root protection, unmatched guards/values and bounds.
Reuse one parameterized test helper for both guard orientations; direct
targets stay exact and public comparisons semantic.

Recognize exact complementary sibling guards in both directions: the NOT may
be on either inner ITE. Keep the then-side guard as the candidate's outer guard
and swap the inspected else branches in both cases. Extend the shared test
helper with explicit same/else-NOT/then-NOT orientations; preserve all earlier
targets, privacy/root controls, option gates and packet limits.

Cross-position common values in sibling Choices can use Boolean guard equality:
`ite(c,ite(p,a,b),ite(p,d,a)) -> ite((= c p),a,ite(c,b,d))`, with the common-else
mirror. Apply the same exact same/complementary guard normalization and require
both inner ITEs private and non-root. The existing Choice packet independently
certifies the result; do not extend Boolean equivalence or raise its limits.
Include cross-position mode in the shared direct/public and refusal tests.
The extra equality can exceed32 packet nodes: nested equality guards and
complemented conjunctions must retain their bounded refusal behavior.
Equality-sorting tests must choose the unsorted input by declaration ID;
allocation history can invalidate an assumed x-before-y ordering.

Aligned shared values can also factor independent sibling guards:
`ite(c,ite(p,a,b),ite(q,a,d)) -> ite(ite(c,p,q),a,ite(c,b,d))`,
with the common-else mirror. Keep the existing same/complementary fast paths
and both inner ITE privacy/root guards. Construct the Boolean guard, residual
ITE and outer ITE in separate statements; the unchanged bounded Choice packet
must certify every proposal. Unrelated guards alone are no longer a refusal
when an aligned value is shared; unmatched values, option gates, extra atoms,
depth/packet overflow and either shared/rooted inner ITE remain guarded.
Test both positions and positive/negated independent guard pairs with proofs
on/off. Caller-only changes authenticate unchanged source/mirror/checked
identities and harness bytes instead of rerunning F*/Pulse.

For cross-position shared values under independent sibling guards, propose
`ite(c,ite(p,a,b),ite(q,d,a)) -> ite(ite(c,p,not(q)),a,ite(c,b,d))`
and its common-else mirror. Normalize the negated else guard with
rewrite_builder::negate, preserving exact NOT cancellation and allocation order.
Keep both private/non-root checks and the unchanged bounded Choice checker.
Extend the independent-guard test helper with crossed mode; cover atomic/negated
guard pairs, both shared positions, option gates, budgets and each inner root.
Retain the aligned independent-guard path and all earlier native artifacts.

Branch-context Choice specialization can simplify a private inner ITE guard
that is binary AND/OR/Boolean-EQ with an operand exactly equal to the outer
condition. Substitute true only in the outer then branch and false only in its
else branch. For example,
`ite(c,ite(and(c,p),a,b),d) -> ite(c,ite(p,a,b),d)`.
Select the inner branch directly for constant AND/OR results; false-context
equality uses rewrite_builder::negate for exact NOT cancellation. Preserve the
inner ITE's single-use/privacy/non-root checks, option gates, rollback and
unchanged Choice packet limits. No arbitrary Boolean-equivalence inference,
recursive cofactoring or shared-node mutation is needed. Cover both outer
branches and guard operand orders, unrelated/unsupported guards, atom/depth/
packet overflow, sharing and retained roots with proofs on/off. Retain all
aligned/crossed sibling factoring artifacts. Authenticate unchanged proof and
replay identities instead of a fresh F*/Pulse replay for this caller-only change.

The same branch-context helper also recognizes an operand exactly NOT of the
outer condition. Invert only that literal's branch truth before specializing
AND/OR/Boolean-EQ; retain the positive-operand path and every privacy/root gate.
For example, `ite(c,ite(and(not(c),p),a,b),d) -> ite(c,b,d)`.
Test both operand orders and branches, reversed Boolean equality and cancellation
when the other operand is NOT, plus both orientations of the existing refusal
controls. Do not infer semantic equivalence, recurse through arbitrary guards
or change the independently checked Choice packet or its bounds.

Branch-context specialization also supports binary XOR with either exact outer
literal polarity. XOR negates the other operand only when the selected literal
is true; use rewrite_builder::negate so an existing NOT cancels exactly.
Test both operand orders, literal polarities and outer branches, plus negated
other operands. Earlier unsupported-XOR controls intentionally become positives;
keep unrelated-XOR refusals. Preserve the same
private/non-root checks, option gates, packet limits and all AND/OR/EQ artifacts.

Binary implication uses the same helper but must retain operand order.
Substituting false in the antecedent or true in the consequent selects the
inner then value directly. A true antecedent leaves the consequent; a false
consequent negates the antecedent with rewrite_builder::negate for exact NOT
cancellation. Invert the substituted truth only for an exact NOT of the outer
condition. Preserve both outer branches, all AND/OR/EQ/XOR paths, private/root
guards, gates and the unchanged bounded Choice packet. Freeze ten genuine
declines before editing; cover both ordered positions, literal polarities,
negated other operands, atom/depth/packet refusals and sharing/retained roots.
Earlier unsupported-implication controls become positives; unrelated selectors
and implications remain refusals. Reuse unchanged proof/cache identities;
this caller-only proposal extension requires no F*/Pulse replay.

Binary Boolean distinct uses the same branch-context truth rule as XOR:
negate the other operand exactly when the selected literal is true.
Keep the binary-arity gate, both operand orders and literal polarities, exact
NOT cancellation, private/non-root checks and the unchanged bounded Choice
packet. Cover both outer branches, option gates, unrelated guards, atom/depth/
packet overflow and sharing/retained roots with proofs on/off. Retain all
AND/OR/EQ/XOR/implication paths; do not extend other-sort or n-ary distinct.
Caller-only changes reuse authenticated proof/cache identities without F*/Pulse.

For a Boolean ITE guard whose selector is exactly the outer condition or its
exact NOT, choose the guard's then/else Boolean arm using the outer branch
truth (inverted only for a negated selector). Keep the chosen arm unchanged:
`ite(c,ite(ite(c,p,q),a,b),d) -> ite(c,ite(p,a,b),d)`.
Do not recursively cofactor arbitrary selectors. Preserve all binary guard
paths, private/non-root checks, option gates and the independent Choice packet
bounds. Freeze ten genuine declines covering both outer branches, selector
polarities, negated arms and exchanged arms. Keep unrelated selectors and
unsupported four-or-more-argument AND guards as refusals; cover atom/depth/node budgets,
sharing and retained roots with proofs on/off. Authenticate unchanged proof
identities instead of replaying F*/Pulse for this caller-only change.

For a three-argument AND inner guard, match the exact outer condition or its
exact NOT in any operand. A false selected literal chooses the inner else
value; a true literal leaves a binary AND of the two remaining operands in
their original order. Do not mutate the shared guard or recursively cofactor.
Keep binary and Boolean-ITE paths, option gates, single-use/non-root checks,
rollback and the independent Choice packet bounds. Cover every operand
position, both literal polarities and outer branches with proofs on/off,
plus atom/depth/node limits, unrelated guards, four-argument guards,
sharing and retained roots. Freeze genuine declines before editing and
authenticate unchanged proof/cache identities without a fresh F*/Pulse replay.

The three-argument guard helper also supports OR by duality: a true matched
literal selects the inner then value; a false literal leaves a binary OR of
the other two operands in their original order. Keep AND behavior unchanged,
including false-literal selection of its inner else value. Retain all binary
and Boolean-ITE paths, gates, privacy/root checks and independent Choice bounds.
Freeze ten declines spanning matched positions/polarities/outer branches;
cover negative-middle cases, sharing, roots, atom/depth/node limits and
four-argument OR refusals with proofs on/off. Use public mk_app for exact
n-ary refusal fixtures. Reuse authenticated unchanged proof/cache identities.

For a Boolean-ITE guard with an unrelated selector and exactly one value arm
equal to the outer condition or its exact NOT, substitute that arm's branch
truth. A true then arm gives OR(selector,other); a false then arm gives
AND(NOT(selector),other). A true else arm gives OR(NOT(selector),other);
a false else arm gives AND(selector,other). Keep the other arm unchanged and
negate the selector only through the builder's exact NOT cancellation.
Retain the selector-specialization path and all existing gates/packet bounds.
Do not recursively cofactor or infer Boolean equivalence between value arms.
When both value arms are opposite exact outer-condition literals, substitute
both branch truths: the guard becomes selector if its then arm is true,
NOT(selector) otherwise. Preserve compound selectors, exact NOT cancellation,
selector-first and one-value-arm paths. Test both arm orders, selector polarities
and outer branches, plus atom/depth/node, sharing and retained-root refusals.
Freeze ten declines, then cover both arm positions, literal polarities, outer
branches and negated other arms with direct/public checks and proofs on/off.
Keep unrelated guards, two-matching-arm guards, atom/depth/node limits,
sharing and retained-root refusals. Authenticate unchanged proof/cache
identities rather than rerunning F*/Pulse for this caller-only change.

Negated binary AND/OR guards use exactly one NOT around a binary operator.
Match the exact outer condition or its exact NOT in either operand.
Negated AND with a false matched literal selects the inner then value;
negated OR with a true literal selects the inner else value. Otherwise use
NOT(other), through the builder's exact NOT cancellation, as the residual guard.
Keep all prior guard paths, option gates, single-use/non-root checks and
independent Choice-packet bounds. Do not recursively push negations or admit
four-or-more-operand guards through this path. Freeze ten genuine declines and
cover both operand orders/polarities/outer branches, NOT cancellation,
atom/depth/node limits, unrelated/unsupported guards and sharing/retained roots
with proofs on/off. Authenticate unchanged proof/cache identities without
F*/Pulse replay for this caller-only change.

The same single-NOT path handles binary Boolean equality, XOR, implication and
distinct. After substituting the matched literal's branch truth, negated
equality leaves NOT(other) when true, other when false; negated XOR/distinct
does the reverse. Negated implication selects the inner else arm for a false
antecedent or true consequent. Otherwise its residual is NOT(other) for a
matched antecedent, other for a matched consequent. Preserve implication
order, exact-NOT polarity/cancellation and the earlier AND/OR behavior.
Keep negated ITEs without a matching selector or supported value-arm pattern,
four-or-more-operand and unrelated guards refused,
along with gates, atom/depth/node limits and sharing/retained-root guards.
Freeze ten declines before
edits; test both branches/orders/polarities with direct/public proofs on/off.
Keep the checker unchanged and authenticate its cache instead of replaying it.

For exactly one NOT around a Boolean-ITE guard, first specialize when its
selector is the exact outer condition or its exact NOT. Substitute the outer
branch truth, select the corresponding Boolean arm and negate that arm through
the builder's exact NOT cancellation. Preserve compound selected arms without
recursive negation pushing. Otherwise use the separate value-arm paths below.
Keep unrelated guards, packet bounds,
sharing, retained roots and option-gate refusals. Freeze ten genuine declines;
test both selector polarities, arm orders, NOT cancellation and outer branches,
plus compound arms and refusals, with direct/public checks and proofs on/off.
Authenticate the unchanged checker/cache instead of rerunning F*/Pulse.

For one NOT around ternary AND/OR, match an exact outer-condition literal
in any operand position. A false AND literal selects the inner then arm;
a true OR literal selects its else arm. Otherwise keep NOT around the binary
remainder, preserving operand order instead of recursively pushing negations.
Cover both operators, all three positions, literal polarities and outer branches.
Retain four-argument/unrelated refusals, option gates, atom/depth/node limits,
single-use/privacy/retained-root guards and the independent Choice packet.
Construct allocating AST arguments separately. When moving a literal between
test operands, preserve the other operands' order for exact native comparisons.
Freeze ten declines, preserve all prior signatures/artifacts, run only the
affected native suites and authenticate the unchanged proof/cache identities.

For one NOT around a Boolean ITE with an unmatched selector and exactly
one value arm equal to the outer condition or its exact NOT, substitute its branch
truth using the non-negated value-arm rules, then negate the resulting binary
AND/OR without pushing the negation. A true then arm gives OR(selector,other);
a false then arm gives AND(NOT(selector),other). A true else arm gives
OR(NOT(selector),other); a false else arm gives AND(selector,other).
Preserve the other arm, exact selector-NOT cancellation and selector-first
specialization. Unrelated guards remain refused; identical literal arms use the
separate constant-selection path below.
Freeze ten declines and test both arm positions, literal polarities, negative
selectors/other arms and both outer branches with direct/public proofs on/off.
Retain gate, atom/depth/node, sharing and retained-root controls. Authenticate
the unchanged checker/cache instead of running unrelated F*/Pulse checks.

When both value arms of that negated Boolean ITE are exact outer-condition
literals with opposite polarities, substitute both branch truths. The positive
ITE becomes selector when its then arm is true, NOT(selector) otherwise;
apply the enclosing NOT with exact cancellation. Preserve compound selectors,
selector-first and one-value-arm paths; do not infer Boolean equivalence.
Identical literal arms use the separate constant-selection path. Freeze ten genuine declines and
cover both arm orders, selector polarities, compound selectors and outer branches
with direct/public proofs on/off. Retain option, atom/depth/node, sharing and
retained-root refusals. Preserve prior signature artifacts and authenticate the
unchanged proof/cache identities without unnecessary replay.

For a Boolean ITE whose two value arms are the same exact outer-condition
literal, substitute the outer branch truth and select the inner then/else value.
Allow one enclosing NOT by reversing that selection. Require an exact literal
match, not arbitrary Boolean equivalence; preserve selector-first, single-arm
and opposite-arm paths. Freeze ten genuine declines. Test both literal
polarities, optional NOT, compound selectors and outer branches with proofs
on/off. Even when the selector becomes irrelevant, retain original packet
atom/depth/node bounds, option gates, sharing and retained-root refusals.
Authenticate unchanged proof/cache identities rather than replaying F*/Pulse.

Numeric helper cloning must protect every identifier/receipt key containing
sha256, not just hash literals or the standalone function name. Archive failed
setup receipts before retrying; never publish renamed checksum metadata.

Opaque equality in the top-level Boolean fallback uses `ast_manager::is_uninterp`,
which covers both null-family and parsed user-sort identities. Share symmetric relation
atoms and Boolean guards within the same three-atom budget; different opaque
AST IDs do not imply disequality. Preserve the existing Int literal checks and
other-carrier refusals. Before distributing equality over an opaque ITE, require
`can_flatten` for each inspected choice: dismantling a shared choice can hide
its defining equation from query-local solve-eqs. Include `arena_rewriter`'s
`session_ite_privacy` regression, not only direct producer fixtures.
Native TSV options are whitespace-separated (`fixture_exact:true sort_eq:true`),
not comma-separated. Freeze and rerun the corrected baseline options too.

Array-valued Basic equality uses the same independent symmetric relation atoms,
not array disequality inferred from distinct AST IDs. Retain the Array producer's
first refusal opportunity and the Basic fallback's shared-choice `can_flatten`,
sort, option, node/depth and atom-budget guards. Exercise shared array definitions
through `session_ite_privacy`, not just direct Basic fixtures. Stage and compare
new native test bytes before the final build to avoid a CRLF-only relink/retest.

Datatype-valued Basic equality uses that same opaque relation-atom certificate;
do not infer constructor disequality or unequal values from different AST IDs.
Extend the shared-choice privacy guard and `session_ite_privacy` carrier tests
when admitting datatypes. Its direct native fixture route is Basic in both
baseline and final runs; keep the adapter unchanged and preserve opaque/array
controls. This caller-only change does not require regeneration or fresh F*
verification when the complete proof/checked and producer identities are exact.

Finite-set equality inside Basic Boolean certificates uses independent symmetric
relation atoms, not element membership or disequality inferred from distinct IDs.
Keep the native adapter's direct finite-set producer route unchanged. Freeze
exact same-route declines and expected forms: canonical-form mismatches are not
counted gains. Exercise Int/Bool/nested carriers, bounded refusals and shared-ITE
privacy. Caller-only carrier admission needs native validation and authentication
of unchanged proof/producer identities, not F* regeneration or fresh replay.

Native finite-domain equality uses the same opaque relation-atom certificate,
not cardinality or disequality inferred from AST IDs. Match its admission in
the shared-ITE privacy guard. `native_theories.h` constructs authentic
`DL_FINITE_SORT` witnesses through the existing `fixture_native` hook because
the sort has no registered SMT-LIB constructor; never substitute an opaque
lookalike. Freeze an unchanged-producer baseline after witness-only exposure,
then require exact same-route declines becoming PASS. Fixture plumbing is not
a gain. A fixture-header change requires fresh scoped replay provenance;
authenticate unchanged production proofs rather than reverifying them.
The `typed-value` replay family needs exactly ArenaReplay, ArenaContextReplay,
ArenaModelValueTests, ArenaValueTests and generated ArenaCases as fixture roots.
Retain the model-value dependency before its client, but do not select the
unrelated83-module fixture campaign. Its82 compiled controls stay unchanged.

Native `DL_RULE_SORT` equality also uses only opaque symmetric relation atoms.
Authenticate the carrier with `dl_decl_util::is_rule_sort` and retain the same
shared-ITE privacy guard. The native fixture constructs the actual Rule sort;
replay exports its opaque `BaseSort` identity, not rule-language semantics.
Do not infer rule meanings, cardinality or disequality from that transport.

For native `DL_RELATION_SORT`, authenticate the Datalog family and sort kind
in both equality admission and shared-ITE privacy. Construct real relation
sorts with sort-valued column parameters; the fixture uses two Bool columns.
Keep zero-, one- and two-column privacy/refusal coverage. Export only opaque
`BaseSort` identity, not relation-algebra semantics or cardinality assumptions.
Do not edit the widely included Datalog header just to add a convenience test.

Scalar ITE certificates use `--basic-only`: prove equality of selected leaf IDs,
then apply the interpretation for an arbitrary scalar carrier. Do not introduce
scalar equality computation or constrain opaque leaves to integer meanings.
Keep three Boolean atoms, four leaves,32 nodes/program,64 collected value nodes,
depth12, matching native sorts, effective options and refusal rollback.
Ten signatures across rows34-40 are not ten full-schema ticks or new ACCEPTs.

Inverse/hyperbolic acceptance belongs in the replay semantic dispatcher, not
the rewrite engines or certified-producer metadata. Authenticate native builtin
tags1206-1214 with family, arity, Real sorts and empty parameters; never infer
semantics from names. Use the existing complex-exponential/principal-order
models and proved inverse/hyperbolic theorems, with separate caller-selected
outside-domain interpretations for asin/acos/acosh/atanh. Preserve every domain
guard; the initial composition signatures use explicit unit/open-unit/acosh
literals, not unrestricted symbolic domain assumptions. Their106 controls are
family-local: their45000 namespace overlaps global replacement-length controls.
Keep old opaque-transport PARTIAL receipts immutable and freshly replay the
authenticated native DAGs; compare original SMT/proof artifacts and report
actual ACCEPT0 conversions, not transport changes alone.

Complex distributivity and quotient recomposition should compose small
real/imaginary polynomial, scaling and cancellation lemmas. Restrict pure
arithmetic helper/composition facts with `using_facts_from 'Prims FStar.Real'`;
explicitly apply product-distribution/association facts instead of submitting
a cubic identity in a large quantified context. Preserve the public interface
and limits. Regenerate its complete `--complex-only` implementation/test closure
when the attested mathematical body changes, even if extracted C is identical.

Do not overwrite byte-identical generated C/H files: preserve their timestamps
to avoid needless compilation/relinking. If a relink does occur, compare binary
hashes; unchanged source bytes do not imply an identical Windows executable.
Retain old receipts and refresh native extraction/tests against the final binary,
rather than changing the binary identity recorded in old measurements.

Start with up to four F* workers, bounded by available cores and memory; increase
only after observing per-worker memory and useful independent ready modules.
Use `--jobs 1` for startup-saving interface-safe batches on constrained hosts.
Do not spawn unrestricted F* processes into one cache or parallelize interfaces
and their dependent clients by hand.

Reuse a stable, backend/toolchain-specific `.checked` cache. F* validates source
and dependency changes. Preserve strict warnings, solver version checks and
proof contracts; never fake checked files/stamps, enable admissions, or raise
fuel/SMT limits indiscriminately to make a round pass.

Keep proof bodies behind interfaces and expose only needed contracts and
normalization definitions. Put focused regression fixtures beside their theory
or in `arena_unit_tests`, not in a monolithic unrelated producer suite. For slow
proofs (especially queries over two seconds), collect timings/query statistics,
split lemmas and make the required reasoning explicit. Giant `assert_norm`/NBE
computations can expand ghost proofs and exhaust memory: use smaller computational
fixtures and separately proved equivalence without weakening the tested claim.
Do not inject broad helper axioms into unrelated earlier goals.

If verification stops progressing, identify whether F* normalization, SMT,
filesystem I/O or interop is the bottleneck before changing the proof. Use
bounded diagnostic experiments in isolated outputs. Stop only the specific owned
failed/runaway experiment, not unrelated processes or a healthy long build.

For nonlinear list proofs, separate elementary real associativity,
commutativity and distributivity from recursive list reasoning. Prove the
algebra helpers under a narrow `using_facts_from` scope, expose one list step
with `assert_norm`, then apply the induction hypothesis and helper contracts.
Use zero unfolding fuel for the resulting equalities and retain the induction
fuel needed for structural termination. Diagnose with `--query_stats` and a
bounded SMT query timeout, then verify the complete affected closure again
with production options. Do not enable broad polynomial expansion or increase
resource limits instead of supplying the missing proof steps.

## Extraction, provenance and measured reports

`fstar\tools\build_arena_pilot.py` verifies and regenerates certified C/header
files and `src\ast\arena\generated\Z3_Arena_Protocol.json`; `--check` requires
byte-identical regeneration. Full, finite-set and FP generation discover the complete
implementation closure, stage exact sources and use `--jobs` (default four).
Other scoped producer loops remain serial; `--jobs` does not parallelize them.
When useful, preverify their complete closure into `<build-dir>\cache` with
the same F*/SMT identity, then run the real generator once against that cache.
Do not hand-edit generated C or provenance, skip required verification, or
bypass CMake's source-byte hash gate. Honor `.gitattributes`, especially LF-pinned
F* interfaces: CRLF conversion can invalidate otherwise unchanged source hashes.
After a pull changes line-ending policy, preflight attested worktree bytes
against indexed blobs before expensive verification, including previously
unused dependencies. A clean `git diff` alone does not establish byte identity.
Run regeneration only when producer/provenance inputs are in the change cone.

After merging producer metadata, valid individual file hashes are not enough:
an automatic JSON merge can retain the wrong `retained_provenance` parent.
Select the exact verified incoming receipt, then genuinely regenerate/check the
changed producer scope. Verify its retained-parent SHA256, all current input
hashes, byte-identical unaffected generated outputs and staged Git blobs.
Never repair the attestation by hand-editing hashes or replacing its parent
with a synthesized receipt.

`build_ocaml_checker.ps1` accepts `-BuildJobs` and `-VerificationJobs`.
Without `-RunTests` it verifies the extracted production closure, builds/installs
checkout Z3, and links the checker. `-RunTests` selects every registered module
and test; `-PriorityModules` changes ordering, not scope. Do not use this full
pipeline for an unrelated arena change or as a substitute for focused F* checks.

`arena_unit_tests\run.py` has `extract`, `prepare`, `pulse`, `update` phases,
`--rows`, `--jobs`, `--output`, and `--cache`. Use separate selected-row extraction
outputs during development. `--rows` is not a promise of narrow Pulse proof
verification: `pulse` still verifies its fixed cross-theory fixture set.
`prepare` stamps the production proof closure only after success; changed source,
tool/SMT identity or checked-file digests require revalidation. Preserve that gate.
Preparation stages the exact selected F* sources under
`<cache>/arena-production-sources` before verification, avoiding per-worker
Windows-mounted source I/O in WSL. The mirror preserves source bytes and warm
file timestamps, removes stale proof sources, and rejects changed originals
before writing a successful stamp. Keep the cache on native Linux storage;
do not replace this byte-checked staging with an unvalidated source copy.
Fixture verification and Cherry extraction search that attested native mirror
before the Windows source tree. Revalidate its bytes even when reusing the
production stamp; never prefer an unchecked stale mirror for faster imports.

`arena_unit_tests\external.py check --rows ...` supports focused external replay.
Only a complete matching campaign may update its report. Similarly, use a fresh
complete native/Pulse campaign when publishing whole-matrix certification counts
or a measured round; selected cases do not prove a matrix-wide gain.
Batch finalized changes before an expensive campaign, then replay only when
source/artifact identity invalidates the evidence. Keep historical measurements
and timestamps intact; distinguish producer coverage, native correctness, Pulse
ACCEPT/PARTIAL/REJECT and external-checker results. Never turn partial or
unsupported outcomes into certification marks.

For finite-set PARTIAL-to-ACCEPT work, `run.py pulse --acceptance-family finite-set`
verifies only `ArenaReplay`, `ArenaFiniteSetTests`, the selected native cases and
their complete production dependency closure. Use `extract --rows ...` first.
Publish at least ten genuine conversions with `update-scoped --acceptance-family
finite-set --rows ... --round <unique-name>`. This records exact scoped replay
provenance, prior selected-row evidence and a retained snapshot hash. It updates
only measured cells and keeps other rows and the dated full-campaign metadata
historical; mixed progress visuals label scoped and retained replay times.

For binder acceptance use `--acceptance-family binder`. `ArenaBinderTests`
delegates retained 23000-series controls to `ArenaBoundedBinderTests`; verify
both fixture roots before extraction. Keep the 19000-series controls and the
independent general `RewriteDispatch` implementation as well. The retained
`NativeRewriteDispatch` and its fixture bodies are independent too: native
binder controls use 25000-series (a 2000 dispatch offset from their imported
23000 labels), while bounded controls retain 23000-series. Preserve all 96
controls and all three implementations when integrating either stream.
The retained
`BoundedDispatch` checks closed, correctly scoped endpoints with a 128-node budget;
Boolean distribution permits at most eight binders. DER supports a closed
single-variable witness or the checked acyclic two-variable dependency shape,
with typed capture-avoiding substitution. Preserve exact declarations, sorts,
quantifier kinds, operand order, unsupported lambdas and advertised roots.
Soundness uses the existing standard forall/exists model laws, not an assumed
rewrite conclusion. Split shape/scoping, pointwise semantics, witness and
dispatch lemmas; all new proofs keep fuel 2, ifuel 1 and local rlimit 10.
During proof development, diagnose changed roots against already verified
private dependencies; the complete implementation closure must still pass
before real native-DAG publication. A diagnostic is not a production stamp.

`update-scoped` requires every selected row to be a genuine prior PARTIAL.
Keep already accepted preservation cases separate from the gain receipt.
If a broader replay has already passed, retain that receipt unchanged and
link a gain-only subset to its exact result/library/source hashes; independently
invoke the attested library for the selected rows and controls before updating.
Never count revalidated ACCEPTs or recompile unchanged proofs merely to filter
the publication cohort. The report update writes its metadata before rendering
visuals: if rendering fails, repair/retry only `scripts\arena_progress.py`.
Use an existing Python environment with Pillow (the configured Windows Python
on this host); actual Pulse replay still runs in Linux.

FS-2 acceptance extends that scope with typed Int ranges/cardinality,
Int-to-Int array maps, Int-to-Bool array filters and singleton equality.
Range/size/map/filter tags must come from checked finite-set declarations.
Keep the primitive membership/cardinality coherence and fresh-insertion range
proof; do not assume the size formula or infer operators from opaque names.
Retain the twenty original finite-set controls, including unsupported map-intersection,
malformed predicates, parameterized/opaque ranges and disconnected roots.
Separate range/member/size/map/filter/equality lemmas from packet shape and keep
the zero-fuel wrapper; a combined lemma previously cost 15.544 seconds.
After a merge, report newly invalidated dependency costs separately from the
changed proof family. A slow imported proof is not a reason to bypass the
complete-closure gate or rerun unrelated campaigns.

FS-3 adds ground equality and lambda-filter equality over closed Int atoms and
checked single-constructor, single-Int-field datatype boxes. Keep the 128-node
endpoint budget, exact declarations, lambda sorts and de Bruijn scope checks.
Constant/implication/disjunction guards must be binder-independent; point
filters require equal bounds or the checked bijective projection. The nested
filter law needs an actual finite witness and a proved maximum, not integer
sampling or infinite-predicate reasoning. Keep all 48 original finite-set
controls and both legacy-datatype-tag rejection controls. Datatype operators
use tags 800-804; their sort-schema descriptor remains ExtensionSymbol600.
Canonicalize datatype names only after checking the native declaration family.
Split ground membership, filter
extensionality, environment independence and extrema from dispatch bridges;
the new semantic closure verified in 4.34s without raising global limits.

Replay inputs and production proof sources default to LF in `.gitattributes`,
with older byte-preserving producer exceptions retained. Audit all recorded
replay/dependency hashes against staged blobs, not just generated producer
metadata. If line endings differ, format only byte-different inputs to their
staged form, preserve the old receipt, and replay the selected cone again;
never rewrite measured hashes to pretend the old bytes were verified.
For a merge's pre-publication gate, preflight the newly discovered closure
against staged bytes before expensive verification, including unchanged tracked
dependencies newly entering that closure. Updated attributes do not normalize
an existing worktree. This index-parity preflight is for publication validation,
not a requirement to stage unfinished proof development.
Outside the published proof/runtime hash maps, a declared Git text CRLF checkout
conversion is normal: check canonical staged bytes separately from unchanged
native-build raw-input hashes, and record both checkout/index identities.
Do not normalize already-built native sources just to satisfy a blanket raw-byte
audit. Attested proof/runtime inputs still require exact staged/worktree parity;
never apply this checkout allowance to their recorded identities.

If `git status` reports native modifications but `git diff --name-only` is empty,
compare raw bytes with the validated input hashes and indexed blobs. Restage only
those verified paths to refresh Git's stat/EOL state; do not rewrite sources or
rebuild merely to clear the status flags.

Pseudo-Boolean acceptance uses `--acceptance-family pseudo-Boolean`,
`ArenaPseudoBooleanTests` and rows 1092-1112. The first ten conversions are
1092-1100 and 1102; do not relabel the rational-coefficient row 1101.
Current native transport uses canonical tags 500-504 and the Shannon checker
described below. The independent `Z3.PseudoBoolean.ExhaustiveDispatch`
retains historical tags 550-552 and canonical-native compatibility; do not
overwrite either proved engine or its control namespace. The exhaustive checker
enumerates every valuation of three Boolean atoms and independently checks
coverage, types, coefficient arity, eight-term/magnitude-128 limits and
128-node endpoints. Retain all 29 original controls and the canonical-native
transport controls, including malformed parameters,
unsupported signatures, roots and repeated pending leaves. Split environment,
lookup and Boolean-cube proofs; the cube uses zero unfolding fuel and verifies
in 25ms. This scoped selector runs all 103 controls through
`ArenaPseudoBooleanTests`, which delegates canonical cases to `ArenaPbTests`.
Include all four fixture roots (`ArenaReplay`, `ArenaPbTests`,
`ArenaPseudoBooleanTests` and generated `ArenaCases`) in this scoped gate:
omitting the delegated fixture fails strict warning 241 on a private cache.
No producer regeneration is needed for these separate AST dispatchers.
The arena integration already carries twenty integral PB ACCEPTs; refreshing
their native DAGs is integration validation, not twenty new conversions.
Keep the Shannon-based `RewriteDispatch`, historical `BoundedDispatch` and
extended `ExhaustiveDispatch`
implementations independent. Native PB transport retains tags 500-504 and
implicit cardinality weights; the exhaustive engine also accepts its original
550-552 fixture tags. Do not overwrite one engine or its controls with the other.

Finite-field acceptance uses the same scoped phases with
`--acceptance-family finite-field`, `ArenaFiniteFieldTests`, and rows 1078-1091.
Count only prior PARTIAL rows that reach actual ACCEPT 0. Its semantic checker
preserves plugin-derived tags and structural moduli, exhaustively enumerates
primes 2/3/5/7 with at most three independent field atoms, and limits each
endpoint to 128 expression nodes. Atom collection is not trusted: a separate
coverage check must account for every opaque field term. Keep unsupported
moduli, excess atoms, malformed operators/literals and invalid root connections
pending or rejected as appropriate. Split enumeration and environment/lookup
proofs into explicit small lemmas; do not normalize all valuations in ghost
assertions. These replay bounds differ from the producer's sixteen-node packet.
Do not use pending-count reductions, new producer ticks, fresh SMT refutations
or changed labels as proof acceptance. Preserve malformed-proof and unsupported
controls, including disconnected roots and repeated shared leaf occurrences.
The same scoped path supports `--acceptance-family bit-vector` for BV rows
287-548. It verifies the complete production closure, `ArenaReplay`, the
division/distribution fixtures, selected native DAGs and 118 BV/root controls.
Use it to publish ten genuine PARTIAL-to-ACCEPT conversions while preserving
unrelated dated measurements during concurrent theory development.

Array acceptance uses `--acceptance-family array` with `ArenaArrayTests` and
rows 549-581. The first scoped batch converts thirteen prior PARTIAL rows:
549-554, 558-562, 574-575. Its checker currently requires one Int index, Int
elements, a combined 512-node budget and a 64-store shadow-search bound; declarations, tags, parameters,
literal denominators and child sorts must match exactly. Primitive functional
read/store/constant/equality/ITE semantics justify the derived array laws;
do not infer map/as-array meanings from their opaque transported names. Retain
wrong-result, unknown-index, unsupported-carrier, spoofed/parameterized-operator,
disconnected-root and shared-leaf-occurrence controls. Use the same scoped
publication/preservation gate as finite sets and fields, never a full-matrix
replay merely to validate these selected rows.

Pseudo-Boolean acceptance uses `--acceptance-family pseudo-boolean` with
`ArenaPbTests` and rows 1092-1112. Native transport preserves integer
thresholds and coefficients; nonintegral parameters stay opaque. The checker
proves its weighted Shannon compilation against concrete integer-sum semantics,
then uses the existing exhaustive Boolean truth-table theorem. Keep the
three-atom, four-weighted-argument, depth-four and combined 64-node limits,
closed scopes, exact declarations, negative controls and scoped preservation
gate. Rational source row 1101 remains outside this integer-only milestone.

### Analytic and regex boundary acceptance

For exact-angle/inverse/parity changes, replay the original native DAG, not only
the displayed identity: asin/atan/sinh parity has a unary-minus intermediate
before multiplication by minus one. Authenticate both declarations and give
unary minus its primitive scalar meaning; compose the existing parity theorem
with a small AST correspondence lemma. For generic rational ASTs, state the
positive-denominator fact to SMT rather than asking symbolic `assert_norm` to
discharge it. Keep proof limits unchanged.

Use the family-local `arithmetic-transcendental` and `regex-algebra` catalogs.
Keep new controls out of the default global routing unless forwarding and its
complete fixture closure are intentionally updated. Regex expression-form
negative loop bounds and negative declaration parameters are different shapes;
only the former has the checked empty-language case. Unguarded tangent pi-shift
needs a nonzero-cosine premise; quarter-tangent's root/power leaves need their own
proofs. Neither a top-level theorem nor a pending-count reduction closes a DAG.
For a combined milestone, validate all ten gains before recording component
scopes, preserve each honest scope threshold, and publish once.

Integral-pi tangent removal is checked for an authenticated `atan(x)` base:
its open principal range proves cosine positive without constraining arbitrary
pole choices. Prove the actual native leaf `tan(angle) -> tan(angle-offset)`;
do not replace its unreduced subtraction by the final result in the contract.
Keep canonical unguarded row253 PARTIAL. Guarded native-only conversions belong
in a separately labeled acceptance receipt in certification history, preserving
all matrix case dictionaries/scopes and reporting zero matrix-row gains.
Keep exact declaration/sort/integer-coefficient, scope, root and128-node guards.
Split model-free angle shape from coefficient, angle-value and period proofs;
export the offset-value equality needed by the subtraction bridge. Fuel-zero,
restricted-fact bridges reduced a65.299s timeout to52-107ms lemmas at unchanged
limits. Replay the complete implementation closure and native DAGs; keep the45
new tangent controls family-local, leaving3347 global controls unchanged.

For negative-atan offsets, authenticate the emitted Real multiplication
`-1*atan(x)` exactly. Prove cosine positive using the principal-open atan range
and cosine evenness; do not assume tangent oddness or pole compatibility.
Preserve the actual native endpoint `tan(-atan(x))` and the unreduced
subtraction leaf. Unsupported multipliers and malformed declarations remain pending.
Keep the old positive-atan variants in the same compiled replay, authenticate
their old artifacts, and add new controls only to the scoped catalog. Small
shape/cosine/value/period lemmas verify in51-198ms at unchanged limits.

For half-atan offsets, authenticate Real multiplication with numeral `(1,2)`,
not arbitrary rational scaling. Halving atan's open principal range, then using
phase and upper-semicircle facts, proves positive cosine without changing
quotient values at poles. Preserve the actual `tan(atan(x)/2)` endpoint and
the unreduced subtraction intermediate. Keep the two existing guarded
families/artifacts and canonical row253's PARTIAL result. Include both Add
orientations, malformed coefficients/declarations, scope/node-budget and root
controls only in the family-local catalog. Four small helpers verify in18-63ms,
and the final three-route period bridge in261ms, at unchanged limits.

For quarter-atan offsets, admit exactly Real coefficients `(1,2)` or `(1,4)`
in one fractional-atan recognizer and shared shape/value/angle helpers; do not
add a fourth period route or generalize to arbitrary rationals. Quartering
the principal-open atan range proves positive cosine through the existing
phase/upper-semicircle facts. Preserve the actual `tan(atan(x)/4)` endpoint,
unreduced subtraction leaf, arbitrary pole choices and canonical row253's
PARTIAL result. Retain all three earlier guarded families and their original
artifacts. Add coefficient/declaration/root/scope/budget controls only to the
family-local catalog. The new cosine lemma takes20ms, shared helpers55-75ms
and final three-route bridge266ms at unchanged limits. Verify complete
implementation closures; cache reuse alone is not a fresh proof timing.

For eighth-atan offsets, extend that fractional recognizer with exact `(1,8)`,
retaining `(1,2)` and `(1,4)`, not arbitrary rationals. A small principal-range
cosine lemma takes17ms; the shared shape/value/angle helpers take54-97ms and
the unchanged three-route period bridge259ms at unchanged limits. Do not add
another period route or alter primitive interpretations/pole choices. Preserve
the actual `tan(atan(x)/8)` endpoint and all four earlier guarded families.
Freeze compiled PARTIAL baselines before proof edits, archive exact sources,
and keep new declaration/coefficient/root/scope/budget controls family-local.

For sixteenth-atan offsets, admit exact `(1,16)` alongside the retained
fractional coefficients. Keep one small cosine-positivity lemma, shared
shape/value/angle helpers and the same three final period routes. The measured
new lemma is19ms, shared helpers57-121ms and final bridge268ms at unchanged
limits. Preserve `tan(atan(x)/16)`, the unreduced subtraction and arbitrary pole
choices. Retain all five earlier native guarded families, exact source/artifact
identities and all old scoped controls. No native build is needed for this
checker-only change; require compiled PARTIAL baselines and compiled ACCEPT0
native DAGs, not just a theorem or smaller pending count.

For exact1/32-atan offsets, retain that shared fractional path and three final
period routes. The small cosine lemma takes19ms, shared helpers60-150ms and
the final bridge294ms at unchanged limits. Preserve all six earlier guarded
families, their original artifacts, old controls and canonical row253 PARTIAL.
Keep the actual `tan(atan(x)/32)` endpoint, unreduced subtraction and arbitrary
pole choices; do not generalize to unsupported rational/negative coefficients.
Use compiled native-DAG PARTIAL baselines and ACCEPT0 replay, complete proof
closures and exact nonempty preservation scopes. No native build is needed.

For exact1/64-atan offsets, add only `(1,64)` to that recognizer, a small
cosine-positivity lemma and one shared semantic branch. Retain the same three
period routes, primitive models, arbitrary pole choices and unsupported
rational/negative-coefficient refusals. The new lemma takes19ms, shared
helpers56-159ms and final bridge305ms at unchanged limits. Preserve all seven
earlier guarded families and their exact native artifacts, old scoped controls
and canonical row253 PARTIAL. Freeze compiled old-checker PARTIAL receipts and
source identities before semantic edits; require actual compiled ACCEPT0 DAGs.

For exact1/128-atan offsets, retain that recognizer, small cosine lemma and
three period routes. The new lemma takes22ms, shared helpers58-184ms and final
bridge285ms at unchanged limits. Preserve native endpoints, unreduced
subtraction, arbitrary poles, all eight earlier families and canonical253 PARTIAL.
Batch compatible retained rows into the changed compiled replay instead of
building a second preservation library. Assert exact nonempty scopes: this
round uses rows240..270 plus90 variants (121 DAGs), against a row253/90-variant
frozen baseline. Validate the thirty other rows' six original artifacts and
ACCEPT0 outcomes independently; batching must not weaken historical checks.
Keep controls family-local and attribute shared command timing only once.

For exact1/256-atan offsets, extend the same fractional recognizer with one
small cosine-positivity lemma and shared semantic branch, not another period
route. Freeze ten compiled PARTIAL1 DAGs before semantic edits; preserve their
six native artifacts, ninety earlier guarded ACCEPT0 DAGs, all old controls
and bare253 PARTIAL1. Batch rows240..270 plus100 guarded variants (131 DAGs)
into one current replay; compare thirty retained rows independently against
historical artifacts and ACCEPT0. Keep arbitrary poles and primitive models,
the exact coefficient/declaration/root/scope/budget guards and unchanged
proof limits. Do not generalize to arbitrary rationals without a proof.

For exact1/512-atan offsets, retain that small-lemma fractional path and three
period routes. Freeze ten compiled PARTIAL1 DAGs before semantic edits; keep
one hundred earlier guarded ACCEPT0 DAGs, old controls and canonical253 PARTIAL1.
Use a row253/110-variant baseline and one rows240..270/110-variant current
replay (141 DAGs), independently authenticating the thirty preserved rows'
six artifacts and ACCEPT0. Keep native endpoints, unreduced subtraction,
arbitrary pole choices and all declaration/root/scope/budget guards exact.

For exact1/1024-atan offsets, add only `(1,1024)`, one small cosine lemma and
one shared semantic branch; retain the three period routes and primitive model.
Measured cosine18ms, shape78ms, semantics246ms, angle-value56ms and bridge274ms
pass at unchanged limits. Freeze ten compiled PARTIAL1 cases before proof edits.
Use a row253/120-variant baseline and one rows240..270/120-variant current
replay (151 DAGs). Independently retain the thirty other rows' six artifacts
and ACCEPT0, all110 earlier guarded ACCEPT0 DAGs, old controls and bare253 PARTIAL1.
Keep new controls family-local, arbitrary pole choices and unreduced subtraction;
do not replace native-DAG replay with a theorem or pending-count reduction.

For exact1/2048-atan offsets, retain that bounded fractional path and three
period routes. Add only `(1,2048)`, a small cosine lemma and shared semantic
branch. Measured cosine19ms, shape79ms, semantics266ms, angle-value56ms and
bridge280ms pass at unchanged limits. Freeze ten compiled PARTIAL1 cases
before semantic edits; preserve120 earlier guarded ACCEPT0 DAGs and bare253.
Use a row253/130-variant baseline and one rows240..270/130-variant current
replay (161 DAGs), independently authenticating the thirty preserved rows'
six artifacts and ACCEPT0. Keep old controls, arbitrary poles, unreduced
subtraction and declaration/root/scope/budget guards exact.

For exact1/4096-atan offsets, keep the same bounded fractional path and three
period routes. The small cosine lemma takes19ms, shape85ms, semantics289ms,
angle-value57ms and final bridge289ms at unchanged limits. Freeze ten compiled
PARTIAL1 cases before semantic edits; preserve130 earlier guarded ACCEPT0 DAGs,
bare253 PARTIAL1 and all old controls. Use a row253/140-variant baseline and
one rows240..270/140-variant current replay (171 DAGs), independently checking
the thirty retained rows' historical artifacts and ACCEPT0 outcomes.
Preserve arbitrary poles and exact declaration/root/scope/budget guards.
When cloning round helpers, protect cache paths as well as hashes from numeric
substitution. Assert the exact established cache path before launching F*:
an accidentally changed cache token caused a1374.176s cold baseline instead
of warm reuse. Record that setup cost separately; never hide it as proof time.

For exact1/8192-atan offsets, keep the same bounded fractional path and three
period routes. The small cosine lemma takes19ms, shape82ms, semantics308ms,
angle-value59ms and final bridge274ms at unchanged limits. Freeze ten compiled
PARTIAL1 cases before semantic edits; preserve140 earlier guarded ACCEPT0 DAGs,
bare253 PARTIAL1 and all old controls. Use a row253/150-variant baseline and
one rows240..270/150-variant current replay (181 DAGs), independently checking
the thirty retained rows' historical artifacts and ACCEPT0 outcomes.
Preserve arbitrary poles and all exact declaration/root/scope/budget guards.
Compare cache paths using `Path.as_posix()` in cross-platform helper preflights:
Windows `str(Path(...))` does not match a POSIX spelling. Keep cache identities
distinct from frame/native-DAG counts when cloning numeric templates.
Also protect the fixed matrix-row interval240..270 from count substitution:
retained-DAG counts can equal row numbers. Assert the exact31-row selection
before extraction, independently of total native-DAG counts.
Protect the whole `range(240, 271)` expression, including its exclusive upper
bound, rather than only its first argument.

Exact1/16384-atan offsets use the same path and three period routes:
cosine17ms, shape86ms, semantics336ms, angle-value57ms, final bridge292ms.
Keep limits unchanged,150 earlier guarded ACCEPT0 DAGs, old controls and
bare253 PARTIAL1. Freeze row253/160 variants before proof edits, then batch
rows240..270/160 variants (191 DAGs) into one current replay; independently
authenticate all thirty retained rows' historical artifacts and ACCEPT0.
Retain arbitrary poles, native endpoints, unreduced subtraction and all
coefficient/declaration/root/scope/budget guards. No native build is needed.

Exact1/32768-atan offsets retain that same path and three period routes:
cosine20ms, shape90ms, semantics359ms, angle-value57ms, final bridge296ms.
Keep limits unchanged,160 earlier guarded ACCEPT0 DAGs, old controls and
bare253 PARTIAL1. Freeze row253/170 variants before proof edits, then batch
rows240..270/170 variants (201 DAGs) into one current replay; independently
authenticate all thirty retained rows' historical artifacts and ACCEPT0.
Retain arbitrary poles, native endpoints, unreduced subtraction and every
coefficient/declaration/root/scope/budget guard. No native build is needed.

Exact1/65536-atan offsets retain that same path and three period routes:
cosine19ms, shape96ms, semantics415ms, angle-value58ms, final bridge284ms.
Keep limits unchanged,170 earlier guarded ACCEPT0 DAGs, old controls and
bare253 PARTIAL1. Freeze row253/180 variants before proof edits, then batch
rows240..270/180 variants (211 DAGs) into one current replay; independently
authenticate all thirty retained rows' historical artifacts and ACCEPT0.
Retain arbitrary poles, native endpoints, unreduced subtraction and every
coefficient/declaration/root/scope/budget guard. Keep171 producer identities
distinct from native-DAG library counts when cloning helpers.

Exact1/131072-atan offsets keep the same shared helpers and three period routes:
cosine20ms, shape98ms, semantics410ms, angle-value56ms, final bridge284ms.
Keep limits unchanged,180 earlier guarded ACCEPT0 DAGs and bare253 PARTIAL1.
Freeze row253/190 variants before proof edits, then batch rows240..270/
190 variants (221 DAGs) into one current replay; independently authenticate
the thirty retained rows' historical artifacts and ACCEPT0 outcomes.
Preserve arbitrary poles, native endpoints, unreduced subtraction and all
coefficient/declaration/root/scope/budget guards. No native build is needed.
When test-z3 is a Windows executable, run native extraction with Windows Python
so fixture paths are native; run F*/Pulse phases in WSL. Passing /mnt/c fixture
paths to the Windows executable can fail before proof checking. Preserve failed
setup receipts separately rather than rewriting the successful baseline.

Exact1/262144-atan offsets retain that same path: cosine19ms, shape91ms,
semantics435ms, angle-value58ms and final bridge285ms, at unchanged limits.
Freeze row253/200 variants before proof edits, then batch rows240..270/
200 variants (231 DAGs) into one current replay. Preserve190 earlier guarded
ACCEPT0 DAGs, all thirty retained rows' historical artifacts and bare253 PARTIAL1.
Keep arbitrary poles, native endpoints, unreduced subtraction and all guards.
No native build is needed. Successful helper console output should summarize
counts/timings rather than dumping every pending case or source hash; retain
the complete JSON receipts and useful failure-log tails unchanged.

Exact1/524288-atan offsets use the same path and unchanged limits: cosine19ms,
shape95ms, semantics475ms, angle-value57ms and final bridge301ms; complete
30-source focused closure15.671s. Freeze row253/210 variants before edits,
then replay rows240..270/210 variants (241 DAGs) in one library. Preserve200
earlier guarded ACCEPT0 DAGs, all thirty retained rows' historical artifacts,
the native binary, arbitrary poles and bare253 PARTIAL1. Add only the exact
coefficient, one small cosine lemma and shared semantic branch; do not add a
fourth period route, arbitrary rational recognition or a native build.

Exact1/1048576-atan offsets retain that same path: cosine19ms, shape96ms,
semantics509ms, angle-value60ms and final bridge303ms, at unchanged limits.
The complete30-source focused closure takes16.842s. Freeze row253/220 variants
before semantic edits, then replay rows240..270/220 variants (251 DAGs) in one
library. Preserve210 earlier guarded ACCEPT0 DAGs, all thirty retained rows'
historical artifacts, arbitrary pole choices and bare253 PARTIAL1. Add only the
exact coefficient, one small cosine lemma and shared semantic branch; retain
the three period routes and reuse the native binary.

Exact1/2097152-atan offsets retain that same path: cosine19ms, shape96ms,
semantics538ms, angle-value60ms and final bridge303ms, at unchanged limits.
The complete30-source focused closure takes16.012s. Freeze row253/230 variants
before semantic edits, then replay rows240..270/230 variants (261 DAGs) in one
library. Preserve220 earlier guarded ACCEPT0 DAGs, all thirty retained rows'
historical artifacts, arbitrary pole choices and bare253 PARTIAL1. Add only the
exact coefficient, one small cosine lemma and shared semantic branch; retain
the three period routes and reuse the native binary.

Exact1/5-atan offsets use the same path for a non-power-of-two coefficient:
cosine19ms, shape107ms, semantics565ms, angle-value62ms, final bridge295ms.
The complete30-source focused closure takes15.808s, at unchanged limits.
Freeze row253/240 variants before edits, then replay rows240..270/240 variants
(271 DAGs) in one library. Preserve230 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Add only exact Real
1/5 recognition, one small cosine lemma and shared semantic branch; retain
the three period routes, arbitrary poles and all declaration/root/scope/budget
guards. Do not generalize to arbitrary rationals or rebuild the native binary.

Exact2/3-atan offsets extend that same path to a non-unit numerator:
cosine20ms, shape102ms, semantics606ms, angle-value61ms, final bridge301ms.
The complete30-source focused closure takes16.184s at unchanged limits.
Freeze row253/250 variants before edits, then replay rows240..270/250 variants
(281 DAGs) in one library. Preserve240 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator2 and denominator3 in lemma_numeral_value and the scoped controls;
do not turn the unsupported1/3 control into an unintended positive. Keep
negative2/3, malformed declarations, roots, scope and budget refusals intact.
Reuse one small positivity lemma, shared helpers and the three period routes.

Exact3/4-atan offsets retain that same path: cosine19ms, shape106ms,
semantics621ms, angle-value60ms and final bridge300ms at unchanged limits.
The complete30-source focused closure takes15.769s on the first attempt.
Freeze row253/260 variants before edits, then replay rows240..270/260 variants
(291 DAGs) in one library. Preserve250 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator3 and denominator4; keep unsupported1/3 and negative3/4 refusals.
Add only the exact coefficient, one small positivity lemma and shared semantic
branch. Retain the three period routes and arbitrary pole interpretations;
do not rebuild the native binary or increase proof limits.

Exact4/5-atan offsets retain that same path: cosine18ms, shape108ms,
semantics681ms, angle-value62ms and final bridge298ms at unchanged limits.
The complete30-source focused closure takes16.090s on the first attempt.
Freeze row253/270 variants before edits, then replay rows240..270/270 variants
(301 DAGs) in one library. Preserve260 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator4 and denominator5; keep unsupported1/3 and negative4/5 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact5/6-atan offsets retain that same path: cosine19ms, shape105ms,
semantics690ms, angle-value60ms and final bridge291ms at unchanged limits.
The complete30-source focused closure takes16.342s on the first attempt.
Freeze row253/280 variants before edits, then replay rows240..270/280 variants
(311 DAGs) in one library. Preserve270 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator5 and denominator6; keep unsupported1/3 and negative5/6 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact6/7-atan offsets retain that same path: cosine19ms, shape106ms,
semantics747ms, angle-value58ms and final bridge320ms at unchanged limits.
The complete30-source focused closure takes19.608s on the first attempt.
Freeze row253/290 variants before edits, then replay rows240..270/290 variants
(321 DAGs) in one library. Preserve280 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator6 and denominator7; keep unsupported1/3 and negative6/7 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact7/8-atan offsets retain that same path: cosine21ms, shape110ms,
semantics765ms, angle-value61ms and final bridge300ms at unchanged limits.
The complete30-source focused closure takes16.339s on the first attempt.
Freeze row253/300 variants before edits, then replay rows240..270/300 variants
(331 DAGs) in one library. Preserve290 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator7 and denominator8; keep unsupported1/3 and negative7/8 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact8/9-atan offsets retain that same path: cosine19ms, shape107ms,
semantics783ms, angle-value57ms and final bridge299ms at unchanged limits.
The complete30-source focused closure takes17.313s on the first attempt.
Freeze row253/310 variants before edits, then replay rows240..270/310 variants
(341 DAGs) in one library. Preserve300 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator8 and denominator9; keep unsupported1/3 and negative8/9 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact9/10-atan offsets retain that same path: cosine19ms, shape116ms,
semantics830ms, angle-value56ms and final bridge312ms at unchanged limits.
The complete30-source focused closure takes16.616s on the first attempt.
Freeze row253/320 variants before edits, then replay rows240..270/320 variants
(351 DAGs) in one library. Preserve310 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator9 and denominator10; keep unsupported1/3 and negative9/10 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact10/11-atan offsets retain that same path: cosine19ms, shape123ms,
semantics882ms, angle-value59ms and final bridge312ms at unchanged limits.
The complete30-source focused closure takes16.551s on the first attempt.
Freeze row253/330 variants before edits, then replay rows240..270/330 variants
(361 DAGs) in one library. Preserve320 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator10 and denominator11; keep unsupported1/3 and negative10/11 refusals.
Use one small positivity lemma, shared helpers and the three period routes.
Do not rebuild the native binary, alter pole interpretations or raise limits.

Exact11/12-atan offsets retain that same path: cosine21ms, shape118ms,
semantics914ms, angle-value59ms and final bridge308ms at unchanged limits.
The complete30-source focused closure takes16.854s on the first attempt.
Freeze row253/340 variants before edits, then replay rows240..270/340 variants
(371 DAGs) in one library. Preserve330 earlier guarded ACCEPT0 DAGs, all thirty
retained rows' historical artifacts and bare253 PARTIAL1. Authenticate both
numerator11 and denominator12; keep unsupported1/3 and negative11/12 refusals.
Record and inspect all five focused per-declaration timings before expensive
replay, not only while recording history afterward. Split a slow shared
composition first; do not raise proof limits or weaken the profile gate.

Exact12/13-atan offsets split ratio coefficient/cosine composition from the
shared AST semantics lemma. The extracted ratio lemma takes207ms; the shared
semantics drops from914ms to619ms despite the additional coefficient.
Cosine22ms, shape127ms, angle-value58ms and period bridge311ms remain below
the unchanged1000ms per-declaration gate. The complete30-source focused closure
passes first attempt in16.607s. Inspect all six profiles before costly replay.
Freeze row253/350 variants, then replay rows240..270/350 variants in one library;
preserve340 earlier guarded accepts, thirty retained rows and bare253 PARTIAL1.
Authenticate numerator12 and denominator13; retain unsupported1/3 and
negative12/13 refusals. Keep the three period routes, arbitrary pole choices,
complete implementation closure and existing limits. Do not rebuild native code.

Exact13/14-atan offsets reuse that split: cosine19ms, shape120ms,
ratio coefficient227ms, shared semantics668ms, angle-value59ms and bridge321ms.
The complete30-source focused closure passes first attempt in16.591s.
Inspect all six profiles below1000ms before the expensive compiled replay.
Freeze row253/360 variants, then replay rows240..270/360 variants in one library;
preserve350 earlier guarded accepts, thirty retained rows and bare253 PARTIAL1.
Authenticate numerator13 and denominator14; keep unsupported1/3 and
negative13/14 refusals. Preserve the split, three period routes, arbitrary pole
choices and existing proof limits. Native code is unchanged.

Exact14/15-atan offsets retain that split: cosine21ms, shape123ms,
ratio coefficient247ms, shared semantics634ms, angle-value58ms and bridge301ms.
The complete30-source focused closure passes first attempt in17.040s.
Inspect all six profiles below1000ms before the expensive compiled replay.
Freeze row253/370 variants, then replay rows240..270/370 variants in one library;
preserve360 earlier guarded accepts, thirty retained rows and bare253 PARTIAL1.
Authenticate numerator14 and denominator15; retain unsupported1/3 and
negative14/15 refusals. Preserve the three period routes, arbitrary pole choices
and proof limits. Measure the complete encoded new history before writing and
enforce both the recorded reserve and actual100MiB ceiling.

For slow decimal checker proofs, separate pure AST-match facts from the quantified
semantic model, then compose established semantic lemmas at fuel zero. Move scalar
substitution into a tiny Prims-only lemma rather than letting SMT rediscover it
amid interpretation axioms. Keep new view facts near their consumers: introducing
them earlier can destabilize unrelated arithmetic queries. Measure a real kernel
check with the target's old checked body excluded, then verify the complete
implementation closure; do not increase limits or mistake cache reuse for speedup.

## Cross-machine handoff and safe publication

### Arena1 milestone stream

Continue the theory-gap/acceptance milestone stream on `arena1`, preserving its
local work. Commit and push each validated milestone to `origin/arena1`, never
to `arena`. After every successful push, publish its visuals with
`gh workflow run update-coz3-pages.yml --repo Z3Prover/bench -f arena_ref=arena1 -f refresh_nfv=false`
asynchronously. Do not wait for or verify CoZ3 commits, publisher completion,
Pages deployment or live artifacts; these are not milestone or idle-schedule
gates. Leave the publisher's own locking/validation unchanged and do not claim
that visuals are live without evidence. This dispatch-only policy supersedes
older publication-verification requirements in historical plans and handoffs.
Then pull `origin arena` into `arena1` before beginning the next milestone;
preserve concurrent changes and revalidate only the intersecting cone. Keep the
merge local until the next milestone push, and never force-push either branch.
This branch-specific flow overrides the generic arena publication instructions
below for this milestone stream.

Record the changed behavior, exact selectors/row IDs, source revision and dirty
scope, build/backend/tool identity, commands, outcomes, timings, and remaining
blocker in the existing progress section or session handoff. Include owned active
process IDs/output paths so the next round can await them instead of duplicating
work. Prefer a short receipt over repeating a long investigation.

Fetch before publication. Preserve dirty work and untracked files; do not stash,
discard or resolve another session's changes without authorization. If the
checkout is conflicted, publish an independent change from a clean worktree.
Commit only owned files. Never force-push shared `arena`; if the remote advances,
integrate it in the clean worktree and revalidate only the affected cone. Keep a
stash until restoration succeeds; do not silently drop it on conflicts.

After every push to `arena`, trigger the bench publisher:
`gh workflow run update-coz3-pages.yml --repo Z3Prover/bench`.
Check the dispatched `Update CoZ3 Pages` run and its downstream Pages deployment
before claiming the progress visuals are live. Trigger once per successful push,
including later milestone and integration pushes; do not rely on the schedule.
