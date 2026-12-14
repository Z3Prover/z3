# F* Formalization, Source Audits, and Proof Checking

This directory contains three related activities:

| Activity | Purpose | Details and reports |
|---|---|---|
| **1. Formalization of SMT theories** | Define abstract, value-level semantics and mechanically prove theory laws in F*. | [Formalization](docs/FORMALIZATION.md) |
| **2. Neuro-Formal audits of Z3 source code** | Examine selected C++ implementations against the formalized semantics, verify their semantic obligations, and document findings and scope limits. | [Source audits](docs/SOURCE_AUDITS.md) |
| **3. Proof checking of Z3 proofs** | Build verified checkers that validate proof steps and certificates using the formalized semantics and lemmas. | [Proof checking](docs/PROOF_CHECKING.md); [technical report](docs/TECHNICAL_CHECKER_REPORT.md) ([LaTeX](docs/TECHNICAL_CHECKER_REPORT.tex), [PDF](docs/TECHNICAL_CHECKER_REPORT.pdf)); independent checker architecture ([LaTeX](docs/INDEPENDENT_CHECKER_REPORT.tex), [PDF](docs/INDEPENDENT_CHECKER_REPORT.pdf)) |

The formalization is the shared foundation. **Source audits and proof
checking are independent activities**: both depend on the formalization,
but neither depends on the other.

```text
                 1. SMT theory formalization
                          /       \
                         v         v
              2. Source audits   3. Proof checking
```

An audit studies the correctness of selected source-code behavior; a
checker validates an individual proof against supported rules. An audit
does not replace checking a proof, and checking a proof does not establish
correctness of the C++ implementation that produced it. The activity pages
link the relevant modules, reports, coverage results, and limitations.
For the current single-executable SMT-LIB workflow, see
[direct native checking](docs/PROOF_CHECKING.md#extraction-and-execution).
For incremental SMT-LIB sessions, run the built executable with
`--interactive`. It registers the extracted F* checker through Z3's proof
callback and emits `; proof-check ACCEPT`, `PARTIAL n`, or `REJECT` after
UNSAT answers. See [interactive mode](docs/OCAML_CHECKER_REPORT.md#interactive-certifying-smt-lib-session)
for protocol, ownership, and certification limits.

Benchmark inputs are maintained separately in
[Z3Prover/z3test](https://github.com/Z3Prover/z3test/tree/master/regressions/fstar-checker)
under `regressions/fstar-checker`. CI and the proof factory fetch a pinned z3test
checkout rather than vendoring these inputs here. Set `Z3TEST_DIR` to that checkout
when running corpus-dependent tests locally.

The checker uses sort-indexed interpretations (`Z3.Datatype.Value` and
`Z3.Semantics.Model`). The former restricted `Z3ValueTheory` domain, its checker
implementations, and compatibility proof bridges have been removed. Both native
frontends use sort-indexed checking for all documents; `--sorted-core` remains
a compatibility option. Historical reports may still describe the removed model.
Steps supported only by the removed checker now remain explicit `PARTIAL` obligations.

## Source layout and namespaces

F* filenames match their dotted module names. Names describe a module's role,
not successive versions of the expression or model representation.

| Directory | Contents | Namespace examples |
|---|---|---|
| `ast/` | Shared syntax, operator tags, scopes, and binding | `Z3.Ast.Syntax`, `Z3.Ast.Binding` |
| `semantics/` | Shared interpretations and model agreement | `Z3.Semantics.Core`, `Z3.Semantics.Model` |
| `util/` | Theory-independent data structures and lemmas | `Z3.Util.List`, `Z3.Util.IdTable` |
| `theories/<theory>/` | Theory syntax, semantics, laws, and soundness proofs | `Z3.Bv.Soundness`, `Z3.Arith.Integer.Semantics` |
| `glue/<component>/` | Proof composition, documents, checkers, native bridges, and Arena producers | `Z3.Proof.Checker`, `Z3.Checker.Main`, `Z3.Arena.Bv.Rewriter` |
| `runtime/ocaml/`, `runtime/cherry/` | Handwritten extraction runtimes and native frontends | `Z3_Native_Api.ml` |
| `tools/`, `docs/`, `audits/` | Build/test tools, reports, and archival source audits | |

Tests live beside the modules they exercise and normally end in `Tests`.
Standalone theory laws live in their theory's `laws/` directory. Arithmetic
has subdirectories for integer, real, linear, nonlinear, number-theoretic,
power, and Swine developments. Glue depends on theory modules; reusable theory
semantics and utilities do not depend on the integrated checkers.

`tools/checker_scope.py` supplies the source search paths used by verification
and extraction. `tools/checker_modules.json` records root-relative source paths
and preserves interface/implementation dependencies. F* caches retain flat
filenames such as `Z3.Ast.Syntax.fst.checked`. Extraction encodes dots as
underscores: `Z3.Arena.Protocol` produces `Z3_Arena_Protocol.c`, and OCaml
uses module names such as `Z3_Proof_Checker`. Generated artifacts must be
regenerated with the corresponding build tool rather than renamed by hand.

Interfaces expose types, contracts, and definitions needed by client normalization;
proof implementations belong in the matching `.fst` file. Keep a computation
transparent when clients use `assert_norm` or delta reduction on it. Export
soundness lemmas by their contracts instead of their proof bodies where possible.
Checking an interface alone is not certification: the build must also check its
local implementation before extraction. A proof-body-only edit should not
invalidate already checked interfaces or clients.

For BV-only Pulse clients, use `Z3.Checker.BvRewrite` instead of importing the
cross-theory `Z3.Checker.InMemory` interface. The latter delegates to the same
verified entry point, so its public contract is unchanged. Arena fixture builders
live in `arena_unit_tests/ArenaBvBuilders.fst`; import those constructors rather
than another test module and its computational proofs. This keeps linear,
bitwise and slice fixture verification independent and avoids invalidating them
when sequence/regex interfaces change.

The arena campaign enables `--use_nbe true` for the large linear, bitwise and
slice computations without removing assertions or changing proof/resource
limits. When comparing normalizers, use `--force --timing` on the selected
fixture with an isolated output cache and unchanged cached dependencies.
Otherwise a successful cache hit can be mistaken for faster proof checking.
Keep ordinary builds incremental; do not force the entire closure for timing.
Profile before splitting proofs: computational normalization, SMT queries,
dependency discovery and generated-C compilation need different optimizations.

The legacy `Z3.Arith.Rewriter.Cast`, `Z3.Arith.Rewriter.Order`, and
`Z3.Arith.Nonlinear.Semantics` developments are interface-only specifications.
Their pre-existing assumptions remain explicit; they are outside the strict
checker/certified-producer closure and are not counted as checked implementations.

## Shared toolchain

The documented toolchain is [F*](https://github.com/FStarLang/FStar)
`v2026.10.25` (Windows x64). The proof-checker harness builds and installs
Z3 from this checkout before verification or testing. F* and Pulse use
the installed `build\install\bin\z3.exe`, not F*'s historical Z3 4.13.3
backend or an executable found incidentally on `PATH`. The harness reads
the installed version and supplies F*'s matching `--z3version` option;
the version check remains enabled.

From a Windows C++20 developer PowerShell, build and test both the native
checker and the in-memory Pulse checkers:

```powershell
.\tools\build_ocaml_checker.ps1 -RunTests
```

`-RunTests` selects the full scope: every module and test registered in
`tools/checker_modules.json` is verified, then the native bridge, CLI, and
(with `-BuildCherry`) Cherry tests run. Without it, the build verifies only
the registered production modules in F*'s `--dep full` closure of the
extracted checker modules, extracts and links the checker, and builds no test
code. `-ReportDir <dir>` writes `scope-ocaml.json` and `scope-cherry.json`
with the source revision, scope, and selected modules.

Verification schedules the selected files from F*'s checked dependency graph,
with at most four concurrent F* processes. Clients can use a checked interface
while its implementation is verified independently; all required local
implementations must pass before extraction. Definitions used by concrete
normalization remain transparent in interfaces, with soundness proofs in the
implementations. Set `-VerificationJobs 1` (Cherry: `--verification-jobs 1`)
for serial interface-safe batching, or lower the worker count on machines with
limited memory. F* still validates checked caches against source and dependency
changes; strict warnings and SMT resource limits are unchanged. Cherry's
alternate implementations are verified separately from their defaults.

The Windows installation is local to the build directory. The native
OCaml producer is separately built and installed in WSL, then linked
from that installation. See [build options and prerequisites](docs/OCAML_CHECKER_REPORT.md#build-status-and-trust-boundary).

### Certified arena rewrite pilot

`glue/arena/Z3.Arena.Protocol.fst`, the Basic/Arith/Bv rewriter modules and
`glue/arena/Z3.Arena.RewriterTests.fst` began as a standalone four-rule development, independent of
the legacy checker model contracts. The initial theory modules provide certified
`reduce` producers for Boolean double negation, binary Int/Real zero
elimination, positive-coefficient Int bound rounding and full-width BV
extraction. Return refinements establish checked construction plans, with ghost
realization specifying the resulting term. The arithmetic producer computes
the rounded bound using proved-safe machine arithmetic; the separate checker
validates exact boundary certificates with proved-safe Int64 products.

The pilot uses **F* v2026.12.06, Custard's direct C backend**, rather than the
older OCaml/Cherry pins above. The checked-in, runtime-free C and its provenance
are in `src\ast\arena\generated`. Each theory has its own C/header unit;
shared record layouts are validated and mutable global initialization is
rejected. Generated files compile as C11. Normal Z3 builds require no F* installation;
CMake checks that the source, regression and generated-file hashes agree.
With that F* release available, regenerate using an explicit checkout-built
SMT backend:

```powershell
python fstar\tools\build_arena_pilot.py --fstar C:\fstar\fstar\bin\fstar.exe --smt build\z3.exe --build-dir build\arena-pilot
```

Add `--check` to verify all registered producer/proof/test modules and require byte-identical regenerated
C/header files without updating them. The script also runs in Linux/WSL with
native paths; this pilot was validated with Linux AArch64 F* and the Windows
ARM64 checkout Z3 through WSL interop. Its build directory retains
`verification.log`; provenance records the compiler/backend versions and hashes.
The modules have their own verification entry point, not the native proof
checker's OCaml extraction manifest.

`arena::arena_rewriter` registers certified Basic/Arith/Bv adapters by default
and a certified Seq adapter when the sequence family is installed,
in a separate family-indexed registry. It tries certified reduction before
native reduction and never invokes the native reducer after certified success.
Failed certified attempts roll back their scratch allocations before fallback.
Uncovered rewrites remain native and uncertified. Extend the F* theory modules
to port further rules; register additional families with
`register_certified_plugin`, and remove native fallback only when fully ported.
Accepted steps use the source application's declaration name as the symbol in
the existing deferred, node-local proof journal; internal rule IDs need no
proof-label name mapping. The arena unit tests exercise producers, checker
mutations, dispatch/fallback bypass, index reuse, rollback and proof extraction.

The F* proofs cover local matching/guards and the associated value identities.
Faithful C++ marshaling, construction-plan interpretation, arena mutation,
proof reconstruction, extraction and
compilation remain explicit trust boundaries; this is not whole-arena
verification or certification of arbitrary symbol-annotated proof leaves.
See the certified-pilot section of `Arena.md` for exact coverage.
The completed planned BV expansion is tracked in `ArenaCertified.md`: 586
direct certified applications pass, with native fallback retained for unported
patterns. This is not complete parity with every legacy BV rewrite.
The BV producer filters candidate plans through an independent applicability
checker whose soundness theorem connects the source and interpreted plan for
every faithful valuation. Uncertified candidates return failure. The semantic
proof and certificate modules are verified before the producers and included
in provenance; their ghost definitions are erased during C extraction.
Certificate proofs are split into the snapshot/plan model, common projections,
extra rule proofs, extended rule proofs, and a public certificate facade.
The generator verifies these bottom-up using F*'s checked-module cache, records
per-module wall times, and saves individual SMT query statistics in
`verification.log`. Unchanged valid modules are reused; changing a rule-group
proof does not require reproving unrelated groups or the semantic library.

The generated BV arithmetic reducer also handles binary multiplication by
`ALL` in either operand order when the width exceeds one, using the existing
unary NEG plan. Its independent certificate follows from modular arithmetic
(`mul_ones_negation`); it adds no plan kind or semantic assumption. Width-one
identity behavior is retained. N-ary coefficient normalization is still native
fallback, so `ArenaCertified.md` records this as partial producer coverage,
separately from full-schema producer ticks and checked-proof replay counts.

The sequence producer (`glue/arena/seq/Z3.Arena.Seq.Rewriter.*`) follows
`lean/Z3SeqProofs/SeqRewriter.lean`'s pointwise language interpretation for
regex union/intersection/complement and its list-based sequence semantics.
The first batch certifies 18 schemas: unary/empty sequence concatenation,
empty/unit length, empty/full
regex Boolean laws, idempotence, double complement, and trivial differences.
Sequence laws hold for arbitrary element types; regex proofs hold at every
word under a faithful membership valuation. The snapshot's `width` field
carries opaque sort identity for sequence/regex nodes, not a length or a BV
width. The checker requires matching sort identities and connected child IDs.
Its mutation controls reject wrong targets, constants, sorts, arities,
parameters and disconnected snapshots. Native n-ary normalization, literal
lengths other than empty, regex concatenation with two operands, and closure,
range and derivative rules retain native fallback. Unary regex constructors
remain uncertified because arena import rejects their left-associative
declarations at unary arity. See the sequence batch
table in `ArenaCertified.md`; certified producers do not imply that the
independent Pulse proof-leaf checker can replay their extracted proofs.

### Standalone Cherry checker

The native checker also has a **Cherry-generated C kernel and C++ frontend**,
with no OCaml runtime or OCaml bindings. It extracts the same
`Z3.Native.Proof` marshaler, document checker, and sort-indexed datatype checker.
The handwritten C++ foreign adapter supplies Z3 handles and candidate proof
metadata; it cannot construct checked facts. Both executables link static Z3
and solve, marshal, and check in process. Their input options, incremental
protocol, diagnostics, and exit codes are the same.

Cherry currently requires **Linux x86-64 or AArch64, GCC/G++ 15+**, and a
Cherry-capable F*. CI pins **nightly-2026-10-30**, commit
`c68959fe1f070cd66a5ed2e92965185505f109ce`, separately from the OCaml verifier.
`tools/checker_modules.json` supplies the dependency-ordered shared module and
test lists to both build paths. Its `cherry_modules` list names Cherry-only
implementations, such as `util/Z3.Util.IdTable-c.cherry.fst` (the proof-id caches as
immutable arrays instead of `util/Z3.Util.IdTable.fst`'s binary trie), which F* selects
over the default implementation when generating Cherry code. Every source is
verified before extraction; the installed checkout Z3 is explicitly selected as
the SMT backend.

To add Cherry to the existing Windows/WSL or Linux build, pass
`-BuildCherry -CherryFstarExe <Linux-path-to-fstar.exe>` to
`tools/build_ocaml_checker.ps1`. On Windows, this is a WSL executable path;
use `-WslDistribution Ubuntu` when necessary. The second executable is
`<WslBuildDir>/cherry/checker`. `-RunTests` exercises both backends.

A Cherry-only Linux build does not require opam or OCaml. After installing
static Z3 from this checkout, run:

```sh
python3 fstar/tools/build_cherry_checker.py \
  --fstar /path/to/fstar/bin/fstar.exe \
  --z3-install /path/to/z3/install \
  --build-dir /path/to/cherry-checker --run-tests
/path/to/cherry-checker/checker --stats input.smt2
```

Without `--run-tests`, only the dependency closure of `glue/native/Z3.Native.Cherry.fst` is
verified and no Cherry test executable is built.

The installed prefix must contain `bin/z3`, `include/z3.h`, and `lib/libz3.a`.
Use `--sanitize` for an ASan/UBSan build. The generated kernel retains Cherry
debug checks and guaranteed tail calls; neither verification nor runtime
safety checks are disabled. `Z3.Native.CherryTests` and native bridge tests exercise
accepted, unsupported, and malformed proof documents, including mismatched
original assertions. The shared CLI suite covers batch and interactive
checking, clause proofs, datatypes, arrays, bit-vectors, exact arithmetic,
timeouts, diagnostics, and input errors.

The datatype shape witness uses a non-erased Boolean carrier to avoid a
reproduced nightly compiler bug in reference-counting unit-valued closures,
reported as **FStarLang/FStar#4783**. The inhabitance algorithm and all its
proof obligations remain verified.

### GitHub Actions workflows

Two independent workflows build from the same pinned toolchains
(`.github/scripts/install-pulse-checker-toolchains.sh`, F* `v2026.10.25` and
OCaml `5.3.0` for the OCaml executable, the separately pinned nightly and
GCC/G++ 15 for Cherry). Both run on pushes and pull requests changing
`fstar/**`, their own workflow file, or that script; the checker-only build
also runs for changes to `pulse-checker-regressions.yml`, which consumes its
artifacts. Both also run after a successful default-branch **Nightly Build**,
and on manual dispatch. Neither waits for the other, so a failing test or
specification module cannot delay the checker packages.

**Build Pulse native checkers** (`.github/workflows/pulse-checker-build.yml`)
is the checker-only build. It builds and installs that checkout's Z3 and runs
`build_ocaml_checker.ps1 -BuildCherry` without `-RunTests`. F* verifies only
the registered production modules in its own dependency closure of the
checker roots: every extracted OCaml module, `glue/native/Z3.Native.Api.fsti` (implemented by
the OCaml runtime), and `glue/native/Z3.Native.Cherry.fst`. Dependencies are verified before
erasure, including ghost-only modules; a repository module in that closure
that is not a registered production module fails both workflows. The build
then extracts and links both executables, packages them, and smoke-tests
each package in a clean environment. It does **not** verify the `tests`
list (the F*/Pulse regressions, Root and power specifications, and in-memory
Pulse checkers), production modules outside the executable closure,
`Z3.Native.CherryTests`, or the native bridge and
CLI tests. F* and enabled OCaml compiler warnings fail the build. The OCaml
checker is extracted in one whole-program Custard run
(`--codegen OCaml --custard_split`) with the closure's implementation modules
as entries (the full workflow keeps every registered production module as an
entry), and linked in `ocamldep -sort` order; a call outside a
refinement's domain raises `Match_failure` rather than returning a value.

**Verify all Pulse checker files** (`.github/workflows/pulse-checker-full.yml`)
runs OCaml and Cherry verification in parallel jobs: the OCaml job uses
`build_ocaml_checker.ps1 -RunTests`, and the Cherry job uses
`build_cherry_checker.py --run-tests`. On both pinned F*
versions it verifies every module and test registered in
`tools/checker_modules.json` (plus `Z3.Native.Cherry` and `Z3.Native.CherryTests` for Cherry),
then extracts every registered production module as before, links the same
modules as the checker-only build, and runs the native bridge,
CLI, and Cherry test suites. Both jobs build their own checkout Z3 and retain
the existing verification limits. A failure in one backend does not cancel
the other. The **verify** check requires both jobs to pass and combines their
reports as **`pulse-checker-full-report`**, with a subdirectory per backend
containing `source.json`, `build.json`, the scope report, and the log.
The individual backend reports are also retained. It never uploads checker
packages and has no write permission.

The checker-only build also runs after a successful default-branch
**Nightly Build**, building that nightly's exact source commit rather than
the latest branch tip. On success, an isolated publication job attaches both
checker tarballs and their SHA-256 files to the GitHub release tagged
**`Nightly`**. Publication is serialized with the nightly deploy and skipped
explicitly if that release has advanced to a different commit. The full
workflow verifies the same nightly commit but publishes nothing. PR, push,
and manual builds never modify the release.

Successful checker-only builds upload **`pulse-checker-ocaml-linux-x86_64`**,
**`pulse-checker-cherry-linux-x86_64`**, and **`pulse-checker-build-report`**.
Each checker artifact contains a checksummed `.tar.gz` with an executable `checker`,
build/toolchain metadata, runtime-library dependencies, licenses, and usage
instructions. Extract the tarball to preserve executable permissions.
Neither executable needs a build-time F* or OCaml installation, an external
`z3`, or Python to run. Standard Linux shared libraries are still required;
the OCaml binary also requires `libgmp.so.10`. Both packages are smoke-tested
with a clean environment. Reports contain `build.json` with `mode` (`checker`
or `full`) and the exit code, plus scope reports listing the selected and
unselected registered modules. The checker-only report includes both
`scope-ocaml.json` and `scope-cherry.json`; the full report keeps them in
separate backend subdirectories. A
checker-only report never claims test coverage; identical executables from
the two workflows still have different verified scopes.

Either workflow can be started manually, for example
`gh workflow run pulse-checker-build.yml --ref <branch>` or
`gh workflow run pulse-checker-full.yml --ref <branch>`. The check name
**Build Pulse native checkers / build** is unchanged, so a branch-protection
rule naming it keeps applying to the checker-only build. Requiring the new
**Verify all Pulse checker files / verify** check is a repository setting for
an administrator.

Successful checker-only builds trigger **Pulse verification and native checker regressions**
(`.github/workflows/pulse-checker-regressions.yml`) through `workflow_run`.
It downloads the packages and build report from that exact build run and
checks out the source revision recorded in the build artifact, including for
nightly-triggered builds; it does not rebuild Z3, F*, or either checker.
The consumer has only read permissions, including for PR builds, and no secrets
are passed to the downloaded executables. Failed or cancelled builds do not
start regression jobs. The regression workflow must be on the default branch
for GitHub to deliver the completion trigger. For a manual regression run,
provide the successful producer's `build_run_id` along with any corpus or
timeout overrides. Automatic runs use the default regression settings.

The first regression job downloads the OCaml package and reruns the CLI suite.
A second job downloads the Cherry package from the same build, reruns
the CLI suite without installing build toolchains, then replays the same
z3test commit and the **identical 225/285 sampled inputs, 300 fixed QF_BV inputs,
and 25 QF_FF inputs**
from the OCaml report artifact. It does not download the Zenodo archives again.
Cherry coverage and timing reports are published separately.
These executables run the extracted F* document-checker kernel; the
in-memory Pulse checker regressions are verified by the full workflow,
not substituted for the document-checker CLI.

The first default corpus is every `.smt2` file recursively under
`Z3Prover/z3test`'s `regressions/proofs`, including the optional larger
`lean/real` input. Dispatch inputs select the corpus ref/directory, sorted
case cap (zero means all), solver timeout, whole-case timeout, and total
test budget. Manifest `.txt` lists and saved `.proof` objects are not
executed. Inputs are passed unchanged to the native API, which checks the
parsed final assertion set, not an incremental sequence of commands.

The same job also evaluates two freshly sampled SMT-LIB cohorts:
**225 inputs**, with **25 UNSAT-annotated benchmarks per logic** for QF_UF,
QF_AX, QF_LIA, QF_LRA, QF_IDL, QF_UFLIA, QF_AUFLIA, AUFLIA, and UFLIA;
and **285 extended inputs**, with 25 each for **QF_DT, QF_NIA, UF,
QF_UFBV, QF_UFDT, QF_ABV, QF_AUFBV, QF_UFLRA, QF_NRA,
UFDT, and UFDTLIA** plus **all 10 UNSAT-annotated UFLRA inputs**.
UFLRA has only 15 benchmarks total; its five SAT-annotated inputs are not
certificate examples. QF_LIRA is omitted because the pinned archive supplies
only two eligible UNSAT inputs under the size limit. QF_UFDTLIA is omitted
because its archive contains only unknown-annotated inputs.
CI skips QF_BV during archive sampling because its large archive repeatedly
times out; a separate fixed QF_BV cohort is checked out from z3test instead.
The existing manifests in `Z3Prover/z3test/regressions/smtlib-sample`
and `fstar/benchmarks/smtlib-sample` now supply the archive URLs, pinned
SHA-256 hashes, compressed sizes, and required counts, not the CI input
lists. A manually selected `z3test_ref` must contain its source manifest.
The checked-in fixed cohorts remain available for local regression replay.
Both sampled cohorts come from the SMT-LIB 2025 non-incremental release,
[Zenodo record 16740866](https://zenodo.org/records/16740866), licensed
CC BY 4.0. Original authorship, source, and license metadata are preserved
inside each unchanged benchmark.

`tools/sample_checker_benchmarks.py` downloads and verifies one archive at
a time, streams decompression without unpacking the complete corpus, and
keeps only the requested number of candidates in memory. Eligible inputs
are regular UNSAT-annotated `.smt2` members of at most 256 KiB. Independently
per logic, selection takes the lowest SHA-256 priorities of
`seed NUL logic NUL relative-POSIX-path`. This is pseudorandom sampling
without replacement, independent of archive traversal order, and does not
select by solver or checker outcome. It is stratified by logic, not by
benchmark family. Unsafe paths, links, duplicates, incorrect archive
hashes, and insufficient eligible populations fail preparation explicitly.

The default seed is `github.run_id`: new runs use different seeds, while
rerunning the same workflow run retains its seed. Dispatch input
`smtlib_sample_seed` reproduces a recorded selection against the same archive
configuration and sampler. UFLRA necessarily remains the same ten inputs. The two
cohorts retain their separate execution/diagnostic budgets and require
exactly 225/285 manifested inputs; `max_cases` does not truncate them.
The extended cohort remains independent of the external z3test checkout.
Each report artifact includes `inputs/` with the selected original files
and manifest, the seed, source-manifest hash, archive/member provenance,
input SHA-256 hashes, and `sampling.log`. The harness verifies exact
manifest membership and every input hash before executing any case.

A fixed **300-input QF_BV cohort** comes from the checked-out z3test's
`regressions/smtlib-qfbv` directory. All inputs retain their upstream UNSAT
annotations and original bytes, are at most **8 KiB**, and have distinct hashes.
They were selected once from the pinned SMT-LIB 2025 QF_BV archive using the
lowest SHA-256 priorities with fixed seed `pulse-qfbv-300-v1`, without using
solver or checker results. The manifest records the archive provenance, size
bound, member paths, and every input hash. Both backends replay the same fixed
300 files; neither downloads QF_BV from Zenodo in CI. These inputs are not
rotated by `smtlib_sample_seed` or truncated by `max_cases`. A manual
`z3test_ref` must include this directory. The cohort has a separate
`qfbv_total_timeout_seconds` execution budget.

A separate **25-input QF_FF cohort** uses the checked-out z3test's
`regressions/finite_field/test_qfff.py` generator and exhaustive small-field
oracle. It selects five distinct UNSAT formulas for each prime 2, 3, 5, 7,
and 17, covering the generator's field arithmetic, bitsums, conditionals,
equalities, disequalities, and Boolean combinations. Selection uses the
same recorded run seed, not solver or checker results. Generation fails
if it cannot supply every case. Its manifest records the z3test revision,
generator hash, moduli, and individual input hashes. Both backends run
these exact inputs with the normal certificate harness; unsupported proof
steps remain visible as PARTIAL rather than solver-only passes.
The `qfff/` report includes generated inputs, provenance, per-case logs,
coverage, timings, and separate diagnostics. Dispatch input
`qfff_total_timeout_seconds` controls its execution budget (default 600
seconds); the other per-case limits are shared with the existing cohorts.

This is a normal GitHub-hosted Actions job, not a gh-aw agent job with a
network allowlist. `permissions: contents: read` limits GitHub API access,
not public outbound HTTPS; anonymous Zenodo downloads need no additional
token permission. The pinned archives total about 4.17 GB compressed per
run. Preparation has a separate 30-minute limit for each cohort; archive
downloads are bounded and retried, and each archive is removed after
sampling. Zenodo may still be unavailable or rate-limit a runner, in which
case the workflow reports a sampling failure rather than silently reusing
the fixed cohort.

For environments that cannot reach Zenodo, an alternative preparation
step can sample from a larger checksummed snapshot hosted in z3test, a
GitHub Release, or a pre-provisioned runner cache. Refresh that pool
separately, record its version and the seed, and produce the same input
manifest for the existing validation/diagnostic steps. The pool must be
larger than the per-run cohort: drawing 25 out of the same 25 files changes
only execution order, not benchmark coverage.

The bundled UF regression cohort includes five `misc/set*.smt2` inputs
declaring an uninterpreted sort named `Set`. The shared parser removes
obsolete built-in sort aliases when `set-logic` follows API context
initialization, leaving this name available under UF. All five previously
failing inputs certify as `ACCEPT`; regressions cover native batch and
interactive checking.

The job summary and downloadable report artifact record resolved producer
and corpus commits, build/test outcomes, build and per-case wall time,
available solve/marshal/check timings, and explicit outcome rates.
`ACCEPT` alone counts as proof-checking success; `PARTIAL`, `REJECT`,
`SAT`, unknowns, timeouts, and process errors remain separate categories.
The report is a coverage measurement, not a pass rate for z3test's other
proof backends. Pulse modules are verified by the full workflow, but the
executable benchmarked on the corpus uses the extracted F* kernel,
**not linked Pulse code**.
Build/self-test failures and checker errors/crashes/protocol mismatches
fail the job; unsupported proofs and timeouts are reported without failing
this coverage-measurement job. In particular, checker exit code 1 with `REJECT`
and exit code 3 with `PARTIAL n` are non-fatal coverage outcomes, not successful
proof checks. The harness still exits nonzero for infrastructure/protocol errors
or unfinished manifested cohorts; its exit code is not ignored.
The corpus step also has a 35-minute CI
limit, independent of the configurable budget. Always-run reporting/upload
steps preserve available results and build logs on failure.
After coverage measurement, a separately budgeted diagnostic pass replays
only `PARTIAL` and `REJECT` cases with `--diagnostics`. It does not change
the original verdicts or case timings. Reports rank remaining rule/fingerprint
families by sole-family proofs blocked, then affected proofs and obligation
counts; only replays matching the original verdict and pending count
contribute. Raw replay logs and `diagnostics.jsonl` retain timeouts,
nonmatching results, and diagnostic errors separately. Each corpus has a
900-second diagnostic budget and twice its original whole-case timeout.
The SMT-LIB sample has its own report, per-logic outcome counts, input
manifest, raw logs, and phase timings under the artifact's `smtlib-sample/`
directory. It uses the same configurable solver and whole-case timeouts,
a 4 GiB address-space limit, and a separate default 3,600-second execution
budget (`smtlib_total_timeout_seconds`), with a 65-minute CI step limit.
An incomplete manifest-driven sample run fails the job; unsupported
proofs and timeouts still remain explicit coverage outcomes. The sample
step runs even if the earlier proof-corpus execution fails, provided the
build and corpus checkout succeeded.

For a local Linux build, activate an OCaml 5.3.0 opam switch with
`ocamlfind` and `zarith`, then run the same harness with `pwsh`,
`-FstarExe /path/to/fstar.exe`, `-OpamSwitch <switch>`, and `-RunTests`.
On Linux, `-Z3WindowsBuildDir` names the local CMake build directory and
`-WslBuildDir` names the local checker output directory; WSL is not used.
That one Z3 installation supplies both the verifier and the native link.

After the harness has installed Z3, a standalone module can use it explicitly:

```powershell
$z3 = Join-Path (Resolve-Path '..') 'build\install\bin\z3.exe'
$version = [regex]::Match((& $z3 -version), 'Z3 version (\d+\.\d+\.\d+)').Groups[1].Value
C:\fstar\fstar\bin\fstar.exe --smt $z3 --z3version $version --include $PWD ast/Z3.Ast.Syntax.fst
```

Consult each report for its verification results, assumptions, and scope.
In particular, [`theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti`](theories/arith/nonlinear/Z3.Arith.Nonlinear.Semantics.fsti) uses nine explicitly
labeled real-analysis assumptions about `exp`/`log`/`sin`/`cos`/`atan2`;
see the [non-linear arithmetic report](docs/NL_ARITH_REPORT.md).
[`glue/native/Z3.Native.Api.fsti`](glue/native/Z3.Native.Api.fsti) separately declares the foreign Z3 API
boundary; its implementation is trusted native interoperability, not an
arithmetic or proof-validity axiom. The [arithmetic certificate
report](ARITHMETIC_CERTIFICATE_REPORT.md) documents the remaining
semantic-model contract limitation; the current checker is not an
unconditional end-to-end SMT-LIB soundness proof.
