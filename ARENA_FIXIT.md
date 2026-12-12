# Arena fix-it audit

Date: 2026-12-10. Scope: the current worktree, including uncommitted changes,
not just the committed branch. Source HEAD at inspection:
`9ff841cbcad0dc1a92b8b60ef9620fafbe7d7de1`.

## Current fix tracker (2026-12-11)

P1 implementation baseline: `4f19a2bb8` (`arena`); the F6/F11 follow-up below
records subsequent fixes. This tracker and the implementation follow-ups
supersede the original audit's implementation status and delivery order; the
original findings remain as evidence of the pre-fix state.

**P1 status:** F1, F2, F3 and F5 have implementation fixes and regression
coverage for the reported paths. F7 has a strict **bounded Bool/BV** admission
gate, not general native solve-eqs/drop admission. F10 has quality metrics,
regression gates and an external-reference adapter, not a completed full-corpus
or SeaHorn campaign. Preserve those coverage boundaries when tracking closure.

### Remaining P2 queue

F6 is fixed and F11's blocking gates are implemented and locally validated.
F9 is partially addressed by the P1 work.
The remaining implementation order is **F4, F8 and the remaining F9 contracts**.

| Order | Finding | Status | Delivered change / remaining closure check |
|---|---|---|---|
| 1 | **F6: rejected-trial payload retention** | Fixed; native regressions pass | Undo deletes abandoned versions and their `seed`/`cached` formula, proof and dependency payloads. Null ledger slots preserve fresh IDs and fail-closed lookup without rescanning old tombstones. Repeated 64-assertion rejection/rollback tests verify stable payload reference counts; nested scopes, failed reductions, published outputs and existing graph/proof/model checks remain covered. The pointer-sized ID ledger intentionally still grows. |
| Parallel | **F11: blocking sanitizer smoke** | Implemented; instrumented smoke passes | `arena-quality.yml` has separate fatal ASan/UBSan matrix jobs, five explicit arena suites, two test workers, a ten-minute smoke bound and always-uploaded logs. Both injected diagnostic controls fail through `tee` as intended; there is no recovery or `continue-on-error`. The combined local instrumented gate passes all five suites with zero findings. The broader scheduled reporting workflow remains separate. |
| 2 | **F4: dormant users veto private rewrites** | Open; source reconfirmed | Add the persistent-session removed-root ITE regression before changing the predicate. Use query-reachable occurrences for privacy decisions without changing physical edges needed by graph safety/undo. The removed-root session must match the fresh live-query session; also cover repeated occurrences, retained definitions and pop/re-add transitions, plus the functional facade's use model. |
| 3 | **F8: runtime oracles and rollback mutants** | Open; existing checks are not a general oracle mode | Inventory derived-state owners, keys, lifetimes and restore/invalidation sites. Start recompute-and-compare checks with query reachability, dirty/current versions and shared cached-result propagation, then cover signatures/imports, assertions and drop state. A normal-build check mode must preserve decisions/output; targeted mutants at each covered restore site must be rejected, including cancellation and immediate index reuse. |
| 4 | **F9: phase cost, fixpoint and termination contracts** | Partially addressed | Fresh-arena reruns and whole-cone completion sweeps are implemented. Still needed: phase-specific fixpoint admission checks, actual whole-query cost/CNF validation for local lookahead, a recounted potential where monotonicity is promised, and exhaustion distinguished from completion. Require zero fresh-pass commits only at phases promising that property; do not impose byte-identical post-drop output or size monotonicity on deliberate expansion. |

F4 is the next focused optimization/history issue. F8 should then harden the
growing derived-state machinery before broadening optimization policy. Move the
remaining F9 work ahead of any proposal to promote/default local lookahead or
claim global monotonicity.

Source recheck for this tracker:
`assertion_bridge.cpp::undo` now releases each discarded version, and
`assertion_bridge.cpp::at` rejects null tombstones;
`basic_rewriter.cpp::single_use` still scans physical users;
`memory-safety.yml` still has nonblocking/recovering reporting paths, while
`arena-quality.yml` now adds fatal sanitizer jobs beside its existing normal gate.
`arena_bench.py` now records/checks fresh-arena output equivalence but does not
make every fresh structural change a gate failure; `normalize_query` retains
its whole-cone completion sweep, and lookahead still measures a local cone.

## F6/F11 validation follow-up (2026-12-11)

Fresh Windows Release validation: all **five named native arena suites** and
**21 Python arena tests** pass, as do executable version, basic SMT SAT/model,
Python SAT/model and help checks. F6's new rollback tests run with proofs both
off/on; repeated rejected cost trials and failed reductions also cover hash
consing off/on. Formula, proof and dependency reference counts return to their
pre-trial values; these are payload-ownership checks, not RSS measurements.
Owning published results survive rollback, while discarded IDs stay invalid.

A retained-payload mutation fails the new dependency-reference check (exit 114);
restoring deletion restores the native pass. Separately, real ASan and UBSan
bounds-error probes both produce fatal diagnostics and nonzero pipeline status.
The workflow YAML parses, and all 15 expanded shell steps pass `bash -n`.
Enabling Debug assertions exposed two fixture preconditions: the DAG-comparison
test now registers theory plugins before constructing a rewrite builder, and
binding-only API checks use proof-disabled rewriters while keeping the other
proof-enabled checks intact.
Fresh Linux GCC Debug validation with combined ASan/UBSan, fatal diagnostics
and leak detection passes all **five named arena suites**, with **zero sanitizer
findings** (64.6 seconds in this run). The result is recorded in
`build-sanitizers\z3agent.db`, with raw output in
`build-sanitizers\arena-sanitizer.log`. This is a local combined-instrumentation
run; no hosted matrix run or full sanitized unit-suite run is claimed here.

## P1 implementation follow-up (2026-12-11)

The findings below retain the original audit as a historical baseline. The P1
implementation now has these repairs and explicit admission boundaries:

| Item | Implementation and regression gate |
|---|---|
| F1 | Legal binary regex-union fold; flattening alone does not repeatedly refire the star rule. Row 892's expected-error exemption is removed. Public tactic tests cover both proof/hash-consing settings, repeated alternatives and concrete-language equivalence; native tests straddle the walk budget. Fresh row 892 extraction reports PASS. |
| F2 | Default `arena_dag_aware` policy retains query-shared AC children in traversal, native arithmetic/BV normalization and the generated-reducer adapter. Whole-goal uses and normalized/cached result sharing are preserved. `arena_dag_aware=false` explicitly selects legacy flattening. Fan and shared-prefix sum/product tests check linear edges, fresh re-import and equivalence in both proof/hash-consing modes. |
| F3 | Structural signature indexes replace Boolean membership/complement/coverage/absorption scans and BV monomial scans, retaining equality checks on hash collisions and cancellation. Native tests exercise actual 1,000/10,000/100,000-operand junctions, sums and products with comparison-count bounds, plus distinct equivalent rows. |
| F5 | Dirty ancestor flags coalesce immutable congruence snapshots until a consumed version boundary. Native normalization uses a changed-user/new-cone worklist and a whole-cone completion sweep. Proof endpoints, old versions and rollback are tested in both proof modes; ancestor/child-version/history/undo/normalization counters are exposed. |
| F7 | An opt-in native lifecycle exporter and independent finite Bool/BV strict checker bind complete inputs/outputs, type-check/replay events and exhaustively discharge admitted equalities. Native identity/actual-rewrite exports, corruption cases and reverse-order reconstruction claims are checked separately from PARTIAL replay. The native adapter fails closed on asserted replacements and drops without reconstruction evidence; general solve-eqs/drop admission, arithmetic/binders and SeaHorn-format interoperability are not claimed. |
| F10 | Benchmark JSONL includes occurrence edges, width-weighted BV estimates, bounded optional CNF metrics, isolated-worker peak memory, native high-water/cost counters, input/library/options hashes, seeded equivalence checks and fresh-arena reruns. `--gate-quality` detects the original fan regression. Pinned same-rule external-output manifests distinguish unsupported overlap, policy differences, representation differences and semantic failures. A blocking arena CI gate runs the native and Python regressions. |

Fresh Release CMake/Ninja build: solver, test-z3, libz3 and
`build_z3_python_bindings`; checkout DLL explicitly selected. The default native
suite passed **152/152**. Focused native suites, **21/21** source-rooted Python
tests and all three seeded benchmark CLI smoke inputs also passed, with zero
unverified equivalence checks. The follow-up does not reuse the original audit's stale
binaries or turn historical PARTIAL replay into ACCEPT.

Deterministic fan results from the new harness (8-bit sums):

| N | Input edges | DAG-aware output edges |
|---|---:|---:|
| 32 | 128 | 128 |
| 64 | 256 | 256 |
| 128 | 512 | 512 |
| 256 | 1,024 | 1,024 |

The explicit legacy-flat control at N=32 still produces 1,088 edges and is
flagged for edge/gate growth despite semantic equivalence. Both solver seeds
0 and 1 discharged all five comparison paths for these measurements.
At 100,000 operands the combined Boolean/sum/product test used 3,040,423
structural comparison pairs (bounded sorting, not a quadratic monomial scan).
Rewriting 512 independent children below a 256-node chain recorded 257
ancestor invalidations and 768 child-version entries, in either proof mode.
A 600-link normalization chain took 1,202 reducer visits.

These are bounded regression/admission gates, **not** a full pinned-corpus,
SeaHorn differential, sanitizer or F*/Pulse verification campaign. The worker
peak memory includes all comparison runs; it is not mislabelled as arena-only
memory. P2 findings and broader admission coverage remain separate work.

## Executive assessment (original audit)

The arena has substantial working infrastructure: reversible graph mutations,
rollback-safe import memoization, immutable term versions, native proof
extraction, generated verified producers for subsets of three theories, and
scoped equation solving with model reconstruction. It is not yet a generally
DAG-cost-aware rewrite engine, and its assurance is much stronger for local
equalities than for optimization quality, lifecycle behavior, and scaling.

The most urgent work is to fix a reproduced regex exception, stop shared-term
flattening from expanding edge count quadratically, and remove quadratic scans
over wide Boolean nodes. Passing equivalence checks and counting output nodes
does not catch the latter two failures. This directly confirms the central
warning in Arie's assurance document.

This audit found no new counterexample to rewrite equivalence. That is not a
soundness certification. Findings below explicitly distinguish reproduced
behavior, source-derived defects/risks, and missing assurance or feature work.
This audit changes only this report; pre-existing worktree edits are untouched.
Implementation fixes are proposed, not applied.

## Reference interpretation

Inputs used:

| Input | Audit use |
|---|---|
| `arie-mail.txt` | Lifecycle checks must catch semantically harmless misuse; `x` detects resurrection; `w` requires a reconstruction trail; prioritize adversarial workloads. |
| `arena-z3-share.md`, sections 1-4 | A1-A13 assurance requirements, staged gates, and eight generator families. |
| `sea-arena-doc.pdf` | Readable design reference, especially sections 3-4, 7-11, 13-14 and Appendix A.9. Section 10, pp. 42-46, is the phase specification. |
| `sea-arena-doc-diff.pdf` | Highlighted changes, especially root elimination, linear equations, dropping definitions, the dying view, and incremental phases. It is a change-marked companion, not a second independent specification. |

The sources are not perfectly synchronized: the email says reconstruction is
automatic, while the readable PDF section 11.4, p. 50, still says reconstruction
is not implemented. Treat reverse-order reconstruction as the required property,
not that PDF sentence as evidence of a current Z3 omission. Z3 already implements
it. Likewise, the PDF section 13.3 explicitly excludes the complete dropping
pipeline from its zero-firing re-import claim: do not require byte-identical
post-drop output where cleanup of `true` conjuncts is expected.

The SeaHorn protocol is a useful interoperability target, not a reason to remove
Z3's proof/dependency support. A model trail alone cannot replace assertion
dependencies, proof premises, or unsat-core provenance. An adapter over the
existing immutable versions/trails is preferable to a competing justification
mechanism.

## Validation and limits (original audit)

Fresh executions against the existing local build:

| Check | Result |
|---|---|
| `build\test-z3.exe arena_rewriter arena_theory_plugins arena_seq_rewriter arena_certified_expansion rewrite_arena` | 5 suites passed, 0 failed; approximately 2.8 seconds. These suites contain many individual cases. |
| Source-rooted discovery of `examples\python\test_arena_rewriter.py` | 13 tests passed. |
| Seeded BV probes: 20 seeds x widths 1, 4, 63, 64, 65, 128 x both hash-consing settings x both lookahead settings | 480 runs; no exceptions, no semantic counterexamples, no solver unknowns, no changes on a second fresh-tactic pass. Small expressions only. |
| Actual `solve-eqs-arena` solver adapter, definition-chain lengths 4, 16, 64 at widths 1, 4, 65 | 9 SAT cases; every original assertion evaluated to true in the returned model. |
| Regex reproducer in F1 | Fails in arena; legacy simplification succeeds. |
| Shared-sum and wide-junction probes in F2/F3 | Reproduce substantial scaling problems. |
| Executable version, basic SMT solving/model, Python solving/model, command-line help | Passed with checkout library explicitly selected. |

These are **existing-build results**, not a fresh build of every current source.
The executable identifies build hash `4dd0d0be1ec33c9cba45464980c0be4ff11b5c76`,
which differs from source HEAD. Do not equate its passing tests with verification
of every current uncommitted change. Source findings cite the inspected worktree;
runtime reproductions apply to the following binaries:

```text
build\test-z3.exe SHA256
26C31F9792E8BCA040AB62DEFC08DACF60ADF2CB9A8B4D85D819EB87C0FEC98B
build\libz3.dll SHA256
711B654974AE95C33CA54762586D2ECCCF84EE366C051364BDA887560BC5481D
```

Python needed both `build\python` and an explicit checkout DLL directory.
Setting only `PYTHONPATH` initially selected an incompatible library and failed
on `Z3_set_proof_check_callback`. The measurements below use the corrected
configuration, not that failed import.

No ASan/UBSan campaign, fresh F*/Pulse verification, full corpus comparison,
SeaHorn differential, or full `/a` suite was run for this documentation audit.
Timings are single observations on a shared Windows host, not stable performance
thresholds. Structural edge counts are deterministic for the supplied workload.

## Prioritized findings (original audit)

Priority P1 means fix before expanding/defaulting the affected path; P2 means
required hardening or deliberate feature work, not an alleged unsound rewrite.

### F1 [P1, reproduced] Nested regex union escapes as a native exception

`src\ast\arena\seq_rewriter.cpp:187-210` collects the alternatives beneath a
star, then constructs `mk(OP_RE_UNION, alternatives)`. Three alternatives are
enough to violate the binary declaration: this operator is left-associative,
not declared associative. `rewrite_arena::mk_app` rejects the arity at
`src\ast\arena\rewrite_arena.cpp:1020-1024`.

Input shape: `(re.* (re.union (re.union (re.* R) Q) (re.+ V)))`, with symbolic
regex constants. In the actual Python tactic call this yielded
`OSError: [WinError -529697949] Windows Error 0xe06d7363`; legacy `simplify`
returned normally. The inner `std::invalid_argument` is not translated by the
tactic's `rewriter_exception` catch
(`src\tactic\core\arena_simplify_tactic.cpp:65`).

This is **already recorded**, not a newly discovered rule bug:
`arena_unit_tests\cases_seq.py:30-38,64-67` explicitly marks row 892 as an
expected error. The focused native suite still passes, demonstrating that a
green suite is not evidence that all advertised arena rules execute.

**Fix:** build a legal binary union fold, retaining empty/singleton handling and
the intended ordering. Add the actual public tactic reproducer, then retire the
expected failure. Keep an unexpected internal construction failure visible in
tests; do not silently treat it as successful simplification.

**Acceptance:** the three-alternative symbolic case returns normally in both
hash-consing settings and proof modes, preserves language membership, and has
no expected-failure exemption. Include nested unions with no removable wrapper,
repeated alternatives, and the walk's budget boundary.

### F2 [P1, reproduced] Shared-sum flattening still destroys DAG economy

The AST-facing traversal flattens associative operators without a fanout/cost
gate (`src\ast\arena\arena_rewriter.cpp:176-183,489-507`). The native BV
polynomial reducer independently opens every nested sum/product
(`src\ast\arena\bv_rewriter.cpp:227-293`). Merely disabling traversal
flattening is therefore not a sufficient repair. Construction hash-consing
cannot recover the lost representation: the enlarged user sums are distinct.

Workload: one N-argument 8-bit sum `s`, used in N distinct `P(s + y_i)` terms,
where `P : BV8 -> Bool` is uninterpreted. All x/y symbols are distinct. Node and
edge metrics below count the reachable exported AST DAG once per node, across
all goal assertions; an edge is an argument occurrence.

| N | Input nodes / edges | Arena nodes / edges | Arena ms | Arena with hash-consing ms | Legacy ms |
|---|---:|---:|---:|---:|---:|
| 32 | 129 / 128 | 128 / 1,088 | 31.36 | 31.30 | 17.75 |
| 64 | 257 / 256 | 256 / 4,224 | 149.32 | 148.13 | 65.23 |
| 128 | 513 / 512 | 512 / 16,640 | 825.20 | 828.26 | 251.14 |
| 256 | 1,025 / 1,024 | 1,024 / 66,048 | 5,307.57 | 5,280.40 | 992.45 |

Output edges are `N^2 + 2N`; input edges are `4N`. Both rewriters lose sharing,
so equality with legacy is not a quality oracle for this workload. At N=256,
node count misleadingly reports an improvement while edges grow 64.5-fold.

**Fix:** introduce a DAG-aware policy for copying AC children, using reachable
uses and whole-query freed/new cost. Preserve shared children when flattening
does not pay; allow a separate legacy-parity mode rather than changing output
policy invisibly. Apply the gate consistently to traversal, native polynomial
normalization, and future generated flattening rules. A later compression pass
does not prevent the intermediate expansion.

**Acceptance:** family 1 of the assurance workload includes fan, prefix, and
nested shared sums/products. Require linear representation growth for this fan
family under the DAG-aware policy, and semantic equivalence in every mode.
Reference: PDF sections 2.4, 8, 14.4; assurance A9/A11/A13.

### F3 [P1, reproduced] Wide Boolean normalization performs quadratic scans

`src\ast\arena\basic_rewriter.cpp:11-80` compares each candidate against all
previous operands for duplicates/complements, then performs further scans for
coverage and absorption. The initial duplicate pass alone is quadratic on
distinct literals; each nonidentical structural comparison also allocates its
own traversal/memo state (`rewrite_builder.cpp:39-75`).

Use `P(and(p_0,...,p_(N-1)))` with an opaque Boolean function P, so goal
construction cannot split the conjunction into separate assertions:

| N | Arena ms | Legacy ms |
|---|---:|---:|
| 1,000 | 140.24 | 0.44 |
| 2,000 | 544.71 | 0.40 |
| 4,000 | 1,952.17 | 0.55 |

All outputs retained the requested inner arity. An initial unwrapped probe was
discarded: `Goal.add(and(...))` splits the input and does not test a wide node.

**Fix:** use a structural signature/equality index for literal membership and
complements, with full equality checks on hash collisions. Bound expensive
absorption work separately. Do not key only by node handle when equivalent
arena rows may be distinct. Keep cancellation checks in long scan paths.

**Acceptance:** generator family 4 reaches actual wide nodes at 10^3, 10^4,
and eventually 10^5 operands. Gate comparison counts and memory scaling, not
just wall time. Add wide sums/products too: their monomial merging also scans
all previous terms (`bv_rewriter.cpp:280-287`).

### F4 [P2, source-derived] Dormant physical users can veto a query-private rewrite

`basic_rewriter::single_use` first checks `query_uses`, but then scans **all**
physical uses (`src\ast\arena\basic_rewriter.cpp:108-118`). `remove_root`
changes reachability without unlinking dormant rows
(`rewrite_arena.cpp:1209-1219`); `uses` enumerates physical edges
(`rewrite_arena.cpp:1193-1196`). Thus a node with one reachable user can still
be rejected as shared because a removed root's cone retains another edge.

This is exactly the distinction between physical liveness and the search's
fanout view highlighted in the email and PDF section 10.4. It does not show an
invalid equality; it can miss an optimization and make output history-dependent.

**Targeted native regression to add:** in a persistent session, add roots
`ite(c, ite(d,x,y), y)` and `P(ite(d,x,y))`, with x/y of an uninterpreted sort.
Remove the second root before rewriting. Compare with a fresh session containing
only the first root. The dormant P edge should not prevent the first root's
private-ITE merge. This exact session scenario was source-traced, not executed
in the Python probes, which expose the tactic rather than the session API.

**Fix:** define a consistent query-aware use predicate for rooted sessions,
while retaining a suitable use model for the rootless functional AST facade.
Do not globally replace physical-use counts: unlinking, rollback, and graph
safety still need all edges. Test removed roots, frozen definitions, repeated
argument occurrences, and pop/re-add transitions.

### F5 [P1 scaling risk, source-derived] Every replacement eagerly snapshots ancestors

`replace_core` walks all physical ancestors and invokes `record_ancestors`
(`rewrite_arena.cpp:1247-1272`). The latter scans the arguments of every
affected ancestor, then `record` copies its full child-version list
(`rewrite_arena.cpp:720-739,740-790`). This happens even with proofs disabled;
the immutable versions also support export and dependencies.

For W independently rewritten children of one W-argument parent, this produces
Theta(W^2) child-version entries/scans, before accounting for higher ancestors.
Deep chains similarly amplify small changes. Dormant physical ancestors are
included. This complexity follows from the implementation; it was not isolated
as a native benchmark during this audit and should not be inferred solely from
the F2 timings.

`rewrite_session::rewrite` and `solve_eqs_arena::normalize` additionally rebuild
whole postorders until unchanged
(`rewrite_session.cpp:91-114`, `solve_eqs_arena.cpp:547-588`). This favors
fixpoint completeness over efficient incremental scheduling, but compounds
long guard-chain and repeated-trial costs.

**Fix:** measure first, then batch/coalesce ancestor invalidation and create
immutable snapshots only at required version boundaries, or use compact edge
deltas. Preserve old assertion versions, proof endpoints, export correctness,
and rollback. Add dirty-node scheduling with a whole-cone completion sweep;
do not simply remove the current fixpoint loop.

**Acceptance:** report per-commit ancestor visits, child-version entries,
history/undo bytes, and normalization visits. Run independent-child wide roots,
deep shared chains, and hundreds-link guard chains with proofs both on/off.
Reference: PDF sections 10.5 and 14.7; assurance A3/A4/A11.

### F6 [P2, source-derived] Rejected trials retain assertion-version payloads

Arena rollback truncates graph/proof allocations, but assertion rollback only
marks appended versions unavailable; it never shrinks or clears `m_log`
(`src\ast\arena\assertion_bridge.cpp:36-47`,
`assertion_bridge.h:31-35,46-50`). Cost trials execute normalization and refresh
assertions (`solve_eqs_arena.cpp:243-281,335-341`), which can append versions.
Repeated rejected trials therefore retain unavailable version objects; if a
custom cost reads versions, cached expressions/proofs/dependencies may remain
pinned too.

Monotonically fresh public assertion IDs are intentional and should stay fresh.
The issue is retained payload growth, not ID reuse or evidence of resurrection.
Some existing tests intentionally observe log growth after failed reduction
(`src\test\arena_rewriter.cpp:3348-3358`).

**Fix:** distinguish the monotone ID/tombstone ledger from heavyweight available
version payloads. Release invalidated payloads when safe, or use a private
speculative version store whose rejected entries never become public. Keep
out-of-range/unavailable IDs fail-closed.

**Acceptance:** repeat rejecting cost trials and failed reductions over a large
assertion set. Compare live graph state, dependencies, use-list order, lookup
answers, next graph IDs, and retained bytes. Logical ID growth may be documented;
unbounded retained AST/proof payloads must not be hidden by that contract.

### F7 [P1 assurance gap] Existing proof support is not the requested full-run gate

The core journal has definition/replacement/congruence records
(`rewrite_arena.h:56-70`), and native extraction emits tagged `mk_rewrite`
leaves (`rewrite_arena_proof.cpp:120-129`, `proof_trace.cpp:56-59`). There is
no SeaHorn lifecycle/drop log emitted by these paths. `Arena.md` explicitly
documents the external-format omission and trusted native leaves.

The checked-in `arena_unit_tests\results.json` records 1,145 rows: 1,139 native
PASS, 4 UNSUPPORTED, 1 MISMATCH, 1 ERROR; replay records 264 ACCEPT and 876
PARTIAL, with five rows lacking replay. These are historical artifacts, **not
a fresh checker run**. The mismatch is row 279's legacy arithmetic ASHR bug,
not an arena rewrite counterexample; row 892 is F1. The test harness properly
distinguishes partial replay and expected failures, but accepts nonincreasing
pending baselines (`arena_unit_tests\test_rules.py:185-209`). Green therefore
does not mean all semantic obligations were discharged.

**Fix:** retain coverage/progress tests, and add a separate strict admission
gate: complete root/input/output binding, zero unchecked semantic obligations
for the admitted subset, and a checked reconstruction claim for drops. Start
with an identity exporter and corruption tests. Either emit the documented
SeaHorn format for both reference checkers, or explicitly specify and justify
an equivalent Z3-specific contract. An equality-only checker cannot detect
dormant-row misuse or dead-node resurrection.

**Acceptance:** A1/A8 plus negative tests for wrong sort/width/operator
translation, wrong root binding, unlogged equality, stale/reused handle, and
incorrect reconstruction order. Test export against an independently encoded
evaluator; do not compare two paths sharing the same conversion code.

### F8 [P2 assurance gap] No general runtime oracle/mutation campaign for derived state

There is already useful A2/A3 coverage: `check_invariant` checks construction
signatures, history links, use lists, query counts and cycles
(`rewrite_arena.cpp:849-980`); `test_random_undo` independently recounts query
uses (`src\test\rewrite_arena.cpp:355-407`). Other tests cover import index
reuse, cache contexts, dependency replay, cancellation, and lookahead isolation.
Do not replace this assessment with a blanket claim that caches are untested.

What is missing from the inspected interfaces is the assurance document's
ordinary runtime check mode that independently recomputes every reusable result
and derived set, and rollback mutation tests that prove each restore site is
necessary. The invariant also uses stored parent reachability when recounting
edge contributions; the independent root traversal in the test is a valuable
additional oracle, not redundant coverage.

**Fix:** inventory owner, key, lifetime, dependencies, mutation triggers and
rollback action for import/signature tables, reachable counts/list, AST result
cache and its context snapshot, proof-term materializations, assertion visibility,
and definitions/droppable closure. Add recompute-and-compare checks in a normal
build flag. Add one mutant per restore/invalidation site and demand that a
targeted generator rejects it. Compare semantic state, not cumulative attempt
counters that are intentionally not rolled back.

**Acceptance:** check mode produces the same output/decisions with extra
checking enabled; randomized operation sequences include cancellation, nested
scopes, root removal, context changes, rejected candidates and immediate index
reuse. Reference: assurance A2/A3/A6/A13; PDF sections 4.2 and 8.5.

### F9 [P2 assurance/feature gap] Fixpoint, cost and termination contracts differ by API

The usual native helper reruns the original input through a populated cache
(`src\test\arena_rewriter.cpp:98-140`). That tests cache reuse, not rewriting
the exported output in a fresh arena. The benchmark cross-runs legacy and arena
but does not perform arena-after-arena
(`scripts\arena_bench.py:162-170`). The 480 small fresh-tactic probes passed;
they do not close this harness gap.

Lookahead compares the source/result cone, not the complete query
(`lookahead_rewriter.cpp:196-203,231-239`). Replay checks cost and shape, which
is good, but local improvement can duplicate a term retained by another root.
`rewrite_session::compress_bv` does whole-root measurement and replay checks;
`solve_eqs_arena` has its own whole-query plan trials. These are three different
contracts, not one globally monotone policy.

The ordinary normalization paths rely on rewrite/step/resource limits rather
than a checked well-founded progress measure (`arena_rewriter.cpp:185-190`,
`rewrite_session.cpp:54-59,91-114`). `compress_bv` does enforce decreasing
lexicographic cost. Do not describe caps in other paths as a termination proof,
or apply a size-only monotonicity requirement to deliberately expanding modes
such as polynomial expansion.

**Fix:** add fresh-arena output reruns and whole-cone completion checks to the
gate tier, with phase-specific contracts. Introduce a verified-by-recount
potential for the new DAG-aware policy; retain explicit budgets elsewhere.
Record exhaustion separately from normal completion. Before promoting local
lookahead, compare its actual whole-query delta and bit-blast size against its
prediction. Count positive-gain commits, rejected trials, capped visits,
replay mismatches and fallbacks with clearly defined units: facade `steps`
counts uncached traversal entries, not just committed rewrites.

### F10 [P1 assurance gap] The quality harness misses the reproduced regressions

`scripts\arena_bench.py:113-126` records node count and operator inventory,
not edge count, arena peak memory, history bytes, bit-blast/CNF size or quality
counters. F2 decreases its principal size metric by one while making the
representation dramatically larger. Equivalence and cross-simplification gaps
remain useful, but cannot serve as a DAG-economy gate.

**Fix:** add argument-occurrence edges, width-weighted gate estimates, peak
native memory, allocation/history high-water marks and bit-blast/CNF metrics.
Collect arena counters through the relevant APIs, keep limits/errors explicit,
and retain build/options/input hashes. Add same-rule SeaHorn differential tests
where representations overlap; classify unsupported rules and intentional
policy differences instead of calling every textual difference a failure.

**Acceptance:** F2 must be flagged as a quality regression even though node
count falls and equivalence holds. Full-tier comparisons use the full pinned
corpus, multiple solver seeds and bounded resources; smoke samples alone cannot
justify promotion. Reference: assurance A9/A11/A12 and its small-sample warning.

### F11 [P2, confirmed configuration] Sanitizer reports are not blocking gates

Sanitizer infrastructure exists, so A10 is not absent. However,
`.github\workflows\memory-safety.yml:63-80,149-166` marks test/regression
steps `continue-on-error: true`; benchmark failures are also swallowed.
UBSan uses recovery mode and both jobs collect logs for reporting. This is
reporting, not the mandatory failing smoke gate requested by the assurance plan.

**Fix:** add a bounded arena-specific ASan/UBSan gate with explicit arena test
names, fail-on-diagnostic behavior, preserved pipeline exit status, and no
continue-on-error. Keep a separate best-effort reporting campaign if useful.
Include generator cases and cancellation/rollback paths, not only local rule
fixtures. This audit did not execute sanitizers or inspect a live CI run.

## Section 10 phase audit (original audit)

| Reference mechanism | Current Z3 status and next action |
|---|---|
| Root constants/literals, written definitions, compound terms | Present through solve-eqs plugins and iterative reduction. Keep definition/assertion provenance explicit. `solve_eqs_plugin.cpp:17-46`; `solve_eqs_arena.cpp:590-602`. |
| Costed orientations and acyclic batches | Present, including SCC analysis, speculative trials and replay-cost comparison. Extend scaling and rejected-trial memory checks rather than reimplementing selection. `solve_eqs_arena.cpp:170-373`. |
| BV solved forms | Present, including odd-coefficient inversion; the unit suite exercises widths 1/4/65 and rejects even-coefficient inversions. Not evidence of a general integer/real linear solver. `solve_eqs_plugin.cpp:49-150`; `src\test\arena_rewriter.cpp:3210-3344`. |
| Joint `lin-eqs` sharing optimization, PDF 10.2 | No separate batch linear-equation sharing phase in the inspected reducer/session. Local polynomial normalization and BV isolation are not this algorithm. Implement only with a whole-query cost gate and independent linear-form checks. |
| Dropping and reverse-order reconstruction, PDF 10.3 | Present: retain freezes definition versions and removes their roots; exports feed the normal model trail. Nine adapter-chain probes passed. Expand to forests, interdependent retained/drop sets, frozen symbols, assumptions, and incremental replay. `assertion_bridge.cpp:88-100`; `solve_eqs_arena.cpp:377-408,510-539`; `src\ast\simplifiers\solve_eqs_arena.h:41-79`. |
| Dying view, PDF 10.4 | Retaining a definition removes its arena root, so active query counts already exclude its cone unless used elsewhere. Do not mechanically add a duplicate dying bitmap. Audit every physical-use reader against this view, starting with F4, and retained-output cost policy against active-query cost. |
| Incremental phases plus final whole-cone check, PDF 10.5 | Current code repeatedly scans whole cones. This avoids needing SeaHorn's exact wake-table mechanism but does not scale like it. Optimize only with the whole-cone oracle retained, including transitions that leave and reenter a fanout range. |
| Termination, PDF 10.6 | Cost compression has decreasing cost; normalization and compound-term phase cycling still need an explicit progress/budget contract. A cap failure must be observable, not counted as successful full effort. |

## A1-A13 assurance scorecard (original audit)

"Partial" means useful mechanisms exist, not that an audit run established the
complete property. Proposed gates are separate from implementation correctness.

| Check | Assessment | Work to close it |
|---|---|---|
| A1 dual-checked certificate | Partial, different proof ecosystem | Strict complete-run binding and reconstruction contract; no pending leaves in admitted subset; optional SeaHorn adapter. |
| A2 per-cache oracle | Partial | Runtime recomputation inventory and flag, including AST cache contexts and definition/drop state. |
| A3 arena-wide verification | Substantial core checks | Independent root reachability and all derived-set oracles in check mode; history/potential accounting. |
| A4 fixpoint gate | Partial | Fresh-arena output reruns, zero committed firings where promised, whole-cone phase completion. |
| A5 checked termination | Partial | Policy-specific potential; explicitly budgeted expanding modes. |
| A6 rollback mutants | Missing systematic campaign in inspected tests | One mutant per restore/invalidation site and a killing workload. |
| A7 original-model validation | Implemented/tested in selected cases | Run on every SAT gate case, including actual adapter, assumptions and incrementality. |
| A8 independent converters/evaluators | Partial | Independent input/output binding evaluator and conversion mutations. |
| A9 quality counters as gates | Partial | Edge/gate/CNF/memory metrics; policy-aware regression thresholds. |
| A10 sanitizers | Infrastructure, nonblocking reporting | Dedicated blocking arena job. |
| A11 bounded scaling | Small baselines, not adequate | Geometric size families with operation/memory bounds; F2/F3 must fail before repairs. |
| A12 same-rule sea-mlir differential | Not in inspected arena benchmark harness | Common-format corpus and explicit rule/policy intersection. |
| A13 targeted generators | Partial targeted tests | Seeded/minimized mechanism generators across all eight families. |

## Concrete workload and delivery order (original audit)

1. **Immediate regressions:** F1 regex public-API case; F2 fan growth and edge
   accounting; F3 wrapped wide junctions; F4 dormant-user native session case.
   Preserve the failure before changing implementation; don't weaken expected
   output to make a quality or arity bug disappear.
2. **Lifecycle/check mode:** independently recount reachable uses and signatures;
   mutate restore sites; force failed speculations, immediate index reuse,
   frozen/dropped definitions, query-root removal/readdition and cancellation.
   Track graph IDs separately from never-reused assertion version IDs.
3. **Phase/model stress:** forests `x=t`, `T=c`, cycles, overlapping solutions,
   shared solved terms, hundreds-link ITE guards, required/kept symbols,
   push/pop and later assertions. Validate every original assertion after model
   reconstruction; explicitly test the reverse order of dependent definitions.
4. **Full assurance/quality gate:** strict proof admission, independent exporter
   validation, fresh-arena reruns, sanitizers, geometric scaling, then the pinned
   full-corpus and same-rule sea-mlir comparison. Keep progress/partial replay
   reporting separate from a promotion decision.

For generator families 6-8, include widths 1, 63, 64, 65, 128; extracts at legal
boundaries; zero-count extensions; overshifts; div/rem by zero; signed minimum
overflow; n-ary Boolean XOR/BV XNOR, distinct, bvcomp, rotate, repeat and deep
lets; then splice these into real queries, including arrays. A zero-width
bit-vector/extract is invalid in Z3: test rejection, not an invented value.
Minimize failures with the existing expression minimization facilities.

Start smoke at 200 seeds per family with bounded sizes; promote expensive
sizes to gate/full tiers. Record input hash, generator seed/size, exact options,
build identity, proof mode, checker verdict/pending count, reconstruction
verdict, fresh-pass commits, capped/budget outcomes, allocations, edges, peak
memory/history, CNF size and time. Counters should distinguish attempts,
commits, cache hits, and deliberate budget exits.

## Reproduction snippets

Run with the checkout bindings and DLL, not a separately installed Z3:

```powershell
$env:PYTHONPATH = 'C:\z3arena\build\python'
@'
import builtins
builtins.Z3_LIB_DIRS = [r'C:\z3arena\build']
import z3

# F1: valid symbolic regex, currently an invalid arena union construction.
rs = z3.ReSort(z3.StringSort())
R, Q, V = [z3.Const(n, rs) for n in ('R', 'Q', 'V')]
g = z3.Goal()
g.add(z3.InRe(z3.String('s'),
    z3.Star(z3.Union(z3.Union(z3.Star(R), Q), z3.Plus(V)))))
try:
    print(z3.Tactic('arena-simplify')(g))
except Exception as error:
    print(type(error).__name__, error)
print(z3.Tactic('simplify')(g))
'@ | python -
```

Use the same Python preamble for these bounded scaling probes:

```python
import time

def metrics(goal):
    seen, todo, edges = set(), list(goal), 0
    while todo:
        term = todo.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        children = term.children()
        edges += len(children)
        todo.extend(children)
    return len(seen), edges

# F2: SMT-LIB syntax preserves one n-ary shared sum before rewriting.
for n in (32, 64, 128, 256):
    declarations = ''.join(
        f'(declare-const x{i} (_ BitVec 8))'
        f'(declare-const y{i} (_ BitVec 8))' for i in range(n))
    text = '(declare-fun P ((_ BitVec 8)) Bool)' + declarations
    text += '(assert (let ((s (bvadd ' + ' '.join(
        f'x{i}' for i in range(n)) + '))) (and ' + ' '.join(
        f'(P (bvadd s y{i}))' for i in range(n)) + ')))'
    goal = z3.Goal()
    goal.add(*z3.parse_smt2_string(text))
    before = metrics(goal)
    start = time.perf_counter()
    output = z3.TryFor(z3.Tactic('arena-simplify'), 10000)(goal)[0]
    print(n, before, metrics(output), time.perf_counter() - start)

# F3: opaque parent prevents Goal.add from splitting the wide conjunction.
P = z3.Function('wide_P', z3.BoolSort(), z3.BoolSort())
for n in (1000, 2000, 4000):
    goal = z3.Goal()
    goal.add(P(z3.And(*[z3.Bool('p' + str(i)) for i in range(n)])))
    start = time.perf_counter()
    output = z3.TryFor(z3.Tactic('arena-simplify'), 5000)(goal)[0]
    print(n, output[0].arg(0).num_args(), time.perf_counter() - start)
```

For native suite reproduction use the explicit five-test command in the
validation table. For Python suite reproduction, use source-rooted unittest
discovery and set `builtins.Z3_LIB_DIRS` before importing Z3. Do not substitute
the copied build-tree tests or historical replay JSON for fresh execution.
