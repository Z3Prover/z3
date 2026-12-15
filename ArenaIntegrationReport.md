# Arenas in Z3: current use and integration options

## Scope and recommendation

Inspected on 2026-12-13:

- Z3's `arena` branch at `5b8aaeb922d30fb3bc8011341b1a31b83c607bce`.
- SeaHorn's `sea-mlir` `main` at
  [`96f350a7a47a8095eb486c6d491741f9afe34b24`](https://github.com/seahorn/sea-mlir/tree/96f350a7a47a8095eb486c6d491741f9afe34b24),
  committed 2026-12-13 at 21:02:30 UTC, the v0.10.0 release merge. The requested
  `github.com/seeahorn/sea-mlir` returns 404; the matching repository is
  `github.com/seahorn/sea-mlir`.

This is a source-based architectural report, not a performance evaluation.
Statements about existing Z3 functionality refer to this branch, not necessarily
upstream `master` or a released Z3. References `[Z1]` through `[S8]` are resolved
in the source index below. SeaHorn advanced during inspection: the eight-commit
comparison from `20901f8b79c1e799db1a183d2eaaf8e7edb235cd` to the revision above
changes release, VC, loop-summary and memory-limit handling, but none of the
arena sources cited here. Their links retain the initially inspected revision;
the relevant files are unchanged in the newest inspected tree. The new
assertion-streaming change was inspected separately at the newer revision.

**Recommendation:** retain small, independently testable arena-native passes,
but compose compatible passes in one query-owned arena. Prioritize propagation,
BV normalization/slicing/sharing, and bounded, proof-producing ground congruence
reasoning. Keep the existing AST-based `euf-completion` available as a coarse
pipeline stage. Do not copy its entire quantified completion engine into the
arena core, and do not make equality saturation mandatory for ordinary rewriting.
Provide O(1) assertion-root membership for current nodes; combine structural
rule indexing with separately explained contextual guards, and certify committed
schema instances rather than the search/index machinery.

The important distinction is between **where terms live**, **which equalities are
known**, and **how a result is selected**. An arena is a representation and update
mechanism; an E-graph is an equality representation; completion and extraction
are algorithms and policies. They can cooperate without becoming one component.

## 1. How Z3 currently uses arenas

### 1.1 Allocation arenas versus the rewrite arena

Z3 already uses region allocation for temporary/scoped objects, including inside
`euf::egraph` and `smt::context`. The AST manager uses a small-object allocator.
These allocation mechanisms do not themselves change term semantics or remove
the cost of constructing intermediate `expr*` objects. `[Z1]`

The new infrastructure in `src\ast\arena` does something stronger: intermediate
terms can remain in a private, mutable term DAG instead of becoming globally
managed ASTs after each rewrite. The normal boundary is:

```text
AST assertions + proofs + dependencies
                  |
          import and pin payloads
                  v
arena terms + active roots + immutable explanation versions
                  |
     native passes / speculative plans / scoped updates
                  v
         export surviving results
                  |
AST assertions + proofs + dependencies + model reconstruction
```

Existing AST objects are not modified in place. Declaration/sort identities and
other required payloads remain anchored in the AST manager. `[Z2, Z3]`

### 1.2 Implemented infrastructure

| Layer | Existing implementation and significance |
|---|---|
| Storage | `rewrite_arena`: 32-bit local node IDs; arity-specialized paged rows; argument slots and use lists; replacement representatives; query reachability and occurrence counts. |
| Construction | `rewrite_builder`: typed native construction and inspection. Exact construction-signature interning is available; this is not closure under asserted equalities. |
| AST boundary | `rewrite_arena_bridge`: imports/exports DAGs and owns boundary references. Avoiding repeated boundary crossings is central to the intended benefit. |
| Transactions | `push`/`pop` and same-scope checkpoints journal graph changes. Rejected speculation restores graph state; rolled-back node handles must not escape. |
| Explanations | Immutable term versions record definitions, replacements, congruence and assertion premises; native proof extraction is deferred until requested. |
| Assertion ownership | `assertion_bridge` tracks visible assertion versions, retained snapshots, proofs and dependencies, including rollback. |
| Query analysis | `query_view` snapshots shared query structure and cost; local and query-wide lookahead perform bounded speculative comparisons. |
| Certification | Generated Bool/Int/Real/BV reducer paths coexist with handwritten native reducers. Certification coverage is narrower than native rule coverage. |

These are implemented mechanisms, not just the module layout proposed in older
design documents. `[Z2-Z6]`

### 1.3 Current consumers and their boundaries

**Theory rewriting.** `arena_rewriter` registers native Basic, arithmetic, BV
and array reducers, plus optional sequence, character, datatype, finite-domain,
finite-field, finite-set, floating-point, pseudo-Boolean and recursive-function
families. It also has binder/DER handling. A family being registered does not
establish complete rule or parameter parity with its legacy rewriter. `[Z4]`

`arena-simplify` exposes the rewriter as an explicit tactic. It pins the original
query roots for query-use information, then rewrites and publishes assertions
individually. This is different from a fused assertion-level pipeline retaining
all intermediate transformations behind one export boundary. `[Z7]`

**Optional `th_rewriter` backend.** `arena_backend=false` is the default.
Admission is deliberately narrow: ground application terms of Bool/BV sort,
BV widths at most 256, an allowed operator set, no nonconstant uninterpreted
applications or polymorphic declarations, and at most 4,095 argument occurrences
across visited DAG nodes. Parameters, substitutions and global rewriter settings
also gate admission. Unsupported calls use the legacy backend, decided before
import. This route disables the arena's DAG-aware policy to preserve the intended
legacy flattening behavior. Broad native arena coverage must not be confused
with broad admission through `th_rewriter`. `[Z8]`

**Equation solving and projection.** `solve_eqs_arena` already provides
assertion-level propagation, theory-specific orientations, occurs checks,
SCC-based acyclic batch selection, transactional whole-query costing, and
`keep`/`may`/`must` elimination policies. Its BV plugin includes inversion of odd
coefficients modulo the BV width. Dropping definitions is connected to the
standard model-reconstruction trail by `solve-eqs-arena`. `[Z9]`

**Combined pipeline.** `arena-pipeline` already keeps the active query in one
arena for equation solving/normalization, optional query lookahead, optional
linear-BV normalization, and BV sharing compression. The implementation sequence
is `reduce()`, query lookahead, linear normalization, then compression; it is not
a general fixpoint over all these phases. The adapter requires a ground,
quantifier-free active suffix and protects frozen-prefix semantics. It constructs
a new engine for each `reduce()` call: within-call fusion is implemented, not a
persistent solver-wide arena. `[Z9]`

**Self-contained traversal reuse.** `maximize_bv_sharing_rw` now uses
`arena::app_rewriter`. This preserves a specialized transformation's callback
and traversal semantics without enabling every theory simplification. However,
the callback receives an exported `app*` and returns an AST that is reimported.
It is a useful migration seam, not an allocation-free native rule port. Its
successful result is final rather than recursively rewritten. `[Z4, Z10]`

### 1.4 What is not already an E-graph

Arena replacement is directional: one active term is replaced by another and
uses are retargeted. Construction signatures and shared-DAG costing identify
structural sharing. Congruence records justify changes induced by child
rewrites. None of these, alone, maintains all equivalent alternatives or computes
congruence closure from arbitrary asserted equations.

In particular, `replace_core` rejects a replacement that would create a term
cycle. An E-class may legitimately contain `x` and `f(x)`; treating arbitrary
E-class unions as arena edge replacement would conflate two different invariants.
Historical proof versions are not an E-class alternative store. `[Z2, Z5]`

## 2. Strategies for folding transformations into arenas

### 2.1 Port self-contained modules first

Retain the simplifier's existing entry point and semantic contract, but move its
traversal/construction to arena IDs. Import once, perform the specialized
transformation, export once.

This gives a controlled comparison with the old implementation and preserves
ordering, parameters, proofs and model-converter behavior. The `app_rewriter`
integration is an existing intermediate step when a callback cannot immediately
be made arena-native. A native port is needed to eliminate its intermediate AST
construction.

The limitation is cumulative boundary cost: five individually ported
simplifiers can still import/export the same query five times. A pass that barely
changes its input may be cheaper left as an AST traversal.

### 2.2 Combine passes without making a monolithic simplifier

Use one query owner for roots, assertion versions, dependencies, budgets and
model reconstruction. Give individual passes explicit read/write contracts:

| Pass category | Contract |
|---|---|
| Pure local normalization | Unconditional same-sort equality; no assertion assumptions or fresh-symbol obligations. |
| Query-context simplification | Equality justified by particular assertion versions; dependencies and scope travel with the result. |
| Projection/elimination | Preserve the projected formula and export reconstruction obligations; not an unconditional term equality. |
| Definitional lowering | Introduce fresh declarations and defining constraints with model/proof bookkeeping. |
| Speculative optimization | Analyze or build in a transaction; commit only after the promised cost/admissibility check succeeds. |

Start with the existing `arena-pipeline`, not a second orchestration framework.
Expose independently runnable passes for debugging and ablation, while sharing
one native representation in the combined entry point.

A useful proposed extension is a bounded worklist across normalization,
propagation, ground congruence and slicing, followed by costed linear/sharing
optimization. Subscribe passes to relevant changes instead of repeatedly
scanning every node. Re-run a later/earlier phase only when its input facts have
changed. This cross-phase schedule is a proposal, not the current pipeline's
behavior.

Combination requires more than sharing a pointer:

- Freeze or version the context used by caches, analysis and explanations.
  Arena IDs can be reused after rollback; caches must be rolled back, invalidated
  or keyed by a valid epoch/version.
- Separate unconditional replacements from assertion-derived and branch-local
  equalities. A simplification valid in one ITE arm must not rewrite a shared
  occurrence in another arm.
- Preserve pattern-sensitive ordering. For example, `seq-regular` explicitly
  operates before general sequence rewriting; a universal normalization
  fixpoint could destroy its intended input shapes. `[Z12]`
- Preserve cancellation, frozen symbols, proof/core dependencies, and model
  reconstruction before publishing any result.
- Include undo/explanation memory and analysis work in budgets. Fewer AST
  allocations alone do not guarantee lower total time or memory.

**Use modular implementations and fused execution; these are complementary,
not competing strategies.**

## 3. EUF completion: reuse, integrate, or reimplement?

### 3.1 What existing `euf-completion` actually includes

`euf::completion` is substantially more than union-find or ordinary local
rewriting. It owns an AST-backed `euf::egraph`, registers arithmetic and BV
plugins, selects canonical terms, and re-emits defining constraints when needed.
It also implements conditional-rule watches, E-matching, higher-order matching,
quantifier-body closures, generation/instantiation limits, and an optional
side-condition-solver interface. `[Z13]`

It currently reports `supports_proofs() == false`: some emitted
`congruence`/`consequence` marker formulas lack proofs. Moving the same algorithm
to arena storage would not fix this proof contract. Nor does putting
`arena_backend=true` on a rewriter remove the completion engine's AST-backed
E-graph. `[Z8, Z13, Z14]`

### 3.2 Options and recommendation

| Option | Benefits | Costs / limitations | Recommendation |
|---|---|---|---|
| Run existing completion between arena stages | Reuses the broadest existing behavior with minimal implementation risk. | Exports/reimports; AST-based matching and E-graph remain; proof-mode restriction remains. | Keep as the baseline and for workloads needing its existing features. |
| Call existing E-graph services through an adapter | Reuse mature equality machinery while prototyping query-level cooperation. | Current interfaces own `expr*`/enodes; eagerly materializing every arena candidate defeats the main allocation goal. | Useful bounded experiment, not an assumed zero-copy solution. |
| Add ground congruence over arena IDs | Discover equalities across assertions without materializing every intermediate AST; can be narrowly scoped and explained. | Needs a signature worklist, equality explanations, conflict handling and safe extraction. | Preferred next native capability. |
| Make equality algorithms representation-independent | Share ground reasoning concepts/implementation across AST and arena clients. | Existing E-graph, plugins and matching interfaces are tightly coupled; broad refactoring risk. | Consider after the narrow service identifies a stable useful interface. |
| Reimplement full completion for arenas | Potentially removes AST construction throughout saturation and matching. | Duplicates conditional/quantified/theory reasoning, extraction and proof work; high maintenance and growth risk. | Defer unless measurements show this is the dominant remaining cost. |

Thus, **yes to optional E-graph reasoning in an arena pipeline; no to making the
arena allocator itself a second full `euf-completion` implementation.** A narrow
native ground service is new implementation work, but it should have a smaller
contract and explicit parity goals rather than silently claiming to replace the
existing completion engine.

### 3.3 Shape of a useful native ground service

Keep equality classes in side data over stable term versions/IDs. Separate an
E-class representative from the arena's chosen output representative. Supply:

1. Sort/declaration-sensitive signatures over child classes, a dirty-parent
   worklist, and either transactional updates or a rebuild at phase boundaries.
   The ground service may initially support only an explicitly admitted fragment.
2. Assertion-premise and congruence reasons for each union; contradiction checks
   for disequalities and incompatible interpreted values; no assumption that
   treating every interpreted operator as uninterpreted gives theory completeness.
3. Cycle-safe finite extraction, followed by transactional arena replacements
   carrying explanations. A union-find root chosen for efficiency is not
   automatically a good output term.
4. Preservation of the constraints that justified contextual equalities.
   Canonicalizing `x = y` to `true` and dropping its only justification does not
   preserve equivalence. Retain appropriate equations/snapshots or use an explicit
   projection contract with reconstruction. Existing completion's
   `add_definitions` addresses exactly this distinction. `[Z13]`
5. A cheap deterministic extraction baseline, then query-aware improvement.
   Independent cheapest-tree extraction can duplicate shared work; a shared-DAG
   cost with rollback trials better matches the arena's objective, but should not
   be advertised as globally optimal.

For example, `x = y` and `f(x) != f(y)` permit a congruence conflict without
theory-specific rewriting. Conversely, an equality available only under `c`
cannot justify a global rewrite in a shared `not c` branch.

Start without quantified instantiation, arbitrary equality saturation, or
theory-solving plugins. Add those only when the benefit is established. Ground
congruence can expose local folds; bounded alternative retention can later reduce
phase-order sensitivity. Neither requires retaining every rewrite result forever.

### 3.4 Placement and proof discipline

Place assertion-aware equality orchestration above the arena core, alongside
the existing pipeline layer or in another appropriately layered component.
`arena` currently depends only on `ast`, `params`, and `util`; `rewriter` depends
on `arena`, while `arena_pipeline` can depend on `bit_blaster`. Linking the
existing completion implementation back into the core would introduce unwanted
dependencies and potentially a cycle. Preserve the independent
`test-arena-core` link. `[Z15]`

Native Z3 proof objects, checked rewrite certificates, and formally verified
reducer code are different guarantees. The current native extractor can create a
tagged `mk_rewrite` leaf; a tag is not an independently checked equality.
Require explicit support for new EUF reasons in the relevant proof/checker path,
and gate unsupported modes rather than treating search results as proof facts.
`[Z5, Z6, Z14]`

## 4. Which other simplifiers should use arenas?

Priorities below are engineering recommendations, not measured speedups.

| Module / transformation | Arena fit and priority | Required boundary or reason not to migrate wholesale |
|---|---|---|
| `propagate_values`, `solve_eqs`, `extract_eqs` | High: repeated substitutions and subsequent folds naturally share an arena; equation solving already has a native path. | Reuse assertion-version explanations; preserve frozen symbols and reconstruction, not just syntactic substitution. |
| `bv_canonical_sums` | High: already has a corresponding arena `linear_bv` phase and shared `bv::linear_form` abstraction. Consolidate semantic helpers rather than create a third algorithm. | Preserve whole-query gate guard, width/entry budgets and rollback; compare existing AST and native paths. |
| `max_bv_sharing` / AC sharing | High: keep specialized traversal; prefer native query-wide grouping when justified. Existing callback integration and `compress_bv` provide two starting points. | They are not identical policies: current compression searches addition/multiplication pairs, while legacy BV sharing also targets AND/OR. Avoid claiming parity. |
| `bv_slice`, local BV elimination and extract/concat normalization | High: native construction avoids repeated large intermediate slices; congruence and equality propagation may reveal more boundaries. | Keep assertion-wide slice discovery and its state distinct from local rewrite rules; preserve proof-support restrictions of each existing pass. |
| Array read/write, datatype and finite-set normalization | High for local native rules; extend existing reducers instead of wrapping the legacy ones. | Gate expansion on sharing/cost; extensionality, fresh witnesses and global theory reasoning belong above local rewriting. |
| `push_ite`, term-ITE elimination, Boolean flattening/NNF | Good local candidates, but distinguish equality rewrites from definitional lowering. | Distributing ITEs can destroy DAG sharing; fresh-name/CNF encodings need definitions and converters. |
| `bound_simplifier`, BV bounds, `solve_context_eqs`, dominator simplification | Conditional fit after scoped-fact APIs exist. Good potential for bounds/equality/folding cooperation. | They rely on assumptions and push/pop, not globally valid replacements. Preserve occurrence/branch context and dependency explanations. |
| Finite-field circuits and wire elimination | Good second-wave fit: compact circuits, repeated normalization and acyclic substitutions. | Reuse the generic engine with a field-specific plugin; preserve field semantics, domain-variable freezing and reconstruction. Avoid unbounded polynomial expansion. |
| Local sequence/regex rewriting | Continue native reducer development where intermediate term construction dominates. | `seq-regular` must see original shapes; automata/preimage analyses need their own data structures and budgets. An arena does not replace these algorithms. |
| Quantifier DER, unused binders and lambda reduction | Continue the existing native local support. | Capture avoidance, declaration indices and annotation/pattern semantics remain mandatory. Do not infer that the ground query pipeline admits quantifiers. |
| Bit-blasting / `card2bv` / representation lowering | Potentially useful as a terminal producer or separate circuit arena. | Fresh bits, definitions, SAT/circuit sharing and model conversion make this a different contract. Do not eagerly bit-blast inside the general word-level rewrite fixpoint. |
| Demodulation, fold/unfold, full EUF completion | Keep specialized matching/search at a boundary initially; port only demonstrated hot term-construction kernels. | Indexing, quantified matching and saturation are not solved by an allocator change. |
| Solver-backed simplification, theory search, quantifier elimination | Do not move wholesale merely to unify representation. Use arenas for selected bounded construction kernels if profitable. | These engines have persistent search state, specialized representations and logical/model obligations beyond transient rewriting. |
| Randomization, lightweight scans, metadata-only passes | Usually leave AST-based. | Little intermediate construction to eliminate; import/export and journaling may add overhead. |

Concrete evidence for these boundaries includes propagation's repeated forward
and reverse rewriting, canonical sums' transactional gate guard, slicing's
query-wide boundary map, dominator/BV-bounds assumption scopes, the finite-field
circuit/wire interfaces, and bit-blasting's fresh-bit model trail. `[Z11, Z12]`

## 5. Relevant features in the latest sea-mlir

The inspected revision contains a substantial arena implementation, not just an
MLIR region allocator. The latest inspected release merge also includes an
assertion-streaming memory improvement. The following features are present in
that tree. The assessment below
uses headers, implementations and regression definitions, not documentation
alone. External tests were inspected, not executed.

| sea-mlir feature | Evidence and relevance to Z3 |
|---|---|
| One-arena multi-phase driver | `runArena` composes size rewriting, optional root elimination, solve-eqs, linear equations and definition dropping; incremental phases have whole-cone fixpoint checks. Z3 has the corresponding fusion direction already, but not the same schedule. `[S1]` |
| Rule/engine/scheduler separation | `Machine.hh` separates matching/building from candidate selection; `DagScheduler` prices alternatives and multi-root groups. Adopt the separation, not necessarily its rule bytecode or entire VM. `[S2]` |
| DAG-aware cost and engine-enforced progress | Candidate views include sharing-aware gain and potential deltas. The engine requires admissible progress independently of scheduler preference. Useful for avoiding rewrite oscillation without requiring every step to reduce raw node count. `[S2, S3]` |
| Dry-run estimation and probe reuse | Planned nodes and recorded structural/fanout reads permit costing without allocating every rejected candidate; unsupported estimates fall back to construction. Cached probes can survive phases when their read dependencies remain valid. A promising optimization for Z3's transactional trials. `[S2]` |
| Fanout-sensitive revisiting and grouped users | Rejected choices can become profitable after sharing changes; MFFC-style user groups assess combined effects. Useful beyond a simple postorder revisit of changed parents. Z3 query lookahead is related, not established feature-for-feature parity. `[S2, S3]` |
| Bounded enabling lookahead | Rules declare enabled follow-ups at results/users; joint changes are costed and replay-checked. Compare this against Z3's existing local/query lookahead before adding another search mechanism. `[S2, Z4]` |
| Theory/client/engine split for solve-eqs | Separate theory candidates, client `must`/`may`/`keep` policies and position-sensitive costs from theory-free acyclic selection/commit. Z3 already implements much of this design, including odd-BV-coefficient inversion beyond the inspected SeaHorn plugin's documented unit-only orientations. `[S4, Z9]` |
| Ground congruence census | `EqClasses` builds side-array congruence classes from root facts. Crucially, `Engine::Impl::phase` copies its counters and then discards the object: it is not used there to select or justify rewrites. This is a search/statistics prototype, not proof-producing EUF completion. `[S4]` |
| Linear-equation representation alternatives | `LinEqOptions` offers difference/balanced/best forms, key/frequency base order and site/global gating using effective-width AIG estimates. Useful comparisons with Z3's actual shared-bit-blast guard; estimates and actual circuits have different costs and fidelity. `[S5, Z11]` |
| Pending-drop-aware costing | The driver marks definitions expected to disappear as dying before final size/linear work, then emits explicit weakening/drop steps. Useful guidance for pricing projected output without confusing it with equivalence. Z3 already distinguishes dropped-cost policy and model reconstruction, but its phase order differs. `[S1, S4]` |
| Query-bound certificates and independent replay | Logs are checked against input/output term files; the Python checker and optional Lean checker have explicit verdict/coverage modes. The wrapper does not silently substitute Python for an explicitly requested unavailable Lean checker. An important model for boundary claims and failure reporting. `[S6]` |
| Mutation and policy regressions | Tests cover DAG-policy comparisons, solve-eqs, invalid logs, rule obligations and checker behavior. Transfer the testing strategy rather than assume that successful term rewriting implies valid certification. `[S7]` |
| Streaming assertion-split jobs in the newest update | The VC driver builds/consumes split assertion parts one at a time instead of retaining a cloned program per assertion. The regression uses 600 assertions under an address-space limit. Relevant lesson: lazily materialize boundary products and release them promptly; this is not an arena-root index or permission to solve a conjunctive Z3 goal as unrelated assertions. `[S8]` |

Two cautions prevent overinterpreting these features:

**Checker congruence is not optimizer completion.** SeaHorn's replay checker uses
congruence to validate recorded facts. That does not imply the optimizer performs
equality saturation, E-matching, or extraction over all equivalent terms.

**Certificate binding has a boundary.** The documented checker claim is about the
input/output term files; conversion from a solver's SMT-LIB query is outside that
claim. Its Lean frontend also distinguishes proved checking from SAT-fallback
steps. Z3 should state its own imported-query binding and admitted proof fragment
equally explicitly, rather than calling every native arena transformation
certified. `[S3, S6]`

## 6. Contextual discrimination trees and streamlined certification

### 6.1 What to index

Discrimination trees are a good fit when a large rule collection shares
left-hand-side shapes: operator/arity tests and common prefixes can be executed
once before exploring matching rules. They should select candidates, not replace
the arena, fact store, or E-graph.

Z3 already has related but distinct implementations: `substitution_tree` indexes
AST terms for unification/instance/generalization retrieval; EUF's matching
implementation has a compiled instruction `code_tree`; the demodulator has
forward/backward declaration indexes. These provide matching and rescheduling
experience, not a ready-made arena-ID/context-aware discrimination-tree API.
`stx::search_tree` is a branching search engine, not a term discrimination tree.
`[Z16]`

Recommended separation:

```text
static rule schemas --> structural discrimination DAG --> candidate rule IDs
                                ^                              |
                         arena term view                 bind substitution
                                                               |
assertion index / scoped facts / explained EUF --> discharge exact guards
                                                               |
                                               native build + checked witness
                                                               |
                                                 transactional replacement
```

Use declaration identity, sort/width/indexed-operator parameters, arity, argument
positions and wildcard/binding instructions as structural keys. A repeated
pattern variable needs an explicit equality test; wildcard matches alone do not
establish that two subterms are equal. Start with syntactic matching; optional
equality-modulo-context requires a reason for each non-syntactic match.

Do not encode every possible context into tree paths: that multiplies the rule
index and invalidation burden. Keep the structural rule tree mostly immutable
and query a separate fact interface at leaves or shared guard-test nodes:

| Context query | Required result |
|---|---|
| Is this exact node an asserted formula? | O(1) current-node membership plus an eligible assertion occurrence/version. |
| Is `p` known true/false? | Signed fact and proof reason in the requested scope, not merely a reachability flag. |
| Are `a` and `b` equal? | Syntactic identity or an explained equality path; an E-class ID alone is insufficient for certification. |
| Does a bound, disequality or recognizer fact hold? | Specialized fact witness and its supporting assertion versions. |
| May this branch-local fact be used here? | Scope/occurrence applicability, with eventual discharge of local assumptions. |

For example, `select(store(a,i,v),j)` can become `v` if `i = j` is justified, or
`select(a,j)` if `i != j` is justified. The same structural match supports two
guarded rules. Without either fact, keep the term or consider a separately costed
ITE expansion. The index need not enumerate all equal indices or store all facts
inside each rule entry.

### 6.2 Updates, contextual caches and scheduling

Static rule indexing is the easiest first step. Indexing mutable query terms or
dynamically asserted rewrite rules requires more care: index immutable
definition/version patterns and trail entry activation, rather than silently
leaving mutable term shapes under old keys.

Wake rules on both structural changes and relevant new facts. A guard may become
true even when the matched term never changes. Track guard subscriptions by
predicate/equality participants; avoid rescanning all rules or all assertions
after each fact. Bound candidate enumeration and matching work: indexing improves
dispatch but cannot make arbitrary matching or contextual entailment O(1).

Cache structural matches separately from guard answers. A reusable guard answer
must carry its premise versions, context lifetime and any equality reasons.
After pop, rollback, mutation or rule deactivation, invalidate it or revalidate
those dependencies. A bare `(rule_id, node_id)` cache key is unsound for
context-sensitive rewriting and node-ID reuse.

Treat AC matching as a separate, bounded facility. Flattening/sorting a view can
support simple AC rules; general AC matching and E-matching have different search
costs and cannot be obtained just by adding wildcard edges.

### 6.3 Certify the selected instance, not the discrimination tree

The streamlined approach is to keep indexing, scheduling, costing and
speculation outside the trust base. Certify a small rule schema once, and emit a
compact witness only for each committed instance:

```text
rule/schema ID
immutable before/after term versions
instantiation of schema variables and operator parameters
guard-premise version IDs and equality/bound witnesses
local assumption scope, if any
```

The checker verifies sorts, the instantiated left/right sides, every guard,
and scope applicability, then applies the schema theorem. A malformed index,
stale cache, bad scheduler or wrong cost estimate must not produce an accepted
false equality. The index may choose any rule or miss a match; completeness and
profitability are not certification obligations.

For a schema `G(x) => l(x) = r(x)`, compose proofs of `G(sigma)` with the
instantiated schema to obtain the contextual equality. Join precisely those
premise dependencies used by the guard proofs. For equality-modulo-context
matching, include the argument-equality explanations and congruence steps
connecting the actual term to the instantiated pattern.

For a branch-specific simplification, discharge the local assumption in the
surrounding Boolean/ITE proof. Do not export it as an unconditional equality or
hide the assumption in a dependency label. Dependencies track provenance/cores;
they are not by themselves a proof that a hypothesis holds.

There are two useful certification implementations:

| Approach | What is proved once | Per-instance work |
|---|---|---|
| Schema checker | Soundness of each parameterized conditional rewrite schema and its instantiation checker. | Check substitution, endpoints, guards and witnesses. Best initial option. |
| Compiled rule-program checker | Soundness of a small instruction language plus accepted rule programs/schema obligations. | Replay the selected program/instance and check premises. Useful if a large declarative rule set justifies the extra infrastructure. |

Neither requires verifying the C++ discrimination-tree optimizer. SeaHorn's
separation of rule programs, premises/obligations and independent replay is
relevant here; it does not establish that Z3 already has this contextual checker.
`[S2, S6, S7]`

### 6.4 Fit with current Z3 proof infrastructure

Reuse immutable arena versions, assertion recipes and deferred proof extraction;
store structured rule-instance reasons rather than one AST proof per failed
candidate. Failed trials discard their reasons; shared guard/equality witnesses
can be DAG nodes, and only the winning explanation slice is materialized.

However, the current interfaces need an explicit extension:

- `replace_asserted` names one assertion equality; `proof_record` has one
  assertion-premise field. That does not directly describe a schema application
  using several contextual guards.
- `proof_trace` has structural proof recipes and a `given` proof path, but no
  native structured conditional-schema/guard witness format.
- The inspected F* equality calculus/checker covers equality composition and
  checked rewrite leaves. It must not be assumed to check arbitrary assertion
  hypotheses, conditional-rule application or local-assumption discharge.

Introduce an immutable reason record for a contextual instance, with a slice of
premise/witness IDs, and teach both native proof extraction and the selected
external checker its semantics. Initially an existing fully justified native
proof can be supplied through the available proof boundary where appropriate;
avoid claiming this is allocation-free. If a conditional schema is not supported
by the selected checker, skip it or report that mode explicitly rather than
emit an unchecked generic rewrite leaf. `[Z3, Z5, Z17]`

## 7. Assertion roots and the `dependent_expr` boundary

### 7.1 What the current implementation does

The bridge already has half of the proposed connection:
`assertion_bridge::assert_expr` imports the input, calls `a.add_root(node)`, and
stores the root slot with an immutable recipe and `dependent_expr` seed.
`m_current[slot]` selects the visible version; `read_version` caches materialized
formula/proof/dependency output. Assertions are not untracked ASTs sitting beside
the graph. `[Z3, Z18]`

But the reverse question, "is this arena node the root of a current assertion?",
has no direct API or dedicated count in the inspected implementation:

| Existing data | What it answers | What it does not answer |
|---|---|---|
| Arena root slots | Given a root slot, get its original/current node. | Given a node, find assertion occurrences without a reverse index. |
| `query_count` / `query_uses` | Root occurrences plus incoming edges from reachable parents. | Whether a use is an assertion, an ordinary result root or a DAG edge. |
| `node_state::root` / `find` | Replacement representative. | Logical assertion status; `root` here means a representative, not an assertion root. |
| `version::active` | Whether this version is current in its assertion slot. | Whether the assertion is mutable/live in the arena; retained versions remain current but have their arena root removed. |
| `version::retained` | A frozen snapshot excluded from mutable-root rewriting. | Absence of a logical output constraint or absence of useful proof history. |

Additionally, `find` walks representative links without path compression, so it
is not worst-case O(1). A new membership function that first calls `find` must not
be described as strict constant time merely because its final table lookup is.
`[Z2, Z18]`

### 7.2 Proposed constant-time membership contract

**Yes: maintain explicit assertion-root metadata, not a scan of
`dependent_expr`s.** For a current, resolved arena node, `is_assertion_root(n)`
must be a direct count/bit test, independent of the number of assertions.
Keep provenance on root occurrences, not on term identity alone.

Use a role-aware root registry plus per-node metadata:

```text
root occurrence:
    current node, root role, owner token, visible assertion-version token
    intrusive previous/next occurrence handles

per current node:
    mutable-assertion count and occurrence-list head
    other role counts/heads as needed
```

The core can store opaque owner/version tokens and root-role metadata without
depending on `dependent_expr`; the bridge owns proof/dependency objects. Use
arity-kind/page-indexed side storage or fields in the appropriate row metadata:
the kind-tagged node ID is not a suitable dense flat-vector index.

Distinguish at least mutable assertion roots from arbitrary result roots.
Retained/frozen formulas also need explicit assertion records keyed by immutable
term versions when their snapshot, rather than the current representative,
defines their meaning. Do not transfer a retained snapshot's truth to whatever
that node later rewrites into. Membership and semantic applicability are
different queries.

| Operation | Target complexity and meaning |
|---|---|
| `is_mutable_assertion_root(current_node)` | Worst-case O(1), direct metadata; no traversal or assertion scan. |
| `one_assertion_occurrence(current_node)` | O(1) list-head access; role/context eligibility must be explicit. |
| Enumerate all asserting occurrences | O(k) for the returned occurrences; duplicates are real provenance. |
| Resolve a historical node handle | Separate operation; current implementation costs representative-chain length. |
| Insert/remove an assertion occurrence | O(1) registry/count/list work once its node and record are known, plus existing graph reachability work. |
| Replace a node / invalidate its ancestors | Work proportional to affected uses, root occurrences and analysis; no requirement that semantic mutation itself be O(1). |
| Export all A output assertions | At least O(A); do not confuse this unavoidable boundary with per-match membership. |

To guarantee O(1) membership for *arbitrary historical* node handles as well,
eagerly maintain direct representatives for all affected aliases, paying the
update/undo cost, or change the handle contract. Union-find's amortized bounds
are not a strict O(1) guarantee. The simpler initial API is an explicit
current-node fast path, with resolution performed by traversal/update code and
not hidden inside the predicate.

Counts are necessary: several assertions may have the same term but different
proofs and core labels. Removing one must not clear the other assertions' status.
A node can also be both an assertion and a subterm. Keep a role-specific list so
obtaining an assertion does not scan unrelated result-root records.

### 7.3 Maintain the invariant on every mutation

Register/unregister occurrences during assertion insertion, root removal,
flattening, retention, dropping and rollback. On replacement, transfer mutable
root occurrences to the new current node, update their direct handles and
aggregate counts, and trail the changes together with edge/representative edits.
If source and target both have assertion roots, concatenate/merge their
occurrence lists and preserve multiplicity.

When only a proof version changes, refresh the occurrence's version token without
changing root multiplicity. Flattening a conjunction removes its assertion-root
occurrence and creates occurrences for the visible conjuncts, each carrying an
`and-elim` recipe; it must not merely leave a stale asserted flag on the old
conjunction. Original snapshots remain in the explanation history when needed.

Tagging an entire imported DAG "asserted" would be unsound: an asserted
`or(p,q)` does not assert `p` or `q`. Similarly, a direct assertion-root tag is
not a complete fact index: an asserted `not p` supports a negative fact for `p`,
and `p = q` supports an equality between its operands. Maintain those signed
facts/equality indexes separately, with assertion-version reasons, to feed the
contextual discrimination-tree service.

The registry, signed fact store and contextual caches must share scope and
rollback discipline. Make role counters overflow-checked. A slow independent
recount is appropriate for debug invariant tests, never as the fast membership
implementation. `[Z2, Z3]`

### 7.4 Other concrete boundary optimizations

The source reveals additional costs worth addressing before introducing a large
new matching/completion subsystem. These are inspection findings, not measured
bottlenecks:

| Current implementation choice | Proposed optimization | Constraint |
|---|---|---|
| `assertion_bridge::refresh()` loops over every visible assertion after normalization. | Use dirty-root/version notifications and a deduplicated dirty-assertion queue. | A descendant change must notify its affected assertion roots; this can require ancestor work, not an unjustified O(1) update promise. |
| Every input seed, refreshed version and first cached export uses separately allocated wrapper objects. | Consider stable chunked version records and an optional owned payload allocated only when needed; avoid duplicating a seed as a cache when its proof mode permits reuse. | Preserve append-only version IDs, tombstones, destructor/refcount behavior, and lazy asserted-proof synthesis. Measure before changing layout. |
| `read_version` obtains premise vectors and materializes dependency/proof history on demand. | Memoize immutable premise slices and shared explanation DAGs; materialize once per requested visible version. | Existing output caching is already useful; do not rebuild or eagerly export all history. |
| `solve_eqs_arena::uses` traverses every nonretained assertion for each candidate. | Build a phase-level occurrence/owner index or incrementally maintain the exact statistics the heuristic needs. | `query_uses` alone cannot answer "occurs outside this defining assertion"; sharing and repeated edges differ from per-assertion traversal counts. |
| `measure(projected)` scans droppable definitions inside the loop over assertion slots. | Build a per-slot projected-drop mask once per plan, then select roots in one pass. | Invalidate on definition/plan changes; keep retained snapshot pricing correct. |
| The simplifier adapter constructs a new engine and exports every output per `reduce`. | First minimize repeated work within one call and preserve unchanged boundaries where justified. Consider persistence only later. | A persistent engine must handle append/update, frozen prefixes, translation, model-trail changes and scope invalidation. |
| Specialized `app_rewriter` callbacks export/reimport application terms. | Port high-volume callbacks to typed node-ID reducers while keeping specialized scheduling. | An arena traversal around an AST callback is not the same as native intermediate construction. |

These improvements reinforce each other: reverse root ownership makes dirty
assertion publication efficient and provides O(1) initial assertion membership
for contextual matches; immutable version tokens provide both cache validation
and compact certification premises. None requires changing the public
`dependent_expr` class to contain arena-local handles. Keep handles in the
query-owned bridge so their lifetimes cannot escape into unrelated AST clients.
`[Z3, Z9, Z10, Z18]`

### 7.5 Implemented first milestone: equation assertion scans

Implemented on base `0e65dab3e` (2026-12-15 UTC), with an owned dirty scope of
`solve_eqs_arena.h/.cpp`, its simplifier adapter, `src\test\arena_rewriter.cpp`
and this report. This milestone addresses the two local equation-engine scan
costs in Section 7.4 without changing root storage or `dependent_expr`.

- **Phase-local atom uses.** Candidate enumeration lazily builds total and
  per-assertion counts for monomorphic uninterpreted constants. Subtracting the
  defining assertion's count answers each atom query without another graph
  scan. Shared parents are expanded once per assertion, repeated atom edges
  retain their multiplicity, and retained assertions are excluded. Wide counts
  are checked before increment and saturated only after excluding the owner.
  Compound-term candidates retain structural matching; node identity alone
  would not preserve their contract. The index dies with candidate enumeration,
  so trials, normalization and pop cannot reuse stale counts.
- **Projected-drop mask.** `measure(projected)` computes one per-slot mask from
  committed and projected drops. Root filtering is O(A+D), rather than scanning
  definitions separately for each assertion. Droppability analysis itself is
  unchanged, and retained snapshots are still priced through immutable recipes.

The new regression checks repeated/shared children, definitions used only by
retained context, unchanged unused definitions, projected costs against a
separately constructed residual query, and pop/retry. It runs with proofs both
enabled and disabled and hash-consing both enabled and disabled.
Instrumenting the original traversal produced **33,504 atom-use visits** for
32 definitions and failed the regression's scan budget. The phase-local index
uses **672 visits** in each configuration, about **98% fewer**. This is a visit
count improvement, not a measured whole-solver speedup. The simplifier exposes
`arena-solve-eqs-atom-use-visits` for subsequent workload measurements.

Validation used the existing MSVC 14.52.37025 Hostx64/ARM64 CMake/Ninja Release
build, with four build workers and two native test workers:

```powershell
cmake --build build --target shell test-z3 --parallel 4
.\build\test-z3.exe /j:2 arena_rewriter arena_theory_plugins
python arena_rewriter_unit_tests\run.py --z3 build\z3.exe --case 'solve_eqs_*'
git diff --check
```

The final incremental build took **31.16 s**, and the two native suites passed
in **11.56 s** end-to-end (runner wall time 11.4 s). All **14 public fixtures**
matched their snapshots. Two earlier test-construction compile retries were
not timed; these figures are not a cold-build or total-development duration.
No F*/producer inputs changed, and no unrelated proof campaign was run.

Role-aware root ownership and dirty assertion refresh in Sections 7.2-7.3
remain a separate lifecycle milestone. Payload/premise layout changes and
persistent adapters remain measurement-gated.

## 8. Feature/options summary

Status refers to this Z3 checkout. "Proposed" does not imply implementation.

| Incorporation option / feature | Current status | Main benefit | Principal tradeoff | Decision |
|---|---|---|---|---|
| Explicit `arena-simplify` | Implemented, opt-in | Isolated native rewrite path | Separate tactic/export boundary | Retain as baseline and diagnostic interface. |
| Restricted `th_rewriter` arena backend | Implemented, default off | Transparent reuse at admitted call sites | Narrow compatibility; import/setup cost | Expand only with parity and workload evidence. |
| Specialized AST callback traversal | Implemented for BV sharing | Low-risk migration preserving pass semantics | Intermediate AST materialization remains | Use as a bridge, not the final performance target. |
| Native standalone simplifier modules | Implemented in several forms | Independent semantics/testing | Repeated boundaries when chained | Keep modules; offer fused invocation. |
| Shared query arena | Implemented by `arena-pipeline` within one call | Amortized import/export, cross-assertion sharing | Query-wide state/proof/model ownership | Preferred integration unit. |
| Persistent arena across solver reductions | Not provided by current adapter | Potential reuse across repeated calls | Context invalidation, memory retention, translation | Defer until within-call benefits are established. |
| Modular cross-phase dirty worklist | Proposed extension | Avoid repeated global traversals; expose interactions | Dependency tracking and termination | Extend current pipeline incrementally. |
| Native value propagation/equation solving | Equation path implemented | Cheap contextual folds and elimination | Premises and reconstruction | Consolidate related passes around it. |
| Ground congruence/explanation service | Proposed | Cross-assertion equalities and conflicts | Class state, explanations, safe extraction | Highest-priority new equality capability. |
| Structural discrimination DAG over native term views | Proposed | Share pattern tests across many rules | Repeated-variable/AC matching and invalidation | Add when rule dispatch merits indexing. |
| Scoped guard/fact service | Proposed | Reuse assertions, bounds and equalities in matching | Applicability and explained premises | Keep separate from structural indexing. |
| Checked conditional-schema witnesses | Proposed extension | Certify only committed matches with compact reasons | Checker must support guards and discharge | Prefer over verifying the search/index implementation. |
| Role-aware reverse assertion-root registry | Missing dedicated API | O(1) membership for current nodes; direct premise access | Counts, duplicates, retained snapshots and undo | Prioritize at the assertion boundary. |
| Dirty assertion publication and phase-level occurrence indexes | Proposed | Remove repeated assertion scans from hot operations | Precise invalidation and ownership semantics | Implement/measure before persistent arenas. |
| Existing full EUF completion at AST boundary | Available separately | Reuse quantified/conditional functionality | AST costs; no supported proof mode | Keep, with explicit boundaries. |
| Full arena-native quantified completion | Not implemented | Avoid intermediate ASTs throughout saturation | Large duplicate subsystem; term growth | Not the initial target. |
| Bounded E-class alternative retention | Proposed | Reduce phase-order sensitivity | Extraction/sharing cost and growth | Experiment only after ground service. |
| Native linear BV and sharing optimization | Implemented, with optional linear phase | Query-aware circuit reduction | Heuristic cost and trial budgets | Improve existing paths; benchmark jointly. |
| Allocation-free candidate estimation | Proposed refinement | Reduce failed-trial allocation/journaling | Estimator fidelity and cache validity | Adapt SeaHorn's dry-read discipline selectively. |
| Scoped bounds/dominator integration | Proposed | Combine facts with local simplification | Branch-local soundness and proof dependencies | Add after contextual-fact contract. |
| Arena-native terminal circuit lowering | Separate future option | Avoid some final AST intermediates | Different representation/model contract | Keep separate from word-level normalizer. |
| Universal arena/E-graph replacement of ASTs | Not implemented | Hypothetical uniformity | Disrupts stable solver/API/search identities | Do not pursue as the migration strategy. |

## 9. Suggested implementation sequence and evaluation

1. **Establish boundaries and baselines.** Compare legacy passes, standalone
   arena passes, current `arena-pipeline`, and pipelines using existing
   `euf-completion`. Keep parameters and proof/core/model modes explicit.
2. **Optimize assertion/fact boundaries.** Add role-aware O(1) current-node root
   membership, direct provenance records and dirty assertion queues. Define the
   scope/version contract of contextual facts and caches.
3. **Consolidate native term work.** Share semantic helpers for propagation,
   BV linear forms and sharing. Add slicing as a bounded independently testable
   phase. Do not silently change specialized pass scheduling.
4. **Prototype explained ground congruence and guarded indexing.** Initially rebuild at a clear
   phase boundary if that is simpler than incremental undo. Retain premises,
   produce conflicts and safe canonical output, and preserve the existing
   completion pass for unsupported features. Share structural rule tests through
   an index, but certify schema instances and explicit guards, not lookup paths.
5. **Improve scheduling and costing.** Add dirty/fanout notifications,
   candidate-estimate read sets and selected joint trials only after measuring
   their overhead. Evaluate extraction globally over the query's sharing.
6. **Expand conditionally.** Scoped bounds, field/sequence kernels and bounded
   equality alternatives follow demonstrated workloads. Quantified saturation
   and persistent solver integration require their own justification.

Evaluate complete solve time as well as preprocessing: AST allocations,
import/export/materialization visits, peak live and historical arena storage,
undo bytes, candidate/trial/rejection counts, shared bit-blast size, and solver
conflicts/memory. Include shared and mostly-unshared formulas, nearly unchanged
inputs, mixed theories, incremental prefixes, and cancellation.

Correctness checks must distinguish equivalence from existential projection;
validate reconstructed models and core dependencies, not just SAT status. Add
proof-mode checks, rollback/ID-reuse tests, cyclic equality classes, branch-local
facts on shared terms, and independently checked counterexamples to malformed
logs. Use existing AST implementations as differential baselines where their
contracts match. This report does not claim that any proposed option is faster.

For the assertion interface, test duplicate roots with different core labels,
assertions also used as subterms, replacements into another asserted root,
conjunction flattening, retained definitions and nested rollback. Instrument
membership probes while scaling unrelated assertion counts: the resolved-node
predicate must execute a fixed number of metadata accesses, with no root,
assertion, parent or representative-chain loop. Separately measure update work,
occurrence enumeration and full-output export. For contextual indexing, test
stale guards after pop, repeated-variable mismatches, equality-modulo-context
proofs and a false guard in a sibling branch.

## Source index

### Z3, at the revision named above

Paths are relative to the repository root; qualified functions identify the
relevant implementation rather than relying on potentially stale design prose.

| ID | Primary sources |
|---|---|
| Z1 | `src\util\region.h`; `src\ast\ast.h` (`ast_manager` allocation); `src\ast\euf\euf_egraph.h` and `src\smt\smt_context.h` (region-owned state). |
| Z2 | `src\ast\arena\rewrite_arena.h` and `.cpp` (`node_id`, construction lookup, roots, uses, checkpoints, `replace_core`). |
| Z3 | `src\ast\arena\rewrite_arena_bridge.h` and `.cpp`; `rewrite_builder.h`; `assertion_bridge.h` and `.cpp`. |
| Z4 | `src\ast\arena\arena_rewriter.cpp` (`imp` registry/reduction, `normalize_query`, parameter descriptors); `lookahead_rewriter.cpp`; `query_lookahead.cpp`. |
| Z5 | `src\ast\arena\rewrite_arena_proof.cpp` (`build`, `extract`); `rewrite_arena.h` (`proof_record`, admission-log API). |
| Z6 | `src\ast\arena\certified_basic_rewriter.cpp`, `certified_arith_rewriter.cpp`, `certified_bv_rewriter.cpp`; `src\ast\arena\CMakeLists.txt` (generated sources/provenance validation); `ArenaCertified.md` (coverage inventory). |
| Z7 | `src\tactic\core\arena_simplify_tactic.cpp` (`arena_simplify_tactic::operator()`, pipeline factory). |
| Z8 | `src\ast\rewriter\th_rewriter.cpp` (`imp::update_backend`, `admit`, `use_arena`, parameter descriptors and call routing). |
| Z9 | `src\ast\arena\solve_eqs_arena.h` and `.cpp` (`reduce`, `reduce_pipeline`, policies/costing/drop); `solve_eqs_plugin.cpp`; `src\ast\simplifiers\solve_eqs_arena.h` (`reduce`, model trail, registrations). |
| Z10 | `src\ast\arena\app_rewriter.h`; `src\ast\arena\arena_rewriter.cpp` (callback export/reimport); `src\ast\rewriter\maximize_ac_sharing.cpp` (`maximize_bv_sharing_rw`); `src\ast\arena\rewrite_session.cpp` (`compress_bv`). |
| Z11 | `src\ast\arena\linear_bv.cpp`; `query_view.h` and `.cpp`; `src\ast\simplifiers\bv_canonical_sums.cpp`; `src\ast\rewriter\bv_linear_form.h`. |
| Z12 | `src\ast\simplifiers\propagate_values.cpp`, `bv_slice.cpp`, `dominator_simplifier.cpp`, `bv_bounds_simplifier.cpp`, `bound_simplifier.cpp`, `ff_circuit_simplifier.cpp`, `ff_simplify.h`, `seq_regular_simplifier.h`, `bit_blaster.cpp`, `elim_unconstrained.cpp`. |
| Z13 | `src\ast\simplifiers\euf_completion.h` and `.cpp` (`completion` fields/constructor, `reduce`, `read_egraph`, `add_definitions`, matching and closure methods). |
| Z14 | `src\ast\simplifiers\euf_completion.h` (`supports_proofs`); `src\ast\euf\euf_egraph.h` (AST/enode-facing representation and callbacks). |
| Z15 | `src\ast\arena\CMakeLists.txt`; `src\ast\rewriter\CMakeLists.txt`; `src\test\CMakeLists.txt` (`test-arena-core`). |
| Z16 | `src\ast\substitution\substitution_tree.h`; `src\ast\euf\euf_mam.cpp` (`code_tree`, compiler/instruction interfaces); `src\ast\simplifiers\demodulator_simplifier.h` (`demodulator_index`); `src\util\stx_search_tree.h` (branching search interface). |
| Z17 | `src\ast\arena\proof_trace.h`; `src\ast\arena\rewrite_arena.h` (`proof_record`, `replace_asserted`); `fstar\glue\proof\Z3.Proof.Semantics.fsti` (modeled equality-proof fragment); `fstar\glue\checker\Z3.Checker.InMemory.fsti` (checker scope). |
| Z18 | `src\ast\arena\assertion_bridge.cpp` (`assert_expr`, `append`, `retain`, `refresh`, `flatten`, `undo`, `read_version`); `src\ast\arena\rewrite_arena.cpp` (`node_state`, `find`, `add_root`, `remove_root`, `query_uses`); `src\ast\simplifiers\dependent_expr.h` (AST/proof/dependency ownership). |

### sea-mlir, commit-pinned sources

| ID | Primary sources |
|---|---|
| S1 | [`ArenaCompare.cpp`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/lib/Expr/ArenaCompare.cpp), `runArena`: phase composition, incremental sweeps, probe transfer and pending-drop handling. |
| S2 | [`Machine.hh`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/include/sea/Expr/Arena/Machine.hh), `RuleDef`, `DryReads`, `Machine::dryBuild`, `Potential`, `CandidateView`, `Scheduler`, `Rewriter`; [`DagScheduler.hh`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/include/sea/Expr/Arena/DagScheduler.hh); [`ArenaDag.cpp`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/lib/Expr/ArenaDag.cpp). |
| S3 | [`Arena.md`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/docs/design/Arena.md), sections on DAG-aware scheduling, speculation, dry estimators, revisiting, lookahead and checker trust boundaries. |
| S4 | [`SolveEqs.hh`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/include/sea/Expr/Arena/SolveEqs.hh), `Theory`, `Client`, `EqClasses`, `Engine`, `dropDefs`; [`ArenaSolveEqs.cpp`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/lib/Expr/ArenaSolveEqs.cpp), `EqClasses::build` and `Engine::Impl::phase` (census-only use). |
| S5 | [`LinEq.hh`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/include/sea/Expr/Arena/LinEq.hh), `LinEqOptions`/`LinEqCost`; [`ArenaLinEq.cpp`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/lib/Expr/ArenaLinEq.cpp). |
| S6 | [`arena-check.py`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/utils/arena-check.py); [`arena-certify.py`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/utils/arena-certify.py); the forward-checker section of `[S3]`. The external Lean soundness theorem is documented there, not independently reverified for this report. |
| S7 | [`arena-dag.test`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/test/Expr/arena-dag.test); [`arena-solve-eqs.test`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/test/Expr/arena-solve-eqs.test); [`arena-obligations.test`](https://github.com/seahorn/sea-mlir/blob/20901f8b79c1e799db1a183d2eaaf8e7edb235cd/test/Expr/arena-obligations.test); mutation/checker tests in the same directory. |
| S8 | [`SplitAsserts.cpp`](https://github.com/seahorn/sea-mlir/blob/96f350a7a47a8095eb486c6d491741f9afe34b24/lib/Transforms/SplitAsserts.cpp) (driver-facing streaming contract); [`CheckInbJob.h`](https://github.com/seahorn/sea-mlir/blob/96f350a7a47a8095eb486c6d491741f9afe34b24/tools/sea-vc/CheckInbJob.h) (sequential part construction/processing); [`split-memory.test`](https://github.com/seahorn/sea-mlir/blob/96f350a7a47a8095eb486c6d491741f9afe34b24/test/VC/limits/split-memory.test). These links intentionally use the newer inspected release revision. |
