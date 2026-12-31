RELEASE NOTES

Version 5.5.0
==============

This release makes `theory_nseq` the default sequence and string solver and
removes the legacy `theory_seq`. The new solver uses a generic, plugin-based
search-tree engine, with separate constraint modules called facets. This
development spans 419 commits from 8 contributors.

The new string solver is a significant departure from z3's previous string solver.
While we expect the release to be disruptive, the new string solver is also significantly
faster than the old solver on data-sets we have been able to measure it on.
The solver integrates advances from several developments:

* On Solving String Equations via Powers and Parikh Images
  C Eisenhofer, T Seiser, N Bjørner, L Kovács
  International Conference on Automated Reasoning with Analytic Tableaux ...
* Regex Decision Procedures in Extended
  Ian Erik Varatalu and Margus Veanes and Ekaterina Zhuchko and Juhan Ernits
  CAV 2025
* New algorithms for checking equivalence of regular expressions
  Ian Erik Varatalu and Margus Veanes and Ekaterina Zhuchko and Juhan Ernits
* New algorithms for computing split-sets of regular expressions
  C Eisenhofer, N Bjørner, L Kovács, Margus Veanes  

The solver is developed in collaboration with Clemens Eisenhofer and Laura Kovács at TU Wien.

Part of the solver development includes a significant, though still partial, formalization and resulting "Neuro-Formal Verification" in Lean.
It is based on Ekaterina Zhuchko's formalization results and adapted to z3's data-structures. The formalization can be found in the lean/Z3SeqProofs 
folder. 

### Algorithmic advances

- **Search-tree engine:** introduce the domain-independent
  `stx::search_tree` in `src/util/stx_search_tree.h`. Facets (`facet_i`),
  propagation plugins, and split plugins cooperate to propagate to a
  fixpoint, then choose the lowest-cost split. Iterative-deepening
  depth-first search uses sibling cuts and caches previously reached
  UNSAT positions.
- Backtrack mutable nodes in place through `trail_stack` instead of
  cloning nodes at every edge. Resumable splits construct their first
  branch immediately and return a `split_iterator_i` for remaining
  branches. Fine-grained `vector_erase_trail`, `vector_field_trail`, and
  `push_back_trail` undo records replace whole-vector snapshots, so
  substitutions pay only for constraints they change.
- Preserve the winning branch after `sat` for model extraction. Return
  to the base level when the next `solve()` call begins.
- **Word equations and disequalities:** `eq_facet` applies Nielsen
  transformations directly to `expr_ref`/`seq_util` terms, stripping
  common prefixes, making forced substitutions, and detecting symbol
  clashes. A separate split plugin makes Nielsen choices. `deq_facet`
  consumes broadcast substitutions to discharge disequalities or detect
  conflicts without branching itself. Token-list facets share the
  `subst_sink_i` substitution interface.
- **Length arithmetic:** connect the length-arithmetic facet
  (`solver_facet`) to an incremental SMT solver, synchronizing push/pop
  with trail backtracking. Its `implies()` queries leave permanent
  constraints unchanged. Run the arithmetic subsolver under `ALL` logic.
  https://github.com/Z3Prover/z3/pull/11812
- **Regex membership:** `mem_facet` propagates dead states and splits
  positive memberships through monadic decompositions implemented by
  `seq_view`, `seq_monadic`, and `seq_regex_live`.
- **Negated containment:** `ncontains_facet` combines arithmetic length
  gates with deterministic prefix unrolling. Re-derive constraints after
  substitutions and correct pruning across variable-width tokens.
  https://github.com/Z3Prover/z3/pull/11788
- **Higher-order sequences:** summarize symbolic higher-order operations,
  add an inductive length law for folds, propagate map-result lengths
  before model unfolding, and add structural rewrites addressing the
  remaining sequence higher-order timeouts.
  https://github.com/Z3Prover/z3/pull/11855, https://github.com/Z3Prover/z3/pull/11911,
  https://github.com/Z3Prover/z3/pull/11850, https://github.com/Z3Prover/z3/pull/11853

### Regular expressions and QF_SLIA performance

- Extend regex bisimulation to range lambda predicates. Evaluate
  derivative guards during both bisimulation and emptiness checks.
  https://github.com/Z3Prover/z3/pull/11925, https://github.com/Z3Prover/z3/pull/11907
- Bound regex witness search, normalize scaled sequence comparisons, and
  prevent derivative blowups on medium-length witnesses.
  https://github.com/Z3Prover/z3/pull/11950, https://github.com/Z3Prover/z3/pull/11709
- Treat `re.allchar` as a classical character class, harden
  `re_replace_char`, and preserve single complements in `re.xor`.
  https://github.com/Z3Prover/z3/pull/11910, https://github.com/Z3Prover/z3/pull/11904
- Move local regular-language rules into `seq_rewriter` and translate
  ground `str.contains` into regex membership in QF_SLIA.
  https://github.com/Z3Prover/z3/pull/11828, https://github.com/Z3Prover/z3/pull/11688
- Improve QF_SLIA regex and word-equation performance. Synchronize
  replacement equalities to address 500 PCP-style string timeouts.
  https://github.com/Z3Prover/z3/pull/11873, https://github.com/Z3Prover/z3/pull/11872
- Guard length expansion and delimiter-position cuts, reuse indexof-tail
  fragments, align terms using proved lengths, and improve witness
  completion and length selection.
  https://github.com/Z3Prover/z3/pull/11577, https://github.com/Z3Prover/z3/pull/11572,
  https://github.com/Z3Prover/z3/pull/11565, https://github.com/Z3Prover/z3/pull/11560
- Avoid symbolic heads for literal exclusions and futile regex retries.
  https://github.com/Z3Prover/z3/pull/11555

### Proofs and preprocessing

- Expose `theory_nseq` search derivations as sequence proof objects and
  correct conflict-proof premises.
  https://github.com/Z3Prover/z3/pull/11816, https://github.com/Z3Prover/z3/pull/11914
- Generalize asserted-formula preprocessing through simplifier plugins.
  Move replace/contains simplification into the sequence rewriter.
  https://github.com/Z3Prover/z3/pull/11815, https://github.com/Z3Prover/z3/pull/11810

### Compatibility and implementation changes

- **Legacy solver removal:** remove `theory_seq`, its private equation,
  disequality, regex, and offset solvers, and legacy-only parameters,
  axiom entry points, and Skolem helpers. `smt.string_solver=seq` remains
  an alias for `nseq`; `smt.string_solver=empty` continues to select
  `theory_seq_empty`.
  https://github.com/Z3Prover/z3/pull/11908
- Remove fallback to the legacy sequence solver for QF_BVRE and correct
  default string-solver selection.
  https://github.com/Z3Prover/z3/pull/11827, https://github.com/Z3Prover/z3/pull/11753
- Share nseq axiom builders through `seq::axioms`. Disable sequence
  character coalescing unconditionally and remove nseq-specific
  normalization of arithmetic equalities.
  https://github.com/Z3Prover/z3/pull/11903, https://github.com/Z3Prover/z3/pull/11821,
  https://github.com/Z3Prover/z3/pull/11817
- Pin sequence and regex derivative operation caches in their own trail
  and clear XOR operation caches on reset.
  https://github.com/Z3Prover/z3/pull/11917, https://github.com/Z3Prover/z3/pull/11907

### Fixes

- **Models:** fix stale `m_values` caches, invalid map/mapi models,
  array-select lengths, context-independent beta-redex recognition,
  unbounded model-evaluator fallback, and a datatype model-construction
  crash.
  https://github.com/Z3Prover/z3/pull/11844, https://github.com/Z3Prover/z3/pull/11826,
  https://github.com/Z3Prover/z3/pull/11846, https://github.com/Z3Prover/z3/pull/11845,
  https://github.com/Z3Prover/z3/pull/11837, https://github.com/Z3Prover/z3/pull/11889
- **Cancellation and robustness:** correct cancellation recovery,
  dispatch, conflict dependencies, product cancellation, cache-retry
  safety, and power dependencies. Prevent stack overflow on cyclic power
  bases, unsigned overflow in `replace_all_split`, and incorrect regex
  loop bounds.
  https://github.com/Z3Prover/z3/pull/11919, https://github.com/Z3Prover/z3/pull/11923,
  https://github.com/Z3Prover/z3/pull/11943, https://github.com/Z3Prover/z3/pull/11938,
  https://github.com/Z3Prover/z3/pull/11913, https://github.com/Z3Prover/z3/pull/11804,
  https://github.com/Z3Prover/z3/pull/11914
- Address map/mapi/fold/foldi regressions, z3test and CI regressions,
  timeout regressions without reintroducing #11790, fuzzer findings,
  audit edge cases, and GCC warnings.
  https://github.com/Z3Prover/z3/pull/11814, https://github.com/Z3Prover/z3/pull/11791,
  https://github.com/Z3Prover/z3/pull/11797, https://github.com/Z3Prover/z3/pull/11798,
  https://github.com/Z3Prover/z3/pull/11757, https://github.com/Z3Prover/z3/pull/11787,
  https://github.com/Z3Prover/z3/pull/11874
- Cache fresh variables in the ambient context. Correct `str.to_int`
  root substitution and sequence-model length evaluation.
  https://github.com/Z3Prover/z3/pull/11724, https://github.com/Z3Prover/z3/pull/11128,
  https://github.com/Z3Prover/z3/pull/11130

Version 5.4.2
==============

- **Bit-vector preprocessing:** add the `bv-canonical-sums` tactic and
  simplifier, enabled by default in the QF_BV preamble. Canonicalize linear
  sums and balance equalities to improve adder sharing during bit-blasting.
  A size guard compares the bit-blasted sums and their context, keeping
  only smaller encodings.
  Disable the step with `tactic.qfbv.preamble.canonical_sums.enabled=false`;
  configure its guard with `.size_guard` and `.size_guard_max_bits` under
  `tactic.qfbv.preamble.canonical_sums`.
  https://github.com/Z3Prover/z3/pull/11887
- **Tactic inspection and controls:** add the SMT-LIB `display-tactic`
  command to inspect built-in pipelines and their effective parameters
  without running them. Expose named QF_BV preamble and post-bit-blasting
  steps through `tactic.qfbv.*` settings, including per-step enable switches
  and `tactic.qfbv.aig.max_memory`. Allow user settings to override tuned
  defaults while retaining explicitly forced parameters.
  https://github.com/Z3Prover/z3/pull/11758, https://github.com/Z3Prover/z3/pull/11781,
  https://github.com/Z3Prover/z3/pull/11793
- Restore QF_BV preprocessing lost during refactoring. Reapply parameters
  when dependent-expression tactics rebuild their simplifiers, including
  repeated applications, multiple subgoals, and translated tactics.
  Restrict bit-vector sharing rewrites to bit-vector applications.
  https://github.com/Z3Prover/z3/pull/11737, https://github.com/Z3Prover/z3/pull/11759,
  https://github.com/Z3Prover/z3/pull/11851
- Enable `sat.branching.stale_lowest` by default: when VSIDS
  activities are stale after a conflict, prefer the lowest-index unassigned
  variable instead of the activity heap's tie order. Set the option to
  `false` to restore the previous branching behavior.
  https://github.com/Z3Prover/z3/pull/11912
- Revert general quantifier-polarity handling during SMT internalization
  introduced in 5.4.0. Handle both polarities specifically for generated
  universal quantifiers from array/lambda equality rewrites, using fresh
  Skolem witnesses for their negative occurrences. Distinguish quantifiers
  with different Skolem IDs during hash-consing.
  https://github.com/Z3Prover/z3/pull/11638, https://github.com/Z3Prover/z3/pull/11644
- Preserve the equality-propagation justification when merging a newly
  internalized equality atom with true.
  https://github.com/Z3Prover/z3/pull/11658
- Store theory variable IDs as full-width integers instead of signed
  24-bit fields, preventing truncation and crashes at 8,388,608 variables.
  https://github.com/Z3Prover/z3/pull/11655
- Handle canceled or unsuccessful model searches in Spacer's global
  subsumption without dereferencing a missing model.
  https://github.com/Z3Prover/z3/pull/11635
- Restore tactic, probe, and simplifier registration in CMake static
  builds through a generated source file, with explicit build dependencies
  for Windows and other parallel builds.
  https://github.com/Z3Prover/z3/pull/11660
- Extend Lean proof reconstruction for integer difference logic and
  linear Real arithmetic, including the plan-21, DTP, and tta_startup
  benchmark examples. Keep ITEs folded in EUF and array lemmas to reduce
  reconstruction cost.
  https://github.com/Z3Prover/z3/pull/11661
- Address narrowing-conversion, signedness, and ignored-result build
  warnings in solver code, examples, and tests.
  https://github.com/Z3Prover/z3/pull/11666
- Bound recursive-function unfolding in the rewriter and model evaluator
  with `rewriter.max_recfun_unfoldings` (default: `100000`), avoiding
  unbounded simplification during assertion processing and evaluation.
  Discard recursive-function guards introduced in popped user scopes,
  preventing stale definitions from causing crashes or incorrect results.
  https://github.com/Z3Prover/z3/pull/11665, https://github.com/Z3Prover/z3/pull/11879
- Improve cancellation and resource accounting in nonlinear monomial
  propagation, Horner/Grobner processing, and Diophantine substitution.
  Restore LP bookkeeping after interrupted cone maximization.
  https://github.com/Z3Prover/z3/pull/11677, https://github.com/Z3Prover/z3/pull/11723,
  https://github.com/Z3Prover/z3/pull/11783, https://github.com/Z3Prover/z3/pull/11673
- Preserve cancellation across nested command-context assertion processing
  so repeated short-timeout checks do not silently lose their timeout.
  https://github.com/Z3Prover/z3/pull/11942
- Prevent unsound Optimize ITE-bound rewrites when recursive definitions
  or equivalent function applications hide dependencies on the objective.
  https://github.com/Z3Prover/z3/pull/11636
- Correct the order of reported MaxSMT interval endpoints when negating
  penalty objectives. Preserve completed lexicographic objectives'
  infinitesimal bounds and expose committed integer bounds to later
  unboundedness checks.
  https://github.com/Z3Prover/z3/pull/11634, https://github.com/Z3Prover/z3/pull/11745,
  https://github.com/Z3Prover/z3/pull/11721
- Retain satisfying assignments and assumptions during isolated Symba
  objective maximization, preventing bounded objectives from being
  reported as unbounded. Reject invalid polynomial-curve certificates at
  sample points before invoking expensive solver checks.
  https://github.com/Z3Prover/z3/pull/11722, https://github.com/Z3Prover/z3/pull/11705
- Correct array lambda-default reasoning on large and unknown-cardinality
  index domains, including uninterpreted sorts that may have finite models.
  Do not equate array defaults across stores without the required domain
  guarantees. Unsupported lambda-default cases may conservatively return
  `unknown` instead of an incorrect result.
  https://github.com/Z3Prover/z3/pull/11701, https://github.com/Z3Prover/z3/pull/11944
- Preserve relevance of generated witnesses for quantified lambda arrays,
  including witnesses normalized through Boolean rewriting. Avoid
  repeated MBQI expansion over finite model arrays and fix a final-check
  loop when array reasoning reports incompleteness.
  https://github.com/Z3Prover/z3/pull/11935, https://github.com/Z3Prover/z3/pull/11795,
  https://github.com/Z3Prover/z3/pull/11852
- Restore MBQI's model-consistent interpretation of integer division,
  modulo, remainder, and Real division when a symbolic divisor is zero.
  https://github.com/Z3Prover/z3/pull/11692
- Complete array model conversion in `ackermannize_bv` when conversion
  introduces new abstraction constants for reads beneath functions.
  https://github.com/Z3Prover/z3/pull/11676
- Correct negative-dividend bounds in the SAT/EUF arithmetic solver and
  negative-numeral encoding in `bit2int`. Fix modular-residue substitution
  in quantifier elimination and return explicit false results from `qe2`.
  https://github.com/Z3Prover/z3/pull/11756, https://github.com/Z3Prover/z3/pull/11835,
  https://github.com/Z3Prover/z3/pull/11884, https://github.com/Z3Prover/z3/pull/11693
- Keep legacy Grobner normalization sound when coefficients are oversized
  or resource limits interrupt scaling. Prevent crashes while reflecting
  unsimplified zero products after cancellation.
  https://github.com/Z3Prover/z3/pull/11930, https://github.com/Z3Prover/z3/pull/11931
- Count all arithmetic equalities and numerals in static feature analysis,
  preventing unsuitable difference-logic solver selection. Query the
  strongest native arithmetic bounds across equivalent enodes, retaining
  strictness when bounds have the same value.
  https://github.com/Z3Prover/z3/pull/11867, https://github.com/Z3Prover/z3/pull/11951
- Keep inequality-only arithmetic normalization settings from rewriting
  equalities, reducing construction-order sensitivity in division queries.
  https://github.com/Z3Prover/z3/pull/11698
- Make equal integers hash identically in GMP builds, independent of their
  internal representation, and correct checked 64-bit arithmetic edge cases.
  https://github.com/Z3Prover/z3/pull/11823, https://github.com/Z3Prover/z3/pull/11740
- Constrain the empty set to be inactive in the Boolean abstraction used
  for finite-set cardinalities, and project model blockers onto the set
  expressions relevant to size terms. This does not resolve every
  relevancy-dependent finite-set cardinality case.
  https://github.com/Z3Prover/z3/pull/11755
- Use the general SMT setup for `QF_DT` formulas containing other theories,
  including bit-vectors introduced by `dt2bv`. Visit each container
  equivalence class once during nested datatype occurs checks.
  https://github.com/Z3Prover/z3/pull/11841, https://github.com/Z3Prover/z3/pull/11691
- Preserve the original canonical declaration root through chained
  polymorphic instantiation, avoiding missed axiom instances.
  https://github.com/Z3Prover/z3/pull/11900
- Correct n-ary probe parsing so the first argument is not counted twice.
  Allow tactic applications to retain satisfiable subgoals using
  `keep_sat_subgoals`, without changing solver or `check-sat` behavior.
  https://github.com/Z3Prover/z3/pull/11752, https://github.com/Z3Prover/z3/pull/11743,
  https://github.com/Z3Prover/z3/pull/11813
- Preserve registered parameter module names across global parameter resets.
  https://github.com/Z3Prover/z3/pull/11784
- Roll back sort names after failed datatype declarations, reject wrapped
  negative bit-vector `extract` indices, and avoid crashes when built-in
  and uninterpreted sorts share a name.
  https://github.com/Z3Prover/z3/pull/11657, https://github.com/Z3Prover/z3/pull/11894,
  https://github.com/Z3Prover/z3/pull/11893
- Parse WCNF weights and hard-clause thresholds without fixed-width
  overflow. Honor formula selections, including empty selections, in
  nested TPTP includes while retaining required type declarations.
  https://github.com/Z3Prover/z3/pull/11890, https://github.com/Z3Prover/z3/pull/11899
- Restore HORN solving with proof production enabled. Do not label bounds
  derived by nonlinear legacy arithmetic as linear Farkas certificates,
  preventing unsound interpolating cores in Spacer. Correct proof
  checking when unit-resolution premises repeat.
  https://github.com/Z3Prover/z3/pull/11699, https://github.com/Z3Prover/z3/pull/11854,
  https://github.com/Z3Prover/z3/commit/b343f18e1
- Extend Lean proof reconstruction to set operations, subset relations,
  constant arrays over arbitrary sorts, and products of integer terms.
  Split large certificates into module chains and reduce quadratic proof
  shapes when replaying deeply nested Boolean formulas.
  https://github.com/Z3Prover/z3/pull/11696, https://github.com/Z3Prover/z3/pull/11738
- Reduce sequence evaluation-cache invalidation and redundant LP
  registration overhead without changing solver results.
  https://github.com/Z3Prover/z3/pull/11802
- Reuse valid user-owned Java native caches under group-owned Windows
  profiles, retaining compatibility with elevated processes and private
  extraction fallbacks.
  https://github.com/Z3Prover/z3/pull/11939
- **Java distribution change:** remove shared standalone Java/Maven
  packaging and optional Maven Central deployment from the Nightly and
  Release workflows. Java bindings remain in native platform ZIPs;
  standalone packaging workflows and Maven/Gradle consumer checks remain
  available for validation.
  https://github.com/Z3Prover/z3/pull/11725

Version 5.4.1
==============

- Extend F*/Pulse typed proof replay with guarded integer and Real
  product-equality clauses.
  https://github.com/Z3Prover/z3/pull/11629
- Make native checker regression expectations independent of proof-search
  choices and generated Skolem numbering, while retaining checks for
  pending proof obligations.
  https://github.com/Z3Prover/z3/commit/16291f1c56342c84698e4d6d6042cd8fb339070d

Version 5.4.0
==============

- **Integer exponentiation and API compatibility:** add SMT-LIB
  `(** Int Int)` with an Int result. `Z3_mk_power` and Python `**` now use
  integer exponentiation when both operands are Int, instead of returning
  a Real expression. Negative integer exponents yield zero except for
  bases 1 and -1; coerce an operand to Real for reciprocal semantics.
  Exponent zero yields one, including `(** 0 0)`.
  https://github.com/Z3Prover/z3/pull/11211
- **Total Real exponentiation:** specify powers of zero and negative
  bases, preserve odd rational roots and reciprocals, and align rewriting,
  arithmetic refinement, purification, and exact model evaluation.
  Exponent zero always yields one; zero to a nonzero exponent is zero.
  Negative bases have their usual value for reduced rational exponents
  with odd denominators, and yield zero for other Real exponents.
  Add F* mathematical specifications and proofs for these semantics.
  General transcendental solving remains incomplete.
  https://github.com/Z3Prover/z3/pull/11211
- Stop model-evaluation loops involving symbolic division, modulo, and
  remainder inside ITEs and quantifiers. Leave symbolic arithmetic
  residual instead of repeatedly introducing zero-divisor guards;
  preserve concrete zero-divisor model lookup and ordinary nonzero
  evaluation without overriding Boolean rewrite statuses.
  https://github.com/Z3Prover/z3/pull/11620
- Correct comparisons of distinct algebraic roots whose isolating
  intervals overlap, and retain the strongest lower bound when
  simplifying arithmetic conjunctions.
  https://github.com/Z3Prover/z3/pull/11599, https://github.com/Z3Prover/z3/pull/11604
- Return Pareto points on continuous Real arithmetic fronts instead of
  indefinitely climbing through dominating models. Support both the
  nonlinear-real and general SMT optimization paths, including problems
  with uninterpreted functions, integer terms, and assumptions.
  https://github.com/Z3Prover/z3/pull/11470, https://github.com/Z3Prover/z3/pull/11477
- Eliminate supported linear Int/Real quantifiers in hard constraints
  before optimization. Compare the `qe` and `qe_rec` results with an SMT
  equivalence check; retain the original constraint on disagreement,
  failure, or resource exhaustion.
  https://github.com/Z3Prover/z3/pull/11475
- Certify unbounded integer and mixed arithmetic objectives along
  polynomial curves, with unit-direction fallbacks and the
  `opt.optsmt_unbounded_curve` switch. Share resource budgets with
  projection checks and preserve cancellation.
  https://github.com/Z3Prover/z3/pull/11452
- Correctly commit relaxation-seeded optima in `pd-maxres`, preserving
  earlier objectives during lexicographic optimization. Avoid null-model
  dereferences when extracting correction sets, and retain base-model
  labels in arithmetic optimization.
  https://github.com/Z3Prover/z3/pull/11469, https://github.com/Z3Prover/z3/pull/11468,
  https://github.com/Z3Prover/z3/pull/11372
- Accumulate colliding soft-constraint weights during MaxSMT dualization.
  Correct bounds, threshold encodings, and model reconstruction when
  optimizing sums of zero/one ITEs.
  https://github.com/Z3Prover/z3/pull/11561, https://github.com/Z3Prover/z3/pull/11585
- **FiniteSet simplification:** integrate local bounded-filter rewrites
  into ordinary simplification and SMT solving. Handle unused binders,
  fixed points, independent guards, and minima/maxima over the same finite
  domain with capture-safe substitution. Propagate existing memberships
  through newly registered set operations.
  https://github.com/Z3Prover/z3/pull/11456, https://github.com/Z3Prover/z3/pull/11511
- Bound finite-set cardinality by the exact size of the element domain
  when available, rejecting oversized Boolean, bit-vector, enumeration,
  and nested finite-set cardinalities.
  https://github.com/Z3Prover/z3/pull/11455
- Defer array lambda-default axioms to final checking, skipping irrelevant
  lambdas and avoiding unnecessary defaults for singleton lambda classes
  used only by pointwise non-array consumers.
  https://github.com/Z3Prover/z3/pull/11463
- Respect quantifier polarity during SMT internalization, including
  existential and negative universal occurrences (reverted in 5.4.2;
  see the generated-quantifier replacement above).
  https://github.com/Z3Prover/z3/pull/11562
- Re-bind residual and projected variables in quantifier-elimination
  results instead of exposing fresh free constants.
  https://github.com/Z3Prover/z3/pull/11559
- Skip `eq2bv` when recursive definitions are registered. Guard oversized
  cardinality thresholds in `lia2card` instead of converting them to
  out-of-range cardinality parameters.
  https://github.com/Z3Prover/z3/pull/11622, https://github.com/Z3Prover/z3/pull/11586
- Enable all disabled recursive-function guards named by an unsat core
  in each re-search round, reducing repeated solver restarts while
  preserving breadth-first unfolding.
  https://github.com/Z3Prover/z3/pull/11523
- Prefer non-recursive constructors when deciding existing recognizers
  of recursive datatypes. Restrict fresh-value enumeration during model
  construction to the requested sort's recursive dependency group,
  avoiding irrelevant datatype expansion and excessive memory use.
  https://github.com/Z3Prover/z3/pull/11461, https://github.com/Z3Prover/z3/pull/11489
- Detect recursive datatype cycles through nested arrays, sequences, and
  finite sets, retaining the membership and equality dependencies needed
  to explain conflicts. Fix iterator invalidation during datatype subterm
  propagation.
  https://github.com/Z3Prover/z3/pull/11597, https://github.com/Z3Prover/z3/pull/11598
- Decompose sequence `nth` equations only when the index is known to be
  in bounds, and preserve length constraints on nested sequence elements
  during model construction.
  https://github.com/Z3Prover/z3/pull/11549, https://github.com/Z3Prover/z3/pull/11550
- Add opt-in relevant-first activity-based case splitting through
  `smt.case_split_relevant_first=true` (default: `false`).
  Fix stale delayed-heap variables causing crashes with `smt.case_split=4`
  across search rounds.
  https://github.com/Z3Prover/z3/commit/06093c136,
  https://github.com/Z3Prover/z3/pull/11460
- Extend the existing `is-qffp` and `is-qffpbv` probes to enumeration
  expressions. Insert `dt2bv` before Ackermannization in the shared
  floating-point preamble, retaining the SMT fallback for unsupported uses.
  https://github.com/Z3Prover/z3/pull/11506
- Correct FMA significand extraction for small floating-point formats,
  including `FP(2,3)`, preserving sticky bits and exact results.
  https://github.com/Z3Prover/z3/pull/11488
- Keep assumptions contradicted at level zero in SAT unsat cores.
  Clear popped variable expressions and cached assertions in the
  incremental SAT solver so reused variable indices do not expose stale
  formulas.
  https://github.com/Z3Prover/z3/pull/11474, https://github.com/Z3Prover/z3/pull/11481
- Guard Spacer concretization against null models, preserve query-root
  lifetime across repeated fixedpoint queries, and correct Debug
  proof-mode setup and invalid clause-shape assertions for normalized
  datatype lemmas. Fix QBMC proof reconstruction for recursive rules,
  including trace-level bindings, facts, and hyper-resolution positions.
  https://github.com/Z3Prover/z3/pull/11487, https://github.com/Z3Prover/z3/pull/11540,
  https://github.com/Z3Prover/z3/pull/11605, https://github.com/Z3Prover/z3/commit/70af3813f
- **Proof-mode pipelines:** skip selected unsupported formula
  transformations at their own tactic or simplifier stage, allowing
  proof-capable stages to continue. Preserve existing explicit proof-mode
  rejections and keep SLS available. Reject custom simplifiers that omit
  required proofs or provide proofs of different assertions.
  https://github.com/Z3Prover/z3/pull/11547, https://github.com/Z3Prover/z3/pull/11533
- Preserve proof-converter scope and composition across case splits,
  retain existential quantifier rewrite certificates, and construct scoped
  non-ground demodulator instantiations under quantifiers.
  https://github.com/Z3Prover/z3/pull/11528, https://github.com/Z3Prover/z3/pull/11530,
  https://github.com/Z3Prover/z3/pull/11531
- Preserve integer modulo's unspecified zero-divisor completion in
  `bit2int`; lower to bit-vector remainder only for known nonzero numeral
  divisors. Correct rewrite-proof ownership and pseudo-Boolean proof
  lemmas whose missing premises made them invalid.
  https://github.com/Z3Prover/z3/pull/11529, https://github.com/Z3Prover/z3/pull/11539
- Extend F*/Pulse checking with typed integer and Real arithmetic,
  supplied Farkas certificates, integer equality/order consequences,
  term-ITE and Boolean definition axioms, and sort-generic ITE rewrites.
  Add sorted constant folding and an inhabited typed-root model for the
  document-proof prototype.
  https://github.com/Z3Prover/z3/pull/11462, https://github.com/Z3Prover/z3/pull/11495,
  https://github.com/Z3Prover/z3/pull/11497, https://github.com/Z3Prover/z3/pull/11498,
  https://github.com/Z3Prover/z3/pull/11537, https://github.com/Z3Prover/z3/pull/11554
- Extend typed F* replay with guarded nonzero-divisor integer division
  and modulo, Real equality/order certificates, integer factor
  permutations, and selected scoped quantifier rewrites. Add bounded
  linear consequences and product-sign/equality reconstruction for Int
  and Real arithmetic; synthesized coefficients remain untrusted and
  are checked by the verified replay. Make native LP certificate and
  parameter decoding stack-safe.
  https://github.com/Z3Prover/z3/pull/11578, https://github.com/Z3Prover/z3/pull/11606,
  https://github.com/Z3Prover/z3/pull/11618
- Scope-check binder certificates and extend quantified, positive/negative
  NNF, and typed Skolem replay, including Hilbert-epsilon bridges.
  Make Cherry checker traversal stack-safe and show readable pending
  proof conditions in both native backends. Unsupported and over-budget
  steps remain explicit obligations; these additions do not establish
  unconditional end-to-end SMT-LIB soundness.
  https://github.com/Z3Prover/z3/pull/11450, https://github.com/Z3Prover/z3/pull/11478,
  https://github.com/Z3Prover/z3/pull/11493, https://github.com/Z3Prover/z3/pull/11503,
  https://github.com/Z3Prover/z3/pull/11515
- Expand Lean reconstruction to supported mixed Int/Real coercions,
  integer remainder, Real absolute value, and propositional
  pseudo-Boolean constraints. Handle deeper and wider proofs, large
  Farkas conflicts, and Gomory cuts. Check division, modulo, remainder,
  absolute-value axioms, and Boolean-constant EUF/Tseitin steps natively.
  Add an on-demand Lean workflow sharing its driver with CI.
  https://github.com/Z3Prover/z3/pull/11442, https://github.com/Z3Prover/z3/pull/11451,
  https://github.com/Z3Prover/z3/pull/11519, https://github.com/Z3Prover/z3/pull/11521,
  https://github.com/Z3Prover/z3/pull/11539
- Extend Lean reconstruction to arrays, sets, array maps, enumeration
  datatypes, and uninterpreted functions combined with Int/Real
  arithmetic. Support arrays of enumerations, additional constant-array
  rewrites, and large `distinct` constraints through the clause log.
  https://github.com/Z3Prover/z3/pull/11588, https://github.com/Z3Prover/z3/pull/11592,
  https://github.com/Z3Prover/z3/pull/11602
- Accept scripts containing print-only and optimization commands when
  certifying unsatisfiable hard assertions in Lean; this does not certify
  optimization optimality. Reduce reconstruction cost for deep ITE
  chains, propositional lemmas, and balanced arithmetic sums.
  https://github.com/Z3Prover/z3/pull/11623
- Handle empty inputs to Python `PbEq`, `PbLe`, and `PbGe`, returning
  the appropriate Boolean constraint instead of raising an unpacking
  error.
  https://github.com/Z3Prover/z3/pull/11621
- Print n-ary bit-vector concatenations as nested binary SMT-LIB
  `concat` applications so printed formulas can be parsed back.
  https://github.com/Z3Prover/z3/pull/11551
- Prevent AST and API object reference-count overflow under extreme
  sharing by saturating their reference counts.
  https://github.com/Z3Prover/z3/commit/472ec49dd,
  https://github.com/Z3Prover/z3/commit/6283c6564
- **Java packaging:** include Linux ARM64 in platform and universal JARs,
  and attach standalone JARs to Nightly downloads. Add source/Javadoc
  companions, validated Maven repository bundles, an optional POM-only
  platform selector, and Maven/Gradle consumer checks. Use Maven platform
  classifiers `linux-x86_64`, `linux-aarch_64`, `windows-x86_64`, and
  `osx-aarch_64`. Maven Central deployment is opt-in and requires explicitly
  configured coordinates and publication settings.
  https://github.com/Z3Prover/z3/pull/11454, https://github.com/Z3Prover/z3/pull/11457,
  https://github.com/Z3Prover/z3/pull/11472, https://github.com/Z3Prover/z3/pull/11483,
  https://github.com/Z3Prover/z3/pull/11484, https://github.com/Z3Prover/z3/pull/11494,
  https://github.com/Z3Prover/z3/pull/11518
- Reuse bundled Java native libraries across JVM restarts with a verified
  per-user cache and atomic publication, retaining private-copy fallbacks
  for ClassLoader ownership conflicts. Honor the configured compression
  level when writing native JAR entries.
  https://github.com/Z3Prover/z3/pull/11496, https://github.com/Z3Prover/z3/pull/11492
- Release the OCaml runtime lock during fixedpoint queries, optimization
  checks, and tactic application; reacquire it when needed by `on_clause`
  callbacks.
  https://github.com/Z3Prover/z3/pull/11476, https://github.com/Z3Prover/z3/pull/11479
- Restore `split-clause` registration in static library builds, update
  Bazel's `rules_foreign_cc` dependency for current CMake/platform support,
  and shorten benchmark paths for Windows checkouts.
  https://github.com/Z3Prover/z3/pull/11526, https://github.com/Z3Prover/z3/pull/11490,
  https://github.com/Z3Prover/z3/pull/11510

**Acknowledgements:** Thanks to Gabriel Ebner (Cherry proof checking),
Hiroshi Unno (OCaml bindings), Jason E. Aten (QBMC proof reconstruction),
Jean-Frédéric Etienne (SMT branching and recursive-function unfolding),
Lev Nachmanson (optimization, SAT fixes, and Lean/native proof checking),
msuad (@msuadOf; floating-point enumeration probes),
nieyuanhong (Java packaging and Maven integration), and Prajval Arora
(MaxSMT fixes) for their contributions to this release.


Version 5.3.3
==============

- **Java release packages:** add API-only, platform-specific, and universal
  JARs to GitHub release artifacts. Bundled-native packages cover Linux x64,
  Windows x64, and macOS arm64; the universal JAR contains all three.
  Fall back to extracting and loading the bundled Z3 and JNI libraries when
  conventional native-library loading fails. Preserve `z3.skipLibraryLoad`
  and Java 8 compatibility. Gate release publication on source/version
  consistency, checksums, and native smoke tests; include provenance and
  validation reports. This does not add Maven publishing.
  https://github.com/Z3Prover/z3/pull/11434, https://github.com/Z3Prover/z3/pull/11441
- **MaxSMT performance:** bound core-guided optimization using the linear
  relaxation of hard constraints, and try integral soft-literal assignments
  from the relaxation before extracting cores. This improves problems with
  cardinality, pseudo-Boolean, and linear arithmetic constraints.
  Enable by default with `opt.maxres.lp_relaxation`, with a separate
  `opt.maxres.lp_relaxation_rlimit` budget. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/11428
- Simplify modular inverse equalities over compound arithmetic expressions,
  including distributed sums and constant offsets, using bounded,
  coefficient-reducing rewrites.
  https://github.com/Z3Prover/z3/pull/11365
- Fix incorrect transcendental results by validating actual witness
  intervals before widening enclosures and linking transcendental variables
  to their expanded polynomial definitions. Guard inverse-trigonometric
  and inverse-hyperbolic cancellation rewrites by their valid domains.
  https://github.com/Z3Prover/z3/pull/11364, https://github.com/Z3Prover/z3/pull/11438
- Fix incremental symbolic Real-to-floating-point rounding using a direct
  linear-real encoding that preserves all five rounding modes, signed zero,
  subnormals, ties, and overflow. Preserve NaN congruence across raw-bit
  constructors, uninterpreted functions, and array boundaries without
  restricting legal NaN signs or payloads.
  https://github.com/Z3Prover/z3/pull/11421, https://github.com/Z3Prover/z3/pull/11419
- Correct signed bit-vector modulus in integer blasting and avoid unsound
  folding of nested symbolic rotations at non-power-of-two widths.
  https://github.com/Z3Prover/z3/pull/11417
- Resolve datatype match constructors using the scrutinee's instantiated
  sort. Detect recursive datatype cycles through sequence concatenations
  and equivalence classes, and correct subterm polarity, conflict
  dependencies, relevance, and antisymmetry. Reject unsupported nested
  recursion in `:subterm` declarations instead of producing incorrect results.
  https://github.com/Z3Prover/z3/pull/11418, https://github.com/Z3Prover/z3/pull/11411
- Preserve singleton cardinalities for datatype array fields with singleton
  ranges, including arrays over infinite index domains. Thanks to Roberto
  Pettinau.
  https://github.com/Z3Prover/z3/pull/11330
- Keep finite-set cardinality completion state consistent with its Boolean
  subsolver across backtracking, preventing spurious zero-cardinality
  equations and incorrect `unsat` results.
  https://github.com/Z3Prover/z3/pull/11440
- Leave injectivity axioms unrefined when a passive bound variable repeats,
  avoiding a stronger, unsound axiom.
  https://github.com/Z3Prover/z3/pull/11439
- Preserve already guarded recursive-function bodies instead of moving
  sibling conjuncts into case guards, avoiding unnecessary eager
  internalization and sequence-solving regressions.
  https://github.com/Z3Prover/z3/pull/11423
- Correct `last_indexof` positions in concatenated sequences, including
  symbolic-length prefixes and overlapping matches. Fully simplify
  `str.indexof` with empty patterns and large offsets.
  https://github.com/Z3Prover/z3/pull/11328, https://github.com/Z3Prover/z3/pull/11412
- Honor sequence-theory timeouts and resource limits during equation
  normalization, axiom processing, and fixed-length construction.
  Bound eager normalization during cancellation-suspended callbacks and
  retain unfinished work for interruptible propagation.
  https://github.com/Z3Prover/z3/pull/11331, https://github.com/Z3Prover/z3/pull/11356
- Avoid stack overflow when processing deeply nested sequence
  concatenations in quantified String/Regex problems.
  https://github.com/Z3Prover/z3/pull/11410
- Avoid distributing shared conjunctions repeatedly during clause
  flattening, including conjunctions already encoded by an earlier
  incremental check.
  https://github.com/Z3Prover/z3/pull/11308, https://github.com/Z3Prover/z3/pull/11334
- Clear polling-timer deadlines when the last timer ends, so later
  checks in the same context are not spuriously cancelled.
  https://github.com/Z3Prover/z3/pull/11350
- Harden C API validation for out-of-range subgoal indices, excessive
  constructor accessor counts, and null algebraic or floating-point
  arguments. Reject overflowing `int2bv` widths, negative `bit2bool`
  indices, and unsupported one-argument Real-to-FP conversions without
  out-of-bounds accesses.
  https://github.com/Z3Prover/z3/pull/11399, https://github.com/Z3Prover/z3/pull/11406,
  https://github.com/Z3Prover/z3/pull/11397, https://github.com/Z3Prover/z3/pull/11398
- Treat zero values for `sls.restart_base`, `smt.qi.profile_freq`,
  `smt.arith.branch_cut_ratio`, and `smt.arith.nl.horner_frequency` as one,
  avoiding division-by-zero crashes.
  https://github.com/Z3Prover/z3/pull/11400, https://github.com/Z3Prover/z3/pull/11432
- Preserve negated bounds in Spacer's bound-expansion generalizer.
  Correct residual reverse arcs in its min-cut support, fixing
  nontermination and incorrect cuts with `spacer.iuc=2`.
  https://github.com/Z3Prover/z3/pull/11404, https://github.com/Z3Prover/z3/pull/11401
- Extend F*/Pulse checking of finite-field rewrites and bounded exhaustive
  theory lemmas, and replay polynomial-ideal certificates built from
  definition equations and positive premises.
  https://github.com/Z3Prover/z3/pull/11358, https://github.com/Z3Prover/z3/pull/11368
- Expand F*/Pulse bit-vector checking with scoped fresh-bit projections,
  extraction over arithmetic, conditionals, and binary concatenations,
  bounded evaluation, and symbolic addition normalization. Add checked
  nonlinear factor-sign rewrites and integer rounding cuts.
  https://github.com/Z3Prover/z3/pull/11367, https://github.com/Z3Prover/z3/pull/11416,
  https://github.com/Z3Prover/z3/pull/11371, https://github.com/Z3Prover/z3/pull/11430
- Extend F*/Pulse checking of universal-block flattening, unused Skolem
  blocks, and integer-indexed array-store disequalities. Make proof
  traversal and native marshaling stack-safe, and bound shared-expression
  expansion to prevent Cherry stack and allocation crashes.
  Unsupported and over-budget proof steps remain explicit unverified
  obligations.
  https://github.com/Z3Prover/z3/pull/11348, https://github.com/Z3Prover/z3/pull/11359,
  https://github.com/Z3Prover/z3/pull/11366,
  https://github.com/Z3Prover/z3/commit/e9bfb315f
- Improve Lean reconstruction of clausal certificates with propositional
  CNF bridge proofs and tactic-based propagation lemmas. Trim clause logs
  from 4 KB, and fix native proof-trimmer handling of never-added clauses,
  conflicts, repeated literals, and nested negations in Boolean arguments.
  https://github.com/Z3Prover/z3/pull/11355, https://github.com/Z3Prover/z3/pull/11424,
  https://github.com/Z3Prover/z3/pull/11429
- Retain all built-in tactic, probe, and simplifier registrations in
  JavaScript/WebAssembly static builds without whole-archive linking.
  https://github.com/Z3Prover/z3/pull/11353
- Publish stable source tarballs as explicit GitHub release assets.
  Derive Bazel shared-library names from the Z3 version and correct
  Windows executable and static-library names.
  https://github.com/Z3Prover/z3/pull/11370, https://github.com/Z3Prover/z3/pull/11414
- Remove duplicate OCaml native-link inputs, normalize Python install
  paths, and fix compiler warnings, standalone CMake compatibility, and
  tagless Git version descriptions.
  https://github.com/Z3Prover/z3/commit/7d4758a82


Version 5.3.2
==============

- **QF_LRA performance:** reduce simplex and bound-propagation overhead by
  deriving bounds only for columns that can use them, honoring the configured
  equality-propagation setting, and skipping redundant bound assertions.
  Add fast paths for small-integer arithmetic and fused rational operations,
  and update pivot rows in place to avoid temporary arithmetic objects.
  Skip unchanged preprocessing passes and avoid repeated allocation of
  expression marks during arithmetic sign analysis. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/11253, https://github.com/Z3Prover/z3/pull/11256,
  https://github.com/Z3Prover/z3/pull/11288, https://github.com/Z3Prover/z3/pull/11292
- Further optimize the LP kernel with bounded small-fraction fast paths,
  deferred bound-explanation construction, and matrix-row buffer swaps.
  Fix rational addition and subtraction when the result aliases an input.
  https://github.com/Z3Prover/z3/pull/11306
- Honor LP timeouts and charge pivot work against resource limits without
  leaving the solver unusable after cancellation. Respect resource limits
  during nonlinear common-factor exploration and unconditional recursive-function
  expansion, avoiding runaway work and recursive-expansion overflows.
  https://github.com/Z3Prover/z3/pull/11283, https://github.com/Z3Prover/z3/pull/11316,
  https://github.com/Z3Prover/z3/pull/11294
- **macOS PyPI wheel compatibility:** normalize platform version tags for
  macOS 11 and later to `macosx_<major>_0_<arch>`, instead of using the build
  machine's minor version. For example, `macosx_26_5_arm64` becomes
  `macosx_26_0_arm64`, and `macosx_13_3_x86_64` becomes
  `macosx_13_0_x86_64`. This prevents pip from rejecting otherwise compatible
  wheels as unsupported on the platform. Apply the normalization to both
  local builds and packages assembled from release archives; preserve the
  major/minor tags used by macOS 10.x. Thanks to Kevin Turcios.
  https://github.com/Z3Prover/z3/pull/11300
- Reduce Python FFI round trips when constructing expressions, and fix
  retrieving sorts from `AstVector`, including indexing, slicing, and
  translated vectors.
  https://github.com/Z3Prover/z3/pull/11299, https://github.com/Z3Prover/z3/pull/11302
- Reduce cgo and WebAssembly calls and temporary sort allocations in the Go
  and JavaScript bindings. Cache arithmetic operand sorts within JavaScript
  operations and defer sort-name lookup until an error is reported.
  Thanks to Kevin Turcios.
  https://github.com/Z3Prover/z3/pull/11310, https://github.com/Z3Prover/z3/pull/11317
- Fix JavaScript `Sort.cast` validation for uninterpreted sorts, arrays,
  finite sets, and datatypes so expressions of a different sort are rejected.
  Thanks to Kevin Turcios.
  https://github.com/Z3Prover/z3/pull/11309
- Restore variable elimination for expanded `define-fun` macros without
  weakening the protection for recursive definitions. Reduce temporary
  arithmetic during integer patching.
  https://github.com/Z3Prover/z3/pull/11235, https://github.com/Z3Prover/z3/pull/11297
- Fix array-conflict justifications that omitted index-equality dependencies,
  and prevent variable capture when rewriting constant arrays, lambdas, and
  array maps.
  https://github.com/Z3Prover/z3/pull/11296, https://github.com/Z3Prover/z3/pull/11233,
  https://github.com/Z3Prover/z3/pull/11282
- Propagate congruence through stores and maps over lambda arrays in the
  legacy SMT array solver, fixing incorrect `sat` results for derived-array
  equalities, including aliases and datatype fields.
  https://github.com/Z3Prover/z3/pull/11322
- Correct the default value of array stores over singleton index domains in
  SAT/SMT (`sat.smt=true`), preventing incorrect `sat` and `unsat` results for
  single- and multi-index arrays. Thanks to Roberto Pettinau.
  https://github.com/Z3Prover/z3/pull/11324
- When `rewriter.expand_store_eq=true`, count stores on both sides of an
  array equality before requiring equal constant-array base values. This
  avoids incorrect `unsat` results when the combined stores cover the domain.
  Thanks to Roberto Pettinau.
  https://github.com/Z3Prover/z3/pull/11326
- Restore MBQI model finding for quantified floating-point problems by
  preserving wrapped uninterpreted-function applications instead of adding
  unnecessary quantified bridge axioms. Handle both floating-point and
  rounding-mode results.
  https://github.com/Z3Prover/z3/pull/11320
- Recheck integer feasibility after nonlinear bound optimization to prevent
  incorrect `sat` results and invalid models for floor/remainder constraints.
  https://github.com/Z3Prover/z3/pull/11263
- Preserve negative finite-set memberships during model construction, fix
  finite-set union cardinality assertions, and prevent filtering crashes on
  Boolean arrays.
  https://github.com/Z3Prover/z3/pull/11262, https://github.com/Z3Prover/z3/pull/11227,
  https://github.com/Z3Prover/z3/pull/11261
- Propagate sequence equalities through term-valued ITEs to avoid missing
  branch equalities and producing invalid models.
  https://github.com/Z3Prover/z3/pull/11286
- Enable scoped model completion during Spacer term-graph projection so
  undefined conditions in inactive ITE branches receive consistent values.
  https://github.com/Z3Prover/z3/pull/11241
- Fix destination-context ownership in OCaml translation bindings and
  prevent double deletion of shared contexts during parallel finalization.
  https://github.com/Z3Prover/z3/pull/11284, https://github.com/Z3Prover/z3/pull/11285
- Record finite-field polynomial-ideal proof evidence through preprocessing,
  classic SMT, and SAT/EUF, making it available through `get-proof`.
  Thanks to Romain Soulat.
  Fix finite-field proof-justification lifetimes and duplicate EUF theory
  notifications after a user scope is popped.
  https://github.com/Z3Prover/z3/pull/11228,
  https://github.com/Z3Prover/z3/commit/640a28927,
  https://github.com/Z3Prover/z3/commit/31d9fd1ce
- Add opt-in clausal SMT search proof logging with `smt.clause_proof` and
  verified F* checking. Expand native proof marshaling and checked arithmetic,
  bit-vector, datatype, and quantified rewrite coverage. Build standalone
  OCaml and Cherry proof checkers and publish checksummed executable packages.
  Stabilize arithmetic and bit-vector proof verification without increasing
  proof budgets, and replay a fixed QF_BV benchmark corpus.
  Unsupported proof steps remain explicit unverified obligations.
  https://github.com/Z3Prover/z3/pull/11264,
  https://github.com/Z3Prover/z3/commit/b7d22e4e2,
  https://github.com/Z3Prover/z3/commit/871cad48c,
  https://github.com/Z3Prover/z3/commit/943faccf3
- Add a benchmark-driven Pulse checker repair workflow that publishes
  proposed F* sources, portable patches, and validation evidence as artifacts.
  Run-specific issues describe the updates for maintainer-directed Copilot
  integration; incomplete candidates are explicitly marked and are not
  integrated automatically.
  https://github.com/Z3Prover/z3/commit/85f45b637
- Extend Lean reconstruction for UF and linear Real/Int arithmetic, certify
  additional integer theory lemmas, and fix proof-trimmer pruning.
  https://github.com/Z3Prover/z3/pull/11224, https://github.com/Z3Prover/z3/pull/11276
- Avoid duplicate shared-library copies in Unix distribution archives and
  restore static `libz3.a` packaging. Fix nightly static-library builds when
  language bindings are enabled, restoring the shared-library and binding
  configuration after the static build, including on failure.
  https://github.com/Z3Prover/z3/pull/11252, https://github.com/Z3Prover/z3/pull/11287,
  https://github.com/Z3Prover/z3/commit/b455012d9


Version 5.3.1
==============

- Add native `Complex` arithmetic with `(complex.make re im)`, `(complex.real z)`, `(complex.imag z)`,
  overloaded `+`, `-`, `*`, `/`, and equality. Simplification reduces complex
  arithmetic to pairs of Reals, supported by the default arithmetic solver,
  SAT/EUF arithmetic, and `qfnra-nlsat`. Division computes
  `((ac+bd)/(c*c+d*d), (bc-ad)/(c*c+d*d))` for `(a+bi)/(c+di)`,
  using totalized Real division, including at zero. Complex numbers have no
  ordering. C, C++, .NET, Java, OCaml, JavaScript/TypeScript, and Python APIs
  expose the sort, constructor, projections, arithmetic, and typed model values.
- Fix unsound nonlinear-arithmetic exponentiation bounds: reverse exponent
  inequalities for bases below one and guard base-crossing refinements against
  negative exponents. Add F* counterexamples and soundness proofs for the corrected
  bounds. Fixes #11179.
  https://github.com/Z3Prover/z3/commit/caa5da241
- Extend higher-order quantifier matching to nested Boolean connectives, array-store
  candidates, and arithmetic comparisons over array selections.
  https://github.com/Z3Prover/z3/commit/30dd4fe48
- Extend Lean proof reconstruction to QF_UF and QF_LRA refutations from the legacy
  SMT proof object, including predicates whose arguments are all Boolean. Record
  arithmetic conflict and propagation coefficients for exact replay.
  https://github.com/Z3Prover/z3/pull/11176
- Extend the F*/Pulse proof checker with unified, scoped proof-DAG checking,
  memoization, verified Boolean normalization and bounded truth-table rewrites,
  commutativity rules, and ground array theory-lemma checking. Keep unsupported
  steps as explicit unverified obligations.
  https://github.com/Z3Prover/z3/commit/a1636cc9e,
  https://github.com/Z3Prover/z3/commit/ee33c3f64,
  https://github.com/Z3Prover/z3/commit/11306ced8
- Fix excessive Clang-CL warnings and compiler-warning flags leaking into Windows
  linker options. Avoid an unnecessary signed 128-bit division in finite-field
  inversion that caused static-link failures.
  https://github.com/Z3Prover/z3/commit/1414db069
- Build Unix distribution binaries without embedded debug information to reduce
  archive size. https://github.com/Z3Prover/z3/pull/11182


Version 5.3.0
==============

This release contains substantial contributions:
- The build system is updated and consolidated to use CMake exclusively. Thanks to Alex Reinking
- It includes a first version of a Finite Field theory solver. Thanks to Romain Soulat.


- Add QF_FF (finite field) logic support, imported from the community branch
  RSoulatIOHK/z3:codex/qf-ff. Thanks to Romain Soulat.
  https://github.com/Z3Prover/z3/pull/11019, https://github.com/Z3Prover/z3/pull/11020
- Add a higher-order quantifier solver. https://github.com/Z3Prover/z3/pull/10639
- Add associative and sequence EUF plugins. https://github.com/Z3Prover/z3/pull/10752
- Add native Boolean proof certificates and Lean reconstruction for QF_LRA and QF_UF
  refutations, including Real and uninterpreted-sort ITE terms, multiple uninterpreted
  sorts, and Boolean arguments to uninterpreted functions. Outline long refutations
  into bounded Lean lemmas for scalable proof replay.
  https://github.com/Z3Prover/z3/pull/11017, https://github.com/Z3Prover/z3/pull/11085,
  https://github.com/Z3Prover/z3/pull/11143, https://github.com/Z3Prover/z3/pull/11144,
  https://github.com/Z3Prover/z3/pull/11167, https://github.com/Z3Prover/z3/pull/11168
- Introduce a generalized Parikh engine and integrate `seq.power` into the sequence
  solver and legacy string solver. Thanks to Clemens Eisenhofer.
  https://github.com/Z3Prover/z3/pull/10701, https://github.com/Z3Prover/z3/pull/10705,
  https://github.com/Z3Prover/z3/pull/10695, https://github.com/Z3Prover/z3/pull/10719,
  https://github.com/Z3Prover/z3/pull/10599, https://github.com/Z3Prover/z3/pull/10565,
  https://github.com/Z3Prover/z3/pull/10532
- Add a recfun finder simplifier and rework recursive-function/lambda handling in MBQI
  and `theory_recfun`, fixing several recursive-function soundness and incompleteness
  issues. Thanks to Jean-Frédéric Etienne.
  https://github.com/Z3Prover/z3/pull/10829, https://github.com/Z3Prover/z3/pull/10859,
  https://github.com/Z3Prover/z3/pull/10843, https://github.com/Z3Prover/z3/pull/10887,
  https://github.com/Z3Prover/z3/pull/10895, https://github.com/Z3Prover/z3/pull/10904,
  https://github.com/Z3Prover/z3/pull/10828, https://github.com/Z3Prover/z3/pull/10814
- Rework the CMake build system: relocatable pkg-config metadata, `z3::libz3` as the
  preferred consumption target, a reworked component graph, support for co-installed
  static/shared packages, a relaxed CMake version requirement (3.26), and refreshed
  build documentation. Thanks to Alex Reinking.
  https://github.com/Z3Prover/z3/pull/10909, https://github.com/Z3Prover/z3/pull/10840,
  https://github.com/Z3Prover/z3/pull/10839, https://github.com/Z3Prover/z3/pull/10830,
  https://github.com/Z3Prover/z3/pull/10741, https://github.com/Z3Prover/z3/pull/10734,
  https://github.com/Z3Prover/z3/pull/10733, https://github.com/Z3Prover/z3/pull/10717,
  https://github.com/Z3Prover/z3/pull/10716, https://github.com/Z3Prover/z3/pull/10753,
  https://github.com/Z3Prover/z3/pull/10710, https://github.com/Z3Prover/z3/pull/10751
- Add `smt.qi.update_generation` parameter to control quantifier-instance generation
  updates on re-internalization. Thanks to N. Swamy.
  https://github.com/Z3Prover/z3/pull/11103
- Add cross-platform solver-determinism checks and a series of fixes that make solver
  output reproducible across platforms (random-seed parsing, AST-construction order,
  signed/unsigned char handling, and more). Thanks to Guido Martínez.
  https://github.com/Z3Prover/z3/pull/11102, https://github.com/Z3Prover/z3/pull/11116,
  https://github.com/Z3Prover/z3/pull/11109, https://github.com/Z3Prover/z3/pull/11113,
  https://github.com/Z3Prover/z3/pull/11098, https://github.com/Z3Prover/z3/pull/11099,
  https://github.com/Z3Prover/z3/pull/11117, https://github.com/Z3Prover/z3/pull/11105,
  https://github.com/Z3Prover/z3/pull/11104, https://github.com/Z3Prover/z3/pull/11082,
  https://github.com/Z3Prover/z3/pull/11076, https://github.com/Z3Prover/z3/pull/11077,
  https://github.com/Z3Prover/z3/pull/11057, https://github.com/Z3Prover/z3/pull/11058,
  https://github.com/Z3Prover/z3/pull/11066, https://github.com/Z3Prover/z3/pull/11067,
  https://github.com/Z3Prover/z3/pull/11068, https://github.com/Z3Prover/z3/pull/11059,
  https://github.com/Z3Prover/z3/pull/11021
- Improve nonlinear and multi-objective optimization: share single/multi-objective
  search bounds, optimize real and algebraic objectives over nlsat cells (OMT for
  QF_NRA), enumerate Pareto fronts for pure NRA problems, and fix soundness and
  robustness issues with unbounded and quantified objectives. Continue lexicographic
  optimization after an unbounded objective. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/11023, https://github.com/Z3Prover/z3/pull/11119,
  https://github.com/Z3Prover/z3/pull/10957, https://github.com/Z3Prover/z3/pull/10947,
  https://github.com/Z3Prover/z3/pull/10936, https://github.com/Z3Prover/z3/pull/10923,
  https://github.com/Z3Prover/z3/pull/10921, https://github.com/Z3Prover/z3/pull/10914,
  https://github.com/Z3Prover/z3/pull/10911, https://github.com/Z3Prover/z3/pull/10908,
  https://github.com/Z3Prover/z3/pull/10901, https://github.com/Z3Prover/z3/pull/10896,
  https://github.com/Z3Prover/z3/pull/10890, https://github.com/Z3Prover/z3/pull/10847,
  https://github.com/Z3Prover/z3/pull/10783, https://github.com/Z3Prover/z3/pull/10765,
  https://github.com/Z3Prover/z3/pull/10736, https://github.com/Z3Prover/z3/pull/10725,
  https://github.com/Z3Prover/z3/pull/10724, https://github.com/Z3Prover/z3/pull/10723,
  https://github.com/Z3Prover/z3/pull/10722, https://github.com/Z3Prover/z3/pull/10718,
  https://github.com/Z3Prover/z3/pull/10687, https://github.com/Z3Prover/z3/pull/10661,
  https://github.com/Z3Prover/z3/pull/10658
- Pin GitHub Actions workflows to full-length commit SHAs for supply-chain security.
  Thanks to Dan Fiedler. https://github.com/Z3Prover/z3/pull/11108
- Use shared smart constructors and fix union normalization in symbolic regex
  derivatives. Thanks to Margus Veanes.
  https://github.com/Z3Prover/z3/pull/10926, https://github.com/Z3Prover/z3/pull/10920
- Parallelize the GCC LTO link step in the CMake build. Thanks to Andrew Teylu.
  https://github.com/Z3Prover/z3/pull/10556
- Fix floating-point division normalization. Thanks to 1sgtpepper.
  https://github.com/Z3Prover/z3/pull/10216
- Fix correctness, incompleteness, and robustness issues affecting solving and models,
  including MBQI returning `unknown` on array model values over uninterpreted sorts;
  thread-safety defects in parallel SMT reached via the QF_BV fallback; array-theory
  give-up for uninterpreted lambda uses; incorrect floating-point results for symbolic
  Real-to-FloatingPoint rounding, extreme integer exponents, `fp.rem` truncation, and
  `fp.fma` rounding; unsound `unsat`/`sat` results from nonlinear-arithmetic power
  lemmas, transcendental function bounds, and NLSAT atan2 refinements; unsound
  quantifier elimination and recursive-function body axiom reification; use-after-free
  and segfault fixes in `bv2int`, term enumeration, and `mk_power_axiom`; and cycle
  and soundness fixes in the sequence solver for `seq.power` and sequence extraction.
  https://github.com/Z3Prover/z3/pull/11164, https://github.com/Z3Prover/z3/pull/11166,
  https://github.com/Z3Prover/z3/pull/11162, https://github.com/Z3Prover/z3/pull/11159,
  https://github.com/Z3Prover/z3/pull/11160, https://github.com/Z3Prover/z3/pull/10888,
  https://github.com/Z3Prover/z3/pull/10610, https://github.com/Z3Prover/z3/pull/10611,
  https://github.com/Z3Prover/z3/pull/11005, https://github.com/Z3Prover/z3/pull/11004,
  https://github.com/Z3Prover/z3/pull/11038, https://github.com/Z3Prover/z3/pull/11039,
  https://github.com/Z3Prover/z3/pull/10971, https://github.com/Z3Prover/z3/pull/10630,
  https://github.com/Z3Prover/z3/pull/11066, https://github.com/Z3Prover/z3/pull/10970,
  https://github.com/Z3Prover/z3/pull/10594, https://github.com/Z3Prover/z3/pull/10713,
  https://github.com/Z3Prover/z3/pull/10624
- Fix various incremental-solving and model-completion bugs: MBQI loops on quantified
  finite-array equalities, incorrect `unsat` for extensionally equal small-domain arrays
  with `sat.smt=true`, constant arrays over uninterpreted sorts returning `unsat`, and
  preserving fixed datatype accessors in batched `get-consequences`.
  https://github.com/Z3Prover/z3/pull/10937, https://github.com/Z3Prover/z3/pull/10982,
  https://github.com/Z3Prover/z3/pull/11071, https://github.com/Z3Prover/z3/pull/11002
- Preserve cached special-relation declarations after pop to prevent use-after-free
  during model construction. https://github.com/Z3Prover/z3/pull/11141
- Respect known sequence length lower bounds when creating fresh model values.
  Fixes #7664. https://github.com/Z3Prover/z3/pull/11123
- Restore opt-in default for forall distribution (`smt.distribute_forall=false`).
  https://github.com/Z3Prover/z3/pull/11163
- Honor binary exponents in Z3Py `FPVal`. https://github.com/Z3Prover/z3/pull/11161
- Avoid regex unfolding for provably out-of-range substring offsets, and keep symbolic
  regex ranges out of ground equivalence checks.
  https://github.com/Z3Prover/z3/pull/11165, https://github.com/Z3Prover/z3/pull/11091
- Fix stack overflow in seq concat/length-limit handling.
  https://github.com/Z3Prover/z3/pull/11042
- Install a non-exiting error handler when creating JNI contexts so errors become
  managed `Z3Exception`s, and document the default C API error handler's `exit(1)`
  behavior. https://github.com/Z3Prover/z3/pull/11148
- JS/WASM bindings: defer GC finalizers during async calls, use a per-module async
  mutex, and cancel abandoned calls. https://github.com/Z3Prover/z3/pull/11001
- Reject backslash in quoted symbols per the SMT-LIB 2.5+ spec, and reject loose de
  Bruijn variables in constant-based quantifiers.
  https://github.com/Z3Prover/z3/pull/10869, https://github.com/Z3Prover/z3/pull/10617


Version 5.2.0
==============
 - skipped because npmjs uses z3-solver with 5.2.0 already.

Version 5.1.0
==============
- New monadic regex solver enabled by default (`smt.seq.regex_monadic=true`).
  The solver uses live-state traversal and interval-refinement products for improved
  regex constraint solving, with semilinear length abstraction for regular expressions.
  https://github.com/Z3Prover/z3/pull/10466, https://github.com/Z3Prover/z3/pull/10472,
  https://github.com/Z3Prover/z3/pull/10455, https://github.com/Z3Prover/z3/pull/10389
- Add seq::monadic: configurable orientation (retry default) for reading regex memberships,
  light Antimirov cofactor mode, DNF replacement with depth-first search, and unsat-core extraction.
  Thanks to Margus Veanes.
  https://github.com/Z3Prover/z3/pull/10519, https://github.com/Z3Prover/z3/pull/10323,
  https://github.com/Z3Prover/z3/pull/10366
- FPA rewriter simplifications for `fma` with zero multiplier. Fixes #8185.
  Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/9038
- LP-based nonlinear bound optimization for cross-nested conflicts; nonlinear bound optimization
  moved into monomial_bounds for improved NLA performance.
  https://github.com/Z3Prover/z3/pull/10180, https://github.com/Z3Prover/z3/pull/10434
- NLA: re-linearize violated monomials with fixed factors at final check; run bound squeeze
  before nonlinear engines and back off satisfiable nlsat probes.
  Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/10521
- Fix strict optimization objective reporting to preserve strict-real suprema in LRA path.
  Fixes #10534. https://github.com/Z3Prover/z3/pull/10269
- Fix intblast soundness for array-derived BV equalities (`smt.bv.solver=2`).
  https://github.com/Z3Prover/z3/pull/10485
- Fix `str.at` soundness inside regular expressions.
  https://github.com/Z3Prover/z3/pull/10495
- Fix ill-sorted UF rewriting in fpa2bv for quantified Float32 arrays.
  https://github.com/Z3Prover/z3/pull/10486
- Fix duplicate enode internalization for quantified Float32 datatype terms.
  https://github.com/Z3Prover/z3/pull/10482
- Fix unsigned underflow of cardinality bounds in PB internalization.
  https://github.com/Z3Prover/z3/pull/10515
- Fix assertion violation in `lp_bound_propagator` for columns with non-zero delta.
  https://github.com/Z3Prover/z3/pull/10438
- Fix variable-divisor mod divisibility lemmas.
  https://github.com/Z3Prover/z3/pull/10514
- Fix cached root index when negating algebraic numbers; reject rational values in algebraic root accessors.
  https://github.com/Z3Prover/z3/pull/10530, https://github.com/Z3Prover/z3/pull/10531
- Fix `elim-term-ite` simplifier soundness: add missing auxiliary variable constraints.
  https://github.com/Z3Prover/z3/pull/10244
- Fix `euf_arith_plugin` missing `uminus` implementation.
  https://github.com/Z3Prover/z3/pull/10243
- Fix QF_NRA: avoid degree-80 perfect-square factoring blowup by raising default prime trials.
  https://github.com/Z3Prover/z3/pull/10506
- Fix `smtlib2_compliant` mode: Int/Real sort mismatch in `coeffs2app` caused `unsat` to return `unknown`.
  https://github.com/Z3Prover/z3/pull/10204
- Fix parallel mode exits `unknown` immediately for QF_BV due to reason-string mismatch.
  https://github.com/Z3Prover/z3/pull/10183
- Fix spacer: harden `get_cex_depth`/`get_rules_along_trace` against malformed traces.
  https://github.com/Z3Prover/z3/pull/10500
- Fix qe2: eliminate fresh undeclared constant leak; fix nonlinear term in MBP from term_graph representative selection.
  https://github.com/Z3Prover/z3/pull/10186
- Fix nested datatype declaration printing. https://github.com/Z3Prover/z3/pull/10433
- Fix regex ITE propagation. https://github.com/Z3Prover/z3/pull/10431
- Fix non-ground regex fallback relevance. https://github.com/Z3Prover/z3/pull/10527
- Fix #10435: inverted path index may reinsert the same enode repeatedly into candidate set for instantiation; use periodic compression.
  https://github.com/Z3Prover/z3/commit/15010422f4901d3199137d3cac6ead732a15b04a
- Reject declarations that clash with built-in signatures (pi, euler). https://github.com/Z3Prover/z3/pull/10411
- Reduce per-cell bignum allocation in HNF `pivot_column_non_fractional` for improved performance.
  https://github.com/Z3Prover/z3/pull/10497
- Avoid full-column rescan on each delta halving in `lar_solver::init_model`.
  https://github.com/Z3Prover/z3/pull/10217
- Optimize SMT arithmetic parameters to be object-local in Optimize.
  https://github.com/Z3Prover/z3/pull/10484
- Normalize `fp.add` operands during FP rewriting and FPA→BV lowering.
  https://github.com/Z3Prover/z3/pull/10501
- Bound the work done when a term is retired from dioph_eq. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/10503
- Make `string_hash` independent of `char` signedness. Thanks to Michael Tautschnig.
  https://github.com/Z3Prover/z3/pull/10163
- Sequence AST-creating arguments in rewriters for cross-compiler determinism. Thanks to Michael Tautschnig.
  https://github.com/Z3Prover/z3/pull/10165
- Fix unsigned BV-to-FP exponent narrowing. Thanks to 1sgtpepper.
  https://github.com/Z3Prover/z3/pull/10189
- Fix polymorphic application arity validation. Thanks to 1sgtpepper.
  https://github.com/Z3Prover/z3/pull/10179
- Fix ASAN memory leak by removing unused `m_fixed_val` in `undo_fixed_column`. Thanks to l46kok.
  https://github.com/Z3Prover/z3/pull/10199
- Fix `Solver.solutions(t)` lost solutions. Thanks to Daniel Tang.
  https://github.com/Z3Prover/z3/pull/10195
- Make axiom profiler logs reflect binding rewrites to eclass root. Thanks to Can Cebeci.
  https://github.com/Z3Prover/z3/pull/10446
- Fix `globalThis` usage instead of `global` in JavaScript API. Thanks to yhx-12243.
  https://github.com/Z3Prover/z3/pull/10249
- Export `killThreads` from z3-solver to allow Node.js thread cleanup.
  https://github.com/Z3Prover/z3/pull/10320
- Add MinGW build/test support in Windows CI.
  https://github.com/Z3Prover/z3/pull/10211
- Build warning improvements: `-Wcovered-switch-default`, `-Wignored-qualifiers`, `deprecated-copy-with-user-provided-copy`. Thanks to davedets.
  https://github.com/Z3Prover/z3/pull/10445, https://github.com/Z3Prover/z3/pull/10325, https://github.com/Z3Prover/z3/pull/10332


Version 5.0.0
==============
- A FiniteSets theory solver
  FiniteSets is a theory with a sort (FiniteSet S) for base sort S.
  Inhabitants of (FiniteSet S) are finite sets of elements over S.
  The main operations are creating empty sets, singleton sets, union, intersection, set difference, ranges of integers, subset modulo a predicate.
  Constraints are: membership, subset.
  The size of a set is obtained using set.size.
  It is possible to map a function over elements of a set using set.map.
  Support for set.range, set.map is partial.
  Support for set.size exists, but is without any optimization. The source code contains comments on ways to make it more efficient. File a GitHub issue if you want to contribute.s
- Add Python API convenience methods for improved usability. Thanks to Daniel Tang.
  - Solver.solutions(t) method for finding all solutions to constraints, https://github.com/Z3Prover/z3/pull/8633
  - ArithRef.__abs__ alias to integrate with Python's abs() builtin, https://github.com/Z3Prover/z3/pull/8623
  - Improved error message in ModelRef.__getitem__ to suggest using eval(), https://github.com/Z3Prover/z3/pull/8626
  - Documentation example for Solver.sexpr(), https://github.com/Z3Prover/z3/pull/8631
- Performance improvements by replacing unnecessary copy operations with std::move semantics for better efficiency.
  Thanks to Nuno Lopes, https://github.com/Z3Prover/z3/pull/8583
- Fix spurious sort error with nested quantifiers in model finder. `Fixes #8563`
- NLSAT optimizations including improvements to handle_nullified_poly and levelwise algorithm. Thanks to Lev Nachmanson.
- Add ASan/UBSan memory safety CI workflow for continuous runtime safety checking. Thanks to Angelica Moreira.
  https://github.com/Z3Prover/z3/pull/8856
- Add missing API bindings across multiple languages:
  - Python: BvNand, BvNor, BvXnor operations, Optimize.translate()
  - Go: MkAsArray, MkRecFuncDecl, AddRecDef, Model.Translate, MkBVRotateLeft, MkBVRotateRight, MkRepeat, and 8 BV overflow/underflow check functions
  - TypeScript: Array.fromFunc, Model.translate
  - OCaml: Model.translate, mk_re_allchar (thanks to Filipe Marques, https://github.com/Z3Prover/z3/pull/8785)
  - Java: as-array method (thanks to Ruijie Fang, https://github.com/Z3Prover/z3/pull/8762)
- Fix #7507: simplify (>= product_of_consecutive_ints 0) to true
- Fix #7951: add cancellation checks to polynomial gcd_prs and HNF computation
- Fix #7677: treat FC_CONTINUE from check_nla as FEASIBLE in maximize
- Fix assertion violation in q_mbi diagnostic output
- Fix memory leaks in model_based_opt def ref-counting
- Fix NoSuchFieldError in JNI for BoolPtr: use Z field descriptor and SetBooleanField
- Fix TypeScript Array.fromFunc to use f.ptr instead of f.ast for Z3_func_decl type
- Fix intblast ubv_to_int bug: add bv2int axioms for compound expressions
- Fix static analysis findings: uninitialized variables, bitwise shift undefined behavior, and null pointer dereferences
- Convert bv1-blast and blast-term-ite tactics to also expose as simplifiers for more flexible integration
- Change default of param lws_subs_witness_disc to true for improved NLSAT performance. Thanks to Lev Nachmanson.
- Nl2Lin integrates a linear under-approximation of a CAD cell by Valentin Promies for improved NLSAT performance on nonlinear arithmetic problems.
  https://github.com/Z3Prover/z3/pull/8982
- Fix incorrect optimization of mod in box mode. Fixes #9012
- Fix inconsistent optimization with scaled objectives in the LP optimizer when nonlinear constraints prevent exploration of the full feasible region.
  https://github.com/Z3Prover/z3/pull/8998
- Fix NLA optimization regression and improve LP restore_x handling.
  https://github.com/Z3Prover/z3/pull/8944
- Enable sum of monomials simplification in the optimizer for improved nonlinear arithmetic optimization.
- Convert injectivity and special-relations tactics to simplifier-based implementations for better integration with the simplifier pipeline.
  https://github.com/Z3Prover/z3/pull/8954, https://github.com/Z3Prover/z3/pull/8955
- Fix assertion violation in mpz.cpp when running with -tr:arith tracing.
  https://github.com/Z3Prover/z3/pull/8945
- Additional API improvements:
  - Java: numeral extraction helpers (getInt, getLong, getDouble for ArithExpr and BitVecNum). Thanks to Angelica Moreira, https://github.com/Z3Prover/z3/pull/8978
  - Java: missing AST query methods (isTrue, isFalse, isNot, isOr, isAnd, isDistinct, getBoolValue, etc.). Thanks to Angelica Moreira, https://github.com/Z3Prover/z3/pull/8977
  - Go: Goal, FuncEntry, Model APIs; TypeScript: Seq higher-order operations (map, fold). https://github.com/Z3Prover/z3/pull/9006
- Fix API coherence issues across Go, Java, C++, and TypeScript bindings.
  https://github.com/Z3Prover/z3/pull/8983
- Fix deep API bugs in Z3 C API (null pointer handling, error propagation).
  https://github.com/Z3Prover/z3/pull/8972
- Implement multivariate polynomial factorization via Hensel lifting. Replaces the prior stub
  implementation (factor_n_sqf_pp) with a working algorithm: evaluate away extra variables to
  reduce to bivariate, factor the univariate specialization, lift via linear Hensel lifting in
  Zp[x], and verify the result over Z[x,y]. For more than two variables, bivariate factors are
  checked against the original polynomial. Thanks to Lev Nachmanson.
- Add riscv64 Python wheel builds to nightly and release PyPI publishing.
  https://github.com/Z3Prover/z3/pull/9153
- Fix nlsat clear() crash: reset polynomial cache and root-atom assignments during solver
  destruction to prevent use-after-free heap corruption. Also fix scoped_numeral_vector copy
  constructor to read from the source operand instead of uninitialized self.
  https://github.com/Z3Prover/z3/pull/9150
- Fix #9030: in box mode optimization (opt.priority=box), each objective is now optimized
  independently using push/pop scopes, so adding or removing one objective no longer changes
  the optimal values of others.
- Fix assertion violation in isolate_roots for nested nlsat calls. Fixes #6871.
- Fix #9036: expand bounded integer quantifiers in qe-light when Fourier-Motzkin elimination
  fails due to non-unit coefficients. When all remaining quantified integers have explicit
  finite bounds and the product of domain sizes is at most 10000, the quantifier is unrolled
  into an explicit disjunction.
- Fix #8023: only skip adding an axiom clause when its satisfying literal is assigned at base
  level (scope 0). The previous optimization was unsound: literals can be retracted by
  backtracking, causing the string solver to miss propagations such as indexof(a,s) = -1 when
  contains(a,s) becomes false after backtracking.
- Fix lock contention in theory_diff_logic and theory_dense_diff_logic when using multi-threaded
  solving (smt.threads > 1). A diagnostic IF_VERBOSE(0,...) call was always acquiring the global
  verbose mutex, causing catastrophic contention when multiple threads internalized atoms.
  Fixes #8019.
- Fix string solver: move m_fixed insertion after check_long_strings guard to prevent premature
  marking of string variables with length > 20 as processed.
- Fix documentation for Z3_solver_to_dimacs_string: corrected the function name in the API
  comment. Thanks to Mark DenHoed, https://github.com/Z3Prover/z3/pull/9053
- Add global backbones to parallel architecture for smt.threads > 1. Backbone literals learned
  by any worker thread are broadcast to all others, improving search pruning in the shared search
  tree. Thanks to Ilana Shapiro.
  https://github.com/Z3Prover/z3/pull/9343
- Terminate on Demand and algorithmic bugfixes in the parallel search tree, including improved
  worker termination signaling and fixes to node-state management. Thanks to Ilana Shapiro.
  https://github.com/Z3Prover/z3/pull/9336
- Add adaptive growth knobs for Gröbner basis computation under arith.nl.grobner_adaptive.
  Allows tuning of Gröbner basis expansion rate for better NLA performance. Thanks to Arie.
  https://github.com/Z3Prover/z3/pull/9390
- Improvements to NLA lemmas for better nonlinear arithmetic solving. Thanks to Arie.
  https://github.com/Z3Prover/z3/pull/9391
- Throttle lia2card tactic in QF_NIA preamble to avoid combinatorial explosion on large instances.
  Thanks to Arie, https://github.com/Z3Prover/z3/pull/9362
- Fix smt: reset give-up state when escalating final_check level to prevent solver from
  incorrectly abandoning solvable instances. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/9408
- Fix double-free crash in anum by giving anum move semantics to prevent sort-triggered
  double-free. Thanks to Arie, https://github.com/Z3Prover/z3/pull/9320
- Fix lar_term equality operator to correctly compare terms. Thanks to Arie.
  https://github.com/Z3Prover/z3/pull/9284
- Prevent unsound solve-eqs elimination across recursive-function definitions.
  https://github.com/Z3Prover/z3/pull/9358
- Fix inverted logic of is-linear check in solve-eqs, #9311.
- Fix #9293: disable elim-uncnstr simplification under quantifiers to prevent unsound
  eliminations. Also fix #9234, #9309.
- Add exception protection for nlsat_tactic and try_for tactic to correctly handle cancellation
  and ensure robust exception propagation.
- Add smt.solve_eqs.linear parameter (default false). When set to true, restricts variable
  eliminations in solve-eqs to only use linear substitutions, avoiding cross-multiplication
  of nested substitutions.
- Fix null dereference in linearise_multi_pattern: reorder null check before side effect.
  https://github.com/Z3Prover/z3/pull/9427
- Add Go and OCaml API coverage: substitution, AST introspection, Spacer, and Goal completion
  APIs. https://github.com/Z3Prover/z3/pull/9277
- Fix two bugs in Python examples. Thanks to Guangyu (Gary) HU.
  https://github.com/Z3Prover/z3/pull/9303
- Add fold-unfold tactic as an alternative to solve-eqs for variable elimination using
  fold-unfold transformations. Also exposed as a simplifier.
- Handle SIGXCPU (OS timeout) like a regular `-T` timeout.  Users should make sure to set the soft limit below the hard one, as in `ulimit -S -t 30 -H -t 31` for a 30s soft limit, so SIGXCPU is delivered before SIGKILL.
- Add `z3regex` Python module to translate Python `re` module regex syntax into Z3 regular expression ASTs, bridging Python regex and Z3 string/regex solving.
  https://github.com/Z3Prover/z3/pull/10095
- Add `OP_RE_XOR` operator and union-find bisimulation algorithm for deciding ground regex equivalence. Thanks to Margus Veanes.
  https://github.com/Z3Prover/z3/pull/9804
- Improve regex NFA representation: treat each transition-regex leaf as a single bisimulation state for more precise equivalence checking. Thanks to Margus Veanes.
  https://github.com/Z3Prover/z3/pull/9871
- Port seq_split rule to master branch, improving sequence solver completeness. Thanks to Clemens Eisenhofer.
  https://github.com/Z3Prover/z3/pull/9840
- Add linear divisibility closure lemma for lp/nla solver: derive divisibility constraints from LP solutions to improve nonlinear arithmetic solving.
  https://github.com/Z3Prover/z3/pull/10107
- Add `bv_divrem_bounds_tactic`: new tactic for handling bounded bitvector division and remainder constraints (Issue 438).
  https://github.com/Z3Prover/z3/pull/10085
- Improve higher-order matching (ho_matching): fix imitation curry-order, instance-assembly ordering, variable shift bugs, and callback scope nesting. Defer ho-matching to lazy MAM and add throttle configurations.
- Improve pattern inference to handle binders correctly, support patterns with variables outside of scope, and fix variable shift.
- Improve generation accounting for quantifier instantiation.
  https://github.com/Z3Prover/z3/pull/10009
- Mark quantifier instances that lead to conflicts as relevant to improve solver pruning. Thanks to Can Cebeci.
  https://github.com/Z3Prover/z3/pull/10064
- Add constant-bound contradiction shortcut for string `<` (str.lt) constraints in `theory_seq` to quickly detect unsatisfiable string ordering constraints.
  https://github.com/Z3Prover/z3/pull/10112
- Add rlimit (resource limit) support in fixedpoint (Horn clause) parameters. Thanks to Eric Astor.
  https://github.com/Z3Prover/z3/pull/9798
- Support building a PyPI-publishable Pyodide (PEP 783) wheel for running Z3 in browser environments (WebAssembly). Thanks to Alcides Fonseca.
  https://github.com/Z3Prover/z3/pull/9891
- Add versioned shared object names in Bazel build rules for better ABI compatibility management. Thanks to Shantanu Gontia.
  https://github.com/Z3Prover/z3/pull/9838
- Go bindings: enable concurrent dec_ref for GC-driven finalizers, improving memory management in multi-goroutine use.
  https://github.com/Z3Prover/z3/pull/10002
- LP performance: batch fixed-column bound-witness linearization per row in `lar_solver` for improved arithmetic solving throughput.
  https://github.com/Z3Prover/z3/pull/10029
- LP performance: hoist loop-invariant pivot reads in HNF `pivot_column_non_fractional`.
  https://github.com/Z3Prover/z3/pull/10073
- Fix optimization soundness: validate strict optimization optima faithfully with delta-rational bounds.
  https://github.com/Z3Prover/z3/pull/10059
- Fix optimization soundness: preserve strict supremum/infimum optima with infinitesimal component.
  https://github.com/Z3Prover/z3/pull/10052
- Fix inconsistent optimization result with unvalidated LP bound.
  https://github.com/Z3Prover/z3/pull/10040
- Fix `elim_uncnstr` simplification disabled by manager-wide `has_type_vars()` flag (issue #6260).
  https://github.com/Z3Prover/z3/pull/10063
- Fix segfault in Horn clause solver on formulas with unused quantified variables.
  https://github.com/Z3Prover/z3/pull/10091
- Fix .NET API memory leak: NativeContext finalizer, delegate lifetime, and GC memory pressure registration.
  https://github.com/Z3Prover/z3/pull/10090
- Fix unsigned overflow in parallel solver conflict budget escalation.
  https://github.com/Z3Prover/z3/pull/10076
- Fix Spacer quantifier elimination: avoid assertion failure on extended arithmetic model values.
  https://github.com/Z3Prover/z3/pull/10096
- Fix non-termination in mod rewriter for symbolic modulus expressions.
  https://github.com/Z3Prover/z3/pull/10105
- Fix assertion violation in `bv2int_translator` when using `smt.bv.solver=2`.
  https://github.com/Z3Prover/z3/pull/10109
- Fix `seq_rewriter`: `re.range` with a provably-empty bound must produce the empty language.
  https://github.com/Z3Prover/z3/pull/10047
- Fix soundness regression in symbolic `re.range`: keep non-empty; fix range membership checking.
  https://github.com/Z3Prover/z3/pull/10017
- Fix `bv_rewriter`: keep `(= var concat)` intact so DER can eliminate the bound variable (issue #4525).
  https://github.com/Z3Prover/z3/pull/10034
- Fix `psmt` and `smt_parallel` infinite loops on theory-incomplete cubes; report unknown instead of hanging.
  https://github.com/Z3Prover/z3/pull/9983, https://github.com/Z3Prover/z3/pull/9999
- Fix `qsat`: decide quantifier-free goals so `qe2` returns `sat` instead of `unknown`.
  https://github.com/Z3Prover/z3/pull/9970
- Fix MBQI timeout regression: bound ho_var term enumeration and honor cancellation/timeout in bottom-up term enumeration.
  https://github.com/Z3Prover/z3/pull/9939, https://github.com/Z3Prover/z3/pull/9956
- Java API: `Sort.create()` now returns `EnumSort` instead of `DatatypeSort` for enumeration sorts, fixing the return type.
  https://github.com/Z3Prover/z3/pull/10104
- Thanks to several pull requests improving code quality and build compatibility. Thanks to David Detlefs, Nuno Lopes, Can Cebeci, and others.
  - https://github.com/Z3Prover/z3/pull/9800
  - https://github.com/Z3Prover/z3/pull/9879
  - https://github.com/Z3Prover/z3/pull/9883
  - https://github.com/Z3Prover/z3/pull/9892
  - https://github.com/Z3Prover/z3/pull/9903
  - https://github.com/Z3Prover/z3/pull/9906
  - https://github.com/Z3Prover/z3/pull/9923
  - https://github.com/Z3Prover/z3/pull/9933
  - https://github.com/Z3Prover/z3/pull/10020

Version 4.16.0
==============
- Add Go bindings to supported APIs

Version 4.15.8
==============
- Fix release pipeline to publish all supported python wheels properly.
- Re-enable npm tokens for publishing npm pacages.

Version 4.15.7
==============
- Bug fix release

Version 4.15.6
==============
- Optimize mpz (multi-precision integer) implementation using pointer tagging to reduce memory footprint and improve performance.
  https://github.com/Z3Prover/z3/pull/8447, thanks to Nuno Lopes.
- Fix macOS install_name_tool issue by adding -Wl,-headerpad_max_install_names linker flag to all dylib builds. Resolves
  "larger updated load commands do not fit" errors when modifying library install names on macOS.
  https://github.com/Z3Prover/z3/pull/8535, `fixes #7623`
- Optimize parameter storage by storing rational values directly in variant instead of using pointers. Thanks to Nuno Lopes.
  https://github.com/Z3Prover/z3/pull/8518
   
Version 4.15.5
==============
- NLSAT now uses the Level wise algorithm for projection. https://arxiv.org/abs/2212.09309
- Add RCF (Real Closed Field) API to TypeScript bindings, achieving feature parity with Python, Java, C++, and C# implementations. 
  The API includes 38 functions for exact real arithmetic with support for π, e, algebraic roots, and infinitesimals.
  https://github.com/Z3Prover/z3/pull/8225
- Add sequence higher-order functions (map, fold) to Java, C#, and TypeScript APIs. Functions include SeqMap, SeqMapi, SeqFoldl, and SeqFoldli
  for functional programming patterns over sequences.
  - Java API: https://github.com/Z3Prover/z3/pull/8226
  - C# API: https://github.com/Z3Prover/z3/pull/8227
  - TypeScript API included in https://github.com/Z3Prover/z3/pull/8228
- Add benchmark export functionality to C# and TypeScript APIs for exporting solver problems as SMTLIB2 benchmarks.
  https://github.com/Z3Prover/z3/pull/8228
- Fix UNKNOWN bug in search tree with inconsistent end state during nonchronological backjumping. The fix ensures all node closing
  occurs in backtrack to maintain consistency between search tree and batch manager state. Thanks to Ilana Shapiro.
  https://github.com/Z3Prover/z3/pull/8214
- Fix segmentation fault in dioph_eq.cpp when processing UFNIRA problems without explicit set-logic declarations. Added bounds checks
  before accessing empty column vectors. https://github.com/Z3Prover/z3/pull/8218, fixes #8208
- Migrate build and release infrastructure from Azure Pipelines to GitHub Actions, including CI workflows, nightly builds, and release packaging.
- Bug fixes including #8195
- Add functional datatype update operation to language bindings. The `datatype_update_field` function enables immutable updates
  to datatype fields, returning a modified copy while preserving the original datatype value.
  https://github.com/Z3Prover/z3/pull/8500
- Add comprehensive regex support to TypeScript API with 21 functions including Re, Loop, Range, Union, Intersect, Complement, 
  and character class operations. Enables pattern matching and regular expression constraints in TypeScript applications.
  https://github.com/Z3Prover/z3/pull/8499
- Add move constructor and move assignment operator to z3::context class for efficient resource transfer. Enables move semantics
  for context objects while maintaining safety with explicit checks against moved-from usage.
  https://github.com/Z3Prover/z3/pull/8508
- Add solve_for and import_model_converter functions to C++ solver API, achieving parity with Python API for LRA variable solving.
  https://github.com/Z3Prover/z3/pull/8465
- Add missing solver APIs to Java and C# bindings including add_string, set_phase, get_units, get_non_units, and get_levels methods.
  https://github.com/Z3Prover/z3/pull/8464
- Add polymorphic datatype APIs to Java and ML bindings for creating and manipulating parameterized datatypes.
  https://github.com/Z3Prover/z3/pull/8438, https://github.com/Z3Prover/z3/pull/8378
  https://github.com/Z3Prover/z3/pull/8507, https://github.com/Z3Prover/z3/pull/8467, https://github.com/Z3Prover/z3/pull/8494
- Add SLS (Stochastic Local Search) tactic as a separate worker thread for parallel solving. Thanks to Ilana Shapiro.
  https://github.com/Z3Prover/z3/pull/8263
- Add Windows ARM64 platform support for Python wheels, expanding platform coverage for ARM-based Windows systems.
  https://github.com/Z3Prover/z3/pull/8280
- Optimize bitvector operations for large bitwidths by avoiding unnecessary power-of-two computations in has_sign_bit and mod2k operations.
  Thanks to Nuno Lopes.
- Optimize linear arithmetic solver with throttled patch_basic_columns() calls, especially beneficial for unsatisfiable cases. 
  Thanks to Lev Nachmanson.
- Fix memory leak in undo_fixed_column when handling big number cleanup. Thanks to Lev Nachmanson.
- Fix assertion violation in mpzzp_manager::eq from non-normalized values during fresh variable peeking.
  https://github.com/Z3Prover/z3/pull/8439
- Fix memory corruption in Z3_polynomial_subresultants API where allocating result vector corrupted internal converter mappings.
  Restructured to complete polynomial computation before allocation. https://github.com/Z3Prover/z3/pull/8264, thanks to Lev Nachmanson.
- Fix missing newline after attributes in benchmark_to_smtlib_string output formatting. Thanks to Josh Berdine.
  https://github.com/Z3Prover/z3/pull/8276
- Fix NuGet packaging to handle dynamic glibc versions across different Linux distributions.
  https://github.com/Z3Prover/z3/pull/8474
- Preserve initial solver state with push/pop operations for multiple objectives optimization. Thanks to Lev Nachmanson.
  https://github.com/Z3Prover/z3/pull/8264


Version 4.15.4
==============
- Add methods to create polymorphic datatype constructors over the API. The prior method was that users had to manage 
  parametricity using their own generation of instances. The updated API allows to work with polymorphic datatype declarations
  directly.
- MSVC build by default respect security flags, https://github.com/Z3Prover/z3/pull/7988 
- Using a new algorithm for smt.threads=k, k > 1 using a shared search tree. Thanks to Ilana Shapiro.
- Thanks for several pull requests improving usability, including
  - https://github.com/Z3Prover/z3/pull/7955
  - https://github.com/Z3Prover/z3/pull/7995
  - https://github.com/Z3Prover/z3/pull/7947

Version 4.15.3
==============
- Add UserPropagator callback option for quantifier instantiations. It allows the user propagator to
  intercept quantifier instantiations. It can then inspect these in the callback. By returning false, 
  the callback signals that the instantiation should be discarded by the solver. The user propagator 
  is then able to apply finer control over instantiations. It can also use this mechanism to delay
  instantiations.
- Deprecate z3str3

Version 4.15.2
==============
- #7690, #7691 - fix leak introduced in arithmetic solver.

Version 4.15.1
==============
- #7672 - fix library header padding for install_name_tool
- enable E-matching and conditional equations in euf-completion tactic
- various bug fixes

Version 4.15.0
==============
- Improved integer cut algorithms for linear integer arithmetic.
  It integrates diophantine equation solving with stronger cuts.
- C and OCaml API for accessing numerics, thanks to Josh Berdine
- A minimal mcp server in src/api/z3mcp.py that can run locally.
- Bug fixes.


Version 4.14.1
==============
- Add ubv_to_int, sbv_to_int, int_to_bv to SMTLIB2 API.
- Fix nuget package regression omitting Microsoft.Z3.* files

Version 4.14.0
==============
- [SLS modulo theories](https://microsoft.github.io/z3guide/programming/Local%20Search/) engine v1 release.
- API for accessing term [depth and groundness](https://github.com/Z3Prover/z3/pull/7479).
- Two fixes to relevancy propagation thanks to Can Cebeci. Two instacnes where literals lemmas and axioms were not marked relevant and therefore not propagated to other theories. Theory lemmas are replayed during backjumping and have are now by default marked relevant. 
- A new API for solving LRA variables modulo constraints.
- Performance and bug fixes.

Version 4.13.4
==============
- several updates to emscripten including #7473
- add preliminary pyodie build
- address issues with Java bindings
- Include start of sls-smt functionality SLS modulo theories as co-processor to SMT core and stand-alone tactic.

Version 4.13.3
==============
- Fixes, including #7363
- Fix paths to Java binaries in release
- Remove internal build names from pypi wheels

Version 4.13.2
==============
- Performance regression fix. #7404

Version 4.13.1
==============
- single-sample cell projection in nlsat was designed by Haokun Li and Bican Xia. 
- using simple-checker together with and variable ordering supported by qfnra_tactic was developed by Mengyu Zhao (Linxi) and Shaowei Cai.

   The projection is described in paper by Haokun Li and Bican Xia,   [Solving Satisfiability of Polynomial Formulas By Sample - Cell Projection](https://arxiv.org/abs/2003.00409). The code ported from https://github.com/hybridSMT/hybridSMT.git

- Add API for providing hints for the solver/optimize contexts for which initial values to attempt to use for variables.
 The new API function are Z3_solver_set_initial_value and Z3_optimize_set_initial_value, respectively. Supply these functions with a Boolean or numeric variable, and a value. The solver will then attempt to use these values in the initial phase of search. The feature is aimed at resolving nearly similar problems, or problems with a predicted model and the intent is that restarting the solver based on a near solution can avoid prune the space of constraints that are initially infeasible.
 The SMTLIB front-end contains the new command (set-initial-value var value). For example,
 (declare-const x Int)
 (set-initial-value x 10)
 (push)
 (assert (> x 0))
 (check-sat)
 (get-model)
 produces a model where x = 10. We use (push) to ensure that z3 doesn't run a
 specialized pre-processor that eliminates x, which renders the initialization
 without effect.
 

Version 4.13.0
==============
- add ARM64 wheels for Python, thanks to Steven Moy, smoy

Version 4.12.6
==============
- remove expensive rewrite that coalesces adjacent stores
- improved Java use of reference queues thanks to Thomas Haas #7131
- fixes to conditional import of python library thanks to Cal Jacobson #7116
- include universe for constants that get removed during pre-processing #7121
- code improvements, Bruce Mitchener #7119
- fix nested callback handling for user propagators
- include ARM64 binaries in distribution
- added Julia API, Thanks to Yisu Remy Yang #7108

Version 4.12.5
==============
- Fixes to pypi setup and build for MacOS distributions
- A new theory solver "int-blast" enabled by using:
  - sat.smt=true smt.bv.solver=2
  - It solves a few bit-vector problems not handled by bit-blasting, especially if the bit-widths are large.
  - It is based on encoding bit-vector constraints to non-linear integer arithmetic.
- Optimizations to the arithmetic solver. Description: https://github.com/Z3Prover/doc/tree/master/arithmetic

Version 4.12.4
==============
- Re-release fixing a few issues with 4.12:
  - Python dependency on importlib.resources vs importlib_resources break automatic pypi installations. Supposedly fixed by conditioning dependency on Python 3.9 where the feature is built-in.
  - Missing release of arm64 for Ubuntu.
  - Futile attempt to streamline adding readme.md file as part of Nuget distribution. Nuget.org now requires a readme file. I was able to integrate the readme with the cmake build, but the cross-platform repackage in scripts/mk_nuget_task.py does not ingest a similar readme file with the CI pipelines.

Version 4.12.3
==============
- Alpha support for polymorphism.
  - SMTLIB3-ish, C, Python
  It adds the new command `(declare-type-var A)` that declares a symbol (in this case `A`) globally as a polymorphic type variable.
  The C API contains a new function `Z3_mk_type_variable` and a new enumeration case `Z3_TYPE_VAR` as a kind associated with sorts.
  All occurrences of `A` are treated as type variables. A function declaration whose signature uses `A` is treated as a shorthand
  for declarations of all functions that use instances of `A`.
  Assertions that use type variables are shorthands for assertions covering all instantiations.
- Various (ongoing) performance fixes and improvements to smt.arith.solver=6
- A working version of solver.proof.trim=true option. Proofs logs created when using sat.smt=true may be trimmed by running z3
  on the generated proof log using the option solver.proof.trim=true. 
- Optimizations LIA and NIA (linear integer arithmetic and non-linear integer (and real) arithmetic reasoning).
  smt.arith.solver=6 is the default for most use cases. It trails smt.arith.solver=2 in some scenarios and the gap has been either removed or reduced.
  smt.arith.solver=6 is complete for integrations of non-linear real arithmetic and theories, smt.arith.solver=2 is not. 
- qel: Light quantifier elimination based on term graphs (egraphs), and corresponding Model Based Projection for arrays and ADTs. Used by Spacer and QSAT.
- added real-closed fields features to C API, exposed more RCF over OCaml API
- fixes to FP

Version 4.12.2
==============
- remove MSF (Microsoft Solver Foundation) plugin
- updated propagate-ineqs tactic and implementing it as a simplifier, bound_simplifier.
  It now eliminates occurrences of "mod" operators when bounds information
  implies that the modulus is redundant. This tactic is useful for
  benchmarks created by converting bit-vector semantics to integer 
  reasoning.
- add API function Z3_mk_real_int64 to take two int64 as arguments. The Z3_mk_real function takes integers.
- Add _simplifiers_ as optional incremental pre-processing to solvers.
  They are exposed over the SMTLIB API using the command [`set-simplifier`](https://microsoft.github.io/z3guide/docs/strategies/simplifiers).
  Simplifiers are similar to tactics, but they operate on solver state that can be incrementally updated. 
  The exposed simplifiers cover all the pre-processing techniques used internally with some additional simplifiers, such as `solve-eqs`
  and `elim-predicates` that go beyond incremental pre-processing used internally. The advantage of using `solve-eqs` during pre-processing
  can be significant. Incremental pre-processing simplification using `solve-eqs` and other simplifiers that change interpretations 
  was not possible before.
- Optimize added to JS API, thanks to gbagan
- SMTLIB2 proposal for bit-vector overflow predicates added, thanks to aehyvari 
- bug fixes, thanks to Clemens Eisenhofer, hgvk94, Lev Nachmanson, and others


Version 4.12.1
==============
- change macos build to use explicit reference to Macos version 11. Hosted builds are migrating to macos-12 and it broke a user Issue #6539.

Version 4.12.0
==============
- add clause logging API.
  - The purpose of logging API and self-checking is to enable an array of use cases.
    - proof mining (what instantiations did Z3 use)? 
      - A refresh of the AxiomProfiler could use the logging API. 
        The (brittle) trace feature should be deprecated.
    - debugging
      - a built-in self certifier implements a custom proof checker for 
        the format used by the new solver (sat.euf=true).
    - other potential options:
      - integration into certified tool chains      
      - interpolation 
  - Z3_register_on_clause (also exposed over C++, Python and .Net)
  - it applies to z3's main CDCL(T) core and a new CDCL(T) core (sat.euf=true).
  - The added API function allows to register a callback for when clauses 
    are inferred. More precisely, when clauses are assumed (as part of input), 
    deleted, or deduced.
    Clauses that are deduced by the CDCL SAT engine using standard 
    inferences are marked as 'rup'.
    Clauses that are deduced by theories are marked by default 
    by 'smt', and when more detailed information
    is available with proof hints or proof objects. 
    Instantiations are considered useful to track so they
    are logged using terms of the form 

         (inst (not (forall (x) body)) body[t/x] (bind t)), where

    'inst' is a name of a function that produces a proof term representing 
    the instantiation.
- add options for proof logging, trimming, and checking for the new core.
  - sat.smt.proof (symbol) add SMT proof to file (default: )
  - sat.smt.proof.check (bool) check SMT proof while it is created (default: false)
    - it applies a custom self-validator. The self-validator comprises of 
      several small checkers and represent a best-effort validation mechanism. 
      If there are no custom validators associated with inferences, or the custom 
      validators fail to certify inferences, the self-validator falls back to 
      invoking z3 (SMT) solving on the lemma.
      - euf - propagations and conflicts from congruence closure 
              (theory of equality and uninterpreted functions) are checked
              based on a proof format that tracks uses of congruence closure and 
              equalities. It only performs union find operations.
      - tseitin - clausification steps are checked for Boolean operators.
      - farkas, bound, implies_eq - arithmetic inferences that can be justified using 
              a combination of Farkas lemma and cuts are checked.
              Note: the arithmetic solver may produce proof hints that the proof 
              checker cannot check. It is mainly a limitation
              of the arithmetic solver not pulling relevant information. 
              Ensuring a tight coupling with proof hints and the validator
              capabilities is open ended future work and good material for theses. 
      - bit-vector inferences - are treated as trusted 
        (there is no validation, it always blindly succeeds)
      - arrays, datatypes - there is no custom validation for 
        other theories at present. Lemmas are validated using SMT.
  - sat.smt.proof.check_rup (bool) apply forward RUP proof checking (default: true)
    - this option can incur significant runtime overhead. 
      Effective proof checking relies on first trimming proofs into a 
      format where dependencies are tracked and then checking relevant inferences. 
      Turn this option off if you just want to check theory inferences.                         
- add options to validate proofs offline. It applies to proofs 
  saved when sat.smt.proof is set to a valid file name.
  - solver.proof.check (bool) check proof logs (default: true)
    - the option sat.smt.proof_check_rup can be used to control what is checked
  - solver.proof.save (bool) save proof log into a proof object 
      that can be extracted using (get-proof) (default: false)
    - experimental: saves a proof log into a term
  - solver.proof.trim (bool) trim the offline proof and print the trimmed proof to the console
    - experimental: performs DRUP trimming to reduce the set of hypotheses 
      and inferences relevant to derive the empty clause.
- JS support for Arrays, thanks to Walden Yan
- More portable memory allocation, thanks to Nuno Lopes 
  (avoid custom handling to calculate memory usage)

- clause logging and proofs: many open-ended directions.
  Many directions and functionality features remain in an open-ended state, 
  subject to fixes, improvements, and contributions.
  We list a few of them here:
  - comprehensive efficient self-validators for arithmetic, and other theories
  - an efficient proof checker when several theory solvers cooperate in a propagation or 
    conflict. The theory combination case is currently delegated to the smt solver. 
    The proper setup for integrating theory lemmas is in principle not complicated, 
    but the implementation requires some changes.
  - external efficient proof validators (based on certified tool chains) 
    can be integrated over the API.
  - dampening repeated clauses: A side-effect of conflict resolution is to 
    log theory lemmas. It often happens that the theory lemma becomes
    the conflict clause, that is then logged as rup. Thus, two clauses are 
    logged.
  - support for online trim so that proofs generated using clause logging can be used for SPACER
    - SPACER also would benefit from more robust proof hints for arithmetic 
      lemmas (bounds and implied equalities are sometimes not logged correctly)
  - integration into axiom profiling through online and/or offline interfaces.
    - an online interface attaches a callback with a running solver. This is available.
    - an offline interface saves a clause proof to a file (currently just 
      supported for sat.euf) and then reads the file in a separate process
      The separate process attaches a callback on inferred clauses. 
      This is currently not available but a relatively small feature.
  - more detailed proof hints for the legacy solver clause logger. 
    Other than quantifier instantiations, no detailed information is retained for 
    theory clauses. 
  - integration of pre-processing proofs with logging proofs. There is 
    currently no supported bridge to create a end-to-end proof objects.
- experimental API for accessing E-graphs. Exposed over Python. This API should be considered temporary
and subject to be changed depending on use cases or removed. The functions are `Z3_solver_congruence_root`, `Z3_solver_congruence_next`.


Version 4.11.2
==============
- add error handling to fromString method in JavaScript
- fix regression in default parameters for CDCL, thanks to Nuno Lopes
- fix model evaluation bugs for as-array nested under functions (data-type constructors)
- add rewrite simplifications for datatypes with a single constructor
- add "Global Guidance" capability to SPACER, thanks to Arie Gurfinkel and Hari Gorvind.
  The commit logs related to Global Guidance contain detailed information.
- change proof logging format for the new core to use SMTLIB commands.
  The format was so far an extension of DRAT used by SAT solvers, but not well compatible
  with SMT format that is extensible. The resulting format is a mild extension of SMTLIB with
  three extra commands assume, learn, del. They track input clauses, generated clauses and deleted clauses.
  They are optionally augmented by proof hints. Two proof hints are used in the current version: "rup" and "farkas".
  "rup" is used when the generated clause can be justified by reverse unit propagation. "farkas" is used when
  the clause can be justified by a combination of Farkas cutting planes. There is a built-in proof checker for the
  format. Quantifier instantiations are also tracked as proof hints.
  Other proof hints are to be added as the feature set is tested and developed. The fallback, built-in,
  self-checker uses z3 to check that the generated clause is a consequence. Note that this is generally
  insufficient as generated clauses are in principle required to only be satisfiability preserving.
  Proof checking and transformation operations is overall open ended.
  The log for the first commit introducing this change contains further information on the format.
- fix to re-entrancy bug in user propagator (thanks to Clemens Eisenhofer).
- handle _toExpr for quantified formulas in JS bindings

Version 4.11.1
==============
- skipped

Version 4.11.0
==============
- remove `Z3_bool`, `Z3_TRUE`, `Z3_FALSE` from the API. Use `bool`, `true`, `false` instead.
- z3++.h no longer includes `<sstream>` as it did not use it.
- add solver.axioms2files
  - prints negated theory axioms to files. Each file should be unsat
- add solver.lemmas2console
  - prints lemmas to the console.
- remove option smt.arith.dump_lemmas. It is replaced by solver.axioms2files
- add option smt.bv.reduce_size. 
  - it allows to apply incremental pre-processing of bit-vectors by identifying ranges that are known to be constant.
    This rewrite is beneficial, for instance, when bit-vectors are constrained to have many high-level bits set to 0.
- add feature to model-based projection for arithmetic to handle integer division.
- add fromString method to JavaScript solver object.

Version 4.10.2
==============
- fix regression #6194. It broke mod/rem/div reasoning.
- fix user propagator scope management for equality callbacks.

Version 4.10.1
==============
- fix implementation of mk_fresh in user propagator for Python API

Version 4.10.0
==============
- Added API Z3_enable_concurrent_dec_ref to be set by interfaces that
  use concurrent GC to manage reference counts. This feature is integrated
  with the OCaml bindings and fixes a regression introduced when OCaml
  transitioned to concurrent GC. Use of this feature for .Net and Java
  bindings is not integrated for this release. They use external queues
  that are unnecessarily complicated.
- Added pre-declared abstract datatype declarations to the context so
  that Z3_eval_smtlib2_string works with List examples.
- Fixed Java linking for MacOS Arm64.
- Added missing callback handlers in tactics for user-propagator,
  Thanks to Clemens Eisenhofer
- Tuning to Grobner arithmetic reasoning for smt.arith.solver=6
  (currently the default in most cases). The check for consistency
  modulo multiplication was updated in the following way:
  - polynomial equalities are extracted from Simplex tableau rows using
    a cone of influence algorithm. Rows where the basic variables were
    unbounded were previously included. Following the legacy implementation
    such rows are not included when building polynomial equations.
  - equations are pre-solved if they are linear and can be split
    into two groups one containing a single variable that has a
    lower (upper) bound, the other with more than two variables
    with upper (lower) bounds. This avoids losing bounds information
    during completion.
  - After (partial) completion, perform constant propagation for equalities
    of the form x = 0
  - After (partial) completion, perform factorization for factors of the
    form x*y*p = 0 where x, are variables, p is linear.
- Added support for declaring algebraic datatypes from the C++ interface.
    

Version 4.9.1
=============
- Bugfix release to ensure npm package works

Version 4.9.0
=============
- Native M1 (Mac ARM64) binaries and pypi distribution.
  - thanks to Isabel Garcia Contreras and Arie Gurfinkel for testing and fixes
- API for incremental parsing of assertions.
  A description of the feature is given by example here: https://github.com/Z3Prover/z3/commit/815518dc026e900392bf0d08ed859e5ec42d1e43
  It also allows incrementality at the level of adding assertions to the 
  solver object. 
- Fold/map for sequences:
  https://microsoft.github.io/z3guide/docs/guide/Sequences#map-and-fold
  At this point these functions are only exposed over the SMTLIB2 interface (and not programmatic API)
  maxdiff/mindiff on arrays are more likely to be deprecated
- User Propagator: 
  - Add functions and callbacks for external control over branching thanks to Clemens Eisenhofer
  - A functioning dotnet API for the User Propagator 
    https://github.com/Z3Prover/z3/blob/master/src/api/dotnet/UserPropagator.cs
- Java Script API
  - higher level object wrappers are available thanks to Kevin Gibbons and Olaf Tomalka
- Totalizers and RC2
  - The MaxSAT engine now allows to run RC2 with totalizer encoding.
    Totalizers are on by default as preliminary tests suggest this solves already 10% more problems on
    standard benchmarks. The option opt.rc2.totalizer (which by default is true) is used to control whether to use
    totalizer encoding or built-in cardinality constraints.
    The default engine is still maxres, so you have to set opt.maxsat_engine=rc2 to
    enable the rc2 option at this point. The engines maxres-bin and rc2bin are experimental should not be used
    (they are inferior to default options).
- Incremental constraints during optimization set option opt.incremental = true
  - The interface `Z3_optimize_register_model_eh` allows to monitor incremental results during optimization.
    It is now possible to also add constraints to the optimization context during search.
    You have to set the option opt.incremental=true to be able to add constraints. The option
    disables some pre-processing functionality that removes variables from the constraints. 

Version 4.8.17
==============
 - fix breaking bug in python interface for user propagator pop
 - integrate fixes to z3str3
 - initial support for nested algebraic datatypes with sequences
 - initiate map/fold operators on sequences - full integration for next releases
 - initiate maxdiff/mindiff on arrays - full integration for next releases

Examples:

```
(declare-sort Expr)
(declare-sort Var)
(declare-datatypes ((Stmt 0)) 
  (((Assignment (lval Var) (rval Expr)) 
    (If (cond Expr) (th Stmt) (el Stmt)) 
    (Seq (stmts (Seq Stmt))))))

(declare-const s Stmt)
(declare-const t Stmt)

(assert ((_ is Seq) t))
(assert ((_ is Seq) s))
(assert (= s (seq.nth (stmts t) 2)))
(assert (>= (seq.len (stmts s)) 5))
(check-sat)
(get-model)
(assert (= s (Seq (seq.unit s))))
(check-sat)
```
 
Version 4.8.16
==============
 - initial support for Darwin Arm64 (for M1, M2, .. users) thanks to zwimer and Anja Petkovi'c
   Komel for updates.
   Java is not yet supported, pypi native arm64 distributions are not yet supported.
   cmake dependency added to enable users to build for not-yet-supported platforms directly;
   specifically M1 seems to come up.
 - added functionality to user propagator decisions. Thanks to Clemens Eisenhofer.
 - added options for rc2 and maxres-bin to maxsat (note that there was no real difference measured
   from maxres on MaxSAT unweighted so default option is unchanged)
 - improved search for mutex constraints (at-most-1 constraints) among soft
   constraints for maxsat derived from approach used in rc2 sample.
 - multiple merges

Version 4.8.15
==============
 - elaborate user propagator API. Change id based scheme to expressions
 - includes a Web Assembly ffi API thanks to Kevin Gibbons

Version 4.8.14
==============
 - fixes Antimirov derivatives for intersections and unions required
   required for solving non-emptiness constraints.
 - includes x86 dll in nuget package for Windows.
 - exposes additional user propagator functionality 

Version 4.8.13
==============
The release integrates various bug fixes and tuning.

Version 4.8.12
==============
Release provided to fix git tag discrepancy issues with 4.8.11  


Version 4.8.11
==============
  - self-contained character theory, direct support for UTF8, Unicode character sets.
    Characters are by default unicode with an 18 bit range.
  - support for incremental any-time MaxSAT using the option opt.enable_lns. The API
    allows registering a callback function that is invoked on each incremental improvement
    to objectives. 

Version 4.8.10
==============
  - rewritten arithmetic solver replacing legacy arithmetic solver and on by default

Version 4.8.9
=============
- New features
  - significant improvements to regular expression solving
  - expose user theory plugin. It is a leaner user theory plugin that was once available.
    It allows for registering callbacks that react to when bit-vector and Boolean variables
    receive fixed values.
- Bug fixes
  - many
- Notes
  - the new arithmetic theory is turned on by default. It _does_ introduce regressions on 
    several scenarios, but has its own advantages. Users can turn on the old solver by setting smt.arith.solver=2.
    Depending on feedback, we may turn toggle this default setting again back to smt.arith.solver=2.

Version 4.8.8
=============
- New features
  - rewritten NIA (non-linear integer arithmetic) core solver 
    It is enabled in selected theories as default. 
    The legacy arithmetic solver remains the overall default in this release
    as the rewritten solver shows regressions (on mainly NRA problems).
  - recursive function representation without hoisting ite expressions. Issue #2601
  - model-based interpolation for quantifier-free UF, arithmetic 
  - Julia bindings over the C++ API, thanks to ahumenberger 
- Bug fixes
  - numerous, many based on extensive fuzz testing. 
    Thanks to 5hadowblad3, muchang, numairmansur, rainoftime, wintered
- Notes
  - recursive functions are unfolded with separate increments based on unsat core
    analysis of blocking literals that are separate for different recursive functions.   
  - the seq (string) solver has been revised in several ways and likely shows some 
    regressions in this release.

Version 4.8.7
=============
- New features
  - setting parameter on solver over the API by
    solver.smtlib2_log=<filename>
    enables tracing calls into the solver as SMTLIB2 commands.
    It traces, assert, push, pop, check_sat, get_consequences.
- Notes
  - various bug fixes
  - remove model_compress. Use model.compact
  - print weights with quantifiers when weight is != 1
  

Version 4.8.6
=============
- Notes
  - various bug fixes
  - built in support for PIP, thanks to Audrey Dutcher
  - VS compilation mode including misc flags for managed packages

Version 4.8.5
=============
- Notes
  - various bug fixes

Version 4.8.4
=============

- Notes
  - fixes bugs
  - a substantial update to how the seq theory solver handles regular
    expressions. Other performance improvements to the seq solver.
  - Managed .NET DLLs include dotnet standard 1.4 on supported platforms.
  - Windows Managed DLLs are strong signed in the released binaries.

Version 4.8.3
=============
- New features
  - Native handling of recursive function definitions, thanks to Simon Cruanes
  - PB rounding based option for conflict resolution when reasoning about PB constraints.
  - Access to numeral constants as a double from the native API.

- Notes
  - fixes several bugs discovered since the 4.8.1 release.

Version 4.8.2
=============
- Post-Release. 

Version 4.8.1
=============
- Release. Bug-fix for 4.8.0

Version 4.8.0
=============

- New requirements:
  - A breaking change to the API is that parsers for SMT-LIB2 formulas return a vector of 
    formulas as opposed to a conjunction of formulas. The vector of formulas correspond to 
    the set of "assert" instructions in the SMT-LIB input.

- New features
   - A parallel mode is available for select theories, including QF_BV. 
     By setting parallel.enable=true Z3 will spawn a number of worker threads proportional to the 
     number of available CPU cores to apply cube and conquer solving on the goal.
   - The SAT solver by default handle cardinality and PB constraints using a custom plugin 
     that operates directly on cardinality and PB constraints.
   - A "cube" interface is exposed over the solver API. 
   - Model conversion is first class over the textual API, such that subgoals created from running a 
     solver can be passed in text files and a model for the original formula can be recreated from the result.
   - This has also led to changes in how models are tracked over tactic subgoals. The API for 
     extracting models from apply_result have been replaced.
   - An optional mode handles xor constraints using a custom xor propagator. 
     It is off by default and its value not demonstrated.
   - The SAT solver includes new inprocessing techniques that are available during simplification.
     It performs asymmetric tautology elimination by default, and one can turn on more powerful inprocessing techniques 
     (known as ACCE, ABCE, CCE). Asymmetric branching also uses features introduced in Lingeling by exploiting binary implication graphs.
     Use sat.acce=true to enable the full repertoire of inprocessing methods. By default, clauses that are "eliminated" by acce are tagged
     as lemmas (redundant) and are garbage collected if their glue level is high.
   - Substantial overhaul of the spacer horn clause engine.
   - Added basic features to support Lambda bindings.
   - Added model compression to eliminate local function definitions in models when
     inlining them does not incur substantial overhead. The old behavior, where models are left
     uncompressed can be replayed by setting the top-level parameter model_compress=false.
   - Integration of a new solver for linear integer arithmetic and mixed linear integer arithmetic by Lev Nachmanson.
     It incorporates several improvements to QF_LIA solving based on
     . using a better LP engine, which is already the foundation for QF_LRA
     . including cuts based on Hermite Normal Form (thanks to approaches described 
       in "cuts from proofs" and "cutting the mix").
     . extracting integer solutions from LP solutions by tightening bounds selectively.
       We use a generalization of Bromberger and Weidenbach that allows avoiding selected
       bounds tightenings (https://easychair.org/publications/paper/qGfG).
     It solves significantly more problems in the QF_LIA category and may at this point also 
     be the best solver for your problem as well.
     The new solver is enabled only for select SMT-LIB logics. These include QF_LIA, QF_IDL, and QF_UFLIA.
     Other theories (still) use the legacy solver for arithmetic. You can enable the new solver by setting
     the parameter smt.arith.solver=6 to give it a spin.


- Removed features:
  - interpolation API
  - duality engine for constrained Horn clauses.
  - pdr engine for constrained Horn clauses. The engine's functionality has been 
    folded into spacer as one of optional strategies.
  - long deprecated API functions have been removed from z3_api.h
  
  

Version 4.7.1
=============

- New requirements:
  - uses stdbool and stdint as part of z3.

- New features:
  - none

- Removed features:
  - none

- Notes:
   This is a minor release prior to a set of planned major updates.
   It uses minor version 7 to indicate that the use of stdbool and
   stdint are breaking changes to consumers of the C-based API.

Version 4.6.0
=============

- New requirements:
  - C++11 capable compiler to build Z3.
  - C++ API now requires C++11 or newer.

- New features (including):
  - A new string solver from University of Waterloo
  - A new linear real arithmetic solver
  - Changed behavior for optimization commands from the SMT2 command-line interface.
    Objective values are no longer printed by default. They can be retrieved by
    issuing the command (get-objectives). Pareto front objectives are accessed by
    issuing multiple (check-sat) calls until it returns unsat.

- Removed features:
  - Removed support for SMT-LIB 1.x


Version 4.5.0
=============

- New features:
  - New theories of strings and sequences.
  - Consequence finding API "get-consequences" to compute
    set of consequences modulo hard constraints and set of
    assumptions. Optimized implementations provided for finite
    domains (QF_FD) and for most SMT logics. 
  - CMake build system (thanks @delcypher).
  - New API functions, including accessing assertions, parsing SMT-LIB benchmarks.
  - Updated and improved OCaml API (thanks @martin-neuhaeusser).
  - Updated and improved Java API (thanks @cheshire).
  - New resource limit facilities to avoid non-deterministic timeout behaviour.
    You can enable it from the command-line using the switch rlimit=<numeral>.
  - New bit-vector simplification and ackermannization 
    tactics (thanks @MikolasJanota, @nunoplopes).
  - QSAT: a new solver for satisfiability of quantified arithmetic formulas. 
    See: Bjorner, Janota: Playing with Quantified Satisfaction, LPAR 2016.
    This is the new default solver for logics LIA, LRA, NRA. It furthermore
    can be applied as a tactic on quantified formulas using algebraic 
    data-types (but excluding selector sub-terms because Z3 does not
    specify the semantics of applying a selector to a non-matching 
    constructor term). 
  - A specialized logic QF_FD and associated incremental solver 
    (that supports push/pop). 
    The QF_FD domain comprises of bit-vectors, enumeration data-types 
    used only in equalities, and bounded integers: Integers used in 
    QF_FD problems have to be constrained by a finite bound. 
  - Queries in the fixedpoint engine are now function symbols and not 
    formulas with free variables. This makes the association of
    free variables in the answers unambiguous. To emulate queries 
    over compound formulas, introduce a fresh predicate whose 
    arguments are the relevant free variables in the formula and add a rule
    that uses the fresh predicate in the head and formula in the body.
  - Minimization of unsat cores is available as an option for the SAT and SMT cores.
    By setting smt.core.minimize=true resp. sat.core.minimize=true
    cores produced by these modules are minimized.    

- A multitude of bugs has been fixed.


Version 4.4.1
=============

- This release marks the transition to the new GitHub fork & pull model; the unstable and contrib branches will be retired with all new contributions going into the master branch directly.

- A multitude of bugs has been fixed.

- New Feature: Support for optimization queries. The SMT-LIB2 command language
  is augmented by three commands (maximize <expr>), (minimize <expr) 
  and (assert-soft <expr> [:weight <numeral>] [:id <identifier>]). 
  The programmatic API also contains a dedicated context for solving 
  optimization queries. The TACAS 2015 tool paper by Bjorner, Dung and 
  Fleckenstein describes additional details and the online tutorial on 
  http://rise4fun.com/z3opt illustrates some uses.


Version 4.4.0
=============

- New feature: Support for the theory of floating-point numbers. This comes in the form of logics (QF_FP and QF_FPBV), tactics (qffp and qffpbv), as well as a theory plugin that allows theory combinations. Z3 supports the official SMT theory definition of FP (see http://smtlib.cs.uiowa.edu/theories/FloatingPoint.smt2) in SMT2 files, as well as all APIs.

- New feature: Stochastic local search engine for bit-vector formulas (see the qfbv-sls tactic).
  See also: Froehlich, Biere, Wintersteiger, Hamadi: Stochastic Local Search 
  for Satisfiability Modulo Theories, AAAI 2015.

- Upgrade: This release includes a brand new OCaml/ML API that is much better integrated with the build system, and hopefully also easier to use than the previous one.

- Fixed various bugs reported by Marc Brockschmidt, Venkatesh-Prasad Ranganath, Enric Carbonell, Morgan Deters, Tom Ball, Malte Schwerhoff, Amir Ebrahimi, Codeplex users rsas, clockish, Heizmann, susmitj, steimann, and Stackoverflow users user297886.


Version 4.3.2
=============

- Added preliminary support for the theory of floating point numbers (tactics qffpa, qffpabv, and logics QF_FPA, QF_FPABV).

- Added the interpolation features of iZ3, which are now integrated into Z3. 

- Fixed a multitude of bugs and inconsistencies that were reported to us either in person, by email, or on Codeplex. Of those that we do have records of, we would like to express our gratitude to:
    Vladimir Klebanov, Konrad Jamrozik, Nuno Lopes, Carsten Ruetz, Esteban Pavese, Tomer Weiss, Ilya Mironov, Gabriele Paganelli, Levent Erkok, Fabian Emmes, David Cok, Etienne Kneuss, Arlen Cox, Matt Lewis, Carsten Otto, Paul Jackson, David Monniaux, Markus Rabe, Martin Pluecker, Jasmin Blanchette, Jules Villard, Andrew Gacek, George Karpenkov, Joerg Pfaehler, and Pablo Aledo
    as well as the following Codeplex users that either reported bugs or took part in discussions:
xor88, parno, gario, Bauna, GManNickG, hanwentao, dinu09, fhowar, Cici, chinissai, barak_cohen, tvalentyn, krikunts, sukyoung, daramos, snedunuri, rajtendulkar, sonertari, nick8325, dvitek, amdragon, Beatgodes, dmonniaux, nickolai, DameNingen, mangpo, ttsiodras, blurium, sbrickey, pcodemod, indranilsaha, apanda, hougaardj, yoff, EfForEffort, Ansotegui, scottgw, viorelpreoteasa, idudka, c2855337, gario, jnfoster, omarmrivas, switicus, vosandi, foens, yzwwf, Heizmann, znajem, ilyagri, hougaardj, cliguda, rgrig, 92c849c1ccc707173, edmcman, cipher1024, MichaelvW, hellok, n00b42, ic3guy, Adorf, tvcsantos, zilongwang, Elarnon, immspw, jbridge99, danliew, zverlov, petross, jmh93, dradorf, fniksic, Heyji, cxcfan, henningg, wxlfrank, rvprasad, MovGP0, jackie1015, cowang, ffaghih, sanpra1989, gzchenyin, baitman, xjtulixiangyang, andreis, trucnguyenlam, erizzi, hanhchi, qsp, windypan, vadave, gradanne, SamWot, gsingh93, manjeetdahiya, zverlov, RaLa, and regehr.

- New parameter setting infrastructure. Now, it is possible to set parameter for Z3 internal modules. Several parameter names changed. Execute `z3 -p` for the new parameter list.

- Added get_version() and get_version_string() to Z3Py

- Added support for FreeBSD. Z3 can be compiled on FreeBSD using g++. 

- Added support for Python 3.x.

- Reverted to `(set-option :global-decls false)` as the default. In Z3 4.3.0 and Z3 4.3.1, this option was set to true.
  Thanks to Julien Henry for reporting this problem.

- Added `doc` directory and scripts for automatically generating the API documentation.

- Removed 'autoconf' dependency. We do not need to execute 'autoconf' and './configure' anymore to build Z3.

- Fixed incorrect result returned by Z3_solver_get_num_scopes. (Thanks to Herman Venter). This bug was introduced in Z3 4.3.0

- Java bindings. To enable them, we must use the option `--java` when executing the `mk_make.py` script. Example: `python scripts/mk_make.py --java`

- Fixed crash when parsing incorrect formulas. The crash was introduced when support for "arithmetic coercions" was added in Z3 4.3.0.

- Added new option to mk_make to allow users to specify where python bindings (Z3Py) will be installed. (Thanks to Dejan Jovanovic for reporting the problem).

- Fixed crash reported at http://z3.codeplex.com/workitem/10

- Removed auxiliary constants created by the nnf tactic from Z3 models.
  
- Fixed problem in the pretty printer. It was not introducing quotes for attribute names such as |foo:10|.

- Fixed bug when using assumptions (Thanks to Philippe Suter and Etienne Kneuss)
  Consider the following example:
      (assert F)
      (check-sat a)
      (check-sat)
  If 'F' is unsatisfiable independently of the assumption 'a', and 
  the inconsistency can be detected by just performing propagation,
  Then, version <= 4.3.1 may return
      unsat
      sat
  instead of
      unsat
      unsat
  We say may because 'F' may have other unsatisfiable cores.

- Fixed bug reported at http://stackoverflow.com/questions/13923316/unprintable-solver-model

- Fixed timers on Linux and FreeBSD.

- Fixed crash reported at http://z3.codeplex.com/workitem/11.

- Fixed bug reported at http://stackoverflow.com/questions/14307692/unknown-when-using-defs

- Relax check_logic procedure. Now, it accepts coercions (to_real) automatically introduced by Z3. (Thanks to Paul Jackson). This is a fix for http://z3.codeplex.com/workitem/19.

- Fixed http://stackoverflow.com/questions/14524316/z3-4-3-get-complete-model.

- Fixed bugs in the C++ API (Thanks to Andrey Kupriyanov).

- Fixed bug reported at http://z3.codeplex.com/workitem/23 (Thanks to Paul Jackson).

- Fixed bug reported at http://stackoverflow.com/questions/15226944/segmentation-fault-in-z3 (Thanks to Tianhai Liu).

Version 4.3.1
=============

- Added support for compiling Z3 using clang++ on Linux and OSX

- Added missing compilation option (-D _EXTERNAL_RELEASE) in release mode.

Version 4.3.0
=============

- Fixed bug during model construction reported by Heizmann (http://z3.codeplex.com/workitem/5)

- Remark: We skipped version 4.2 due to a mistake when releasing 4.1.2. Version 4.1.2 was accidentally tagged as 4.2. 
  Thanks to Claude Marche for reporting this issue.
  From now on, we are also officially moving to a 3 number naming convention for version numbers. 
  The idea is to have more frequent releases containing bug fixes. 

- The Z3 codebase was reorganized, we also have a new build system.
  In all platforms, we need Python 2.7.x installed.
  On Windows, you can build using Visual Studio Command Prompt.
  On Linux, OSX, Cygwin, you can build using g++. See README
  for compilation instructions.

- Removed tactic mip. It was based on code that was deleted during the code reorganization. 
     
- Fixed compilation problems with clang/llvm. Many thanks to Xi Wang for finding the problem, and suggesting the fix. 

- Now, Z3 automatically adds arithmetic coercions: to_real and to_int.
  Option (set-option :int-real-coercions false) disables this feature.
  If SMTLIB2_COMPLIANT=true in the command line, then :int-real-coercions is also set to false.

- SMTLIB2_COMPLIANT is false by default. Use command line option SMTLIB2_COMPLIANT=true to enable it back.

- Added "make install" and "make uninstall" to Makefile.in.
  
- Added "make install-z3py" and "make uninstall-z3py" to Makefile.in.

- Fixed crash/bug in the simplifier. The crash occurred when option ":sort-sums true" was used.

- Added "--with-python=<path>" option to configure script.

- Cleaned c++, maxsat, test_mapi examples.

- Move RELEASE_NOTES files to source code distribution.

- Removed unnecessary files from source code distribution.

- Removed unnecessary compilation modes from z3-prover.sln.

- Added Xor procedure to Z3Py.

- Z3 by default switches to an incremental solver when a Solver object is used to solve many queries.
  In the this version, we switch back to the tactic framework if the incremental solver returns "unknown".

- Allow negative numerals in the SMT 2.0 frontend. That is, Z3 SMT 2.0 parser now accepts numerals such as "-2". It is not needed to encode them as "(- 2)" anymore.
  The parser still accepts -foo as a symbol. That is, it is *not* a shorthand for (- foo).
  This feature is disabled when SMTLIB2_COMPLIANT=true is set in the command line.

- Now, Z3 can be compiled inside cygwin using gcc.

- Fixed bug in the unsat core generation.

First source code release (October 2, 2012)
===========================================

- Fixed bug in Z3Py. The method that builds Z3 applications could crash if one of the arguments have to be "casted" into the correct sort (Thanks to Dennis Yurichev).

- Fixed bug in datatype theory (Thanks to Ayrat).

- Fixed bug in the definition of MkEmptySet and MkFullSet in the .Net API.

- Display warning message and ignore option CASE_SPLIT=3,4 or 5 when auto configuration is enabled (AUTO_CONFIG=true) (Thanks Tobias from StackOverflow). 

- Made the predicates <, <=, > and >= chainable as defined in the SMT 2.0 standard (Thanks to Matthias Weiler). 

- Added missing Z3_decl_kind's for datatypes: Z3_OP_DT_CONSTRUCTOR, Z3_OP_DT_ACCESSOR, Z3_OP_DT_RECOGNISER.

- Added support for numbers in scientific notation at Z3_ast Z3_mk_numeral(__in Z3_context c, __in Z3_string numeral, __in Z3_sort ty).

- New builtin symbols in the arithmetic theory: pi, euler, sin, cos, tan, asin, acos, atan, sinh, cosh, tanh, asinh, acosh, atanh. The first two are constants, and the others are unary functions. These symbols are not available if a SMT 2.0 logic is specified (e.g., QF_LRA, QF_NRA, QF_LIA, etc) because these symbols are not defined in these logics. That is, the new symbols are only available if the logic is not specified.

Version 4.1
===========

- New OCAML API (Many thanks to Josh Berdine)

- CodeContracts in the .NET API (Many thanks to Francesco Logozzo).
  Users can now check whether they are using the .NET API correctly
  using <a href="http://msdn.microsoft.com/en-us/devlabs/dd491992">Clousot</a>.

- Added option :error-behavior. The default value is
  continued-execution. Now, users can force the Z3 SMT 2.0 frontend to
  exit whenever an error is reported.  They just have to use the
  command (set-option :error-behavior immediate-exit).

- Fixed bug in term-if-then-else elimination (Thanks to Artur Niewiadomski).  

- Fixed bug in difference logic detection code (Thanks to Dejan Jovanovic).
      
- Fixed bug in the pseudo-boolean preprocessor (Thanks to Adrien Champion).

- Fixed bug in bvsmod preprocessing rules (Thanks to Dejan Jovanovic).

- Fixed bug in Tactic tseitin-cnf (Thanks to Georg Hofferek).

- Added missing simplification step in nlsat. 

- Fixed bug in model construction for linear real arithmetic (Thanks to Marcello Bersani).

- Fixed bug in preprocessor that eliminated rational powers (e.g., (^ x (/ 1.0 2.0))), the bug affected only problems where the denominator was even (Thanks to Johannes Eriksson).

- Fixed bug in the k-th root operation in the algebraic number package. The result was correct, but the resulting polynomial could be incorrectly tagged as minimal and trigger nontermination on comparison operations. (Thanks to Johannes Eriksson).
  
- Fixed bug affecting problems containing patterns with n-ary arithmetic terms such as (p (+ x y 2)). This bug was introduced in Z3 4.0. (Thanks to Paul Jackson). 

- Fixed crash when running out of memory.

- Fixed crash reported by Alex Summers. The crash was happening on scripts that contain quantifiers, and use boolean formulas inside terms.

- Fixed crash in the MBQI module (Thanks to Stephan Falke).     

- Fixed bug in the E-matching engine. It was missing instances of multi-patterns (Thanks Alex Summers). 
      
- Fixed bug in Z3Py pretty printer.

- The pattern inference module does not generate warning messages by default anymore. This module was responsible for producing messages such as: "WARNING: failed to find a pattern for quantifier (quantifier id: k!199)". The option PI_WARNINGS=true can be used to enable these warning messages.

- Added missing return statements in z3++.h (Thanks to Daniel Neider).

- Removed support for TPTP5 and Simplify input formats. 

- Removed support for Z3 (low-level) input format. It is still available in the API.

- Removed support for "SMT 1.5" input format (aka .smtc files). This was a hybrid input format that was implemented while the SMT 2.0 standard was being designed. Users should move to SMT 2.0 format. Note that SMT 1.0 format is still available.

- Made tseitin-cnf tactic more "user friendly". It automatically applies required transformations needed to eliminate operators such as: and, distinct, etc.

- Implemented new PSC (principal subresultant coefficient) algorithm. This was one of the bottlenecks in the new nlsat solver/tactic.

Version 4.0
===========

Z3 4.0 is a major release. The main new features are:
- New C API, and it is backwards compatible, but several methods are marked as deprecated.
  In the new API, many solvers can be created in the same context. It also includes support
  for user defined strategies using Tactics. It also exposes a new interface for browsing models.

- A thin C++ layer around the C API that illustrates how to 
  leverage reference counting of ast objects.
  Several examples can be found in the directory 'examples/c++'.

- New .NET API together with updated version of the legacy .NET API. 
  The new .NET API supports the new features, Tactics, Solvers, Goals, 
  and integration of  with reference counting. Terms and sorts life-times 
  no longer requires a scoping discipline.

- <a class="el" href="http://rise4fun.com/Z3Py/tutorial/guide">Z3Py: Python interface for Z3</a>. 
  It covers all main features in the Z3 API.

- <a class="el" href="http://research.microsoft.com/apps/pubs/default.aspx?id=159549">NLSAT solver</a> for nonlinear arithmetic.  
       
- The PDR algorithm in muZ. 
   
- iZ3: an interpolating theorem prover built on top of Z3 (\ref iz3documentation). iZ3 is only available for Windows and Linux. 

- New logging infrastructure. Z3 logs are used to record every Z3 API call performed by your application.
  If you find a bug, just the log need to be sent to the Z3 team.
  The following APIs were removed: Z3_trace_to_file, Z3_trace_to_stderr, Z3_trace_to_stdout, Z3_trace_off. 
  The APIs: Z3_open_log, Z3_append_log and Z3_close_log do not receive a Z3_context anymore.
  When creating a log, you must invoke Z3_open_log before any other Z3 function call.
  The new logs are much more precise. 
  However, they still have two limitations. They are not useful for logging applications that use callbacks (e.g., theory plugins) 
  because the log interpreter does not have access to these callbacks.
  They are not precise for applications that are using multiple threads for processing multiple Z3 contexts.
        
- Z3 (for Linux and OSX) does not depend on GMP anymore.

- Z3 1.x backwards compatibility macros are defined in z3_v1.h. If you still use them, you have to explicitly include this file.
      
- Fixed all bugs reported at Stackoverflow.

Temporarily disabled features:

- User theories cannot be used with the new Solver API yet. Users may still use them with the deprecated solver API.

- Parallel Z3 is also disabled in this release. However, we have parallel combinators for creating strategies (See <a href="http://rise4fun.com/Z3/tutorial/strategies"> tutorial</a>).
      
The two features above will return in future releases. 

Here is a list of all <a class="el" href="deprecated.html">deprecated functions</a>.

Version 3.2
===========

This is a bug-fix refresh that fixes reported problems with 3.1.
        
- Added support for chainable and right associative attributes. 

- Fixed model generation for QBVF (aka UFBV) logic. Now, Z3 officially supports the logics BV and UFBV. 
  These are essentially QF_BV and QF_UFBV with quantifiers.

- Fixed bug in eval and get-value commands. Thanks to Levent Erkok.

- Fixed performance bug that was affecting VCC and Slayer. Thanks to Michal Moskal.

- Fixed time measurement on Linux. Thanks to Ayrat Khalimov.

- Fixed bug in destructive equality resolution (DER=true).
        
- Fixed bug in map operator in the theory of arrays. Thanks to Shaz Quadeer.
        
- Improved OCaml build scripts for Windows. Thanks to Josh Berdine.
        
- Fixed crash in MBQI (when Real variables were used). 

- Fixed bugs in quantifier elimination. Thanks to Josh Berdine.

- Fixed crash when an invalid datatype declaration is used.
        
- Fixed bug in the SMT2 parser.        

- Fixed crash in quick checker for quantified formulas. Thanks to Swen Jacobs.

- Fixed bug in the bvsmod simplifier. Thanks to Trevor Hansen.

- New APIs: \c Z3_substitute and \c Z3_substitute_vars.

- Fixed crash in MBQI. Thanks to Dejan Jovanovic.

Version 3.1
===========

This is a bug-fix refresh that fixes reported problems with 3.0.

- Fixed a bug in model generation. Thanks to Arlen Cox and Gordon Fraser.
        
- Fixed a bug in Z3_check_assumptions that prevented it from being used between satisfiable instances. Thanks to Krystof Hoder.

- Fixed two bugs in quantifier elimination. Thanks to Josh Berdine.        

- Fixed bugs in the preprocessor.

- Fixed performance bug in MBQI. Thanks to Kathryn Stolee.

- Improved strategy for QBVF (aka UFBV) logic.

- Added support for negative assumptions in the check-sat command.

Version 3.0
===========

- Fully compliant SMT-LIB 2.0 (SMT2) front-end. The old front-end is still available (command line option -smtc).
  The <a class="el" href="http://rise4fun.com/z3/tutorial/guide">Z3 Guide</a> describes the new front-end.

- Parametric inductive datatypes, and parametric user defined types.

- New SAT solver. Z3 can also read dimacs input formulas.

- New Bitvector (QF_BV) solver. The new solver is only available when using the new SMT2 front-end.

- Major performance improvements.

- New preprocessing stack.

- Performance improvements for linear and nonlinear arithmetic. The improvements are only available when using the SMT2 front-end.

- Added API for parsing SMT2 files.

- Fixed bug in AUTO_CONFIG=true. Thanks to Alberto Griggio.

- Fixed bug in the Z3 simplifier cache. It was not being reset during backtracking. Thanks to Alberto Griggio.

- Fixed many other bugs reported by users.

- Improved model-based quantifier instantiation (MBQI).

- New solver for Quantified Bitvector Logic (QBVF). 

- Z3 checks the user specified logic.
        
- <a href="http://www.cs.miami.edu/~tptp/">TPTP</a> 5 front-end.

Version 2.19
============

- In the SMT-LIB 1.0 frontend, Z3 will only display the model when requested by the user (MODEL=true).

- Fixed bug in the variable elimination preprocessor. Thanks to Alberto Griggio.
        
- Fixed bug in the expression strong simplifier. Thanks to Marko.

- Fixed bug in the Z3 auto configuration mode. Thanks to Vladimir Klebanov.

- Fixed bug when model generation is used in the context of user-defined-theories. Thanks to Philippe Suter.

- Fixed bug in quantifier elimination procedure. Thanks to Mikkel Larsen Pedersen.
        
- Improved speed of Z3 lexer for SMT-LIB frontend.

- Added a sample under examples/fixedpoints to illustrate using
	  the API for pluggable relations.

- Added an API method \c Z3_get_param_value for retrieving a 
  configuration value given a configuration parameter name.

Version 2.18
============

- Z3 has a new mode for solving fixed-point queries.
  It allows formulating Datalogish queries combined with constraints.
  <a class="el" href="http://rise4fun.com/z3py/tutorial/fixedpoints">Try it online</a>.

- Fixed bug that affects the array theory over the API using
  RELEVANCY=0. Thanks to Josh Berdine.

Version 2.17
============
      
- Z3 has new model finding capabilities for Quantified SMT formulas.
  The new features are enabled with <tt>MBQI=true</tt>.
  (Model Based Quantifier Instantiation). MBQI implements a
  counter-example based refinement loop, where candidate models are
  built and checked. When the model checking step fails, it creates new
  quantifier instantiations. The models are returned as simple
  functional programs. The new feature is also a decision procedure for
  many known decidable fragments such as: EPR (Effectively
  Propositional), Bradley&Manna&Sipma's Array Property Fragment (VMCAI'06), Almost
  Uninterpreted Fragment (Complete instantiation for quantified SMT formulas, CAV'09),
  McPeak&Necula's list fragment (CAV'05), QBVF (Quantified Bit-Vector Formulas FMCAD'10), 
  to cite a few. 
  MBQI is useful for checking the consistency of background axiomatizations,
  synthesizing functions, and building real counterexamples for
  verification tools. Users can constrain the search space by
  providing templates for function symbols, and constraints
  on the size of the universe and range of functions.
          
- Fixed bug in the command <tt>(simplify [expr])</tt> SMT-LIB 2.0 frontend.
        
- New model pretty printer. The old style is still available (option <tt>MODEL_V2=true</tt>).
  Z3 1.x style is also available (option <tt>MODEL_V1=true</tt>). 

- Removed \c ARRAY_PROPERTY option. It is subsumed by <tt>MBQI=true</tt>.

- Z3 uses the <tt>(set-logic [name])</tt> to configure itself.
  
- Assumptions can be provided to the \c check-sat command.
  The command <tt>(check-sat [assumptions])</tt> checks the satisfiability of the logical context modulo
  the given set of assumptions. The assumptions must be Boolean constants or
  the negation of Boolean constants. When the logical context is
  unsatisfiable modulo the given assumptions, Z3 will display a subset
  of the \c assumptions that contributed to the conflict. Lemmas
  learned during the execution of \c check-sat are preserved.

- Added command <tt>(echo [string])</tt> to the SMT-LIB 2.0 frontend.

- Z3 models explicitly include an interpretation for uninterpreted sorts.
  The interpretation is presented using the \c define-sort primitive.
  For example, 
  \code
      (define-sort S e_1 ... e_n)          
  \endcode
  states that the interpretation of the uninterpreted sort S is finite, and
  its universe is composed by values \c e_1, ..., \c e_n.

- Options \c WARNING and \c VERBOSE can be set in the SMT-LIB 2.0 frontend using
  the commands <tt>(set-option WARNING <flag>)</tt> <tt>(set-option VERBOSE <flag>)</tt>.
        
- Fixed unintentional side-effects in the Z3 pretty printer. Thanks to Swen Jacobs.

- Added interpreted constants of the form <tt>as-array[f]</tt>. The constants
  are used in models produced by Z3 to encode the interpretation of arrays. 
  The following axiom scheme axiomatizes the new constants:
  \code
     (forall (x1 S1) ... (xn Sn) (= (select as-array[f] x1 ... xn) (f x1 ... xn)))
  \endcode
        
- Fixed bug in the option MACRO_FINDER=true.

- Fixed bug in the <tt>(eval [expr])</tt> command in the SMT-LIB 2.0 frontend.

- Soundness bug in solver for array property fragment. Thanks to Trevor Hansen.

Version 2.16
============

The following bugs are fixed in this release:

- Bugs in quantifier elimination. Thanks to Mikkel Larsen Pedersen.

- Crash in non-linear arithmetic. Thanks to Trevor Hansen.

- Unsoundness in mixed integer-linear version using to_real. Thanks to Hirai.

- A crash and bugs in check_assumptions feature. Thanks to Akash Lal and Shaz Qadeer.

Version 2.15
============

The following bugs are fixed in this release:

- A bug in the quantifier elimination that affects nested
  alternating quantifiers that cannot be fully eliminated.

- A crash in proof generation. Thanks to Sascha Boehme.

Version 2.14
============

The following bugs are fixed in this release:

- A crash in arithmetic simplification. Thanks to Trevor Hansen.

- An unsoundness bug in the quantifier elimination. 
  It affects the equivalence of answers that are computed 
  in some cases.

- Incorrect printing of parameters and other values
  in SMT-LIB2 mode.
  Thanks to Tjark Weber.

Version 2.13
============

The following bugs are fixed in this release:

- Soundness bug in solver for array property fragment. Thanks to Trevor Hansen.

- Soundness bug introduced in macro expansion utilities. Thanks to Wintersteiger.

- Incorrect handling of QF_NRA. Thanks to Trevor Hansen.

- Mixup between SMT2 and SMT1 pretty printing formats. Thanks to Alvin Cheung and Tjark Weber.	

Version 2.12
============

News:
	
- Philippe Suter made a JNI binding available.
  There is also an existing Python binding by Sascha Boehme.
  See \ref contrib.

The following features are added in this release:

- Enable check_assumptions without enclosing push/pop.
  This resolves the limitation described 
  in \ref sub_release_limitations_2_0.

- Expose coefficients used in arithmetical proofs.

- Allow quantified theory axioms.

The following bugs are fixed in this release:

- Fixes to the SMT-LIB 2.0 pretty printing mode.

- Detect miss-annotated SMT-LIB benchmarks to avoid crashes when 
  using the wrong solvers. Thanks to Trevor Hansen.

- A digression in the managed API from 2.10 
  when passing null parameters.

- Crash/incorrect handling of inequalities over the reals
  during quantifier elimination.
  Thanks to Mikkel Larsen Pedersen.

- Bug in destructive equality resolution.
  Thanks to Sascha Boehme.

- Bug in initialization for x64_mt executable on SMT benchmarks.
  Thanks to Alvin Cheung.
	

Version 2.11
============

The following features are added in this release:

- SMT-LIB 2.0 parsing support for (! ..) in quantifiers and (_ ..).

- Allow passing strings to function and sort declarations in the .NET Theory builders.

- Add a parameter to the proof construct for theory lemmas to indicate which theory
  provided the lemma.
	
- More detailed proof production in rewrite steps.
  
The following bugs are fixed in this release:

- A bug in BV propagation. Thanks to Trevor Hansen.


Version 2.10
============

The following bugs are fixed in this release:

- Inconsistent printing of integer and real types from 
  the low level and SMT-LIB pretty printers. 
  Thanks to Sascha Boehme.

- Missing relevancy propagation and memory smash in
  user-theory plugins.
  Thanks to Stan Rosenberg.

Version 2.9
===========

The following bugs are fixed in this release:

- Incorrect constant folding of extraction for large bit-vectors.
  Thanks to Alvin.
	
- Z3 crashed when using patterns that are variables.
  Thanks to Michael Emmi.

- Unsound array property fragment handling of non-integer types.
  Thanks to Juergen Christ.

- The quantifier elimination procedure for data-types has
  been replaced.
  Thanks to Josh Berdine.

- Refresh 2.9.1: Add missing AssumeEq to the .NET managed API. 
  Thanks to Stan Rosenberg.

Version 2.8
===========

The following features have been added:

- User theories: The user can add theory solvers that
  get invoked by Z3's core during search.
  See also \ref theory_plugin_ex.

- SMT2 features: parse smt2 let bindings.
    
The following bugs are fixed in this release:
	
- Incorrect semantics of constant folding for (bvsmod 0 x), where
  x is positive, incorrect constant folding for bvsdiv, incorrect
  simplification of bvnor, bvnand, incorrect compilation of
  bvshl when using a shift amount that evaluates to the length
  of the bit-vector. Thanks to Trevor Hansen and Robert Brummayer. 

- Incorrect NNF conversion in linear quantifier elimination routines.
  Thanks to Josh Berdine.

- Missing constant folding of extraction for large bit-vectors.
  Thanks to Alvin.

- Missing APIs for bvredand and bvredor. 

Version 2.7
===========

The following features have been added:
	
- Partial support for SMT-LIB 2.0 format:
  Added declare-fun, define-fun, declare-sort, define-sort, get-value

- Added coercion function to_int and testing function is_int. 
  To coerce from reals to integers and to test whether a real is an integer.
  The function to_real was already supported.

- Added Z3_repeat to create the repetition of bit-vectors.

The following bugs are fixed in this release:
	
- Incorrect semantics of constant folding for bvsmod. 

- Incorrect semantics of constant folding for div/mod.
  Thanks to Sascha Boehme.	  

- Non-termination problem associated with option LOOKAHEAD=true.
  It gets set for QF_UF in auto-configuration mode.
  Thanks to Pierre-Christophe Bué.

- Incorrect axioms created for injective functions.
  Thanks to Sascha Boehme.

- Stack overflow during simplification of large nested
  bit-vector terms. Thanks to David Molnar.

- Crash in unsat-core generation when enabling SOLVER=true.
  Thanks to Lucas Cordeiro.

- Unlimited cache growth while simplifying bit-vectors.
  Thanks to Eric Landers.

- Crash when solving array property formulas using non-standard
  array operators. 
  Thanks to Sascha Boehme.

Version 2.6
===========

This release fixes a few bugs.
Thanks to Marko Kääramees for reporting a bug in the strong context simplifier and
to Josh Berdine. 

This release also introduces some new preprocessing features:

- More efficient destructive equality resolution DER=true.
        
- DISTRIBUTE_FORALL=true (distributes universal quantifiers over conjunctions, this transformation may affect pattern inference).

- Rewriter that uses universally quantified equations PRE_DEMODULATOR=true (yes, the option name is not good, we will change it in a future release).

- REDUCE_ARGS=true (this transformation is essentially a partial ackermannization for functions where a particular argument is always an interpreted value).

- Better support for macro detection (a macro is a universally quantified formula of the form Forall X. F(X) = T[X]). We also change the option name, now it is called MACRO_FINDER=true.

- ELIM_QUANTIFIERS=true enables quantifier elimination methods. Previous variants called QUANT_ARITH are deprecated.

Version 2.5
===========

This release introduces the following features:

- STRONG_CONTEXT_SIMPLIFIER=true allows simplifying sub-formulas
  to true/false depending on context-dependent information.
  The approach that we use is described on
  the <a href="http://community.research.microsoft.com/forums/p/4493/8140.aspx">
  Microsoft Z3 forum</a>.

- Some parameter values can be updated over the API. This functionality is called
  <tt>Z3_update_param_value</tt> in the C API. This is particularly useful
  for turning the strong context simplifier on and off.  
 
It also fixes bugs reported by Enric Rodríguez Carbonell, 
Nuno Lopes, Josh Berdine, Ethan Jackson, Rob Quigley and 
Lucas Cordeiro.

Version 2.4
===========
        
This release introduces the following features:

- Labeled literals for the SMT-LIB format. 
  The Simplify format has supported labeled formulas 
  to simplify displaying counter-examples. 
  Section \ref smtlib_labels explains how labels are now
  supported in the SMT-LIB format.

- Preliminary support for SMT-LIB2

It fixes the following bugs:

- Bug in non-linear arithmetic routines.

- Crash observed a class of modular integer arithmetic formulas.

- Incomplete saturation leading to incorrectly sat labeling.

- Crash in the bit-vector procedure when using int2bv and bv2int.

Thanks to Michal Moskal, Sascha Boehme and Ethan Jackson.

Version 2.3
===========

This release introduces the following features:

- F# Quotation utilities. The release contains a new directory 'utils'. 
  It contains utilities built on top of Z3. The main one is support for
  translating F# quoted expressions into Z3 formulas.

- QUANT_ARITH configuration. 
  Complete quantifier-elimination simplification for linear real and linear integer
  arithmetic. QUANT_ARITH=1 uses Ferrante/Rackhoff for reals and Cooper's method for integers.
  QUANT_ARITH=2 uses Fourier-Motzkin for reals and the Omega test for integers.

It fixes the following bugs:

- Incorrect simplification of map over store in the extended array theory. Reported by Catalin Hritcu.

- Incomplete handling of equality propagation with constant arrays. Reported by Catalin Hritcu.

- Crash in bit-vector theory.
 
- Incorrectness in proof reconstruction for quantifier manipulation.

Thanks to Catalin Hritcu, Nikolai Tillmann and Sascha Boehme.

Version 2.2
===========

This release fixes minor bugs. 
It introduces some additional features in the SMT-LIB front-end 
to make it easier to parse new operators in the theory of arrays.
These are described in \ref smtlibext. 

Version 2.1
===========

This is a bug fix release.
Many thanks to Robert Brummayer, Carine Pascal, François Remy, 
Rajesh K Karmani, Roberto Lublinerman and numerous others for their 
feedback and bug reports.

Version 2.0
===========

- <a href="http://research.microsoft.com/en-us/um/people/leonardo/parallel_z3.pdf">Parallel Z3</a>. 
  Thanks to Christoph Wintersteiger there is a binary 
  supporting running multiple instances of Z3 from different threads,
  but more interestingly, also making use of multiple cores for 
  a single formula. 

- Check Assumptions.
  The binary API exposes a new call #Z3_check_assumptions, which
  allows passing in additional assumptions while checking for 
  consistency of the already asserted formulas.
  The API function returns a subset of the assumptions that were
  used in an unsatisfiable core. It also returns an optional
  proof object.

- Proof Objects.
  The #Z3_check_assumptions returns a proof object if
  the configuration flag PROOF_MODE is set to 1 or 2.

- Partial support for non-linear arithmetic. 
  The support uses support for computing Groebner bases.
  It allows solving some, but far from all, formulas using 
  polynomials over the reals. Uses should be aware that the 
  support for non-linear arithmetic (over the reals) is not complete in Z3.
       
- Recursive data-types.
  The theory of well-founded recursive data-types is supported
  over the binary APIs. It supports ground satisfiability checking
  for tuples, enumeration types (scalars), 
  lists and mutually recursive data-types.
