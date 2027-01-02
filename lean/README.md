# Lean proof workspace

This workspace pins **Lean 4.34.0** and supports the
[proof integration plan](../doc/lean-proof-plan.md). A first native-certificate
reconstructor now handles `asserted`, `unit-resolution`, `mp`, and Boolean
`rewrite`, plus `refl`, `symm`, `trans`, `trans*`, `iff-true`, `iff-false`,
Boolean `monotonicity`, `and-elim`, and `not-or-elim`, with scoped `hypothesis`
and `lemma` proofs and supported Boolean `def-axiom` clauses. For quantifier-free
linear real arithmetic it also handles `th-lemma` nodes carrying `farkas`,
`bound`, `implied-eq`, `triangle-eq`, `euf`, `smt`, or `cnf` hints (with or
without premises) and arithmetic rewrites,
proved by `grind` over a `Rat` encoding of the Real variables, and Real-valued
`ite` terms, whose gate clauses are proved with `ite_eq_left` and
`ite_eq_right`. For quantifier-free uninterpreted functions (QF_UF) the
uninterpreted sorts become one type variable with indexed families of
constants, functions, and predicates over argument lists (one carrier for
every sort is sound for unsatisfiability; the exporter README gives the
argument), `ite` terms over a sort are
Lean's `ite` with their gate clauses proved as for Real, and `grind`'s
congruence closure proves the `euf` lemmas. Other native proof rules are
still unsupported.

## Verified checker for clause-log certificates (Z3Checker)

`Z3Checker` is a separate route. It checks a certificate written from Z3's `sat.smt` clause
log, using a checker proved sound in Lean, without generating tactic proofs. It runs as the
executable `z3check` or inside Lean by `native_decide`. See
[Z3Checker/README.md](Z3Checker/README.md) for what it covers and for commands that run one
example end to end, with the Python reference checker and with the compiled Lean checker.

## Tests by inference rule

The [Lean proofs workflow](../.github/workflows/lean-proofs.yml) runs the
Lean Proof Checker in shard 1. Its cases and rule catalog live in
[`lean/python/data/proof_checker/`](python/data/proof_checker), separate from `lean/python/lean_proof_checker.py`
and `lean/python/lean_proof_checker_tests.py`. Each case isolates steps of its target
rule. Missing target steps, accepted mutants, and regressions against
`test.json` fail the run. The summary shows every catalog rule, including
rules without cases, and separates script coverage from verified checker
coverage. Whole-proof regressions and benchmark probes remain separate.

The public page [`lean-proof-checker.html`](https://z3prover.github.io/coz3/lean-proof-checker.html)
shows the results recorded in `lean/proof_checker/results.json`. The workflow
`lean-proof-checker-page.yml` renders and publishes it when a change to that file is
merged into `master`; nothing is measured again, so a change to the Lean Proof Checker or
the checkers has to include the results of `lean_proof_checker.py run`. The rule
graphic comes first, followed by its legend and the results table. Runs of the
`Lean proofs` workflow check the Lean Proof Checker but do not publish the page.

The page's progress section shows how each merged pull request changed the unit
tests. `scripts/lean_proof_checker_history.py` reads it from the versions of
`lean/proof_checker/results.json` in the Git history when the page is published.

The page also draws which rules the Lean-verified proofs of whole benchmarks
use, from `lean/proof_checker/benchmarks.json`. `lean/python/lean_proof_checker_benchmarks.py`
writes that file from the artifacts of a `Lean proofs` run's boundary probe, and
`scripts/lean_proof_checker_layout.mjs` adds the graphs' layout with msagljs.

From the Z3 repository root, with a Release build in `build/`, run the Lean Proof Checker
alone with:

```sh
PYTHONPATH=build/python Z3_EXE="$PWD/build/z3" \
  python3 -m unittest discover -s lean/python -p lean_proof_checker_tests.py -v
```

Set `Z3_LEAN_PROOF_CHECKER_DIR` to use a different local fixture directory.

## Check a native Z3 refutation

The Boolean inputs live in
[Z3Prover/z3test](https://github.com/Z3Prover/z3test/tree/master/regressions/proofs/lean)
under `regressions/proofs/lean/`; the commands below assume a z3test checkout
next to this repository. From the repository root:

```sh
PYTHONPATH=build/python python3 lean/python/proof_certificate.py \
  ../z3test/regressions/proofs/lean/unit_resolution.smt2 > /tmp/unit_resolution.json
PYTHONPATH=build/python python3 lean/python/proof_to_lean.py \
  ../z3test/regressions/proofs/lean/unit_resolution.smt2 /tmp/unit_resolution.json \
  -o /tmp/unit_resolution.lean
```

For an example that also requires implication rewriting and `mp`, replace
`unit_resolution` with `boolean_rewrite` in both commands. Use
`boolean_structural` to also exercise transitivity, congruence, and
negated-disjunction elimination. Use `boolean_branching` to exercise temporary
hypotheses and learned clauses. Use `boolean_def_axiom` for clauses forcing both
arguments of an xor to be true, requiring a Boolean gate clause after
preprocessing.

For linear real arithmetic the exporter rebuilds the `sat.smt` clause log and
needs the z3 executable:

```sh
PYTHONPATH=build/python python3 lean/python/proof_certificate.py --z3 build/z3 \
  ../z3test/regressions/proofs/lean/lra_farkas.smt2 > /tmp/lra_farkas.json
PYTHONPATH=build/python python3 lean/python/proof_to_lean.py \
  ../z3test/regressions/proofs/lean/lra_farkas.smt2 /tmp/lra_farkas.json \
  -o /tmp/lra_farkas.lean
```

The resulting theorem quantifies over `_vars : Nat -> Rat` as well as the atom
valuation and depends on the three standard axioms through Lean core's `Rat`
library; the Boolean slice stays axiom-free. See the exporter documentation
for the Real-as-Rat trust statement. A QF_UF input goes through the same two
commands; its theorem quantifies over `(_m : Interpretation)` instead of
`_vars`, a structure the file declares with the fields `U : Type`,
`elems : Nat -> U`, `funs : Nat -> List U -> U`, `preds : Nat -> List U -> Prop`,
and `bool : Prop -> U` (Boolean arguments of functions and predicates are
injected into `_m.U` by `_m.bool`), and `grind`'s congruence
proofs report the same three axioms. A QF_UF certificate from the legacy
proof object (`proof_certificate.py --core legacy`) carries the smt core's
own equality proofs instead of `euf` hints; its `trans`, `symm`, and
`monotonicity` steps become `Eq.trans`, `Eq.symm`, and `congrArg` terms over
`_m.U`, checked by Lean's type checker without `grind`; an input whose only
uninterpreted symbols are predicates over Bool (no sort) takes the same
structure, with `_m.U` holding nothing but the injected Boolean arguments, and
is certified from the legacy proof object only. A QF_LRA certificate
from the legacy proof object carries `theory_lra`'s Farkas coefficients as
`th-lemma` parameters; each such step is stated as the implication from its
premises, re-derived in Python and proved by `grind`, and congruence through
an arithmetic operator is a `grind` lemma over the argument equalities. A
QF_UFLRA input (uninterpreted sorts or functions mixed with linear real
arithmetic) takes both the `_vars` valuation and the structure, with two more
fields `real : Rat -> U` and `rfuns : Nat -> List U -> Rat`: a Real argument of a
function or predicate is injected into `_m.U` by `_m.real`, and a function with a
Real result is the family `_m.rfuns`, whose applications are the atoms of the
linear forms; both cores certify it, predicates over Bool alone included. A
QF_LIA input (linear integer arithmetic on its own) is certified from both
cores; its theorem quantifies over `_vars : Nat -> Int`, its
theory lemmas and arithmetic rewrites are proved by `first | omega | grind`,
and the integer solver's `cut` steps, its `arith` axioms defining `div` and
`mod` by a numeral, the legacy core's cuts (bare `arith` steps with
premises) and lattice conflicts (`farkas` without coefficients), and Farkas
steps whose coefficients rest on cuts, reach Lean with their shapes checked
only, so that tactic is the check for them (`omega` reads `/` and `%` by a
positive numeral; an `arith` axiom with a negative divisor falls to `grind`).
Integer `div` and `mod` are Lean's Euclidean `/` and `%` (nonzero constant
divisors only in the assertions; any other there is rejected) and `abs` is the classical `ite`
SMT-LIB defines it as. A QF_UFLIA input (the same mixed with uninterpreted sorts
or functions) takes the QF_UFLRA encoding over Int instead,
`(_vars : Nat -> Int)` and the fields `int : Int -> U` and
`ifuns : Nat -> List U -> Int`, and is certified from the clause log
only, with `first | omega | grind` for its lemmas and helpers.

The second command checks the generated proof with Lean before publishing it.
It requires the original input separately and verifies that the certificate's
assertion roots match that input. Unsupported rules and invalid certificates fail
explicitly; the producer's `unsat` label is never enough.

The generated theorem derives `False` from the encoded original assertions using
Lean core proof terms, without any axioms or `sorry`. Boolean rewrites are checked
independently of the assertions by a direct proof term: truth values propagate
through the gates of both sides (one typed `have` per step) and, where that does
not settle a side, the term splits on an atom with `Decidable.em`; the exhaustive
truth table over the atoms is only the fallback for an equivalence the prover
cannot settle. Structural rules use direct logical proof terms, without truth
tables.
Condensed transitivity (`trans*`) follows equivalence paths through its supplied
premises, including reversed and redundant edges, and composes the result with
`Iff.symm` and `Iff.trans`. It rejects disconnected endpoints and preserves the
hypothesis dependencies of every premise.
Each supported `def-axiom` clause is proved in a separate Lean theorem with no
input assertions, not introduced as an axiom. Gate clauses for not, and/or,
implication, equivalence, xor, and Boolean ite use direct proof terms over
immediate operands; nested atoms are not enumerated. Invalid or unsupported
clauses are rejected even when unused. Fresh-symbol definitions remain outside
this slice.
Open proof steps are functions of their temporary hypotheses. Each `lemma`
discharges all hypotheses of its contradiction, including in nested and shared
subproofs; a final proof with any open hypothesis is rejected.
Temporary decidability witnesses for rewrites, double-negation cancellation,
gate clauses, and learned clauses are eliminated constructively from the
refutation, so they do not become extra theorem hypotheses. Refutations longer
than 500 steps are split into separately checked `private theorem`s of at most
500 nested steps each, in every fragment; propositional lemmas receive their
witnesses as parameters so the split proof stays axiom-free. A rewrite that falls
back to its truth table can exceed Lean's resource limits; failures never
publish a proof.
Parsing and SMT-to-Lean statement translation remain trusted frontend components.
See [the exporter documentation](python/README.md) for the exact scope
and trust boundary.

## Sequence and regex semantics (Z3SeqProofs)

The `Z3SeqProofs` library is a separate, growing Lean development providing
the semantic backing for c3mv's sequence/regex engine (`src/ast/rewriter/
seq_derive.*`, `src/ast/seq/seq_mem_facet.*`, `src/ast/rewriter/
seq_range_predicate.*`): an `EffectiveBooleanAlgebra` (EBA) typeclass, a
closed regex type `RE` with reference language semantics, Brzozowski
derivatives (`null`/`derivative`) proved sound and complete against that
semantics, a concrete EBA instance modeling `seq::range_predicate`
(`RangePredicate.lean`: canonical range vectors whose Boolean operations
follow the C++ linear sweeps and provably preserve canonical form, so
equality of range vectors is equality of the character sets), symbolic
derivatives as transition-terms and their linear
form (matching `seq_derive.h`'s ITE-tree representation and
`light_ant_derivative_cofactors`'s split/merge behavior), and views
(matching `seq_view_witness.cpp`/`mem_monadic_split`). It also models
regex equivalence: `BisimUF.lean` follows `regex_bisim::are_equivalent_core`
(`src/ast/rewriter/seq_regex_bisim.cpp`) step by step, as a worklist over
derivative leaves with a functional union-find of xor pairs
(`UnionFind.lean`), and proves its `l_true` and `l_false` verdicts sound.
This includes Z3's tracking of guards it cannot evaluate (`l_undef`, e.g. a
`select` on an uninterpreted array): such a guard makes its path uncertain,
and only a certain path can justify `l_false`.
Completeness is proved relative to a finite closure: if a cofactor-closed
list `C` of states contains `p ⊕ q` and the guard evaluation decides all its
guards, a run with fuel `2 * |C|` always answers, and its answer is exact.
For Z3's derivative engine (`SmartDerivative.lean`) it remains to prove that
such a `C` exists, i.e. that the cofactor closure is finite.
`CofactorTargets.lean` reduces this to a question without paths or
configurations: `cofTargets r` lists every leaf the derivative of `r` can
have under any path (`hoist_ite` combines leaves of its arguments in either
order, `mk_complement` complements them, `mk_deriv_concat` appends the
tail), and a list closed under `cofTargets` is closed under Z3's cofactors
for every configuration (`cofsClosed_of_cofTargets`).
`ClosureFinite.lean` reduces the finiteness to an invariant: a predicate
that holds of the start state, is preserved by `cofTargets` and has finitely
many models gives such a list (`exists_cofsClosed_of_invariant`).
`Frames.lean` and `FramesP.lean` build candidates from the spines of the
union atoms of a state, split at strictly increasing heights into frames
read off the sub-terms of the start state. Each has finitely many models
and holds of a start state in normal form (`finS_good`, `good_self`,
`finS_goodP`, `goodP_self`). The refinement in `FramesP.lean` also admits
the unions that `appendFs` and the derivative of a union leave in the middle
of a spine; that `cofTargets` preserves it is not yet proved.
`ClosureUnion.lean` takes the first step: the union constructors
(`mk_union_core`, `mk_union`) and `Σ*` in front of a union (`appendFs`) keep
the union atoms in the classes the refined invariant allows.
`ClosureSeam.lean` prepares the next step, appending to a chain
(`mk_re_append`): the concatenations of the normal form are right-nested,
appending to a chain refolds element by element, and block splits survive
each thing `mk_re_concat` may do at a seam (deletion, absorption, the `Σ⁺`
merge, an unroll). The junction lemma that combines these is not proved yet.
At the `RangePred` instance the kernel runs this model on concrete regexes
(`decide +kernel`), which turns a verdict into a checked proof of
equivalence or non-equivalence (`Example.lean`).
The library is derived locally rather than vendoring the external EREQ/Lean
formalization it is modeled on, specifically so it can grow incrementally
(further sequence operators and regex algorithms) without a
cross-repository dependency, and so it never needs to carry EREQ's
`Existential`/quantifier constructor, which c3mv has no quantified-regex
counterpart for.

This library is **not yet wired into the proof-certificate exporter**
above: `theory_nseq` now builds a real proof DAG for its search derivations
(`OP_SEQ_PROOF` via `seq_util::mk_proof`, landed in #11816 - a
`proof_tracker_i` callback hooked into the search engine itself, with
fact-level derivations named per rule across essentially every facet, e.g.
`"seq-mem-derivative"` and `"seq-mem-nullable"` for the two conflict kinds
this library's `Derivatives.lean` models). But `lean/python/
proof_to_lean.py` does not yet recognize a `Seq` fragment or generate
certificates that invoke `Z3SeqProofs`'s theorems against that DAG. That
extension is tracked as follow-up work; `OP_SEQ_PROOF`'s actual rule names
and premise structure (not this library's own naming guesses) are now the
right starting point for designing it.

### Character classes

`pred p` stands for a character class, which Z3 spells as a term:
`re.range` with constant bounds, `re.allchar`, `str.to_re` of a
one-character string, and unions, intersections and differences of these.
`ClassSpelling.lean` proves that a spelling denotes the language of its
normal form, one canonical `RangePred`, and that two spellings normalize
to the same predicate exactly when they denote the same language. The
model normalizes every spelling. Z3's `regex_to_range_predicate`
normalizes only the spellings without a `str.to_re`, and its
`range_predicate_to_regex` spells a one-character range as a `str.to_re`,
so Z3 decodes a class it has materialized only if the class has no
one-character range. Both normalizations are sound; they differ in the
shape of the regexes they build.

### Loops

`RE.loop r lo hi` is Z3's `re.loop`, with `hi = none` for `r{lo,}`.
For consistent bounds, `mk_re_loop` simplifies `ε{lo,hi}` to `ε` and
`(ε ∪ s){lo,hi}` to `s{0,hi}` in either order of the union. More generally,
if the body accepts the empty word, empty repetitions can pad any count
up to `lo`, so `loopNull` can drop the lower bound.
`Loops.lean` proves the algebra of loop languages, by which the models of
`mk_re_loop`, `mk_re_power`, the loop merges of `mk_re_concat`,
`reduce_re_is_empty`, `is_subset` and the derivative are sound.
`LoopRules.lean` relates loops to the loop-free operators: `RE.unloop`
rewrites `r{m,n}` to `rᵐ·(ε ∪ r)ⁿ⁻ᵐ`, `r{m,}` to `rᵐ·r*` and `r{m,n}` with
`n < m` to `∅`, so loops add succinctness, not expressiveness. It also
proves the loop rules below, which Z3 does not apply yet.

### Z3 TODO: loop rules proved in Lean

Each rule is a partial function on `RE` that checks its own side conditions,
with a soundness theorem (`loopFlat_sound` and so on). To adopt a rule, add
it to the C++ site and call it at the same position in the Lean model of
that constructor (`loopR`, `starR`, `unionR` or `interR` in
`SeqRewriter.lean`), so that the constructor's `_correct` theorem covers it.

| C++ site | Lean rule | Rewrite |
| --- | --- | --- |
| `mk_re_loop` | `loopFlat` | `(r{a,b}){lo,h} → r{lo·a,h·b}` and `(r{a,b}){lo,} → r{lo·a,}` when the intervals `[j·a, j·b]`, `lo ≤ j`, leave no gap; `(r{a,}){lo,hi} → r{lo·a,}` for `hi ≠ 0` when `lo ≥ 1` or `a ≤ 1`; `(r*){lo,hi} → r*` for `hi ≠ 0` |
| `mk_re_star` | `starLoop` | `(r{a,hi})* → r*` for `a ≤ 1 ≤ hi` |
| `mk_re_union` | `loopUnion` | `r{a,ha} ∪ r{c,hc} → r{min a c, max ha hc}` when the intervals touch or overlap, reading `r*`, `ε` and `r` as `r{0,}`, `r{0,0}` and `r{1,1}` |
| `mk_re_inter` | `loopInter` | `p{a,ha} ∩ q{c,hc} → (p ⊓ q){max a c, min ha hc}` for character classes `p` and `q` |

Today `mk_re_loop` flattens only `(r·r*){lo,hi}`, `(r{l,}){lo,}` and
`(r{l,l}){n,n}`, and `mk_re_union` and `mk_re_inter` merge two loops only
when `is_subset` includes one in the other. `merge_regex_sets` has a TODO
for a related case, `A{0,l}·B` against `A*·B`. Z3's bounds are `unsigned`,
so the products and sums in these rules need the `UINT_MAX` guards of the
existing `mk_re_loop` rules.

### The word-equation solver (NSeq)

`Z3SeqProofs/NSeq/` models the search of the nseq solver (`theory_nseq`;
`src/ast/seq/seq_eq_facet.*`, `seq_mem_facet.*`, `seq_monadic.*`). A search
node holds word equations, memberships of words in views, and arithmetic
and character facts, each with a dependency on input literals. A rule
propagates facts, splits the node, or refutes it. `Constraint.lean` states
the invariant of the walk down the search tree, `WalkInv`: under a
valuation that satisfies the final dependency `D`, every fact whose
dependency lies in `D` holds. A rule is sound when it keeps the invariant,
so a conflict on facts with dependencies in `D` is impossible
(`WalkInv.conflict`). `Search.lean` and `Soundness.lean` lift the rules
to the whole search: when `solve` reports unsat, the conflict clause that
`theory_nseq` builds from its dependency is valid (`solve_valid`).
`Guard.lean` proves the same for the engine with the purity guards of its
unsat cache (`gsolve_valid`).

| Module | C++ | Main results |
| --- | --- | --- |
| `Reach.lean` | reach views over the Brzozowski cofactors; the language lemmas of `mem_split` and `mem_char_split` | `viewB`, `chain_mem`, `split_reach_enum`, `reachA_iff_reachB`, `z3CofsS_contract` |
| `LightAntimirov.lean` | `light_ant_derivative_cofactors` | `lantCofs_soundA`, `lantCofs_completeA`, `viewA_z3Lant` |
| `Word.lean` | the token words of the eq facet, `subst_in` | `evalW_substW`, `evalW_setStr_substW`, `evalW_reverse` |
| `Constraint.lean` | facts, dependencies, skolems, `broadcast_subst` | `WalkInv.derive`, `WalkInv.split`, `WalkInv.conflict`, `walkInv_substFacts`, `exists_skExt` |
| `ViewProduct.lean` | `view_witness::check`, `product_nonempty`, `minimize_core` | `productCheck_sound`, `product_refutes`, `WalkInv.product_conflict` |
| `MemSplit.lean` | `mem_monadic_split`, `mem_char_split`, the `is_dead` conflict | `memSplit_sound`, `run_exhaustive`, `WalkInv.memSplit`, `WalkInv.memSplit_conflict`, `WalkInv.charSplit` |
| `Monadic.lean` | `seq::monadic`, `mem_leaf_split` | `monSearch_refutes`, `refuted_sound`, `CoreRun.spec`, `WalkInv.leaf_conflict`, `WalkInv.decline` |
| `ProfileAbs.lean` | `seq::profile_abs`, the residues of `#σ(w) mod m` over the words of a regex | `run_sound`, `residuesIn_sound`, `memoOK_init` |
| `LetterCount.lean` | `check_letter_conflict`, the letter-count refutation of the mem facet | `search_iff`, `check_sound`, `WalkInv.letter_conflict` |
| `LenAbs.lean` | `len_abs`, the length abstraction of a regex: bounds, period and residues | `residuesMod_sound`, `gcdA_dvd`, `concat_sound`, `meet_sound`, `star_sound`, `loop_sound`, `wf_loop` |
| `LengthAbs.lean` | `rex::info` (nullability and `len_abs`), the min- and max-length lemmas, `can_be_member`, `mem_parikh_split` | `nl_sound`, `infoLen_sound`, `canBeMember_sound`, `WalkInv.mem_min_length`, `WalkInv.mem_max_length`, `WalkInv.parikh_conflict` |
| `LengthRules.lean` | `seq-eq-position`, `seq-mem-disjoint-letter-length`, `mem_var_bounds_propagation` (`mk_loop_proper`), assumption literals | `WalkInv.eq_position`, `disjoint_letter_iff`, `WalkInv.disjoint_letter`, `L_varBoundsRE`, `WalkInv.mem_length_bounds`, `WalkInv.assume` |
| `LengthSet.lean` | `encode_length_set`, the visit-count length encoding of a membership (`seq-mem-length-set`) | `enc_sound`, `encodeLengthSet_sound`, `wit_good`, `counters_wellOrdered`, `counterSkolems_append`, `WalkInv.mem_length_set` |
| `EqApprox.lean` | `seq_eq_approx`, the regular abstraction of a word equation (`eq_approx_split`, `smt.seq.eq_approx`) | `bfs_sound`, `eq_closed_refutes`, `intersectNonempty_sound`, `segsHold_toSegments`, `WalkInv.eq_approx_conflict` |
| `NielsenSplit.lean` | `word_eq_split::split`: length alignment, `seq-eq-char`, the five-way split and the block split, forward and backward | `fiveWay_exhaustive`, `blockSplit_exhaustive`, `WalkInv.fiveWay`, `WalkInv.blockSplit`, `WalkInv.charEq`, `WalkInv.lengthAlign` |
| `EqRules.lean` | the substitution log (`apply_subst`, `eliminate`), `simplify_equation`, `reduce_eq` (`reduce_front`, `reduce_back`, `split_bag`), `eq_split` | `NodeInv`, `elim_sound`, `ReduceSound.andThen`, `WalkInv.reduce_clash`, `WalkInv.eqSplit`, `NodeInv.solve`, `NodeInv.fiveWay` |
| `DeqRules.lean` | `deq_facet` (`simplify`, `deq_propagation`, `deq_split`) and the disequations of `new_diseq_eh` | `cancelDeq_neq_iff`, `deqSplit_exhaustive`, `deqSplit_sound`, `WalkInv.deqSplit`, `NodeInv.deqSplit`, `NodeInv.deqEmptySide` |
| `MemRules.lean` | `mem_propagation::propagate`: `seq-mem-exclude-literal`, ground acceptance, the derivative scan and `seq-mem-nullable`, the `view_witness` checks with model lengths, the monadic endgame | `exclude_literal_iff`, `WalkInv.exclude_literal`, `WalkInv.ground_reject`, `ScanOracle.Sound.holds_nullable`, `WalkInv.nullable`, `WalkInv.assume_lens`, `WalkInv.vw_conflict`, `WalkInv.endgame_conflict` |
| `Search.lean` | `stx::search_tree`: `dfs`, `solve` and its rounds, the unsat cache (`cache_lookup`, `cache_insert`), the aggregate dependency | `Refuted.sound`, `Dfs.post`, `Children.post`, `Solve.unsat`, `Solve.refutes` |
| `Soundness.lean` | the nseq instance of the search: nodes with the substitution log, cache entries (`unsat_core_entry`, `filter_by_conflict_dep`, `core_dependency`), the conflict clause of `theory_nseq`; the cache hazards K3 and K4 | `refuted_iff`, `hit_conflict`, `valid_of_rel`, `NContract.contract`, `RootOK.steps`, `solve_valid`, `K3.naive_unsound`, `K4.reached_unsound` |
| `SoundnessRules.lean` | the rules that discharge `NContract`: the writes and reads of a rule, the full and the relative invariant, `contributes_to_signature` | `split_of_exhaustive`, `split_fiveWay`, `split_memSplit`, `relInv_stable`, `rel_step_elimEq`, `rel_split_fiveWay`, `refuted_full_of_rel`, `K3.read_excluded` |
| `Guard.lean` | the purity guards of the unsat cache (#12087): the scope tags of the substitution log (`get_subst`), `account_stale_views`, the uncacheable marks, the hidden entailments of `dfs` | `GSolve.unsat`, `GSolve.forget`, `refuted_frame_iff_rel`, `frame_step_elimEq`, `NGContract.contract`, `gsolve_valid`, `K3.guarded`, `K4.guarded`, `K5.guarded` |

What a proof assumes of the C++ is a hypothesis of its theorem: the
contract of the cofactor functions (`Transitions.Contract`, which
`z3Transitions` meets) and the contract of each oracle that a search calls
(`SplitOracle.Sound`, `MonOracle.Sound`). Among them, a live-state search
that does not fail has found every live state (`LiveSound`,
`LiveComplete`), and a run of `mem_split` that gives up is not a
refutation (`run_cut`). The letter-count check assumes that `is_range`
classifies character classes correctly (`ClassInfoSound`), and that the
language of each membership's view lies in that of the Z3 regex that
`profile_abs` reads; the length rules assume the same of the Z3 regex that
`rex::info`, `seq-mem-disjoint-letter-length` and `encode_length_set` read.
The length-set lemmas hold when the counters have their definitional values
(`counter_def_of_skSat`), which a skolem extension provides if distinct
counters have distinct symbols (`counters_wellOrdered`). The regular
abstraction of an equation assumes that `nullable` and `guard_set::eval`
answer false only for states that are not nullable and for guards that no
character satisfies (`NullSound`, `GuardSound`). The rules of the eq and
deq facets assume the contract of `reduce_eq` (`ReduceSound`) and that
`are_distinct` answers true only for distinct characters; their skolems
(`nielsenSk`, `blockSk`, `eqSplitSk`, `deqSks`) hold when they have their
definitional values. The rules of `mem_propagation::propagate` assume that
`regex_witness::accepts` is right when it answers (`GroundAccSound`, which
the verified `acceptsBy` meets on words of literals) and the contract of
the derivative scan and of `is_nullable` (`ScanOracle.Sound`, which
`modelScan` meets); a length `len(v) = k` of the arithmetic model has that
literal as its dependency (`WalkInv.assume_lens`). The soundness of the
search (`solve_valid`) assumes that the facts and log entries of the root
are entailed by their dependencies (`RootOK`), that the skolem table is
well-ordered and the literals of the dependency read no skolem, and the
contract of the engine (`NContract`): its steps, splits and conflicts are
rules of the node invariant, a lookup returns a hit, and every entry it
caches covers the node it is taken at and is refuted relative to that
node's log. By the audit of what the rules read, the C++ before #12087 met
the last only in runs without the latent cache hazards K3, K4 and K5
(`Soundness.lean`). The guards of #12087 discharge it (`Guard.lean`):
`gsolve_valid` replaces it by the purity obligations of `NGContract`,
under which an entry only needs to cover its node.
The model of the engine assumes that a plugin raises at most one conflict
per call and that the iterators raise none. Not modelled yet: powers
(`seq.power`) and their merging (`merge_adjacent`), the reductions of
`reduce_eq` that only its contract covers, regex equations and
disequations (`req_facet`), `str.contains` disequations
(`ncontains_facet`), `word_template_propagation`, and model construction.

### Deciding memberships by splitting (Resplit)

`Z3SeqProofs/Resplit/` proves a decision procedure for Boolean combinations
of memberships `u ∈ r`, where `u` is a word over letters and string
variables. `Reduce(u, r)` consumes `u` from the left: it takes the
derivative at a letter and, at a variable `x` followed by more of the word,
splits `r` along a split function `τ(r)`, a list of pairs `(Δ, ∇)` with
`uv ∈ L(r)` iff `u ∈ L(Δ)` and `v ∈ L(∇)` for some pair. `Decide` puts the
reductions in disjunctive normal form and answers sat iff some disjunct
gives each variable a nonempty intersection of its constraints, from which
a solution is read off. `Decide.lean` is generic in `τ` and in the right
sides of the constraints; `ViewSplit.lean` instantiates it with the view
split `σ̌(r) = {(r/s, s) | s ∈ δ*(r)}`, once with views `r/s` over a
derivative `δ` and once with the views of the engine, which gives the
search of `seq::monadic` (`src/ast/seq/seq_monadic.cpp`).
`SplitAlgebra.lean` instantiates it with the algebraic split `σ(r)`, a list
of pairs of regexes computed by recursion over `r` in an algebra of such
lists (union, intersection, complement, concatenation), and with a variant
that splits some regexes along their linear form. Master does not implement
this split; the z3-tacas branch does, in its regex factorization rule.

| Module | C++ | Main results |
| --- | --- | --- |
| `Decide.lean` | the procedure, generic in `τ` | `Ops.reduce_correct`, `Form.holds_iff_dnf`, `Conj.prim_conj`, `Ops.decide_correct`, `Ops.solve_sound`, `Ops.decideB_correct` |
| `ViewSplit.lean` | `seq::monadic`: `der_elem`, `nullable`, the views of `commit_next`, `group_nonempty`, `materialize_all` | `splitV_correct`, `DersCover.of_closure`, `viewOps_decide`, `viewOps_decideB`, `monOps_split`, `monOps_correct_of_sound`, `monOps_refutes`, `monOps_solves` |
| `MonSearch.lean` | `seq::monadic`: `run_search`, `leaf`, `materialize_recorded`, `model_accepts`, the policies of `decide` | `cutResult_cases`, `monSearch_sat`, `monWord_groupsSat`, `Solved.sound`, `refuted_of_unsat`, `monSearch_eq_dnf`, `monSearch_nil_iff_decide`, `monSearch_nil_iff`, `monResult_ne_undef`, `monResult_sat_iff`, `monSearch_solve`, `monSearch_readOff`, `monSearch_model`, `monSearch_decides` |
| `SplitAlgebra.lean` | none on master; the split engine of the z3-tacas branch and its regex factorization rule | `split_algebra`, `not_LS_iff`, `kleene_factorization`, `splitA_correct`, `LF_split`, `factors_deriv`, `splitD_factors`, `Factors.unique`, `factor_membership`, `splitA_decide`, `splitD_decide` |

`Decide` assumes the laws of its operations (`Ops.Correct`): the derivative
and nullability are exact, `τ` meets the split law above, and the test of
an intersection answers with a word of it exactly when it is not empty
(`WitnessExact`); negated memberships also need the complement to be exact
(`Ops.ComplCorrect`). The view split over `δ` meets the split law when its
list of derivatives holds every derivative from which a word is accepted
(`DersCover`). Such a list exists only when `r` has finitely many live
derivatives, which fails for the plain derivative of `Derivatives.lean`
(`a*` has infinitely many); for Z3's derivative it is the open closure
question above. The engine's
split meets the split law when the cofactors meet their contract
(`Transitions.Contract`) and the live-state search finds every live state
(`LiveComplete`, which `MonOracle.Sound` gives when the search does not
fail).

`MonSearch.lean` proves that `monSearch` (`Monadic.lean`), one oriented run
of the engine's depth-first search, refines `Decide`. With an exact oracle
(`OracleExact`: the derivative and nullability are exact, the live search
never gives up and finds every live state, and the test of a group always
answers and is right), the solutions of the search are the disjuncts of the
normal form that pass the test of `Decide`, in order (`monSearch_eq_dnf`):
the early tests of a group drop only disjuncts that the final test rejects,
and a literal step to `∅` only unsatisfiable ones. So a search that runs to
the end never answers `l_undef`, answers `l_false` iff `Decide` does, and
its first solution is the first disjunct that passes the test, reversed,
which `Ops.solve` reads off; the engine's read-off of it satisfies the
memberships (`monSearch_decides`). Such a live search exists only when
every state has finitely many live states, the closure question above.
With a sound oracle only, `l_false` stays sound (`refuted_of_unsat`), and
so does a read-off of a solution that answers for every variable
(`monSearch_sat`, `monWord_groupsSat`), also under the reversed attempts
and the relaxations of `decide` (`Solved.sound`). A run that gives up
answers as the whole search does, or `l_undef` (`cutResult_cases`).

The algebraic split meets the split law for every regex (`splitA_correct`).
Unlike the view split it needs no finiteness of derivatives, since it is
computed by recursion over the regex, and with the derivative, nullability
and complement of `RE`, `splitA_decide` assumes only that the test of an
intersection is exact. The header of `SplitAlgebra.lean` maps the parts of
the z3-tacas split engine to the lemmas and lists what is not modelled: the
lookahead oracle, the emptiness checks, the lazy generation of the splits,
and the algorithm of the simplifications.

### Citing the C++

The modules cite the C++ they model by name and never by line number, so that
an unrelated edit of the C++ leaves their comments valid. A file is cited by
its name (`seq_eq_facet.cpp`), a function, member or enum value by its
qualified name (`deq_facet::simplify`, `search_tree::dfs`,
`simplify_result::conflict`), and a step inside a function by the rule it
records, a string literal of the C++ such as `seq-deq-char`, or else by a call
or a branch it takes. The script

```sh
python3 scripts/check_lean_cpp_refs.py
```

checks that these references, in backticks, still resolve in `src/`, and
rejects line-number citations; it exits with status 1 if one does not. The
workflow `.github/workflows/lean-cpp-refs.yml` runs it on every pull request
and push to master that changes `lean/` or the script. A change of the C++
alone does not run it, so a renamed function that a module cites is reported
when the Lean sources next change. With `--names` it also checks that the
snake_case names in backticks occur in the C++ or in the Lean code;
mathematical notation and tactic names in backticks fail this check too, so it
is not run by default. `-v` lists the references that resolve.

## Audit preprocessing

The opt-in harness distinguishes real preprocessing from a pass skipped in
proof mode:

```sh
PYTHONPATH=build/python python3 lean/python/proof_preprocessing.py \
  ../z3test/regressions/proofs/lean/boolean_solve_eqs.smt2 --require-search
```

It compares the simplifier and tactic APIs with proofs off/on and reports native
proofs, elimination/search statistics, and actual Lean replay results as JSON.
For a preprocessing-only contradiction, use `../z3test/regressions/proofs/lean/unit_resolution.smt2`
without `--require-search`. Refutations are checked against the original input,
not a replacement goal.

Both examples now succeed through both interfaces, with observed variable
elimination and Lean-checked, axiom-free refutations. The native producer
preserves equality-substitution evidence, including through incremental replay
and tracked assertions. `iff-true` and `iff-false` justify replacing Boolean
units by constants.

Proof mode supports direct equalities and Boolean units; theory-specific and
conditional extraction still await their own certificates and are skipped.
See [the plan](../doc/lean-proof-plan.md#preprocessing-evidence-audit) for the
boundary. The harness still rejects missing evidence and bypassed passes;
successful solver output alone does not count as verification.

## Recheck a proof artifact

`check_lean.sh` still accepts Lean source files, not JSON. To recheck the artifact:

```sh
./scripts/check_lean.sh /tmp/unit_resolution.lean
```

## Check proofs

From the repository root:

```sh
# Build and check the example library.
./scripts/check_lean.sh

# Check a file. The .txt extension is accepted as well as .lean.
./scripts/check_lean.sh /tmp/l.txt

# Check several files, stopping at the first failure.
./scripts/check_lean.sh path/to/first.lean path/to/second.lean

# Check a chain of modules: each file may import the ones before it by file name.
./scripts/check_lean.sh --chain path/to/Part_0.lean path/to/Part_1.lean path/to/proof.lean
```

The script can be invoked from other directories too. Relative file arguments
are resolved against the caller's directory, not against the Lean workspace.
Paths containing spaces must be quoted. Use `--help` for usage.

The helper builds the local library before checking supplied files, so they can
use `import Z3Proofs`. It selects the toolchain from `lean-toolchain` explicitly,
independently of your default toolchain.

With `--chain` the files are one certificate split into modules
(`proof_to_lean.py` does this above 8 MB of Lean text, because one `lean`
process keeps what it elaborated of a whole file in memory). Every file is
checked by its own `lean` process under the flags below; each file but the last
is also compiled to an `.olean` in a temporary directory that is on the search
path of the later files only, and is removed when the run ends. A file that is
imported must be named `IDENTIFIER.lean`; the last file can have any name. The
chain stops at the first file Lean rejects, so a later file never reads a module
that was not accepted. The later processes read those `.olean` files as they
read Lean's own library: the kernel checked each declaration once, in the
process that compiled it.

While a chain runs, its `.olean` files take 5 to 9 MB of disk per MB of Lean
text (176 MB for a 31.7 MB certificate). The directory that holds them is a
fresh one made by `mktemp -d`, and a run that is killed with SIGKILL cannot
remove it. A caller that runs chains under a deadline sets `Z3_LEAN_CHAIN_DIR`
to a directory it removes itself: the fresh directory is then made there
(`proof_to_lean.check_and_write` names its staging directory next to the
output).

Checks use `--trust=0`, so the kernel checks every declaration of the file a
`lean` process elaborates (a module it imports is read from its `.olean` and
not checked again; for a chain that is the paragraph above), and
`-DwarningAsError=true` to treat warnings, including ordinary `sorry`/`admit`
placeholders, as errors. Every `lean` process, including the library build, runs
with `--memory=8192`, so a proof that needs more than 8 GB fails with
`excessive memory consumption detected` instead of exhausting the machine. A
successful run prints `Lean checks passed.` and exits with status 0; build or
checking failures return a nonzero status.

This is a Lean source checker, not an audit of explicit axioms or other trusted
features, and not a sandbox for executing untrusted Lean code.

## Install the toolchain

Install [elan](https://github.com/leanprover/elan), the Lean version manager.
On macOS with Homebrew:

```sh
brew install elan-init
elan toolchain install "$(cat lean/lean-toolchain)"
```

The helper finds `elan` on `PATH`, or at `~/.elan/bin/elan` after a standard elan
installation. To make the pinned version your default outside this project:

```sh
elan default "$(cat lean/lean-toolchain)"
lean --version
```

No Mathlib or other external Lean packages are needed. Lake build artifacts
remain under the ignored `lean/.lake/` directory.

## Automated Lean proof checks

The Python script `scripts/proofs/proof_matrix.py` and its tests are in
[Z3Prover/z3test](https://github.com/Z3Prover/z3test/tree/master/scripts/proofs).
The CI job uses the `z3test/` checkout from its default branch for both the
Lean checks and the other Z3 tests.

To run the same checks locally, clone z3test beside this Z3 checkout:

```sh
python3 ../z3test/scripts/proofs/proof_matrix.py \
  --z3 "$PWD/build/z3" --z3-source "$PWD" \
  --lean --cells legacy-proof-object --timeout 30 \
  --lean-artifacts /tmp/lean-proof-artifacts --out /tmp/lean-proof-matrix.jsonl \
  ../z3test/regressions/proofs/lean/*.smt2
```

This requires a POSIX CMake build with the executable, shared library, and
Python bindings in `build/`. The producer uses those bindings to solve once;
the separate checking process consumes the saved native JSON and original input,
without solving again. Records identify the producer and retain input,
certificate, and checked Lean artifacts with their hashes.

### One file

To check a single input, for example the QF_LRA Farkas example, give its path alone. From the
repository root:

```sh
python3 ../z3test/scripts/proofs/proof_matrix.py \
  --z3 "$PWD/build/z3" --z3-source "$PWD" \
  --lean --cells legacy-proof-object --timeout 120 \
  --lean-artifacts /tmp/lean-art --out /tmp/lean-matrix.jsonl \
  ../z3test/regressions/proofs/lean/lra_farkas.smt2
```

It solves the input, exports Z3's proof, generates a Lean proof and checks it, in about five
seconds, and prints:

```
lra_farkas.smt2   QF_LRA   legacy-proof-object   lean-verified   0.10s
```

`lean-verified` means Lean accepted the generated proof. Each run leaves a directory
`/tmp/lean-art/proof-XXXXXXXX/` with the problem (`input.smt2`), Z3's exported proof
(`certificate.json`) and the generated proof (`checked.lean`; for this file, 135 lines whose
arithmetic lemmas `grind` proves over `Rat`). To recheck the generated proof by hand:

```sh
(cd lean && lake env lean /tmp/lean-art/proof-*/checked.lean) && echo OK
```

The z3test checkout must be from 2026-12-07 or later: older ones look for the proof tools in
`examples/python`, where they no longer are, and stop with `required Lean/CMake build file not
found`.

Every input must have status `lean-verified` for success. Unsupported inputs,
sat/unknown, missing evidence, checking errors, and timeouts cause failure.
The `releaseClang` CI job runs the tests and checks all six Boolean examples
after installing Lean. It uploads the proof files even when a check fails.

The [planned additional test inputs](../doc/lean-proof-plan.md#additional-input-files-future-plan)
include seven examples from `jreeves3/SMT-Skeleton-Check` and the larger
collections named in its CSV result files. These are future additions, not
part of the six Boolean examples currently checked automatically.