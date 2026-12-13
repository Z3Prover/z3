/-!
# The search engine (`stx::search_tree`)

`search_tree` (`src/util/stx_search_tree.h`) is the depth-first search that
nseq runs on a node: a set of facts with their dependencies. This module
models the search and proves it sound. When `solve()` returns unsat, the
dependency of the root (`m_root->conflict_dep()`, which the
`search_result::unsat` case of `theory_nseq::final_check_eh` turns into a
conflict clause) refutes the root. The model is generic in the nodes, the
dependency leaves and the cache. `Soundness.lean` instantiates it with the
nseq rules.

## The engine

`search_tree::dfs` works on one mutable node, `m_root`:

1. Limits. Past `m_max_nodes`, or when `inc()` fails, the result is unknown.
   At the raw depth `m_max_raw_dfs_depth` it is a cutoff.
2. Propagation. `search_tree::propagate_to_fixpoint` runs the propagation
   plugins to a fixed point. A plugin reports a conflict with the node's
   `set_conflict`, which also pushes the dependency onto the node's vector
   `m_conflict_deps`.
3. Cache lookup (`search_tree::cache_lookup`). A hit sets a conflict with
   the dependency of the matched entry.
4. Verdict (the cases after the lookup). Canceled gives unknown. A conflict
   gives unsat, and it is inserted into the cache if it is pure, not marked
   (below) and not a hit. Satisfied gives sat. At the depth bound the
   result is a cutoff.
5. Extension (`search_tree::extend_node`). The split plugins are offered
   the node at increasing cost, and then the completion plugins
   (`search_tree::m_completion_plugins`). The first that commits applies
   its first branch and returns an iterator for the others. A plugin may
   report a conflict instead (the `is_conflict()` checks of
   `extend_node`), which is inserted if it is pure and not marked (the
   conflict case of the `!has_children` branch of `dfs`). Without a split
   the result is sat or unknown (the other cases there).
6. Children (the `have_branch` loop of `dfs`). Each branch is explored at
   depth `depth` if its edge is a progress edge and at `depth + 1`
   otherwise, and then popped. A sat child ends the loop. A cutoff or
   unknown child sets a flag, and so does an iterator that gave up.
7. Aggregation (after the loop). Canceled gives unknown. Otherwise the
   cutoff flag gives a cutoff, then the unknown flag gives unknown, and
   else the node is unsat. Its dependency is then the join of the whole
   vector `m_conflict_deps` (`joined`), and the node is inserted if it is
   pure.

Insertion is guarded (`Guard.lean` models the guards). A verdict is pure
(`pure_out`, which `dfs` reports to its caller) if the node is eligible
(`search_tree::cache_eligible`) and its own steps (propagation, splitting
and resuming the split) counted no hidden entailment (`own_hidden`). A
split conflict also needs the node to have been eligible when the conflict
was raised (`search_tree::dfs_frame::m_split_conflict_eligible`), and an
aggregate needs every unsat child to be pure (`all_children_pure`). A
plugin marks the node (`search_tree::node::mark_uncacheable`) when its
conflict rests on a fact that the node does not store. The mark leaves the
verdict pure.

`search_tree::solve` clears the cache and the vector, then calls `dfs(0)`
with growing depth bounds while the result is a cutoff (its `depth_bound`
loop). The root's propagation is not scoped, so each round starts from the
node that the previous round propagated to. The first bound is at least 1
(`m_min_search_depth` starts at 1, and `search_tree::set_min_search_depth`
clamps it to at least 1) and the raw bound `m_max_raw_dfs_depth` is 3000,
so a round that ends in a cutoff has propagated the root without a
conflict and split it.

`theory_nseq` calls `solve` once in a final check (`final_check_eh`), and
possibly again after checks of conversions and fixed lengths
(`theory_nseq::check_stoi_coherence`, `theory_nseq::check_fixed_lengths`)
that can change the root. If the result is still unknown,
`theory_nseq::search_equal_lengths` enables the completion plugin
`seq::ncontains_equal_split` and calls `solve` once more, with a node
budget. The theorem is about one call, from the root it starts at.

## The model

The outcome of a plugin call depends on more than the node: on the models
of the arithmetic solver, on the resource limit, and on the counters of
hidden entailments and the marks that decide whether a conflict is cached.
One node can have different outcomes within one run, so the model is
relational. An `Engine` has four relations: `Propagate`, `Lookup`,
`Insert` and `Extend`. For a given run, each relation holds of the inputs
and outputs that occurred in it, and the run is a derivation of `Solve`.
That derivation is built from `Dfs` (one call of `dfs`) and `Children`
(its loop over the branches).

* `St` is the state that outlives a call: the cache, and `acc`, the leaves
  of `m_conflict_deps`. `Out` adds the result, the dependency `dep` that the
  call reports, and `core`, the leaves its refutation needs.
* `Insert` may leave the cache unchanged. This covers the unsat verdicts
  that are not cached: impure and marked ones (see the engine), and all of
  them while proofs are tracked (`search_tree::cache_insert`).
* `Lookup` reads the set of entries. `search_tree::try_rewatch` moves only
  watches, so it leaves the set unchanged.
* `Extend` gives the branches that the loop explored, in order, and a flag
  `gaveUp`. The flag is clear only if the loop exhausted the iterator. It
  is set when the iterator gave up (the `gave_up()` check of the loop), and
  it may be set when a sat child (the `break` of the loop) or the limit
  (the `inc()` check of `search_tree::advance_iter`) ended the loop, since
  the verdict is then sat or unknown anyway.
* `limit`, `splitLimit` and `Solve.limit` are the exits on the node budget
  and the resource limit, and `raw` is the raw depth bound. A cancellation
  can arrive between a conflict and the check of the limit, so `limit` lets
  `acc` grow (`extra`).
* `Solve.next` starts the next round from the propagated root.

Two properties of the plugins are assumed rather than modelled: a plugin
raises at most one conflict per call, and the iterators raise none. Every
nseq plugin satisfies both.

## The theorem

A `Contract` states what each relation must guarantee. Propagation takes
rule steps (`R.Step`), and a conflict in it refutes the node it started
from. A hit is refuted when the cache is valid (`CacheOK`), and insertion
keeps the cache valid. A split conflict is refuted, and a split that did
not give up is a rule split (`R.Split`). Under the contract, `Dfs.post` (by
mutual induction with `Children.post`) shows three things about every call:
it keeps the cache valid, it only grows `acc`, and on unsat it refutes its
node with `core ⊆ dep ⊆ acc`. `Solve.unsat` lifts this to the rounds of
`solve`, and `Solve.refutes` turns it into `¬Inv root` for every invariant
`Inv` that the rules preserve (`Sound`).

A conflict need not refute the node that propagation reached: a plugin may
consume a fact before it reports the conflict that the fact gives (K4 in
`Soundness.lean`). In nseq, `eq_facet::simplify_equation` does, and since
#12087 it marks the node, so that `dfs` does not insert it. The contract
does not rely on the marks: it asks insertion to keep the cache valid
whatever node it is given, rather than only for refuted nodes. An instance
discharges it from the run (`NContract.insert` in `Soundness.lean`), or
from the guards (`Guard.lean`).

## Observations

* The comment in the node's `set_conflict` says that an aggregate conflict
  adds nothing to `m_conflict_deps`, but the aggregation in
  `search_tree::dfs` calls it with `joined`, which it pushes. This adds no
  leaves, so the model leaves `acc` as it is.
* The dependency of an aggregate is the join of the whole vector, which may
  hold leaves of earlier rounds and of siblings in other subtrees. The proof
  shows that the cores of the failed children suffice (`core ⊆ dep`).
  Joining only those would give smaller dependencies and conflict clauses,
  and it would avoid a pass over the whole vector at every aggregate.
-/

namespace Z3SeqProofs.NSeq
namespace Search

variable {N Λ C : Type}

/-! ## Rules and refutations -/

/-- The proof rules over nodes `N` whose conflicts carry dependency leaves
`Λ`: a step to a node, a split into branches, and a conflict. -/
structure Rules (N Λ : Type) where
  Step : N → N → Prop
  Split : N → List N → Prop
  Conflict : N → List Λ → Prop

/-- Zero or more rule steps. -/
inductive Steps (R : Rules N Λ) : N → N → Prop where
  | refl (n : N) : Steps R n n
  | tail {a b c : N} : Steps R a b → R.Step b c → Steps R a c

/-- A refutation of a node whose conflicts depend only on leaves in `D`. -/
inductive Refuted (R : Rules N Λ) (D : List Λ) : N → Prop where
  | conflict {n : N} {c : List Λ} : R.Conflict n c → c ⊆ D → Refuted R D n
  | step {n n' : N} : R.Step n n' → Refuted R D n' → Refuted R D n
  | split {n : N} {cs : List N} :
      R.Split n cs → (∀ c ∈ cs, Refuted R D c) → Refuted R D n

theorem Refuted.mono {R : Rules N Λ} {D D' : List Λ} (hD : D ⊆ D') {n : N}
    (h : Refuted R D n) : Refuted R D' n := by
  induction h with
  | conflict hc hcD => exact .conflict hc (List.Subset.trans hcD hD)
  | step hs _ ih => exact .step hs ih
  | split hs _ ih => exact .split hs ih

/-- A refutation of the end of a run of steps refutes its start. -/
theorem Refuted.steps {R : Rules N Λ} {D : List Λ} {a b : N} (h : Steps R a b) :
    Refuted R D b → Refuted R D a := by
  induction h with
  | refl => exact id
  | tail _ hs ih => exact fun hr => ih (.step hs hr)

/-- The rules preserve `Inv` for the leaves `D`: a step keeps it, a split
keeps it in some branch, and a conflict whose leaves are in `D` excludes it. -/
structure Sound (R : Rules N Λ) (D : List Λ) (Inv : N → Prop) : Prop where
  step : ∀ {n n' : N}, R.Step n n' → Inv n → Inv n'
  split : ∀ {n : N} {cs : List N}, R.Split n cs → Inv n → ∃ c ∈ cs, Inv c
  conflict : ∀ {n : N} {c : List Λ}, R.Conflict n c → c ⊆ D → Inv n → False

/-- A refuted node violates every invariant that the rules preserve. -/
theorem Refuted.sound {R : Rules N Λ} {D : List Λ} {Inv : N → Prop}
    (hS : Sound R D Inv) {n : N} (h : Refuted R D n) : ¬Inv n := by
  induction h with
  | conflict hc hcD => exact hS.conflict hc hcD
  | step hs _ ih => exact fun hi => ih (hS.step hs hi)
  | split hs _ ih =>
      intro hi
      obtain ⟨c, hc, hic⟩ := hS.split hs hi
      exact ih c hc hic

/-! ## The engine -/

/-- The result of a call (`search_result`). -/
inductive Res where
  | sat
  | unsat
  | unknown
  | cutoff
  deriving DecidableEq, Repr

/-- The outcome of `propagate_to_fixpoint`: the node it reached, with a
conflict and its dependency, satisfied, or neither. -/
inductive PropOut (N Λ : Type) where
  | conflict (n : N) (c : List Λ)
  | satisfied (n : N)
  | proceed (n : N)

/-- The outcome of `extend_node`: a split conflict; no split, satisfied or
not; or the branches produced, each with its progress flag, and whether the
loop over them stopped early. -/
inductive ExtOut (N Λ : Type) where
  | conflict (c : List Λ)
  | none (sat : Bool)
  | split (cs : List (N × Bool)) (gaveUp : Bool)

/-- The plugins and the cache, as relations: see the module doc. -/
structure Engine (N Λ C : Type) where
  Propagate : N → PropOut N Λ → Prop
  Lookup : C → N → Option (List Λ) → Prop
  Insert : C → N → List Λ → C → Prop
  Extend : N → ExtOut N Λ → Prop

/-- The state that outlives a call: the cache, and the leaves of
`m_conflict_deps`. -/
structure St (Λ C : Type) where
  cache : C
  acc : List Λ

/-- The outcome of a call: its result, the state after it, the dependency
it reports, and the leaves its refutation needs. -/
structure Out (Λ C : Type) where
  res : Res
  st : St Λ C
  dep : List Λ
  core : List Λ

/-- An outcome without a dependency. -/
def Out.stop (r : Res) (st : St Λ C) : Out Λ C := ⟨r, st, [], []⟩

/-- The loop over the children: the state, the flags (`saw_depth_cutoff`
and `saw_unknown` of `search_tree::dfs`, and its sat break), and the cores
of the unsat children. -/
structure Agg (Λ C : Type) where
  st : St Λ C
  sat : Bool
  cut : Bool
  unk : Bool
  core : List Λ

/-- Before the first child. -/
def Agg.init (st : St Λ C) : Agg Λ C := ⟨st, false, false, false, []⟩

/-- Record the outcome of a child (the tests of its result `cr` in the loop
of `search_tree::dfs`). -/
def Agg.add (a : Agg Λ C) (o : Out Λ C) : Agg Λ C where
  st := o.st
  sat := a.sat || decide (o.res = .sat)
  cut := a.cut || decide (o.res = .cutoff)
  unk := a.unk || decide (o.res = .unknown)
  core := if o.res = .unsat then a.core ++ o.core else a.core

/-- The verdict after the loop of `search_tree::dfs`. `g` says that the
loop stopped early. -/
def Agg.verdict (a : Agg Λ C) (g : Bool) : Res :=
  if a.sat then .sat else if a.cut then .cutoff else if a.unk || g then .unknown else .unsat

/-- The depth of a child: the same for a progress edge, one more otherwise
(`search_tree::edge::is_progress` in the recursive call of `dfs`). -/
def childDepth (d : Nat) (p : Bool) : Nat := if p then d else d + 1

theorem Agg.verdict_eq_unsat {a : Agg Λ C} {g : Bool} :
    a.verdict g = .unsat ↔ a.sat = false ∧ a.cut = false ∧ a.unk = false ∧ g = false := by
  obtain ⟨_, s, c, u, _⟩ := a
  cases s <;> cases c <;> cases u <;> cases g <;> simp [Agg.verdict]

/-- A loop that stopped early is never unsat; this is the fix of F7
(#12026). -/
theorem Agg.verdict_gaveUp (a : Agg Λ C) : a.verdict true ≠ .unsat := fun h =>
  absurd (Agg.verdict_eq_unsat.mp h).2.2.2 (by decide)

theorem Agg.add_core_of_eq {a : Agg Λ C} {o : Out Λ C} (h : o.res = .unsat) :
    (a.add o).core = a.core ++ o.core := by
  simp [Agg.add, h]

theorem Agg.add_core_of_ne {a : Agg Λ C} {o : Out Λ C} (h : o.res ≠ .unsat) :
    (a.add o).core = a.core := by
  simp [Agg.add, h]

theorem Agg.core_sub_add (a : Agg Λ C) (o : Out Λ C) : a.core ⊆ (a.add o).core := by
  by_cases h : o.res = .unsat
  · rw [Agg.add_core_of_eq h]
    exact List.subset_append_left _ _
  · rw [Agg.add_core_of_ne h]
    exact List.Subset.refl _

theorem Agg.add_cut {a : Agg Λ C} {o : Out Λ C} (h : a.cut = true) :
    (a.add o).cut = true := by
  simp [Agg.add, h]

theorem Agg.add_unk {a : Agg Λ C} {o : Out Λ C} (h : a.unk = true) :
    (a.add o).unk = true := by
  simp [Agg.add, h]

theorem Agg.add_sat {a : Agg Λ C} {o : Out Λ C} (h : o.res = .sat) :
    (a.add o).sat = true := by
  simp [Agg.add, h]

/-- A child that is not sat sets a flag, or it is unsat and its core joins
the aggregate's. -/
theorem Agg.add_cases {a : Agg Λ C} {o : Out Λ C} (h : o.res ≠ .sat) :
    (a.add o).cut = true ∨ (a.add o).unk = true ∨
      (o.res = .unsat ∧ o.core ⊆ (a.add o).core) := by
  cases hr : o.res with
  | sat => exact absurd hr h
  | unsat =>
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [Agg.add_core_of_eq hr]
      exact List.subset_append_right _ _
  | unknown => exact Or.inr (Or.inl (by simp [Agg.add, hr]))
  | cutoff => exact Or.inl (by simp [Agg.add, hr])

theorem Agg.add_core_sub_acc {a : Agg Λ C} {o : Out Λ C} (ha : a.core ⊆ a.st.acc)
    (hacc : a.st.acc ⊆ o.st.acc) (ho : o.res = .unsat → o.core ⊆ o.st.acc) :
    (a.add o).core ⊆ (a.add o).st.acc := by
  by_cases h : o.res = .unsat
  · rw [Agg.add_core_of_eq h]
    exact List.append_subset.mpr ⟨List.Subset.trans ha hacc, ho h⟩
  · rw [Agg.add_core_of_ne h]
    exact List.Subset.trans ha hacc

/-! ## Runs -/

mutual

/-- One call of `dfs` at depth `d`, with depth bound `b`, from the state
`st` on the node `n`. -/
inductive Dfs (E : Engine N Λ C) (b : Nat) : Nat → St Λ C → N → Out Λ C → Prop where
  /-- The node budget or the resource limit (the checks on entry to
  `search_tree::dfs`, and its `is_canceled()` cases after the lookup and
  after `extend_node`). A conflict may have been recorded before the limit
  was noticed. -/
  | limit {d : Nat} {st : St Λ C} {n : N} (extra : List Λ) :
      Dfs E b d st n (.stop .unknown ⟨st.cache, st.acc ++ extra⟩)
  /-- The raw depth bound (`search_tree::m_max_raw_dfs_depth`). -/
  | raw {d : Nat} {st : St Λ C} {n : N} : Dfs E b d st n (.stop .cutoff st)
  /-- A conflict in propagation (the `simplify_result::conflict` branch of
  `search_tree::dfs`). -/
  | conflict {d : Nat} {st : St Λ C} {n n' : N} {c : List Λ} {K : C} :
      E.Propagate n (.conflict n' c) → E.Insert st.cache n' c K →
      Dfs E b d st n ⟨.unsat, ⟨K, st.acc ++ c⟩, c, c⟩
  /-- Propagation satisfied the node (the `simplify_result::satisfied`
  branch of `search_tree::dfs`). -/
  | satisfied {d : Nat} {st : St Λ C} {n n' : N} :
      E.Propagate n (.satisfied n') → Dfs E b d st n (.stop .sat st)
  /-- A cache hit (`search_tree::cache_lookup`). It is not inserted again. -/
  | hit {d : Nat} {st : St Λ C} {n n' : N} {h : List Λ} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' (some h) →
      Dfs E b d st n ⟨.unsat, ⟨st.cache, st.acc ++ h⟩, h, h⟩
  /-- The depth bound (the check of `search_tree::m_depth_bound` in `dfs`). -/
  | cutoff {d : Nat} {st : St Λ C} {n n' : N} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → b ≤ d →
      Dfs E b d st n (.stop .cutoff st)
  /-- A split conflict (the conflict case of the `!has_children` branch of
  `search_tree::dfs`). -/
  | extConflict {d : Nat} {st : St Λ C} {n n' : N} {c : List Λ} {K : C} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.conflict c) → E.Insert st.cache n' c K →
      Dfs E b d st n ⟨.unsat, ⟨K, st.acc ++ c⟩, c, c⟩
  /-- No split (the satisfied and unknown cases of the `!has_children`
  branch of `search_tree::dfs`). -/
  | extNone {d : Nat} {st : St Λ C} {n n' : N} {s : Bool} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.none s) → Dfs E b d st n (.stop (if s then .sat else .unknown) st)
  /-- The children were explored, and the node is not unsat (the
  `have_branch` loop of `search_tree::dfs` and its verdict). -/
  | split {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)} {g : Bool}
      {a : Agg Λ C} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g) → Children E b d cs (.init st) a → a.verdict g ≠ .unsat →
      Dfs E b d st n (.stop (a.verdict g) a.st)
  /-- Every child failed (the unsat case after the loop of
  `search_tree::dfs`). The dependency is the join of the whole vector. -/
  | splitUnsat {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)} {g : Bool}
      {a : Agg Λ C} {K : C} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g) → Children E b d cs (.init st) a → a.verdict g = .unsat →
      E.Insert a.st.cache n' a.st.acc K →
      Dfs E b d st n ⟨.unsat, ⟨K, a.st.acc⟩, a.st.acc, a.core⟩
  /-- The children were explored, and the limit was reached (the
  `is_canceled()` test after the loop of `search_tree::dfs`). -/
  | splitLimit {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)} {g : Bool}
      {a : Agg Λ C} :
      E.Propagate n (.proceed n') → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g) → Children E b d cs (.init st) a →
      Dfs E b d st n (.stop .unknown a.st)

/-- The loop over the children of a node at depth `d` (the `have_branch`
loop of `search_tree::dfs`), from the aggregate `a` to `a'`. A sat child
ends it. -/
inductive Children (E : Engine N Λ C) (b : Nat) :
    Nat → List (N × Bool) → Agg Λ C → Agg Λ C → Prop where
  | nil {d : Nat} {a : Agg Λ C} : Children E b d [] a a
  | sat {d : Nat} {c : N} {p : Bool} {cs : List (N × Bool)} {a : Agg Λ C} {o : Out Λ C} :
      Dfs E b (childDepth d p) a.st c o → o.res = .sat →
      Children E b d ((c, p) :: cs) a (a.add o)
  | next {d : Nat} {c : N} {p : Bool} {cs : List (N × Bool)} {a a' : Agg Λ C}
      {o : Out Λ C} :
      Dfs E b (childDepth d p) a.st c o → o.res ≠ .sat →
      Children E b d cs (a.add o) a' → Children E b d ((c, p) :: cs) a a'

end

/-- The rounds of `search_tree::solve` for the depth bounds `bs`, from the
state `st` on the root `n`. -/
inductive Solve (E : Engine N Λ C) : List Nat → St Λ C → N → Out Λ C → Prop where
  /-- The bounds are exhausted. -/
  | stop {st : St Λ C} {n : N} : Solve E [] st n (.stop .cutoff st)
  /-- The resource limit (the `inc()` check in the loop of `solve`). -/
  | limit {bs : List Nat} {st : St Λ C} {n : N} : Solve E bs st n (.stop .unknown st)
  /-- A round that ends the loop. -/
  | done {b : Nat} {bs : List Nat} {st : St Λ C} {n : N} {o : Out Λ C} :
      Dfs E b 0 st n o → o.res ≠ .cutoff → Solve E (b :: bs) st n o
  /-- A round that ends in a cutoff. The next round starts from the root as
  the propagation of this round left it. -/
  | next {b : Nat} {bs : List Nat} {st : St Λ C} {n n' : N} {o o' : Out Λ C} :
      Dfs E b 0 st n o → o.res = .cutoff → E.Propagate n (.proceed n') →
      Solve E bs o.st n' o' → Solve E (b :: bs) st n o'

/-! ## The contract -/

/-- What the plugins and the cache must guarantee. `CacheOK` says that a
cache is valid: each of its hits refutes the node it is found at. -/
structure Contract (R : Rules N Λ) (E : Engine N Λ C) (CacheOK : C → Prop) : Prop where
  /-- A conflict in propagation refutes the node that propagation started
  from. It need not refute the node it reached, since a plugin may consume
  a fact before it reports the conflict that the fact gives. -/
  prop_conflict : ∀ {n n' : N} {c : List Λ}, E.Propagate n (.conflict n' c) → Refuted R c n
  /-- Propagation takes rule steps. -/
  prop_proceed : ∀ {n n' : N}, E.Propagate n (.proceed n') → Steps R n n'
  /-- A hit in a valid cache refutes the node. -/
  hit : ∀ {K : C} {n : N} {h : List Λ}, CacheOK K → E.Lookup K n (some h) → Refuted R h n
  /-- Insertion keeps the cache valid, whatever node it is given. -/
  insert : ∀ {K K' : C} {n : N} {d : List Λ}, CacheOK K → E.Insert K n d K' → CacheOK K'
  /-- A split conflict refutes the node. -/
  ext_conflict : ∀ {n : N} {c : List Λ}, E.Extend n (.conflict c) → Refuted R c n
  /-- The branches of a loop that ran to the end form a rule split. -/
  ext_split : ∀ {n : N} {cs : List (N × Bool)},
    E.Extend n (.split cs false) → R.Split n (cs.map Prod.fst)

/-- What a call guarantees: the cache stays valid, `acc` only grows, and an
unsat call refutes its node with leaves `core ⊆ dep ⊆ acc`. -/
structure Post (R : Rules N Λ) (CacheOK : C → Prop) (st : St Λ C) (n : N) (o : Out Λ C) :
    Prop where
  cache : CacheOK o.st.cache
  acc : st.acc ⊆ o.st.acc
  unsat : o.res = .unsat → Refuted R o.core n ∧ o.core ⊆ o.dep ∧ o.dep ⊆ o.st.acc

/-- What the loop over the children guarantees, from `a` to `a'`: the cache
stays valid, `acc` and the core only grow, a flag stays set, and if no flag
is set at the end, the core refutes every child. -/
structure LoopPost (R : Rules N Λ) (CacheOK : C → Prop) (cs : List (N × Bool))
    (a a' : Agg Λ C) : Prop where
  cache : CacheOK a'.st.cache
  acc : a.st.acc ⊆ a'.st.acc
  core : a'.core ⊆ a'.st.acc
  coreMono : a.core ⊆ a'.core
  cut : a.cut = true → a'.cut = true
  unk : a.unk = true → a'.unk = true
  refuted : a'.sat = false → a'.cut = false → a'.unk = false →
    ∀ c ∈ cs, Refuted R a'.core c.1

@[simp] theorem Out.stop_res (r : Res) (st : St Λ C) : (Out.stop r st).res = r := rfl

theorem Post.stop {R : Rules N Λ} {CacheOK : C → Prop} {st st' : St Λ C} {n : N} {r : Res}
    (hr : r ≠ .unsat) (hK : CacheOK st'.cache) (hacc : st.acc ⊆ st'.acc) :
    Post R CacheOK st n (.stop r st') :=
  ⟨hK, hacc, fun h => absurd h hr⟩

theorem Res.ite_ne_unsat (s : Bool) : (if s then Res.sat else Res.unknown) ≠ .unsat := by
  cases s <;> decide

/-- A loop that ran to the end with no flag set refutes the node: its
branches form a rule split, and the core refutes each of them. -/
theorem LoopPost.refutes {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {n : N} {cs : List (N × Bool)} {g : Bool} {a a' : Agg Λ C}
    (lp : LoopPost R CacheOK cs a a') (he : E.Extend n (.split cs g))
    (hv : a'.verdict g = .unsat) : Refuted R a'.core n := by
  obtain ⟨hs, hc, hu, rfl⟩ := Agg.verdict_eq_unsat.mp hv
  refine .split (hC.ext_split he) fun c hmem => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  exact lp.refuted hs hc hu x hx

/-! ## Soundness of a call -/

mutual

/-- Every call keeps the cache valid and only grows `acc`, and an unsat
call refutes its node with leaves `core ⊆ dep ⊆ acc`. -/
theorem Dfs.post {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {b : Nat} :
    {d : Nat} → {st : St Λ C} → {n : N} → {o : Out Λ C} →
    Dfs E b d st n o → CacheOK st.cache → Post R CacheOK st n o
  | _, _, _, _, .limit _, hK => Post.stop (by decide) hK (List.subset_append_left _ _)
  | _, _, _, _, .raw, hK => Post.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, .conflict hp hi, hK =>
      ⟨hC.insert hK hi, List.subset_append_left _ _,
        fun _ => ⟨hC.prop_conflict hp, List.Subset.refl _, List.subset_append_right _ _⟩⟩
  | _, _, _, _, .satisfied _, hK => Post.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, .hit hp hl, hK =>
      ⟨hK, List.subset_append_left _ _,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (hC.hit hK hl), List.Subset.refl _,
          List.subset_append_right _ _⟩⟩
  | _, _, _, _, .cutoff _ _ _, hK => Post.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, .extConflict hp _ _ he hi, hK =>
      ⟨hC.insert hK hi, List.subset_append_left _ _,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (hC.ext_conflict he), List.Subset.refl _,
          List.subset_append_right _ _⟩⟩
  | _, _, _, _, .extNone _ _ _ _, hK =>
      Post.stop (Res.ite_ne_unsat _) hK (List.Subset.refl _)
  | _, _, _, _, .split _ _ _ _ hch hv, hK =>
      have lp := Children.post hC hch hK (List.nil_subset _)
      Post.stop hv lp.cache lp.acc
  | _, _, _, _, .splitUnsat hp _ _ he hch hv hi, hK =>
      have lp := Children.post hC hch hK (List.nil_subset _)
      ⟨hC.insert lp.cache hi, lp.acc,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (LoopPost.refutes hC lp he hv), lp.core,
          List.Subset.refl _⟩⟩
  | _, _, _, _, .splitLimit _ _ _ _ hch, hK =>
      have lp := Children.post hC hch hK (List.nil_subset _)
      Post.stop (by decide) lp.cache lp.acc

/-- The loop over the children keeps the invariants of `LoopPost`. -/
theorem Children.post {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {b : Nat} :
    {d : Nat} → {cs : List (N × Bool)} → {a a' : Agg Λ C} →
    Children E b d cs a a' → CacheOK a.st.cache → a.core ⊆ a.st.acc →
      LoopPost R CacheOK cs a a'
  | _, _, _, _, .nil, hK, hcore =>
      ⟨hK, List.Subset.refl _, hcore, List.Subset.refl _, id, id, fun _ _ _ _ hc => nomatch hc⟩
  | _, _, _, _, .sat hd hs, hK, hcore =>
      have po := Dfs.post hC hd hK
      ⟨po.cache, po.acc,
        Agg.add_core_sub_acc hcore po.acc fun h => List.Subset.trans (po.unsat h).2.1 (po.unsat h).2.2,
        Agg.core_sub_add _ _, Agg.add_cut, Agg.add_unk,
        fun h => nomatch h.symm.trans (Agg.add_sat hs)⟩
  | _, _, _, _, .next hd hs htl, hK, hcore =>
      have po := Dfs.post hC hd hK
      have lp := Children.post hC htl po.cache
        (Agg.add_core_sub_acc hcore po.acc fun h =>
          List.Subset.trans (po.unsat h).2.1 (po.unsat h).2.2)
      ⟨lp.cache, List.Subset.trans po.acc lp.acc, lp.core,
        List.Subset.trans (Agg.core_sub_add _ _) lp.coreMono,
        fun h => lp.cut (Agg.add_cut h), fun h => lp.unk (Agg.add_unk h),
        fun h1 h2 h3 c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · rcases Agg.add_cases hs with hcut | hunk | ⟨hu, hsub⟩
            · exact nomatch h2.symm.trans (lp.cut hcut)
            · exact nomatch h3.symm.trans (lp.unk hunk)
            · exact (po.unsat hu).1.mono (List.Subset.trans hsub lp.coreMono)
          · exact lp.refuted h1 h2 h3 c hc⟩

end

/-! ## Soundness of `solve` -/

/-- The rounds of `solve` keep the cache valid, and an unsat round refutes
the root of the call with leaves `core ⊆ dep`. -/
theorem Solve.post {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {bs : List Nat} {st : St Λ C} {n : N} {o : Out Λ C}
    (h : Solve E bs st n o) (hK : CacheOK st.cache) :
    CacheOK o.st.cache ∧ (o.res = .unsat → Refuted R o.core n ∧ o.core ⊆ o.dep) := by
  induction h with
  | stop => exact ⟨hK, fun h => by simp at h⟩
  | limit => exact ⟨hK, fun h => by simp at h⟩
  | done hd _ =>
      have po := Dfs.post hC hd hK
      exact ⟨po.cache, fun hu => ⟨(po.unsat hu).1, (po.unsat hu).2.1⟩⟩
  | next hd _ hp _ ih =>
      have po := Dfs.post hC hd hK
      obtain ⟨hK', hu⟩ := ih po.cache
      exact ⟨hK', fun h => ⟨Refuted.steps (hC.prop_proceed hp) (hu h).1, (hu h).2⟩⟩

/-- **Soundness.** When `solve` reports unsat, its dependency refutes the
root of the call. -/
theorem Solve.unsat {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {bs : List Nat} {st : St Λ C} {n : N} {o : Out Λ C}
    (h : Solve E bs st n o) (hK : CacheOK st.cache) (hu : o.res = .unsat) :
    Refuted R o.dep n :=
  have hp := (Solve.post hC h hK).2 hu
  hp.1.mono hp.2

/-- When `solve` reports unsat, the root violates every invariant that the
rules preserve for a set of leaves containing the dependency. -/
theorem Solve.refutes {R : Rules N Λ} {E : Engine N Λ C} {CacheOK : C → Prop}
    (hC : Contract R E CacheOK) {bs : List Nat} {st : St Λ C} {n : N} {o : Out Λ C}
    (h : Solve E bs st n o) (hK : CacheOK st.cache) (hu : o.res = .unsat)
    {D : List Λ} {Inv : N → Prop} (hS : Sound R D Inv) (hD : o.dep ⊆ D) : ¬Inv n :=
  ((Solve.unsat hC h hK hu).mono hD).sound hS

/-! ## An example

The contract and the premises of `Solve.unsat` can be met: node 0 splits
into 1 and 2, whose propagation conflicts on the leaves 10 and 20, and the
run of `solve` reports the join of both. -/

namespace Example

/-- Node 0 splits into 1 and 2, which conflict on the leaves 10 and 20. -/
def R : Rules Nat Nat where
  Step := fun _ _ => False
  Split := fun n cs => n = 0 ∧ cs = [1, 2]
  Conflict := fun n c => (n = 1 ∧ c = [10]) ∨ (n = 2 ∧ c = [20])

/-- An engine that splits 0, propagates 1 and 2 to their conflicts, and
caches nothing. -/
def E : Engine Nat Nat Unit where
  Propagate := fun n o =>
    (n = 0 ∧ o = .proceed 0) ∨ (n = 1 ∧ o = .conflict 1 [10]) ∨ (n = 2 ∧ o = .conflict 2 [20])
  Lookup := fun _ _ r => r = none
  Insert := fun K _ _ K' => K' = K
  Extend := fun n o => n = 0 ∧ o = .split [(1, false), (2, false)] false

theorem contract : Contract R E (fun _ => True) where
  prop_conflict := by
    rintro n n' c (⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h
    · exact .conflict (Or.inl ⟨rfl, rfl⟩) (List.Subset.refl _)
    · exact .conflict (Or.inr ⟨rfl, rfl⟩) (List.Subset.refl _)
  prop_proceed := by
    rintro n n' (⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h
    exact .refl _
  hit := by
    rintro _ _ _ _ h
    cases h
  insert := fun _ _ => trivial
  ext_conflict := by
    rintro _ _ ⟨_, h⟩
    cases h
  ext_split := by
    rintro _ _ ⟨rfl, h⟩
    cases h
    exact ⟨rfl, rfl⟩

/-- The run of `solve` with the single depth bound 1. -/
theorem run : ∃ o, Solve E [1] ⟨(), []⟩ 0 o ∧ o.res = .unsat ∧ o.dep = [10, 20] :=
  ⟨_, .done (.splitUnsat (Or.inl ⟨rfl, rfl⟩) rfl (by decide) ⟨rfl, rfl⟩
      (.next (.conflict (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl) (by decide)
        (.next (.conflict (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl) (by decide) .nil))
      (by decide) rfl) (by decide), rfl, rfl⟩

/-- `solve` refutes the root with the leaves of both conflicts. -/
theorem refuted : Refuted R [10, 20] 0 := by
  obtain ⟨o, h, hu, hd⟩ := run
  exact hd ▸ Solve.unsat contract h trivial hu

end Example

end Search
end Z3SeqProofs.NSeq
