import Z3SeqProofs.NSeq.Search
import Z3SeqProofs.NSeq.DeqRules

/-!
# Soundness of the nseq search

`Search.lean` proves the search engine sound for any rules that preserve an
invariant. This module instantiates it with the nodes, the rules and the
cache of nseq, and proves the conflict clause of an unsat `solve` valid.
`SoundnessRules.lean` gives the rules with which an instance discharges
its obligations.

## Nodes and rules

A `Node` is what the rules read of a search node: its facts, with their
dependencies, and the substitution log of its eq facet (`m_subst`, pushed
by `eq_facet::apply_subst`). A valuation is `Good` for the leaves `D` if it
meets the skolem definitions and the literals of `D`.
`rules ks sem Inv` are the semantic rules of an invariant `Inv V D`: a step
keeps it at every good valuation, a split keeps it in some branch, and a
conflict whose leaves lie in `D` excludes it. The rule lemmas of the other
modules prove such steps, splits and conflicts for the node invariant
`NodeInv` of `EqRules.lean`, here `FullInv`. Nothing is lost by reading
the rules semantically: for an invariant that weakens as `D` shrinks, a
refutation with leaves `D` exists iff no good valuation of `D` satisfies
the invariant (`refuted_iff`).

## The cache

`search_tree::cache_insert` (`stx_search_tree.h`) stores an `Entry`
(`search_tree::unsat_core_entry`). Its literals are the constraints of the
facets that contribute to the signature (`search_tree::compute_constraints`),
keeping those whose dependency lies in the conflict dependency
(`search_tree::filter_by_conflict_dep`), and its dependency is the conflict
dependency. `vis` says which constraints contribute, so the entry `Covers`
the node it is taken at: it lists every visible fact of the node whose
dependency lies in its own. The constraint store compares literals by
content: equations and disequations up to the orientation of their sides
(`Cstr.Same`; `eq_facet::equation::equals` and
`deq_facet::disequation::equals`), and memberships exactly
(`str_mem::equals`). `search_tree::cache_lookup` hits when a node holds
every literal of an entry, and the dependency of the hit joins the entry's
with those of the matching facts (`search_tree::core_dependency`): `Hit`.
An entry is `Valid` if no valuation that meets the skolem definitions and
its dependency satisfies all its literals, and a cache is valid
(`CacheOK`) if all its entries are. A hit in a valid cache is a conflict
of every invariant under which the visible facts hold (`hit_conflict`).

## The theorem

`NContract` is what the engine must guarantee, in terms of nseq. As in
`Search.Contract`, propagation takes steps of `FullInv`, and a conflict in
it refutes the node it started from; a split conflict refutes the node,
and the branches of a loop that ran to the end form a split. A lookup
returns a `Hit`. Every entry that an insertion adds covers the node it is
taken at, and is refuted relative to the log of that node (below).
`NContract.contract` turns it into the contract of `Search`.

`solve_valid` is the end-to-end theorem. `solve` starts with an empty cache
(`search_tree::solve` clears `m_unsat_cores`). Suppose that the facts and
the log entries of the root are entailed by their own dependencies
(`RootOK`), that the skolem table is well-ordered, and that the literals of
the dependency read no skolem. If `solve` reports unsat, no valuation
satisfies its dependency, so the conflict clause that the
`search_result::unsat` case of `theory_nseq::final_check_eh` builds from it
(`theory_nseq::report_conflict`) is valid.

## Relative purity

A refutation under `FullInv` does not make its entry valid, because the
entry does not record the log. The log entry of a branch of
`word_eq_split` carries the dependency of the split equation, with no
literal for the decision (every branch of `word_eq_split::split` inherits
`eq_dep`; `broadcast_subst` pushes the entry of the first branch of the
two-variable and of the variable-block case, `word_eq_split::iterator::next`
those of the other branches). It holds inside its subtree but is not
entailed by its dependency, and neither are the entries that propagation
in the subtree pushes from the facts of the branch, such as those of
`seq-eq-solve`. The search reads the log: `eq_facet::simplify_equation`
eliminates the new equations of `reduce_eq` through it
(`eq_facet::eliminate`, called on both sides of each new equation). `K3`
is a node that such a read refutes. Its entry is not valid, and it hits a
node that is not refuted (`K3.naive_unsound`).

So the obligation of an insertion is relative. The node an entry is taken
at must be refuted under `RelInv T vis base`, where `base` is the node's
own log. `RelInv` says that the visible facts hold, and that the log is
`base` extended by entries that hold; the entries of `base` are not
trusted. Such a refutation makes the entry valid (`valid_of_rel`), and it
is one under `FullInv` too (`refuted_full_of_rel` in
`SoundnessRules.lean`). It excludes four uses of state that the entry does
not record:

* K1, invisible facts. The solver facet does not contribute to the
  signature. An entailment it reports (`solver_facet::implies`) is counted
  as a hidden entailment (#12027). An arithmetic conflict leaves the facet
  unsatisfied, and then the node is not eligible
  (`search_tree::cache_eligible`). Either makes the node and its ancestors
  impure (`pure_out` in the three unsat branches of `search_tree::dfs`),
  and impure nodes are not inserted.
* K3, entries of the base log. A read of an entry of the root frame is
  sound, since the steps of the root's propagation keep its entries
  entailed (`RootOK.steps`). An entry pushed in the subtree of the cached
  node is tracked by `RelInv`. A read of an entry pushed above the cached
  node but below the root frame is neither (`K3.not_rel`).
* K4, consumed facts. `eq_facet::simplify_equation` rewrites an equation
  in place to its residual (`seq-eq-reduce`), and then checks the element
  equations that it split off (its `are_distinct` and `literal_if_false`
  exits). A conflict there refutes the node that propagation started from,
  but not the node that propagation reached, at which the
  `simplify_result::conflict` branch of `search_tree::dfs` inserts: that
  node no longer holds the consumed equation (`K4.reached_unsound`).
* K5, stale views. The mem facet registers a view of every single-variable
  membership (`m_vw.add` in `mem_facet::add`). `mem_facet::remove`,
  `mem_facet::replace` and `mem_facet::apply_subst` deactivate the
  membership but leave its view until the scope that added it is popped,
  whereas `mem_facet::clone` registers only the views of active
  memberships. The view-witness conflicts read the views (the
  `view_witness::core` of the regex pre-check and of the witness
  extraction in `mem_propagation::propagate`). As facts, the views would
  be copies of memberships that the signature does not list. A conflict
  that reads a live copy can read its membership instead, but one that
  reads a stale copy reads an invisible fact, as in K1.

Before #12087 the engine detected only K1. By the audit of what the rules
read, the C++ met `NContract.insert` in runs without K3, K4 and K5, and in
a run with one of them it could cache an entry that is not valid
(`K3.not_valid`, `K4.not_valid`). The three were latent: on 2062 benchmark
files, a probe found no read that K3 excludes, and no hit on an entry
taken at a conflict of the kind of K4 or K5. The guards of #12087 exclude
them, and `Guard.lean` proves that the guards discharge the refutation in
`NContract.insert` (`gsolve_valid`):

* K3. The eq facet tags each log entry with the scope in which
  `eq_facet::apply_subst` pushed it (`eq_facet::subst_entry::m_scope`),
  and `eq_facet::get_subst` counts a read of an entry of an outer scope as
  a hidden entailment. A split commits each branch in a new scope (the
  `search_tree::scoped_push` guards of `search_tree::extend_node` and
  `search_tree::advance_iter`), so below a node the entries of its log
  have outer scopes, and a read of one of them makes the node and its
  ancestors impure. A read of an entry of the current scope is pure, and
  the node that propagation reaches stores the conflict (`K3.guarded`).
* K4. The two exits mark the node (`search_tree::node::mark_uncacheable`),
  and `dfs` does not insert a marked conflict. The verdict stays pure,
  since the conflict refutes the node that propagation started from, so
  the ancestors may still be inserted (`K4.guarded`).
* K5. When a core of the view witnesses reads the view of an inactive
  membership, `mem_facet::account_stale_views` marks the node, and counts
  the read as a hidden entailment if an outer scope removed the membership
  (`str_mem::m_removed_scope`; `K5.guarded`).

## Modelling choices

* `vis` is a predicate on constraints. `sigVis` (`SoundnessRules.lean`)
  is the visibility of the C++, in which the facts of the solver facet are
  the invisible ones.
* `Lookup` may miss hits, since only the hits it reports matter for
  soundness. The C++ compares the literals of an entry with the facts of
  the node by content (#12087): `search_tree::cache_lookup` stamps the
  store ids of the node's facts, and `search_tree::try_rewatch` tests a
  literal by its stamp.
* The facet of `str.contains` disequations and the views of the mem facet
  are not modelled.
-/

namespace Z3SeqProofs.NSeq

/-! ## Orientation

The constraint store compares equations and disequations up to the
orientation of their sides. -/

section Orientation
variable {α σ S C I : Type}

/-- A fact with the sides of an equation or a disequation swapped. -/
def Cstr.swap : Cstr α σ S C I → Cstr α σ S C I
  | .eq u w => .eq w u
  | .neq u w => .neq w u
  | .mem w v => .mem w v
  | .ari p => .ari p
  | .chEq c d => .chEq c d
  | .chNe c d => .chNe c d

theorem Cstr.swap_swap (c : Cstr α σ S C I) : c.swap.swap = c := by
  cases c <;> rfl

/-- `c'` is `c` up to orientation. -/
def Cstr.Same (c c' : Cstr α σ S C I) : Prop := c' = c ∨ c' = c.swap

theorem Cstr.Same.refl (c : Cstr α σ S C I) : c.Same c := Or.inl rfl

theorem Cstr.Same.symm {c c' : Cstr α σ S C I} (h : c.Same c') : c'.Same c := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr c.swap_swap.symm

variable [EBA α σ]

/-- Swapping the sides keeps the meaning. -/
theorem Cstr.holds_swap (T : Transitions α) (V : Asg σ S C I) (c : Cstr α σ S C I) :
    c.swap.Holds T V ↔ c.Holds T V := by
  cases c with
  | eq u w => exact ⟨Eq.symm, Eq.symm⟩
  | neq u w => exact ⟨Ne.symm, Ne.symm⟩
  | _ => exact Iff.rfl

/-- Facts that are the same up to orientation mean the same. -/
theorem Cstr.Same.holds {c c' : Cstr α σ S C I} (h : c.Same c') (T : Transitions α)
    (V : Asg σ S C I) : c'.Holds T V ↔ c.Holds T V := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact c.holds_swap T V

end Orientation

namespace Soundness

variable {α σ S C I Λ : Type}

/-! ## Nodes and rules -/

/-- A search node, as the rules see it: the facts of its facets and the
substitution log of its eq facet. -/
structure Node (α σ S C I Λ : Type) where
  fs : List (DFact α σ S C I Λ)
  log : List (SubstEntry σ S C Λ)

/-- `V` meets the skolem definitions and the literals of `D`. -/
def Good (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop) (V : Asg σ S C I)
    (D : List Λ) : Prop :=
  SkSat ks V ∧ SatDeps sem V D

theorem Good.mono {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {V : Asg σ S C I} {D D' : List Λ} (h : Good ks sem V D) (hsub : D' ⊆ D) :
    Good ks sem V D' :=
  ⟨h.1, h.2.mono hsub⟩

/-- Every valuation is good for no skolems and no leaves. -/
theorem good_nil (sem : Λ → Asg σ S C I → Prop) (V : Asg σ S C I) :
    Good ([] : List (Skolem σ S C I)) sem V [] :=
  ⟨fun _ hk => absurd hk List.not_mem_nil, fun _ hl => absurd hl List.not_mem_nil⟩

/-- The semantic rules of an invariant `Inv V D`: at every good valuation, a
step keeps it, a split keeps it in some branch, and a conflict whose leaves
lie in `D` excludes it. -/
def rules (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop) :
    Search.Rules (Node α σ S C I Λ) Λ where
  Step n n' := ∀ V D, Good ks sem V D → Inv V D n → Inv V D n'
  Split n cs := ∀ V D, Good ks sem V D → Inv V D n → ∃ c ∈ cs, Inv V D c
  Conflict n c := ∀ V D, Good ks sem V D → c ⊆ D → Inv V D n → False

/-- The rules preserve the invariant at every good valuation. -/
theorem rules_sound {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {V : Asg σ S C I} {D : List Λ}
    (hG : Good ks sem V D) : Search.Sound (rules ks sem Inv) D (Inv V D) :=
  ⟨fun hs hi => hs _ _ hG hi, fun hs hi => hs _ _ hG hi, fun hc hcD hi => hc _ _ hG hcD hi⟩

/-- A refuted node violates the invariant at every good valuation. -/
theorem refuted_sound {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {D : List Λ}
    {n : Node α σ S C I Λ} (hr : Search.Refuted (rules ks sem Inv) D n) {V : Asg σ S C I}
    (hG : Good ks sem V D) : ¬Inv V D n :=
  hr.sound (rules_sound hG)

/-- For an invariant that weakens as `D` shrinks, a refutation is the same as
unsatisfiability: no good valuation of `D` satisfies the invariant. -/
theorem refuted_iff {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop}
    (hmono : ∀ {V D D' n}, D ⊆ D' → Inv V D' n → Inv V D n) {D : List Λ}
    {n : Node α σ S C I Λ} :
    Search.Refuted (rules ks sem Inv) D n ↔ ∀ V, Good ks sem V D → ¬Inv V D n :=
  ⟨fun hr _ hG => refuted_sound hr hG,
    fun h => .conflict (fun V _ hG hD hi => h V (hG.mono hD) (hmono hD hi)) (List.Subset.refl _)⟩

/-! ## The cache -/

/-- An entry of the cache (`unsat_core_entry`): the literals of the core, and
the conflict dependency of the node it was taken at. -/
structure Entry (α σ S C I Λ : Type) where
  lits : List (Cstr α σ S C I)
  dep : List Λ

/-- A hit (`cache_lookup`): the node holds every literal of an entry, up to
orientation, as a visible fact, and the dependency of the hit contains the
entry's and those of the matching facts (`core_dependency`). -/
def Hit (vis : Cstr α σ S C I → Prop) (K : List (Entry α σ S C I Λ)) (n : Node α σ S C I Λ)
    (h : List Λ) : Prop :=
  ∃ e ∈ K, e.dep ⊆ h ∧ ∀ c ∈ e.lits, ∃ f ∈ n.fs, vis f.cstr ∧ f.cstr.Same c ∧ f.dep ⊆ h

/-- An entry covers a node if it lists, up to orientation, every visible
fact of the node whose dependency lies in the entry's
(`filter_by_conflict_dep`). -/
def Entry.Covers (vis : Cstr α σ S C I → Prop) (e : Entry α σ S C I Λ)
    (n : Node α σ S C I Λ) : Prop :=
  ∀ f ∈ n.fs, vis f.cstr → f.dep ⊆ e.dep → ∃ c ∈ e.lits, f.cstr.Same c

/-- A log entry that its own dependency entails. -/
def EntailedEntry (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (e : SubstEntry σ S C Λ) : Prop :=
  ∀ V, SkSat ks V → SatDeps sem V e.dep → evalW V e.repl = e.tok.eval V

/-- A log whose entries their own dependencies entail. -/
def EntailedLog (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (log : List (SubstEntry σ S C Λ)) : Prop :=
  ∀ e ∈ log, EntailedEntry ks sem e

theorem EntailedLog.logInv {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {log : List (SubstEntry σ S C Λ)} (h : EntailedLog ks sem log) {V : Asg σ S C I}
    {D : List Λ} (hG : Good ks sem V D) : LogInv V D log :=
  fun e he heD => h e he V hG.1 (hG.2.mono heD)

section Inv
variable [EBA α σ]

/-- The full invariant: the node invariant of `EqRules.lean`. -/
abbrev FullInv (T : Transitions α) (V : Asg σ S C I) (D : List Λ) (n : Node α σ S C I Λ) :
    Prop :=
  NodeInv T V D n.fs n.log

/-- The visible facts whose dependency lies in `D` hold. -/
def VisWalk (T : Transitions α) (vis : Cstr α σ S C I → Prop) (V : Asg σ S C I) (D : List Λ)
    (fs : List (DFact α σ S C I Λ)) : Prop :=
  ∀ f ∈ fs, vis f.cstr → f.dep ⊆ D → f.cstr.Holds T V

/-- The invariant of a refutation relative to the log `base`: the visible
facts hold, and the log is `base` extended by entries that hold. -/
def RelInv (T : Transitions α) (vis : Cstr α σ S C I → Prop) (base : List (SubstEntry σ S C Λ))
    (V : Asg σ S C I) (D : List Λ) (n : Node α σ S C I Λ) : Prop :=
  VisWalk T vis V D n.fs ∧ ∃ pre, n.log = pre ++ base ∧ LogInv V D pre

/-- A valid entry: no valuation that meets the skolem definitions and its
dependency satisfies all its literals. -/
def Entry.Valid (T : Transitions α) (ks : List (Skolem σ S C I))
    (sem : Λ → Asg σ S C I → Prop) (e : Entry α σ S C I Λ) : Prop :=
  ∀ V, SkSat ks V → SatDeps sem V e.dep → (∀ c ∈ e.lits, c.Holds T V) → False

/-- A valid cache. -/
def CacheOK (T : Transitions α) (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (K : List (Entry α σ S C I Λ)) : Prop :=
  ∀ e ∈ K, e.Valid T ks sem

theorem cacheOK_nil (T : Transitions α) (ks : List (Skolem σ S C I))
    (sem : Λ → Asg σ S C I → Prop) : CacheOK T ks sem ([] : List (Entry α σ S C I Λ)) :=
  fun _ he => absurd he List.not_mem_nil

/-- A hit in a valid cache is a conflict of every invariant under which the
visible facts hold. -/
theorem hit_conflict {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop}
    (hInv : ∀ V D n, Inv V D n → VisWalk T vis V D n.fs) {K : List (Entry α σ S C I Λ)}
    (hK : CacheOK T ks sem K) {n : Node α σ S C I Λ} {h : List Λ} (hh : Hit vis K n h) :
    (rules ks sem Inv).Conflict n h := by
  intro V D hG hhD hi
  obtain ⟨e, he, hed, hl⟩ := hh
  refine hK e he V hG.1 (hG.2.mono (List.Subset.trans hed hhD)) fun c hc => ?_
  obtain ⟨f, hf, hv, hs, hfd⟩ := hl c hc
  exact (hs.holds T V).mpr (hInv V D n hi f hf hv (List.Subset.trans hfd hhD))

/-- An entry is valid if the node it was taken at is refuted relative to its
own log, and the entry covers the node. -/
theorem valid_of_rel {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop} {n : Node α σ S C I Λ}
    {e : Entry α σ S C I Λ} (hr : Search.Refuted (rules ks sem (RelInv T vis n.log)) e.dep n)
    (hcov : e.Covers vis n) : e.Valid T ks sem :=
  fun V hk hd hl => refuted_sound hr ⟨hk, hd⟩
    ⟨fun f hf hv hfD => by
      obtain ⟨c, hc, hs⟩ := hcov f hf hv hfD
      exact (hs.holds T V).mp (hl c hc), [], rfl, LogInv.nil V e.dep⟩

/-- What the engine must guarantee, in terms of nseq. -/
structure NContract (T : Transitions α) (ks : List (Skolem σ S C I))
    (sem : Λ → Asg σ S C I → Prop) (vis : Cstr α σ S C I → Prop)
    (E : Search.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))) : Prop where
  /-- A conflict in propagation refutes the node that propagation started
  from, under the node invariant. -/
  prop_conflict : ∀ {n n' : Node α σ S C I Λ} {c : List Λ}, E.Propagate n (.conflict n' c) →
    Search.Refuted (rules ks sem (FullInv T)) c n
  /-- Propagation takes steps of the node invariant. -/
  prop_proceed : ∀ {n n' : Node α σ S C I Λ}, E.Propagate n (.proceed n') →
    Search.Steps (rules ks sem (FullInv T)) n n'
  /-- A lookup returns a hit. -/
  lookup : ∀ {K : List (Entry α σ S C I Λ)} {n : Node α σ S C I Λ} {h : List Λ},
    E.Lookup K n (some h) → Hit vis K n h
  /-- Every entry that an insertion adds is refuted relative to the log of
  the node it is taken at, and covers that node. -/
  insert : ∀ {K K' : List (Entry α σ S C I Λ)} {n : Node α σ S C I Λ} {d : List Λ},
    E.Insert K n d K' → ∀ e ∈ K', e ∈ K ∨
      (Search.Refuted (rules ks sem (RelInv T vis n.log)) e.dep n ∧ e.Covers vis n)
  /-- A split conflict refutes the node. -/
  ext_conflict : ∀ {n : Node α σ S C I Λ} {c : List Λ}, E.Extend n (.conflict c) →
    Search.Refuted (rules ks sem (FullInv T)) c n
  /-- The branches of a loop that ran to the end form a split. -/
  ext_split : ∀ {n : Node α σ S C I Λ} {cs : List (Node α σ S C I Λ × Bool)},
    E.Extend n (.split cs false) → (rules ks sem (FullInv T)).Split n (cs.map Prod.fst)

/-- The nseq contract gives the contract of `Search`, for the rules of the
node invariant and the valid caches. -/
theorem NContract.contract {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Search.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hC : NContract T ks sem vis E) :
    Search.Contract (rules ks sem (FullInv T)) E (CacheOK T ks sem) where
  prop_conflict := hC.prop_conflict
  prop_proceed := hC.prop_proceed
  hit := fun hK hl =>
    .conflict (hit_conflict (Inv := FullInv T) (fun _ _ _ hi f hf _ hfD => hi.walk f hf hfD) hK
      (hC.lookup hl)) (List.Subset.refl _)
  insert := fun hK hi e he => (hC.insert hi e he).elim (hK e) fun hr => valid_of_rel hr.1 hr.2
  ext_conflict := hC.ext_conflict
  ext_split := hC.ext_split

/-- The root of a call of `solve`: its facts and its log entries are entailed
by their own dependencies. -/
def RootOK (T : Transitions α) (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (n : Node α σ S C I Λ) : Prop :=
  (∀ f ∈ n.fs, ∀ V, SkSat ks V → SatDeps sem V f.dep → f.cstr.Holds T V) ∧
    EntailedLog ks sem n.log

theorem RootOK.inv {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} (h : RootOK T ks sem n)
    {V : Asg σ S C I} {D : List Λ} (hG : Good ks sem V D) : FullInv T V D n :=
  ⟨fun f hf hfD => h.1 f hf V hG.1 (hG.2.mono hfD), h.2.logInv hG⟩

/-- A step keeps the root entailed. -/
theorem RootOK.step {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n n' : Node α σ S C I Λ} (h : RootOK T ks sem n)
    (hs : (rules ks sem (FullInv T)).Step n n') : RootOK T ks sem n' :=
  ⟨fun f hf V hk hd => (hs V f.dep ⟨hk, hd⟩ (h.inv ⟨hk, hd⟩)).walk f hf (List.Subset.refl _),
    fun e he V hk hd => (hs V e.dep ⟨hk, hd⟩ (h.inv ⟨hk, hd⟩)).logInv e he (List.Subset.refl _)⟩

/-- The propagation of the root frame keeps the root entailed, so a read of
its log entries is sound. -/
theorem RootOK.steps {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n n' : Node α σ S C I Λ}
    (hs : Search.Steps (rules ks sem (FullInv T)) n n') :
    RootOK T ks sem n → RootOK T ks sem n' := by
  induction hs with
  | refl => exact id
  | tail _ hs ih => exact fun h => (ih h).step hs

/-- When `solve` reports unsat from a valid cache at an entailed root, no
valuation that meets the skolem definitions satisfies its dependency. -/
theorem solve_sound {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Search.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hC : NContract T ks sem vis E) {bs : List Nat}
    {st : Search.St Λ (List (Entry α σ S C I Λ))} {n : Node α σ S C I Λ}
    {o : Search.Out Λ (List (Entry α σ S C I Λ))} (h : Search.Solve E bs st n o)
    (hK : CacheOK T ks sem st.cache) (hu : o.res = .unsat) (hroot : RootOK T ks sem n)
    {V : Asg σ S C I} (hk : SkSat ks V) : ¬SatDeps sem V o.dep :=
  fun hd => refuted_sound (Search.Solve.unsat hC.contract h hK hu) ⟨hk, hd⟩ (hroot.inv ⟨hk, hd⟩)

/-- **Soundness of the nseq search.** When `solve` reports unsat, starting
with an empty cache at a root whose facts and log entries are entailed, no
valuation satisfies its dependency: the conflict clause is valid. The
skolem table must be well-ordered, and the literals of the dependency must
read no skolem. -/
theorem solve_valid {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Search.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hw : SkWellOrdered ks) (hC : NContract T ks sem vis E) {bs : List Nat} {acc : List Λ}
    {n : Node α σ S C I Λ} {o : Search.Out Λ (List (Entry α σ S C I Λ))}
    (h : Search.Solve E bs ⟨[], acc⟩ n o) (hu : o.res = .unsat) (hroot : RootOK T ks sem n)
    (hlit : ∀ ℓ ∈ o.dep, ReadsOnly (IsBase ks) (sem ℓ)) (V : Asg σ S C I) :
    ¬SatDeps sem V o.dep := by
  intro hd
  obtain ⟨_, hk, hd'⟩ := satDeps_skExt hw hlit hd
  exact solve_sound hC h (cacheOK_nil T ks sem) hu hroot hk hd'

end Inv

/-! ## K3: a refutation under the full invariant does not validate its entry

The node `node α σ` holds the fact `x₀ ≠ ε` and the log entry `x₀ := ε`,
both with the dependency `[]`, as a split decision leaves them. Reading the
entry eliminates the fact to `ε ≠ ε`, a conflict, so the node is refuted
with the dependency `[]`. The entry that `cache_insert` takes lists the
visible fact `x₀ ≠ ε` with the dependency `[]`. It is not valid, and it
hits the node `bare α σ`, which holds the same fact without the log entry
and is not refuted. `K3.guarded` in `Guard.lean` shows how the guards of
#12087 exclude it. -/

namespace K3

/-- The log entry `x₀ := ε`. -/
def logEntry (σ : Type) : SubstEntry σ Nat Nat Nat := ⟨.var 0, [], []⟩

/-- The fact `x₀ ≠ ε`, with the log entry `x₀ := ε`. -/
def node (α σ : Type) : Node α σ Nat Nat Nat Nat := ⟨[⟨.neq [.var 0] [], []⟩], [logEntry σ]⟩

/-- `node` after eliminating its disequation through the log. -/
def elimNode (α σ : Type) : Node α σ Nat Nat Nat Nat :=
  ⟨[⟨.neq [] [], []⟩, ⟨.neq [.var 0] [], []⟩], [logEntry σ]⟩

/-- The fact `x₀ ≠ ε`, with an empty log. -/
def bare (α σ : Type) : Node α σ Nat Nat Nat Nat := ⟨[⟨.neq [.var 0] [], []⟩], []⟩

/-- The entry that `cache_insert` takes at `node`. -/
def entry (α σ : Type) : Entry α σ Nat Nat Nat Nat := ⟨[.neq [.var 0] []], []⟩

/-- Every string variable is `a`. -/
def V₀ (a : σ) : Asg σ Nat Nat Nat := ⟨fun _ => [a], fun _ => a, fun _ => 0⟩

/-- The read: eliminating `x₀` through the log gives `ε`. -/
theorem elim_logEntry [DecidableEq σ] : elim [logEntry σ] 1 [.var 0] = ([], []) := rfl

/-- Eliminating the disequation reads the log entry. -/
theorem step [DecidableEq σ] [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat))
    (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    (rules ks sem (FullInv T)).Step (node α σ) (elimNode α σ) := by
  intro V D _ hi
  exact hi.elimNeq (l := [.var 0]) (r := []) (d := [])
    (fun hdD => hi.walk _ List.mem_cons_self hdD) 1

/-- `ε ≠ ε` is a conflict. -/
theorem conflict [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat))
    (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    (rules ks sem (FullInv T)).Conflict (elimNode α σ) [] :=
  fun _ _ _ _ hi => hi.walk.deqIdentical List.mem_cons_self (List.nil_subset _)

/-- `node` is refuted with the dependency `[]`. -/
theorem refuted [DecidableEq σ] [EBA α σ] (T : Transitions α)
    (ks : List (Skolem σ Nat Nat Nat)) (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    Search.Refuted (rules ks sem (FullInv T)) [] (node α σ) :=
  .step (step T ks sem) (.conflict (conflict T ks sem) (List.Subset.refl _))

/-- `entry` covers `node`. -/
theorem covers (vis : Cstr α σ Nat Nat Nat → Prop) : (entry α σ).Covers vis (node α σ) := by
  intro f hf _ _
  rcases List.mem_singleton.mp hf with rfl
  exact ⟨_, List.mem_singleton_self _, Cstr.Same.refl _⟩

/-- `V₀` satisfies `x₀ ≠ ε`. -/
theorem holds_neq [EBA α σ] (T : Transitions α) (a : σ) :
    (Cstr.neq [.var 0] [] : Cstr α σ Nat Nat Nat).Holds T (V₀ a) :=
  List.cons_ne_nil a []

/-- `entry` is not valid. -/
theorem not_valid [EBA α σ] (T : Transitions α) (sem : Nat → Asg σ Nat Nat Nat → Prop)
    (a : σ) : ¬(entry α σ).Valid T [] sem := fun h =>
  h (V₀ a) (good_nil sem (V₀ a)).1 (good_nil sem (V₀ a)).2 fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact holds_neq T a

/-- `entry` hits `bare`. -/
theorem hit (vis : Cstr α σ Nat Nat Nat → Prop) (hv : vis (.neq [.var 0] [])) :
    Hit vis [entry α σ] (bare α σ) [] := by
  refine ⟨entry α σ, List.mem_singleton_self _, List.Subset.refl _, fun c hc => ?_⟩
  rcases List.mem_singleton.mp hc with rfl
  exact ⟨_, List.mem_singleton_self _, hv, Cstr.Same.refl _, List.Subset.refl _⟩

/-- `V₀` satisfies the full invariant of `bare`. -/
theorem bare_inv [EBA α σ] (T : Transitions α) (a : σ) :
    FullInv T (V₀ a) ([] : List Nat) (bare α σ) :=
  ⟨fun f hf _ => by
    rcases List.mem_singleton.mp hf with rfl
    exact holds_neq T a, LogInv.nil (V₀ a) []⟩

/-- `bare` is not refuted. -/
theorem bare_not_refuted [EBA α σ] (T : Transitions α) (sem : Nat → Asg σ Nat Nat Nat → Prop)
    (a : σ) : ¬Search.Refuted (rules [] sem (FullInv T)) [] (bare α σ) :=
  fun hr => refuted_sound hr (good_nil sem (V₀ a)) (bare_inv T a)

/-- The log entry is not entailed by its dependency. -/
theorem logEntry_not_entailed (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    ¬EntailedEntry ([] : List (Skolem σ Nat Nat Nat)) sem (logEntry σ) :=
  fun h => List.cons_ne_nil a [] (h (V₀ a) (good_nil sem (V₀ a)).1 (good_nil sem (V₀ a)).2).symm

/-- `node` is not refuted relative to its own log, so `NContract.insert`
excludes inserting `entry` at it. -/
theorem not_rel [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    ¬Search.Refuted (rules [] sem (RelInv T vis (node α σ).log)) [] (node α σ) :=
  fun hr => refuted_sound hr (good_nil sem (V₀ a))
    ⟨fun f hf _ _ => by
      rcases List.mem_singleton.mp hf with rfl
      exact holds_neq T a, [], rfl, LogInv.nil (V₀ a) []⟩

/-- **K3.** Inserting the entry of a refutation under the full invariant is
unsound: `node` is refuted with the dependency `[]`, and `entry` covers it,
but `entry` is not valid, and it hits `bare`, which is not refuted. -/
theorem naive_unsound [DecidableEq σ] [EBA α σ] (T : Transitions α)
    (vis : Cstr α σ Nat Nat Nat → Prop) (hv : vis (.neq [.var 0] []))
    (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    Search.Refuted (rules [] sem (FullInv T)) [] (node α σ) ∧
      (entry α σ).Covers vis (node α σ) ∧
      ¬(entry α σ).Valid T [] sem ∧ Hit vis [entry α σ] (bare α σ) [] ∧
      ¬Search.Refuted (rules [] sem (FullInv T)) [] (bare α σ) :=
  ⟨refuted T [] sem, covers vis, not_valid T sem a, hit vis hv, bare_not_refuted T sem a⟩

end K3

/-! ## K4: a conflict on a consumed fact does not refute the node reached

`eq_facet::simplify_equation` rewrites the equation `c₀·x₀ = c₁·x₁` of
`pre` in place to its residual `x₀ = x₁` (`seq-eq-reduce`), and then checks
the element equation `c₀ = c₁` that `reduce_eq` split off. The literal
`0`, `c₀ ≠ c₁`, makes it false (the `literal_if_false` exit of
`simplify_equation`), and the conflict dependency joins the equation's
dependency `[]` with the leaf of the literal (the `mk_join` of that exit).
So propagation reaches `post`, which holds only the residual, and reports
the conflict `[0]`. This refutes `pre`, as `Search.Contract` asks, but the
entry at `post`, which the `simplify_result::conflict` branch of
`search_tree::dfs` takes unless the node is marked (#12087, `K4.guarded`
in `Guard.lean`), is the residual with the dependency `[0]`. The entry is
not valid, and it hits `post`, which is not refuted. An entry taken at
`pre` would be valid (`pre_rel`).

The harm needs the consumed fact not to be entailed by its dependency
(`pre_not_rootOK`), as the facts of a branch of a split are not: they
carry the dependency of the split and no literal for the decision. If it
were entailed, the conflict dependency alone would be inconsistent, and
every entry with it valid. The same holds for the other exit,
`are_distinct`, whose element equation the log rewrote
(`eq_facet::eliminate`): in the C++ the heads of the equation are not
distinct literals, or `reduce_eq` would have reported a clash
(`seq-eq-clash`). -/

namespace K4

/-- The literal `0`: the characters `c₀` and `c₁` differ. -/
def litSem (_ : Nat) (V : Asg σ Nat Nat Nat) : Prop := V.ch 0 ≠ V.ch 1

/-- The fact `c₀·x₀ = c₁·x₁`, with the dependency `[]`, which does not
entail it. -/
def pre (α σ : Type) : Node α σ Nat Nat Nat Nat :=
  ⟨[⟨.eq [.ch (.cvar 0), .var 0] [.ch (.cvar 1), .var 1], []⟩], []⟩

/-- `pre` after the in-place rewrite to the residual `x₀ = x₁`. -/
def post (α σ : Type) : Node α σ Nat Nat Nat Nat := ⟨[⟨.eq [.var 0] [.var 1], []⟩], []⟩

/-- The entry that `cache_insert` takes at `post`. -/
def entry (α σ : Type) : Entry α σ Nat Nat Nat Nat := ⟨[.eq [.var 0] [.var 1]], [0]⟩

/-- Every string variable is `a`, `c₀` is `a`, and the other characters
are `b`. -/
def V₁ (a b : σ) : Asg σ Nat Nat Nat :=
  ⟨fun _ => [a], fun x => if x = 0 then a else b, fun _ => 0⟩

/-- The in-place rewrite is a step. -/
theorem step [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat))
    (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    (rules ks sem (FullInv T)).Step (pre α σ) (post α σ) := by
  intro V D _ hi
  refine hi.withWalk fun f hf _ => ?_
  rcases List.mem_singleton.mp hf with rfl
  exact ((evalW_ch_cons_eq_iff V _ _ _ _).mp
    (hi.walk _ List.mem_cons_self (List.nil_subset _))).2

/-- With the literal `0`, the element equation `c₀ = c₁` of `pre` is a
conflict. -/
theorem conflict [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat)) :
    (rules ks litSem (FullInv T)).Conflict (pre α σ) [0] := by
  intro V D hG hD hi
  exact hG.2 0 (hD List.mem_cons_self)
    ((evalW_ch_cons_eq_iff V _ _ _ _).mp (hi.walk _ List.mem_cons_self (List.nil_subset _))).1

/-- `pre` is refuted with the dependency `[0]`. -/
theorem refuted [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat)) :
    Search.Refuted (rules ks litSem (FullInv T)) [0] (pre α σ) :=
  .conflict (conflict T ks) (List.Subset.refl _)

/-- `pre` is refuted relative to its log too, if its equation is visible,
so an entry taken at `pre` would be valid. -/
theorem pre_rel [EBA α σ] (T : Transitions α) (ks : List (Skolem σ Nat Nat Nat))
    (vis : Cstr α σ Nat Nat Nat → Prop)
    (hv : vis (.eq [.ch (.cvar 0), .var 0] [.ch (.cvar 1), .var 1])) :
    Search.Refuted (rules ks litSem (RelInv T vis (pre α σ).log)) [0] (pre α σ) :=
  .conflict (fun V _ hG hD hi => hG.2 0 (hD List.mem_cons_self)
    ((evalW_ch_cons_eq_iff V _ _ _ _).mp (hi.1 _ List.mem_cons_self hv (List.nil_subset _))).1)
    (List.Subset.refl _)

theorem good₁ {a b : σ} (hab : a ≠ b) : Good [] litSem (V₁ a b) [0] :=
  ⟨(good_nil litSem (V₁ a b)).1, fun _ _ => hab⟩

/-- `V₁` satisfies the full invariant of `post`. -/
theorem post_inv [EBA α σ] (T : Transitions α) (a b : σ) :
    FullInv T (V₁ a b) ([0] : List Nat) (post α σ) :=
  ⟨fun f hf _ => by
    rcases List.mem_singleton.mp hf with rfl
    exact rfl, LogInv.nil (V₁ a b) [0]⟩

/-- `post` is not refuted. -/
theorem post_not_refuted [EBA α σ] (T : Transitions α) {a b : σ} (hab : a ≠ b) :
    ¬Search.Refuted (rules [] litSem (FullInv T)) [0] (post α σ) :=
  fun hr => refuted_sound hr (good₁ hab) (post_inv T a b)

/-- `post` is not refuted relative to its log, so `NContract.insert`
excludes inserting `entry` at it. -/
theorem post_not_rel [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    {a b : σ} (hab : a ≠ b) :
    ¬Search.Refuted (rules [] litSem (RelInv T vis (post α σ).log)) [0] (post α σ) :=
  fun hr => refuted_sound hr (good₁ hab)
    ⟨fun f hf _ hfD => (post_inv T a b).walk f hf hfD, [], rfl, LogInv.nil _ _⟩

/-- `entry` covers `post`. -/
theorem covers (vis : Cstr α σ Nat Nat Nat → Prop) : (entry α σ).Covers vis (post α σ) := by
  intro f hf _ _
  rcases List.mem_singleton.mp hf with rfl
  exact ⟨_, List.mem_singleton_self _, Cstr.Same.refl _⟩

/-- `entry` is not valid. -/
theorem not_valid [EBA α σ] (T : Transitions α) {a b : σ} (hab : a ≠ b) :
    ¬(entry α σ).Valid T [] litSem := fun h =>
  h (V₁ a b) (good₁ hab).1 (good₁ hab).2 fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact rfl

/-- `entry` hits `post`. -/
theorem hit (vis : Cstr α σ Nat Nat Nat → Prop) (hv : vis (.eq [.var 0] [.var 1])) :
    Hit vis [entry α σ] (post α σ) [0] := by
  refine ⟨entry α σ, List.mem_singleton_self _, List.Subset.refl _, fun c hc => ?_⟩
  rcases List.mem_singleton.mp hc with rfl
  exact ⟨_, List.mem_singleton_self _, hv, Cstr.Same.refl _, List.nil_subset _⟩

/-- The fact of `pre` is not entailed by its dependency. -/
theorem pre_not_rootOK [EBA α σ] (T : Transitions α) {a b : σ} (hab : a ≠ b) :
    ¬RootOK T [] litSem (pre α σ) := fun h =>
  hab ((evalW_ch_cons_eq_iff (V₁ a b) _ _ _ _).mp
    (h.1 _ List.mem_cons_self (V₁ a b) (good_nil litSem (V₁ a b)).1
      (good_nil litSem (V₁ a b)).2)).1

/-- **K4.** Inserting the entry at the node that propagation reached is
unsound when propagation consumed a fact of the conflict. Propagation
steps from `pre` to `post` and refutes `pre`, as `Search.Contract` asks.
`entry` covers `post`, but `post` is not refuted, not even relative to its
log; `entry` is not valid, and it hits `post`. -/
theorem reached_unsound [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    (hv : vis (.eq [.var 0] [.var 1])) {a b : σ} (hab : a ≠ b) :
    (rules [] litSem (FullInv T)).Step (pre α σ) (post α σ) ∧
      Search.Refuted (rules [] litSem (FullInv T)) [0] (pre α σ) ∧
      ¬Search.Refuted (rules [] litSem (FullInv T)) [0] (post α σ) ∧
      ¬Search.Refuted (rules [] litSem (RelInv T vis (post α σ).log)) [0] (post α σ) ∧
      (entry α σ).Covers vis (post α σ) ∧ ¬(entry α σ).Valid T [] litSem ∧
      Hit vis [entry α σ] (post α σ) [0] :=
  ⟨step T [] litSem, refuted T [], post_not_refuted T hab, post_not_rel T vis hab, covers vis,
    not_valid T hab, hit vis hv⟩

end K4

end Soundness
end Z3SeqProofs.NSeq
