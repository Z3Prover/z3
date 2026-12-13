import Z3SeqProofs.NSeq.SoundnessRules

/-!
# The guarded engine

`Soundness.lean` proves the nseq search sound if every node that the
engine inserts into the unsat cache is refuted relative to its own log
(`NContract.insert`). Before #12087 the engine did not guarantee this:
reads of the base log (K3), consumed facts (K4) and stale views (K5) let
it cache entries that are not valid. #12087 guards the insertions. This
module models the guards and proves that they discharge the obligation:
`gsolve_valid` is `solve_valid` without the refutation in `insert`. The
citations refer to the code of #12087.

## The guards

A facet counts the steps that it justifies by state outside the
signature (`facet_i::num_hidden_entailments` in `stx_search_tree.h`), and
a plugin marks a node uncacheable right before it reports a conflict that
rests on a fact that the node does not store
(`search_tree::node::m_uncacheable`). The eq facet tags every log entry
with the trail scope in which `eq_facet::apply_subst` pushed it
(`eq_facet::subst_entry::m_scope`). `eq_facet::get_subst`, through which
`eq_facet::eliminate` reads the log, counts a read of an entry of an outer
scope (`eq_facet::m_num_hidden_entailments`). The two exits of
`eq_facet::simplify_equation` that refute an element equation that it
split off, and does not store, mark the node
(`search_tree::node::mark_uncacheable`). The mem facet records the scope
in which `mem_facet::remove` deactivates a membership
(`str_mem::m_removed_scope`). When a core of the view witnesses reads the
view of an inactive membership, `mem_facet::account_stale_views` marks the
node, and counts the read if an outer scope removed the membership
(`mem_facet::m_num_hidden_entailments`).

`search_tree::dfs` takes the counts of a node's own steps: propagation,
splitting and resuming the split (`own_hidden`). The counters
(`search_tree::hidden_entailments`) are not trailed; every call charges
its own count on exit (`search_tree::m_hidden_charged`), and its parent
subtracts it. A verdict is pure if the node is eligible
(`search_tree::cache_eligible`), its own steps counted nothing, and every
unsat child was pure (`all_children_pure`); a split conflict also needs
the node to have been eligible when the conflict was raised
(`search_tree::dfs_frame::m_split_conflict_eligible`, set in
`search_tree::extend_node`). Only pure verdicts are inserted: a conflict
of propagation if it is not marked and not a hit (the
`simplify_result::conflict` branch of `dfs`), a split conflict if it is
not marked (the conflict case of its `!has_children` branch), and a split
whose branches all failed (the unsat case after its `have_branch` loop).
A mark does not make the verdict impure, since the parent needs only that
the node's state before propagation is refuted.

## Frames

A split pushes a scope before it commits a branch (the
`search_tree::scoped_push` guards of `search_tree::extend_node` and
`search_tree::advance_iter`), and the child runs in it until the
`search_tree::pop` that follows the child's `dfs` call. So the entries
that the child's log adds to the node at which the parent's propagation
ended, including the entry of the branch, have the current scope, and the
entries of the parent's log have outer scopes. A call runs in the frame
based at that node, `el`.
`FrameInv T vis el` trusts the visible facts of the node, the entries that
its log adds to `el.log`, and the visible facts of `el`, but not the
entries of `el.log`. The reads that the C++ does not count stay in the
frame. `ElimAvoids` is the condition of `get_subst` on an elimination
(`frame_step_elimEq`, `frame_step_elimNeq`), and a stale view of a
membership that the current scope removed reads a fact that held in the
frame: a visible fact of `el` (`frame_entails_of_base`), or one that the
current scope derived. A node is refuted in its own frame iff it is
refuted relative to its own log (`refuted_frame_iff_rel`), and then an
entry that covers it is valid (`valid_of_rel`).

## The engine and the theorem

`GDfs`, `GChildren` and `GSolve` are the runs of `Search`, with frames and
purity flags. Propagation and `extend_node` report whether they stayed in
the frame (`pure`), and propagation whether a plugin marked its conflict
(`unc`). An insertion (`Ins`) needs the flags that the C++ checks, and may
be skipped. `GContract` is what the plugins must guarantee. A pure
propagation takes steps of the frame, and a pure conflict refutes its
start in the frame; a pure conflict that is not marked refutes the node
that propagation reached in that node's own frame; a pure split conflict
refutes, and the branches of a pure loop split, the node in its own frame.
Then a pure unsat call refutes its node in its frame and every insertion
keeps the cache valid (`GDfs.post`), so an unsat `solve` refutes its root
(`GSolve.unsat`). Dropping the flags maps every run to one of `Search`
(`GSolve.forget`).

`NGContract` instantiates `GContract` with the rules of `FullInv` and of
the frames (`NGContract.contract`). It is `NContract` with the obligations
of purity, and an insertion only needs to cover the node. `gsolve_valid`
is the end-to-end theorem, with the assumptions of `solve_valid`.

## The examples

* K3 (`K3.guarded`). A read of a log entry of the current scope stays in
  the frame, so the conflict is pure, and the node that propagation
  reaches stores it. If the entry has an outer scope, as in the frame of
  the node itself, the read does not avoid the base log, and the C++
  counts it.
* K4 (`K4.guarded`). The conflict on the element equation refutes the
  start in every frame, so it is pure, but not the node that propagation
  reached, which `simplify_equation` marks.
* K5 (`K5.guarded`). A stale view of a membership that the current scope
  removed stays in the frame, but the node is not refuted in its own
  frame: `account_stale_views` marks it. If an outer scope removed the
  membership, the read leaves the frame, and is counted.

## Modelling choices

* The flags fold in `cache_eligible` and the counts of the solver facet
  (#12027): invisible facts (K1) lie outside every frame.
* The frames trust the entries of an entailed root (`frame_entails_elim`),
  whereas `get_subst` counts every read of an outer scope, the root's
  included. `eq_facet::clone` resets the scopes of its log to 0, so that
  later reads of its entries count.
* A marked split conflict is not inserted (the test of
  `search_tree::node::is_uncacheable` in the split-conflict case of `dfs`),
  although the node is refuted in its own frame: the mark concerns the
  state that the split reached, which its scope discards. So `ExtOut` has
  no mark.
* An impure child makes all its ancestors impure, in the C++ and in the
  model, although the read may lie in the frame of an ancestor: counting
  by scope could keep those pure.
* `search_tree::solve` discards the purity of the root call (`root_pure`).
-/

namespace Z3SeqProofs.NSeq
namespace Guard

open Search

variable {N Λ C : Type}

/-! ## Outcomes with purity flags -/

/-- The outcome of `propagate_to_fixpoint`, with flags. `pure` says that no
hidden entailment was counted, and `unc` that a plugin marked the conflict
uncacheable. -/
inductive PropOut (N Λ : Type) where
  | conflict (n : N) (c : List Λ) (pure unc : Bool)
  | satisfied (n : N)
  | proceed (n : N) (pure : Bool)

/-- The outcome of `extend_node`, with a purity flag on conflicts and
splits. -/
inductive ExtOut (N Λ : Type) where
  | conflict (c : List Λ) (pure : Bool)
  | none (sat : Bool)
  | split (cs : List (N × Bool)) (gaveUp pure : Bool)

/-- The plugins and the cache. `Propagate el n o` is a propagation of `n`
inside the frame whose base is `el`: the node at which the parent's
propagation ended. -/
structure Engine (N Λ C : Type) where
  Propagate : N → N → PropOut N Λ → Prop
  Lookup : C → N → Option (List Λ) → Prop
  Insert : C → N → List Λ → C → Prop
  Extend : N → ExtOut N Λ → Prop

/-- An insertion that happens when `ok` is set, and is skipped otherwise. -/
inductive Ins (E : Engine N Λ C) : Bool → C → N → List Λ → C → Prop where
  | ins {K K' : C} {n : N} {d : List Λ} : E.Insert K n d K' → Ins E true K n d K'
  | skip {K : C} {n : N} {d : List Λ} : Ins E false K n d K

/-! ## Runs -/

mutual

/-- One call of `dfs` in the frame based at `el`, at depth `d`, with depth
bound `b`, from the state `st` on the node `n`. The last index says that
an unsat outcome is pure: its refutation holds in the frame. -/
inductive GDfs (E : Engine N Λ C) (b : Nat) :
    N → Nat → St Λ C → N → Out Λ C → Bool → Prop where
  | limit {el : N} {d : Nat} {st : St Λ C} {n : N} (extra : List Λ) :
      GDfs E b el d st n (.stop .unknown ⟨st.cache, st.acc ++ extra⟩) false
  | raw {el : N} {d : Nat} {st : St Λ C} {n : N} : GDfs E b el d st n (.stop .cutoff st) false
  | conflict {el : N} {d : Nat} {st : St Λ C} {n n' : N} {c : List Λ} {p u ok : Bool}
      {K : C} :
      E.Propagate el n (.conflict n' c p u) → (ok = true → p = true ∧ u = false) →
      Ins E ok st.cache n' c K →
      GDfs E b el d st n ⟨.unsat, ⟨K, st.acc ++ c⟩, c, c⟩ p
  | satisfied {el : N} {d : Nat} {st : St Λ C} {n n' : N} :
      E.Propagate el n (.satisfied n') → GDfs E b el d st n (.stop .sat st) false
  | hit {el : N} {d : Nat} {st : St Λ C} {n n' : N} {h : List Λ} {p : Bool} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' (some h) →
      GDfs E b el d st n ⟨.unsat, ⟨st.cache, st.acc ++ h⟩, h, h⟩ p
  | cutoff {el : N} {d : Nat} {st : St Λ C} {n n' : N} {p : Bool} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → b ≤ d →
      GDfs E b el d st n (.stop .cutoff st) false
  | extConflict {el : N} {d : Nat} {st : St Λ C} {n n' : N} {c : List Λ} {p q ok : Bool}
      {K : C} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.conflict c q) → (ok = true → q = true) → Ins E ok st.cache n' c K →
      GDfs E b el d st n ⟨.unsat, ⟨K, st.acc ++ c⟩, c, c⟩ (p && q)
  | extNone {el : N} {d : Nat} {st : St Λ C} {n n' : N} {p s : Bool} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.none s) → GDfs E b el d st n (.stop (if s then .sat else .unknown) st) false
  | split {el : N} {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)} {g p q ap : Bool}
      {a : Agg Λ C} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g q) → GChildren E b n' d cs (.init st) true a ap →
      a.verdict g ≠ .unsat → GDfs E b el d st n (.stop (a.verdict g) a.st) false
  | splitUnsat {el : N} {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)}
      {g p q ap ok : Bool} {a : Agg Λ C} {K : C} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g q) → GChildren E b n' d cs (.init st) true a ap →
      a.verdict g = .unsat → (ok = true → q = true ∧ ap = true) →
      Ins E ok a.st.cache n' a.st.acc K →
      GDfs E b el d st n ⟨.unsat, ⟨K, a.st.acc⟩, a.st.acc, a.core⟩ (p && q && ap)
  | splitLimit {el : N} {d : Nat} {st : St Λ C} {n n' : N} {cs : List (N × Bool)}
      {g p q ap : Bool} {a : Agg Λ C} :
      E.Propagate el n (.proceed n' p) → E.Lookup st.cache n' none → d < b →
      E.Extend n' (.split cs g q) → GChildren E b n' d cs (.init st) true a ap →
      GDfs E b el d st n (.stop .unknown a.st) false

/-- The loop over the children of a node, in the frame based at `el`, from
the aggregate `a` with purity `ap` to `a'` with `ap'`. -/
inductive GChildren (E : Engine N Λ C) (b : Nat) :
    N → Nat → List (N × Bool) → Agg Λ C → Bool → Agg Λ C → Bool → Prop where
  | nil {el : N} {d : Nat} {a : Agg Λ C} {ap : Bool} : GChildren E b el d [] a ap a ap
  | sat {el : N} {d : Nat} {c : N} {pr : Bool} {cs : List (N × Bool)} {a : Agg Λ C}
      {ap : Bool} {o : Out Λ C} {q : Bool} :
      GDfs E b el (childDepth d pr) a.st c o q → o.res = .sat →
      GChildren E b el d ((c, pr) :: cs) a ap (a.add o) ap
  | next {el : N} {d : Nat} {c : N} {pr : Bool} {cs : List (N × Bool)} {a a' : Agg Λ C}
      {ap ap' : Bool} {o : Out Λ C} {q : Bool} :
      GDfs E b el (childDepth d pr) a.st c o q → o.res ≠ .sat →
      GChildren E b el d cs (a.add o) (ap && (decide (o.res ≠ .unsat) || q)) a' ap' →
      GChildren E b el d ((c, pr) :: cs) a ap a' ap'

end

/-- The rounds of `solve`, in the frame based at `b0`. -/
inductive GSolve (E : Engine N Λ C) (b0 : N) : List Nat → St Λ C → N → Out Λ C → Prop where
  | stop {st : St Λ C} {n : N} : GSolve E b0 [] st n (.stop .cutoff st)
  | limit {bs : List Nat} {st : St Λ C} {n : N} : GSolve E b0 bs st n (.stop .unknown st)
  | done {b : Nat} {bs : List Nat} {st : St Λ C} {n : N} {o : Out Λ C} {p : Bool} :
      GDfs E b b0 0 st n o p → o.res ≠ .cutoff → GSolve E b0 (b :: bs) st n o
  | next {b : Nat} {bs : List Nat} {st : St Λ C} {n n' : N} {o o' : Out Λ C} {p q : Bool} :
      GDfs E b b0 0 st n o p → o.res = .cutoff → E.Propagate b0 n (.proceed n' q) →
      GSolve E b0 bs o.st n' o' → GSolve E b0 (b :: bs) st n o'

/-! ## The contract -/

/-- What the plugins and the cache must guarantee. `R` gives the full
refutations, as in `Search.Contract`. `Rel el` gives the refutations that
hold in the frame based at `el`, and the flags say when a plugin call
stays inside it. -/
structure GContract (R : Rules N Λ) (Rel : N → Rules N Λ) (E : Engine N Λ C)
    (CacheOK : C → Prop) : Prop where
  prop_conflict : ∀ {el n n' : N} {c : List Λ} {p u : Bool},
    E.Propagate el n (.conflict n' c p u) → Search.Refuted R c n
  prop_proceed : ∀ {el n n' : N} {p : Bool}, E.Propagate el n (.proceed n' p) → Steps R n n'
  hit : ∀ {K : C} {n : N} {h : List Λ}, CacheOK K → E.Lookup K n (some h) → Search.Refuted R h n
  ext_conflict : ∀ {n : N} {c : List Λ} {q : Bool}, E.Extend n (.conflict c q) → Search.Refuted R c n
  ext_split : ∀ {n : N} {cs : List (N × Bool)} {q : Bool},
    E.Extend n (.split cs false q) → R.Split n (cs.map Prod.fst)
  /-- A pure conflict in propagation refutes its start in the frame. -/
  pure_prop_conflict : ∀ {el n n' : N} {c : List Λ} {u : Bool},
    E.Propagate el n (.conflict n' c true u) → Search.Refuted (Rel el) c n
  /-- A pure conflict that is not marked refutes the node that propagation
  reached, in that node's own frame. -/
  cached_prop_conflict : ∀ {el n n' : N} {c : List Λ},
    E.Propagate el n (.conflict n' c true false) → Search.Refuted (Rel n') c n'
  /-- A pure propagation takes steps of the frame. -/
  pure_prop_proceed : ∀ {el n n' : N}, E.Propagate el n (.proceed n' true) → Steps (Rel el) n n'
  /-- A hit in a valid cache refutes the node in every frame. -/
  pure_hit : ∀ {K : C} {n : N} {h : List Λ}, CacheOK K → E.Lookup K n (some h) →
    ∀ b, Search.Refuted (Rel b) h n
  /-- A pure split conflict refutes the node in its own frame. -/
  pure_ext_conflict : ∀ {n : N} {c : List Λ}, E.Extend n (.conflict c true) → Search.Refuted (Rel n) c n
  /-- The branches of a pure loop that ran to the end form a split of the
  node's own frame. -/
  pure_ext_split : ∀ {n : N} {cs : List (N × Bool)},
    E.Extend n (.split cs false true) → (Rel n).Split n (cs.map Prod.fst)
  /-- A refutation in a node's own frame holds in every frame. -/
  self : ∀ {n : N} {D : List Λ} (b : N), Search.Refuted (Rel n) D n → Search.Refuted (Rel b) D n
  /-- Insertion keeps the cache valid for a node refuted in its own frame. -/
  insert : ∀ {K K' : C} {n : N} {d : List Λ}, CacheOK K → E.Insert K n d K' →
    Search.Refuted (Rel n) d n → CacheOK K'

/-- What a call guarantees: `Post`, and a pure unsat call refutes its node
in its frame. -/
structure GPost (R : Rules N Λ) (Rel : N → Rules N Λ) (CacheOK : C → Prop) (el : N)
    (st : St Λ C) (n : N) (o : Out Λ C) (p : Bool) : Prop where
  post : Post R CacheOK st n o
  pure : o.res = .unsat → p = true → Search.Refuted (Rel el) o.core n

/-- What the loop guarantees: `LoopPost`, purity only falls, and if no flag
is set and the loop stayed pure, the core refutes every child in the
frame. -/
structure GLoopPost (R : Rules N Λ) (Rel : N → Rules N Λ) (CacheOK : C → Prop) (el : N)
    (cs : List (N × Bool)) (a : Agg Λ C) (ap : Bool) (a' : Agg Λ C) (ap' : Bool) : Prop where
  loop : LoopPost R CacheOK cs a a'
  pureMono : ap' = true → ap = true
  pure : a'.sat = false → a'.cut = false → a'.unk = false → ap' = true →
    ∀ c ∈ cs, Search.Refuted (Rel el) a'.core c.1

theorem GPost.stop {R : Rules N Λ} {Rel : N → Rules N Λ} {CacheOK : C → Prop} {el : N}
    {st st' : St Λ C} {n : N} {r : Res} {p : Bool} (hr : r ≠ .unsat)
    (hK : CacheOK st'.cache) (hacc : st.acc ⊆ st'.acc) :
    GPost R Rel CacheOK el st n (.stop r st') p :=
  ⟨Post.stop hr hK hacc, fun h => absurd h hr⟩

theorem both {a b : Bool} : (a && b) = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem pure_of_unsat {ap q : Bool} {r : Res} (h : (ap && (decide (r ≠ .unsat) || q)) = true)
    (hr : r = .unsat) : q = true := by
  subst hr
  revert h
  cases ap <;> cases q <;> decide

/-- A skipped insertion keeps the cache, and a performed one keeps it valid
when the node is refuted in its own frame. -/
theorem Ins.cacheOK {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {ok : Bool} {K K' : C} {n : N}
    {d : List Λ} (h : Ins E ok K n d K') (hK : CacheOK K)
    (hr : ok = true → Search.Refuted (Rel n) d n) : CacheOK K' := by
  cases h with
  | ins hi => exact hC.insert hK hi (hr rfl)
  | skip => exact hK

theorem GLoopPost.refutes_full {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {el n : N} {cs : List (N × Bool)}
    {g q ap ap' : Bool} {a a' : Agg Λ C} (lp : GLoopPost R Rel CacheOK el cs a ap a' ap')
    (he : E.Extend n (.split cs g q)) (hv : a'.verdict g = .unsat) : Search.Refuted R a'.core n := by
  obtain ⟨hs, hc, hu, rfl⟩ := Agg.verdict_eq_unsat.mp hv
  refine .split (hC.ext_split he) fun c hmem => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  exact lp.loop.refuted hs hc hu x hx

theorem GLoopPost.refutes_rel {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {n : N} {cs : List (N × Bool)}
    {g ap ap' : Bool} {a a' : Agg Λ C} (lp : GLoopPost R Rel CacheOK n cs a ap a' ap')
    (he : E.Extend n (.split cs g true)) (hv : a'.verdict g = .unsat) (hap : ap' = true) :
    Search.Refuted (Rel n) a'.core n := by
  obtain ⟨hs, hc, hu, rfl⟩ := Agg.verdict_eq_unsat.mp hv
  refine .split (hC.pure_ext_split he) fun c hmem => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  exact lp.pure hs hc hu hap x hx

/-! ## Soundness of a call -/

mutual

/-- Every call meets `Post`, and a pure unsat call refutes its node in its
frame. -/
theorem GDfs.post {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {b : Nat} :
    {el : N} → {d : Nat} → {st : St Λ C} → {n : N} → {o : Out Λ C} → {p : Bool} →
    GDfs E b el d st n o p → CacheOK st.cache → GPost R Rel CacheOK el st n o p
  | _, _, _, _, _, _, .limit _, hK => GPost.stop (by decide) hK (List.subset_append_left _ _)
  | _, _, _, _, _, _, .raw, hK => GPost.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, _, _, .conflict hp hok hi, hK =>
      ⟨⟨hi.cacheOK hC hK fun h => by
          obtain ⟨rfl, rfl⟩ := hok h
          exact hC.cached_prop_conflict hp,
        List.subset_append_left _ _,
        fun _ => ⟨hC.prop_conflict hp, List.Subset.refl _, List.subset_append_right _ _⟩⟩,
       fun _ h => by
          subst h
          exact hC.pure_prop_conflict hp⟩
  | _, _, _, _, _, _, .satisfied _, hK => GPost.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, _, _, .hit hp hl, hK =>
      ⟨⟨hK, List.subset_append_left _ _,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (hC.hit hK hl), List.Subset.refl _,
          List.subset_append_right _ _⟩⟩,
       fun _ h => by
          subst h
          exact Refuted.steps (hC.pure_prop_proceed hp) (hC.pure_hit hK hl _)⟩
  | _, _, _, _, _, _, .cutoff _ _ _, hK => GPost.stop (by decide) hK (List.Subset.refl _)
  | _, _, _, _, _, _, .extConflict hp _ _ he hok hi, hK =>
      ⟨⟨hi.cacheOK hC hK fun h => by
          obtain rfl := hok h
          exact hC.pure_ext_conflict he,
        List.subset_append_left _ _,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (hC.ext_conflict he), List.Subset.refl _,
          List.subset_append_right _ _⟩⟩,
       fun _ h => by
          obtain ⟨rfl, rfl⟩ := both h
          exact Refuted.steps (hC.pure_prop_proceed hp) (hC.self _ (hC.pure_ext_conflict he))⟩
  | _, _, _, _, _, _, .extNone _ _ _ _, hK =>
      GPost.stop (Res.ite_ne_unsat _) hK (List.Subset.refl _)
  | _, _, _, _, _, _, .split _ _ _ _ hch hv, hK =>
      have lp := GChildren.post hC hch hK (List.nil_subset _)
      GPost.stop hv lp.loop.cache lp.loop.acc
  | _, _, _, _, _, _, .splitUnsat hp _ _ he hch hv hok hi, hK =>
      have lp := GChildren.post hC hch hK (List.nil_subset _)
      ⟨⟨hi.cacheOK hC lp.loop.cache fun h => by
          obtain ⟨rfl, rfl⟩ := hok h
          exact (lp.refutes_rel hC he hv rfl).mono lp.loop.core,
        lp.loop.acc,
        fun _ => ⟨Refuted.steps (hC.prop_proceed hp) (lp.refutes_full hC he hv), lp.loop.core,
          List.Subset.refl _⟩⟩,
       fun _ h => by
          obtain ⟨hpq, rfl⟩ := both h
          obtain ⟨rfl, rfl⟩ := both hpq
          exact Refuted.steps (hC.pure_prop_proceed hp) (hC.self _ (lp.refutes_rel hC he hv rfl))⟩
  | _, _, _, _, _, _, .splitLimit _ _ _ _ hch, hK =>
      have lp := GChildren.post hC hch hK (List.nil_subset _)
      GPost.stop (by decide) lp.loop.cache lp.loop.acc

/-- The loop over the children meets `GLoopPost`. -/
theorem GChildren.post {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {b : Nat} :
    {el : N} → {d : Nat} → {cs : List (N × Bool)} → {a : Agg Λ C} → {ap : Bool} →
    {a' : Agg Λ C} → {ap' : Bool} →
    GChildren E b el d cs a ap a' ap' → CacheOK a.st.cache → a.core ⊆ a.st.acc →
      GLoopPost R Rel CacheOK el cs a ap a' ap'
  | _, _, _, _, _, _, _, .nil, hK, hcore =>
      ⟨⟨hK, List.Subset.refl _, hcore, List.Subset.refl _, id, id,
        fun _ _ _ _ hc => nomatch hc⟩, id, fun _ _ _ _ _ hc => nomatch hc⟩
  | _, _, _, _, _, _, _, .sat hd hs, hK, hcore =>
      have po := GDfs.post hC hd hK
      ⟨⟨po.post.cache, po.post.acc,
        Agg.add_core_sub_acc hcore po.post.acc fun h =>
          List.Subset.trans (po.post.unsat h).2.1 (po.post.unsat h).2.2,
        Agg.core_sub_add _ _, Agg.add_cut, Agg.add_unk,
        fun h => nomatch h.symm.trans (Agg.add_sat hs)⟩,
       id, fun h => nomatch h.symm.trans (Agg.add_sat hs)⟩
  | _, _, _, _, _, _, _, .next hd hs htl, hK, hcore =>
      have po := GDfs.post hC hd hK
      have lp := GChildren.post hC htl po.post.cache
        (Agg.add_core_sub_acc hcore po.post.acc fun h =>
          List.Subset.trans (po.post.unsat h).2.1 (po.post.unsat h).2.2)
      ⟨⟨lp.loop.cache, List.Subset.trans po.post.acc lp.loop.acc, lp.loop.core,
        List.Subset.trans (Agg.core_sub_add _ _) lp.loop.coreMono,
        fun h => lp.loop.cut (Agg.add_cut h), fun h => lp.loop.unk (Agg.add_unk h),
        fun h1 h2 h3 c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · rcases Agg.add_cases hs with hcut | hunk | ⟨hu, hsub⟩
            · exact nomatch h2.symm.trans (lp.loop.cut hcut)
            · exact nomatch h3.symm.trans (lp.loop.unk hunk)
            · exact (po.post.unsat hu).1.mono (List.Subset.trans hsub lp.loop.coreMono)
          · exact lp.loop.refuted h1 h2 h3 c hc⟩,
       fun h => (both (lp.pureMono h)).1,
       fun h1 h2 h3 hap c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · rcases Agg.add_cases hs with hcut | hunk | ⟨hu, hsub⟩
            · exact nomatch h2.symm.trans (lp.loop.cut hcut)
            · exact nomatch h3.symm.trans (lp.loop.unk hunk)
            · exact (po.pure hu (pure_of_unsat (lp.pureMono hap) hu)).mono
                (List.Subset.trans hsub lp.loop.coreMono)
          · exact lp.pure h1 h2 h3 hap c hc⟩

end

/-! ## Soundness of `solve` -/

/-- The rounds of `solve` keep the cache valid, and an unsat round refutes
the root of the call with leaves `core ⊆ dep`. -/
theorem GSolve.post {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {b0 : N} {bs : List Nat}
    {st : St Λ C} {n : N} {o : Out Λ C} (h : GSolve E b0 bs st n o) (hK : CacheOK st.cache) :
    CacheOK o.st.cache ∧ (o.res = .unsat → Search.Refuted R o.core n ∧ o.core ⊆ o.dep) := by
  induction h with
  | stop => exact ⟨hK, fun h => by simp at h⟩
  | limit => exact ⟨hK, fun h => by simp at h⟩
  | done hd _ =>
      have po := (GDfs.post hC hd hK).post
      exact ⟨po.cache, fun hu => ⟨(po.unsat hu).1, (po.unsat hu).2.1⟩⟩
  | next hd _ hp _ ih =>
      have po := (GDfs.post hC hd hK).post
      obtain ⟨hK', hu⟩ := ih po.cache
      exact ⟨hK', fun h => ⟨Refuted.steps (hC.prop_proceed hp) (hu h).1, (hu h).2⟩⟩

/-- **Soundness.** When the guarded `solve` reports unsat, its dependency
refutes the root of the call. -/
theorem GSolve.unsat {R : Rules N Λ} {Rel : N → Rules N Λ} {E : Engine N Λ C}
    {CacheOK : C → Prop} (hC : GContract R Rel E CacheOK) {b0 : N} {bs : List Nat}
    {st : St Λ C} {n : N} {o : Out Λ C} (h : GSolve E b0 bs st n o) (hK : CacheOK st.cache)
    (hu : o.res = .unsat) : Search.Refuted R o.dep n :=
  have hp := (GSolve.post hC h hK).2 hu
  hp.1.mono hp.2

/-! ## The guarded engine refines `Search`

Dropping the flags maps every guarded run to a run of `Search`, where an
insertion may also be skipped. -/

def PropOut.forget : PropOut N Λ → Search.PropOut N Λ
  | .conflict n c _ _ => .conflict n c
  | .satisfied n => .satisfied n
  | .proceed n _ => .proceed n

def ExtOut.forget : ExtOut N Λ → Search.ExtOut N Λ
  | .conflict c _ => .conflict c
  | .none s => .none s
  | .split cs g _ => .split cs g

/-- The engine without flags and frames. -/
def Engine.forget (E : Engine N Λ C) : Search.Engine N Λ C where
  Propagate n o := ∃ el o', E.Propagate el n o' ∧ o'.forget = o
  Lookup := E.Lookup
  Insert K n d K' := K' = K ∨ E.Insert K n d K'
  Extend n o := ∃ o', E.Extend n o' ∧ o'.forget = o

theorem Ins.forget {E : Engine N Λ C} {ok : Bool} {K K' : C} {n : N} {d : List Λ} :
    Ins E ok K n d K' → E.forget.Insert K n d K'
  | .ins h => Or.inr h
  | .skip => Or.inl rfl

mutual

theorem GDfs.forget {E : Engine N Λ C} {b : Nat} :
    {el : N} → {d : Nat} → {st : St Λ C} → {n : N} → {o : Out Λ C} → {p : Bool} →
    GDfs E b el d st n o p → Search.Dfs E.forget b d st n o
  | _, _, _, _, _, _, .limit extra => .limit extra
  | _, _, _, _, _, _, .raw => .raw
  | _, _, _, _, _, _, .conflict hp _ hi => .conflict ⟨_, _, hp, rfl⟩ hi.forget
  | _, _, _, _, _, _, .satisfied hp => .satisfied ⟨_, _, hp, rfl⟩
  | _, _, _, _, _, _, .hit hp hl => .hit ⟨_, _, hp, rfl⟩ hl
  | _, _, _, _, _, _, .cutoff hp hl hb => .cutoff ⟨_, _, hp, rfl⟩ hl hb
  | _, _, _, _, _, _, .extConflict hp hl hb he _ hi =>
      .extConflict ⟨_, _, hp, rfl⟩ hl hb ⟨_, he, rfl⟩ hi.forget
  | _, _, _, _, _, _, .extNone hp hl hb he => .extNone ⟨_, _, hp, rfl⟩ hl hb ⟨_, he, rfl⟩
  | _, _, _, _, _, _, .split hp hl hb he hch hv =>
      .split ⟨_, _, hp, rfl⟩ hl hb ⟨_, he, rfl⟩ (GChildren.forget hch) hv
  | _, _, _, _, _, _, .splitUnsat hp hl hb he hch hv _ hi =>
      .splitUnsat ⟨_, _, hp, rfl⟩ hl hb ⟨_, he, rfl⟩ (GChildren.forget hch) hv hi.forget
  | _, _, _, _, _, _, .splitLimit hp hl hb he hch =>
      .splitLimit ⟨_, _, hp, rfl⟩ hl hb ⟨_, he, rfl⟩ (GChildren.forget hch)

theorem GChildren.forget {E : Engine N Λ C} {b : Nat} :
    {el : N} → {d : Nat} → {cs : List (N × Bool)} → {a : Agg Λ C} → {ap : Bool} →
    {a' : Agg Λ C} → {ap' : Bool} →
    GChildren E b el d cs a ap a' ap' → Search.Children E.forget b d cs a a'
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .sat hd hs => .sat (GDfs.forget hd) hs
  | _, _, _, _, _, _, _, .next hd hs htl => .next (GDfs.forget hd) hs (GChildren.forget htl)

end

theorem GSolve.forget {E : Engine N Λ C} {b0 : N} {bs : List Nat} {st : St Λ C} {n : N}
    {o : Out Λ C} (h : GSolve E b0 bs st n o) : Search.Solve E.forget bs st n o := by
  induction h with
  | stop => exact .stop
  | limit => exact .limit
  | done hd hr => exact .done hd.forget hr
  | next hd hr hp _ ih => exact .next hd.forget hr ⟨_, _, hp, rfl⟩ ih

/-! ## An example

Node 0 splits into 1 and 2. Node 1 conflicts on the leaf 10, and 2 steps to
1. The first child inserts its conflict, and the second propagates to 1 and
hits that entry. -/

namespace Example

def R : Rules Nat Nat where
  Step := fun n n' => n = 2 ∧ n' = 1
  Split := fun n cs => n = 0 ∧ cs = [1, 2]
  Conflict := fun n c => n = 1 ∧ c = [10]

/-- Every frame has the same rules. -/
def Rel : Nat → Rules Nat Nat := fun _ => R

/-- The entries of a valid cache are refuted. -/
def CacheOK (K : List (Nat × List Nat)) : Prop := ∀ e ∈ K, Search.Refuted R e.2 e.1

def E : Engine Nat Nat (List (Nat × List Nat)) where
  Propagate := fun _ n o =>
    (n = 0 ∧ o = .proceed 0 true) ∨ (n = 1 ∧ o = .conflict 1 [10] true false) ∨
      (n = 2 ∧ o = .proceed 1 true)
  Lookup := fun K n r => r = none ∨ ∃ h, r = some h ∧ (n, h) ∈ K
  Insert := fun K n d K' => K' = (n, d) :: K
  Extend := fun n o => n = 0 ∧ o = .split [(1, false), (2, false)] false true

theorem conflict_of {el n n' : Nat} {c : List Nat} {p u : Bool}
    (h : E.Propagate el n (.conflict n' c p u)) : Search.Refuted R c n := by
  rcases h with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
  exact .conflict ⟨rfl, rfl⟩ (List.Subset.refl _)

theorem steps_of {el n n' : Nat} {p : Bool} (h : E.Propagate el n (.proceed n' p)) :
    Steps R n n' := by
  rcases h with ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ <;> cases h
  · exact .refl _
  · exact .tail (.refl _) ⟨rfl, rfl⟩

theorem hit_of {K : List (Nat × List Nat)} {n : Nat} {h : List Nat} (hK : CacheOK K)
    (hl : E.Lookup K n (some h)) : Search.Refuted R h n := by
  rcases hl with hl | ⟨h', hl, hm⟩
  · cases hl
  · cases hl
    exact hK _ hm

theorem contract : GContract R Rel E CacheOK where
  prop_conflict := conflict_of
  prop_proceed := steps_of
  hit := hit_of
  ext_conflict := by
    rintro _ _ _ ⟨_, h⟩
    cases h
  ext_split := by
    rintro _ _ _ ⟨rfl, h⟩
    cases h
    exact ⟨rfl, rfl⟩
  pure_prop_conflict := conflict_of
  cached_prop_conflict := by
    rintro _ _ _ _ (⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩) <;> cases h
    exact .conflict ⟨rfl, rfl⟩ (List.Subset.refl _)
  pure_prop_proceed := steps_of
  pure_hit := fun hK hl _ => hit_of hK hl
  pure_ext_conflict := by
    rintro _ _ ⟨_, h⟩
    cases h
  pure_ext_split := by
    rintro _ _ ⟨rfl, h⟩
    cases h
    exact ⟨rfl, rfl⟩
  self := fun _ h => h
  insert := by
    rintro K K' n d hK rfl hr e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hr
    · exact hK e he

/-- The run of `solve` with the single depth bound 1. The second child hits
the entry that the first inserted, and the root inserts the join. -/
theorem run :
    ∃ o, GSolve E 0 [1] ⟨[], []⟩ 0 o ∧ o.res = .unsat ∧ o.dep = [10, 10] :=
  ⟨_, .done (.splitUnsat (ok := true) (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (by decide)
      ⟨rfl, rfl⟩
      (.next (.conflict (ok := true) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => ⟨rfl, rfl⟩)
          (.ins rfl)) (by decide)
        (.next (.hit (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr ⟨_, rfl, List.mem_cons_self⟩))
          (by decide) .nil))
      (by decide) (fun _ => ⟨rfl, rfl⟩) (.ins rfl)) (by decide), rfl, rfl⟩

/-- `solve` refutes the root with the leaves of the conflict, twice. -/
theorem refuted : Search.Refuted R [10, 10] 0 := by
  obtain ⟨o, h, hu, hd⟩ := run
  exact hd ▸ GSolve.unsat contract h (fun _ h => nomatch h) hu

end Example

end Guard

/-! ## Frames of nseq

The frame based at `el` trusts the visible facts of the node, the entries
that the log of the node adds to `el.log`, and the visible facts of `el`.
It does not trust the entries of `el.log`. -/

namespace Soundness

variable {α σ S C I Λ : Type}

theorem logInv_anti {V : Asg σ S C I} {D D' : List Λ} {log : List (SubstEntry σ S C Λ)}
    (hD : D ⊆ D') (h : LogInv V D' log) : LogInv V D log :=
  fun e he heD => h e he (List.Subset.trans heD hD)

theorem visWalk_anti [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {V : Asg σ S C I} {D D' : List Λ} {fs : List (DFact α σ S C I Λ)} (hD : D ⊆ D')
    (h : VisWalk T vis V D' fs) : VisWalk T vis V D fs :=
  fun f hf hv hfD => h f hf hv (List.Subset.trans hfD hD)

theorem relInv_anti [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {base : List (SubstEntry σ S C Λ)} {V : Asg σ S C I} {D D' : List Λ}
    {n : Node α σ S C I Λ} (hD : D ⊆ D') (h : RelInv T vis base V D' n) :
    RelInv T vis base V D n :=
  ⟨visWalk_anti hD h.1, h.2.imp fun _ hp => ⟨hp.1, logInv_anti hD hp.2⟩⟩

/-- The invariant of the frame based at `b`: the invariant relative to the
log of `b`, and the visible facts of `b` hold. -/
def FrameInv [EBA α σ] (T : Transitions α) (vis : Cstr α σ S C I → Prop)
    (b : Node α σ S C I Λ) (V : Asg σ S C I) (D : List Λ) (n : Node α σ S C I Λ) : Prop :=
  RelInv T vis b.log V D n ∧ VisWalk T vis V D b.fs

theorem frameInv_anti [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {b : Node α σ S C I Λ} {V : Asg σ S C I} {D D' : List Λ} {n : Node α σ S C I Λ}
    (hD : D ⊆ D') (h : FrameInv T vis b V D' n) : FrameInv T vis b V D n :=
  ⟨relInv_anti hD h.1, visWalk_anti hD h.2⟩

/-- A node meets the invariant of its own frame wherever it meets that of
some frame. -/
theorem frameInv_self [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {b n : Node α σ S C I Λ} {V : Asg σ S C I} {D : List Λ} (h : FrameInv T vis b V D n) :
    FrameInv T vis n V D n :=
  ⟨⟨h.1.1, [], rfl, LogInv.nil V D⟩, h.1.1⟩

/-- A step relative to the log of `b` is a step of the frame based at `b`,
so the rule lemmas of `RelInv` (`SoundnessRules.lean`) give steps of the
frame. -/
theorem step_frame_of_rel [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {b n n' : Node α σ S C I Λ}
    (h : (rules ks sem (RelInv T vis b.log)).Step n n') :
    (rules ks sem (FrameInv T vis b)).Step n n' :=
  fun V D hG hi => ⟨h V D hG hi.1, hi.2⟩

/-- A split relative to the log of `b` is a split of the frame. -/
theorem split_frame_of_rel [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {b n : Node α σ S C I Λ}
    {cs : List (Node α σ S C I Λ)} (h : (rules ks sem (RelInv T vis b.log)).Split n cs) :
    (rules ks sem (FrameInv T vis b)).Split n cs :=
  fun V D hG hi => (h V D hG hi.1).imp fun _ hc => ⟨hc.1, hc.2, hi.2⟩

/-- A refutation relative to the log of `b` holds in the frame. -/
theorem refuted_frame_of_rel [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {D : List Λ}
    {n : Node α σ S C I Λ} (b : Node α σ S C I Λ)
    (h : Search.Refuted (rules ks sem (RelInv T vis b.log)) D n) :
    Search.Refuted (rules ks sem (FrameInv T vis b)) D n :=
  (refuted_iff (Inv := FrameInv T vis b) fun hD hi => frameInv_anti hD hi).mpr
    fun _ hG hi => refuted_sound h hG hi.1

/-- In its own frame, a node is refuted iff it is refuted relative to its
own log. -/
theorem refuted_frame_iff_rel [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {D : List Λ}
    {n : Node α σ S C I Λ} :
    Search.Refuted (rules ks sem (FrameInv T vis n)) D n ↔
      Search.Refuted (rules ks sem (RelInv T vis n.log)) D n :=
  ⟨fun h => (refuted_iff (Inv := RelInv T vis n.log) fun hD hi => relInv_anti hD hi).mpr
      fun _ hG hi => refuted_sound h hG ⟨hi, hi.1⟩,
    refuted_frame_of_rel n⟩

/-- A refutation in a node's own frame holds in every frame. -/
theorem refuted_frame_self [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {D : List Λ}
    {n : Node α σ S C I Λ} (b : Node α σ S C I Λ)
    (h : Search.Refuted (rules ks sem (FrameInv T vis n)) D n) :
    Search.Refuted (rules ks sem (FrameInv T vis b)) D n :=
  (refuted_iff (Inv := FrameInv T vis b) fun hD hi => frameInv_anti hD hi).mpr
    fun _ hG hi => refuted_sound h hG (frameInv_self hi)

/-- The writes of the rules keep the invariant of a frame. -/
theorem frameInv_stable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    (T : Transitions α) {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    (b : Node α σ S C I Λ) : Stable T (FrameInv T vis b) where
  drop hsub h := ⟨(relInv_stable T hvis b.log).drop hsub h.1, h.2⟩
  branch hb h := ⟨(relInv_stable T hvis b.log).branch hb h.1, h.2⟩

/-! ## Reads in a frame

A frame reads the visible facts of the node and of its base. It reads the
log through `elim` if the elimination is the same without the entries of
the base log; the entries of an entailed root may be read too.
`ElimAvoids` is a syntactic form of this condition: every token that the
elimination looks up has an entry above the base, or none in the base. -/

/-- A frame reads the visible facts of the node. -/
theorem frame_entails_of_fact [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {b n : Node α σ S C I Λ}
    {c : Cstr α σ S C I} {df d : List Λ} (hf : (⟨c, df⟩ : DFact α σ S C I Λ) ∈ n.fs)
    (hv : vis c) (hd : df ⊆ d) : Entails ks sem (FrameInv T vis b) n d fun V => c.Holds T V :=
  fun _ _ _ hdD hi => hi.1.1 _ hf hv (List.Subset.trans hd hdD)

/-- A frame reads the visible facts of its base, which the node may have
dropped since: a stale view. -/
theorem frame_entails_of_base [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {b n : Node α σ S C I Λ}
    {c : Cstr α σ S C I} {df d : List Λ} (hf : (⟨c, df⟩ : DFact α σ S C I Λ) ∈ b.fs)
    (hv : vis c) (hd : df ⊆ d) : Entails ks sem (FrameInv T vis b) n d fun V => c.Holds T V :=
  fun _ _ _ hdD hi => hi.2 _ hf hv (List.Subset.trans hd hdD)

/-- A frame reads the log outside the log `mid` of its base: an
elimination is sound if it gives the same result without `mid`. -/
theorem frame_entails_elim [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {pre mid root : List (SubstEntry σ S C Λ)}
    (hroot : EntailedLog ks sem root) {b n : Node α σ S C I Λ} (hb : b.log = mid ++ root)
    (hpre : n.log = pre ++ b.log) (k : Nat) (w : Word σ S C)
    (hw : elim n.log k w = elim (pre ++ root) k w) :
    Entails ks sem (FrameInv T vis b) n (elim n.log k w).2
      fun V => evalW V (elim n.log k w).1 = evalW V w :=
  fun V D hG hdD hi => rel_entails_elim (T := T) (vis := vis) (pre := pre) (mid := mid)
    (root := root) (n := n) hroot (by rw [hpre, hb]) k w hw V D hG hdD
    (by rw [← hb]; exact hi.1)

/-- The elimination with fuel `k` of `w` avoids `mid`: every token of `w`
that has no entry in `pre` has none in `mid`, and the substitutes that it
reads avoid `mid` with fuel `k - 1`. -/
def ElimAvoids [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    (pre mid root : List (SubstEntry σ S C Λ)) : Nat → Word σ S C → Prop
  | 0, _ => True
  | k + 1, w => ∀ t ∈ w, (getSubst pre t = none → getSubst mid t = none) ∧
      ∀ e, getSubst (pre ++ root) t = some e → ElimAvoids pre mid root k e.repl

theorem getSubst_append [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    (l l' : List (SubstEntry σ S C Λ)) (t : Tok σ S C) :
    getSubst (l ++ l') t = (getSubst l t).or (getSubst l' t) := by
  unfold getSubst
  exact List.find?_append

theorem getSubst_avoids [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    {pre mid root : List (SubstEntry σ S C Λ)} {t : Tok σ S C}
    (h : getSubst pre t = none → getSubst mid t = none) :
    getSubst (pre ++ (mid ++ root)) t = getSubst (pre ++ root) t := by
  simp only [getSubst_append]
  cases hp : getSubst pre t with
  | none => rw [h hp] <;> rfl
  | some _ => rfl

theorem elimStep_congr [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    {log log' : List (SubstEntry σ S C Λ)} {k k' : Word σ S C → Word σ S C × List Λ}
    {t : Tok σ S C} (acc : Word σ S C × List Λ) (hs : getSubst log t = getSubst log' t)
    (hk : ∀ e, getSubst log' t = some e → k e.repl = k' e.repl) :
    elimStep log k t acc = elimStep log' k' t acc := by
  unfold elimStep
  rw [hs]
  cases he : getSubst log' t with
  | none => rfl
  | some e =>
    show ((k e.repl).1 ++ acc.1, e.dep ++ (k e.repl).2 ++ acc.2) =
      ((k' e.repl).1 ++ acc.1, e.dep ++ (k' e.repl).2 ++ acc.2)
    rw [hk e he]

/-- An elimination that avoids `mid` is the same without `mid`. -/
theorem elim_avoids [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    {pre mid root : List (SubstEntry σ S C Λ)} :
    ∀ (k : Nat) (w : Word σ S C), ElimAvoids pre mid root k w →
      elim (pre ++ (mid ++ root)) k w = elim (pre ++ root) k w
  | 0, _, _ => rfl
  | k + 1, w, h => by
    induction w with
    | nil => rfl
    | cons t w ih =>
      have ht := h t List.mem_cons_self
      have hw : ElimAvoids pre mid root (k + 1) w := fun t' ht' =>
        h t' (List.mem_cons_of_mem _ ht')
      show elimStep (pre ++ (mid ++ root)) (elim (pre ++ (mid ++ root)) k) t
          (elim (pre ++ (mid ++ root)) (k + 1) w) =
        elimStep (pre ++ root) (elim (pre ++ root) k) t (elim (pre ++ root) (k + 1) w)
      rw [ih hw]
      exact elimStep_congr _ (getSubst_avoids ht.1) fun e he => elim_avoids k e.repl (ht.2 e he)

/-- Every elimination avoids an empty `mid`. -/
theorem elimAvoids_nil [DecidableEq σ] [DecidableEq S] [DecidableEq C]
    (pre root : List (SubstEntry σ S C Λ)) :
    ∀ (k : Nat) (w : Word σ S C), ElimAvoids pre [] root k w
  | 0, _ => trivial
  | k + 1, _ => fun _ _ => ⟨fun _ => rfl, fun e _ => elimAvoids_nil pre root k e.repl⟩

/-- A frame reads an elimination that avoids the log of its base. -/
theorem frame_entails_elim_avoids [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {pre mid root : List (SubstEntry σ S C Λ)}
    (hroot : EntailedLog ks sem root) {b n : Node α σ S C I Λ} (hb : b.log = mid ++ root)
    (hpre : n.log = pre ++ b.log) (k : Nat) (w : Word σ S C)
    (ha : ElimAvoids pre mid root k w) :
    Entails ks sem (FrameInv T vis b) n (elim n.log k w).2
      fun V => evalW V (elim n.log k w).1 = evalW V w :=
  frame_entails_elim hroot hb hpre k w (by rw [hpre, hb]; exact elim_avoids k w ha)

/-- Eliminating a visible equation in a frame, through the log above its
base. -/
theorem frame_step_elimEq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {pre mid root : List (SubstEntry σ S C Λ)} (hroot : EntailedLog ks sem root)
    {b n : Node α σ S C I Λ} (hb : b.log = mid ++ root) (hpre : n.log = pre ++ b.log)
    {l r : Word σ S C} {d : List Λ} (hf : (⟨.eq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs)
    (hv : vis (.eq l r)) (k : Nat) (hl : ElimAvoids pre mid root k l)
    (hr : ElimAvoids pre mid root k r) :
    (rules ks sem (FrameInv T vis b)).Step n
      ⟨⟨.eq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteEq (l := l) (r := r) (frameInv_stable T hvis b)
    (frame_entails_of_fact hf hv (List.Subset.refl _))
    (frame_entails_elim_avoids hroot hb hpre k l hl)
    (frame_entails_elim_avoids hroot hb hpre k r hr)

/-- Eliminating a visible disequation in a frame, as `frame_step_elimEq`. -/
theorem frame_step_elimNeq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {pre mid root : List (SubstEntry σ S C Λ)} (hroot : EntailedLog ks sem root)
    {b n : Node α σ S C I Λ} (hb : b.log = mid ++ root) (hpre : n.log = pre ++ b.log)
    {l r : Word σ S C} {d : List Λ} (hf : (⟨.neq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs)
    (hv : vis (.neq l r)) (k : Nat) (hl : ElimAvoids pre mid root k l)
    (hr : ElimAvoids pre mid root k r) :
    (rules ks sem (FrameInv T vis b)).Step n
      ⟨⟨.neq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteNeq (l := l) (r := r) (frameInv_stable T hvis b)
    (frame_entails_of_fact hf hv (List.Subset.refl _))
    (frame_entails_elim_avoids hroot hb hpre k l hl)
    (frame_entails_elim_avoids hroot hb hpre k r hr)

/-! ## The nseq contract -/

/-- What the guarded engine must guarantee, in terms of nseq. The fields of
`NContract` stay, except that an insertion only needs to cover the node:
the guards discharge the refutation. The pure outcomes stay inside the
frame of the call, and a pure conflict that is not marked refutes the node
that propagation reached, relative to its own log. -/
structure NGContract [EBA α σ] (T : Transitions α) (ks : List (Skolem σ S C I))
    (sem : Λ → Asg σ S C I → Prop) (vis : Cstr α σ S C I → Prop)
    (E : Guard.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))) : Prop where
  prop_conflict : ∀ {el n n' : Node α σ S C I Λ} {c : List Λ} {p u : Bool},
    E.Propagate el n (.conflict n' c p u) → Search.Refuted (rules ks sem (FullInv T)) c n
  prop_proceed : ∀ {el n n' : Node α σ S C I Λ} {p : Bool},
    E.Propagate el n (.proceed n' p) → Search.Steps (rules ks sem (FullInv T)) n n'
  lookup : ∀ {K : List (Entry α σ S C I Λ)} {n : Node α σ S C I Λ} {h : List Λ},
    E.Lookup K n (some h) → Hit vis K n h
  /-- Every entry that an insertion adds covers the node, and its
  dependency contains the core. -/
  insert : ∀ {K K' : List (Entry α σ S C I Λ)} {n : Node α σ S C I Λ} {d : List Λ},
    E.Insert K n d K' → ∀ e ∈ K', e ∈ K ∨ (d ⊆ e.dep ∧ e.Covers vis n)
  ext_conflict : ∀ {n : Node α σ S C I Λ} {c : List Λ} {q : Bool},
    E.Extend n (.conflict c q) → Search.Refuted (rules ks sem (FullInv T)) c n
  ext_split : ∀ {n : Node α σ S C I Λ} {cs : List (Node α σ S C I Λ × Bool)} {q : Bool},
    E.Extend n (.split cs false q) → (rules ks sem (FullInv T)).Split n (cs.map Prod.fst)
  pure_prop_conflict : ∀ {el n n' : Node α σ S C I Λ} {c : List Λ} {u : Bool},
    E.Propagate el n (.conflict n' c true u) →
      Search.Refuted (rules ks sem (FrameInv T vis el)) c n
  cached_prop_conflict : ∀ {el n n' : Node α σ S C I Λ} {c : List Λ},
    E.Propagate el n (.conflict n' c true false) →
      Search.Refuted (rules ks sem (RelInv T vis n'.log)) c n'
  pure_prop_proceed : ∀ {el n n' : Node α σ S C I Λ},
    E.Propagate el n (.proceed n' true) → Search.Steps (rules ks sem (FrameInv T vis el)) n n'
  pure_ext_conflict : ∀ {n : Node α σ S C I Λ} {c : List Λ},
    E.Extend n (.conflict c true) → Search.Refuted (rules ks sem (RelInv T vis n.log)) c n
  pure_ext_split : ∀ {n : Node α σ S C I Λ} {cs : List (Node α σ S C I Λ × Bool)},
    E.Extend n (.split cs false true) →
      (rules ks sem (RelInv T vis n.log)).Split n (cs.map Prod.fst)

/-- The nseq contract gives the contract of the guarded engine, for the
rules of the frames and the valid caches. -/
theorem NGContract.contract [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Guard.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hC : NGContract T ks sem vis E) :
    Guard.GContract (rules ks sem (FullInv T)) (fun b => rules ks sem (FrameInv T vis b)) E
      (CacheOK T ks sem) where
  prop_conflict := hC.prop_conflict
  prop_proceed := hC.prop_proceed
  hit := fun hK hl =>
    .conflict (hit_conflict (Inv := FullInv T) (fun _ _ _ hi f hf _ hfD => hi.walk f hf hfD) hK
      (hC.lookup hl)) (List.Subset.refl _)
  ext_conflict := hC.ext_conflict
  ext_split := hC.ext_split
  pure_prop_conflict := hC.pure_prop_conflict
  cached_prop_conflict := fun h => refuted_frame_iff_rel.mpr (hC.cached_prop_conflict h)
  pure_prop_proceed := hC.pure_prop_proceed
  pure_hit := fun hK hl b =>
    .conflict (hit_conflict (Inv := FrameInv T vis b) (fun _ _ _ hi => hi.1.1) hK
      (hC.lookup hl)) (List.Subset.refl _)
  pure_ext_conflict := fun h => refuted_frame_iff_rel.mpr (hC.pure_ext_conflict h)
  pure_ext_split := fun h => split_frame_of_rel (hC.pure_ext_split h)
  self := fun b h => refuted_frame_self b h
  insert := fun hK hi hr e he => (hC.insert hi e he).elim (hK e) fun h =>
    valid_of_rel ((refuted_frame_iff_rel.mp hr).mono h.1) h.2

/-- When the guarded `solve` reports unsat from a valid cache at an entailed
root, no valuation that meets the skolem definitions satisfies its
dependency. -/
theorem gsolve_sound [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Guard.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hC : NGContract T ks sem vis E) {b0 : Node α σ S C I Λ} {bs : List Nat}
    {st : Search.St Λ (List (Entry α σ S C I Λ))} {n : Node α σ S C I Λ}
    {o : Search.Out Λ (List (Entry α σ S C I Λ))} (h : Guard.GSolve E b0 bs st n o)
    (hK : CacheOK T ks sem st.cache) (hu : o.res = .unsat) (hroot : RootOK T ks sem n)
    {V : Asg σ S C I} (hk : SkSat ks V) : ¬SatDeps sem V o.dep :=
  fun hd => refuted_sound (Guard.GSolve.unsat hC.contract h hK hu) ⟨hk, hd⟩ (hroot.inv ⟨hk, hd⟩)

/-- **Soundness of the guarded nseq search.** When the guarded `solve`
reports unsat, starting with an empty cache at a root whose facts and log
entries are entailed, no valuation satisfies its dependency: the conflict
clause is valid. The assumptions are those of `solve_valid`; the
insertions need not be refuted. -/
theorem gsolve_valid [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {vis : Cstr α σ S C I → Prop}
    {E : Guard.Engine (Node α σ S C I Λ) Λ (List (Entry α σ S C I Λ))}
    (hw : SkWellOrdered ks) (hC : NGContract T ks sem vis E) {b0 : Node α σ S C I Λ}
    {bs : List Nat} {acc : List Λ} {n : Node α σ S C I Λ}
    {o : Search.Out Λ (List (Entry α σ S C I Λ))} (h : Guard.GSolve E b0 bs ⟨[], acc⟩ n o)
    (hu : o.res = .unsat) (hroot : RootOK T ks sem n)
    (hlit : ∀ ℓ ∈ o.dep, ReadsOnly (IsBase ks) (sem ℓ)) (V : Asg σ S C I) :
    ¬SatDeps sem V o.dep := by
  intro hd
  obtain ⟨_, hk, hd'⟩ := satDeps_skExt hw hlit hd
  exact gsolve_sound hC h (cacheOK_nil T ks sem) hu hroot hk hd'

/-! ## K3, K4 and K5 under the guards -/

namespace K3

/-- With the log entry above the base, the read is in the frame: `node` is
refuted in the frame based at `b`, whose log is empty. -/
theorem frame_pure [DecidableEq σ] [EBA α σ] (T : Transitions α)
    {vis : Cstr α σ Nat Nat Nat → Prop} (hvis : VisClosed vis) (hv : vis (.neq [.var 0] []))
    (hv' : vis (.neq [] [])) (sem : Nat → Asg σ Nat Nat Nat → Prop)
    {b : Node α σ Nat Nat Nat Nat} (hb : b.log = []) :
    Search.Refuted (rules [] sem (FrameInv T vis b)) [] (node α σ) :=
  .step (frame_step_elimNeq (T := T) (ks := []) (sem := sem) (b := b) (n := node α σ)
      (pre := [logEntry σ]) (mid := []) (root := []) (l := [.var 0]) (r := []) (d := []) hvis
      (fun _ he => absurd he List.not_mem_nil) hb (by rw [hb] <;> rfl) List.mem_cons_self hv 1
      (elimAvoids_nil _ _ 1 _) (elimAvoids_nil _ _ 1 _))
    (.conflict (fun _ _ _ _ hi => hi.1.1 _ List.mem_cons_self hv' (List.nil_subset _) rfl)
      (List.Subset.refl _))

/-- `elimNode` stores the conflict `ε ≠ ε`, so it is refuted relative to
its own log. -/
theorem stored [EBA α σ] (T : Transitions α) {vis : Cstr α σ Nat Nat Nat → Prop}
    (hv' : vis (.neq [] [])) (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    Search.Refuted (rules [] sem (RelInv T vis (elimNode α σ).log)) [] (elimNode α σ) :=
  .conflict (fun _ _ _ _ hi => hi.1 _ List.mem_cons_self hv' (List.nil_subset _) rfl)
    (List.Subset.refl _)

/-- In the frame of `node` itself, the read reaches the base log. -/
theorem not_avoids [DecidableEq σ] :
    ¬ElimAvoids ([] : List (SubstEntry σ Nat Nat Nat)) [logEntry σ] [] 1 [.var 0] :=
  fun h =>
    have e : getSubst [logEntry σ] (.var 0) = some (logEntry σ) := rfl
    nomatch e.symm.trans ((h _ List.mem_cons_self).1 rfl)

/-- **K3 under the guards.** If the log entry was pushed in the current
scope, the read is pure, and the node that propagation reaches stores the
conflict, so its entry is valid. If the entry is in the base log, as in
the frame of `node` itself, `node` is not refuted in the frame, and the
read does not avoid the base log: `get_subst` counts it. -/
theorem guarded [DecidableEq σ] [EBA α σ] (T : Transitions α)
    {vis : Cstr α σ Nat Nat Nat → Prop} (hvis : VisClosed vis) (hv : vis (.neq [.var 0] []))
    (hv' : vis (.neq [] [])) (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    Search.Refuted (rules [] sem (FrameInv T vis (bare α σ))) [] (node α σ) ∧
      Search.Refuted (rules [] sem (RelInv T vis (elimNode α σ).log)) [] (elimNode α σ) ∧
      ¬Search.Refuted (rules [] sem (FrameInv T vis (node α σ))) [] (node α σ) ∧
      ¬ElimAvoids ([] : List (SubstEntry σ Nat Nat Nat)) [logEntry σ] [] 1 [.var 0] :=
  ⟨frame_pure (b := bare α σ) T hvis hv hv' sem rfl, stored T hv' sem,
    fun hr => not_rel T vis sem a (refuted_frame_iff_rel.mp hr), not_avoids⟩

end K3

namespace K4

/-- **K4 under the guards.** The conflict refutes `pre` in every frame, so
it is pure, but `post`, which propagation reached, is not refuted in its
own frame: the conflict must be marked. -/
theorem guarded [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    (hv : vis (.eq [.ch (.cvar 0), .var 0] [.ch (.cvar 1), .var 1])) {a b : σ} (hab : a ≠ b)
    (el : Node α σ Nat Nat Nat Nat) :
    Search.Refuted (rules [] litSem (FrameInv T vis el)) [0] (pre α σ) ∧
      ¬Search.Refuted (rules [] litSem (FrameInv T vis (post α σ))) [0] (post α σ) :=
  ⟨refuted_frame_self el (refuted_frame_iff_rel.mpr (pre_rel T [] vis hv)),
    fun hr => post_not_rel T vis hab (refuted_frame_iff_rel.mp hr)⟩

end K4

/-! ### K5: stale views

The node `child` holds no facts and the log entry `x₀ := ε` of the current
scope. The fact `x₀ ≠ ε` stands for a membership that the current scope
removed, and that a stale view still reads. The base `K3.bare` of the
frame holds it. -/

namespace K5

/-- No facts, and the log entry `x₀ := ε`. -/
def child (α σ : Type) : Node α σ Nat Nat Nat Nat := ⟨[], [K3.logEntry σ]⟩

/-- No facts and an empty log. -/
def empty (α σ : Type) : Node α σ Nat Nat Nat Nat := ⟨[], []⟩

/-- Every string variable is `ε`. -/
def V₂ (a : σ) : Asg σ Nat Nat Nat := ⟨fun _ => [], fun _ => a, fun _ => 0⟩

/-- The read of the base and the log entry refute `child` in the frame. -/
theorem frame_pure [EBA α σ] (T : Transitions α) {vis : Cstr α σ Nat Nat Nat → Prop}
    (hv : vis (.neq [.var 0] [])) (sem : Nat → Asg σ Nat Nat Nat → Prop) :
    Search.Refuted (rules [] sem (FrameInv T vis (K3.bare α σ))) [] (child α σ) :=
  .conflict (fun V _ _ _ hi => by
      obtain ⟨⟨-, pre, hl, hp⟩, hb⟩ := hi
      obtain rfl : pre = [K3.logEntry σ] := (List.append_nil pre).symm.trans hl.symm
      exact hb _ List.mem_cons_self hv (List.nil_subset _)
        ((evalW_singleton V (.var 0)).trans (hp _ List.mem_cons_self (List.nil_subset _)).symm))
    (List.Subset.refl _)

/-- `child` is not refuted relative to its own log. -/
theorem not_rel [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    ¬Search.Refuted (rules [] sem (RelInv T vis (child α σ).log)) [] (child α σ) :=
  fun hr => refuted_sound hr (good_nil sem (K3.V₀ a))
    ⟨fun _ hf => absurd hf List.not_mem_nil, [], rfl, LogInv.nil _ _⟩

/-- If the base does not hold the fact, `child` is not refuted in the
frame. -/
theorem counted [EBA α σ] (T : Transitions α) (vis : Cstr α σ Nat Nat Nat → Prop)
    (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    ¬Search.Refuted (rules [] sem (FrameInv T vis (empty α σ))) [] (child α σ) :=
  fun hr => refuted_sound hr (good_nil sem (V₂ a))
    ⟨⟨fun _ hf => absurd hf List.not_mem_nil, [K3.logEntry σ], rfl, fun e he _ => by
        rcases List.mem_singleton.mp he with rfl
        rfl⟩,
      fun _ hf => absurd hf List.not_mem_nil⟩

/-- **K5 under the guards.** A stale view of a membership that the current
scope removed is pure, since the base holds the membership, but `child` is
not refuted in its own frame: `account_stale_views` marks the conflict. If
an outer scope removed the membership, the base does not hold it either,
and the read is not in the frame: `account_stale_views` counts it. -/
theorem guarded [EBA α σ] (T : Transitions α) {vis : Cstr α σ Nat Nat Nat → Prop}
    (hv : vis (.neq [.var 0] [])) (sem : Nat → Asg σ Nat Nat Nat → Prop) (a : σ) :
    Search.Refuted (rules [] sem (FrameInv T vis (K3.bare α σ))) [] (child α σ) ∧
      ¬Search.Refuted (rules [] sem (RelInv T vis (child α σ).log)) [] (child α σ) ∧
      ¬Search.Refuted (rules [] sem (FrameInv T vis (empty α σ))) [] (child α σ) :=
  ⟨frame_pure T hv sem, not_rel T vis sem a, counted T vis sem a⟩

end K5

end Soundness
end Z3SeqProofs.NSeq
