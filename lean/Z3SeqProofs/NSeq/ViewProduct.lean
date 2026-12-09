import Z3SeqProofs.NSeq.Constraint

/-!
# The view product

The mem facet refutes the memberships of a variable `x` with the product of
their views (`view_witness::check`, `seq_view_witness.cpp:503-550`). All the
views of `x` hold of the one value `⟦x⟧`, so if no word satisfies all of
them, the memberships conflict. `product_nonempty`
(`seq_view_witness.cpp:179-481`) decides this by searching tuples of states,
one state per view, and `minimize_core` (484-501) shrinks the conflict.
`seq::monadic` runs the same search over light-Antimirov views.

This module proves that the refutations of this search are sound, in either
mode.

* `View.root`, `View.target` and `View.withRoot` expose the structure of a
  view. `View.holds_nil`, `View.holds_append`, `View.holds_step`,
  `View.live_split` and `View.holds_cons` give its semantics on a split
  word. They are the mode-generic forms of the lemmas of `Reach.lean` that
  `mem_split` and the product use.
* `StepAll` is one step of the product on a character: every view moves
  along a cofactor whose guard admits the character to a target other than
  `∅`. An `EmptyCert` is a set of tuples that is closed under `StepAll` and
  none of whose tuples accepts the empty word. No word satisfies a tuple of
  such a set (`viewsEmpty_of_cert`).
* `productDFS` is the search. It pops a tuple, rejects it if `is_accept`
  says so, pushes the children that it has not visited, and answers empty
  when the stack is empty. Its visited tuples then form an `EmptyCert`
  (`productDFS_sound`), so `productCheck` refutes soundly
  (`productCheck_sound`, `product_refutes`).
* `minimizeCore` is `minimize_core`. It keeps an empty sub-product
  (`minimizeCore_spec`), so the core of a refutation is a conflict of the
  walk (`WalkInv.product_conflict`).

What the proofs assume of the C++ (the hypotheses of `productCheck_sound`):

* `SuccComplete`: the children of a tuple include every `StepAll`
  successor. `enumerate` prunes a combination of cofactors only when
  `guard_set::eval` finds the conjunction of their guards unsatisfiable.
  `sweep` relies on `interval_cofactors` covering exactly the characters of
  the guards whose targets are not `∅`. Both skip `∅` targets. A search
  that gives up (on `inner_limit`, or on an undecided guard) answers
  undecided.
* `NullSound`: `nullable` answers `l_false` only for states that are not
  nullable (`isAccept_sound`).
* Reach views do not target `∅`. Such a view holds of every word that leads
  to `∅`, which the search skips, so the search would refute it wrongly.
  The solver targets only live states (`mem_split::commit_next`,
  `seq_monadic.cpp:446-461`), and those are never `∅` (`GReach.ne_bot`);
  the hypothesis records this invariant.

Modelling choices:

* A tuple is a list of views. The C++ stores only the states, because the
  kind and the target of each position are fixed. The visited set holds
  exact tuples, as `fill_key` does.
* The pre-passes (`n == 0`, the compact witness) only ever answer
  non-empty. `check` reuses only non-empty answers from its cache. Neither
  affects the soundness of a refutation, so both are left out.
* The search starts from the deduplicated views (`dedup_views`). A sub-list
  of the views that no word satisfies refutes them all.
-/
namespace Z3SeqProofs.NSeq

variable {α σ : Type}

/-! ## The structure of a view -/

/-- The cofactors that the views of mode `m` step with. -/
def Transitions.cofs (T : Transitions α) : Mode → RE α → List (α × RE α)
  | .brz => T.brz
  | .lant => T.lant

namespace View

variable {m : Mode}

/-- The state of a view (`m_state`). -/
def root : View α m → RE α
  | .memb q => q
  | .reach q _ => q

/-- The target of a reach view (`m_target`), none for a membership view. -/
def target : View α m → Option (RE α)
  | .memb _ => none
  | .reach _ t => some t

/-- The view in state `s`. The search moves a view by replacing its state;
its kind and target stay. -/
def withRoot : View α m → RE α → View α m
  | .memb _, s => .memb s
  | .reach _ t, s => .reach s t

/-- The view accepts in its state (`is_accept`): a membership view if the
state is nullable, a reach view if the state is the target. -/
def AcceptsNil : View α m → Prop
  | .memb q => null q = true
  | .reach q t => q = t

theorem root_withRoot (v : View α m) (s : RE α) : (v.withRoot s).root = s := by
  cases v <;> rfl

theorem target_withRoot (v : View α m) (s : RE α) : (v.withRoot s).target = v.target := by
  cases v <;> rfl

theorem withRoot_root (v : View α m) : v.withRoot v.root = v := by
  cases v <;> rfl

end View

/-- The accepting states of the live search of a view with target `t`
(`seq_regex_live.cpp:108-113`): the nullable states for a membership view,
the target for a reach view. -/
def accOf : Option (RE α) → RE α → Prop
  | none => fun s => null s = true
  | some t => fun s => s = t

/-! ## A view on a split word -/

section Holds
variable [EBA α σ]

/-- A view holds of the empty word iff it accepts in its state. -/
theorem View.holds_nil (T : Transitions α) {m : Mode} (v : View α m) :
    v.Holds T ([] : List σ) ↔ v.AcceptsNil := by
  cases v with
  | memb q => exact (View.holds_memb T q []).trans (null_correct q).symm
  | reach q t =>
    cases m with
    | brz => exact Iff.rfl
    | lant =>
      constructor
      · intro h
        cases h
        exact rfl
      · intro h
        have e : q = t := h
        subst e
        exact ReachA.nil q

/-- Theorem [View], for every kind and mode: a view holds of `u ++ w` iff
`u` leads its state to a state `s` from which the view holds of `w`. -/
theorem View.holds_append {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    (v : View α m) (u w : List σ) :
    v.Holds T (u ++ w) ↔
      ∃ s, (View.reach v.root s : View α m).Holds T u ∧ (v.withRoot s).Holds T w := by
  cases m with
  | brz =>
    cases v with
    | memb q =>
      constructor
      · intro h
        have h' : L q (u ++ w) := h
        exact ⟨stepWord T.brz q u, rfl,
          (stepWord_correct hT.brz.sound hT.brz.complete q u w).mpr h'⟩
      · rintro ⟨s, hs, hl⟩
        have e : stepWord T.brz q u = s := hs
        subst e
        exact (stepWord_correct hT.brz.sound hT.brz.complete q u w).mp hl
    | reach q t =>
      constructor
      · intro h
        have h' : ReachB T.brz q (u ++ w) t := h
        exact ⟨stepWord T.brz q u, rfl, reachB_append.mp h'⟩
      · rintro ⟨s, hs, hl⟩
        have e : stepWord T.brz q u = s := hs
        subst e
        exact reachB_append.mpr hl
  | lant =>
    cases v with
    | memb q => exact viewA hT.soundA hT.completeA q u w
    | reach q t =>
      constructor
      · intro h
        exact ReachA.split q u h
      · rintro ⟨s, h1, h2⟩
        exact ReachA.append h1 h2

/-- A Brzozowski view steps on a character by `live_states::step`. -/
theorem View.holds_step {T : Transitions α} (hT : T.Contract (σ := σ)) (v : View α .brz)
    (a : σ) (u : List σ) :
    v.Holds T (a :: u) ↔ (v.withRoot (step T.brz v.root a)).Holds T u := by
  cases v with
  | memb q => exact (step_correct hT.brz.sound hT.brz.complete q a u).symm
  | reach q t => exact Iff.rfl

end Holds

/-! ## Light-Antimirov paths and `∅` -/

section Bot
variable [EBA α σ]

/-- A light-Antimirov path from `∅` stays in `∅`. -/
theorem ReachA.bot_target {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) {q t : RE α}
    {u : List σ} (h : ReachA cofs q u t) (hq : q = .bot) : t = .bot := by
  induction h with
  | nil => exact hq
  | cons hcm _ _ _ =>
    subst hq
    have hb : cofs .bot = [] := hbot
    rw [hb] at hcm
    exact (List.not_mem_nil hcm).elim

/-- A light-Antimirov path to a state other than `∅` is a path of the
search graph: no state on it is `∅` either. -/
theorem greach_of_reachA_target {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs)
    {q t : RE α} {u : List σ} (h : ReachA cofs q u t) (ht : t ≠ .bot) : GReach cofs q t := by
  induction h with
  | nil r => exact .refl r
  | cons hcm _ hr ih =>
    exact .cons ⟨_, hcm, rfl, fun hb => ht (ReachA.bot_target hbot hr hb)⟩ (ih ht)

/-- A light-Antimirov reach view on `u ++ v` splits at a live state. -/
theorem live_split_reachA {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) {q t : RE α}
    (ht : t ≠ .bot) {u v : List σ} (h : ReachA cofs q (u ++ v) t) :
    ∃ s, ReachA cofs q u s ∧ LiveFor cofs (· = t) q s ∧ ReachA cofs s v t := by
  obtain ⟨s, h1, h2⟩ := ReachA.split q u h
  have hs : s ≠ .bot := fun hb => ht (ReachA.bot_target hbot h2 hb)
  exact ⟨s, h1, ⟨greach_of_reachA_target hbot h1 hs, t, greach_of_reachA_target hbot h2 ht, rfl⟩,
    h2⟩

end Bot

/-! ## Splitting a view

These hold of views whose target is not `∅`. -/

section Split
variable [EBA α σ]

/-- `mem_split` on a view: a view on `u ++ w` splits at a state `s` that is
live for it. `u` leads the state of the view to `s`, and the view holds of
`w` from `s`. -/
theorem View.live_split {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    (v : View α m) (ht : v.target ≠ some .bot) {u w : List σ} (h : v.Holds T (u ++ w)) :
    ∃ s, (View.reach v.root s : View α m).Holds T u ∧
      LiveFor (T.cofs m) (accOf v.target) v.root s ∧ (v.withRoot s).Holds T w := by
  cases m with
  | brz =>
    cases v with
    | memb q =>
      have h' : L q (u ++ w) := h
      obtain ⟨s, hr, hl, hs⟩ :=
        live_split_mem hT.brz.sound hT.brz.complete (acc := accOf none) (fun _ hn => hn) h'
      exact ⟨s, hr, hl, hs⟩
    | reach q t =>
      have htb : t ≠ .bot := fun hb => ht (congrArg some hb)
      have h' : ReachB T.brz q (u ++ w) t := h
      obtain ⟨s, hr, hl, hs⟩ := live_split_reach hT.brz.botSink htb h'
      exact ⟨s, hr, hl, hs⟩
  | lant =>
    cases v with
    | memb q =>
      have h' : L q (u ++ w) := h
      obtain ⟨s, hr, hl, hs⟩ :=
        live_split_memA hT.soundA hT.completeA (acc := accOf none) (fun _ hn => hn) h'
      exact ⟨s, hr, hl, hs⟩
    | reach q t =>
      have htb : t ≠ .bot := fun hb => ht (congrArg some hb)
      have h' : ReachA T.lant q (u ++ w) t := h
      obtain ⟨s, hr, hl, hs⟩ := live_split_reachA hT.botSinkA htb h'
      exact ⟨s, hr, hl, hs⟩

/-- A view in state `∅` holds of no word. -/
theorem View.not_holds_bot {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    (v : View α m) (ht : v.target ≠ some .bot) (hr : v.root = .bot) (u : List σ) :
    ¬ v.Holds T u := by
  intro h
  cases v with
  | memb q =>
    have e : q = .bot := hr
    subst e
    have h' : L (RE.bot : RE α) u := (View.holds_memb T _ u).mp h
    exact h'
  | reach q t =>
    have e : q = .bot := hr
    subst e
    have htb : t ≠ .bot := fun hb => ht (congrArg some hb)
    cases m with
    | brz =>
      have h' : stepWord T.brz .bot u = t := h
      rw [stepWord_bot hT.brz.botSink u] at h'
      exact htb h'.symm
    | lant =>
      have h' : ReachA T.lant .bot u t := h
      exact htb (ReachA.bot_target hT.botSinkA h' rfl)

/-- A view that holds of `a :: u` moves along a cofactor whose guard admits
`a`, to a state other than `∅` from which it holds of `u`. -/
theorem View.holds_cons {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    (v : View α m) (ht : v.target ≠ some .bot) {a : σ} {u : List σ} (h : v.Holds T (a :: u)) :
    ∃ c ∈ T.cofs m v.root, EBA.models c.1 a = true ∧ c.2 ≠ .bot ∧
      (v.withRoot c.2).Holds T u := by
  cases m with
  | brz =>
    cases v with
    | memb q =>
      have h' : L q (a :: u) := h
      obtain ⟨c, hcm, hca, hcl⟩ := char_split_mem_exhaustive hT.brz.complete h'
      exact ⟨c, hcm, hca, hT.brz.noBot q c hcm, hcl⟩
    | reach q t =>
      have htb : t ≠ .bot := fun hb => ht (congrArg some hb)
      have h' : ReachB T.brz q (a :: u) t := h
      obtain ⟨c, hcm, hca, hcr⟩ := char_split_reach_exhaustive hT.brz.botSink htb h'
      exact ⟨c, hcm, hca, hT.brz.noBot q c hcm, hcr⟩
  | lant =>
    cases v with
    | memb q =>
      have h' : L q (a :: u) := h
      obtain ⟨c, hcm, hca, hcl⟩ := hT.completeA q a u h'
      refine ⟨c, hcm, hca, fun hb => ?_, hcl⟩
      rw [hb] at hcl
      exact hcl
    | reach q t =>
      have htb : t ≠ .bot := fun hb => ht (congrArg some hb)
      have h' : ReachA T.lant q (a :: u) t := h
      cases h' with
      | cons hcm hca hr =>
        exact ⟨_, hcm, hca, fun hb => htb (ReachA.bot_target hT.botSinkA hr hb), hr⟩

end Split

/-! ## Empty products

A tuple of views is a state of the product. A word satisfies a tuple if it
satisfies each of its views. -/

section Product
variable [EBA α σ]

/-- One step of the product on the character `a`: each view of `vs` moves
along a cofactor of its state whose guard admits `a`, to a state other than
`∅`, which gives the views `ws`. -/
inductive StepAll {m : Mode} (cofs : RE α → List (α × RE α)) (a : σ) :
    List (View α m) → List (View α m) → Prop
  | nil : StepAll cofs a [] []
  | cons {v : View α m} {vs ws : List (View α m)} {c : α × RE α} :
      c ∈ cofs v.root → EBA.models c.1 a = true → c.2 ≠ .bot → StepAll cofs a vs ws →
      StepAll cofs a (v :: vs) (v.withRoot c.2 :: ws)

/-- A tuple that holds of `a :: u` steps on `a` to a tuple that holds of
`u`. -/
theorem exists_stepAll {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode} (a : σ)
    (u : List σ) :
    ∀ vs : List (View α m), (∀ v ∈ vs, v.target ≠ some .bot) →
      (∀ v ∈ vs, v.Holds T (a :: u)) →
      ∃ ws, StepAll (T.cofs m) a vs ws ∧ (∀ w ∈ ws, w.target ≠ some .bot) ∧
        ∀ w ∈ ws, w.Holds T u := by
  intro vs
  induction vs with
  | nil =>
    intro _ _
    exact ⟨[], .nil, fun _ hw => (List.not_mem_nil hw).elim,
      fun _ hw => (List.not_mem_nil hw).elim⟩
  | cons v vs ih =>
    intro ht hh
    obtain ⟨c, hcm, hca, hnb, hl⟩ :=
      View.holds_cons hT v (ht v (List.mem_cons_self ..)) (hh v (List.mem_cons_self ..))
    obtain ⟨ws, hs, hwt, hwh⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
      (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    refine ⟨v.withRoot c.2 :: ws, .cons hcm hca hnb hs, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [View.target_withRoot]
        exact ht v (List.mem_cons_self ..)
      · exact hwt x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · exact hwh x hx

/-- A certificate that the tuples of `Inv` are empty: `Inv` is closed under
the steps of the product, and none of its tuples accepts. -/
structure EmptyCert (T : Transitions α) (m : Mode) (Inv : List (View α m) → Prop) : Prop where
  closed : ∀ (a : σ) (vs ws : List (View α m)), Inv vs → StepAll (T.cofs m) a vs ws → Inv ws
  noAccept : ∀ vs, Inv vs → ¬ ∀ v ∈ vs, v.AcceptsNil

/-- No word satisfies a tuple of an `EmptyCert`. -/
theorem viewsEmpty_of_cert {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {Inv : List (View α m) → Prop} (hc : EmptyCert (σ := σ) T m Inv) :
    ∀ (u : List σ) (vs : List (View α m)), Inv vs → (∀ v ∈ vs, v.target ≠ some .bot) →
      ¬ ∀ v ∈ vs, v.Holds T u := by
  intro u
  induction u with
  | nil =>
    intro vs hi _ hh
    exact hc.noAccept vs hi fun v hv => (View.holds_nil (σ := σ) T v).mp (hh v hv)
  | cons a u ih =>
    intro vs hi ht hh
    obtain ⟨ws, hs, hwt, hwh⟩ := exists_stepAll hT a u vs ht hh
    exact ih ws (hc.closed a vs ws hi hs) hwt hwh

/-- A product oracle is sound if it answers empty only for views that have
a sub-tuple in an `EmptyCert`. -/
def ProductSound (T : Transitions α) (m : Mode) (prod : List (View α m) → Option Bool) : Prop :=
  ∀ vs, prod vs = some false →
    ∃ Inv, EmptyCert (σ := σ) T m Inv ∧ ∃ ws, Inv ws ∧ ∀ w ∈ ws, w ∈ vs

/-- The refutations of a sound product oracle are sound: no word satisfies
all the views. -/
theorem product_refutes {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {prod : List (View α m) → Option Bool} (hp : ProductSound (σ := σ) T m prod)
    {vs : List (View α m)} (hf : prod vs = some false)
    (ht : ∀ v ∈ vs, v.target ≠ some .bot) (u : List σ) : ¬ ∀ v ∈ vs, v.Holds T u := by
  intro hh
  obtain ⟨Inv, hc, ws, hi, hsub⟩ := hp vs hf
  exact viewsEmpty_of_cert hT hc u ws hi (fun w hw => ht w (hsub w hw))
    (fun w hw => hh w (hsub w hw))

end Product

/-! ## The search

`productDFS` is the depth-first search of `product_nonempty`, over any type
of tuples. -/

section DFS
variable {β : Type} [DecidableEq β]

/-- The elements of `l` that are neither in `seen` nor earlier in `l`.
`keepNew [] vs` is `dedup_views`, and `keepNew vis cs` are the children
that the search has not visited. -/
def keepNew : List β → List β → List β
  | _, [] => []
  | seen, x :: l => if x ∈ seen then keepNew seen l else x :: keepNew (x :: seen) l

theorem keepNew_subset : ∀ (seen l : List β), ∀ x ∈ keepNew seen l, x ∈ l := by
  intro seen l
  induction l generalizing seen with
  | nil => exact fun _ hx => (List.not_mem_nil hx).elim
  | cons y l ih =>
    intro x hx
    simp only [keepNew] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih seen x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ x hx)

theorem mem_keepNew : ∀ (seen l : List β), ∀ x ∈ l, x ∈ keepNew seen l ∨ x ∈ seen := by
  intro seen l
  induction l generalizing seen with
  | nil => exact fun _ hx => (List.not_mem_nil hx).elim
  | cons y l ih =>
    intro x hx
    simp only [keepNew]
    split
    · rename_i hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hy
      · exact ih seen x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih (y :: seen) x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr h

/-- The search of `product_nonempty`. `acc` is `is_accept` (`none` if it
is undecided), `succ` lists the children of a tuple (`none` if the search
gives up on them), `vis` is the visited set, `st` the stack, and `n` bounds
the steps. The answer is `some true` (non-empty), `some false` (empty) or
`none` (undecided). -/
def productDFS (acc : β → Option Bool) (succ : β → Option (List β)) :
    Nat → List β → List β → Option Bool
  | _, _, [] => some false
  | 0, _, _ :: _ => none
  | n + 1, vis, x :: st =>
    match acc x with
    | some true => some true
    | some false =>
      match succ x with
      | some cs => productDFS acc succ n (keepNew vis cs ++ vis) (keepNew vis cs ++ st)
      | none => none
    | none => none

/-- When the search answers empty, its visited tuples are closed under
`succ` and rejected by `acc`. Invariant: a visited tuple is done or on the
stack, and the children of a done tuple are visited. -/
theorem productDFS_sound {acc : β → Option Bool} {succ : β → Option (List β)} :
    ∀ (n : Nat) (done vis st : List β),
      (∀ k ∈ vis, k ∈ done ∨ k ∈ st) →
      (∀ x ∈ done, acc x = some false ∧ ∃ cs, succ x = some cs ∧ ∀ c ∈ cs, c ∈ vis) →
      productDFS acc succ n vis st = some false →
      ∃ D : List β, (∀ k ∈ vis, k ∈ D) ∧
        ∀ x ∈ D, acc x = some false ∧ ∃ cs, succ x = some cs ∧ ∀ c ∈ cs, c ∈ D := by
  have base : ∀ (done vis : List β), (∀ k ∈ vis, k ∈ done ∨ k ∈ ([] : List β)) →
      (∀ x ∈ done, acc x = some false ∧ ∃ cs, succ x = some cs ∧ ∀ c ∈ cs, c ∈ vis) →
      ∃ D : List β, (∀ k ∈ vis, k ∈ D) ∧
        ∀ x ∈ D, acc x = some false ∧ ∃ cs, succ x = some cs ∧ ∀ c ∈ cs, c ∈ D := by
    intro done vis h1 h2
    have hv : ∀ k ∈ vis, k ∈ done :=
      fun k hk => (h1 k hk).resolve_right fun h => List.not_mem_nil h
    refine ⟨done, hv, fun x hx => ?_⟩
    obtain ⟨ha, cs, hs, hc⟩ := h2 x hx
    exact ⟨ha, cs, hs, fun c hcs => hv c (hc c hcs)⟩
  intro n
  induction n with
  | zero =>
    intro done vis st h1 h2 h
    cases st with
    | nil => exact base done vis h1 h2
    | cons _ _ => simp [productDFS] at h
  | succ n ih =>
    intro done vis st h1 h2 h
    cases st with
    | nil => exact base done vis h1 h2
    | cons x st =>
      cases hax : acc x with
      | none => simp [productDFS, hax] at h
      | some b =>
        cases b with
        | true => simp [productDFS, hax] at h
        | false =>
          cases hsx : succ x with
          | none => simp [productDFS, hax, hsx] at h
          | some cs =>
            simp only [productDFS, hax, hsx] at h
            have h1' : ∀ k ∈ keepNew vis cs ++ vis, k ∈ x :: done ∨ k ∈ keepNew vis cs ++ st := by
              intro k hk
              rcases List.mem_append.mp hk with hk | hk
              · exact Or.inr (List.mem_append_left _ hk)
              · rcases h1 k hk with hk | hk
                · exact Or.inl (List.mem_cons_of_mem _ hk)
                · rcases List.mem_cons.mp hk with rfl | hk
                  · exact Or.inl (List.mem_cons_self ..)
                  · exact Or.inr (List.mem_append_right _ hk)
            have h2' : ∀ y ∈ x :: done, acc y = some false ∧
                ∃ cs', succ y = some cs' ∧ ∀ c ∈ cs', c ∈ keepNew vis cs ++ vis := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · refine ⟨hax, cs, hsx, fun c hc => ?_⟩
                rcases mem_keepNew vis cs c hc with h' | h'
                · exact List.mem_append_left _ h'
                · exact List.mem_append_right _ h'
              · obtain ⟨ha, cs', hs', hc'⟩ := h2 y hy
                exact ⟨ha, cs', hs', fun c hc => List.mem_append_right _ (hc' c hc)⟩
            obtain ⟨D, hD1, hD2⟩ := ih (x :: done) _ _ h1' h2' h
            exact ⟨D, fun k hk => hD1 k (List.mem_append_right _ hk), hD2⟩

end DFS

/-! ## The search over views -/

section Accept
variable [DecidableEq α] {m : Mode}

/-- `acc` rejects only tuples that do not accept. -/
def AccSound (acc : List (View α m) → Option Bool) : Prop :=
  ∀ x, acc x = some false → ¬ ∀ v ∈ x, v.AcceptsNil

/-- `is_accept` (`seq_view_witness.cpp`): a reach view accepts in its
target, a membership view in a nullable state. `nullO` is `nullable`, with
`none` for `l_undef`. The scan stops at the first view that rejects or is
undecided. -/
def isAccept (nullO : RE α → Option Bool) : List (View α m) → Option Bool
  | [] => some true
  | .reach q t :: vs => if q = t then isAccept nullO vs else some false
  | .memb q :: vs =>
    match nullO q with
    | some true => isAccept nullO vs
    | some false => some false
    | none => none

/-- `nullable` answers `l_false` only for states that are not nullable. -/
def NullSound (nullO : RE α → Option Bool) : Prop :=
  ∀ q, nullO q = some false → null q = false

theorem isAccept_sound {nullO : RE α → Option Bool} (hn : NullSound nullO) :
    AccSound (isAccept (m := m) nullO) := by
  intro x
  induction x with
  | nil =>
    intro h
    simp [isAccept] at h
  | cons v vs ih =>
    intro h hall
    have hrest : ∀ w ∈ vs, w.AcceptsNil := fun w hw => hall w (List.mem_cons_of_mem _ hw)
    have hv : v.AcceptsNil := hall v (List.mem_cons_self ..)
    cases v with
    | reach q t =>
      simp only [isAccept] at h
      split at h
      · exact ih h hrest
      · rename_i hne
        exact hne hv
    | memb q =>
      simp only [isAccept] at h
      split at h
      · exact ih h hrest
      · rename_i hq
        have h1 : null q = true := hv
        rw [hn q hq] at h1
        cases h1
      · cases h

/-- `product_nonempty`: the search from the deduplicated views. -/
def productCheck (acc : List (View α m) → Option Bool)
    (succ : List (View α m) → Option (List (List (View α m)))) (fuel : Nat)
    (vs : List (View α m)) : Option Bool :=
  productDFS acc succ fuel [keepNew [] vs] [keepNew [] vs]

end Accept

section Search
variable [EBA α σ] [DecidableEq α] {m : Mode}

/-- The children of a tuple include all its successors in the product.
`enumerate` prunes a combination of cofactors only if the conjunction of
their guards is unsatisfiable, and `sweep` covers the characters of the
guards with the elementary intervals of `interval_cofactors`. -/
def SuccComplete (T : Transitions α) (m : Mode)
    (succ : List (View α m) → Option (List (List (View α m)))) : Prop :=
  ∀ (a : σ) x ws cs, succ x = some cs → StepAll (T.cofs m) a x ws → ws ∈ cs

/-- The search refutes soundly: when it answers empty, the tuples it
visited form an `EmptyCert` that holds the deduplicated views. -/
theorem productCheck_sound {T : Transitions α} {acc : List (View α m) → Option Bool}
    {succ : List (View α m) → Option (List (List (View α m)))} (hacc : AccSound acc)
    (hsucc : SuccComplete (σ := σ) T m succ) (fuel : Nat) :
    ProductSound (σ := σ) T m (productCheck acc succ fuel) := by
  intro vs h
  obtain ⟨D, hD1, hD2⟩ := productDFS_sound (acc := acc) (succ := succ) fuel []
    [keepNew [] vs] [keepNew [] vs] (fun _ hk => Or.inr hk)
    (fun _ hx => (List.not_mem_nil hx).elim) h
  refine ⟨(· ∈ D), ⟨fun a x ws hx hs => ?_, fun x hx => hacc x (hD2 x hx).1⟩,
    keepNew [] vs, hD1 _ (List.mem_cons_self ..), keepNew_subset [] vs⟩
  obtain ⟨-, cs, hcs, hc⟩ := hD2 x hx
  exact hc ws (hsucc a x ws cs hcs hs)

end Search

/-! ## Core minimization -/

section Core
variable {ι : Type}

/-- `minimize_core` (`seq_view_witness.cpp:484-501`): drop each assertion
in turn if the others are still empty. `kept` are the assertions kept so
far and `rest` those not tried yet; the core of `all` is
`minimizeCore empty [] all`. -/
def minimizeCore (empty : List ι → Bool) : List ι → List ι → List ι
  | kept, [] => kept
  | kept, i :: rest =>
    if empty (kept ++ rest) then minimizeCore empty kept rest
    else minimizeCore empty (kept ++ [i]) rest

/-- The core keeps every property that the emptiness test implies. -/
theorem minimizeCore_spec {empty : List ι → Bool} {P : List ι → Prop}
    (hP : ∀ s, empty s = true → P s) :
    ∀ (kept rest : List ι), P (kept ++ rest) → P (minimizeCore empty kept rest) := by
  intro kept rest
  induction rest generalizing kept with
  | nil =>
    intro h
    rw [List.append_nil] at h
    exact h
  | cons i rest ih =>
    intro h
    simp only [minimizeCore]
    split
    · rename_i he
      exact ih kept (hP _ he)
    · apply ih (kept ++ [i])
      rw [List.append_assoc, List.singleton_append]
      exact h

theorem minimizeCore_subset (empty : List ι → Bool) :
    ∀ (kept rest : List ι), ∀ x ∈ minimizeCore empty kept rest, x ∈ kept ++ rest := by
  intro kept rest
  induction rest generalizing kept with
  | nil =>
    intro x hx
    rw [List.append_nil]
    exact hx
  | cons i rest ih =>
    intro x hx
    simp only [minimizeCore] at hx
    split at hx
    · rcases List.mem_append.mp (ih kept x hx) with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · have h := ih (kept ++ [i]) x hx
      rw [List.append_assoc, List.singleton_append] at h
      exact h

end Core

/-! ## Refuting the memberships of a variable -/

section Walk
variable [EBA α σ] {S C I Λ : Type}

/-- `view_witness::check` (`seq_view_witness.cpp:503-550`) refutes the
memberships `x ∈ v` of a variable `x`. When the product of their views is
empty, the dependencies of the core that `minimize_core` keeps are a
conflict of the walk. -/
theorem WalkInv.product_conflict {T : Transitions α} (hT : T.Contract (σ := σ))
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {prod : List (View α .brz) → Option Bool} (hp : ProductSound (σ := σ) T .brz prod)
    (x : S) {ps : List (View α .brz × List Λ)}
    (hps : ∀ p ∈ ps, (⟨.mem [.var x] p.1, p.2⟩ : DFact α σ S C I Λ) ∈ fs)
    (ht : ∀ p ∈ ps, p.1.target ≠ some .bot) (hf : prod (ps.map Prod.fst) = some false)
    (hD : ∀ p ∈ minimizeCore (fun s => decide (prod (s.map Prod.fst) = some false)) [] ps,
      p.2 ⊆ D) : False := by
  have key : ∀ s : List (View α .brz × List Λ),
      decide (prod (s.map Prod.fst) = some false) = true →
      (∀ p ∈ s, p.1.target ≠ some .bot) → ∀ u : List σ, ¬ ∀ p ∈ s, p.1.Holds T u := by
    intro s hs hts u hall
    refine product_refutes hT hp (of_decide_eq_true hs) ?_ u ?_
    · intro v hv
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv
      exact hts p hp'
    · intro v hv
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv
      exact hall p hp'
  have hcore := minimizeCore_spec
    (empty := fun s => decide (prod (s.map Prod.fst) = some false))
    (P := fun s => (∀ p ∈ s, p.1.target ≠ some .bot) → ∀ u : List σ, ¬ ∀ p ∈ s, p.1.Holds T u)
    key [] ps (key ps (decide_eq_true hf))
  have hsub := minimizeCore_subset (fun s => decide (prod (s.map Prod.fst) = some false)) [] ps
  exact hcore (fun p hp => ht p (hsub p hp)) (evalW V [.var x])
    (fun p hp => h _ (hps p (hsub p hp)) (hD p hp))

end Walk

/-! ## Examples -/

/-- `minimize_core` drops the assertions that the emptiness does not need. -/
example : minimizeCore (fun s : List Nat => decide (2 ∈ s)) [] [1, 2, 3] = [2] := by decide

/-- `dedup_views` keeps the first copy of each view. -/
example : keepNew [] [3, 1, 3, 2, 1] = [3, 1, 2] := by decide

/-- The search does not revisit a tuple: on the cycle `0 → 1 → 2 → 0` it
answers empty. -/
example : productDFS (fun _ : Nat => some false) (fun x => some [(x + 1) % 3]) 10 [0] [0] =
    some false := by decide

/-- Out of fuel, it is undecided. -/
example : productDFS (fun _ : Nat => some false) (fun x => some [(x + 1) % 3]) 2 [0] [0] =
    none := by decide

/-- A step moves a reach view and keeps its target. -/
example (q s t : RE Nat) : (View.reach q t : View Nat .brz).withRoot s = .reach s t := rfl

/-- `is_accept` rejects a reach view outside its target before it consults
`nullable`. -/
example (q t : RE Nat) (h : q ≠ t) :
    isAccept (m := .brz) (fun _ => none) [.reach q t, .memb .eps] = some false := by
  simp [isAccept, h]

end Z3SeqProofs.NSeq
