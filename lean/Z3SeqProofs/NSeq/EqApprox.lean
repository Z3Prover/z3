import Z3SeqProofs.NSeq.ViewProduct

/-!
# The regular abstraction of word equations

`eq_approx_split::split` (`seq_eq_facet.cpp`) refutes a word equation
`u = w` with a regular abstraction of its sides (`seq_eq_approx`).
`seq_eq_approx::to_segments` replaces each token of a side by a segment, a
list of views that all hold of the token's value: the views of the token's
memberships, or else one view of the language of the token (`{a}` for a
character literal, `Σ` for another unit, `Σ*` for any other token).
`seq_eq_approx::intersect_nonempty` then decides whether some word lies in
the concatenation of the segment languages of both sides. If none does,
the equation conflicts with the memberships that the abstraction used.

This module proves these refutations sound, in either mode.

* `SegsHold T segs w`: `w` splits into one part per segment, and all the
  views of a segment hold of its part. Under a valuation that satisfies the
  memberships, the value of a side satisfies its segments
  (`segsHold_toSegments`).
* `bfs` is the breadth-first search of `intersect_nonempty`. When it
  answers empty, its visited nodes are closed under the successor function
  and rejected by the acceptance test (`bfs_sound`).
* `EqNode` is the C++ `node`: per side, the index of the current segment
  and the views of that segment, driven to their current states. `eqSucc`
  lists its children: the epsilon steps, which leave the current segment of
  a side where it accepts (`segment_done`) and enter the next one, then the
  character steps, which move every view of both current segments on one
  character (`rec`). Every `StepAll` successor is among them
  (`enumSteps_complete`).
* `eq_closed_refutes`: no word satisfies both sides from a node of a set
  that is closed under `eqSucc` and that the acceptance test rejects. The
  induction is on the length of the word plus the number of segments left.
  With `bfs_sound`, the search refutes soundly (`intersectNonempty_sound`).
* `WalkInv.eq_approx_conflict`: when the search answers empty, the
  dependencies of the equation and of the memberships of its tokens are a
  conflict of the walk.

What the proofs assume of the C++:

* `NullSound`: `seq_eq_approx::nullable` answers `l_false` only for states
  that are not nullable.
* `GuardSound`: `guard_set::eval` answers `l_false` only for guards that no
  character satisfies.
* `Transitions.Contract`: the cofactors of `get_cached_cofactors`
  (`seq_eq_approx::cofactors`) meet the contract of their mode.
* Reach views do not target `∅` (`NoBotTargets`), as in
  `ViewProduct.lean`. The plugin adds membership views only, which have no
  target.
* The regex `lit a` of a character literal (`re.to_re(seq.unit(a))`)
  accepts `[a]`.

Modelling choices:

* A node holds views where the C++ holds states: the segment fixes the kind
  and the target of each view. `push` deduplicates nodes by the segment
  indices and the state ids. Given the indices, the number of states of
  each side is fixed, so this key identifies the node.
* `bfs` marks a node visited when it is pushed and pops the nodes in FIFO
  order, as `push` and the `head` loop do. The children come in the order
  of the C++ pushes. Soundness does not depend on the order.
* The fuel is `m_max_states` (`seq_eq_approx::out_of_budget`). A
  cancellation (`!m.inc()`) only ends the search earlier, with `l_undef`.
* `gsat` is a function: `m_rp_cache` only memoizes guard evaluations.
* The checks before the search only answer non-empty or undecided: both
  sides empty is non-empty, and an empty segment is undecided. After them
  some segment has a view, so the `!probe` exit (`l_undef`) of
  `seq_eq_approx::intersect_nonempty` never fires.
* The search is generic in the mode. The plugin runs it in the default
  mode, light-Antimirov (`eq_approx_split::eq_approx_split` passes no mode
  to `seq_eq_approx::seq_eq_approx`), and a membership view means the same
  in either mode (`View.holds_memb`).
* A token is a unit or another term: `seq_util::str::get_concat_units`
  (`seq_decl_plugin.cpp`) explodes string constants into units. The
  abstraction looks memberships up by token, so only the memberships of a
  single token count (`tokViews`): `to_segments` splits a concatenation
  before it looks it up (the `is_concat` case), although the comment on
  `seq_eq_approx::add_view` in `seq_eq_approx.h` says that the lookup comes
  first. This costs precision, not soundness.

The plugin runs only when `smt.seq.eq_approx` is set (off by default). It
registers the views of the active, plain, ground memberships under their
token lists (`seq_eq_approx::add_view`) and checks each active equation
(`seq_eq_approx::check`). On `l_false` it joins the dependency of the
equation with those of the memberships of the tokens that `to_segments`
used (`m_used`), which is `eqApproxDep`.
-/
namespace Z3SeqProofs.NSeq

variable {α σ : Type}

/-! ## The search -/

section BFS
variable {β : Type} [DecidableEq β]

/-- The search of `intersect_nonempty`, breadth-first. `acc` tells whether
a node ends both sides, `succ` lists the children of a node (`none` if the
search gives up on them), `vis` is the visited set, `q` the queue, and `n`
bounds the steps. A child is visited when it is pushed. -/
def bfs (acc : β → Option Bool) (succ : β → Option (List β)) :
    Nat → List β → List β → Option Bool
  | _, _, [] => some false
  | 0, _, _ :: _ => none
  | n + 1, vis, x :: q =>
    match acc x with
    | some true => some true
    | some false =>
      match succ x with
      | some cs => bfs acc succ n (keepNew vis cs ++ vis) (q ++ keepNew vis cs)
      | none => none
    | none => none

/-- When the search answers empty, its visited nodes are closed under
`succ` and rejected by `acc`. Invariant: a visited node is done or queued,
and the children of a done node are visited. -/
theorem bfs_sound {acc : β → Option Bool} {succ : β → Option (List β)} :
    ∀ (n : Nat) (done vis q : List β),
      (∀ k ∈ vis, k ∈ done ∨ k ∈ q) →
      (∀ x ∈ done, acc x = some false ∧ ∃ cs, succ x = some cs ∧ ∀ c ∈ cs, c ∈ vis) →
      bfs acc succ n vis q = some false →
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
    intro done vis q h1 h2 h
    cases q with
    | nil => exact base done vis h1 h2
    | cons _ _ => simp [bfs] at h
  | succ n ih =>
    intro done vis q h1 h2 h
    cases q with
    | nil => exact base done vis h1 h2
    | cons x q =>
      cases hax : acc x with
      | none => simp [bfs, hax] at h
      | some b =>
        cases b with
        | true => simp [bfs, hax] at h
        | false =>
          cases hsx : succ x with
          | none => simp [bfs, hax, hsx] at h
          | some cs =>
            simp only [bfs, hax, hsx] at h
            have h1' : ∀ k ∈ keepNew vis cs ++ vis, k ∈ x :: done ∨ k ∈ q ++ keepNew vis cs := by
              intro k hk
              rcases List.mem_append.mp hk with hk | hk
              · exact Or.inr (List.mem_append_right _ hk)
              · rcases h1 k hk with hk | hk
                · exact Or.inl (List.mem_cons_of_mem _ hk)
                · rcases List.mem_cons.mp hk with rfl | hk
                  · exact Or.inl (List.mem_cons_self ..)
                  · exact Or.inr (List.mem_append_left _ hk)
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

end BFS

/-! ## Nodes -/

section Segs
variable {m : Mode}

/-- `enter`: the views of segment `i`, none past the last segment. -/
def enterSeg : List (List (View α m)) → Nat → List (View α m)
  | [], _ => []
  | seg :: _, 0 => seg
  | _ :: segs, i + 1 => enterSeg segs i

theorem mem_enterSeg {v : View α m} :
    ∀ {segs : List (List (View α m))} {i : Nat}, v ∈ enterSeg segs i → ∃ seg ∈ segs, v ∈ seg := by
  intro segs
  induction segs with
  | nil =>
    intro i h
    simp [enterSeg] at h
  | cons seg segs ih =>
    intro i h
    cases i with
    | zero => exact ⟨seg, List.mem_cons_self .., h⟩
    | succ i =>
      have h' : v ∈ enterSeg segs i := h
      obtain ⟨s, hs, hv⟩ := ih h'
      exact ⟨s, List.mem_cons_of_mem _ hs, hv⟩

/-- No reach view of the segments targets `∅`. -/
def NoBotTargets (segs : List (List (View α m))) : Prop :=
  ∀ seg ∈ segs, ∀ v ∈ seg, v.target ≠ some .bot

/-- A node of the search (the struct `node` in
`seq_eq_approx::intersect_nonempty`): per side, the index of the current
segment and its views, driven to their current states. A side past its last
segment has no views. -/
structure EqNode (α : Type) (m : Mode) where
  li : Nat
  lv : List (View α m)
  ri : Nat
  rv : List (View α m)
  deriving DecidableEq

/-- The children of the epsilon steps: `el` are the moves of the left side,
`er` those of the right side. -/
def epsKids (x : EqNode α m) (el er : List (Nat × List (View α m))) : List (EqNode α m) :=
  el.map (fun p => (⟨p.1, p.2, x.ri, x.rv⟩ : EqNode α m)) ++
    er.map (fun p => (⟨x.li, x.lv, p.1, p.2⟩ : EqNode α m))

/-- The child of a character step: `y` are the stepped views of both
sides, left first. -/
def charKid (x : EqNode α m) (y : List (View α m)) : EqNode α m :=
  ⟨x.li, y.take x.lv.length, x.ri, y.drop x.lv.length⟩

theorem charKid_append (x : EqNode α m) {wsL wsR : List (View α m)}
    (h : wsL.length = x.lv.length) : charKid x (wsL ++ wsR) = ⟨x.li, wsL, x.ri, wsR⟩ := by
  simp only [charKid, List.take_left' h, List.drop_left' h]

/-- The first node: both sides in their first segment. -/
def initNode (Ls Rs : List (List (View α m))) : EqNode α m :=
  ⟨0, enterSeg Ls 0, 0, enterSeg Rs 0⟩

/-- A node accepts when both sides have ended their last segment. -/
def eqAcc (Ls Rs : List (List (View α m))) (x : EqNode α m) : Option Bool :=
  some (decide (Ls.length ≤ x.li ∧ Rs.length ≤ x.ri))

theorem eqAcc_false {Ls Rs : List (List (View α m))} {x : EqNode α m}
    (h : eqAcc Ls Rs x = some false) : ¬(Ls.length ≤ x.li ∧ Rs.length ≤ x.ri) := by
  intro hb
  have h' : decide (Ls.length ≤ x.li ∧ Rs.length ≤ x.ri) = false := Option.some.inj h
  rw [decide_eq_true hb] at h'
  cases h'

end Segs

/-! ## Segments of a word -/

section Holds
variable [EBA α σ] {m : Mode}

/-- `w` lies in the concatenation of the segment languages: it splits into
one part per segment, and all the views of a segment hold of its part. -/
def SegsHold (T : Transitions α) : List (List (View α m)) → List σ → Prop
  | [], w => w = []
  | seg :: segs, w => ∃ u r, w = u ++ r ∧ (∀ v ∈ seg, v.Holds T u) ∧ SegsHold T segs r

theorem segsHold_nil (T : Transitions α) (w : List σ) :
    SegsHold (m := m) T [] w ↔ w = [] := Iff.rfl

theorem segsHold_cons (T : Transitions α) (seg : List (View α m))
    (segs : List (List (View α m))) (w : List σ) :
    SegsHold T (seg :: segs) w ↔
      ∃ u r, w = u ++ r ∧ (∀ v ∈ seg, v.Holds T u) ∧ SegsHold T segs r := Iff.rfl

/-- What a side of a node says of the rest `w` of the word: inside segment
`i`, a part of `w` satisfies the views `vs` and the rest the later
segments; past the last segment, `w` is empty. -/
structure SideHolds (T : Transitions α) (segs : List (List (View α m))) (i : Nat)
    (vs : List (View α m)) (w : List σ) : Prop where
  inside : i < segs.length →
    ∃ u r, w = u ++ r ∧ (∀ v ∈ vs, v.Holds T u) ∧ SegsHold T (segs.drop (i + 1)) r
  done : segs.length ≤ i → w = []

/-- Entering segment `i` with a word in the languages of the segments from
`i` on. -/
theorem sideHolds_enter (T : Transitions α) :
    ∀ (segs : List (List (View α m))) (i : Nat) {w : List σ},
      SegsHold T (segs.drop i) w → SideHolds T segs i (enterSeg segs i) w := by
  intro segs
  induction segs with
  | nil =>
    intro i w h
    rw [List.drop_nil] at h
    exact ⟨fun hi => absurd hi (Nat.not_lt_zero _), fun _ => h⟩
  | cons seg segs ih =>
    intro i w h
    cases i with
    | zero =>
      rw [List.drop_zero, segsHold_cons] at h
      obtain ⟨u, r, hw, hv, hr⟩ := h
      exact ⟨fun _ => ⟨u, r, hw, hv, hr⟩, fun hl => by simp at hl⟩
    | succ i =>
      rw [List.drop_succ_cons] at h
      have h' := ih i h
      exact ⟨fun hi => h'.inside (Nat.lt_of_succ_lt_succ hi),
        fun hl => h'.done (Nat.le_of_succ_le_succ hl)⟩

theorem StepAll.append {cofs : RE α → List (α × RE α)} {a : σ} {vs ws vs' ws' : List (View α m)}
    (h : StepAll cofs a vs ws) (h' : StepAll cofs a vs' ws') :
    StepAll cofs a (vs ++ vs') (ws ++ ws') := by
  induction h with
  | nil => exact h'
  | cons hcm hca hnb _ ih => exact .cons hcm hca hnb ih

theorem StepAll.length_eq {cofs : RE α → List (α × RE α)} {a : σ} {vs ws : List (View α m)}
    (h : StepAll cofs a vs ws) : ws.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.length_cons, ih]

/-- `guard_set::eval` answers `l_false` only for guards that no character
satisfies. -/
def GuardSound (gsat : α → Option Bool) : Prop :=
  ∀ g, gsat g = some false → ∀ a : σ, EBA.models g a = false

end Holds

/-! ## The successors of a node -/

section Search
variable [EBA α σ] [DecidableEq α] {m : Mode}

/-- The loop of `rec` over the cofactors `bs` of one view `v`: skip the
targets `∅`, conjoin the guard with `acc`, skip it if unsatisfiable, and
continue with `k` on the satisfiable ones. An undecided guard gives up
(`bail`). -/
def enumBranches (gsat : α → Option Bool) (v : View α m) (acc : α)
    (k : α → Option (List (List (View α m)))) :
    List (α × RE α) → Option (List (List (View α m)))
  | [] => some []
  | c :: bs =>
    if c.2 = .bot then enumBranches gsat v acc k bs
    else
      match gsat (EBA.inf acc c.1) with
      | none => none
      | some false => enumBranches gsat v acc k bs
      | some true =>
        match k (EBA.inf acc c.1), enumBranches gsat v acc k bs with
        | some l1, some l2 => some (l1.map (v.withRoot c.2 :: ·) ++ l2)
        | _, _ => none

/-- `rec`: the combinations of cofactors of the views `vs` whose guards
have a common character with `acc`, as the stepped views. -/
def enumSteps (cofs : RE α → List (α × RE α)) (gsat : α → Option Bool) :
    List (View α m) → α → Option (List (List (View α m)))
  | [], _ => some [[]]
  | v :: vs, acc => enumBranches gsat v acc (fun a => enumSteps cofs gsat vs a) (cofs v.root)

/-- The epsilon step of a side (`segment_done`): if the side is inside
segment `i` and its views `vs` accept, it moves to segment `i + 1`. -/
def epsStep (nullO : RE α → Option Bool) (segs : List (List (View α m))) (i : Nat)
    (vs : List (View α m)) : Option (List (Nat × List (View α m))) :=
  if segs.length ≤ i then some []
  else
    match isAccept nullO vs with
    | some true => some [(i + 1, enterSeg segs (i + 1))]
    | some false => some []
    | none => none

/-- The children of a node: the epsilon steps of the left side, then of the
right side, then, if neither side is done, the character steps. -/
def eqSucc (cofs : RE α → List (α × RE α)) (nullO : RE α → Option Bool)
    (gsat : α → Option Bool) (Ls Rs : List (List (View α m))) (x : EqNode α m) :
    Option (List (EqNode α m)) :=
  match epsStep nullO Ls x.li x.lv, epsStep nullO Rs x.ri x.rv with
  | some el, some er =>
    if Ls.length ≤ x.li ∨ Rs.length ≤ x.ri then some (epsKids x el er)
    else (enumSteps cofs gsat (x.lv ++ x.rv) EBA.top).map
      (fun ys => epsKids x el er ++ ys.map (charKid x))
  | _, _ => none

/-- `seq_eq_approx::intersect_nonempty` on the segments `Ls` and `Rs` of the
two sides. -/
def intersectNonempty (cofs : RE α → List (α × RE α)) (nullO : RE α → Option Bool)
    (gsat : α → Option Bool) (fuel : Nat) (Ls Rs : List (List (View α m))) : Option Bool :=
  if Ls = [] ∧ Rs = [] then some true
  else if [] ∈ Ls ∨ [] ∈ Rs then none
  else bfs (eqAcc Ls Rs) (eqSucc cofs nullO gsat Ls Rs) fuel [initNode Ls Rs] [initNode Ls Rs]

theorem enumBranches_complete {gsat : α → Option Bool} (hg : GuardSound (σ := σ) gsat)
    {v : View α m} {acc : α} {k : α → Option (List (List (View α m)))} {c : α × RE α}
    {a : σ} {ws : List (View α m)} (hnb : c.2 ≠ .bot)
    (hca : EBA.models (EBA.inf acc c.1) a = true)
    (hk : ∀ l, k (EBA.inf acc c.1) = some l → ws ∈ l) :
    ∀ (bs : List (α × RE α)) (res : List (List (View α m))), c ∈ bs →
      enumBranches gsat v acc k bs = some res → (v.withRoot c.2 :: ws) ∈ res := by
  intro bs
  induction bs with
  | nil =>
    intro res hc
    exact (List.not_mem_nil hc).elim
  | cons b bs ih =>
    intro res hc h
    simp only [enumBranches] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hb hnb
      · exact ih res hc h
    · cases hgs : gsat (EBA.inf acc b.1) with
      | none => simp [hgs] at h
      | some t =>
        cases t with
        | false =>
          simp only [hgs] at h
          rcases List.mem_cons.mp hc with rfl | hc
          · have hf := hg _ hgs a
            rw [hca] at hf
            cases hf
          · exact ih res hc h
        | true =>
          simp only [hgs] at h
          cases hkb : k (EBA.inf acc b.1) with
          | none => simp [hkb] at h
          | some l1 =>
            cases hrest : enumBranches gsat v acc k bs with
            | none => simp [hkb, hrest] at h
            | some l2 =>
              simp only [hkb, hrest, Option.some.injEq] at h
              subst h
              rcases List.mem_cons.mp hc with rfl | hc
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨ws, hk l1 hkb, rfl⟩)
              · exact List.mem_append_right _ (ih l2 hc hrest)

/-- `rec` finds every successor: a `StepAll` step on a character that `acc`
admits is among the combinations. -/
theorem enumSteps_complete {cofs : RE α → List (α × RE α)} {gsat : α → Option Bool}
    (hg : GuardSound (σ := σ) gsat) {a : σ} {vs ws : List (View α m)}
    (hs : StepAll cofs a vs ws) :
    ∀ (acc : α) (res : List (List (View α m))), EBA.models acc a = true →
      enumSteps cofs gsat vs acc = some res → ws ∈ res := by
  induction hs with
  | nil =>
    intro acc res _ h
    simp only [enumSteps, Option.some.injEq] at h
    subst h
    exact List.mem_singleton_self _
  | @cons v vs ws c hcm hca hnb _ ih =>
    intro acc res hacc h
    simp only [enumSteps] at h
    have hj : EBA.models (EBA.inf acc c.1) a = true := by
      simp [EBA.models_inf, hacc, hca]
    exact enumBranches_complete hg hnb hj (fun l hl => ih _ l hj hl) _ res hcm h

/-- A side whose views accept moves on to its next segment. -/
theorem epsStep_accept {nullO : RE α → Option Bool} (hn : NullSound nullO)
    {segs : List (List (View α m))} {i : Nat} {vs : List (View α m)}
    {el : List (Nat × List (View α m))} (h : epsStep nullO segs i vs = some el)
    (hi : i < segs.length) (hacc : ∀ v ∈ vs, v.AcceptsNil) :
    (i + 1, enterSeg segs (i + 1)) ∈ el := by
  have hle : ¬ segs.length ≤ i := Nat.not_le.mpr hi
  simp only [epsStep, hle, ↓reduceIte] at h
  cases ha : isAccept nullO vs with
  | none => simp [ha] at h
  | some b =>
    cases b with
    | false => exact absurd hacc (isAccept_sound hn vs ha)
    | true =>
      simp only [ha, Option.some.injEq] at h
      subst h
      exact List.mem_singleton_self _

/-- What the children of a node include. -/
theorem eqSucc_eq_some {cofs : RE α → List (α × RE α)} {nullO : RE α → Option Bool}
    {gsat : α → Option Bool} {Ls Rs : List (List (View α m))} {x : EqNode α m}
    {cs : List (EqNode α m)} (h : eqSucc cofs nullO gsat Ls Rs x = some cs) :
    ∃ el er, epsStep nullO Ls x.li x.lv = some el ∧ epsStep nullO Rs x.ri x.rv = some er ∧
      (∀ i vs, (i, vs) ∈ el → (⟨i, vs, x.ri, x.rv⟩ : EqNode α m) ∈ cs) ∧
      (∀ i vs, (i, vs) ∈ er → (⟨x.li, x.lv, i, vs⟩ : EqNode α m) ∈ cs) ∧
      (x.li < Ls.length → x.ri < Rs.length →
        ∃ ys, enumSteps cofs gsat (x.lv ++ x.rv) EBA.top = some ys ∧
          ∀ y ∈ ys, charKid x y ∈ cs) := by
  cases hl : epsStep nullO Ls x.li x.lv with
  | none => simp [eqSucc, hl] at h
  | some el =>
    cases hr : epsStep nullO Rs x.ri x.rv with
    | none => simp [eqSucc, hl, hr] at h
    | some er =>
      simp only [eqSucc, hl, hr] at h
      have hel : ∀ i vs, (i, vs) ∈ el → (⟨i, vs, x.ri, x.rv⟩ : EqNode α m) ∈ epsKids x el er :=
        fun i vs hm => List.mem_append_left _ (List.mem_map.mpr ⟨(i, vs), hm, rfl⟩)
      have her : ∀ i vs, (i, vs) ∈ er → (⟨x.li, x.lv, i, vs⟩ : EqNode α m) ∈ epsKids x el er :=
        fun i vs hm => List.mem_append_right _ (List.mem_map.mpr ⟨(i, vs), hm, rfl⟩)
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨el, er, rfl, rfl, hel, her, fun _ _ => by omega⟩
      · cases hys : enumSteps cofs gsat (x.lv ++ x.rv) EBA.top with
        | none => simp [hys] at h
        | some ys =>
          simp only [hys, Option.map, Option.some.injEq] at h
          subst h
          refine ⟨el, er, rfl, rfl, fun i vs hm => List.mem_append_left _ (hel i vs hm),
            fun i vs hm => List.mem_append_left _ (her i vs hm), fun _ _ => ⟨ys, rfl, ?_⟩⟩
          intro y hy
          exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩)

/-- The nodes of a set that is closed under `eqSucc` and rejected by
`eqAcc` admit no word. The measure is the length of the rest of the word
plus the number of segments left on each side: an epsilon step ends a
segment, a character step consumes a character. -/
theorem eq_closed_refutes {T : Transitions α} (hT : T.Contract (σ := σ))
    {nullO : RE α → Option Bool} (hn : NullSound nullO)
    {gsat : α → Option Bool} (hg : GuardSound (σ := σ) gsat)
    {Ls Rs : List (List (View α m))} (hnL : NoBotTargets Ls) (hnR : NoBotTargets Rs)
    {D : List (EqNode α m)}
    (hD : ∀ x ∈ D, eqAcc Ls Rs x = some false ∧
      ∃ cs, eqSucc (T.cofs m) nullO gsat Ls Rs x = some cs ∧ ∀ c ∈ cs, c ∈ D) :
    ∀ (n : Nat) (x : EqNode α m) (w : List σ),
      w.length + (Ls.length - x.li) + (Rs.length - x.ri) ≤ n → x ∈ D →
      (∀ v ∈ x.lv, v.target ≠ some .bot) → (∀ v ∈ x.rv, v.target ≠ some .bot) →
      SideHolds T Ls x.li x.lv w → SideHolds T Rs x.ri x.rv w → False := by
  intro n
  induction n with
  | zero =>
    intro x w hm hx _ _ _ _
    exact eqAcc_false (hD x hx).1 ⟨by omega, by omega⟩
  | succ n ih =>
    intro x w hm hx hbl hbr hL hR
    obtain ⟨hax, cs, hcs, hcD⟩ := hD x hx
    obtain ⟨el, er, hel, her, hkL, hkR, hch⟩ := eqSucc_eq_some hcs
    -- the left side ends its segment and enters the next one
    have leftEps : x.li < Ls.length → (∀ v ∈ x.lv, v.AcceptsNil) →
        SegsHold T (Ls.drop (x.li + 1)) w → False := by
      intro hli hacc hw
      have hmem := hkL _ _ (epsStep_accept hn hel hli hacc)
      refine ih ⟨x.li + 1, enterSeg Ls (x.li + 1), x.ri, x.rv⟩ w ?_ (hcD _ hmem) ?_ hbr
        (sideHolds_enter T Ls (x.li + 1) hw) hR
      · show w.length + (Ls.length - (x.li + 1)) + (Rs.length - x.ri) ≤ n
        omega
      · intro v hv
        obtain ⟨seg, hs, hv⟩ := mem_enterSeg hv
        exact hnL seg hs v hv
    -- the right side ends its segment and enters the next one
    have rightEps : x.ri < Rs.length → (∀ v ∈ x.rv, v.AcceptsNil) →
        SegsHold T (Rs.drop (x.ri + 1)) w → False := by
      intro hri hacc hw
      have hmem := hkR _ _ (epsStep_accept hn her hri hacc)
      refine ih ⟨x.li, x.lv, x.ri + 1, enterSeg Rs (x.ri + 1)⟩ w ?_ (hcD _ hmem) hbl ?_ hL
        (sideHolds_enter T Rs (x.ri + 1) hw)
      · show w.length + (Ls.length - x.li) + (Rs.length - (x.ri + 1)) ≤ n
        omega
      · intro v hv
        obtain ⟨seg, hs, hv⟩ := mem_enterSeg hv
        exact hnR seg hs v hv
    by_cases hli : x.li < Ls.length
    · obtain ⟨uL, rL, hwL, hvL, hrL⟩ := hL.inside hli
      cases uL with
      | nil =>
        refine leftEps hli (fun v hv => (View.holds_nil (σ := σ) T v).mp (hvL v hv)) ?_
        rw [hwL, List.nil_append]
        exact hrL
      | cons a uL =>
        by_cases hri : x.ri < Rs.length
        · obtain ⟨uR, rR, hwR, hvR, hrR⟩ := hR.inside hri
          cases uR with
          | nil =>
            refine rightEps hri (fun v hv => (View.holds_nil (σ := σ) T v).mp (hvR v hv)) ?_
            rw [hwR, List.nil_append]
            exact hrR
          | cons b uR =>
            -- both sides read the first character of the word
            have hab : a :: (uL ++ rL) = b :: (uR ++ rR) := by
              rw [← List.cons_append, ← List.cons_append, ← hwL, ← hwR]
            obtain ⟨rfl, htail⟩ := List.cons.inj hab
            have hlen : w.length = (uL ++ rL).length + 1 := by
              rw [hwL]
              simp
            obtain ⟨wsL, hsL, hbl', hhL⟩ := exists_stepAll hT _ uL x.lv hbl hvL
            obtain ⟨wsR, hsR, hbr', hhR⟩ := exists_stepAll hT _ uR x.rv hbr hvR
            obtain ⟨ys, hys, hyc⟩ := hch hli hri
            have hmem : wsL ++ wsR ∈ ys :=
              enumSteps_complete hg (hsL.append hsR) EBA.top ys (EBA.models_top _) hys
            have hkid := hcD _ (hyc _ hmem)
            rw [charKid_append x hsL.length_eq] at hkid
            refine ih ⟨x.li, wsL, x.ri, wsR⟩ (uL ++ rL) ?_ hkid hbl' hbr' ?_ ?_
            · show (uL ++ rL).length + (Ls.length - x.li) + (Rs.length - x.ri) ≤ n
              omega
            · exact ⟨fun _ => ⟨uL, rL, rfl, hhL, hrL⟩, fun hl => absurd hli (Nat.not_lt.mpr hl)⟩
            · exact ⟨fun _ => ⟨uR, rR, htail, hhR, hrR⟩, fun hl => absurd hri (Nat.not_lt.mpr hl)⟩
        · -- the right side is done, so the word is empty
          have hw : w = [] := hR.done (Nat.not_lt.mp hri)
          rw [hw] at hwL
          simp at hwL
    · have hw : w = [] := hL.done (Nat.not_lt.mp hli)
      by_cases hri : x.ri < Rs.length
      · obtain ⟨uR, rR, hwR, hvR, hrR⟩ := hR.inside hri
        rw [hw] at hwR
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hwR.symm
        refine rightEps hri (fun v hv => (View.holds_nil (σ := σ) T v).mp (hvR v hv)) ?_
        rw [hw]
        exact hrR
      · exact eqAcc_false hax ⟨Nat.not_lt.mp hli, Nat.not_lt.mp hri⟩

/-- The refutations of `intersect_nonempty` are sound: when it answers
empty, no word lies in the segment languages of both sides. -/
theorem intersectNonempty_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {nullO : RE α → Option Bool} (hn : NullSound nullO)
    {gsat : α → Option Bool} (hg : GuardSound (σ := σ) gsat) (fuel : Nat)
    {Ls Rs : List (List (View α m))} (hnL : NoBotTargets Ls) (hnR : NoBotTargets Rs)
    (h : intersectNonempty (T.cofs m) nullO gsat fuel Ls Rs = some false) (w : List σ) :
    ¬ (SegsHold T Ls w ∧ SegsHold T Rs w) := by
  rintro ⟨hLw, hRw⟩
  unfold intersectNonempty at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨D, hD1, hD2⟩ := bfs_sound fuel [] [initNode Ls Rs] [initNode Ls Rs]
        (fun _ hk => Or.inr hk) (fun _ hx => (List.not_mem_nil hx).elim) h
      refine eq_closed_refutes hT hn hg hnL hnR hD2 _ (initNode Ls Rs) w (Nat.le_refl _)
        (hD1 _ (List.mem_singleton_self _)) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨seg, hs, hv⟩ := mem_enterSeg hv
        exact hnL seg hs v hv
      · intro v hv
        obtain ⟨seg, hs, hv⟩ := mem_enterSeg hv
        exact hnR seg hs v hv
      · exact sideHolds_enter T Ls 0 (by rw [List.drop_zero]; exact hLw)
      · exact sideHolds_enter T Rs 0 (by rw [List.drop_zero]; exact hRw)

end Search

/-! ## The abstraction of an equation -/

section Tokens
variable {S C Λ : Type} [DecidableEq σ] [DecidableEq S] [DecidableEq C] {m : Mode}

/-- The views of a token: those of the memberships `ms` of the token alone.
`ms` lists the word, the regex and the dependency of each membership. -/
def tokViews (ms : List (Word σ S C × RE α × List Λ)) (t : Tok σ S C) : List (View α m) :=
  ms.filterMap (fun p => if p.1 = [t] then some (.memb p.2.1) else none)

theorem mem_tokViews {ms : List (Word σ S C × RE α × List Λ)} {t : Tok σ S C}
    {v : View α m} (h : v ∈ tokViews ms t) : ∃ p ∈ ms, p.1 = [t] ∧ v = .memb p.2.1 := by
  obtain ⟨p, hp, hv⟩ := List.mem_filterMap.mp h
  refine ⟨p, hp, ?_⟩
  by_cases he : p.1 = [t]
  · simp only [he, ↓reduceIte, Option.some.injEq] at hv
    exact ⟨he, hv.symm⟩
  · simp [he] at hv

/-- The dependency of a refutation (the `l_false` branch of
`eq_approx_split::split`): that of the equation, joined with those of the
memberships of its tokens. -/
def eqApproxDep (d : List Λ) (ms : List (Word σ S C × RE α × List Λ)) (toks : Word σ S C) :
    List Λ :=
  d ++ (ms.filter (fun p => decide (p.1 ∈ toks.map (fun t => [t])))).flatMap (·.2.2)

end Tokens

section Default
variable [EBA α σ] {S C I : Type} {m : Mode}

/-- The view of a token that no membership describes (the `add_segment`
calls of `seq_eq_approx::to_segments`): `{a}` for a character literal, `Σ`
for another unit, `Σ*` for any other token. -/
def defaultView (lit : σ → RE α) : Tok σ S C → View α m
  | .ch (.lit a) => .memb (lit a)
  | .ch (.cvar _) => .memb (.pred EBA.top)
  | .var _ => .memb RE.fullSeq

theorem defaultView_holds (T : Transitions α) {lit : σ → RE α} (hlit : ∀ a, L (lit a) [a])
    (V : Asg σ S C I) (t : Tok σ S C) : (defaultView (m := m) lit t).Holds T (t.eval V) := by
  cases t with
  | ch c =>
    cases c with
    | lit a => exact (View.holds_memb T (lit a) _).mpr (hlit a)
    | cvar x =>
      have h : L (.pred (EBA.top : α)) [V.ch x] := ⟨V.ch x, rfl, EBA.models_top _⟩
      exact (View.holds_memb T _ _).mpr h
  | var x => exact (View.holds_memb T _ _).mpr (L_fullSeq _)

end Default

section Abstraction
variable [EBA α σ] [DecidableEq σ] {S C I Λ : Type} [DecidableEq S] [DecidableEq C] {m : Mode}

/-- The segment of a token: its views, or its default view if it has
none. -/
def segOf (lit : σ → RE α) (ms : List (Word σ S C × RE α × List Λ)) (t : Tok σ S C) :
    List (View α m) :=
  match tokViews ms t with
  | [] => [defaultView lit t]
  | v :: vs => v :: vs

/-- `seq_eq_approx::to_segments` on a side of an equation. -/
def toSegments (lit : σ → RE α) (ms : List (Word σ S C × RE α × List Λ)) (u : Word σ S C) :
    List (List (View α m)) :=
  u.map (segOf lit ms)

theorem mem_segOf {lit : σ → RE α} {ms : List (Word σ S C × RE α × List Λ)}
    {t : Tok σ S C} {v : View α m} (h : v ∈ segOf lit ms t) :
    v = defaultView lit t ∨ v ∈ tokViews ms t := by
  unfold segOf at h
  cases hv : tokViews (m := m) ms t with
  | nil =>
    rw [hv] at h
    exact Or.inl (List.mem_singleton.mp h)
  | cons v' vs' =>
    rw [hv] at h
    exact Or.inr h

theorem target_segOf {lit : σ → RE α} {ms : List (Word σ S C × RE α × List Λ)}
    {t : Tok σ S C} {v : View α m} (h : v ∈ segOf lit ms t) : v.target = none := by
  rcases mem_segOf h with rfl | h
  · cases t with
    | ch c => cases c <;> rfl
    | var _ => rfl
  · obtain ⟨p, -, -, rfl⟩ := mem_tokViews h
    rfl

/-- The segments of a side have membership views only. -/
theorem noBotTargets_toSegments (lit : σ → RE α) (ms : List (Word σ S C × RE α × List Λ))
    (u : Word σ S C) : NoBotTargets (toSegments (m := m) lit ms u) := by
  intro seg hs v hv
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
  rw [target_segOf hv]
  simp

/-- The value of a side satisfies its segments when the memberships of its
tokens hold. -/
theorem segsHold_toSegments (T : Transitions α) {lit : σ → RE α} (hlit : ∀ a, L (lit a) [a])
    {ms : List (Word σ S C × RE α × List Λ)} (V : Asg σ S C I) :
    ∀ u : Word σ S C, (∀ p ∈ ms, ∀ t ∈ u, p.1 = [t] → L p.2.1 (t.eval V)) →
      SegsHold T (toSegments (m := m) lit ms u) (evalW V u) := by
  intro u
  induction u with
  | nil =>
    intro _
    exact (segsHold_nil T _).mpr rfl
  | cons t u ih =>
    intro hms
    refine (segsHold_cons T _ _ _).mpr ⟨t.eval V, evalW V u, rfl, fun v hv => ?_, ih ?_⟩
    · rcases mem_segOf hv with rfl | hv
      · exact defaultView_holds T hlit V t
      · obtain ⟨p, hp, hpt, rfl⟩ := mem_tokViews hv
        exact (View.holds_memb T _ _).mpr (hms p hp t (List.mem_cons_self ..) hpt)
    · intro p hp t' ht' hpt
      exact hms p hp t' (List.mem_cons_of_mem _ ht') hpt

/-- `eq_approx_split::split`: when the abstraction of the equation `u = w`
by the memberships `ms` of the node is empty, the dependency of the
equation and of the memberships of its tokens is a conflict of the walk. -/
theorem WalkInv.eq_approx_conflict [DecidableEq α] {T : Transitions α}
    (hT : T.Contract (σ := σ)) {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {nullO : RE α → Option Bool} (hn : NullSound nullO)
    {gsat : α → Option Bool} (hg : GuardSound (σ := σ) gsat)
    {lit : σ → RE α} (hlit : ∀ a, L (lit a) [a])
    {ms : List (Word σ S C × RE α × List Λ)}
    (hms : ∀ p ∈ ms, (⟨.mem p.1 (.memb p.2.1), p.2.2⟩ : DFact α σ S C I Λ) ∈ fs)
    {u w : Word σ S C} {d : List Λ} (heq : (⟨.eq u w, d⟩ : DFact α σ S C I Λ) ∈ fs)
    (fuel : Nat)
    (hr : intersectNonempty (T.cofs m) nullO gsat fuel (toSegments (m := m) lit ms u)
      (toSegments (m := m) lit ms w) = some false)
    (hD : eqApproxDep d ms (u ++ w) ⊆ D) : False := by
  have hE : evalW V u = evalW V w := h _ heq fun x hx => hD (List.mem_append_left _ hx)
  have hM : ∀ p ∈ ms, ∀ t ∈ u ++ w, p.1 = [t] → L p.2.1 (t.eval V) := by
    intro p hp t ht hpt
    have hpD : p.2.2 ⊆ D := by
      intro x hx
      apply hD
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hx⟩
      apply decide_eq_true
      rw [hpt]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    have hm : (View.memb p.2.1 : View α .brz).Holds T (evalW V p.1) := h _ (hms p hp) hpD
    rw [hpt, evalW_singleton] at hm
    exact (View.holds_memb T _ _).mp hm
  refine intersectNonempty_sound hT hn hg fuel (noBotTargets_toSegments lit ms u)
    (noBotTargets_toSegments lit ms w) hr (evalW V u) ⟨?_, ?_⟩
  · exact segsHold_toSegments T hlit V u
      (fun p hp t ht hpt => hM p hp t (List.mem_append_left _ ht) hpt)
  · rw [hE]
    exact segsHold_toSegments T hlit V w
      (fun p hp t ht hpt => hM p hp t (List.mem_append_right _ ht) hpt)

end Abstraction

/-! ## Examples -/

namespace EqApproxExample

/-- Predicates over the alphabet `Bool`: `(p, q)` admits `false` if `p`
and `true` if `q`. Write `a` for `false` and `b` for `true`. -/
local instance toyEBA : EBA (Bool × Bool) Bool where
  models g c := cond c g.2 g.1
  bot := (false, false)
  top := (true, true)
  compl g := (!g.1, !g.2)
  inf g h := (g.1 && h.1, g.2 && h.2)
  sup g h := (g.1 || h.1, g.2 || h.2)
  models_bot c := by cases c <;> rfl
  models_top c := by cases c <;> rfl
  models_compl g c := by cases c <;> rfl
  models_inf g h c := by cases c <;> rfl
  models_sup g h c := by cases c <;> rfl

/-- The cofactors of a predicate and of the star of a predicate. -/
def toyCofs : RE (Bool × Bool) → List ((Bool × Bool) × RE (Bool × Bool))
  | .pred g => [(g, .eps)]
  | .star (.pred g) => [(g, .star (.pred g))]
  | _ => []

def toyLit (c : Bool) : RE (Bool × Bool) := .pred (!c, c)

def toyGsat (g : Bool × Bool) : Option Bool := some (g.1 || g.2)

def toyNull (r : RE (Bool × Bool)) : Option Bool := some (null r)

/-- `a*`. -/
def aStar : RE (Bool × Bool) := .star (.pred (true, false))

/-- The segments of the side `u` of an equation under the memberships `ms`,
over tokens with variables and dependencies in `Nat`. -/
def toySegs (ms : List (Word Bool Nat Nat × RE (Bool × Bool) × List Nat))
    (u : Word Bool Nat Nat) : List (List (View (Bool × Bool) .lant)) :=
  toSegments toyLit ms u

def toyCheck (ms : List (Word Bool Nat Nat × RE (Bool × Bool) × List Nat))
    (u w : Word Bool Nat Nat) : Option Bool :=
  intersectNonempty toyCofs toyNull toyGsat 100 (toySegs ms u) (toySegs ms w)

/-- `x ∈ a*` refutes `x = b`. -/
example : toyCheck [([.var 0], aStar, [1])] [.var 0] [.ch (.lit true)] = some false := by
  decide

/-- `x ∈ a*` does not refute `x = aa`. -/
example : toyCheck [([.var 0], aStar, [1])] [.var 0] [.ch (.lit false), .ch (.lit false)] =
    some true := by
  decide

/-- The two occurrences of `x` are separate segments, so `x·x = a` is not
refuted. -/
example : toyCheck [] [.var 0, .var 0] [.ch (.lit false)] = some true := by
  decide

/-- A membership of two tokens is not used: `x` gets the view `Σ*`. -/
example : toySegs [([.var 0, .var 1], aStar, [1])] [.var 0] = [[.memb RE.fullSeq]] := by
  decide

/-- The dependency joins the equation's with those of the memberships of
its tokens, here `x` but not `y` or `x·y`. -/
example : eqApproxDep [0]
    ([([.var 0], aStar, [1]), ([.var 1], aStar, [2]), ([.var 0, .var 1], aStar, [3])] :
      List (Word Bool Nat Nat × RE (Bool × Bool) × List Nat))
    [.var 0, .ch (.lit true)] = [0, 1] := by
  decide

end EqApproxExample

/-- The search answers non-empty when it reaches an accepting node. -/
example : bfs (fun x : Nat => some (decide (x = 3))) (fun x => some [x + 1, x + 2]) 10 [0] [0] =
    some true := by decide

/-- It does not revisit a node: on the cycle `0 → 1 → 2 → 0` it answers
empty. -/
example : bfs (fun _ : Nat => some false) (fun x => some [(x + 1) % 3]) 10 [0] [0] =
    some false := by decide

/-- Out of fuel, it is undecided. -/
example : bfs (fun _ : Nat => some false) (fun x => some [(x + 1) % 3]) 2 [0] [0] =
    none := by decide

end Z3SeqProofs.NSeq
