import Z3SeqProofs.CofactorTargets

/-
Finiteness of the cofactor closure, part 1: the reduction to an invariant,
and the duplicate-free union chains.

`areEquivalentCore_z3S_complete` answers exactly on every finite list of
states that contains the start state and is closed under cofactors, and by
`cofsClosed_of_cofTargets` closure under `cofTargets` is enough. Such a list
exists as soon as some invariant holds of the start state, is preserved by
`cofTargets`, and has finitely many models (`exists_cofsClosed_of_invariant`);
the answer is then exact once the fuel is twice the number of models
(`areEquivalentCore_z3S_complete_of_invariant`).

The invariant is built from finite sets of building blocks. Union chains are
where repeated states would otherwise pile up: `unionD` folds a
duplicate-free list of the disjuncts of its arguments (`unionSet_nodup`,
`unionD_cases`), and there are finitely many duplicate-free lists over a
finite list (`mem_nodupLists`).
-/
namespace Z3SeqProofs

/-! ## Finitely many duplicate-free lists -/

section Lists
variable {β : Type}

/-- All lists over `X` of length at most `n`. -/
def listsUpTo (X : List β) : Nat → List (List β)
  | 0 => [[]]
  | n + 1 => [] :: X.flatMap fun x => (listsUpTo X n).map (x :: ·)

theorem mem_listsUpTo {X : List β} :
    ∀ (n : Nat) (l : List β), l.length ≤ n → (∀ x ∈ l, x ∈ X) → l ∈ listsUpTo X n
  | 0, [], _, _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _, _ => List.mem_cons_self
  | n + 1, x :: l, h, hX =>
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hX x List.mem_cons_self,
      List.mem_map.mpr ⟨l, mem_listsUpTo n l (Nat.le_of_succ_le_succ h)
        (fun y hy => hX y (List.mem_cons_of_mem _ hy)), rfl⟩⟩)

/-- A duplicate-free list over `X` is no longer than `X`. -/
theorem length_le_of_nodup [DecidableEq β] :
    ∀ (l X : List β), l.Nodup → (∀ x ∈ l, x ∈ X) → l.length ≤ X.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, X, hnd, hX => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ X := hX a List.mem_cons_self
    have h := length_le_of_nodup l (X.erase a) hl fun x hx =>
      (List.mem_erase_of_ne fun (h : x = a) => ha (h ▸ hx)).mpr (hX x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem hmem] at h
    have hpos := List.length_pos_of_mem hmem
    rw [List.length_cons]
    omega

/-- A list of lists that contains every duplicate-free list over `X`. -/
def nodupLists (X : List β) : List (List β) := listsUpTo X X.length

theorem mem_nodupLists [DecidableEq β] {X l : List β} (hl : l.Nodup) (hX : ∀ x ∈ l, x ∈ X) :
    l ∈ nodupLists X :=
  mem_listsUpTo _ l (length_le_of_nodup l X hl hX) hX

end Lists

/-! ## Union chains

`mk_union_core` keeps its set of disjuncts duplicate-free: `add_union_elem`
appends an element only when no member equals it, and swap-removing a member
permutes the rest. This needs the fuel `S.length + 1` that `unionSet` gives
`addUnionElem`: each removal shrinks the set by one. -/

section Swap
variable {α : Type}

theorem perm_swapTail : ∀ S : List (RE α), List.Perm (swapTail S) S
  | [] => List.Perm.refl _
  | x :: xs => by
    have h := List.perm_middle (l₁ := (x :: xs).dropLast)
      (a := (x :: xs).getLast (List.cons_ne_nil x xs)) (l₂ := [])
    rw [List.append_nil, List.dropLast_concat_getLast] at h
    exact h.symm

end Swap

section Union
variable {α σ : Type} [EBA α σ] [DecidableEq α]

theorem unionScan_append (e : RE α) :
    ∀ S : List (RE α), unionScan e S = .append → e ∉ S := by
  intro S
  induction S with
  | nil => intro _; exact List.not_mem_nil
  | cons s rest ih =>
    intro h hmem
    rw [unionScan] at h
    split at h
    · cases h
    rename_i hn1
    split at h
    · cases h
    split at h
    · rename_i hr
      rcases List.mem_cons.mp hmem with he | hmem
      · exact hn1 (Or.inl he.symm)
      · exact ih hr hmem
    · cases h
    · cases h

theorem unionScan_removed_spec (e : RE α) :
    ∀ S S' : List (RE α), unionScan e S = .removed S' →
      S'.length + 1 = S.length ∧ (∀ x ∈ S', x ∈ S) ∧ (S.Nodup → S'.Nodup) := by
  intro S
  induction S with
  | nil => intro S' h; cases h
  | cons s rest ih =>
    intro S' h
    rw [unionScan] at h
    split at h
    · cases h
    split at h
    · cases h
      have hp := perm_swapTail rest
      refine ⟨by rw [hp.length_eq, List.length_cons], fun x hx => ?_, fun hnd => ?_⟩
      · exact List.mem_cons_of_mem _ (hp.mem_iff.mp hx)
      · exact hp.nodup_iff.mpr (List.nodup_cons.mp hnd).2
    split at h
    · cases h
    · cases h
    · rename_i S'' hr
      cases h
      obtain ⟨hlen, hsub, hnd⟩ := ih S'' hr
      refine ⟨by rw [List.length_cons, List.length_cons, hlen], fun x hx => ?_, fun hnd' => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub x hx)
      · obtain ⟨hs, hrest⟩ := List.nodup_cons.mp hnd'
        exact List.nodup_cons.mpr ⟨fun hmem => hs (hsub s hmem), hnd hrest⟩

theorem mem_addUnionElem (e : RE α) :
    ∀ (n : Nat) (S : List (RE α)) (x : RE α), x ∈ addUnionElem e n S → x ∈ S ∨ x = e := by
  intro n
  induction n with
  | zero =>
    intro S x hx
    rw [addUnionElem, List.mem_append, List.mem_singleton] at hx
    exact hx
  | succ n ih =>
    intro S x hx
    rw [addUnionElem] at hx
    split at hx
    · rw [List.mem_append, List.mem_singleton] at hx
      exact hx
    · exact Or.inl hx
    · rename_i S' h
      rcases ih S' x hx with hx | hx
      · exact Or.inl ((unionScan_removed_spec e S S' h).2.1 x hx)
      · exact Or.inr hx

theorem addUnionElem_nodup (e : RE α) :
    ∀ (n : Nat) (S : List (RE α)), S.length < n → S.Nodup → (addUnionElem e n S).Nodup := by
  intro n
  induction n with
  | zero => intro S h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro S hlen hnd
    rw [addUnionElem]
    split
    · rename_i h
      have he := unionScan_append e S h
      refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact fun hae => he (hae ▸ ha)
    · exact hnd
    · rename_i S' h
      obtain ⟨hl, _, hn⟩ := unionScan_removed_spec e S S' h
      exact ih S' (by omega) (hn hnd)

/-- A member of `unionSet S es` is a member of `S` or a non-empty member of `es`. -/
theorem mem_unionSet :
    ∀ (es S : List (RE α)) (x : RE α), x ∈ unionSet S es →
      x ∈ S ∨ (x ∈ es ∧ x.isEmpty = false) := by
  intro es
  induction es with
  | nil =>
    intro S x hx
    rw [unionSet] at hx
    exact Or.inl hx
  | cons e es ih =>
    intro S x hx
    rw [unionSet] at hx
    rcases ih _ x hx with hx | ⟨hx, hne⟩
    · split at hx
      · exact Or.inl hx
      · rename_i he
        rcases mem_addUnionElem e _ S x hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr ⟨List.mem_cons_self, Bool.of_not_eq_true he⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ hx, hne⟩

theorem unionSet_nodup : ∀ (es S : List (RE α)), S.Nodup → (unionSet S es).Nodup := by
  intro es
  induction es with
  | nil =>
    intro S h
    rw [unionSet]
    exact h
  | cons e es ih =>
    intro S h
    rw [unionSet]
    apply ih
    split
    · exact h
    · exact addUnionElem_nodup e _ S (Nat.lt_succ_self _) h

end Union

section Leaf
variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder (RE α)]

/-- `unionD a b` is `a`, `b`, `Σ*`, or the fold of a duplicate-free list of
non-empty disjuncts of `a` and `b`. -/
theorem unionD_cases (a b : RE α) :
    unionD a b = a ∨ unionD a b = b ∨ unionD a b = RE.fullSeq ∨
      ∃ S : List (RE α), S.Nodup ∧ (∀ x ∈ S, x ∈ flatU a ++ flatU b ∧ x.isEmpty = false) ∧
        unionD a b = foldUnion S := by
  unfold unionD
  by_cases h1 : a.isEmpty = true
  · rw [ite_eq_left h1]
    exact Or.inr (Or.inl rfl)
  rw [ite_eq_right h1]
  by_cases h2 : b.isEmpty = true
  · rw [ite_eq_left h2]
    exact Or.inl rfl
  rw [ite_eq_right h2]
  by_cases h3 : a = b
  · rw [ite_eq_left h3]
    exact Or.inl rfl
  rw [ite_eq_right h3]
  by_cases h4 : (a.isFullSeq || b.isFullSeq) = true
  · rw [ite_eq_left h4]
    exact Or.inr (Or.inr (Or.inl rfl))
  rw [ite_eq_right h4]
  by_cases h5 : (flatU a ++ flatU b).any RE.isFullSeq = true
  · rw [ite_eq_left h5]
    exact Or.inr (Or.inr (Or.inl rfl))
  rw [ite_eq_right h5]
  refine Or.inr (Or.inr (Or.inr ⟨unionSet [] (flatU a ++ flatU b),
    unionSet_nodup (flatU a ++ flatU b) [] List.nodup_nil, fun x hx => ?_, rfl⟩))
  rcases mem_unionSet (flatU a ++ flatU b) [] x hx with hx | hx
  · exact absurd hx List.not_mem_nil
  · exact hx

end Leaf

/-! ## From an invariant to a finite closed list -/

section Skeleton
variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder (RE α)]

/-- An invariant that holds of `r0`, is preserved by `cofTargets`, and has
finitely many models (all in `M`) gives a list of states that contains `r0`,
is no longer than `M`, and is closed under the cofactors of `z3CofsS` for
every configuration. -/
theorem exists_cofsClosed_of_invariant (cfg : DeriveCfg α) {Good : RE α → Prop}
    {M : List (RE α)} (hM : ∀ x, Good x → x ∈ M)
    (hstep : ∀ r, Good r → ∀ s ∈ cofTargets r, Good s) {r0 : RE α} (h0 : Good r0) :
    ∃ C : List (RE α), r0 ∈ C ∧ C.length ≤ M.length ∧ (∀ x ∈ C, Good x) ∧
      CofsClosed (z3CofsS (σ := σ) cfg) C := by
  classical
  refine ⟨M.filter fun x => decide (Good x), ?_, List.length_filter_le _ _, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨hM r0 h0, decide_eq_true h0⟩
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · refine cofsClosed_of_cofTargets cfg fun r hr s hs => ?_
    have hgs := hstep r (of_decide_eq_true (List.mem_filter.mp hr).2) s hs
    exact List.mem_filter.mpr ⟨hM s hgs, decide_eq_true hgs⟩

end Skeleton

section Z3S
variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

/-- Completeness from an invariant: if an invariant with finitely many
models (all in `M`) holds of `p ⊕ q` and is preserved by `cofTargets`, and
`ev` decides every guard, then a run with fuel `2 * M.length` answers, and
its answer is exact. -/
theorem areEquivalentCore_z3S_complete_of_invariant {cfg : DeriveCfg α}
    (hcfg : cfg.Sound (σ := σ)) {ev : α → Option Bool} (hsat : EvSat (σ := σ) ev)
    (hev : EvUnsat (σ := σ) ev) (htot : ∀ g, ev g ≠ none) {cd : RE α → Bool}
    (hcd : CdSound (σ := σ) cd) {Good : RE α → Prop} {M : List (RE α)}
    (hM : ∀ x, Good x → x ∈ M) (hstep : ∀ r, Good r → ∀ s ∈ cofTargets r, Good s)
    {p q : RE α} (h0 : Good (smartXor p q)) {fuel : Nat} (hfuel : 2 * M.length ≤ fuel) :
    (areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some true ↔
        ∀ w : List σ, L p w ↔ L q w) ∧
      (areEquivalentCore (z3CofsS (σ := σ) cfg) ev cd fuel p q = some false ↔
        ∃ w : List σ, ¬ (L p w ↔ L q w)) := by
  obtain ⟨C, hr0, hlen, _, hC⟩ := exists_cofsClosed_of_invariant (σ := σ) cfg hM hstep h0
  exact areEquivalentCore_z3S_complete hcfg hsat hev hcd hC (fun _ _ c _ => htot c.1) hr0
    (Nat.le_trans (Nat.mul_le_mul_left 2 hlen) hfuel)

end Z3S

end Z3SeqProofs
