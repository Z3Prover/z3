/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

`flatten`, `andOfOrs` and `internAll` keep the table good and denote what they build.
-/
import Z3Checker.Proof.Tab

namespace Z3Checker

/-- Conjunction (`isAnd`) or disjunction of `e` over `l`. -/
def comb (isAnd : Bool) (e : Nat → Bool) (l : List Nat) : Bool :=
  if isAnd then l.all e else l.any e

@[simp] theorem comb_nil (isAnd : Bool) (e : Nat → Bool) : comb isAnd e [] = isAnd := by
  cases isAnd <;> rfl

theorem comb_append (isAnd : Bool) (e : Nat → Bool) (a b : List Nat) :
    comb isAnd e (a ++ b) = (if isAnd then comb isAnd e a && comb isAnd e b
      else comb isAnd e a || comb isAnd e b) := by
  cases isAnd <;> simp [comb]

theorem comb_cons (isAnd : Bool) (e : Nat → Bool) (x : Nat) (l : List Nat) :
    comb isAnd e (x :: l) = (if isAnd then e x && comb isAnd e l else e x || comb isAnd e l) := by
  cases isAnd <;> simp [comb]

/-- Which keys a table built: id `i` below the size, evaluating as `f` in every model. -/
def Den (tab : Tab) (i : Nat) (f : IVal → (Nat → Bool) → (Nat → Bool) → Bool) : Prop :=
  i < tab.nodes.size ∧ ∀ (ρ : IVal) β nv, keyEval tab.nodes ρ β nv i = f ρ β nv

/-- The step result of `flatten`: the members so far denote the same combination. -/
theorem flatten_fold {tab : Tab} (hg : tab.Good) (isAnd : Bool) :
    ∀ (ids : List Nat) (acc : Array Nat), (∀ x ∈ acc.toList, x < tab.nodes.size) →
      (∀ x ∈ ids, x < tab.nodes.size) →
      match ids.foldl (flattenStep tab isAnd) (some acc) with
      | some out => (∀ x ∈ out.toList, x < tab.nodes.size) ∧ ∀ (ρ : IVal) (β nv : Nat → Bool),
          comb isAnd (keyEval tab.nodes ρ β nv) out.toList =
            comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ ids)
      | none => ∀ (ρ : IVal) (β nv : Nat → Bool),
          comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ ids) = !isAnd := by
  intro ids
  induction ids with
  | nil => intro acc hacc _; simpa using hacc
  | cons i is ih =>
    intro acc hacc hids
    have hi : i < tab.nodes.size := hids i (by simp)
    have his : ∀ x ∈ is, x < tab.nodes.size := fun x hx => hids x (by simp [hx])
    simp only [List.foldl_cons]
    -- the none case absorbs: folding from none stays none
    have hnone : ∀ (l : List Nat), l.foldl (flattenStep tab isAnd) none = none := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih' => simpa [flattenStep] using ih'
    cases hk : tab.nodes[i]? with
    | none => exact absurd hk (by simp [hi])
    | some k =>
      have hev : ∀ (ρ : IVal) (β nv : Nat → Bool), keyEval tab.nodes ρ β nv i =
          k.evalWith ρ β nv (keyEval tab.nodes ρ β nv) :=
        fun ρ β nv => keyEval_of_get _ ρ β nv hk (hg.wf i k hk)
      have hmem : ∀ c ∈ k.members, c < tab.nodes.size := fun c hc => by
        have := hg.wf i k hk c hc; omega
      have key : ∀ (acc' : Array Nat), (∀ x ∈ acc'.toList, x < tab.nodes.size) →
          (∀ (ρ : IVal) (β nv : Nat → Bool), comb isAnd (keyEval tab.nodes ρ β nv) (acc'.toList ++ is) =
            comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ i :: is)) →
          flattenStep tab isAnd (some acc) i = some acc' →
          match is.foldl (flattenStep tab isAnd) (flattenStep tab isAnd (some acc) i) with
          | some out => (∀ x ∈ out.toList, x < tab.nodes.size) ∧ ∀ (ρ : IVal) (β nv : Nat → Bool),
              comb isAnd (keyEval tab.nodes ρ β nv) out.toList =
                comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ i :: is)
          | none => ∀ (ρ : IVal) (β nv : Nat → Bool),
              comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ i :: is) = !isAnd := by
        intro acc' hacc' hsame hstep
        rw [hstep]
        have h := ih acc' hacc' his
        split at h
        · exact ⟨h.1, fun ρ β nv => (h.2 ρ β nv).trans (hsame ρ β nv)⟩
        · exact fun ρ β nv => (hsame ρ β nv).symm.trans (h ρ β nv)
      have hpush : (∀ x ∈ (acc.push i).toList, x < tab.nodes.size) := by
        intro x hx; simp at hx; rcases hx with hx | hx
        · exact hacc x (by simpa using hx)
        · omega
      have hpushEq : ∀ (ρ : IVal) (β nv : Nat → Bool),
          comb isAnd (keyEval tab.nodes ρ β nv) ((acc.push i).toList ++ is) =
            comb isAnd (keyEval tab.nodes ρ β nv) (acc.toList ++ i :: is) := by
        intro ρ β nv; simp
      cases k with
      | const v =>
        by_cases hv : v = isAnd
        · subst hv
          apply key acc hacc _ (by simp [flattenStep, hk])
          intro ρ β nv
          rw [comb_append, comb_append, comb_cons, hev]
          cases v <;> simp [KNode.evalWith]
        · have hstep : flattenStep tab isAnd (some acc) i = none := by
            simp [flattenStep, hk]; exact hv
          rw [hstep, hnone]
          intro ρ β nv
          rw [comb_append, comb_cons, hev]
          cases v <;> cases isAnd <;> simp_all [KNode.evalWith]
      | and ms =>
        cases isAnd
        · exact key (acc.push i) hpush hpushEq (by simp [flattenStep, hk])
        · by_cases hs : ms.size ≤ spliceMax
          · apply key (acc ++ ms) _ _ (by simp [flattenStep, hk, hs])
            · intro x hx; simp at hx; rcases hx with hx | hx
              · exact hacc x (by simpa using hx)
              · exact hmem x (by simpa [KNode.members] using hx)
            · intro ρ β nv
              simp [comb, hev, KNode.evalWith, Array.all_eq]
          · exact key (acc.push i) hpush hpushEq (by simp [flattenStep, hk, hs])
      | or ms =>
        cases isAnd
        · by_cases hs : ms.size ≤ spliceMax
          · apply key (acc ++ ms) _ _ (by simp [flattenStep, hk, hs])
            · intro x hx; simp at hx; rcases hx with hx | hx
              · exact hacc x (by simpa using hx)
              · exact hmem x (by simpa [KNode.members] using hx)
            · intro ρ β nv
              simp [comb, hev, KNode.evalWith, Array.any_eq]
          · exact key (acc.push i) hpush hpushEq (by simp [flattenStep, hk, hs])
        · exact key (acc.push i) hpush hpushEq (by simp [flattenStep, hk])
      | le _ | lt _ | eq _ _ | b _ _ | atom _ _ =>
        exact key (acc.push i) hpush hpushEq (by simp [flattenStep, hk])

/-- What a table operation returns: a good table extending the old one, and an id denoting `f`
(old keys evaluated in the old table). -/
def Builds (tab : Tab) (r : Nat × Tab) (f : IVal → (Nat → Bool) → (Nat → Bool) → Bool) : Prop :=
  r.2.Good ∧ tab.Le r.2 ∧ Den r.2 r.1 f

theorem intern_builds {tab : Tab} (hg : tab.Good) (k : KNode)
    (hk : ∀ c ∈ k.members, c < tab.nodes.size) :
    Builds tab (tab.intern k) (fun ρ β nv => k.evalWith ρ β nv (keyEval tab.nodes ρ β nv)) := by
  obtain ⟨g, le, lt, ev⟩ := intern_spec hg k hk
  exact ⟨g, le, lt, fun ρ β nv => by rw [ev, evalWith_le le ρ β nv k hk]⟩

theorem flatten_builds {tab : Tab} (hg : tab.Good) (isAnd : Bool) (ids : List Nat)
    (hids : ∀ x ∈ ids, x < tab.nodes.size) :
    Builds tab (flatten tab isAnd ids) (fun ρ β nv => comb isAnd (keyEval tab.nodes ρ β nv) ids) := by
  have hf := flatten_fold hg isAnd ids #[] (by simp) hids
  unfold flatten
  split
  · rename_i heq
    rw [heq] at hf
    obtain ⟨g, le, den⟩ := intern_builds hg (.const !isAnd) (by simp [KNode.members])
    refine ⟨g, le, den.1, fun ρ β nv => ?_⟩
    have := hf ρ β nv
    simp only [List.nil_append] at this
    rw [den.2]; dsimp only; rw [this]; simp [KNode.evalWith]
  · rename_i out heq
    rw [heq] at hf
    obtain ⟨hlt, hev⟩ := hf
    split
    · rename_i h1
      have hx : out.toList = [out[0]] := by
        apply List.ext_getElem (by simp [h1])
        intro i _ hi2; simp at hi2; subst hi2; simp
      refine ⟨hg, Tab.Le.refl _, hlt _ (by simp), fun ρ β nv => ?_⟩
      have := hev ρ β nv
      rw [hx] at this
      simp only [List.nil_append] at this
      dsimp only; rw [← this]; cases isAnd <;> simp [comb]
    · split
      · rename_i _ h0
        obtain ⟨g, le, den⟩ := intern_builds hg (.const isAnd) (by simp [KNode.members])
        refine ⟨g, le, den.1, fun ρ β nv => ?_⟩
        have := hev ρ β nv
        rw [show out.toList = [] by simpa using h0] at this
        rw [den.2]; simp only [List.nil_append] at this; dsimp only; rw [← this]
        simp [KNode.evalWith]
      · have hm : ∀ c ∈ (if isAnd then KNode.and out else KNode.or out).members, c < tab.nodes.size := by
          intro c hc; cases isAnd <;> simp [KNode.members] at hc <;> exact hlt c (by simpa using hc)
        obtain ⟨g, le, den⟩ := intern_builds hg _ hm
        refine ⟨g, le, den.1, fun ρ β nv => ?_⟩
        rw [den.2]
        have := hev ρ β nv
        simp only [List.nil_append] at this
        dsimp only; rw [← this]
        cases isAnd <;> simp [KNode.evalWith, comb, Array.all_eq, Array.any_eq]

theorem Builds.mono {tab : Tab} {r : Nat × Tab} {f} (h : Builds tab r f) {i : Nat}
    (hi : i < tab.nodes.size) (ρ : IVal) (β nv : Nat → Bool) :
    keyEval r.2.nodes ρ β nv i = keyEval tab.nodes ρ β nv i := h.2.1.keyEval ρ β nv hi

theorem Builds.congr {tab : Tab} {r : Nat × Tab} {f g} (h : Builds tab r f)
    (e : ∀ (ρ : IVal) β nv, f ρ β nv = g ρ β nv) : Builds tab r g :=
  ⟨h.1, h.2.1, h.2.2.1, fun ρ β nv => (h.2.2.2 ρ β nv).trans (e ρ β nv)⟩

theorem Builds.trans {a : Tab} {r1 r2 : Nat × Tab} {f g} (h1 : Builds a r1 f) (h2 : Builds r1.2 r2 g) :
    r2.2.Good ∧ a.Le r2.2 := ⟨h2.1, h1.2.1.trans h2.2.1⟩

theorem andOfOrs_builds {tab : Tab} (hg : tab.Good) (x1 y1 x2 y2 : Nat)
    (h : x1 < tab.nodes.size ∧ y1 < tab.nodes.size ∧ x2 < tab.nodes.size ∧ y2 < tab.nodes.size) :
    Builds tab (andOfOrs tab x1 y1 x2 y2) (fun ρ β nv =>
      let e := keyEval tab.nodes ρ β nv
      (e x1 || e y1) && (e x2 || e y2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold andOfOrs
  dsimp only
  have b1 := flatten_builds hg false [x1, y1] (by simp; omega)
  have le1 := b1.2.1
  have b2 := flatten_builds b1.1 false [x2, y2] (by simp; have := le1.size; omega)
  have le2 := b2.2.1
  have b3 := flatten_builds b2.1 true [(flatten tab false [x1, y1]).1, (flatten (flatten tab false [x1, y1]).2 false [x2, y2]).1]
    (by
      have := b1.2.2.1; have := b2.2.2.1; have := le2.size
      intro x hx; simp at hx; omega)
  refine ⟨b3.1, le1.trans (le2.trans b3.2.1), b3.2.2.1, fun ρ β nv => ?_⟩
  rw [b3.2.2.2]
  simp only [comb, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte]
  have e1 := b1.2.2.2 ρ β nv
  have e2 := b2.2.2.2 ρ β nv
  simp only [comb, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at e1 e2
  rw [le2.keyEval ρ β nv b1.2.2.1, e1, e2, le1.keyEval ρ β nv h3, le1.keyEval ρ β nv h4]

end Z3Checker
