/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The product step is right: an equality that holds, multiplied by a term, holds, where each
product of two terms is the node whose factors are theirs.
-/
import Z3Checker.Proof.Rup
import Z3Checker.Proof.Node

namespace Z3Checker

theorem foldr_mul_append (a b : List Rat) :
    (a ++ b).foldr (· * ·) 1 = a.foldr (· * ·) 1 * b.foldr (· * ·) 1 := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, List.foldr_cons, ih, Rat.mul_assoc]

/-- A product does not depend on the order of its factors. -/
theorem foldr_mul_perm {a b : List Rat} (h : a.Perm b) :
    a.foldr (· * ·) 1 = b.foldr (· * ·) 1 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The value of a term node is the product of the values of its factors. -/
theorem value_factors (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs)
    (a : Nat) :
    (value g ρ σ β φ a).1 = ((factors g a).map fun c => (value g ρ σ β φ c).1).foldr (· * ·) 1 := by
  unfold factors
  split
  · rename_i xs hx
    split
    · rename_i hall
      rw [value_prod hx]
      congr 1
      apply List.map_congr_left
      intro c hc
      have : c < a := by simpa using List.all_eq_true.mp hall c hc
      simp only [this, ↓reduceIte]
    · simp
  · simp

/-- The value of a node with a linear form without a denominator is the form's. -/
theorem lin_den_one {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {w : Nat} {fw : Frac}
    (h : inf[w]?.bind (·.lin) = some fw) (hden : fw.den = 1) :
    fw.lin.eval (av g ρ σ β φ) = (value g ρ σ β φ w).1 := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨iw, hiw, hl⟩ := h
  have hw : w < inf.size := (Array.getElem?_eq_some_iff.mp hiw).1
  have r := hi.lin_eval w hw fw (by rw [(Array.getElem?_eq_some_iff.mp hiw).2]; exact hl) ρ σ β φ
  have e := r.2
  rw [hden] at e
  simpa using e

/-- The integer variable of a node that `intValued` accepts is the node's value. -/
theorem intValued_var {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {a : Nat}
    (h : intValued inf a = true) : (av g ρ σ β φ) (2 * a) = (value g ρ σ β φ a).1 := by
  unfold intValued at h
  split at h
  · rename_i l hl
    simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨ia, hia, hl⟩ := hl
    have ha : a < inf.size := (Array.getElem?_eq_some_iff.mp hia).1
    have r := hi.lin_eval a ha l (by rw [(Array.getElem?_eq_some_iff.mp hia).2]; exact hl) ρ σ β φ
    obtain ⟨z, hz⟩ := Frac.rep_int r h
    rw [av_even, hz, Rat.floor_intCast]
  · simp at h

/-- What `prodLin` adds to `acc` is the coefficient list times the term, in every model. -/
theorem prodLin_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (t : Nat) :
    ∀ (cs : List (Nat × Int)) (ws : List Nat) (acc total : Lin),
      prodLin g inf t cs ws acc = some total →
      total.eval (av g ρ σ β φ) =
        acc.eval (av g ρ σ β φ) + Lin.evalC (av g ρ σ β φ) cs * (value g ρ σ β φ t).1 := by
  intro cs
  induction cs with
  | nil =>
    intro ws acc total h
    cases ws with
    | nil =>
      simp only [prodLin, Option.some.injEq] at h; subst h
      rw [Lin.evalC_nil, Rat.zero_mul, Rat.add_zero]
    | cons w ws => simp [prodLin] at h
  | cons p cs ih =>
    intro ws acc total h
    obtain ⟨v, c⟩ := p
    cases ws with
    | nil => simp [prodLin] at h
    | cons w ws =>
      simp only [prodLin] at h
      split at h
      · rename_i fw hfw
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨hv, hint⟩, hden⟩, hperm⟩ := hc
          rw [ih ws _ total h]
          have hw := lin_den_one hi ρ σ β φ hfw hden
          have hvar := intValued_var hi ρ σ β φ hint
          rw [show 2 * (v / 2) = v by omega] at hvar
          have hprod : (value g ρ σ β φ w).1 =
              (value g ρ σ β φ (v / 2)).1 * (value g ρ σ β φ t).1 := by
            rw [value_factors g ρ σ β φ w, value_factors g ρ σ β φ (v / 2), value_factors g ρ σ β φ t,
              ← foldr_mul_append, ← List.map_append]
            exact foldr_mul_perm ((List.isPerm_iff.mp hperm).map _)
          simp only [Lin.eval_add, Lin.eval_smul, Lin.evalC_cons, hw, hprod, hvar]
          grind
        · simp at h
      · simp at h

/-- A clause that `prodOk` accepts has a true literal key in every model of its premises. -/
theorem prodOk_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ks : List Nat}
    {t : Nat} {ws : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (h : prodOk g inf tab ps ks t ws = true) :
    ks.any (keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ)) = true := by
  unfold prodOk at h
  split at h
  · rename_i ft hft
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hden, h⟩ := h
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i P
      split at h
      · rename_i total htot
        obtain ⟨i, hik, hnode⟩ := List.any_eq_true.mp h
        refine List.any_eq_true.mpr ⟨i, hik, ?_⟩
        rw [keyEval_of_get _ _ β _ (beq_iff_eq.mp hnode) (by simp), normEq_eval]
        have hP : P.eval (av g ρ σ β φ) = 0 := by
          obtain ⟨sub, hsub⟩ := hps _ hp
          simpa [KNode.evalWith] using hsub
        have ht := lin_den_one hi ρ σ β φ hft hden
        have htotal := prodLin_sound hi ρ σ β φ t _ _ _ _ htot
        have : total.eval (av g ρ σ β φ) = P.eval (av g ρ σ β φ) * (value g ρ σ β φ t).1 := by
          rw [htotal, Lin.eval_smul, ht, Lin.eval]; grind
        simp [this, hP]
      · simp at h
    · simp at h
  · simp at h

end Z3Checker
