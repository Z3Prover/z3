/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The congruence step is right: two applications of one function symbol to arguments that are
equal under the premises have one value.
-/
import Z3Checker.Proof.Rup
import Z3Checker.Proof.Node

namespace Z3Checker

/-- Arguments that `argsEq` accepts have equal values, as the two applications read them, in
every model of the premises. -/
theorem argsEq_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ)) (na nb : Nat) :
    ∀ (xs ys : List Nat), argsEq inf ps na nb xs ys = true →
      xs.map (fun a => if a < na then value g ρ σ β φ a else (0, false)) =
        ys.map (fun a => if a < nb then value g ρ σ β φ a else (0, false)) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => rfl
    | cons y ys => simp [argsEq] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [argsEq] at h
    | cons y ys =>
      simp only [argsEq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hx, hy⟩, hxy⟩, hrest⟩ := h
      simp only [List.map_cons, hx, hy, ↓reduceIte, ih ys hrest, List.cons.injEq, and_true]
      rcases Bool.or_eq_true_iff.mp hxy with he | hm
      · rw [beq_iff_eq.mp he]
      · split at hm
        · rename_i lx ly hlx hly
          have hk := Bool.or_eq_true_iff.mp hm
          simp only [Option.bind_eq_some_iff] at hlx hly
          obtain ⟨ix, hix, hlx⟩ := hlx
          obtain ⟨iy, hiy, hly⟩ := hly
          have hxs : x < inf.size := (Array.getElem?_eq_some_iff.mp hix).1
          have hys : y < inf.size := (Array.getElem?_eq_some_iff.mp hiy).1
          have rx := hi.lin_eval x hxs lx (by rw [(Array.getElem?_eq_some_iff.mp hix).2]; exact hlx) ρ σ β φ
          have ry := hi.lin_eval y hys ly (by rw [(Array.getElem?_eq_some_iff.mp hiy).2]; exact hly) ρ σ β φ
          have hev : (normEq (lx.diff ly) true).evalWith (av g ρ σ β φ) β (holds g ρ σ β φ) (fun _ => false) = true := by
            rcases hk with hk | hk
            · rw [beq_iff_eq.mp hk]; rfl
            · obtain ⟨sub, hsub⟩ := hps _ (List.contains_iff_mem.mp hk)
              exact (KNode.evalWith_congr (av g ρ σ β φ) β _ (normEq (lx.diff ly) true) _ sub (by simp)).trans hsub
          rw [normEq_eval] at hev
          have h1 : (value g ρ σ β φ x).1 = (value g ρ σ β φ y).1 :=
            (Frac.cmp_signs rx ry).2.2.1.mp (by simpa using hev)
          exact Prod.ext h1 ((hi.lin_snd x hxs lx (by rw [(Array.getElem?_eq_some_iff.mp hix).2]; exact hlx) ρ σ β φ).trans
            (hi.lin_snd y hys ly (by rw [(Array.getElem?_eq_some_iff.mp hiy).2]; exact hly) ρ σ β φ).symm)
        · simp at hm

/-- A conclusion that `congrLit` accepts holds in every model of the premises. -/
theorem congrLit_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ)) {l : Int}
    (h : congrLit g inf ps l = true) : litTrue (holds g ρ σ β φ) l = true := by
  simp only [congrLit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  split at h
  · rename_i a b he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    split at h
    · rename_i f i xs f' i' ys hga hgb
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hargs⟩ := h
      have hval : value g ρ σ β φ a = value g ρ σ β φ b := by
        rw [value_app hga, value_app hgb, argsEq_sound hi ρ σ β φ hps a b _ _ hargs]
      simp only [litTrue, hl, decide_true, beq_true, holds]
      rw [value]
      simp only [he, ha, hb, ↓reduceIte, hval, decide_true]
    · simp at h
  · simp at h

end Z3Checker
