/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The equality-chain step is right: nodes linked by a path of pairs that are equal under the
premises have one value, so an equality between the two ends holds.
-/
import Z3Checker.Proof.Congr

namespace Z3Checker

/-- Nodes that `nodesEq` accepts have one value in every model of the premises: the one pair of
arguments `[x]`, `[y]` that `argsEq` accepts. -/
theorem nodesEq_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true) {x y : Nat}
    (h : nodesEq g inf tab ps ts x y = true) : value g ρ σ β φ x = value g ρ σ β φ y := by
  have ha : argsEq g inf tab ps ts (x + 1) (y + 1) [x] [y] = true := by
    unfold nodesEq at h
    simp only [argsEq, Nat.lt_add_one, decide_true, Bool.true_and, Bool.and_true]
    split at h <;> simp_all
    exact h.imp_right Or.inl
  have := argsEq_sound hg hi ρ σ β φ hps hts (x + 1) (y + 1) [x] [y] ha
  simpa using this

/-- The ends of a path that `linksEq` accepts have one value in every model of the premises. -/
theorem linksEq_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true) :
    ∀ (ms : List Nat) (x y : Nat), linksEq g inf tab ps ts x ms y = true →
      value g ρ σ β φ x = value g ρ σ β φ y := by
  intro ms
  induction ms with
  | nil => intro x y h; exact nodesEq_sound hg hi ρ σ β φ hps hts h
  | cons m ms ih =>
    intro x y h
    simp only [linksEq, Bool.and_eq_true] at h
    exact (nodesEq_sound hg hi ρ σ β φ hps hts h.1).trans (ih m y h.2)

/-- A conclusion that `chainLit` accepts holds in every model of the premises, whatever the
edges and the premise set the path was searched with. -/
theorem chainLit_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true)
    {pset : Std.HashSet KNode} {edges : List (Nat × Nat)} {l : Int}
    (h : chainLit g inf tab ps ts pset edges l = true) : litTrue (holds g ρ σ β φ) l = true := by
  simp only [chainLit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  split at h
  · rename_i a b he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    have hval : value g ρ σ β φ a = value g ρ σ β φ b := linksEq_sound hg hi ρ σ β φ hps hts _ a b h
    simp only [litTrue, hl, decide_true, beq_true, holds]
    rw [value]
    simp only [he, ha, hb, ↓reduceIte, hval, decide_true]
  · simp at h

end Z3Checker
