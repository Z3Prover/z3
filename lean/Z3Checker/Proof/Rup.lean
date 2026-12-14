/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

Soundness of reverse unit propagation: a clause that `rupOk` accepts holds under every
assignment of node truth values that satisfies the clauses of the database.
-/
import Z3Checker.Check

namespace Z3Checker

/-- Literal `l` is true when node `|l| - 1` has truth value `l > 0`. -/
def litTrue (val : Nat → Bool) (l : Int) : Bool := val (l.natAbs - 1) == decide (l > 0)

/-- Every assigned node has its value under `val`. -/
def Consistent (val : Nat → Bool) (asg : Std.HashMap Nat Bool) : Prop :=
  ∀ v b, asg[v]? = some b → val v = b

theorem Consistent.insert {val : Nat → Bool} {asg : Std.HashMap Nat Bool} (h : Consistent val asg)
    {v : Nat} {b : Bool} (hv : val v = b) : Consistent val (asg.insert v b) := by
  intro w c hw
  rw [Std.HashMap.getElem?_insert] at hw
  by_cases hvw : v = w
  · subst hvw; simp at hw; rw [hv, hw]
  · have : (v == w) = false := by simpa using hvw
    rw [this] at hw; exact h w c hw

/-- An assigned literal is true exactly when its assigned value matches its sign. -/
theorem litTrue_of_asg {val : Nat → Bool} {asg : Std.HashMap Nat Bool} (h : Consistent val asg)
    {l : Int} {v : Bool} (hv : asg[l.natAbs - 1]? = some v) : litTrue val l = (v == decide (l > 0)) := by
  simp [litTrue, h _ _ hv]

def accTrue (val : Nat → Bool) : Option Int → Bool
  | some a => litTrue val a
  | none => false

theorem classify_conflict {val : Nat → Bool} {asg : Std.HashMap Nat Bool} (h : Consistent val asg) :
    ∀ (c : List Int) (acc : Option Int), classify asg c acc = .conflict →
      acc = none ∧ c.any (litTrue val) = false := by
  intro c
  induction c with
  | nil => intro acc hc; cases acc <;> simp_all [classify]
  | cons l ls ih =>
    intro acc hc
    simp only [classify] at hc
    split at hc
    · rename_i v hv
      split at hc
      · simp at hc
      · rename_i hne
        have := ih acc hc
        refine ⟨this.1, ?_⟩
        simp only [List.any_cons, this.2, Bool.or_false]
        rw [litTrue_of_asg h hv]; simpa using hne
    · rename_i hv
      split at hc
      · have := ih _ hc; simp at this
      · simp at hc

theorem classify_unit {val : Nat → Bool} {asg : Std.HashMap Nat Bool} (h : Consistent val asg) :
    ∀ (c : List Int) (acc : Option Int) (l : Int), classify asg c acc = .unit l →
      (accTrue val acc || c.any (litTrue val)) = true → litTrue val l = true := by
  intro c
  induction c with
  | nil => intro acc l hc ht; cases acc <;> simp_all [classify, accTrue]
  | cons x xs ih =>
    intro acc l hc ht
    simp only [classify] at hc
    split at hc
    · rename_i v hv
      split at hc
      · simp at hc
      · rename_i hne
        apply ih acc l hc
        have hx : litTrue val x = false := by rw [litTrue_of_asg h hv]; simpa using hne
        simpa [hx] using ht
    · rename_i hv
      split at hc
      · apply ih _ l hc
        simp only [List.any_cons] at ht
        simpa [accTrue, *] using ht
      · simp at hc

/-- The clauses of the database hold. -/
def DbHolds (val : Nat → Bool) (db : Array (Option (Array Int))) : Prop :=
  ∀ (i : Nat) (c : Array Int), db[i]? = some (some c) → c.toList.any (litTrue val) = true

theorem rupGo_sound {val : Nat → Bool} {db : Array (Option (Array Int))} (hdb : DbHolds val db) :
    ∀ (hints : List Nat) (asg : Std.HashMap Nat Bool), Consistent val asg →
      rupGo db asg hints = true → False := by
  intro hints
  induction hints with
  | nil => intro asg _ h; simp [rupGo] at h
  | cons i is ih =>
    intro asg hc h
    simp only [rupGo] at h
    split at h
    · rename_i c hdi
      have hcl := hdb i c hdi
      split at h
      · rename_i hk
        have := (classify_conflict hc c.toList none hk).2
        simp_all
      · rename_i l hk
        apply ih _ _ h
        apply hc.insert
        have := classify_unit hc c.toList none l hk (by simpa [accTrue] using hcl)
        simp [litTrue] at this
        cases hl : decide (l > 0) <;> simp_all
      · simp at h
    · simp at h

theorem foldl_consistent (val : Nat → Bool) :
    ∀ (lits : List Int) (asg : Std.HashMap Nat Bool), Consistent val asg →
      lits.any (litTrue val) = false →
      Consistent val (lits.foldl (fun asg l => asg.insert (l.natAbs - 1) (!decide (l > 0))) asg) := by
  intro lits
  induction lits with
  | nil => intro asg h _; simpa using h
  | cons l ls ih =>
    intro asg h hl
    simp only [List.any_cons, Bool.or_eq_false_iff] at hl
    apply ih _ _ hl.2
    apply h.insert
    have := hl.1
    simp [litTrue] at this
    cases hv : val (l.natAbs - 1) <;> cases hd : decide (l > 0) <;> simp_all

/-- A clause accepted by `rupOk` holds when the database's clauses do. -/
theorem rupOk_sound {val : Nat → Bool} {db : Array (Option (Array Int))} (hdb : DbHolds val db)
    {lits : Array Int} {hints : Array Nat} (h : rupOk db lits hints = true) :
    lits.toList.any (litTrue val) = true := by
  cases hl : lits.toList.any (litTrue val)
  · exfalso
    unfold rupOk at h
    rw [← Array.foldl_toList] at h
    exact rupGo_sound hdb _ _ (foldl_consistent val _ _ (by intro v b hv; simp at hv) hl) h
  · rfl

end Z3Checker
