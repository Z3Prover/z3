/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

`ReadOverWrite` has a model: the property that an asserted `Node.arr` states of two function
symbols is satisfiable, for any number of pairs at once, so a theorem about the models of a
certificate that asserts it is not vacuous for that reason. In the model here an array is the
list of its writes, numbered: `store` adds a write to the list with the given number, `select`
looks an index up in it, latest write first.
-/
import Z3Checker.Basic

namespace Z3Checker

/-! ## Numbering lists of writes -/

/-- A pair of naturals as one positive natural: `2 ^ a * (2 * b + 1)`. -/
def pairN : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pairN a b

theorem pairN_pos : ∀ (a b : Nat), 0 < pairN a b
  | 0, b => by simp only [pairN]; omega
  | a + 1, b => by have := pairN_pos a b; simp only [pairN]; omega

theorem pairN_inj : ∀ (a b c d : Nat), pairN a b = pairN c d → a = c ∧ b = d
  | 0, b, 0, d, h => by simp only [pairN] at h; omega
  | 0, b, c + 1, d, h => by simp only [pairN] at h; omega
  | a + 1, b, 0, d, h => by simp only [pairN] at h; omega
  | a + 1, b, c + 1, d, h => by
    simp only [pairN] at h
    have := pairN_inj a b c d (by omega)
    omega

/-- A list of naturals as one natural. -/
def listN : List Nat → Nat
  | [] => 0
  | a :: l => pairN a (listN l)

theorem listN_inj : ∀ (l m : List Nat), listN l = listN m → l = m
  | [], [], _ => rfl
  | [], b :: m, h => by have := pairN_pos b (listN m); simp only [listN] at h; omega
  | a :: l, [], h => by have := pairN_pos a (listN l); simp only [listN] at h; omega
  | a :: l, b :: m, h => by
    simp only [listN] at h
    obtain ⟨h1, h2⟩ := pairN_inj _ _ _ _ h
    rw [h1, listN_inj l m h2]

theorem map_inj {α : Type} {f : α → Nat} (hf : ∀ x y, f x = f y → x = y) :
    ∀ (l m : List α), l.map f = m.map f → l = m
  | [], [], _ => rfl
  | [], b :: m, h => by simp at h
  | a :: l, [], h => by simp at h
  | a :: l, b :: m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj hf l m h.2]

def intN (z : Int) : Nat := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat + 1

theorem intN_inj (x y : Int) (h : intN x = intN y) : x = y := by
  unfold intN at h
  split at h <;> split at h <;> omega

def ratN (q : Rat) : Nat := pairN (intN q.num) q.den

theorem ratN_inj (p q : Rat) (h : ratN p = ratN q) : p = q := by
  obtain ⟨h1, h2⟩ := pairN_inj _ _ _ _ h
  exact Rat.ext (intN_inj _ _ h1) h2

/-- A value, as `value` gives it: a number and a truth value. -/
def valN (p : Rat × Bool) : Nat := pairN (ratN p.1) (if p.2 then 1 else 0)

theorem valN_inj (p q : Rat × Bool) (h : valN p = valN q) : p = q := by
  obtain ⟨h1, h2⟩ := pairN_inj _ _ _ _ h
  refine Prod.ext (ratN_inj _ _ h1) ?_
  cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq] at h2 <;> rfl

/-- The writes of an array, latest first: the indices and the number written. -/
abbrev Writes := List (List (Rat × Bool) × Rat)

def writeN (w : List (Rat × Bool) × Rat) : Nat := pairN (listN (w.1.map valN)) (ratN w.2)

theorem writeN_inj (v w : List (Rat × Bool) × Rat) (h : writeN v = writeN w) : v = w := by
  obtain ⟨h1, h2⟩ := pairN_inj _ _ _ _ h
  exact Prod.ext (map_inj valN_inj _ _ (listN_inj _ _ h1)) (ratN_inj _ _ h2)

def writesN (h : Writes) : Nat := listN (h.map writeN)

theorem writesN_inj (g h : Writes) (e : writesN g = writesN h) : g = h :=
  map_inj writeN_inj _ _ (listN_inj _ _ e)

/-- The writes with the number `n`; any writes when `n` is no number of writes. -/
noncomputable def writesOf (n : Int) : Writes :=
  Classical.epsilon fun w : Writes => (writesN w : Int) = n

theorem writesOf_writesN (w : Writes) : writesOf (writesN w : Int) = w :=
  writesN_inj _ _ (Int.ofNat_inj.mp
    (Classical.epsilon_spec (p := fun x : Writes => (writesN x : Int) = (writesN w : Int)) ⟨w, rfl⟩))

/-! ## The model -/

/-- The number written at the indices `js`, latest write first; 0 where nothing was written. -/
def readWrites (js : List (Rat × Bool)) : Writes → Rat
  | [] => 0
  | (is, r) :: h => if js = is then r else readWrites js h

/-- `store`: the array given by number, the indices, the value; the number of the array with
the write added. -/
noncomputable def storeModel : List (Rat × Bool) → Rat
  | [] => 0
  | a :: rest =>
    match rest.getLast? with
    | some v => (((writesN ((rest.dropLast, v.1) :: writesOf a.1.floor) : Nat) : Int) : Rat)
    | none => 0

/-- `select`: the array given by number, the indices. -/
noncomputable def selectModel : List (Rat × Bool) → Rat
  | [] => 0
  | a :: js => readWrites js (writesOf a.1.floor)

/-- **Read-over-write has a model.** For any choice of which function symbols are stores, one
interpretation makes every pair of a symbol that is none with one that is satisfy
`ReadOverWrite`. -/
theorem readOverWrite_model (isStore : Nat → Bool) :
    ∃ φ : Funs, ∀ sel sto, isStore sel = false → isStore sto = true → ReadOverWrite φ sel sto := by
  refine ⟨fun f => if isStore f then storeModel else selectModel, ?_⟩
  intro sel sto hsel hsto a is v
  simp only [hsel, hsto, ↓reduceIte, Bool.false_eq_true]
  have hs : storeModel (a :: (is ++ [v])) =
      (((writesN ((is, v.1) :: writesOf a.1.floor) : Nat) : Int) : Rat) := by
    simp [storeModel]
  have hd : writesOf ((((storeModel (a :: (is ++ [v]))).floor : Rat), false) : Rat × Bool).1.floor =
      (is, v.1) :: writesOf a.1.floor := by
    rw [hs]
    simp only [Rat.floor_intCast]
    exact writesOf_writesN _
  refine ⟨?_, fun js hne => ?_⟩
  · show readWrites is (writesOf _) = v.1
    rw [hd]; simp [readWrites]
  · show readWrites js (writesOf _) = readWrites js (writesOf a.1.floor)
    rw [hd]; simp [readWrites, hne]

end Z3Checker
