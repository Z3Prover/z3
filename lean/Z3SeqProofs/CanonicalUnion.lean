import Z3SeqProofs.RegexOrder
import Z3SeqProofs.SmartUnionNary

/-
Canonical union representatives: extends `nAryUnion`'s flatten+dedup
core (`SmartUnionNary.lean`) with a sort step, using the `TotalOrder
(RE α)` built in `RegexOrder.lean`. The point, motivating the whole
`TotalOrder` detour: two differently-built unions of the same
underlying set of disjuncts become *syntactically identical* lists
after canonicalization, not just language-equivalent -- which is what
lets a union-find class be represented by (and merging two classes
reduce to a sorted-list-merge over) a single canonical term, with
`DecidableEq (RE α)` alone deciding class-equality.
-/
namespace Z3SeqProofs

/-- `l` is strictly increasing (no duplicates, consecutive-and-hence-
all-pairs related by `<`). The canonical form invariant maintained by
`sortedInsert`/`sortedOfList`. -/
inductive Sorted {β : Type} [TotalOrder β] : List β → Prop
  | nil : Sorted []
  | singleton (x : β) : Sorted [x]
  | cons {x y : β} {l : List β} :
      TotalOrder.le x y → x ≠ y → Sorted (y :: l) → Sorted (x :: y :: l)

theorem Sorted.tail {β : Type} [TotalOrder β] {x : β} {l : List β} (h : Sorted (x :: l)) :
    Sorted l := by
  cases h with
  | singleton => exact .nil
  | cons _ _ h => exact h

/-- Every later element of a sorted list is strictly greater than the
head -- the key fact driving the uniqueness argument below. -/
theorem Sorted.head_lt {β : Type} [TotalOrder β] :
    ∀ {x : β} {l : List β}, Sorted (x :: l) → ∀ z ∈ l, TotalOrder.le x z ∧ x ≠ z
  | _, [], _, z, hz => absurd hz (by simp)
  | _, _ :: _, h, z, hz => by
      rw [List.mem_cons] at hz
      cases h with
      | cons hxy hxy' hrest =>
          rcases hz with rfl | hz
          · exact ⟨hxy, hxy'⟩
          · obtain ⟨hyz, hyz'⟩ := Sorted.head_lt hrest z hz
            refine ⟨TotalOrder.le_trans hxy hyz, fun hxz => ?_⟩
            subst hxz
            exact hyz' (TotalOrder.le_antisymm hyz hxy)

/-- Two sorted lists with the same elements are the same list -- the
canonical-form uniqueness property. -/
theorem Sorted.eq_of_mem_iff {β : Type} [TotalOrder β] :
    ∀ {l1 l2 : List β}, Sorted l1 → Sorted l2 → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hmem => absurd ((hmem _).mpr (List.mem_cons_self ..)) (by simp)
  | _ :: _, [], _, _, hmem => absurd ((hmem _).mp (List.mem_cons_self ..)) (by simp)
  | x :: xs, y :: ys, h1, h2, hmem => by
      have hxy : x = y := by
        rcases TotalOrder.le_total x y with hle | hle
        · have hxmem : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
          rw [List.mem_cons] at hxmem
          rcases hxmem with rfl | hxmem
          · rfl
          · obtain ⟨hyx, hyx'⟩ := h2.head_lt x hxmem
            exact absurd (TotalOrder.le_antisymm hle hyx).symm hyx'
        · have hymem : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
          rw [List.mem_cons] at hymem
          rcases hymem with rfl | hymem
          · rfl
          · obtain ⟨hxy', hxy''⟩ := h1.head_lt y hymem
            exact TotalOrder.le_antisymm hxy' hle
      subst hxy
      have hxs : ∀ z, z ∈ xs ↔ z ∈ ys := by
        intro z
        constructor
        · intro hz
          have hz' : z ∈ x :: ys := (hmem z).mp (List.mem_cons_of_mem x hz)
          rw [List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact absurd rfl (h1.head_lt z hz).2
          · exact hz'
        · intro hz
          have hz' : z ∈ x :: xs := (hmem z).mpr (List.mem_cons_of_mem x hz)
          rw [List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact absurd rfl (h2.head_lt z hz).2
          · exact hz'
      congr 1
      exact Sorted.eq_of_mem_iff h1.tail h2.tail hxs

/-- Inserts `x` into a sorted list, maintaining sortedness and skipping
`x` if it is already present (so the result is still duplicate-free). -/
def sortedInsert {β : Type} [TotalOrder β] [DecidableEq β] (x : β) : List β → List β
  | [] => [x]
  | y :: ys =>
      if x = y then y :: ys
      else if TotalOrder.le x y then x :: y :: ys
      else y :: sortedInsert x ys

theorem mem_sortedInsert {β : Type} [TotalOrder β] [DecidableEq β] (x : β) (l : List β) (z : β) :
    z ∈ sortedInsert x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [sortedInsert]
  | cons y ys ih =>
      show z ∈ (if x = y then y :: ys else if TotalOrder.le x y then x :: y :: ys
          else y :: sortedInsert x ys) ↔ z = x ∨ z ∈ y :: ys
      by_cases hxy : x = y
      · simp only [hxy, ite_true, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact h
      · by_cases hle : TotalOrder.le x y
        · simp only [hxy, ite_false, hle, ite_true, List.mem_cons]
        · simp only [hxy, ite_false, hle, List.mem_cons, ih]
          constructor
          · rintro (rfl | rfl | hz)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hz)
          · rintro (rfl | rfl | hz)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hz)

theorem Sorted.cons_of_lt_all {β : Type} [TotalOrder β] {x : β} {l : List β}
    (hl : Sorted l) (hlt : ∀ z ∈ l, TotalOrder.le x z ∧ x ≠ z) : Sorted (x :: l) := by
  cases l with
  | nil => exact .singleton x
  | cons y ys => exact .cons (hlt y (List.mem_cons_self ..)).1 (hlt y (List.mem_cons_self ..)).2 hl

theorem Sorted.sortedInsert {β : Type} [TotalOrder β] [DecidableEq β] (a : β) :
    ∀ {l : List β}, Sorted l → Sorted (sortedInsert a l) := by
  intro l
  induction l with
  | nil => intro _; exact .singleton a
  | cons y ys ih =>
      intro h
      unfold Z3SeqProofs.sortedInsert
      by_cases hay : a = y
      · simp only [hay, ite_true]; exact h
      · by_cases hle : TotalOrder.le a y
        · simp only [hay, ite_false, hle, ite_true]
          exact .cons hle hay h
        · simp only [hay, ite_false, hle]
          apply Sorted.cons_of_lt_all (ih h.tail)
          intro w hw
          rw [mem_sortedInsert] at hw
          rcases hw with rfl | hw
          · refine ⟨?_, Ne.symm hay⟩
            rcases TotalOrder.le_total w y with h' | h'
            · exact absurd h' hle
            · exact h'
          · exact h.head_lt w hw

/-- Folds `sortedInsert` over a list, producing the canonical (sorted,
duplicate-free) representative of its set of elements. -/
def sortedOfList {β : Type} [TotalOrder β] [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => sortedInsert x (sortedOfList xs)

theorem Sorted.sortedOfList {β : Type} [TotalOrder β] [DecidableEq β] (l : List β) :
    Sorted (sortedOfList l) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact Sorted.sortedInsert x ih

theorem mem_sortedOfList {β : Type} [TotalOrder β] [DecidableEq β] (l : List β) (z : β) :
    z ∈ sortedOfList l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortedOfList]
  | cons x xs ih =>
      simp only [sortedOfList, mem_sortedInsert, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr h)

theorem sortedOfList_correct {β : Type} [TotalOrder β] [DecidableEq β]
    (l : List β) (P : β → Prop) :
    (∃ r ∈ sortedOfList l, P r) ↔ (∃ r ∈ l, P r) := by
  constructor
  · rintro ⟨r, hr, hP⟩; exact ⟨r, (mem_sortedOfList l r).mp hr, hP⟩
  · rintro ⟨r, hr, hP⟩; exact ⟨r, (mem_sortedOfList l r).mpr hr, hP⟩

variable {α σ : Type} [EBA α σ]

/-- The canonical union representative: flattens both operands, then
sorts and dedups via `sortedOfList` -- a drop-in replacement for
`nAryUnion`'s flatten+`dedupUnion` core (`SmartUnionNary.lean`), with
the key extra property `canonicalUnion_unique` below. -/
def canonicalUnion [DecidableEq α] [TotalOrder (RE α)] (a b : RE α) : List (RE α) :=
  sortedOfList (flattenUnion a ++ flattenUnion b)

theorem canonicalUnion_correct [DecidableEq α] [TotalOrder (RE α)] (a b : RE α) (w : List σ) :
    (∃ r ∈ canonicalUnion a b, L r w) ↔ L (.union a b : RE α) w := by
  unfold canonicalUnion
  rw [sortedOfList_correct, exists_mem_append, flattenUnion_correct, flattenUnion_correct]
  simp only [L]

theorem Sorted.canonicalUnion [DecidableEq α] [TotalOrder (RE α)] (a b : RE α) :
    Sorted (canonicalUnion a b) :=
  Sorted.sortedOfList _

/-- The point of the whole `TotalOrder`/`Sorted` detour: two pairs whose
flattened disjunct sets agree (as plain membership, no ordering or
dedup needed from the caller) produce the *same list*, not just
language-equivalent ones -- this is what lets a union-find class be
compared for equality via `DecidableEq (RE α)` on its canonical
representative. -/
theorem canonicalUnion_unique [DecidableEq α] [TotalOrder (RE α)] {a b a' b' : RE α}
    (hmem : ∀ r, r ∈ flattenUnion a ++ flattenUnion b ↔ r ∈ flattenUnion a' ++ flattenUnion b') :
    canonicalUnion a b = canonicalUnion a' b' :=
  Sorted.eq_of_mem_iff (Sorted.sortedOfList _) (Sorted.sortedOfList _)
    (fun r => (mem_sortedOfList _ r).trans ((hmem r).trans (mem_sortedOfList _ r).symm))

end Z3SeqProofs
