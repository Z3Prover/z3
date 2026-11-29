/-
A minimal, Mathlib-free decidable total order typeclass, together with
the handful of generic instances (`Nat`, `Sum`, lexicographic on `List`)
needed to build a total order on `RE α` by pulling one back along an
injective encoding, rather than re-proving totality/transitivity
directly on the 9-constructor regex type.

Mirrors how Z3's own AST nodes carry an arbitrary-but-fixed total order
(expression IDs, used e.g. by `mk_re_xor`'s `a->get_id() > b->get_id()`
AC-normalization step) -- `TotalOrder` is the abstract counterpart of
"nodes are comparable, whatever that order may be".
-/
namespace Z3SeqProofs

class TotalOrder (α : Type) where
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  decLe : ∀ a b, Decidable (le a b)

set_option warn.classDefReducibility false in
attribute [instance] TotalOrder.decLe

instance : TotalOrder Nat where
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  le_antisymm := Nat.le_antisymm
  le_total := Nat.le_total
  decLe := Nat.decLe

/-- All `inl`s precede all `inr`s; within each side, order via the
component `TotalOrder`. -/
def SumLe {β γ : Type} [TotalOrder β] [TotalOrder γ] : β ⊕ γ → β ⊕ γ → Prop
  | .inl x, .inl y => TotalOrder.le x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr x, .inr y => TotalOrder.le x y

instance {β γ : Type} [TotalOrder β] [TotalOrder γ] : TotalOrder (β ⊕ γ) where
  le := SumLe
  le_refl a := by cases a <;> exact TotalOrder.le_refl _
  le_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;>
      simp only [SumLe] at hab hbc ⊢ <;>
      first
        | trivial
        | exact TotalOrder.le_trans hab hbc
  le_antisymm {a b} hab hba := by
    cases a <;> cases b <;> simp only [SumLe] at hab hba <;>
      first
        | (rw [TotalOrder.le_antisymm hab hba])
        | (exact absurd hba (by simp))
  le_total a b := by
    cases a <;> cases b <;> simp only [SumLe] <;>
      first
        | exact TotalOrder.le_total _ _
        | exact Or.inl trivial
        | exact Or.inr trivial
  decLe a b := by cases a <;> cases b <;> simp only [SumLe] <;> infer_instance

/-- Lexicographic order on lists: shorter-via-prefix (`nil` least),
then compare heads, recursing on tails when heads are equal. -/
inductive ListLe {β : Type} (le : β → β → Prop) : List β → List β → Prop
  | nil (ys : List β) : ListLe le [] ys
  | cons_lt {x y : β} {xs ys : List β} : le x y → x ≠ y → ListLe le (x :: xs) (y :: ys)
  | cons_eq {x : β} {xs ys : List β} : ListLe le xs ys → ListLe le (x :: xs) (x :: ys)

theorem ListLe.refl {β : Type} [TotalOrder β] : ∀ l : List β, ListLe TotalOrder.le l l
  | [] => .nil []
  | _ :: xs => .cons_eq (ListLe.refl xs)

theorem ListLe.trans {β : Type} [TotalOrder β] :
    ∀ {l1 l2 l3 : List β}, ListLe TotalOrder.le l1 l2 → ListLe TotalOrder.le l2 l3 →
      ListLe TotalOrder.le l1 l3
  | [], _, _, _, _ => .nil _
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, h2 => nomatch h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      rcases h1 with _ | ⟨hxy, hxy'⟩ | h1
      · rcases h2 with _ | ⟨hyz, hyz'⟩ | h2
        · exact .cons_lt (TotalOrder.le_trans hxy hyz) (by
            intro hxz; subst hxz
            exact hxy' (TotalOrder.le_antisymm hxy hyz))
        · exact .cons_lt hxy hxy'
      · rcases h2 with _ | ⟨hyz, hyz'⟩ | h2
        · exact .cons_lt hyz hyz'
        · exact .cons_eq (ListLe.trans h1 h2)

theorem ListLe.antisymm {β : Type} [TotalOrder β] :
    ∀ {l1 l2 : List β}, ListLe TotalOrder.le l1 l2 → ListLe TotalOrder.le l2 l1 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h2 => nomatch h2
  | _ :: _, [], h1, _ => nomatch h1
  | x :: xs, y :: ys, h1, h2 => by
      rcases h1 with _ | ⟨hxy, hxy'⟩ | h1
      · rcases h2 with _ | ⟨hyx, hyx'⟩ | h2
        · exact absurd (TotalOrder.le_antisymm hxy hyx) hxy'
        · exact absurd rfl hxy'
      · rcases h2 with _ | ⟨hyx, hyx'⟩ | h2
        · exact absurd rfl hyx'
        · congr 1
          exact ListLe.antisymm h1 h2

theorem ListLe.total {β : Type} [TotalOrder β] :
    ∀ l1 l2 : List β, ListLe TotalOrder.le l1 l2 ∨ ListLe TotalOrder.le l2 l1
  | [], l2 => Or.inl (.nil l2)
  | _ :: _, [] => Or.inr (.nil _)
  | x :: xs, y :: ys => by
      rcases TotalOrder.le_total x y with hxy | hyx
      · by_cases hxy' : x = y
        · subst hxy'
          rcases ListLe.total xs ys with h | h
          · exact Or.inl (.cons_eq h)
          · exact Or.inr (.cons_eq h)
        · exact Or.inl (.cons_lt hxy hxy')
      · by_cases hyx' : y = x
        · subst hyx'
          rcases ListLe.total xs ys with h | h
          · exact Or.inl (.cons_eq h)
          · exact Or.inr (.cons_eq h)
        · exact Or.inr (.cons_lt hyx hyx')

instance ListLe.decidable {β : Type} [TotalOrder β] [DecidableEq β] :
    ∀ l1 l2 : List β, Decidable (ListLe TotalOrder.le l1 l2)
  | [], _ => isTrue (.nil _)
  | _ :: _, [] => isFalse (fun h => nomatch h)
  | x :: xs, y :: ys =>
      if hxy : TotalOrder.le x y then
        if hxy' : x = y then
          match ListLe.decidable xs ys with
          | isTrue h => isTrue (hxy' ▸ .cons_eq h)
          | isFalse h => isFalse (by
              intro hc
              rcases hc with _ | ⟨_, hne⟩ | hc
              · exact absurd hxy' hne
              · exact h hc)
        else
          isTrue (.cons_lt hxy hxy')
      else
        isFalse (by
          intro hc
          rcases hc with _ | ⟨hle, _⟩ | hc
          · exact hxy hle
          · exact hxy (TotalOrder.le_refl x))

instance {β : Type} [TotalOrder β] [DecidableEq β] : TotalOrder (List β) where
  le := ListLe TotalOrder.le
  le_refl := ListLe.refl
  le_trans := ListLe.trans
  le_antisymm := ListLe.antisymm
  le_total := ListLe.total
  decLe := ListLe.decidable

end Z3SeqProofs
