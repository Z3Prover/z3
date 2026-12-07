import Z3SeqProofs.TotalOrder
import Z3SeqProofs.Regex

/-
A total order on `RE α`, built by pulling one back along an injective
pre-order encoding into `List (Nat ⊕ α)`, given `[TotalOrder α]` on the
leaf predicates. Needed for canonical (ordered, flattened, deduped)
union representatives -- see `SmartUnionNary.lean`'s docstring and the
discussion motivating this file: a union-find class, represented by
its members' canonical union, needs two different unions of the same
underlying set of disjuncts to be *syntactically* identical, which an
order (not just `DecidableEq`) is what provides.
-/
namespace Z3SeqProofs

/-- `Option Nat` into `Nat`, injectively: `none ↦ 0`, `some n ↦ n + 1`. -/
def optCode : Option Nat → Nat
  | none => 0
  | some n => n + 1

theorem optCode_injective {a b : Option Nat} (h : optCode a = optCode b) : a = b := by
  cases a <;> cases b <;> simp_all [optCode]

/-- Pre-order (node-first) traversal of `r` into a flat list of
constructor tags (`Nat`) interleaved with leaf predicate values (`α`).
Mirrors how Polish notation is unambiguous without parentheses: each
tag has a fixed, known arity (the number of recursively-encoded
children that follow it), so the flat sequence is uniquely decodable
-- proved directly as `encode_injective_aux` below, rather than via an
explicit decoder. A loop's tag is followed by its two bounds, the upper
one coded by `optCode`, and then by its body. -/
def RE.encode {α : Type} : RE α → List (Nat ⊕ α)
  | .eps        => [.inl 0]
  | .bot        => [.inl 1]
  | .pred p     => [.inl 2, .inr p]
  | .union r s  => .inl 3 :: (RE.encode r ++ RE.encode s)
  | .inter r s  => .inl 4 :: (RE.encode r ++ RE.encode s)
  | .concat r s => .inl 5 :: (RE.encode r ++ RE.encode s)
  | .star r     => .inl 6 :: RE.encode r
  | .compl r    => .inl 7 :: RE.encode r
  | .xor r s    => .inl 8 :: (RE.encode r ++ RE.encode s)
  | .loop r lo hi => .inl 9 :: .inl lo :: .inl (optCode hi) :: RE.encode r

/-- The key injectivity fact, strengthened to carry an arbitrary common
suffix (`rest1`/`rest2`) along: this is what makes the induction go
through on the two-child constructors, where naive injectivity of
`encode` alone isn't a strong enough induction hypothesis to split
`encode r ++ encode s` at the right point. -/
theorem RE.encode_injective_aux {α : Type} (a : RE α) :
    ∀ (b : RE α) (rest1 rest2 : List (Nat ⊕ α)),
      RE.encode a ++ rest1 = RE.encode b ++ rest2 → a = b ∧ rest1 = rest2 := by
  induction a with
  | eps =>
      intro b rest1 rest2 h
      cases b with
      | eps => simpa using h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | bot =>
      intro b rest1 rest2 h
      cases b with
      | bot => simpa using h
      | eps => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | pred p =>
      intro b rest1 rest2 h
      cases b with
      | pred q =>
          simp only [RE.encode, List.cons_append, List.nil_append,
            List.cons.injEq, Sum.inr.injEq] at h
          exact ⟨by rw [h.2.1], h.2.2⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | union r s ihr ihs =>
      intro b rest1 rest2 h
      cases b with
      | union r' s' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq,
            List.append_assoc] at h
          obtain ⟨hr, h2⟩ := ihr r' _ _ h.2
          obtain ⟨hs, h3⟩ := ihs s' _ _ h2
          exact ⟨by rw [hr, hs], h3⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | inter r s ihr ihs =>
      intro b rest1 rest2 h
      cases b with
      | inter r' s' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq,
            List.append_assoc] at h
          obtain ⟨hr, h2⟩ := ihr r' _ _ h.2
          obtain ⟨hs, h3⟩ := ihs s' _ _ h2
          exact ⟨by rw [hr, hs], h3⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | concat r s ihr ihs =>
      intro b rest1 rest2 h
      cases b with
      | concat r' s' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq,
            List.append_assoc] at h
          obtain ⟨hr, h2⟩ := ihr r' _ _ h.2
          obtain ⟨hs, h3⟩ := ihs s' _ _ h2
          exact ⟨by rw [hr, hs], h3⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | star r ih =>
      intro b rest1 rest2 h
      cases b with
      | star r' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq] at h
          obtain ⟨hr, hrest⟩ := ih r' _ _ h.2
          exact ⟨by rw [hr], hrest⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | compl r ih =>
      intro b rest1 rest2 h
      cases b with
      | compl r' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq] at h
          obtain ⟨hr, hrest⟩ := ih r' _ _ h.2
          exact ⟨by rw [hr], hrest⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | xor r s ihr ihs =>
      intro b rest1 rest2 h
      cases b with
      | xor r' s' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq,
            List.append_assoc] at h
          obtain ⟨hr, h2⟩ := ihr r' _ _ h.2
          obtain ⟨hs, h3⟩ := ihs s' _ _ h2
          exact ⟨by rw [hr, hs], h3⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | loop _ _ _ => simp [RE.encode] at h
  | loop r lo hi ih =>
      intro b rest1 rest2 h
      cases b with
      | loop r' lo' hi' =>
          simp only [RE.encode, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
          obtain ⟨hr, hrest⟩ := ih r' _ _ h.2.2.2
          exact ⟨by rw [hr, h.2.1, optCode_injective h.2.2.1], hrest⟩
      | eps => simp [RE.encode] at h
      | bot => simp [RE.encode] at h
      | pred p => simp [RE.encode] at h
      | union _ _ => simp [RE.encode] at h
      | inter _ _ => simp [RE.encode] at h
      | concat _ _ => simp [RE.encode] at h
      | star _ => simp [RE.encode] at h
      | compl _ => simp [RE.encode] at h
      | xor _ _ => simp [RE.encode] at h

theorem RE.encode_injective {α : Type} {a b : RE α} (h : RE.encode a = RE.encode b) :
    a = b :=
  (RE.encode_injective_aux a b [] [] (by simpa using h)).1

instance {α : Type} [TotalOrder α] [DecidableEq α] : TotalOrder (RE α) where
  le a b := TotalOrder.le (RE.encode a) (RE.encode b)
  le_refl a := TotalOrder.le_refl (RE.encode a)
  le_trans hab hbc := TotalOrder.le_trans hab hbc
  le_antisymm hab hba := RE.encode_injective (TotalOrder.le_antisymm hab hba)
  le_total a b := TotalOrder.le_total (RE.encode a) (RE.encode b)
  decLe a b := TotalOrder.decLe (RE.encode a) (RE.encode b)

end Z3SeqProofs
