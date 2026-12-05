import Z3SeqProofs.Loops

/-
Reversal of a regex, and the left and right quotients of a regex by a word.

* `RE.reverse` is `seq_rewriter::mk_re_reverse` on `RE`: concatenation swaps
  its operands, a class is its own reversal, and every other constructor is
  mapped through. `L_reverse`: `L(rev r) = rev L(r)`.
* `derivWord u r` is the derivative of `r` by the word `u`, the derivatives
  by its letters from left to right. `derivWord_correct`: `L(u⁻¹r)` is the
  left quotient `{w | u ++ w ∈ L(r)}`. `foldl_derivative_correct` gives the
  same for any one-letter derivative that is correct, such as a model of
  `seq_regular_simplifier`'s `derivative_char`.
* `L_rightQuot`: reversing, taking the derivative by the reversed word and
  reversing back gives the right quotient `{w | w ++ u ∈ L(r)}`.

The simplifier's `preimage` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
rewrites `u ++ s ∈ r` for a literal `u` to `s ∈ u⁻¹r` by `derivative(r, u)`,
and `s ++ u ∈ r` to `s ∈ rev(rev(u)⁻¹ rev(r))` by
`reverse(derivative(reverse(r), u.reverse()))`. `preimage_prepend` and
`preimage_append` are these two rewrites.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- `mk_re_reverse`: concatenation swaps its operands. -/
def RE.reverse : RE α → RE α
  | .eps => .eps
  | .bot => .bot
  | .pred p => .pred p
  | .union r s => .union r.reverse s.reverse
  | .inter r s => .inter r.reverse s.reverse
  | .concat r s => .concat s.reverse r.reverse
  | .star r => .star r.reverse
  | .compl r => .compl r.reverse
  | .xor r s => .xor r.reverse s.reverse
  | .loop r lo hi => .loop r.reverse lo hi

theorem powL_reverse {P : List σ → Prop} :
    ∀ {k : Nat} {w : List σ}, powL P k w → powL (fun v => P v.reverse) k w.reverse
  | 0, _, h => by
    obtain rfl : _ = [] := h
    rfl
  | k + 1, _, ⟨w1, w2, he, h1, h2⟩ => by
    subst he
    rw [List.reverse_append, powL_add k 1]
    exact ⟨w2.reverse, w1.reverse, rfl, powL_reverse h2, powL_one.mpr (by simpa using h1)⟩

theorem starL_reverse {P : List σ → Prop} {w : List σ} (h : starL P w) :
    starL (fun v => P v.reverse) w.reverse := by
  induction h with
  | nil => exact starL.nil
  | step _ hp _ ih =>
    rw [List.reverse_append]
    exact starL_append ih (starL_single (by simpa using hp))

/-- `L(rev r) = rev L(r)`. -/
theorem L_reverse (r : RE α) (w : List σ) : L r.reverse w ↔ L r w.reverse := by
  induction r generalizing w with
  | eps => simp [RE.reverse, L]
  | bot => simp [RE.reverse, L]
  | pred p =>
    simp only [RE.reverse, L]
    constructor
    · rintro ⟨c, rfl, hc⟩
      exact ⟨c, rfl, hc⟩
    · rintro ⟨c, h, hc⟩
      exact ⟨c, by simpa using congrArg List.reverse h, hc⟩
  | union r s ihr ihs => simp only [RE.reverse, L, ihr, ihs]
  | inter r s ihr ihs => simp only [RE.reverse, L, ihr, ihs]
  | concat r s ihr ihs =>
    simp only [RE.reverse, L, ihr, ihs]
    constructor
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      exact ⟨w2.reverse, w1.reverse, List.reverse_append .., h2, h1⟩
    · rintro ⟨v1, v2, h, h1, h2⟩
      refine ⟨v2.reverse, v1.reverse, ?_, by simpa using h2, by simpa using h1⟩
      rw [← List.reverse_append, ← h, List.reverse_reverse]
  | star r ih =>
    show starL (L r.reverse) w ↔ starL (L r) w.reverse
    constructor
    · intro h
      have := starL_reverse (starL_mono (fun v hv => (ih v).mp hv) h)
      exact starL_mono (fun v hv => by simpa using hv) this
    · intro h
      have := starL_reverse h
      rw [List.reverse_reverse] at this
      exact starL_mono (fun v hv => (ih v).mpr hv) this
  | compl r ih => simp only [RE.reverse, L, ih]
  | xor r s ihr ihs => simp only [RE.reverse, L, ihr, ihs]
  | loop r lo hi ih =>
    show loopL (L r.reverse) lo hi w ↔ loopL (L r) lo hi w.reverse
    constructor
    · rintro ⟨k, h1, h2, hk⟩
      have := powL_reverse (powL_mono (fun v hv => (ih v).mp hv) hk)
      exact ⟨k, h1, h2, powL_mono (fun v hv => by simpa using hv) this⟩
    · rintro ⟨k, h1, h2, hk⟩
      have := powL_reverse hk
      rw [List.reverse_reverse] at this
      exact ⟨k, h1, h2, powL_mono (fun v hv => (ih v).mpr hv) this⟩

/-- Iterating a correct one-letter derivative over a word gives the left
quotient by the word. -/
theorem foldl_derivative_correct (d : σ → RE α → RE α)
    (hd : ∀ (a : σ) (r : RE α) (w : List σ), L (d a r) w ↔ L r (a :: w)) :
    ∀ (u : List σ) (r : RE α) (w : List σ),
      L (u.foldl (fun r a => d a r) r) w ↔ L r (u ++ w)
  | [], _, _ => Iff.rfl
  | a :: u, r, w => (foldl_derivative_correct d hd u (d a r) w).trans (hd a r (u ++ w))

/-- The derivative by a word: the derivatives by its letters, left to right. -/
def derivWord (u : List σ) (r : RE α) : RE α := u.foldl (fun r a => derivative a r) r

/-- `L(u⁻¹r) = {w | u ++ w ∈ L(r)}`. -/
theorem derivWord_correct (u : List σ) (r : RE α) (w : List σ) :
    L (derivWord u r) w ↔ L r (u ++ w) :=
  foldl_derivative_correct derivative (fun a r w => derivative_correct r a w) u r w

/-- `L(rev(rev(u)⁻¹ rev(r))) = {w | w ++ u ∈ L(r)}`. -/
theorem L_rightQuot (u : List σ) (r : RE α) (w : List σ) :
    L (derivWord u.reverse r.reverse).reverse w ↔ L r (w ++ u) := by
  rw [L_reverse, derivWord_correct, L_reverse]
  simp only [List.reverse_append, List.reverse_reverse]

/-- `preimage` for `u ++ s` with a literal `u`: `u ++ s ∈ r ↔ s ∈ u⁻¹r`. -/
theorem preimage_prepend (u : List σ) (r : RE α) (s : List σ) :
    L r (u ++ s) ↔ L (derivWord u r) s :=
  (derivWord_correct u r s).symm

/-- `preimage` for `s ++ u` with a literal `u`: `s ++ u ∈ r ↔ s ∈ rev(rev(u)⁻¹ rev(r))`. -/
theorem preimage_append (u : List σ) (r : RE α) (s : List σ) :
    L r (s ++ u) ↔ L (derivWord u.reverse r.reverse).reverse s :=
  (L_rightQuot u r s).symm

end Z3SeqProofs
