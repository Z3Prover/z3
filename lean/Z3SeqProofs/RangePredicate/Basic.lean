/-!
# Canonical character-range predicates (`seq::range_predicate`)

This formalizes the *actual* algorithm used by `seq::range_predicate`
(`src/ast/rewriter/seq_range_predicate.{h,cpp}`), not just an abstract
"list of ranges" model: a canonical, sorted, disjoint, non-adjacent range
vector, with linear-sweep (two-pointer merge) Boolean operations that both
preserve canonical form and are correct relative to pointwise character
membership.

A `RangePred maxChar` bundles the range list with a proof that it is in
canonical form, so every value of the type is canonical by construction,
exactly as every `range_predicate` satisfies `well_formed()`.

The development in this file and in `Union`, `Intersection`, `Complement`
and `Extensionality` is ported from a stand-alone, Mathlib-based
formalization of the same algebra (`z3-range-eba`). The definitions and
theorem statements are unchanged, except that the De Morgan laws
(`RangePred.compl_sup_eq`, `RangePred.compl_inf_eq`) name the operations
instead of using Mathlib's lattice notation. The proofs were adapted:
Mathlib tactics such as `split_ifs`, `tauto` and `by_contra` are replaced
by core ones, with a few helper lemmas. In place of the original's
`EffectiveBooleanAlgebra` instance, `Z3SeqProofs.RangePredicate` packages
the operations as an `EBA`, and adds the remaining `range_predicate`
operations: the factories, difference, symmetric difference, equality,
order and the witness.
-/
namespace Z3SeqProofs

/-- The character domain: `0, 1, ..., maxChar`. -/
abbrev Alphabet (maxChar : Nat) := Fin (maxChar + 1)

/-- A single range is well-formed on its own: non-empty, in bounds. -/
def RangeOk (maxChar : Nat) (r : Nat × Nat) : Prop := r.1 ≤ r.2 ∧ r.2 ≤ maxChar

/-- Canonical form, matching `seq::range_predicate::well_formed()`:
sorted by lower bound, each range non-empty and in bounds, and
consecutive ranges separated by a gap of at least one character
(`prev_hi + 1 < lo`, which also forces strict sorting). -/
def IsCanonical (maxChar : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | [r] => RangeOk maxChar r
  | r₁ :: r₂ :: rs => RangeOk maxChar r₁ ∧ r₁.2 + 1 < r₂.1 ∧ IsCanonical maxChar (r₂ :: rs)

theorem IsCanonical.tail {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonical maxChar (r :: rs)) : IsCanonical maxChar rs := by
  cases rs with
  | nil => trivial
  | cons r' rs' => exact h.2.2

theorem IsCanonical.head {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonical maxChar (r :: rs)) : RangeOk maxChar r := by
  cases rs with
  | nil => exact h
  | cons r' rs' => exact h.1

/-- Consecutive ranges of a canonical list are separated by a gap of at
least one character. -/
theorem IsCanonical.sorted_gap {maxChar : Nat} :
    ∀ {rs : List (Nat × Nat)} (r₁ r₂ : Nat × Nat) (l : List (Nat × Nat)),
      rs = r₁ :: r₂ :: l → IsCanonical maxChar rs → r₁.2 + 1 < r₂.1
  | _, r₁, r₂, l, rfl, h => h.2.1

/-- Every element of a canonical list's tail has a lower bound at least
that of the head. -/
theorem IsCanonical.le_head_of_mem {maxChar : Nat} :
    ∀ {r₀ : Nat × Nat} {rs : List (Nat × Nat)}, IsCanonical maxChar (r₀ :: rs) →
      ∀ r ∈ rs, r₀.1 ≤ r.1
  | r₀, r₁ :: rs, h, r, hr => by
      obtain ⟨h1lo, h1hi⟩ := h.1
      have hgap : r₀.2 + 1 < r₁.1 := h.2.1
      cases hr with
      | head => omega
      | tail _ hmem =>
          have htail : IsCanonical maxChar (r₁ :: rs) := h.2.2
          have hind := IsCanonical.le_head_of_mem htail r hmem
          obtain ⟨hr1lo, hr1hi⟩ := htail.head
          omega

/-- A canonical range predicate over the domain `[0, maxChar]`: the
`m_ranges` vector of a `seq::range_predicate`, together with its
`well_formed()` invariant. -/
structure RangePred (maxChar : Nat) where
  ranges : List (Nat × Nat)
  canonical : IsCanonical maxChar ranges

/-- Character-level membership test, usable without constructing a `Fin`.
(`maxChar` is not needed computationally, only to document the domain a
caller intends; it stays explicit so `modelsNat_iff`'s statement reads
naturally.) This is `range_predicate::contains`, as a linear scan rather
than the C++ binary search; on a canonical list both return the same
answer. -/
def modelsNat (_maxChar : Nat) (ranges : List (Nat × Nat)) (c : Nat) : Bool :=
  ranges.any (fun r => r.1 ≤ c && c ≤ r.2)

def RangePred.modelsB (p : RangePred maxChar) (c : Alphabet maxChar) : Bool :=
  modelsNat maxChar p.ranges c.val

theorem modelsNat_iff (maxChar : Nat) (ranges : List (Nat × Nat)) (c : Nat) :
    modelsNat maxChar ranges c = true ↔ ∃ r ∈ ranges, r.1 ≤ c ∧ c ≤ r.2 := by
  simp [modelsNat, List.any_eq_true]

theorem modelsB_iff (p : RangePred maxChar) (c : Alphabet maxChar) :
    p.modelsB c = true ↔ ∃ r ∈ p.ranges, r.1 ≤ c.val ∧ c.val ≤ r.2 :=
  modelsNat_iff maxChar p.ranges c.val

/-- Small Bool/Prop bridging helper. -/
theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## `bot` and `top` -/

/-- `range_predicate::empty`. -/
def RangePred.botV (maxChar : Nat) : RangePred maxChar := ⟨[], trivial⟩

/-- `range_predicate::top`. -/
def RangePred.topV (maxChar : Nat) : RangePred maxChar :=
  ⟨[(0, maxChar)], And.intro (Nat.zero_le maxChar) (Nat.le_refl maxChar)⟩

theorem botV_correct (maxChar : Nat) (c : Alphabet maxChar) :
    (RangePred.botV maxChar).modelsB c = false := by
  simp [RangePred.modelsB, modelsNat, RangePred.botV]

theorem topV_correct (maxChar : Nat) (c : Alphabet maxChar) :
    (RangePred.topV maxChar).modelsB c = true := by
  rw [modelsB_iff]
  exact ⟨(0, maxChar), by simp [RangePred.topV], Nat.zero_le _, by omega⟩

/-! ## Descending canonical form (for back-growing accumulators)

`IsCanonicalDesc` is the mirror image of `IsCanonical`: sorted by
*decreasing* lower bound. It lets an accumulator built by prepending
(an O(1) operation, unlike appending to a `List`) be reasoned about with
the same direct cons-recursion as `IsCanonical`, with the connection to
the real (ascending, "forward") representation made only once, via
`IsCanonicalDesc.reverse`, when the accumulator is finally reversed. -/

def IsCanonicalDesc (maxChar : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | [r] => RangeOk maxChar r
  | r₁ :: r₂ :: rs => RangeOk maxChar r₁ ∧ r₂.2 + 1 < r₁.1 ∧ IsCanonicalDesc maxChar (r₂ :: rs)

theorem IsCanonicalDesc.tail {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonicalDesc maxChar (r :: rs)) : IsCanonicalDesc maxChar rs := by
  cases rs with
  | nil => trivial
  | cons r' rs' => exact h.2.2

theorem IsCanonicalDesc.head {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonicalDesc maxChar (r :: rs)) : RangeOk maxChar r := by
  cases rs with
  | nil => exact h
  | cons r' rs' => exact h.1

/-- Every element of a descending-canonical list's tail has an upper
bound strictly below the head's lower bound. -/
theorem IsCanonicalDesc.hi_lt_head_of_mem {maxChar : Nat} :
    ∀ {r₀ : Nat × Nat} {rs : List (Nat × Nat)}, IsCanonicalDesc maxChar (r₀ :: rs) →
      ∀ r ∈ rs, r.2 < r₀.1
  | r₀, r₁ :: rs, h, r, hr => by
      have hgap : r₁.2 + 1 < r₀.1 := h.2.1
      cases hr with
      | head => omega
      | tail _ hmem =>
          have htail : IsCanonicalDesc maxChar (r₁ :: rs) := h.2.2
          have hind := IsCanonicalDesc.hi_lt_head_of_mem htail r hmem
          obtain ⟨hr1lo, hr1hi⟩ := htail.head
          omega

/-- Appending a single range after every element of an ascending
canonical list, given its lower bound clears every existing range's
upper bound, preserves canonicity. (A plain "for every element" gap
hypothesis rather than "for the last element only" — equivalent here
since canonicity already makes every earlier element's bound even
slacker, and this form needs no `getLast?` bookkeeping.) -/
theorem isCanonical_append_singleton (maxChar : Nat) (r : Nat × Nat) (hr : RangeOk maxChar r) :
    ∀ l : List (Nat × Nat), IsCanonical maxChar l → (∀ r' ∈ l, r'.2 + 1 < r.1) →
      IsCanonical maxChar (l ++ [r])
  | [], _, _ => by simpa [IsCanonical] using hr
  | [x], hx, hgap => by
      have hgapxr : x.2 + 1 < r.1 := hgap x (List.mem_cons_self ..)
      exact ⟨hx, hgapxr, by simpa [IsCanonical] using hr⟩
  | x :: y :: ys, hl, hgap => by
      have hxok : RangeOk maxChar x := hl.1
      have hgapxy : x.2 + 1 < y.1 := hl.2.1
      have htail : IsCanonical maxChar (y :: ys) := hl.2.2
      have hgap' : ∀ r' ∈ y :: ys, r'.2 + 1 < r.1 :=
        fun r' hr' => hgap r' (List.mem_cons_of_mem x hr')
      have hind := isCanonical_append_singleton maxChar r hr (y :: ys) htail hgap'
      exact ⟨hxok, hgapxy, hind⟩

theorem IsCanonicalDesc.reverse {maxChar : Nat} :
    ∀ {l : List (Nat × Nat)}, IsCanonicalDesc maxChar l → IsCanonical maxChar l.reverse
  | [], _ => trivial
  | [r], hr => by simpa [IsCanonical, IsCanonicalDesc] using hr
  | r₁ :: r₂ :: rs, h => by
      have hr1 : RangeOk maxChar r₁ := h.1
      have hgap : r₂.2 + 1 < r₁.1 := h.2.1
      have htail : IsCanonicalDesc maxChar (r₂ :: rs) := h.2.2
      have hind : IsCanonical maxChar (r₂ :: rs).reverse := htail.reverse
      have hgap' : ∀ r' ∈ (r₂ :: rs).reverse, r'.2 + 1 < r₁.1 := by
        intro r' hr'
        have hmem : r' ∈ r₂ :: rs := List.mem_reverse.mp hr'
        obtain ⟨hr2lo, hr2hi⟩ := htail.head
        cases hmem with
        | head => omega
        | tail _ hmem' =>
            have hlt := IsCanonicalDesc.hi_lt_head_of_mem htail r' hmem'
            omega
      have : IsCanonical maxChar ((r₂ :: rs).reverse ++ [r₁]) :=
        isCanonical_append_singleton maxChar r₁ hr1 _ hind hgap'
      simpa [List.reverse_cons] using this

theorem modelsNat_reverse (maxChar : Nat) (l : List (Nat × Nat)) (c : Nat) :
    modelsNat maxChar l.reverse c = modelsNat maxChar l c := by
  apply bool_ext
  rw [modelsNat_iff, modelsNat_iff]
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r, List.mem_reverse.mp hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨r, List.mem_reverse.mpr hr, h⟩

end Z3SeqProofs
