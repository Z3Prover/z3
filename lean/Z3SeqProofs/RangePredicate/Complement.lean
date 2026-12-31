import Z3SeqProofs.RangePredicate.Intersection

/-!
# Complement (`complV`), faithfully modeling `range_predicate::operator~`

The C++ implementation is a single linear sweep over the (sorted,
canonical) input ranges, tracking a `cursor` starting at `0`: for each
range `(lo, hi)` it fills the gap `[cursor, lo - 1]` if nonempty, then
advances `cursor` past `hi` (stopping early, without overflow, once a
range reaches `maxChar`). After the last range, if characters remain up
to `maxChar` it fills the final trailing gap.

No accumulator or merging is needed (gaps between already-disjoint,
non-adjacent canonical ranges are automatically disjoint and
non-adjacent too), so — like intersection, and unlike union — the
result is built directly in forward order.

The "fill the gap before this range, if any" step is factored into
`complGap`, proven correct once and reused at every step (including the
final trailing gap, via a `[]`/singleton choice of what follows it),
mirroring how `pushIf` was factored out for intersection.
-/

namespace Z3SeqProofs

/-- Every element of `l` has a lower bound at least `cursor`. -/
def CursorLe (cursor : Nat) (l : List (Nat × Nat)) : Prop := ∀ r ∈ l, cursor ≤ r.1

/-- `modelsNat`'s Bool-valued negation, as a plain iff: lets `= false`
facts be manipulated with ordinary propositional tactics instead of
Bool-specific rewriting at every step. -/
theorem modelsNat_eq_false_iff (maxChar : Nat) (l : List (Nat × Nat)) (c : Nat) :
    modelsNat maxChar l c = false ↔ ¬ (modelsNat maxChar l c = true) := by
  cases modelsNat maxChar l c <;> simp

/-- The "head is out of range or tail doesn't model it" characterization
of a canonical cons list *not* modeling `c`. -/
theorem modelsNat_cons_eq_false_iff (maxChar : Nat) (r : Nat × Nat) (rs : List (Nat × Nat))
    (c : Nat) :
    modelsNat maxChar (r :: rs) c = false ↔ (c < r.1 ∨ r.2 < c) ∧ modelsNat maxChar rs c = false := by
  rw [modelsNat_eq_false_iff, modelsNat_cons_iff, modelsNat_eq_false_iff]
  constructor
  · intro h
    refine ⟨?_, fun hrs => h (Or.inr hrs)⟩
    exact Decidable.byContradiction fun hcon => h (Or.inl (by omega))
  · rintro ⟨h1, h2⟩ (⟨ha, hb⟩ | hrs)
    · omega
    · exact h2 hrs

/-- Prepend the gap `(cursor, lo - 1)` to `rest2`, if that gap is
nonempty (i.e. `cursor < lo`). Matches one step of `operator~`'s sweep:
fill the space just before the current range (or, when called with
`lo = maxChar + 1`, the final trailing gap after the last range). -/
def complGap (cursor lo : Nat) (rest2 : List (Nat × Nat)) : List (Nat × Nat) :=
  if cursor < lo then (cursor, lo - 1) :: rest2 else rest2

theorem complGap_canonical (maxChar cursor lo : Nat) (rest2 : List (Nat × Nat))
    (_hcursorlo : cursor ≤ lo) (hlomax : lo ≤ maxChar + 1)
    (hrest2 : IsCanonical maxChar rest2) (hgap : AllAbove rest2 lo) :
    IsCanonical maxChar (complGap cursor lo rest2) := by
  unfold complGap
  split
  · rcases rest2 with _ | ⟨r', rest2'⟩
    · exact ⟨(by omega : cursor ≤ lo - 1), (by omega : lo - 1 ≤ maxChar)⟩
    · refine ⟨⟨(by omega : cursor ≤ lo - 1), (by omega : lo - 1 ≤ maxChar)⟩, ?_, hrest2⟩
      have := hgap r' (List.mem_cons_self ..)
      show lo - 1 + 1 < r'.1
      omega
  · exact hrest2

theorem complGap_cursorLe (cursor lo : Nat) (rest2 : List (Nat × Nat))
    (hcursorlo : cursor ≤ lo) (hrest2 : CursorLe lo rest2) :
    CursorLe cursor (complGap cursor lo rest2) := by
  unfold complGap
  split
  · intro r hr
    cases hr with
    | head => omega
    | tail _ hmem => have := hrest2 r hmem; omega
  · intro r hr
    have := hrest2 r hr
    omega

theorem complGap_models_iff (maxChar cursor lo : Nat) (rest2 : List (Nat × Nat)) (c : Nat)
    (hcursorlo : cursor ≤ lo) :
    modelsNat maxChar (complGap cursor lo rest2) c = true ↔
      modelsNat maxChar rest2 c = true ∨ (cursor ≤ c ∧ c < lo) := by
  unfold complGap
  split
  · rw [modelsNat_cons_iff]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · right; omega
      · left; exact h
    · rintro (h | ⟨h1, h2⟩)
      · right; exact h
      · left; omega
  · constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exfalso; omega

/-! ## The single-pointer gap-filling sweep -/

/-- Fill the gaps of `l` (and the final trailing gap up to `maxChar`)
within `[cursor, maxChar]`. Matches `operator~`'s sweep; `cursor` plays
the role of the C++ loop's local `cursor` variable, threaded explicitly
instead of mutated. Structurally recursive (unlike `unionAux` and
`interAux`), so it reduces by plain kernel evaluation. -/
def complAux (maxChar : Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], cursor => if cursor ≤ maxChar then [(cursor, maxChar)] else []
  | (lo, hi) :: rest, cursor =>
      complGap cursor lo (if hi ≥ maxChar then [] else complAux maxChar rest (hi + 1))

theorem complAux_correct (maxChar : Nat) :
    ∀ (l : List (Nat × Nat)) (cursor : Nat), IsCanonical maxChar l → CursorLe cursor l →
      IsCanonical maxChar (complAux maxChar l cursor) ∧
      CursorLe cursor (complAux maxChar l cursor) ∧
      ∀ c, modelsNat maxChar (complAux maxChar l cursor) c = true ↔
        cursor ≤ c ∧ c ≤ maxChar ∧ modelsNat maxChar l c = false
  | [], cursor, _, _ => by
      unfold complAux
      split
      next h =>
        refine ⟨⟨h, Nat.le_refl maxChar⟩, ?_, fun c => ?_⟩
        · intro r hr
          rw [List.mem_singleton] at hr
          subst hr
          exact Nat.le_refl cursor
        · rw [modelsNat_iff]
          constructor
          · rintro ⟨r, hr, hc1, hc2⟩
            rw [List.mem_singleton] at hr
            subst hr
            exact ⟨hc1, hc2, by simp [modelsNat]⟩
          · rintro ⟨hc1, hc2, _⟩
            exact ⟨(cursor, maxChar), List.mem_singleton_self _, hc1, hc2⟩
      next =>
        refine ⟨trivial, fun _ hr => absurd hr List.not_mem_nil, fun c => ?_⟩
        simp only [modelsNat, List.any_nil, Bool.false_eq_true, false_iff]
        rintro ⟨hc1, hc2, _⟩
        omega
  | (lo, hi) :: rest, cursor, hcanon, hcursor => by
      obtain ⟨hoklo, hokhi⟩ : RangeOk maxChar (lo, hi) := hcanon.head
      have hcurlo : cursor ≤ lo := hcursor (lo, hi) (List.mem_cons_self ..)
      unfold complAux
      split
      · -- hi ≥ maxChar : the last range reaches the domain boundary, so
        -- canonicity forces `rest` to be empty.
        have hrest_nil : rest = [] := by
          rcases rest with _ | ⟨r', rest'⟩
          · rfl
          · exfalso
            have hgap : hi + 1 < r'.1 := hcanon.2.1
            obtain ⟨hr1, hr2⟩ : RangeOk maxChar r' := hcanon.2.2.head
            omega
        subst hrest_nil
        refine ⟨complGap_canonical maxChar cursor lo [] hcurlo (by omega) trivial
            (fun _ hr => absurd hr List.not_mem_nil),
          complGap_cursorLe cursor lo [] hcurlo (fun _ hr => absurd hr List.not_mem_nil),
          fun c => ?_⟩
        rw [complGap_models_iff maxChar cursor lo [] c hcurlo, modelsNat_cons_eq_false_iff]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · simp [modelsNat] at h
          · exact ⟨by omega, by omega, Or.inl (by omega), by simp [modelsNat]⟩
        · rintro ⟨hc1, hc2, hc3, _⟩
          right
          rcases hc3 with hc3 | hc3
          · exact ⟨hc1, hc3⟩
          · exfalso; omega
      · -- hi < maxChar : continue the sweep over `rest`.
        have hcursorRest : CursorLe (hi + 1) rest :=
          fun r' hr' => Nat.le_of_lt (IsCanonical.allAbove_tail hcanon r' hr')
        have ih := complAux_correct maxChar rest (hi + 1) hcanon.tail hcursorRest
        have hgapAbove : AllAbove (complAux maxChar rest (hi + 1)) lo :=
          fun r hr => by have := ih.2.1 r hr; omega
        refine ⟨complGap_canonical maxChar cursor lo _ hcurlo (by omega) ih.1 hgapAbove,
          complGap_cursorLe cursor lo _ hcurlo (fun r hr => by have := ih.2.1 r hr; omega),
          fun c => ?_⟩
        rw [complGap_models_iff maxChar cursor lo _ c hcurlo, ih.2.2, modelsNat_cons_eq_false_iff]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
          · exact ⟨by omega, by omega, Or.inr (by omega), h3⟩
          · have hP : modelsNat maxChar rest c = false := by
              rw [modelsNat_eq_false_iff]
              intro hm
              have := IsCanonical.lt_of_models_tail hcanon hm
              omega
            exact ⟨by omega, by omega, Or.inl h2, hP⟩
        · rintro ⟨h1, h2, (h3 | h3), h4⟩
          · exact Or.inr ⟨h1, h3⟩
          · exact Or.inl ⟨by omega, h2, h4⟩
termination_by l _ => l.length

/-! ## Packaging as `RangePred.complV` -/

/-- `range_predicate::operator~`. -/
def RangePred.complV (p : RangePred maxChar) : RangePred maxChar :=
  ⟨complAux maxChar p.ranges 0,
   (complAux_correct maxChar p.ranges 0 p.canonical (fun r _ => Nat.zero_le r.1)).1⟩

theorem complV_correct (p : RangePred maxChar) (c : Alphabet maxChar) :
    (RangePred.complV p).modelsB c = !(p.modelsB c) := by
  apply bool_ext
  have hc := c.isLt
  have hcorrect := (complAux_correct maxChar p.ranges 0
    (p.canonical) (fun r _ => Nat.zero_le r.1)).2.2 c.val
  show modelsNat maxChar (complAux maxChar p.ranges 0) c.val = true ↔ _
  rw [hcorrect]
  rw [Bool.not_eq_true']
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨Nat.zero_le _, by omega, h⟩

end Z3SeqProofs
