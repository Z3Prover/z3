import Z3SeqProofs.RangePredicate.Union

/-!
# Intersection (`infV`), faithfully modeling `range_predicate::operator&`

The C++ implementation is a linear two-pointer sweep: at each step it
considers the current heads `a` of `p` and `b` of `q`, computes
`lo = max(a.1, b.1)`, `hi = min(a.2, b.2)`, pushes `(lo, hi)` only if
`lo ≤ hi`, then advances whichever list's head ends first (or both, on
a tie). Unlike union, no merging is ever needed: ranges built this way
are automatically disjoint and sorted, so the result can be built
directly in forward (ascending) order — no back-growing accumulator or
final reversal required.

The "compute `lo`, decide whether to push" step is factored into
`pushIf`, proven correct once and reused across all three advance
cases, mirroring how `appendMergedRev` was factored out for union.
-/

namespace Z3SeqProofs

/-- Every element of `l` has a lower bound strictly above `x`. -/
def AllAbove (l : List (Nat × Nat)) (x : Nat) : Prop := ∀ r ∈ l, x < r.1

theorem AllAbove.tail {r : Nat × Nat} {rs : List (Nat × Nat)} {x : Nat}
    (h : AllAbove (r :: rs) x) : AllAbove rs x := fun r' hr' => h r' (List.mem_cons_of_mem r hr')

/-- The gap fact of a canonical list, restated as `AllAbove`: everything
after the head is strictly above the head's upper bound *plus one* —
exactly matching `IsCanonical`'s own non-adjacency requirement. -/
theorem IsCanonical.allAbove_tail {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonical maxChar (r :: rs)) : AllAbove rs (r.2 + 1) := by
  intro r' hr'
  cases rs with
  | nil => cases hr'
  | cons r'' rs' =>
      have hgap : r.2 + 1 < r''.1 := h.2.1
      cases hr' with
      | head => omega
      | tail _ hmem =>
          have hle := IsCanonical.le_head_of_mem h.2.2 r' hmem
          omega

/-- If a canonical list's tail already models `c`, the head's upper
bound must be strictly below `c`. The key fact that rules out the
"impossible" cross-branch cases in `interAux_correct`: e.g. once we
know `c` falls at or before `a`'s upper bound, `c` cannot simultaneously
be modeled by anything further down a canonical list headed by `a`. -/
theorem IsCanonical.lt_of_models_tail {maxChar : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : IsCanonical maxChar (r :: rs)) {c : Nat} (hm : modelsNat maxChar rs c = true) :
    r.2 < c := by
  rw [modelsNat_iff] at hm
  obtain ⟨r', hr', hlo, _⟩ := hm
  have := IsCanonical.allAbove_tail h r' hr'
  omega

/-- Prepend the intersection of `[a1, hi]` and `[b1, hi]` to `rest`, if
that intersection is nonempty. Matches the body of the two-pointer loop
in `operator&` (there, `hi = min(a_hi, b_hi)` is computed by the caller
and passed in; here it is simply a parameter). -/
def pushIf (a1 b1 hi : Nat) (rest : List (Nat × Nat)) : List (Nat × Nat) :=
  if a1 ≤ b1 then
    (if b1 ≤ hi then (b1, hi) :: rest else rest)
  else
    (if a1 ≤ hi then (a1, hi) :: rest else rest)

theorem pushIf_canonical (maxChar : Nat) (a1 b1 hi : Nat) (rest : List (Nat × Nat))
    (hhi : hi ≤ maxChar) (hrest : IsCanonical maxChar rest) (hgap : AllAbove rest (hi + 1)) :
    IsCanonical maxChar (pushIf a1 b1 hi rest) := by
  unfold pushIf
  split
  · split
    next h2 =>
      rcases rest with _ | ⟨r', rest'⟩
      · exact ⟨h2, hhi⟩
      · exact ⟨⟨h2, hhi⟩, hgap r' (List.mem_cons_self ..), hrest⟩
    next => exact hrest
  · split
    next h2 =>
      rcases rest with _ | ⟨r', rest'⟩
      · exact ⟨h2, hhi⟩
      · exact ⟨⟨h2, hhi⟩, hgap r' (List.mem_cons_self ..), hrest⟩
    next => exact hrest

theorem pushIf_models_iff (maxChar : Nat) (a1 b1 hi : Nat) (rest : List (Nat × Nat)) (c : Nat) :
    modelsNat maxChar (pushIf a1 b1 hi rest) c = true ↔
      modelsNat maxChar rest c = true ∨ (a1 ≤ c ∧ b1 ≤ c ∧ c ≤ hi) := by
  unfold pushIf
  split
  · split
    · rw [modelsNat_cons_iff]
      constructor
      · rintro (⟨hlo, hhi⟩ | h)
        · right; omega
        · left; exact h
      · rintro (h | ⟨ha, hb, hc⟩)
        · right; exact h
        · left; omega
    · constructor
      · exact fun h => Or.inl h
      · rintro (h | ⟨ha, hb, hc⟩)
        · exact h
        · omega
  · split
    · rw [modelsNat_cons_iff]
      constructor
      · rintro (⟨hlo, hhi⟩ | h)
        · right; omega
        · left; exact h
      · rintro (h | ⟨ha, hb, hc⟩)
        · right; exact h
        · left; omega
    · constructor
      · exact fun h => Or.inl h
      · rintro (h | ⟨ha, hb, hc⟩)
        · exact h
        · omega

/-- A bound on the *left* input's current head alone suffices to bound
the whole `pushIf` result: whichever branch is taken, the pushed lower
bound is `max a1 b1`, which is `≥ a1`; combined with the branch's own
ordering fact (`a1 ≤ b1` or not) this reaches `b1` too when needed. -/
theorem pushIf_allAbove_left (a1 b1 hi x : Nat) (rest : List (Nat × Nat))
    (hrest : AllAbove rest x) (ha : x < a1) :
    AllAbove (pushIf a1 b1 hi rest) x := by
  unfold pushIf
  split
  · split
    · intro r hr
      cases hr with
      | head => omega
      | tail _ hmem => exact hrest r hmem
    · exact hrest
  · split
    · intro r hr
      cases hr with
      | head => omega
      | tail _ hmem => exact hrest r hmem
    · exact hrest

/-- Mirror of `pushIf_allAbove_left`, bounding from the *right* input's
current head instead. -/
theorem pushIf_allAbove_right (a1 b1 hi x : Nat) (rest : List (Nat × Nat))
    (hrest : AllAbove rest x) (hb : x < b1) :
    AllAbove (pushIf a1 b1 hi rest) x := by
  unfold pushIf
  split
  · split
    · intro r hr
      cases hr with
      | head => omega
      | tail _ hmem => exact hrest r hmem
    · exact hrest
  · split
    · intro r hr
      cases hr with
      | head => omega
      | tail _ hmem => exact hrest r hmem
    · exact hrest

/-! ## The two-pointer intersection sweep -/

/-- The two-pointer intersection of two range lists, matching
`operator&`'s sweep over both sorted inputs. Unlike `unionAux`, this
needs no accumulator: results are produced directly in ascending order. -/
def interAux : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs =>
      if a.2 < b.2 then pushIf a.1 b.1 a.2 (interAux as (b :: bs))
      else if b.2 < a.2 then pushIf a.1 b.1 b.2 (interAux (a :: as) bs)
      else pushIf a.1 b.1 a.2 (interAux as bs)
termination_by p q => p.length + q.length

theorem AllAbove.interAux_left (x : Nat) :
    ∀ (p q : List (Nat × Nat)), AllAbove p x → AllAbove (interAux p q) x
  | [], _, _ => by simp [interAux, AllAbove]
  | _ :: _, [], _ => by simp [interAux, AllAbove]
  | a :: as, b :: bs, hp => by
      have hax : x < a.1 := hp a (List.mem_cons_self ..)
      unfold interAux
      split
      · exact pushIf_allAbove_left _ _ _ _ _ (AllAbove.interAux_left x as (b :: bs) hp.tail) hax
      · split
        · exact pushIf_allAbove_left _ _ _ _ _ (AllAbove.interAux_left x (a :: as) bs hp) hax
        · exact pushIf_allAbove_left _ _ _ _ _ (AllAbove.interAux_left x as bs hp.tail) hax
termination_by p q => p.length + q.length

theorem AllAbove.interAux_right (x : Nat) :
    ∀ (p q : List (Nat × Nat)), AllAbove q x → AllAbove (interAux p q) x
  | [], _, _ => by simp [interAux, AllAbove]
  | _ :: _, [], _ => by simp [interAux, AllAbove]
  | a :: as, b :: bs, hq => by
      have hbx : x < b.1 := hq b (List.mem_cons_self ..)
      unfold interAux
      split
      · exact pushIf_allAbove_right _ _ _ _ _ (AllAbove.interAux_right x as (b :: bs) hq) hbx
      · split
        · exact pushIf_allAbove_right _ _ _ _ _ (AllAbove.interAux_right x (a :: as) bs hq.tail) hbx
        · exact pushIf_allAbove_right _ _ _ _ _ (AllAbove.interAux_right x as bs hq.tail) hbx
termination_by p q => p.length + q.length

theorem interAux_correct (maxChar : Nat) :
    ∀ (p q : List (Nat × Nat)), IsCanonical maxChar p → IsCanonical maxChar q →
      IsCanonical maxChar (interAux p q) ∧
      ∀ c, modelsNat maxChar (interAux p q) c = true ↔
        modelsNat maxChar p c = true ∧ modelsNat maxChar q c = true
  | [], _, _, _ => by
      refine ⟨by simp [interAux, IsCanonical], fun c => ?_⟩
      simp [interAux, modelsNat]
  | _ :: _, [], _, _ => by
      refine ⟨by simp [interAux, IsCanonical], fun c => ?_⟩
      simp [interAux, modelsNat]
  | a :: as, b :: bs, hp, hq => by
      have haok : RangeOk maxChar a := hp.head
      have hbok : RangeOk maxChar b := hq.head
      have hconsA := modelsNat_cons_iff maxChar a as
      have hconsB := modelsNat_cons_iff maxChar b bs
      unfold interAux
      split
      · -- a.2 < b.2 : hi = a.2, recurse on (as, b :: bs)
        have ih := interAux_correct maxChar as (b :: bs) hp.tail hq
        have hgap : AllAbove (interAux as (b :: bs)) (a.2 + 1) :=
          AllAbove.interAux_left (a.2 + 1) as (b :: bs) (IsCanonical.allAbove_tail hp)
        refine ⟨pushIf_canonical maxChar a.1 b.1 a.2 _ haok.2 ih.1 hgap, fun c => ?_⟩
        rw [pushIf_models_iff, ih.2, hconsA c, hconsB c]
        constructor
        · rintro (⟨hAas, hBbs⟩ | ⟨ha1, hb1, hc2⟩)
          · exact ⟨Or.inr hAas, hBbs⟩
          · exact ⟨Or.inl ⟨ha1, hc2⟩, Or.inl ⟨hb1, by omega⟩⟩
        · rintro ⟨hA, hBbs⟩
          rcases hA with ⟨ha1, hc2⟩ | hAas
          · rcases hBbs with ⟨hb1, _⟩ | hbs
            · exact Or.inr ⟨ha1, hb1, hc2⟩
            · exact absurd (IsCanonical.lt_of_models_tail hq hbs) (by omega)
          · exact Or.inl ⟨hAas, hBbs⟩
      · split
        · -- b.2 < a.2 : hi = b.2, recurse on (a :: as, bs)
          have ih := interAux_correct maxChar (a :: as) bs hp hq.tail
          have hgap : AllAbove (interAux (a :: as) bs) (b.2 + 1) :=
            AllAbove.interAux_right (b.2 + 1) (a :: as) bs (IsCanonical.allAbove_tail hq)
          refine ⟨pushIf_canonical maxChar a.1 b.1 b.2 _ hbok.2 ih.1 hgap, fun c => ?_⟩
          rw [pushIf_models_iff, ih.2, hconsA c, hconsB c]
          constructor
          · rintro (⟨hAas, hBbs⟩ | ⟨ha1, hb1, hc2⟩)
            · exact ⟨hAas, Or.inr hBbs⟩
            · exact ⟨Or.inl ⟨ha1, by omega⟩, Or.inl ⟨hb1, hc2⟩⟩
          · rintro ⟨hAas, hB⟩
            rcases hB with ⟨hb1, hc2⟩ | hBbs
            · rcases hAas with ⟨ha1, _⟩ | has
              · exact Or.inr ⟨ha1, hb1, hc2⟩
              · exact absurd (IsCanonical.lt_of_models_tail hp has) (by omega)
            · exact Or.inl ⟨hAas, hBbs⟩
        · -- tie (a.2 = b.2) : hi = a.2, recurse on (as, bs)
          have ih := interAux_correct maxChar as bs hp.tail hq.tail
          have hgap : AllAbove (interAux as bs) (a.2 + 1) :=
            AllAbove.interAux_left (a.2 + 1) as bs (IsCanonical.allAbove_tail hp)
          refine ⟨pushIf_canonical maxChar a.1 b.1 a.2 _ haok.2 ih.1 hgap, fun c => ?_⟩
          rw [pushIf_models_iff, ih.2, hconsA c, hconsB c]
          constructor
          · rintro (⟨hAas, hBbs⟩ | ⟨ha1, hb1, hc2⟩)
            · exact ⟨Or.inr hAas, Or.inr hBbs⟩
            · exact ⟨Or.inl ⟨ha1, hc2⟩, Or.inl ⟨hb1, by omega⟩⟩
          · rintro ⟨hA, hB⟩
            rcases hA with ⟨ha1, hc2⟩ | has
            · rcases hB with ⟨hb1, _⟩ | hbs
              · exact Or.inr ⟨ha1, hb1, hc2⟩
              · exact absurd (IsCanonical.lt_of_models_tail hq hbs) (by omega)
            · rcases hB with ⟨hb1, hc2⟩ | hbs
              · exact absurd (IsCanonical.lt_of_models_tail hp has) (by omega)
              · exact Or.inl ⟨has, hbs⟩
termination_by p q => p.length + q.length

/-! ## Packaging as `RangePred.infV` -/

/-- `range_predicate::operator&`. -/
def RangePred.infV (p q : RangePred maxChar) : RangePred maxChar :=
  ⟨interAux p.ranges q.ranges, (interAux_correct maxChar p.ranges q.ranges p.canonical q.canonical).1⟩

theorem infV_correct (p q : RangePred maxChar) (c : Alphabet maxChar) :
    (RangePred.infV p q).modelsB c = (p.modelsB c && q.modelsB c) := by
  apply bool_ext
  rw [Bool.and_eq_true]
  exact (interAux_correct maxChar p.ranges q.ranges p.canonical q.canonical).2 c.val

end Z3SeqProofs
