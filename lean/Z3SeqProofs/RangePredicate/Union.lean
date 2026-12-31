import Z3SeqProofs.RangePredicate.Basic

/-!
# Union (`supV`), faithfully modeling `range_predicate::operator|`

The C++ implementation is a linear two-pointer sweep over both sorted
range vectors, appending each consumed element (from whichever list has
the smaller current head, the left one on ties) to the back of a result
vector via `append_merged`, which merges it into the current back
element if they overlap or are adjacent.

We model the back-growing vector as a list built by *prepending* (so
its head is the true back / most-recently-added element, matching
`IsCanonicalDesc`), reversed only once at the very end via
`IsCanonicalDesc.reverse`.

All "is this list positioned before that one" invariants below are
stated as plain `∀`-quantified propositions rather than `match`
expressions: a `match`-typed hypothesis threaded through this file's
deeply recursive, multi-argument equation-compiler definitions
repeatedly produced ill-typed, entangled intermediate goals (the
elaborator ties the match to *every* argument of the enclosing
definition, not just the one it was written against). Plain `∀`
statements have no such issue.
-/

namespace Z3SeqProofs

/-- Every element of `acc` has a lower bound at most `lo`. -/
def HeadLe (acc : List (Nat × Nat)) (lo : Nat) : Prop := ∀ r ∈ acc, r.1 ≤ lo

/-- Every element of `acc` has a lower bound at most every element of
`l`'s — i.e. `acc` only ever holds ranges that belong *before*
everything still to be processed in `l`. -/
def AccBefore (acc l : List (Nat × Nat)) : Prop := ∀ r ∈ acc, ∀ r' ∈ l, r.1 ≤ r'.1

theorem AccBefore.head_le {acc : List (Nat × Nat)} {r' : Nat × Nat} {l' : List (Nat × Nat)}
    (h : AccBefore acc (r' :: l')) : HeadLe acc r'.1 :=
  fun r hr => h r hr r' (List.mem_cons_self ..)

theorem AccBefore.of_headLe {acc l' : List (Nat × Nat)} {lo : Nat}
    (h : HeadLe acc lo) (hlo : ∀ r' ∈ l', lo ≤ r'.1) : AccBefore acc l' :=
  fun r hr r' hr' => Nat.le_trans (h r hr) (hlo r' hr')

/-- Merge `(lo, hi)` into the back of `acc`. Mirrors `append_merged` in
`seq_range_predicate.cpp`. The merged upper bound is spelled out as an
explicit `if` (rather than `max`) so every case split below has a fully
concrete result. -/
def appendMergedRev (acc : List (Nat × Nat)) (lo hi : Nat) : List (Nat × Nat) :=
  match acc with
  | [] => [(lo, hi)]
  | (plo, phi) :: rest =>
      if phi + 1 ≥ lo then
        (if phi ≤ hi then (plo, hi) else (plo, phi)) :: rest
      else (lo, hi) :: acc

/-! ## `appendMergedRev` preserves descending canonicity and is correct -/

theorem appendMergedRev_canonical (maxChar : Nat) (acc : List (Nat × Nat)) (lo hi : Nat)
    (hok : RangeOk maxChar (lo, hi)) (hacc : IsCanonicalDesc maxChar acc)
    (hle : HeadLe acc lo) :
    IsCanonicalDesc maxChar (appendMergedRev acc lo hi) := by
  obtain ⟨hlo, hhi⟩ := hok
  rcases acc with _ | ⟨⟨plo, phi⟩, rest⟩
  · simpa [appendMergedRev, IsCanonicalDesc, RangeOk] using And.intro hlo hhi
  · simp only [appendMergedRev]
    obtain ⟨hplo, hphi⟩ := hacc.head
    have hplolo : plo ≤ lo := hle (plo, phi) (List.mem_cons_self ..)
    split
    · split
      · -- merge, keep hi: result is (plo, hi) :: rest
        have hok' : RangeOk maxChar (plo, hi) := ⟨by omega, hhi⟩
        rcases rest with _ | ⟨r', rest'⟩
        · simpa [IsCanonicalDesc] using hok'
        · have hacc' : IsCanonicalDesc maxChar ((plo, phi) :: r' :: rest') := hacc
          exact ⟨hok', hacc'.2.1, hacc'.2.2⟩
      · -- merge, keep phi: result is (plo, phi) :: rest
        have hok' : RangeOk maxChar (plo, phi) := ⟨hplo, hphi⟩
        rcases rest with _ | ⟨r', rest'⟩
        · simpa [IsCanonicalDesc] using hok'
        · have hacc' : IsCanonicalDesc maxChar ((plo, phi) :: r' :: rest') := hacc
          exact ⟨hok', hacc'.2.1, hacc'.2.2⟩
    · -- no merge: result is (lo, hi) :: acc
      exact ⟨⟨hlo, hhi⟩, by omega, hacc⟩

theorem appendMergedRev_models_iff (maxChar : Nat) (acc : List (Nat × Nat)) (lo hi : Nat) (c : Nat)
    (hle : HeadLe acc lo) :
    modelsNat maxChar (appendMergedRev acc lo hi) c = true ↔
      modelsNat maxChar acc c = true ∨ (lo ≤ c ∧ c ≤ hi) := by
  rcases acc with _ | ⟨⟨plo, phi⟩, rest⟩
  · simp [appendMergedRev, modelsNat]
  · simp only [appendMergedRev]
    have hplolo : plo ≤ lo := hle (plo, phi) (List.mem_cons_self ..)
    split
    · split
      · -- result is (plo, hi) :: rest
        rw [modelsNat_iff, modelsNat_iff]
        constructor
        · rintro ⟨r', hr', hlo, hhi⟩
          cases hr' with
          | head =>
              by_cases hcase : c ≤ phi
              · left; exact ⟨(plo, phi), List.mem_cons_self .., by omega, hcase⟩
              · right; omega
          | tail _ hmem => left; exact ⟨r', List.mem_cons_of_mem _ hmem, hlo, hhi⟩
        · rintro (⟨r', hr', hlo, hhi⟩ | ⟨hlo, hhi⟩)
          · cases hr' with
            | head => exact ⟨(plo, hi), List.mem_cons_self .., by omega, by omega⟩
            | tail _ hmem => exact ⟨r', List.mem_cons_of_mem _ hmem, hlo, hhi⟩
          · exact ⟨(plo, hi), List.mem_cons_self .., by omega, by omega⟩
      · -- result is (plo, phi) :: rest, same shape as acc itself
        rw [modelsNat_iff]
        constructor
        · rintro ⟨r', hr', hlo, hhi⟩
          left; exact ⟨r', hr', hlo, hhi⟩
        · rintro (⟨r', hr', hlo, hhi⟩ | ⟨hlo, hhi⟩)
          · exact ⟨r', hr', hlo, hhi⟩
          · exact ⟨(plo, phi), List.mem_cons_self .., by omega, by omega⟩
    · -- no merge: result is (lo, hi) :: acc
      rw [modelsNat_iff, modelsNat_iff]
      constructor
      · rintro ⟨r', hr', hlo, hhi⟩
        cases hr' with
        | head => right; exact ⟨hlo, hhi⟩
        | tail _ hmem => left; exact ⟨r', hmem, hlo, hhi⟩
      · rintro (⟨r', hr', hlo, hhi⟩ | ⟨hlo, hhi⟩)
        · exact ⟨r', List.mem_cons_of_mem _ hr', hlo, hhi⟩
        · exact ⟨(lo, hi), List.mem_cons_self .., hlo, hhi⟩

theorem appendMergedRev_models (maxChar : Nat) (acc : List (Nat × Nat)) (lo hi : Nat) (c : Nat)
    (hle : HeadLe acc lo) :
    modelsNat maxChar (appendMergedRev acc lo hi) c
      = (modelsNat maxChar acc c || (lo ≤ c && c ≤ hi)) := by
  apply bool_ext
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact appendMergedRev_models_iff maxChar acc lo hi c hle

/-- After merging, every element of the result still has a lower bound
at most `lo`: whether or not an actual merge happened, the result is
either `acc` itself (bound carries over from `hle`), or has the new
`lo` as a fresh bound. -/
theorem appendMergedRev_headLe (acc : List (Nat × Nat)) (lo hi : Nat) (hle : HeadLe acc lo) :
    HeadLe (appendMergedRev acc lo hi) lo := by
  rcases acc with _ | ⟨⟨plo, phi⟩, rest⟩
  · intro r hr
    simp only [appendMergedRev] at hr
    cases hr with
    | head => omega
    | tail _ h => cases h
  · have hplolo : plo ≤ lo := hle (plo, phi) (List.mem_cons_self ..)
    simp only [appendMergedRev]
    split
    · split
      · intro r hr
        cases hr with
        | head => omega
        | tail _ hmem => exact hle r (List.mem_cons_of_mem _ hmem)
      · intro r hr
        cases hr with
        | head => omega
        | tail _ hmem => exact hle r (List.mem_cons_of_mem _ hmem)
    · intro r hr
      cases hr with
      | head => omega
      | tail _ hmem => exact hle r hmem

/-- The "cons" case of membership in a list, matching `a :: as ↔ this
element or the tail`: a reusable iff for `modelsNat`, avoiding repeated
raw `List.any` bookkeeping. -/
theorem modelsNat_cons_iff (maxChar : Nat) (r : Nat × Nat) (rs : List (Nat × Nat)) (c : Nat) :
    modelsNat maxChar (r :: rs) c = true ↔ (r.1 ≤ c ∧ c ≤ r.2) ∨ modelsNat maxChar rs c = true := by
  rw [modelsNat_iff, modelsNat_iff]
  constructor
  · rintro ⟨r', hr', hlo, hhi⟩
    cases hr' with
    | head => left; exact ⟨hlo, hhi⟩
    | tail _ hmem => right; exact ⟨r', hmem, hlo, hhi⟩
  · rintro (⟨hlo, hhi⟩ | ⟨r', hr', hlo, hhi⟩)
    · exact ⟨r, List.mem_cons_self .., hlo, hhi⟩
    · exact ⟨r', List.mem_cons_of_mem _ hr', hlo, hhi⟩

/-! ## The two-pointer merge fold -/

/-- The two-pointer merge of two range lists into a back-growing
accumulator, matching `operator|`'s sweep over both sorted inputs. -/
def unionAux : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], [], acc => acc
  | [], b :: bs, acc => unionAux [] bs (appendMergedRev acc b.1 b.2)
  | a :: as, [], acc => unionAux as [] (appendMergedRev acc a.1 a.2)
  | a :: as, b :: bs, acc =>
      if a.1 ≤ b.1 then unionAux as (b :: bs) (appendMergedRev acc a.1 a.2)
      else unionAux (a :: as) bs (appendMergedRev acc b.1 b.2)
termination_by p q _ => p.length + q.length

/-- Propositional reshuffle for a step that consumed the head `B` of the
*second* list (`M` is the untouched first list, `C` the second's tail). -/
private theorem or_shuffle_consume_right {A B M C : Prop} :
    ((A ∨ B) ∨ M ∨ C) ↔ (A ∨ M ∨ (B ∨ C)) := by
  constructor
  · rintro ((hA | hB) | hM | hC)
    · exact Or.inl hA
    · exact Or.inr (Or.inr (Or.inl hB))
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr (Or.inr hC))
  · rintro (hA | hM | hB | hC)
    · exact Or.inl (Or.inl hA)
    · exact Or.inr (Or.inl hM)
    · exact Or.inl (Or.inr hB)
    · exact Or.inr (Or.inr hC)

/-- Propositional reshuffle for a step that consumed the head `B` of the
*first* list (`C` is the first's tail, `M` the untouched second list). -/
private theorem or_shuffle_consume_left {A B C M : Prop} :
    ((A ∨ B) ∨ C ∨ M) ↔ (A ∨ (B ∨ C) ∨ M) := by
  constructor
  · rintro ((hA | hB) | hC | hM)
    · exact Or.inl hA
    · exact Or.inr (Or.inl (Or.inl hB))
    · exact Or.inr (Or.inl (Or.inr hC))
    · exact Or.inr (Or.inr hM)
  · rintro (hA | (hB | hC) | hM)
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr hB)
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr hM)

theorem unionAux_correct (maxChar : Nat) :
    ∀ (p q acc : List (Nat × Nat)),
      IsCanonical maxChar p → IsCanonical maxChar q → IsCanonicalDesc maxChar acc →
      AccBefore acc p → AccBefore acc q →
      IsCanonicalDesc maxChar (unionAux p q acc) ∧
      ∀ c, modelsNat maxChar (unionAux p q acc) c = true ↔
        modelsNat maxChar acc c = true ∨ modelsNat maxChar p c = true ∨ modelsNat maxChar q c = true
  | [], [], acc, _, _, hacc, _, _ => by
      refine ⟨by simpa [unionAux] using hacc, fun c => ?_⟩
      simp [unionAux, modelsNat]
  | [], b :: bs, acc, _, hq, hacc, _, haccq => by
      have hbok : RangeOk maxChar b := hq.head
      have haccq' := haccq.head_le
      have hacc' : IsCanonicalDesc maxChar (appendMergedRev acc b.1 b.2) :=
        appendMergedRev_canonical maxChar acc b.1 b.2 hbok hacc haccq'
      have hle' := appendMergedRev_headLe acc b.1 b.2 haccq'
      have haccbs : AccBefore (appendMergedRev acc b.1 b.2) bs :=
        AccBefore.of_headLe hle' (IsCanonical.le_head_of_mem hq)
      have ih := unionAux_correct maxChar [] bs (appendMergedRev acc b.1 b.2)
        trivial hq.tail hacc' (fun _ _ _ hr' => absurd hr' List.not_mem_nil) haccbs
      refine ⟨by simpa [unionAux] using ih.1, fun c => ?_⟩
      have hstep := appendMergedRev_models_iff maxChar acc b.1 b.2 c haccq'
      have hcons := modelsNat_cons_iff maxChar b bs c
      simp only [unionAux]
      rw [ih.2, hstep, hcons]
      exact or_shuffle_consume_right
  | a :: as, [], acc, hp, _, hacc, haccp, _ => by
      have haok : RangeOk maxChar a := hp.head
      have haccp' := haccp.head_le
      have hacc' : IsCanonicalDesc maxChar (appendMergedRev acc a.1 a.2) :=
        appendMergedRev_canonical maxChar acc a.1 a.2 haok hacc haccp'
      have hle' := appendMergedRev_headLe acc a.1 a.2 haccp'
      have haccas : AccBefore (appendMergedRev acc a.1 a.2) as :=
        AccBefore.of_headLe hle' (IsCanonical.le_head_of_mem hp)
      have ih := unionAux_correct maxChar as [] (appendMergedRev acc a.1 a.2)
        hp.tail trivial hacc' haccas (fun _ _ _ hr' => absurd hr' List.not_mem_nil)
      refine ⟨by simpa [unionAux] using ih.1, fun c => ?_⟩
      have hstep := appendMergedRev_models_iff maxChar acc a.1 a.2 c haccp'
      have hcons := modelsNat_cons_iff maxChar a as c
      simp only [unionAux]
      rw [ih.2, hstep, hcons]
      exact or_shuffle_consume_left
  | a :: as, b :: bs, acc, hp, hq, hacc, haccp, haccq => by
      have haok : RangeOk maxChar a := hp.head
      have hbok : RangeOk maxChar b := hq.head
      have haccp' := haccp.head_le
      have haccq' := haccq.head_le
      by_cases hab : a.1 ≤ b.1
      · -- consume a (a.1 ≤ b.1)
        have hacc' : IsCanonicalDesc maxChar (appendMergedRev acc a.1 a.2) :=
          appendMergedRev_canonical maxChar acc a.1 a.2 haok hacc haccp'
        have hle' := appendMergedRev_headLe acc a.1 a.2 haccp'
        have haccas : AccBefore (appendMergedRev acc a.1 a.2) as :=
          AccBefore.of_headLe hle' (IsCanonical.le_head_of_mem hp)
        have haccbq : AccBefore (appendMergedRev acc a.1 a.2) (b :: bs) :=
          AccBefore.of_headLe hle' (fun r' hr' => by
            cases hr' with
            | head => exact hab
            | tail _ hmem => exact Nat.le_trans hab (IsCanonical.le_head_of_mem hq r' hmem))
        have ih := unionAux_correct maxChar as (b :: bs) (appendMergedRev acc a.1 a.2)
          hp.tail hq hacc' haccas haccbq
        refine ⟨by simpa [unionAux, hab] using ih.1, fun c => ?_⟩
        have hstep := appendMergedRev_models_iff maxChar acc a.1 a.2 c haccp'
        have hcons := modelsNat_cons_iff maxChar a as c
        simp only [unionAux]
        rw [ite_eq_left hab, ih.2, hstep, hcons]
        exact or_shuffle_consume_left
      · -- consume b (¬ a.1 ≤ b.1, i.e. b.1 ≤ a.1)
        have hba : b.1 ≤ a.1 := by omega
        have hacc' : IsCanonicalDesc maxChar (appendMergedRev acc b.1 b.2) :=
          appendMergedRev_canonical maxChar acc b.1 b.2 hbok hacc haccq'
        have hle' := appendMergedRev_headLe acc b.1 b.2 haccq'
        have haccbs : AccBefore (appendMergedRev acc b.1 b.2) bs :=
          AccBefore.of_headLe hle' (IsCanonical.le_head_of_mem hq)
        have haccap : AccBefore (appendMergedRev acc b.1 b.2) (a :: as) :=
          AccBefore.of_headLe hle' (fun r' hr' => by
            cases hr' with
            | head => exact hba
            | tail _ hmem => exact Nat.le_trans hba (IsCanonical.le_head_of_mem hp r' hmem))
        have ih := unionAux_correct maxChar (a :: as) bs (appendMergedRev acc b.1 b.2)
          hp hq.tail hacc' haccap haccbs
        refine ⟨by simpa [unionAux, hab] using ih.1, fun c => ?_⟩
        have hstep := appendMergedRev_models_iff maxChar acc b.1 b.2 c haccq'
        have hcons := modelsNat_cons_iff maxChar b bs c
        simp only [unionAux]
        rw [ite_eq_right hab, ih.2, hstep, hcons]
        exact or_shuffle_consume_right
termination_by p q _ => p.length + q.length

/-! ## Packaging as `RangePred.supV` -/

/-- `range_predicate::operator|`. -/
def RangePred.supV (p q : RangePred maxChar) : RangePred maxChar :=
  ⟨(unionAux p.ranges q.ranges []).reverse,
   (unionAux_correct maxChar p.ranges q.ranges [] p.canonical q.canonical trivial
     (fun _r hr _ _ => absurd hr List.not_mem_nil)
     (fun _r hr _ _ => absurd hr List.not_mem_nil)).1.reverse⟩

theorem supV_correct (p q : RangePred maxChar) (c : Alphabet maxChar) :
    (RangePred.supV p q).modelsB c = (p.modelsB c || q.modelsB c) := by
  apply bool_ext
  rw [Bool.or_eq_true]
  show modelsNat maxChar (unionAux p.ranges q.ranges []).reverse c.val = true ↔ _
  rw [modelsNat_reverse maxChar (unionAux p.ranges q.ranges []) c.val]
  have hcorrect := (unionAux_correct maxChar p.ranges q.ranges [] p.canonical q.canonical trivial
    (fun _r hr _ _ => absurd hr List.not_mem_nil)
    (fun _r hr _ _ => absurd hr List.not_mem_nil)).2 c.val
  rw [hcorrect]
  simp only [modelsNat, List.any_nil, Bool.false_eq_true, false_or]
  rfl

end Z3SeqProofs
