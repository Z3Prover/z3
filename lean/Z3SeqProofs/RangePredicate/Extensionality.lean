import Z3SeqProofs.RangePredicate.Complement

/-!
# Extensionality: canonical form is a unique representative

Two canonical range lists with the same pointwise semantics (restricted
to the domain `[0, maxChar]`) are literally the same list — not just
semantically equivalent. This is exactly what justifies
`range_predicate::equals`, which is plain elementwise vector equality
with no semantic reasoning built in at all (see `seq_range_predicate.cpp`):
it is correct as a decision procedure for semantic equivalence only
*because* canonical form is unique.

The same fact upgrades the pointwise De Morgan laws (which hold in any
`EBA`, as a consequence of the `models_*` laws alone) to actual
equalities between `RangePred` values, at the end of this file.
-/

namespace Z3SeqProofs

theorem IsCanonical.ext {maxChar : Nat} :
    ∀ (p q : List (Nat × Nat)), IsCanonical maxChar p → IsCanonical maxChar q →
      (∀ c, c ≤ maxChar → modelsNat maxChar p c = modelsNat maxChar q c) → p = q
  | [], [], _, _, _ => rfl
  | [], s :: qs, _, hq, hiff => by
      exfalso
      obtain ⟨hs1, hs2⟩ : RangeOk maxChar s := hq.head
      have hc := hiff s.1 (by omega)
      have hcq : modelsNat maxChar (s :: qs) s.1 = true := by
        rw [modelsNat_cons_iff]; left; omega
      rw [hcq] at hc
      simp only [modelsNat, List.any_nil] at hc
      exact Bool.noConfusion hc
  | r :: ps, [], hp, _, hiff => by
      exfalso
      obtain ⟨hr1, hr2⟩ : RangeOk maxChar r := hp.head
      have hc := hiff r.1 (by omega)
      have hcp : modelsNat maxChar (r :: ps) r.1 = true := by
        rw [modelsNat_cons_iff]; left; omega
      rw [hcp] at hc
      simp only [modelsNat, List.any_nil] at hc
      exact Bool.noConfusion hc
  | r :: ps, s :: qs, hp, hq, hiff => by
      obtain ⟨hr1, hr2⟩ : RangeOk maxChar r := hp.head
      obtain ⟨hs1, hs2⟩ : RangeOk maxChar s := hq.head
      have hrs1 : r.1 = s.1 := by
        rcases Nat.lt_trichotomy r.1 s.1 with hlt | heq | hgt
        · exfalso
          have hc := hiff r.1 (by omega)
          have hp1 : modelsNat maxChar (r :: ps) r.1 = true := by
            rw [modelsNat_cons_iff]; left; omega
          have hq1 : modelsNat maxChar (s :: qs) r.1 = false := by
            rw [modelsNat_eq_false_iff, modelsNat_cons_iff]
            rintro (⟨h1, h2⟩ | hmem)
            · omega
            · rw [modelsNat_iff] at hmem
              obtain ⟨r', hr', hr'1, hr'2⟩ := hmem
              have := IsCanonical.le_head_of_mem hq r' hr'
              omega
          rw [hp1, hq1] at hc
          exact Bool.noConfusion hc
        · exact heq
        · exfalso
          have hc := hiff s.1 (by omega)
          have hq1 : modelsNat maxChar (s :: qs) s.1 = true := by
            rw [modelsNat_cons_iff]; left; omega
          have hp1 : modelsNat maxChar (r :: ps) s.1 = false := by
            rw [modelsNat_eq_false_iff, modelsNat_cons_iff]
            rintro (⟨h1, h2⟩ | hmem)
            · omega
            · rw [modelsNat_iff] at hmem
              obtain ⟨r', hr', hr'1, hr'2⟩ := hmem
              have := IsCanonical.le_head_of_mem hp r' hr'
              omega
          rw [hp1, hq1] at hc
          exact Bool.noConfusion hc
      have hrs2 : r.2 = s.2 := by
        rcases Nat.lt_trichotomy r.2 s.2 with hlt | heq | hgt
        · exfalso
          have hc := hiff (r.2 + 1) (by omega)
          have hp1 : modelsNat maxChar (r :: ps) (r.2 + 1) = false := by
            rw [modelsNat_eq_false_iff, modelsNat_cons_iff]
            rintro (⟨h1, h2⟩ | hmem)
            · omega
            · rw [modelsNat_iff] at hmem
              obtain ⟨r', hr', hr'1, hr'2⟩ := hmem
              have := IsCanonical.allAbove_tail hp r' hr'
              omega
          have hq1 : modelsNat maxChar (s :: qs) (r.2 + 1) = true := by
            rw [modelsNat_cons_iff]; left; omega
          rw [hp1, hq1] at hc
          exact Bool.noConfusion hc
        · exact heq
        · exfalso
          have hc := hiff (s.2 + 1) (by omega)
          have hq1 : modelsNat maxChar (s :: qs) (s.2 + 1) = false := by
            rw [modelsNat_eq_false_iff, modelsNat_cons_iff]
            rintro (⟨h1, h2⟩ | hmem)
            · omega
            · rw [modelsNat_iff] at hmem
              obtain ⟨r', hr', hr'1, hr'2⟩ := hmem
              have := IsCanonical.allAbove_tail hq r' hr'
              omega
          have hp1 : modelsNat maxChar (r :: ps) (s.2 + 1) = true := by
            rw [modelsNat_cons_iff]; left; omega
          rw [hp1, hq1] at hc
          exact Bool.noConfusion hc
      have hrs : r = s := Prod.ext hrs1 hrs2
      have htail : ∀ c, c ≤ maxChar → modelsNat maxChar ps c = modelsNat maxChar qs c := by
        intro c hcmax
        by_cases hle : c ≤ r.2
        · have hpf : modelsNat maxChar ps c = false := by
            rw [modelsNat_eq_false_iff]
            intro hm
            have := IsCanonical.lt_of_models_tail hp hm
            omega
          have hqf : modelsNat maxChar qs c = false := by
            rw [modelsNat_eq_false_iff]
            intro hm
            have := IsCanonical.lt_of_models_tail hq hm
            omega
          rw [hpf, hqf]
        · apply bool_ext
          have hc := hiff c hcmax
          have hc_iff : modelsNat maxChar (r :: ps) c = true ↔ modelsNat maxChar (s :: qs) c = true := by
            rw [hc]
          rw [modelsNat_cons_iff, modelsNat_cons_iff] at hc_iff
          have hrcon : ¬ (r.1 ≤ c ∧ c ≤ r.2) := by omega
          have hscon : ¬ (s.1 ≤ c ∧ c ≤ s.2) := by omega
          simp only [hrcon, hscon, false_or] at hc_iff
          exact hc_iff
      have hind := IsCanonical.ext ps qs hp.tail hq.tail htail
      rw [hrs, hind]
termination_by p q => p.length + q.length

/-- Two `RangePred`s with the same range list are equal: the canonicity
proof is a `Prop`, so it carries no information of its own. -/
theorem RangePred.eq_of_ranges_eq {maxChar : Nat} :
    ∀ {p q : RangePred maxChar}, p.ranges = q.ranges → p = q
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Semantic equality of `RangePred`s is literal equality. -/
theorem RangePred.ext' {maxChar : Nat} (p q : RangePred maxChar)
    (h : ∀ c : Alphabet maxChar, p.modelsB c = q.modelsB c) : p = q :=
  RangePred.eq_of_ranges_eq
    (IsCanonical.ext p.ranges q.ranges p.canonical q.canonical (fun c hc => h ⟨c, by omega⟩))

/-! ## Actual-equality De Morgan laws, specific to `RangePred` -/

theorem RangePred.compl_sup_eq {maxChar : Nat} (p q : RangePred maxChar) :
    (p.supV q).complV = p.complV.infV q.complV :=
  RangePred.ext' _ _ fun c => by
    rw [complV_correct, supV_correct, infV_correct, complV_correct, complV_correct, Bool.not_or]

theorem RangePred.compl_inf_eq {maxChar : Nat} (p q : RangePred maxChar) :
    (p.infV q).complV = p.complV.supV q.complV :=
  RangePred.ext' _ _ fun c => by
    rw [complV_correct, infV_correct, supV_correct, complV_correct, complV_correct, Bool.not_and]

end Z3SeqProofs
