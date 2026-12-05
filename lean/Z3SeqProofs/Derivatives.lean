import Z3SeqProofs.Regex

/-
Brzozowski derivatives: `null`/`derivative` over the closed regex type `RE`,
with full correctness (`derivative_correct`, `null_correct`) against the
reference semantics `L`, and a reusable verified decision procedure
(`acceptsBy`/`acceptsBy_correct`).

Matches c3mv's `seq_derive.cpp` concrete (`derivative_kind::brzozowski_t`)
rules — specifically the shape used by `seq_mem_facet.cpp`'s ground-witness
derivative loop, now exposed as named `OP_SEQ_PROOF` rules
`"seq-mem-derivative"` and `"seq-mem-nullable"` in
`src/ast/seq/seq_mem_facet.cpp` (landed in #11816).
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

def null : RE α → Bool
  | .eps        => true
  | .bot        => false
  | .pred _     => false
  | .union r s  => null r || null s
  | .inter r s  => null r && null s
  | .concat r s => null r && null s
  | .star _     => true
  | .compl r    => !(null r)
  | .xor r s    => xor (null r) (null s)
  | .loop r lo hi => hi.all (fun n => decide (lo ≤ n)) && (lo == 0 || null r)

/-- The loop case is `seq_derive.cpp`'s: `nothing()` once the upper bound is
`0` or below the lower one, else `δ(r)·r{lo-1,hi-1}`, where `lo - 1`
truncates at `0` like Z3's `lo == 0 ? 0 : lo - 1`. -/
def derivative (a : σ) : RE α → RE α
  | .eps        => .bot
  | .bot        => .bot
  | .pred p     => if EBA.models p a then .eps else .bot
  | .union r s  => .union (derivative a r) (derivative a s)
  | .inter r s  => .inter (derivative a r) (derivative a s)
  | .concat r s =>
      if null r then .union (.concat (derivative a r) s) (derivative a s)
      else .concat (derivative a r) s
  | .star r     => .concat (derivative a r) (.star r)
  | .compl r    => .compl (derivative a r)
  | .xor r s    => .xor (derivative a r) (derivative a s)
  | .loop r lo none => .concat (derivative a r) (.loop r (lo - 1) none)
  | .loop r lo (some n) =>
      if n = 0 ∨ n < lo then .bot
      else .concat (derivative a r) (.loop r (lo - 1) (some (n - 1)))

/-- `Pᵏ` contains the empty word iff `k = 0` or `P` does. -/
theorem powL_nil_iff (P : List σ → Prop) (k : Nat) : powL P k [] ↔ k = 0 ∨ P [] := by
  induction k with
  | zero => simp [powL]
  | succ k ih =>
    simp only [powL, Nat.add_one_ne_zero, false_or]
    constructor
    · rintro ⟨w1, w2, h, hp, -⟩
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h.symm
      exact hp
    · intro hp
      exact ⟨[], [], rfl, hp, ih.mpr (Or.inr hp)⟩

/-- Head decomposition of a non-empty word in `Pᵏ⁺¹`: empty leading pieces
are dropped, and the first non-empty one starts with `a`. -/
theorem powL_succ_cons (P : List σ → Prop) (k : Nat) (a : σ) (w : List σ) :
    powL P (k + 1) (a :: w) ↔ ∃ u v, w = u ++ v ∧ P (a :: u) ∧ powL P k v := by
  constructor
  · induction k generalizing w with
    | zero =>
      rintro ⟨w1, w2, h, hp, rfl⟩
      rw [List.append_nil] at h
      subst h
      exact ⟨w, [], (List.append_nil w).symm, hp, rfl⟩
    | succ k ih =>
      rintro ⟨w1, w2, h, hp, hk⟩
      rcases w1 with _ | ⟨b, u⟩
      · rw [List.nil_append] at h
        subst h
        obtain ⟨u, v, rfl, hu, hv⟩ := ih w hk
        exact ⟨u, v, rfl, hu, [], v, rfl, hp, hv⟩
      · rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨u, w2, rfl, hp, hk⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨a :: u, v, rfl, hu, hv⟩

theorem powL_zero_cons (P : List σ → Prop) (a : σ) (w : List σ) : ¬ powL P 0 (a :: w) := by
  simp [powL]

theorem null_correct (r : RE α) : null r = true ↔ L r [] := by
  induction r with
  | eps => simp [null, L]
  | bot => simp [null, L]
  | pred p => simp [null, L]
  | union r s ihr ihs => simp [null, L, ihr, ihs]
  | inter r s ihr ihs => simp [null, L, ihr, ihs]
  | concat r s ihr ihs =>
      simp only [null, Bool.and_eq_true, L, ihr, ihs]
      constructor
      · intro ⟨hr, hs⟩; exact ⟨[], [], rfl, hr, hs⟩
      · rintro ⟨w1, w2, heq, hr, hs⟩
        have h12 : w1 = [] ∧ w2 = [] := by
          rcases w1 with _ | ⟨a, w1⟩
          · simp at heq; exact ⟨rfl, heq⟩
          · simp at heq
        exact ⟨h12.1 ▸ hr, h12.2 ▸ hs⟩
  | star r ih => simp [null, L]; exact starL.nil
  | compl r ih =>
      simp only [null, L]
      cases hnr : null r <;> simp_all
  | xor r s ihr ihs =>
      simp only [null, L]
      cases hnr : null r <;> cases hns : null s <;> simp_all
  | loop r lo hi ih =>
      simp only [null, L, loopL, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih,
        powL_nil_iff]
      constructor
      · rintro ⟨hhi, h0 | hr⟩
        · subst h0
          exact ⟨0, Nat.le_refl 0, fun n _ => Nat.zero_le n, Or.inl rfl⟩
        · refine ⟨lo, Nat.le_refl lo, fun n hn => ?_, Or.inr hr⟩
          subst hn
          simpa using hhi
      · rintro ⟨k, hk, hkn, h0 | hr⟩
        · subst h0
          refine ⟨?_, Or.inl (Nat.le_zero.mp hk)⟩
          cases hi with
          | none => rfl
          | some n => simpa using Nat.le_trans hk (hkn n rfl)
        · refine ⟨?_, Or.inr hr⟩
          cases hi with
          | none => rfl
          | some n => simpa using Nat.le_trans hk (hkn n rfl)

-- Head-decomposition lemma for `starL`, needed to invert `L (star r) (a :: w)`.
theorem starL_cons (P : List σ → Prop) (a : σ) (w : List σ) :
    starL P (a :: w) ↔ ∃ w1 w2, w = w1 ++ w2 ∧ P (a :: w1) ∧ starL P w2 := by
  constructor
  · intro h
    generalize hw' : a :: w = w' at h
    cases h with
    | nil => simp at hw'
    | step hne hp hrest =>
        rename_i w1' w2'
        rcases w1' with _ | ⟨b, w1''⟩
        · exact absurd rfl hne
        · simp only [List.cons_append, List.cons.injEq] at hw'
          obtain ⟨hab, hweq⟩ := hw'
          subst hab
          exact ⟨w1'', w2', hweq, hp, hrest⟩
  · rintro ⟨w1, w2, heq, hp, hrest⟩
    subst heq
    have heq2 : a :: (w1 ++ w2) = (a :: w1) ++ w2 := by rw [List.cons_append]
    rw [heq2]
    exact starL.step (by simp) hp hrest

theorem derivative_correct (r : RE α) (a : σ) (w : List σ) :
    L (derivative a r) w ↔ L r (a :: w) := by
  induction r generalizing w with
  | eps => simp [derivative, L]
  | bot => simp [derivative, L]
  | pred p =>
      simp only [derivative, L]
      by_cases hp : EBA.models p a
      · simp only [hp, ite_true]
        simp only [L]
        constructor
        · intro h; exact ⟨a, by rw [h], hp⟩
        · rintro ⟨c, hc, _⟩
          exact (List.cons.injEq .. |>.mp hc).2
      · simp only [hp, ite_false, Bool.false_eq_true]
        simp only [L]
        constructor
        · exact False.elim
        · rintro ⟨c, hc, hmc⟩
          have h2 := List.cons.injEq .. |>.mp hc
          rw [←h2.1] at hmc
          exact hp hmc
  | union r s ihr ihs => simp only [derivative, L, ihr, ihs]
  | inter r s ihr ihs => simp only [derivative, L, ihr, ihs]
  | concat r s ihr ihs =>
      simp only [derivative]
      by_cases hr : null r = true
      · simp only [hr, ite_true]
        simp only [L]
        constructor
        · rintro (⟨w1, w2, heq, hdr, hsw2⟩ | hds)
          · exact ⟨a :: w1, w2, by rw [heq, List.cons_append], (ihr w1).mp hdr, hsw2⟩
          · exact ⟨[], a :: w, rfl, (null_correct r).mp hr, (ihs w).mp hds⟩
        · rintro ⟨w1, w2, heq, hrw1, hsw2⟩
          rcases w1 with _ | ⟨b, w1'⟩
          · right
            simp only [List.nil_append] at heq
            subst heq
            exact (ihs w).mpr hsw2
          · left
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨hab, hweq⟩ := heq
            subst hab
            exact ⟨w1', w2, hweq, (ihr w1').mpr hrw1, hsw2⟩
      · simp only [hr, ite_false, Bool.false_eq_true]
        simp only [L]
        constructor
        · rintro ⟨w1, w2, heq, hdr, hsw2⟩
          exact ⟨a :: w1, w2, by rw [heq, List.cons_append], (ihr w1).mp hdr, hsw2⟩
        · rintro ⟨w1, w2, heq, hrw1, hsw2⟩
          rcases w1 with _ | ⟨b, w1'⟩
          · exfalso
            apply hr
            simp only [List.nil_append] at heq
            subst heq
            exact (null_correct r).mpr hrw1
          · simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨hab, hweq⟩ := heq
            subst hab
            exact ⟨w1', w2, hweq, (ihr w1').mpr hrw1, hsw2⟩
  | star r ih =>
      simp only [derivative, L]
      rw [starL_cons]
      constructor
      · rintro ⟨w1, w2, heq, hdr, hrest⟩
        exact ⟨w1, w2, heq, (ih w1).mp hdr, hrest⟩
      · rintro ⟨w1, w2, heq, hp, hrest⟩
        exact ⟨w1, w2, heq, (ih w1).mpr hp, hrest⟩
  | compl r ih => simp only [derivative, L, ih]
  | xor r s ihr ihs => simp only [derivative, L, ihr, ihs]
  | loop r lo hi ih =>
      cases hi with
      | none =>
          simp only [derivative, L, loopL]
          constructor
          · rintro ⟨u, v, rfl, hu, k, hk, -, hv⟩
            exact ⟨k + 1, by omega, by simp, ((powL_succ_cons _ _ _ _).mpr
              ⟨u, v, rfl, (ih u).mp hu, hv⟩)⟩
          · rintro ⟨k, hk, -, hp⟩
            cases k with
            | zero => exact absurd hp (powL_zero_cons _ _ _)
            | succ k =>
              obtain ⟨u, v, rfl, hu, hv⟩ := (powL_succ_cons _ _ _ _).mp hp
              exact ⟨u, v, rfl, (ih u).mpr hu, k, by omega, by simp, hv⟩
      | some n =>
          simp only [derivative]
          split
          · rename_i hn
            simp only [L, loopL, false_iff, not_exists, not_and]
            intro k hk hkn hp
            have hkn := hkn n rfl
            cases k with
            | zero => exact powL_zero_cons _ _ _ hp
            | succ k => omega
          · rename_i hn
            simp only [L, loopL, Option.some.injEq, forall_eq']
            constructor
            · rintro ⟨u, v, rfl, hu, k, hk, hkn, hv⟩
              exact ⟨k + 1, by omega, by omega, ((powL_succ_cons _ _ _ _).mpr
                ⟨u, v, rfl, (ih u).mp hu, hv⟩)⟩
            · rintro ⟨k, hk, hkn, hp⟩
              cases k with
              | zero => exact absurd hp (powL_zero_cons _ _ _)
              | succ k =>
                obtain ⟨u, v, rfl, hu, hv⟩ := (powL_succ_cons _ _ _ _).mp hp
                exact ⟨u, v, rfl, (ih u).mpr hu, k, by omega, by omega, hv⟩

/-
A self-contained, VERIFIED decision procedure, not just individual
correctness lemmas to be chained by hand per instance. `acceptsBy` is a
plain executable function; `acceptsBy_correct` proves it sound and
complete ONCE, by induction on the word, so a future certificate only
needs `decide`/`rfl` to compute `acceptsBy` plus one application of this
theorem. This mirrors the standard pattern for verified
bisimulation-equivalence decision procedures (a `decide`-friendly
executable check plus a single soundness-and-completeness theorem) —
same pattern, simpler procedure.
-/
def acceptsBy (r : RE α) : List σ → Bool
  | []      => null r
  | a :: tl => acceptsBy (derivative a r) tl

theorem acceptsBy_correct (r : RE α) (w : List σ) : acceptsBy r w = true ↔ L r w := by
  induction w generalizing r with
  | nil => exact null_correct r
  | cons a w ih =>
      show acceptsBy (derivative a r) w = true ↔ L r (a :: w)
      rw [ih, derivative_correct]

end Z3SeqProofs
