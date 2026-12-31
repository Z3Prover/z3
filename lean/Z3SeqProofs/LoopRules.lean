import Z3SeqProofs.SeqRewriter

/-
Loop rules that are sound but that Z3 does not apply yet, and the bridge from
loops to the loop-free operators.

`Loops.lean` and the `Loop` section of `SeqRewriter.lean` prove the loop rules
that Z3 applies today. The rules here are candidates for Z3 (see the Z3 TODO
list in the README).

The bridge relates `r{lo,hi}` to concatenation: `r{k,k}` is the `k`-fold
concatenation `rᵏ` (`RE.rep`), `r{m,n} = rᵐ·(ε ∪ r)ⁿ⁻ᵐ` for `m ≤ n`,
`r{m,} = rᵐ·r*`, and `r{m,n} = ⊥` for `n < m`. `RE.unloop` expands every loop
this way, so every regex has a loop-free equivalent: loops add succinctness,
not expressiveness.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Repetition as concatenation -/

/-- `rᵏ` as a concatenation: `r·(r·(⋯·ε))`. -/
def RE.rep (r : RE α) : Nat → RE α
  | 0 => .eps
  | k + 1 => .concat r (r.rep k)

theorem L_rep (r : RE α) : ∀ (k : Nat) (w : List σ), L (r.rep k) w ↔ powL (L r) k w
  | 0, _ => Iff.rfl
  | k + 1, w => concatL_congr (fun _ => Iff.rfl) (L_rep r k) w

/-- `r?` as `mk_re_opt` builds it: `ε ∪ r`. -/
def RE.opt (r : RE α) : RE α := .union .eps r

/-- Padding with empty pieces: with `ε ∈ Q`, `Qʲ ⊆ Qᵏ` for `j ≤ k`. -/
theorem powL_pad {Q : List σ → Prop} (h0 : Q []) {j : Nat} :
    ∀ {k : Nat}, j ≤ k → ∀ {w : List σ}, powL Q j w → powL Q k w
  | 0, hjk, _, hw => by
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact hw
  | k + 1, hjk, w, hw => by
    by_cases hj : j = k + 1
    · subst hj
      exact hw
    · exact ⟨[], w, rfl, h0, powL_pad h0 (by omega) hw⟩

/-- `(ε ∪ P)ᵏ = P{0,k}`. -/
theorem powL_opt {P : List σ → Prop} :
    ∀ (k : Nat) (w : List σ), powL (fun v => v = [] ∨ P v) k w ↔ loopL P 0 (some k) w
  | 0, _ => loopL_zero_zero.symm
  | k + 1, w => by
    constructor
    · rintro ⟨w1, w2, rfl, h1 | h1, h2⟩
      · obtain ⟨j, -, hj, hp⟩ := (powL_opt k w2).mp h2
        subst h1
        exact ⟨j, Nat.zero_le j, some_bound (Nat.le_succ_of_le (hj k rfl)), hp⟩
      · obtain ⟨j, -, hj, hp⟩ := (powL_opt k w2).mp h2
        exact ⟨j + 1, Nat.zero_le _, some_bound (Nat.succ_le_succ (hj k rfl)),
          w1, w2, rfl, h1, hp⟩
    · rintro ⟨j, -, hj, hp⟩
      exact powL_pad (Or.inl rfl) (hj (k + 1) rfl) (powL_mono (fun _ h => Or.inr h) hp)

/-- `(ε ∪ r)ᵏ = r{0,k}`. -/
theorem L_rep_opt (r : RE α) (k : Nat) (w : List σ) :
    L (r.opt.rep k) w ↔ L (.loop r 0 (some k)) w := by
  rw [L_rep]
  exact powL_opt (P := L r) k w

/-- `r{k,k} = rᵏ`. `mk_re_power` builds the power `(_ re.^ k) r` as `r{k,k}`. -/
theorem L_loop_exact (r : RE α) (k : Nat) (w : List σ) :
    L (.loop r k (some k)) w ↔ L (r.rep k) w :=
  loopL_exact.trans (L_rep r k w).symm

/-- `r{k,k}` is nullable iff `k = 0` or `r` is. -/
theorem null_loop_exact (r : RE α) (k : Nat) :
    null (.loop r k (some k)) = (k == 0 || null r) := by
  simp [null]

/-- `δ(r{0,0}) = ⊥`: `r{0,0}` is `ε`. -/
theorem derivative_loop_zero (r : RE α) (a : σ) :
    derivative a (.loop r 0 (some 0)) = .bot := by
  simp [derivative]

/-- `δ(r{k+1,k+1}) = δ(r)·r{k,k}`. -/
theorem derivative_loop_succ (r : RE α) (a : σ) (k : Nat) :
    derivative a (.loop r (k + 1) (some (k + 1))) =
      .concat (derivative a r) (.loop r k (some k)) := by
  simp [derivative]

/-- `r{lo,n} = ⊥` for `n < lo`. -/
theorem L_loop_of_lt (r : RE α) {lo n : Nat} (h : n < lo) (w : List σ) :
    ¬ L (.loop r lo (some n)) w :=
  loopL_of_lt h

/-- `r{lo,n}` is not nullable for `n < lo`. -/
theorem null_loop_of_lt (r : RE α) {lo n : Nat} (h : n < lo) :
    null (.loop r lo (some n)) = false := by
  simp [null, Nat.not_le.mpr h]

/-- `δ(r{lo,n}) = ⊥` for `n < lo`. -/
theorem derivative_loop_of_lt (r : RE α) (a : σ) {lo n : Nat} (h : n < lo) :
    derivative a (.loop r lo (some n)) = .bot := by
  simp [derivative, h]

/-- `P{m,n} = Pᵐ·P{0,n-m}` for `m ≤ n`. -/
theorem loopL_split {P : List σ → Prop} {m n : Nat} (h : m ≤ n) (w : List σ) :
    loopL P m (some n) w ↔
      ∃ w1 w2, w = w1 ++ w2 ∧ powL P m w1 ∧ loopL P 0 (some (n - m)) w2 := by
  have e : loopL P m (some n) w ↔ loopL P (m + 0) (optAdd (some m) (some (n - m))) w := by
    simp only [Nat.add_zero, optAdd, Nat.add_sub_of_le h]
  rw [e, ← loopL_append (some_bound (Nat.le_refl m)) (some_bound (Nat.zero_le (n - m)))]
  exact concatL_congr (fun _ => loopL_exact) (fun _ => Iff.rfl) w

/-- `r{m,n} = rᵐ·(ε ∪ r)ⁿ⁻ᵐ` for `m ≤ n`. -/
theorem L_loop_eq_rep (r : RE α) {m n : Nat} (h : m ≤ n) (w : List σ) :
    L (.loop r m (some n)) w ↔ L (.concat (r.rep m) (r.opt.rep (n - m))) w := by
  show loopL (L r) m (some n) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ L (r.rep m) w1 ∧ L (r.opt.rep (n - m)) w2
  rw [loopL_split h]
  exact concatL_congr (fun v => (L_rep r m v).symm) (fun v => (L_rep_opt r (n - m) v).symm) w

/-- `P{m,} = Pᵐ·P*`. -/
theorem loopL_none_split {P : List σ → Prop} (m : Nat) (w : List σ) :
    loopL P m none w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ powL P m w1 ∧ starL P w2 :=
  (loopL_append (P := P) (some_bound (Nat.le_refl m)) (none_bound (k := 0)) w).symm.trans
    (concatL_congr (fun _ => loopL_exact) (fun _ => loopL_zero_none) w)

/-- `r{m,} = rᵐ·r*`. -/
theorem L_loop_none_eq_rep (r : RE α) (m : Nat) (w : List σ) :
    L (.loop r m none) w ↔ L (.concat (r.rep m) (.star r)) w := by
  show loopL (L r) m none w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ L (r.rep m) w1 ∧ starL (L r) w2
  rw [loopL_none_split]
  exact concatL_congr (fun v => (L_rep r m v).symm) (fun _ => Iff.rfl) w

/-! ## Loop-free equivalents -/

/-- No loop occurs in `r`. -/
def RE.loopFree : RE α → Bool
  | .eps | .bot | .pred _ => true
  | .union r s | .inter r s | .concat r s | .xor r s => r.loopFree && s.loopFree
  | .star r | .compl r => r.loopFree
  | .loop .. => false

/-- Expands every loop: `r{lo,} → rˡᵒ·r*`, `r{lo,hi} → rˡᵒ·(ε ∪ r)ʰⁱ⁻ˡᵒ` for
`lo ≤ hi`, and `r{lo,hi} → ⊥` for `hi < lo`. -/
def RE.unloop : RE α → RE α
  | .eps => .eps
  | .bot => .bot
  | .pred p => .pred p
  | .union r s => .union r.unloop s.unloop
  | .inter r s => .inter r.unloop s.unloop
  | .concat r s => .concat r.unloop s.unloop
  | .star r => .star r.unloop
  | .compl r => .compl r.unloop
  | .xor r s => .xor r.unloop s.unloop
  | .loop r lo none => .concat (r.unloop.rep lo) (.star r.unloop)
  | .loop r lo (some n) =>
    if n < lo then .bot else .concat (r.unloop.rep lo) (r.unloop.opt.rep (n - lo))

/-- `RE.unloop` preserves the language. -/
theorem L_unloop (r : RE α) (w : List σ) : L r.unloop w ↔ L r w := by
  induction r generalizing w with
  | eps => exact Iff.rfl
  | bot => exact Iff.rfl
  | pred p => exact Iff.rfl
  | union r s ihr ihs => exact or_congr (ihr w) (ihs w)
  | inter r s ihr ihs => exact and_congr (ihr w) (ihs w)
  | concat r s ihr ihs => exact concatL_congr ihr ihs w
  | star r ih => exact L_star_congr ih w
  | compl r ih => exact not_congr (ih w)
  | xor r s ihr ihs => exact iff_congr (ihr w) (not_congr (ihs w))
  | loop r lo hi ih =>
    cases hi with
    | none =>
      show L (.concat (r.unloop.rep lo) (.star r.unloop)) w ↔ L (.loop r lo none) w
      rw [← L_loop_none_eq_rep]
      exact loopL_congr ih lo none w
    | some n =>
      show L (if n < lo then .bot else _) w ↔ loopL (L r) lo (some n) w
      split
      · rename_i h
        exact ⟨False.elim, loopL_of_lt h⟩
      · rename_i h
        rw [← L_loop_eq_rep r.unloop (Nat.not_lt.mp h)]
        exact loopL_congr ih lo (some n) w

theorem RE.loopFree_rep {r : RE α} (h : r.loopFree = true) :
    ∀ k, (r.rep k).loopFree = true
  | 0 => rfl
  | k + 1 => by simp [RE.rep, RE.loopFree, h, RE.loopFree_rep h k]

/-- `RE.unloop` leaves no loop. -/
theorem RE.loopFree_unloop (r : RE α) : r.unloop.loopFree = true := by
  induction r
  case loop r lo hi ih =>
    cases hi with
    | none => simp [RE.unloop, RE.loopFree, RE.loopFree_rep ih, ih]
    | some n =>
      simp only [RE.unloop]
      split
      · rfl
      · have ho : r.unloop.opt.loopFree = true := by simp [RE.opt, RE.loopFree, ih]
        simp [RE.loopFree, RE.loopFree_rep ih, RE.loopFree_rep ho]
  all_goals simp_all [RE.unloop, RE.loopFree]

/-! ## Nested loops

`mk_re_loop` flattens `(r·r*){lo,hi}`, `(r{l,}){lo,}` for `lo ≥ 1` and
`(r{l,l}){n,n}`. The rules below flatten more nested loops, and loops of a
star. -/

/-- An upper-bound condition from its `Bool` test. -/
theorem bound_of_all {o : Option Nat} {p : Nat → Bool} (h : o.all p = true) :
    ∀ n, o = some n → p n = true := by
  intro n hn
  subst hn
  exact h

/-- `(P{a,b})ʲ = P{j·a,j·b}` for `a ≤ b`. -/
theorem powL_loopL_some {P : List σ → Prop} {a b : Nat} (hab : a ≤ b) :
    ∀ (j : Nat) (w : List σ),
      powL (loopL P a (some b)) j w ↔ loopL P (j * a) (some (j * b)) w
  | 0, _ => by
    simp only [Nat.zero_mul]
    exact loopL_zero_zero.symm
  | j + 1, w => by
    rw [Nat.add_one_mul j a, Nat.add_one_mul j b, Nat.add_comm (j * a) a,
      Nat.add_comm (j * b) b]
    show (∃ w1 w2, w = w1 ++ w2 ∧ loopL P a (some b) w1 ∧
      powL (loopL P a (some b)) j w2) ↔ _
    exact (concatL_congr (fun _ => Iff.rfl) (powL_loopL_some hab j) w).trans
      (loopL_append (some_bound hab) (some_bound (Nat.mul_le_mul_left j hab)) w)

/-- The no-gap condition propagates: if `[lo·a, lo·b]` and
`[(lo+1)·a, (lo+1)·b]` touch, so do `[j·a, j·b]` and `[(j+1)·a, (j+1)·b]`
for every `j ≥ lo`, as `a ≤ b`. -/
theorem loop_contig {a b lo : Nat} (hab : a ≤ b) (hg : (lo + 1) * a ≤ lo * b + 1) :
    ∀ j, lo ≤ j → (j + 1) * a ≤ j * b + 1
  | 0, hj => by
    obtain rfl : lo = 0 := Nat.le_zero.mp hj
    exact hg
  | j + 1, hj => by
    by_cases he : lo = j + 1
    · rw [he] at hg
      exact hg
    · have ih := loop_contig hab hg j (by omega)
      have e1 := Nat.add_one_mul (j + 1) a
      have e2 := Nat.add_one_mul j b
      omega

/-- Without gaps, the intervals `[j·a, j·b]` for `lo ≤ j ≤ n` cover
`[lo·a, n·b]`. -/
theorem loop_cover {a b lo : Nat} (hab : a ≤ b) (hg : (lo + 1) * a ≤ lo * b + 1) :
    ∀ n k, lo ≤ n → lo * a ≤ k → k ≤ n * b →
      ∃ j, lo ≤ j ∧ j ≤ n ∧ j * a ≤ k ∧ k ≤ j * b
  | 0, k, hn, hk1, hk2 => by
    obtain rfl : lo = 0 := Nat.le_zero.mp hn
    exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, hk1, hk2⟩
  | n + 1, k, hn, hk1, hk2 => by
    by_cases he : lo = n + 1
    · rw [he] at hk1
      exact ⟨n + 1, Nat.le_of_eq he, Nat.le_refl _, hk1, hk2⟩
    · by_cases hk : k ≤ n * b
      · obtain ⟨j, h1, h2, h3, h4⟩ := loop_cover hab hg n k (by omega) hk1 hk
        exact ⟨j, h1, by omega, h3, h4⟩
      · have hc := loop_contig hab hg n (by omega)
        exact ⟨n + 1, hn, Nat.le_refl _, by omega, hk2⟩

/-- `(P{a,b}){lo,h} = P{lo·a,h·b}` for `a ≤ b ≤ ...` when the intervals
`[j·a, j·b]` for `lo ≤ j ≤ h` leave no gap: `h = lo`, or
`(lo+1)·a ≤ lo·b + 1`. -/
theorem loopL_loopL_some {P : List σ → Prop} {a b lo h : Nat} (hab : a ≤ b) (hlh : lo ≤ h)
    (hg : h = lo ∨ (lo + 1) * a ≤ lo * b + 1) (w : List σ) :
    loopL (loopL P a (some b)) lo (some h) w ↔ loopL P (lo * a) (some (h * b)) w := by
  constructor
  · rintro ⟨j, hj1, hj2, hp⟩
    obtain ⟨k, hk1, hk2, hk⟩ := (powL_loopL_some hab j w).mp hp
    have e1 := Nat.mul_le_mul_right a hj1
    have e2 := Nat.mul_le_mul_right b (hj2 h rfl)
    have e3 := hk2 (j * b) rfl
    exact ⟨k, by omega, fun n hn => by cases hn; omega, hk⟩
  · rintro ⟨k, hk1, hk2, hk⟩
    have hkb := hk2 (h * b) rfl
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ : ∃ j, lo ≤ j ∧ j ≤ h ∧ j * a ≤ k ∧ k ≤ j * b := by
      rcases hg with he | hg
      · exact ⟨lo, Nat.le_refl lo, hlh, hk1, by rw [← he]; exact hkb⟩
      · exact loop_cover hab hg h k hlh hk1 hkb
    exact ⟨j, hj1, some_bound hj2, (powL_loopL_some hab j w).mpr ⟨k, hj3, some_bound hj4, hk⟩⟩

/-- `(P{a,b}){lo,} = P{lo·a,}` for `a ≤ b` and `1 ≤ b` when
`(lo+1)·a ≤ lo·b + 1`. -/
theorem loopL_loopL_some_none {P : List σ → Prop} {a b lo : Nat} (hab : a ≤ b) (hb : 1 ≤ b)
    (hg : (lo + 1) * a ≤ lo * b + 1) (w : List σ) :
    loopL (loopL P a (some b)) lo none w ↔ loopL P (lo * a) none w := by
  constructor
  · rintro ⟨j, hj1, -, hp⟩
    obtain ⟨k, hk1, -, hk⟩ := (powL_loopL_some hab j w).mp hp
    have e1 := Nat.mul_le_mul_right a hj1
    exact ⟨k, by omega, none_bound, hk⟩
  · rintro ⟨k, hk1, -, hk⟩
    have e : k ≤ (lo + k) * b := by
      have := Nat.mul_le_mul_left (lo + k) hb
      rw [Nat.mul_one] at this
      omega
    obtain ⟨j, hj1, -, hj3, hj4⟩ := loop_cover hab hg (lo + k) k (Nat.le_add_right lo k) hk1 e
    exact ⟨j, hj1, none_bound, (powL_loopL_some hab j w).mpr ⟨k, hj3, some_bound hj4, hk⟩⟩

/-- `(P{a,}){lo,hi} = P{lo·a,}` for consistent bounds with `hi ≠ 0`, when
`lo ≥ 1` or `a ≤ 1`. -/
theorem loopL_loopL_none_any {P : List σ → Prop} {a lo : Nat} {hi : Option Nat}
    (hc : ∀ n, hi = some n → lo ≤ n) (h0 : hi ≠ some 0) (hlo : 1 ≤ lo ∨ a ≤ 1)
    (w : List σ) : loopL (loopL P a none) lo hi w ↔ loopL P (lo * a) none w := by
  constructor
  · rintro ⟨k, hk, -, hp⟩
    cases k with
    | zero =>
      obtain rfl : w = [] := hp
      obtain rfl : lo = 0 := Nat.le_zero.mp hk
      exact ⟨0, Nat.le_of_eq (Nat.zero_mul a), none_bound, rfl⟩
    | succ j =>
      obtain ⟨m, hm, -, hpm⟩ := (powL_loopL_none a j w).mp hp
      have e := Nat.mul_le_mul_right a hk
      exact ⟨m, by omega, none_bound, hpm⟩
  · rintro ⟨m, hm, -, hpm⟩
    by_cases hl : lo = 0
    · subst hl
      cases m with
      | zero => exact ⟨0, Nat.le_refl 0, fun n _ => Nat.zero_le n, hpm⟩
      | succ m =>
        have h1 : a ≤ m + 1 := by omega
        refine ⟨1, Nat.zero_le 1, fun n hn => ?_, powL_one.mpr ⟨m + 1, h1, none_bound, hpm⟩⟩
        subst hn
        exact Nat.pos_of_ne_zero fun e => h0 (by rw [e])
    · obtain ⟨j, rfl⟩ : ∃ j, lo = j + 1 := ⟨lo - 1, by omega⟩
      exact ⟨j + 1, Nat.le_refl _, hc, (powL_loopL_none a j w).mpr ⟨m, hm, none_bound, hpm⟩⟩

/-- `(P*){lo,hi} = P*` for consistent bounds with `hi ≠ 0`. -/
theorem loopL_starL {P : List σ → Prop} {lo : Nat} {hi : Option Nat}
    (hc : ∀ n, hi = some n → lo ≤ n) (h0 : hi ≠ some 0) (w : List σ) :
    loopL (starL P) lo hi w ↔ starL P w := by
  constructor
  · rintro ⟨k, -, -, hk⟩
    exact starL_flatten (starL_iff_powL.mpr ⟨k, hk⟩)
  · intro h
    refine ⟨max lo 1, Nat.le_max_left lo 1, fun n hn => ?_,
      powL_pad starL.nil (Nat.le_max_right lo 1) (powL_one.mpr h)⟩
    have := hc n hn
    have : n ≠ 0 := fun e => h0 (by rw [hn, e])
    omega

/-- `(P{a,hi})* = P*` for `a ≤ 1 ≤ hi`. -/
theorem starL_loopL {P : List σ → Prop} {a : Nat} {hi : Option Nat} (ha : a ≤ 1)
    (h1 : ∀ n, hi = some n → 1 ≤ n) (w : List σ) :
    starL (loopL P a hi) w ↔ starL P w := by
  constructor
  · intro h
    refine starL_flatten (starL_mono (fun v hv => ?_) h)
    obtain ⟨k, -, -, hk⟩ := hv
    exact starL_iff_powL.mpr ⟨k, hk⟩
  · exact starL_mono fun _ hv => ⟨1, ha, h1, powL_one.mpr hv⟩

section Flatten
variable [DecidableEq α] [TotalOrder (RE α)]

/-- Flattens a loop of a loop or of a star, for consistent outer bounds.
`mk_loop` builds the result.

* `(r{a,b}){lo,h} → r{lo·a,h·b}` for `a ≤ b` when `h = lo` or
  `(lo+1)·a ≤ lo·b + 1`;
* `(r{a,b}){lo,} → r{lo·a,}` for `a ≤ b` and `1 ≤ b` when
  `(lo+1)·a ≤ lo·b + 1`;
* `(r{a,}){lo,hi} → r{lo·a,}` for `hi ≠ 0` when `lo ≥ 1` or `a ≤ 1`;
* `(r*){lo,hi} → r*` for `hi ≠ 0`.

The conditions say that the intervals `[j·a, j·b]` for `lo ≤ j ≤ h` leave
no gap. `mk_re_loop` has the first rule only for `a = b` and `h = lo`, and
the third only for `hi` infinite. -/
def loopFlat : RE α → Nat → Option Nat → Option (RE α)
  | .loop r a (some b), lo, some h =>
    if a ≤ b ∧ lo ≤ h ∧ (h = lo ∨ (lo + 1) * a ≤ lo * b + 1)
    then some (loopR r (lo * a) (some (h * b))) else none
  | .loop r a (some b), lo, none =>
    if a ≤ b ∧ 1 ≤ b ∧ (lo + 1) * a ≤ lo * b + 1 then some (loopR r (lo * a) none) else none
  | .loop r a none, lo, some h =>
    if lo ≤ h ∧ h ≠ 0 ∧ (1 ≤ lo ∨ a ≤ 1) then some (loopR r (lo * a) none) else none
  | .loop r a none, lo, none =>
    if 1 ≤ lo ∨ a ≤ 1 then some (loopR r (lo * a) none) else none
  | .star r, lo, some h => if lo ≤ h ∧ h ≠ 0 then some (.star r) else none
  | .star r, _, none => some (.star r)
  | _, _, _ => none

theorem loopFlat_sound {x z : RE α} {lo : Nat} {hi : Option Nat}
    (h : loopFlat x lo hi = some z) (w : List σ) : L z w ↔ L (.loop x lo hi) w := by
  unfold loopFlat at h
  split at h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨hab, hlh, hg⟩ := hg
      rw [loopR_correct]
      exact (loopL_loopL_some hab hlh hg w).symm
    · cases h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨hab, hb, hg⟩ := hg
      rw [loopR_correct]
      exact (loopL_loopL_some_none hab hb hg w).symm
    · cases h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨hlh, h0, hg⟩ := hg
      rw [loopR_correct]
      exact (loopL_loopL_none_any (some_bound hlh) (fun e => h0 (Option.some.inj e)) hg w).symm
    · cases h
  · split at h
    · rename_i hg
      cases h
      rw [loopR_correct]
      exact (loopL_loopL_none_any none_bound (fun e => nomatch e) hg w).symm
    · cases h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨hlh, h0⟩ := hg
      exact (loopL_starL (some_bound hlh) (fun e => h0 (Option.some.inj e)) w).symm
    · cases h
  · cases h
    exact (loopL_starL none_bound (fun e => nomatch e) w).symm
  · cases h

/-- `(r{a,hi})* → r*` for `a ≤ 1 ≤ hi`. `mk_star` builds the result.
`mk_re_star` has no loop rule. -/
def starLoop : RE α → Option (RE α)
  | .loop r a hi =>
    if a ≤ 1 ∧ hi.all (fun n => decide (1 ≤ n)) = true then some (starR r) else none
  | _ => none

theorem starLoop_sound {x z : RE α} (h : starLoop x = some z) (w : List σ) :
    L z w ↔ L (.star x) w := by
  unfold starLoop at h
  split at h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨ha, h1⟩ := hg
      rw [starR_correct]
      exact (starL_loopL ha (fun n hn => of_decide_eq_true (bound_of_all h1 n hn)) w).symm
    · cases h
  · cases h

end Flatten

/-! ## Unions of repetitions

`mk_re_union` merges two loops of one body only when one contains the
other: `merge_regex_sets` drops an operand that `is_subset` includes in the
other, and `is_subset` compares two-parameter loops by their intervals. With
`r* = r{0,}`, `ε = r{0,0}` and `r = r{1,1}`, a union of two repetitions of
`r` is one repetition of `r` whenever their intervals touch or overlap. -/

/-- The larger of two upper bounds, where `none` is infinite. -/
def optMax : Option Nat → Option Nat → Option Nat
  | some x, some y => some (max x y)
  | _, _ => none

theorem optMax_eq_some {a b : Option Nat} {n : Nat} (h : optMax a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = max x y := by
  cases a <;> cases b <;> simp only [optMax, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- `P{a,ha} ∪ P{c,hc} = P{min a c, max ha hc}` when neither interval leaves a
gap before the other: `c ≤ ha + 1` and `a ≤ hc + 1`. The bounds need not be
consistent. -/
theorem loopL_union {P : List σ → Prop} {a c : Nat} {ha hc : Option Nat}
    (t1 : ∀ n, ha = some n → c ≤ n + 1) (t2 : ∀ n, hc = some n → a ≤ n + 1) (w : List σ) :
    (loopL P a ha w ∨ loopL P c hc w) ↔ loopL P (min a c) (optMax ha hc) w := by
  constructor
  · rintro (⟨k, hk1, hk2, hp⟩ | ⟨k, hk1, hk2, hp⟩)
    · refine ⟨k, by omega, fun n hn => ?_, hp⟩
      obtain ⟨x, y, rfl, rfl, rfl⟩ := optMax_eq_some hn
      have := hk2 x rfl
      omega
    · refine ⟨k, by omega, fun n hn => ?_, hp⟩
      obtain ⟨x, y, rfl, rfl, rfl⟩ := optMax_eq_some hn
      have := hk2 y rfl
      omega
  · rintro ⟨k, hk1, hk2, hp⟩
    cases ha with
    | none =>
      cases hc with
      | none =>
        by_cases h : a ≤ k
        · exact .inl ⟨k, h, none_bound, hp⟩
        · exact .inr ⟨k, by omega, none_bound, hp⟩
      | some y =>
        have := t2 y rfl
        by_cases h : a ≤ k
        · exact .inl ⟨k, h, none_bound, hp⟩
        · exact .inr ⟨k, by omega, some_bound (by omega), hp⟩
    | some x =>
      have := t1 x rfl
      cases hc with
      | none =>
        by_cases h : c ≤ k
        · exact .inr ⟨k, h, none_bound, hp⟩
        · exact .inl ⟨k, by omega, some_bound (by omega), hp⟩
      | some y =>
        have := t2 y rfl
        have := hk2 (max x y) rfl
        by_cases h : a ≤ k ∧ k ≤ x
        · exact .inl ⟨k, h.1, some_bound h.2, hp⟩
        · exact .inr ⟨k, by omega, some_bound (by omega), hp⟩

/-- The body of a loop or a star. -/
def RE.repBody? : RE α → Option (RE α)
  | .loop r _ _ | .star r => some r
  | _ => none

section RepOf
variable [DecidableEq α]

/-- `x` as a repetition `body{lo,hi}`: a loop of `body`, `body* = body{0,}`,
`ε = body{0,0}` or `body = body{1,1}`. -/
def RE.repOf? (body : RE α) : RE α → Option (Nat × Option Nat)
  | .loop r lo hi => if r = body then some (lo, hi) else none
  | .star r => if r = body then some (0, none) else none
  | .eps => some (0, some 0)
  | x => if x = body then some (1, some 1) else none

theorem RE.repOf?_sound {body x : RE α} {lo : Nat} {hi : Option Nat}
    (h : body.repOf? x = some (lo, hi)) (w : List σ) : L x w ↔ loopL (L body) lo hi w := by
  unfold RE.repOf? at h
  split at h
  · split at h
    · rename_i he
      cases h
      subst he
      exact Iff.rfl
    · cases h
  · split at h
    · rename_i he
      cases h
      subst he
      exact loopL_zero_none.symm
    · cases h
  · cases h
    exact loopL_zero_zero.symm
  · split at h
    · rename_i he
      cases h
      subst he
      exact loopL_one_one.symm
    · cases h

end RepOf

section Union
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `x ∪ y → r{min a c, max ha hc}` for repetitions `x = r{a,ha}` and
`y = r{c,hc}` (see `RE.repOf?`) whose intervals touch or overlap. `mk_loop`
builds the result. -/
def loopUnionWith (r x y : RE α) : Option (RE α) :=
  match r.repOf? x, r.repOf? y with
  | some (a, ha), some (c, hc) =>
    if ha.all (fun n => decide (c ≤ n + 1)) = true ∧ hc.all (fun n => decide (a ≤ n + 1)) = true
    then some (loopR r (min a c) (optMax ha hc)) else none
  | _, _ => none

theorem loopUnionWith_sound {r x y z : RE α} (h : loopUnionWith r x y = some z) (w : List σ) :
    L z w ↔ L (.union x y) w := by
  unfold loopUnionWith at h
  rcases hx : r.repOf? x with _ | ⟨a, ha⟩ <;> rcases hy : r.repOf? y with _ | ⟨c, hc⟩ <;>
    simp only [hx, hy, reduceCtorEq] at h
  split at h
  · rename_i hg
    cases h
    obtain ⟨g1, g2⟩ := hg
    rw [loopR_correct]
    exact (loopL_union (fun n hn => of_decide_eq_true (bound_of_all g1 n hn))
      (fun n hn => of_decide_eq_true (bound_of_all g2 n hn)) w).symm.trans
      (or_congr (RE.repOf?_sound hx w).symm (RE.repOf?_sound hy w).symm)
  · cases h

/-- Merges a union of two repetitions of the body of a loop or star `x` or `y`
(see `loopUnionWith`). -/
def loopUnion (x y : RE α) : Option (RE α) :=
  match x.repBody?, y.repBody? with
  | some r, _ => loopUnionWith r x y
  | none, some r => loopUnionWith r x y
  | none, none => none

theorem loopUnion_sound {x y z : RE α} (h : loopUnion x y = some z) (w : List σ) :
    L z w ↔ L (.union x y) w := by
  unfold loopUnion at h
  split at h
  · exact loopUnionWith_sound h w
  · exact loopUnionWith_sound h w
  · cases h

end Union

/-! ## Intersections of class repetitions

`mk_re_inter` intersects two loops only when `is_subset` includes one in the
other. A repetition `(pred p){a,ha}` of a class is the words over `p` with
length in `[a, ha]`, so two such repetitions intersect to one repetition of
the intersected class. -/

/-- The smaller of two upper bounds, where `none` is infinite. -/
def optMin : Option Nat → Option Nat → Option Nat
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

theorem optMin_bound {k : Nat} (ha hc : Option Nat) :
    (∀ n, optMin ha hc = some n → k ≤ n) ↔
      (∀ n, ha = some n → k ≤ n) ∧ (∀ n, hc = some n → k ≤ n) := by
  cases ha <;> cases hc <;> simp [optMin, Nat.le_min]

/-- `(pred p)ᵏ` is the words of length `k` over `p`. -/
theorem powL_pred (p : α) : ∀ (k : Nat) (w : List σ),
    powL (L (.pred p : RE α)) k w ↔ w.length = k ∧ ∀ c ∈ w, EBA.models p c = true
  | 0, w => by
    constructor
    · intro h
      obtain rfl : w = [] := h
      exact ⟨rfl, fun c hc => nomatch hc⟩
    · rintro ⟨hl, -⟩
      exact List.eq_nil_of_length_eq_zero hl
  | k + 1, w => by
    constructor
    · rintro ⟨w1, w2, rfl, ⟨c, rfl, hc⟩, h2⟩
      obtain ⟨hl, hall⟩ := (powL_pred p k w2).mp h2
      show (c :: w2).length = k + 1 ∧ ∀ d ∈ c :: w2, EBA.models p d = true
      refine ⟨by rw [List.length_cons, hl], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hall d hd
    · rintro ⟨hl, hall⟩
      cases w with
      | nil => cases hl
      | cons c v =>
        have hv : v.length = k := by simpa using hl
        exact ⟨[c], v, rfl, ⟨c, rfl, hall c (List.mem_cons.mpr (.inl rfl))⟩,
          (powL_pred p k v).mpr ⟨hv, fun d hd => hall d (List.mem_cons.mpr (.inr hd))⟩⟩

/-- `(pred p){lo,hi}` is the words over `p` with length in `[lo, hi]`. -/
theorem loopL_pred (p : α) (lo : Nat) (hi : Option Nat) (w : List σ) :
    loopL (L (.pred p : RE α)) lo hi w ↔
      lo ≤ w.length ∧ (∀ n, hi = some n → w.length ≤ n) ∧ ∀ c ∈ w, EBA.models p c = true := by
  constructor
  · rintro ⟨k, hk1, hk2, hp⟩
    obtain ⟨rfl, hall⟩ := (powL_pred p k w).mp hp
    exact ⟨hk1, hk2, hall⟩
  · rintro ⟨h1, h2, hall⟩
    exact ⟨w.length, h1, h2, (powL_pred p _ w).mpr ⟨rfl, hall⟩⟩

/-- `(pred p){l1,h1} ∩ (pred q){l2,h2} = (pred (p ⊓ q)){max l1 l2, min h1 h2}`. -/
theorem loopL_pred_inter (p q : α) (l1 l2 : Nat) (h1 h2 : Option Nat) (w : List σ) :
    (loopL (L (.pred p : RE α)) l1 h1 w ∧ loopL (L (.pred q : RE α)) l2 h2 w) ↔
      loopL (L (.pred (EBA.inf p q) : RE α)) (max l1 l2) (optMin h1 h2) w := by
  rw [loopL_pred, loopL_pred, loopL_pred]
  constructor
  · rintro ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩
    refine ⟨by omega, (optMin_bound h1 h2).mpr ⟨b1, b2⟩, fun c hc => ?_⟩
    simp [EBA.models_inf, c1 c hc, c2 c hc]
  · rintro ⟨a, b, hall⟩
    obtain ⟨b1, b2⟩ := (optMin_bound h1 h2).mp b
    have hpq : ∀ c ∈ w, EBA.models p c = true ∧ EBA.models q c = true := fun c hc => by
      simpa [EBA.models_inf] using hall c hc
    exact ⟨⟨by omega, b1, fun c hc => (hpq c hc).1⟩, by omega, b2, fun c hc => (hpq c hc).2⟩

/-- `x` as a repetition `(pred p){lo,hi}` of a class (see `RE.rangeOf?`), with
`r* = r{0,}` and `r = r{1,1}`. -/
def RE.classRep? : RE α → Option (α × Nat × Option Nat)
  | .loop r lo hi => r.rangeOf?.map fun p => (p, lo, hi)
  | .star r => r.rangeOf?.map fun p => (p, 0, none)
  | x => x.rangeOf?.map fun p => (p, 1, some 1)

theorem RE.classRep?_sound {x : RE α} {p : α} {lo : Nat} {hi : Option Nat}
    (h : x.classRep? = some (p, lo, hi)) (w : List σ) :
    L x w ↔ loopL (L (.pred p : RE α)) lo hi w := by
  unfold RE.classRep? at h
  split at h
  · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact loopL_congr (RE.rangeOf?_sound hq) _ _ w
  · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (L_star_congr (RE.rangeOf?_sound hq) w).trans loopL_zero_none.symm
  · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (RE.rangeOf?_sound hq w).trans loopL_one_one.symm

section Inter
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `x ∩ y → (pred (p ⊓ q)){max a c, min ha hc}` for class repetitions
`x = (pred p){a,ha}` and `y = (pred q){c,hc}` (see `RE.classRep?`). `mk_loop`
builds the result. -/
def loopInter (x y : RE α) : Option (RE α) :=
  match x.classRep?, y.classRep? with
  | some (p, a, ha), some (q, c, hc) =>
    some (loopR (.pred (EBA.inf p q)) (max a c) (optMin ha hc))
  | _, _ => none

theorem loopInter_sound {x y z : RE α} (h : loopInter x y = some z) (w : List σ) :
    L z w ↔ L (.inter x y) w := by
  unfold loopInter at h
  rcases hx : x.classRep? with _ | ⟨p, a, ha⟩ <;> rcases hy : y.classRep? with _ | ⟨q, c, hc⟩ <;>
    simp only [hx, hy, reduceCtorEq, Option.some.injEq] at h
  subst h
  rw [loopR_correct]
  exact (loopL_pred_inter p q a c ha hc w).symm.trans
    (and_congr (RE.classRep?_sound hx w).symm (RE.classRep?_sound hy w).symm)

end Inter

/-! ## Nullable bodies

`mk_re_loop` has no rule for a nullable body. With `ε ∈ r`, the lower bound
of `r{lo,hi}` is irrelevant. -/

/-- With `ε ∈ P`, `P{lo,hi} = P{0,hi}` for consistent bounds. -/
theorem loopL_of_nil {P : List σ → Prop} (h0 : P []) {lo : Nat} {hi : Option Nat}
    (hc : ∀ n, hi = some n → lo ≤ n) (w : List σ) : loopL P lo hi w ↔ loopL P 0 hi w := by
  constructor
  · rintro ⟨k, -, hk2, hp⟩
    exact ⟨k, Nat.zero_le k, hk2, hp⟩
  · rintro ⟨k, -, hk2, hp⟩
    refine ⟨max k lo, Nat.le_max_right k lo, fun n hn => ?_,
      powL_pad h0 (Nat.le_max_left k lo) hp⟩
    have := hk2 n hn
    have := hc n hn
    omega

/-- `εᵏ = ε`. -/
theorem powL_eps : ∀ {k : Nat} {w : List σ}, powL (fun v => v = []) k w → w = []
  | 0, _, h => h
  | _ + 1, _, h => by
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    obtain rfl : w1 = [] := h1
    exact powL_eps h2

/-- `ε{lo,hi} = ε` for consistent bounds. -/
theorem loopL_eps {lo : Nat} {hi : Option Nat} (hc : ∀ n, hi = some n → lo ≤ n) (w : List σ) :
    loopL (fun v : List σ => v = []) lo hi w ↔ w = [] := by
  constructor
  · rintro ⟨k, -, -, hp⟩
    exact powL_eps hp
  · rintro rfl
    exact ⟨lo, Nat.le_refl lo, hc, (powL_nil_iff _ lo).mpr (.inr rfl)⟩

/-- `(ε ∪ P){lo,hi} = P{0,hi}` for consistent bounds. -/
theorem loopL_opt {P : List σ → Prop} {lo : Nat} {hi : Option Nat}
    (hc : ∀ n, hi = some n → lo ≤ n) (w : List σ) :
    loopL (fun v => v = [] ∨ P v) lo hi w ↔ loopL P 0 hi w := by
  refine (loopL_of_nil (P := fun v => v = [] ∨ P v) (.inl rfl) hc w).trans ⟨?_, ?_⟩
  · rintro ⟨k, -, hk2, hp⟩
    obtain ⟨j, -, hj, hpj⟩ := (powL_opt k w).mp hp
    exact ⟨j, Nat.zero_le j, fun n hn => Nat.le_trans (hj k rfl) (hk2 n hn), hpj⟩
  · rintro ⟨j, -, hj2, hpj⟩
    exact ⟨j, Nat.zero_le j, hj2, powL_mono (fun _ h => .inr h) hpj⟩

/-- `r` as `ε ∪ s` or `s ∪ ε`. -/
def RE.optBody? : RE α → Option (RE α)
  | .union .eps s => some s
  | .union s .eps => some s
  | _ => none

theorem RE.optBody?_sound {r s : RE α} (h : r.optBody? = some s) (v : List σ) :
    L r v ↔ v = [] ∨ L s v := by
  unfold RE.optBody? at h
  split at h
  · cases h
    exact Iff.rfl
  · cases h
    exact or_comm
  · cases h

section Null
variable [DecidableEq α] [TotalOrder (RE α)]

/-- Loops of a nullable body, for consistent bounds. `mk_loop` builds the
result.

* `ε{lo,hi} → ε`;
* `(ε ∪ s){lo,hi} → s{0,hi}`, for either order of the union;
* `r{lo,hi} → r{0,hi}` for nullable `r` and `lo ≠ 0`. -/
def loopNull (r : RE α) (lo : Nat) (hi : Option Nat) : Option (RE α) :=
  if hi.all (fun n => decide (lo ≤ n)) = true then
    if r = .eps then some .eps
    else match r.optBody? with
      | some s => some (loopR s 0 hi)
      | none => if null r = true ∧ lo ≠ 0 then some (loopR r 0 hi) else none
  else none

theorem loopNull_sound {r z : RE α} {lo : Nat} {hi : Option Nat}
    (h : loopNull r lo hi = some z) (w : List σ) : L z w ↔ L (.loop r lo hi) w := by
  unfold loopNull at h
  split at h
  · rename_i hg
    have hc : ∀ n, hi = some n → lo ≤ n := fun n hn => of_decide_eq_true (bound_of_all hg n hn)
    split at h
    · rename_i he
      cases h
      subst he
      exact (loopL_eps hc w).symm
    · rcases ho : r.optBody? with _ | s <;> simp only [ho] at h
      · split at h
        · rename_i hn
          cases h
          rw [loopR_correct]
          exact (loopL_of_nil ((null_correct r).mp hn.1) hc w).symm
        · cases h
      · cases h
        rw [loopR_correct]
        exact ((loopL_congr (RE.optBody?_sound ho) lo hi w).trans (loopL_opt hc w)).symm
  · cases h

end Null

end Z3SeqProofs
