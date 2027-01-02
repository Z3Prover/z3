import Z3SeqProofs.SmartStar

/-
The algebra of `powL` and `loopL`, the languages of `r{k}` and of Z3's
`re.loop` (`Regex.lean`). The loop rules of `mk_re_loop`, of `mk_re_concat`
and of `reduce_re_is_empty` (`SeqRewriter.lean`), of `seq_subset::is_subset`
(`SeqSubset.lean`) and of the derivative engine (`SmartDerivative.lean`)
are sound by the facts proved here.

`powL P k` is the power `Pᵏ` and `loopL P lo hi` is the union of the powers
`Pᵏ` with `lo ≤ k ≤ hi`, where `hi = none` is unbounded. The main facts:

* `powL_add` and `powL_mul`: `Pᵐ⁺ⁿ = Pᵐ·Pⁿ` and `(Pˡ)ᵐ = Pᵐˡ`;
* `starL_iff_powL`: `P* = ⋃ₖ Pᵏ`, hence `P{0,} = P*` (`loopL_zero_none`);
* `loopL_append`: `P{l1,h1}·P{l2,h2} = P{l1+l2,h1+h2}` when `l1 ≤ h1` and
  `l2 ≤ h2`, where `optAdd` adds upper bounds and `none` is infinite;
* `powL_loopL_none`: `(P{l,})ᵏ = P{kl,}` for `k ≥ 1`.

The rules of `mk_re_loop` follow: `P·P* = P{1,}` (`concat_starL_iff`),
`(P{1,}){lo,hi} = P{lo,}` (`loopL_loopL_one_none`), flattening nested
loops when the count intervals have no gaps (`loopL_loopL_some`,
`loopL_loopL_some_none`, `loopL_loopL_none_any`), and repeating a star
(`loopL_starL`).
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Powers -/

/-- `Pᵏ` is monotone in `P`. -/
theorem powL_mono {P Q : List σ → Prop} (h : ∀ w, P w → Q w) :
    ∀ {k : Nat} {w : List σ}, powL P k w → powL Q k w
  | 0, _, hw => hw
  | _ + 1, _, ⟨w1, w2, he, h1, h2⟩ => ⟨w1, w2, he, h _ h1, powL_mono h h2⟩

theorem powL_congr {P Q : List σ → Prop} (h : ∀ w, P w ↔ Q w) (k : Nat) (w : List σ) :
    powL P k w ↔ powL Q k w :=
  ⟨powL_mono fun v => (h v).mp, powL_mono fun v => (h v).mpr⟩

theorem powL_one {P : List σ → Prop} {w : List σ} : powL P 1 w ↔ P w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, rfl⟩
    rwa [List.append_nil]
  · intro h
    exact ⟨w, [], (List.append_nil w).symm, h, rfl⟩

/-- `Pᵐ⁺ⁿ = Pᵐ·Pⁿ`. -/
theorem powL_add {P : List σ → Prop} (m n : Nat) (w : List σ) :
    powL P (m + n) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ powL P m w1 ∧ powL P n w2 := by
  induction m generalizing w with
  | zero =>
    rw [Nat.zero_add]
    constructor
    · intro h
      exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩
      exact h
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      obtain ⟨v1, v2, rfl, h1, h2⟩ := (ih v).mp hv
      exact ⟨u ++ v1, v2, (List.append_assoc ..).symm, ⟨u, v1, rfl, hu, h1⟩, h2⟩
    · rintro ⟨w1, w2, rfl, ⟨u, v, rfl, hu, hv⟩, h2⟩
      exact ⟨u, v ++ w2, List.append_assoc .., hu, (ih _).mpr ⟨v, w2, rfl, hv, h2⟩⟩

/-- `(Pˡ)ᵐ = Pᵐˡ`. -/
theorem powL_mul {P : List σ → Prop} (l m : Nat) (w : List σ) :
    powL (powL P l) m w ↔ powL P (m * l) w := by
  induction m generalizing w with
  | zero => simp only [Nat.zero_mul, powL]
  | succ m ih =>
    rw [Nat.add_one_mul, Nat.add_comm (m * l) l, powL_add (P := P) l (m * l) w]
    constructor
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      exact ⟨w1, w2, rfl, h1, (ih w2).mp h2⟩
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      exact ⟨w1, w2, rfl, h1, (ih w2).mpr h2⟩

/-- `P* = ⋃ₖ Pᵏ`. -/
theorem starL_iff_powL {P : List σ → Prop} {w : List σ} : starL P w ↔ ∃ k, powL P k w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, rfl⟩
    | step _ hp _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, _, rfl, hp, hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing w with
    | zero =>
      obtain rfl : w = [] := hk
      exact starL.nil
    | succ k ih =>
      obtain ⟨w1, w2, rfl, h1, h2⟩ := hk
      exact starL_append (starL_single h1) (ih h2)

/-- The powers of the empty language. -/
theorem powL_of_empty {P : List σ → Prop} (hP : ∀ w, ¬ P w) {k : Nat} {w : List σ} :
    powL P k w ↔ k = 0 ∧ w = [] := by
  cases k with
  | zero => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | succ k =>
    constructor
    · rintro ⟨w1, w2, -, h1, -⟩
      exact (hP w1 h1).elim
    · rintro ⟨h, -⟩
      exact absurd h (Nat.add_one_ne_zero k)

/-- Concatenation respects language equality. -/
theorem concatL_congr {P P' Q Q' : List σ → Prop} (hp : ∀ w, P w ↔ P' w)
    (hq : ∀ w, Q w ↔ Q' w) (w : List σ) :
    (∃ w1 w2, w = w1 ++ w2 ∧ P w1 ∧ Q w2) ↔ (∃ w1 w2, w = w1 ++ w2 ∧ P' w1 ∧ Q' w2) := by
  simp only [hp, hq]

/-! ## Repetition -/

/-- The upper-bound condition of `loopL` for `hi = none`. -/
theorem none_bound {k : Nat} : ∀ n, (none : Option Nat) = some n → k ≤ n :=
  fun _ h => nomatch h

theorem some_bound {k m : Nat} (h : k ≤ m) : ∀ n, some m = some n → k ≤ n := by
  intro _ hn; cases hn; exact h

theorem loopL_mono {P Q : List σ → Prop} (h : ∀ w, P w → Q w) {lo : Nat} {hi : Option Nat}
    {w : List σ} (hw : loopL P lo hi w) : loopL Q lo hi w :=
  let ⟨k, hl, hh, hk⟩ := hw
  ⟨k, hl, hh, powL_mono h hk⟩

theorem loopL_congr {P Q : List σ → Prop} (h : ∀ w, P w ↔ Q w) (lo : Nat) (hi : Option Nat)
    (w : List σ) : loopL P lo hi w ↔ loopL Q lo hi w :=
  ⟨loopL_mono fun v => (h v).mp, loopL_mono fun v => (h v).mpr⟩

/-- `R{la,ua} ⊆ R'{lb,ub}` when `R ⊆ R'` and `[la,ua] ⊆ [lb,ub]`. -/
theorem loopL_subset {P Q : List σ → Prop} (h : ∀ w, P w → Q w) {la ua lb ub : Nat}
    (hl : lb ≤ la) (hu : ua ≤ ub) {w : List σ} (hw : loopL P la (some ua) w) :
    loopL Q lb (some ub) w := by
  obtain ⟨k, hk1, hk2, hk⟩ := hw
  have := hk2 ua rfl
  exact ⟨k, by omega, fun n hn => by cases hn; omega, powL_mono h hk⟩

/-- `P{lo,hi}` is empty when `hi < lo`. -/
theorem loopL_of_lt {P : List σ → Prop} {lo n : Nat} (h : n < lo) {w : List σ} :
    ¬ loopL P lo (some n) w := by
  rintro ⟨k, hk1, hk2, -⟩
  have := hk2 n rfl
  omega

/-- `P{k,k} = Pᵏ`. -/
theorem loopL_exact {P : List σ → Prop} {k : Nat} {w : List σ} :
    loopL P k (some k) w ↔ powL P k w := by
  constructor
  · rintro ⟨j, hj1, hj2, hj⟩
    obtain rfl := Nat.le_antisymm (hj2 k rfl) hj1
    exact hj
  · intro h
    exact ⟨k, Nat.le_refl k, fun n hn => by cases hn; exact Nat.le_refl k, h⟩

theorem loopL_one_one {P : List σ → Prop} {w : List σ} : loopL P 1 (some 1) w ↔ P w :=
  loopL_exact.trans powL_one

theorem loopL_zero_zero {P : List σ → Prop} {w : List σ} : loopL P 0 (some 0) w ↔ w = [] :=
  loopL_exact

/-- `P{0,} = P*`. -/
theorem loopL_zero_none {P : List σ → Prop} {w : List σ} : loopL P 0 none w ↔ starL P w := by
  rw [starL_iff_powL]
  constructor
  · rintro ⟨k, -, -, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Nat.zero_le k, none_bound, hk⟩

/-- A repetition of the empty language: only `ε`, and only when `lo = 0`. -/
theorem loopL_of_empty {P : List σ → Prop} (hP : ∀ w, ¬ P w) {lo : Nat} {hi : Option Nat}
    {w : List σ} : loopL P lo hi w ↔ lo = 0 ∧ w = [] := by
  constructor
  · rintro ⟨k, hk, -, hp⟩
    obtain ⟨rfl, rfl⟩ := (powL_of_empty hP).mp hp
    exact ⟨Nat.le_zero.mp hk, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, Nat.le_refl 0, fun n _ => Nat.zero_le n, rfl⟩

/-- `Pᵏ` has a word when `P` has one. -/
theorem powL_of_mem {P : List σ → Prop} {v : List σ} (hv : P v) : ∀ k, ∃ w, powL P k w
  | 0 => ⟨[], rfl⟩
  | k + 1 =>
    let ⟨w, hw⟩ := powL_of_mem hv k
    ⟨v ++ w, v, w, rfl, hv, hw⟩

/-- For `1 ≤ lo ≤ hi`, `P{lo,hi}` is empty exactly when `P` is. -/
theorem loopL_empty_iff {P : List σ → Prop} {lo : Nat} {hi : Option Nat} (hlo : lo ≠ 0)
    (hb : ∀ n, hi = some n → lo ≤ n) : (∀ w, ¬ loopL P lo hi w) ↔ ∀ w, ¬ P w := by
  constructor
  · intro h v hv
    obtain ⟨w, hw⟩ := powL_of_mem hv lo
    exact h w ⟨lo, Nat.le_refl lo, hb, hw⟩
  · intro hP w hw
    exact hlo ((loopL_of_empty hP).mp hw).1

/-! ## Concatenation of repetitions -/

/-- The sum of two upper bounds, where `none` is infinite. -/
def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

theorem optAdd_comm (a b : Option Nat) : optAdd a b = optAdd b a := by
  cases a <;> cases b <;> simp [optAdd, Nat.add_comm]

/-- `P{l1,h1}·P{l2,h2} = P{l1+l2,h1+h2}` for consistent bounds. Without
`l1 ≤ h1` the left side is empty while the right side need not be. -/
theorem loopL_append {P : List σ → Prop} {l1 l2 : Nat} {h1 h2 : Option Nat}
    (hc1 : ∀ n, h1 = some n → l1 ≤ n) (hc2 : ∀ n, h2 = some n → l2 ≤ n) (w : List σ) :
    (∃ w1 w2, w = w1 ++ w2 ∧ loopL P l1 h1 w1 ∧ loopL P l2 h2 w2) ↔
      loopL P (l1 + l2) (optAdd h1 h2) w := by
  constructor
  · rintro ⟨w1, w2, rfl, ⟨k1, hl1, hh1, hp1⟩, ⟨k2, hl2, hh2, hp2⟩⟩
    refine ⟨k1 + k2, Nat.add_le_add hl1 hl2, fun n hn => ?_,
      (powL_add k1 k2 _).mpr ⟨w1, w2, rfl, hp1, hp2⟩⟩
    cases h1 with
    | none => cases hn
    | some n1 =>
      cases h2 with
      | none => cases hn
      | some n2 =>
        cases hn
        exact Nat.add_le_add (hh1 n1 rfl) (hh2 n2 rfl)
  · rintro ⟨k, hk, hkn, hp⟩
    obtain ⟨k1, k2, rfl, hl1, hh1, hl2, hh2⟩ : ∃ k1 k2, k = k1 + k2 ∧ l1 ≤ k1 ∧
        (∀ n, h1 = some n → k1 ≤ n) ∧ l2 ≤ k2 ∧ (∀ n, h2 = some n → k2 ≤ n) := by
      cases h1 with
      | none =>
        exact ⟨k - l2, l2, by omega, by omega, none_bound, Nat.le_refl _, hc2⟩
      | some n1 =>
        cases h2 with
        | none =>
          exact ⟨l1, k - l1, by omega, Nat.le_refl _, hc1, by omega, none_bound⟩
        | some n2 =>
          have hk' := hkn (n1 + n2) rfl
          have hn1 := hc1 n1 rfl
          by_cases hs : k - l2 ≤ n1
          · refine ⟨k - l2, l2, by omega, by omega, fun n h => ?_, Nat.le_refl _, hc2⟩
            cases h
            exact hs
          · refine ⟨n1, k - n1, by omega, hn1, fun n h => ?_, by omega, fun n h => ?_⟩
            · cases h
              exact Nat.le_refl _
            · cases h
              omega
    obtain ⟨w1, w2, rfl, hp1, hp2⟩ := (powL_add k1 k2 w).mp hp
    exact ⟨w1, w2, rfl, ⟨k1, hl1, hh1, hp1⟩, ⟨k2, hl2, hh2, hp2⟩⟩

/-- `loopL_append` with the factors swapped: repetitions of one language
commute. -/
theorem loopL_append_swap {P : List σ → Prop} {l1 l2 : Nat} {h1 h2 : Option Nat}
    (hc1 : ∀ n, h1 = some n → l1 ≤ n) (hc2 : ∀ n, h2 = some n → l2 ≤ n) (w : List σ) :
    (∃ w1 w2, w = w1 ++ w2 ∧ loopL P l2 h2 w1 ∧ loopL P l1 h1 w2) ↔
      loopL P (l1 + l2) (optAdd h1 h2) w := by
  rw [loopL_append hc2 hc1, Nat.add_comm l2 l1, optAdd_comm h2 h1]

/-- `(P{l,})ʲ⁺¹ = P{(j+1)·l,}`. -/
theorem powL_loopL_none {P : List σ → Prop} (l j : Nat) (w : List σ) :
    powL (loopL P l none) (j + 1) w ↔ loopL P ((j + 1) * l) none w := by
  induction j generalizing w with
  | zero =>
    rw [Nat.zero_add, Nat.one_mul]
    exact powL_one
  | succ j ih =>
    have e : (j + 1 + 1) * l = l + (j + 1) * l := by
      rw [Nat.add_one_mul (j + 1) l, Nat.add_comm ((j + 1) * l) l]
    rw [e]
    show (∃ w1 w2, w = w1 ++ w2 ∧ loopL P l none w1 ∧ powL (loopL P l none) (j + 1) w2) ↔ _
    exact (concatL_congr (fun _ => Iff.rfl) ih w).trans
      (loopL_append (h1 := none) (h2 := none) (none_bound) (none_bound) w)

/-! ## The rules of `mk_re_loop` -/

/-- `P·P* = P{1,}`. -/
theorem concat_starL_iff {P : List σ → Prop} {w : List σ} :
    (∃ w1 w2, w = w1 ++ w2 ∧ P w1 ∧ starL P w2) ↔ loopL P 1 none w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain ⟨k, hk⟩ := starL_iff_powL.mp h2
    exact ⟨k + 1, Nat.le_add_left 1 k, none_bound, w1, w2, rfl, h1, hk⟩
  · rintro ⟨k, hk, -, hp⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w1, w2, rfl, h1, h2⟩ := hp
    exact ⟨w1, w2, rfl, h1, starL_iff_powL.mpr ⟨j, h2⟩⟩

/-- `(P{1,}){lo,hi} = P{lo,}` (rule `(R+){lo,hi} = R{lo,}` of `mk_re_loop`)
for `lo ≤ hi`, unless `lo = 0` and `hi` is `0` or infinite. -/
theorem loopL_loopL_one_none {P : List σ → Prop} {lo : Nat} {hi : Option Nat}
    (hc : ∀ n, hi = some n → lo ≤ n) (h0 : lo = 0 → ∃ n, hi = some n ∧ 1 ≤ n) (w : List σ) :
    loopL (loopL P 1 none) lo hi w ↔ loopL P lo none w := by
  constructor
  · rintro ⟨k, hk, -, hp⟩
    cases k with
    | zero =>
      obtain rfl : w = [] := hp
      exact ⟨0, hk, none_bound, rfl⟩
    | succ j =>
      obtain ⟨m, hm, -, hpm⟩ := (powL_loopL_none 1 j w).mp hp
      rw [Nat.mul_one] at hm
      exact ⟨m, by omega, none_bound, hpm⟩
  · rintro ⟨m, hm, -, hpm⟩
    by_cases hl : lo = 0
    · obtain ⟨n, rfl, hn⟩ := h0 hl
      subst hl
      cases m with
      | zero => exact ⟨0, Nat.le_refl 0, fun _ _ => Nat.zero_le _, hpm⟩
      | succ m =>
        refine ⟨1, Nat.zero_le 1, fun n' h => ?_, ?_⟩
        · cases h
          exact hn
        · exact powL_one.mpr ⟨m + 1, Nat.le_add_left 1 m, none_bound, hpm⟩
    · obtain ⟨j, rfl⟩ : ∃ j, lo = j + 1 := ⟨lo - 1, by omega⟩
      refine ⟨j + 1, Nat.le_refl _, hc, (powL_loopL_none 1 j w).mpr ⟨m, ?_, none_bound, hpm⟩⟩
      rw [Nat.mul_one]
      exact hm

/-- `(P{l,}){lo,} = P{lo·l,}` for `lo ≥ 1`. For `lo = 0` the left side is
`(P{l,})*`, which contains `ε` and `P{l,}` but not `P` when `l ≥ 2`. -/
theorem loopL_loopL_none {P : List σ → Prop} {l lo : Nat} (hlo : 1 ≤ lo) (w : List σ) :
    loopL (loopL P l none) lo none w ↔ loopL P (lo * l) none w := by
  constructor
  · rintro ⟨k, hk, -, hp⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, hm, -, hpm⟩ := (powL_loopL_none l j w).mp hp
    exact ⟨m, Nat.le_trans (Nat.mul_le_mul_right l hk) hm, none_bound, hpm⟩
  · rintro ⟨m, hm, -, hpm⟩
    obtain ⟨j, rfl⟩ : ∃ j, lo = j + 1 := ⟨lo - 1, by omega⟩
    exact ⟨j + 1, Nat.le_refl _, none_bound,
      (powL_loopL_none l j w).mpr ⟨m, hm, none_bound, hpm⟩⟩

/-- `(P{l,l}){n,n} = P{n·l,n·l}`. -/
theorem loopL_loopL_exact {P : List σ → Prop} (l n : Nat) (w : List σ) :
    loopL (loopL P l (some l)) n (some n) w ↔ loopL P (n * l) (some (n * l)) w :=
  loopL_exact.trans <|
    (powL_congr (fun v => (loopL_exact : loopL P l (some l) v ↔ powL P l v)) n w).trans <|
      (powL_mul l n w).trans loopL_exact.symm

/-! ## Flattening nested loops -/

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

/-- `(P{a,b}){lo,h} = P{lo·a,h·b}` for `a ≤ b` when the intervals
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

/-! ## Regexes -/

/-- `r·r* = r{1,}`. -/
theorem L_concat_star_self (r : RE α) (w : List σ) :
    L (.concat r (.star r)) w ↔ loopL (L r) 1 none w :=
  concat_starL_iff

end Z3SeqProofs
