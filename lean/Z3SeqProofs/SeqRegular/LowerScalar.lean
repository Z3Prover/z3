import Z3SeqProofs.SeqRegular.LowerDecimal

/-
`regular_compiler::lower_scalar`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) is the step of
`regular_compiler::normalize` in its scalar mode. On a comparison `x ⋈ y` of
integers it calls `regular_compiler::scalar_comparison` on `x - y ⋈ 0`.
Before that, it rewrites `¬(x = -1)` for `x = str.to_int s` to `x ≥ 0`: a
failed conversion is exactly `-1`. `scalar_comparison` first asks
`regular_compiler::range_comparison` whether the range of `x - y` decides
the comparison. The ranges come from `regular_compiler::range`:
`str.to_int s` is in `[-1, 10ⁿ - 1]` and `str.len s` in `[0, n]` for a bound
`n` on the length of `s` from `regular_compiler::bounded_length`, and the
range of an `ite` joins the ranges of its branches. Else, when the sum
`x - y` is `±t + k` for an `ite` term `t`, the comparison is `t ⋈' b` for
the bound `b = ∓k`, where `⋈'` is `⋈`, reversed for `-t`
(`regular_compiler::reverse_comparison`), and it goes on into the two
branches (the lambda `branch` of `scalar_comparison`). When the condition of
the `ite` compares its two branches, the `ite` is their minimum or their
maximum, and the comparison folds into the conjunction or the disjunction of
the comparisons of the branches (`boolean(minimum == lower, args)`). This
file proves that the formula that `lower_scalar` builds has the value of the
formula that it replaces (`lowerScalar_sound`).

* `SOps` is what `bounded_length` and `range` ask of the terms besides
  `NOps` and `DOps`. `SOps.Sound` says that it agrees with the values of the
  terms, where `vlen` is the length of the value of a sequence.
* `SOps.boundedLength` is `bounded_length`, with `SOps.blStep` for one call.
  `BoundSound` says that its answers are right: an answer below `UINT_MAX`
  bounds the length of the sequence (`boundedLength_sound`).
  `BoundSound.insert` says that the memo `regular_compiler::length_bounds`
  keeps them so.
* `ScalarRange` is `regular_compiler::scalar_range`, and `ScalarRange.Has`
  says that a value is in a range. `rangeL` is `range` on a sum (the
  overload `range(linear const&)`), and `SOps.rangeGo` is `range` on a term
  (the overload `range(expr*)`), with `SOps.rangeStep` for one call.
  `NOps.RangeSound` says that the ranges of the integer terms hold their
  values (`rangeGo_sound`), and `NOps.RangeSound.insert` that the memo
  `regular_compiler::scalar_ranges` keeps them so.
* `ScalarRange.rangeCmp` is `range_comparison`. When it answers, the answer
  is the truth of the comparison (`rangeCmp_sound`).
* `SOps.scalarCall` is one call of `scalar_comparison`, with `rec` for its
  recursive calls, `DOps.scalarBranch` for `branch` and `SOps.scalarFold`
  for the fold. `SOps.scalarComparison` is the recursion. Its answers are
  right in the sense of `NOps.CmpSound` (`scalarComparison_sound`).
* `DOps.stoiNeg?` is the rewrite of `¬(str.to_int s = -1)`
  (`stoiNeg_sound`). `SOps.lowerScalar` is `lower_scalar`, and
  `SOps.scalarStep` is the step of `normalize`. It is a right step
  (`scalarStep_sound`), so that `CacheSound.insert` keeps the cache
  `regular_compiler::scalar_normalized` right.

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`, among them the loop of `range`
  that ticks while it computes `10ⁿ`.
* `affine`, `range` and `bounded_length` are the oracles `aff`, `rg` and
  `bl` whose answers are right (`AffSound`, `NOps.RangeSound` and
  `BoundSound`), as `affine` is in `LowerDecimal.lean`. `rangeGo_sound`,
  `boundedLength_sound` and the `insert` theorems show that the functions and
  their memos `linears`, `scalar_ranges` and `length_bounds` give such
  answers. The memos are only added to, and a term is not a subterm of
  itself, so that the answers of the recursive calls of a call are in the
  memo when the call adds its own. The C++ checks the depth before it asks
  the memo (in `bounded_length` and in `range(expr*)`). This only decides
  whether a call throws.
* `range` with a `context` (in `regular_compiler::arithmetic_conflict`),
  which the contextual rewrites use. `Conflict.lean` models it
  (`SOps.rangeCtx`).
* `seq_util::str::max_length` (`src/ast/seq_decl_plugin.cpp`), called as
  `u.str.max_length`, is trusted (`SOps.Sound.maxLen_le`). On
  `str.++ (str.substr s i n) u`, its lambda `get_length` writes `i` into the
  variable `s2` that holds `u`, and the loop then goes on with `i`. This only
  gives `UINT_MAX`, and `bounded_length` does not reach it: it calls
  `max_length` only on the terms that are not `str.substr`, `str.++` or `ite`
  (its last `else`).
* The model has values only for strings, and so the lengths of the other
  sequences are trusted (`SOps.Sound.extract_len` and `concat_len`).
* The constants and the bounds are rationals in the C++, and integers in the
  model, as in `LowerDecimal.lean`.
* `&&` does not ask its right side when its left side is false. Within
  `minimum` and `maximum` of `scalar_comparison` this only decides whether
  `regular_compiler::same` throws (`shortAnd`).
* `a.is_lt` and the like, in the test of `scalar_comparison` for an order
  condition, also read comparisons of reals in the condition of the `ite`.
  The model folds only on the conditions that
  `regular_compiler::comparison_operator` reads, the comparisons of
  integers, and keeps the `ite` on the others. `same` holds between an
  integer branch and a real side only when both are constants, as in
  `ite(2.0 < 3.0, 2, 3)`, where the fold is right as well.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

open Z3SeqProofs.Str

/-! ## Comparisons -/

namespace CmpKind

/-- `op == le || op == lt || op == ge || op == gt` (in the test of
`regular_compiler::scalar_comparison` for an order condition): the
comparisons that are orders. -/
def isOrder : CmpKind → Bool
  | .eq => false
  | .ne => false
  | .le => true
  | .ge => true
  | .lt => true
  | .gt => true

/-- `ascending` in `regular_compiler::scalar_comparison`: `a.is_lt` and
`a.is_le`. -/
def ascending : CmpKind → Bool
  | .eq => false
  | .ne => false
  | .le => true
  | .ge => false
  | .lt => true
  | .gt => false

/-- `lower` in `regular_compiler::scalar_comparison`: `op == ge || op == gt`. -/
def lower : CmpKind → Bool
  | .eq => false
  | .ne => false
  | .le => false
  | .ge => true
  | .lt => false
  | .gt => true

/-- The test of `coefficient` and the `bound` in
`regular_compiler::scalar_comparison`: for a coefficient `c` that is `1` or
`-1`, `c·v + k ⋈ 0` holds exactly when `v ⋈' -k·c` does, for the comparison
`⋈'` after `c`. -/
theorem holds_unit {c : Int} (hc : c = 1 ∨ c = -1) (op : CmpKind) (v k : Int) :
    op.holds (c * v + k) 0 ↔ (op.orient c).holds v (-k * c) := by
  rcases hc with rfl | rfl
  · have ho : op.orient 1 = op := ite_eq_right (by omega)
    rw [ho]
    cases op <;> simp only [holds] <;> omega
  · have ho : op.orient (-1) = op.reverse := ite_eq_left (by omega)
    rw [ho]
    cases op <;> simp only [holds, reverse] <;> omega

/-- `ascending`, `minimum` and `maximum` in
`regular_compiler::scalar_comparison`: an `ite` whose condition `c` is the
order `L ⋈ R`, and whose branches `Y` and `N` are the two sides of the
order, is the minimum or the maximum of `Y` and `N`. `T` is the value of the
`ite`. -/
theorem fold_bounds {cop : CmpKind} (hop : cop.isOrder = true) {c : Prop} {L R T Y N : Int}
    (hc : c ↔ cop.holds L R) (hy : c → T = Y) (hn : ¬ c → T = N) :
    ((if cop.ascending then L else R) = Y → (if cop.ascending then R else L) = N →
        T = min Y N) ∧
      ((if cop.ascending then R else L) = Y → (if cop.ascending then L else R) = N →
        T = max Y N) := by
  by_cases h : c
  · have hT := hy h
    have hh := hc.mp h
    cases cop <;> simp only [isOrder, Bool.false_eq_true] at hop <;>
      simp only [ascending, holds, ite_true, ite_false, Bool.false_eq_true]
        at hh ⊢ <;>
      exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩
  · have hT := hn h
    have hh : ¬ cop.holds L R := fun h' => h (hc.mpr h')
    cases cop <;> simp only [isOrder, Bool.false_eq_true] at hop <;>
      simp only [ascending, holds, ite_true, ite_false, Bool.false_eq_true]
        at hh ⊢ <;>
      exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩

/-- The branch `if (minimum || maximum)` of
`regular_compiler::scalar_comparison`: when `T` is the minimum (`mn`) or
else the maximum of `Y` and `N`, `T ⋈ b` is the conjunction or the
disjunction of `Y ⋈ b` and `N ⋈ b`: the conjunction (`boolean(true, …)`)
exactly when `minimum == lower`. -/
theorem holds_fold {op : CmpKind} (hop : op.isOrder = true) {mn : Bool} {T Y N b : Int}
    (hT : T = if mn = true then min Y N else max Y N) :
    (if decide (mn = op.lower) = true then op.holds Y b ∧ op.holds N b
      else op.holds Y b ∨ op.holds N b) ↔ op.holds T b := by
  subst hT
  cases op <;> cases mn <;> simp [isOrder, lower, holds] at hop ⊢ <;> omega

end CmpKind

/-! ## Ranges -/

/-- `regular_compiler::scalar_range`: a lower and an upper bound, each of
which may be missing. -/
structure ScalarRange where
  lo : Option Int
  hi : Option Int

/-- The value `x` is in the range `r`. -/
structure ScalarRange.Has (r : ScalarRange) (x : Int) : Prop where
  lo : ∀ a, r.lo = some a → a ≤ x
  hi : ∀ b, r.hi = some b → x ≤ b

namespace ScalarRange

/-- `result{value.constant, value.constant}` in `range(linear const&)`. -/
theorem has_const (k : Int) : (⟨some k, some k⟩ : ScalarRange).Has k :=
  ⟨fun _ h => by cases h; omega, fun _ h => by cases h; omega⟩

/-- `scalar_range result;` in `range(expr*)`: no bounds. -/
theorem has_top (x : Int) : (⟨none, none⟩ : ScalarRange).Has x :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- One step of the loop of `range(value)`: `acc + c·r`, with the bounds of
`r` swapped when `c` is negative. -/
def addTerm (acc r : ScalarRange) (c : Int) : ScalarRange :=
  if c < 0 then
    ⟨acc.lo.bind fun a => r.hi.map fun b => a + c * b,
      acc.hi.bind fun a => r.lo.map fun b => a + c * b⟩
  else
    ⟨acc.lo.bind fun a => r.lo.map fun b => a + c * b,
      acc.hi.bind fun a => r.hi.map fun b => a + c * b⟩

theorem addTerm_has {acc r : ScalarRange} {a x : Int} (c : Int) (ha : acc.Has a)
    (hx : r.Has x) : (acc.addTerm r c).Has (a + c * x) := by
  unfold addTerm
  split
  · rename_i hc
    constructor
    · intro m hm
      obtain ⟨a', ha', hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hm
      have h1 := ha.lo a' ha'
      have h2 : c * b' ≤ c * x := Int.mul_le_mul_of_nonpos_left (by omega) (hx.hi b' hb')
      omega
    · intro m hm
      obtain ⟨a', ha', hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hm
      have h1 := ha.hi a' ha'
      have h2 : c * x ≤ c * b' := Int.mul_le_mul_of_nonpos_left (by omega) (hx.lo b' hb')
      omega
  · rename_i hc
    constructor
    · intro m hm
      obtain ⟨a', ha', hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hm
      have h1 := ha.lo a' ha'
      have h2 : c * b' ≤ c * x := Int.mul_le_mul_of_nonneg_left (hx.lo b' hb') (by omega)
      omega
    · intro m hm
      obtain ⟨a', ha', hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hm
      have h1 := ha.hi a' ha'
      have h2 : c * x ≤ c * b' := Int.mul_le_mul_of_nonneg_left (hx.hi b' hb') (by omega)
      omega

/-- The range of an `ite` from the ranges of its branches, in `range(expr*)`. -/
def join (y n : ScalarRange) : ScalarRange :=
  ⟨y.lo.bind fun a => n.lo.map (min a), y.hi.bind fun a => n.hi.map (max a)⟩

theorem join_has {y n : ScalarRange} {x : Int} (h : y.Has x ∨ n.Has x) : (join y n).Has x := by
  constructor
  · intro m hm
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hm
    rcases h with h | h
    · have := h.lo a ha
      omega
    · have := h.lo b hb
      omega
  · intro m hm
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hm
    rcases h with h | h
    · have := h.hi a ha
      omega
    · have := h.hi b hb
      omega

/-- `nonnegative` in `regular_compiler::range_comparison`. -/
def nonnegative (r : ScalarRange) : Bool :=
  match r.lo with
  | some a => decide (0 ≤ a)
  | none => false

/-- `positive` in `regular_compiler::range_comparison`. -/
def positive (r : ScalarRange) : Bool :=
  match r.lo with
  | some a => decide (0 < a)
  | none => false

/-- `nonpositive` in `regular_compiler::range_comparison`. -/
def nonpositive (r : ScalarRange) : Bool :=
  match r.hi with
  | some b => decide (b ≤ 0)
  | none => false

/-- `negative` in `regular_compiler::range_comparison`. -/
def negative (r : ScalarRange) : Bool :=
  match r.hi with
  | some b => decide (b < 0)
  | none => false

theorem nonnegative_spec {r : ScalarRange} {x : Int} (hr : r.Has x)
    (h : r.nonnegative = true) : 0 ≤ x := by
  unfold nonnegative at h
  split at h
  · rename_i a ha
    have := hr.lo a ha
    have := of_decide_eq_true h
    omega
  · cases h

theorem positive_spec {r : ScalarRange} {x : Int} (hr : r.Has x)
    (h : r.positive = true) : 0 < x := by
  unfold positive at h
  split at h
  · rename_i a ha
    have := hr.lo a ha
    have := of_decide_eq_true h
    omega
  · cases h

theorem nonpositive_spec {r : ScalarRange} {x : Int} (hr : r.Has x)
    (h : r.nonpositive = true) : x ≤ 0 := by
  unfold nonpositive at h
  split at h
  · rename_i b hb
    have := hr.hi b hb
    have := of_decide_eq_true h
    omega
  · cases h

theorem negative_spec {r : ScalarRange} {x : Int} (hr : r.Has x)
    (h : r.negative = true) : x < 0 := by
  unfold negative at h
  split at h
  · rename_i b hb
    have := hr.hi b hb
    have := of_decide_eq_true h
    omega
  · cases h

/-- `range_comparison(op, r)` (`regular_compiler::range_comparison`): the
truth of `x ⋈ 0` for the values `x` in `r` when the bounds of `r` decide it,
and `none` (`nullptr`) else. -/
def rangeCmp (op : CmpKind) (r : ScalarRange) : Option Bool :=
  match op with
  | .eq =>
    if r.positive || r.negative then some false
    else if r.nonnegative && r.nonpositive then some true else none
  | .ne =>
    if r.positive || r.negative then some true
    else if r.nonnegative && r.nonpositive then some false else none
  | .le => if r.nonpositive || r.positive then some r.nonpositive else none
  | .lt => if r.negative || r.nonnegative then some r.negative else none
  | .ge => if r.nonnegative || r.negative then some r.nonnegative else none
  | .gt => if r.positive || r.nonpositive then some r.positive else none

/-- The answer of `range_comparison` is the truth of `x ⋈ 0` for each value
`x` in the range. -/
theorem rangeCmp_sound {op : CmpKind} {r : ScalarRange} {b : Bool} {x : Int}
    (h : rangeCmp op r = some b) (hr : r.Has x) : b = true ↔ op.holds x 0 := by
  have h1 : r.nonnegative = true → 0 ≤ x := nonnegative_spec hr
  have h2 : r.positive = true → 0 < x := positive_spec hr
  have h3 : r.nonpositive = true → x ≤ 0 := nonpositive_spec hr
  have h4 : r.negative = true → x < 0 := negative_spec hr
  unfold rangeCmp at h
  revert h h1 h2 h3 h4
  generalize r.nonnegative = a1
  generalize r.positive = a2
  generalize r.nonpositive = a3
  generalize r.negative = a4
  intro h h1 h2 h3 h4
  cases op <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    simp_all [CmpKind.holds] <;> omega

end ScalarRange

namespace Digits

variable {σ : Type} {Dg : Digits σ}

theorem toInt_nil : Dg.toInt [] = -1 := rfl

/-- A word of `n` letters writes a number below `10ⁿ`. -/
theorem toInt_lt_pow (w : List σ) : Dg.toInt w < ((10 ^ w.length : Nat) : Int) := by
  by_cases h : 0 ≤ Dg.toInt w
  · obtain ⟨ds, hd, -, rfl, he⟩ := toInt_spec h
    rw [he, List.length_map]
    have := decVal_lt hd
    omega
  · have : 0 < 10 ^ w.length := Nat.pow_pos (by decide)
    omega

end Digits

/-- `4096`, the greatest bound on a length for which `range` bounds
`str.to_int` from above (its test `size <= 4096`), is below `UINT_MAX`. -/
theorem lt_uintMax : 4096 < uintMax := by decide

/-- The `is_stoi` branch of `range(expr*)`: the range of `str.to_int s` for a
bound `size` on the length of `s`. -/
def stoiRange (size : Nat) : ScalarRange :=
  ⟨some (-1),
    if size ≤ 4096 then some (if size = 0 then -1 else ((10 ^ size : Nat) : Int) - 1) else none⟩

theorem stoiRange_has {σ : Type} {Dg : Digits σ} {size : Nat} {w : List σ}
    (hw : size ≤ 4096 → w.length ≤ size) : (stoiRange size).Has (Dg.toInt w) := by
  constructor
  · intro a h
    cases h
    exact Digits.neg_one_le_toInt w
  · intro b h
    unfold stoiRange at h
    dsimp only at h
    split at h
    · rename_i hs
      cases h
      have hl := hw hs
      split
      · have : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst this
        have := Digits.toInt_nil (Dg := Dg)
        omega
      · have h1 := Digits.toInt_lt_pow (Dg := Dg) w
        have h2 := Nat.pow_le_pow_right (show 10 > 0 by decide) hl
        omega
    · cases h

/-- The `is_length` branch of `range(expr*)`: the range of `str.len s` for a
bound `size` on the length of `s`. -/
def lenRange (size : Nat) : ScalarRange :=
  ⟨some 0, if size = uintMax then none else some size⟩

theorem lenRange_has {size n : Nat} (hs : size ≤ uintMax) (hn : size < uintMax → n ≤ size) :
    (lenRange size).Has (n : Int) := by
  constructor
  · intro a h
    cases h
    omega
  · intro b h
    unfold lenRange at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      have := hn (by omega)
      omega

/-! ## `bounded_length` -/

/-- `add_truncate` (`src/util/util.cpp`): the sum, cut at `UINT_MAX`. -/
def addTrunc (a b : Nat) : Nat := min (a + b) uintMax

namespace AffineForm

variable {E : Type}

/-- The bound on the length of `str.substr s i n` from the count `n`, in the
`is_extract` branch of `regular_compiler::bounded_length`, when `affine(n)` is
the sum `l`: its constant when it has no terms, cut to `0` from below and to
`UINT_MAX` from above, and `UINT_MAX` else. -/
def lenCap (l : AffineForm E) : Nat :=
  if l.terms.isEmpty then min l.const.toNat uintMax else uintMax

theorem lenCap_le (l : AffineForm E) : l.lenCap ≤ uintMax := by
  unfold lenCap
  split <;> omega

theorem lenCap_spec {l : AffineForm E} (h : l.lenCap < uintMax) (v : E → Int) :
    l.value v ≤ l.lenCap := by
  unfold lenCap at h ⊢
  by_cases ht : l.terms.isEmpty
  · rw [ite_eq_left ht] at h
    rw [ite_eq_left ht]
    simp only [AffineForm.value, List.isEmpty_iff.mp ht, List.map_nil, List.sum_nil]
    omega
  · rw [ite_eq_right ht] at h
    omega

end AffineForm

/-- A string `str.substr s b n` is no longer than `s` and than `n`. -/
theorem extract_len_str {E R σ Ω : Type} [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
    {val : E → Val σ Ω} (hO : O.Sound A val) {e s b n : E} (hv : O.view e = .extract s b n)
    (hs : O.isStr s = true) :
    (val e).word.length ≤ (val s).word.length ∧ (val e).word.length ≤ (val n).num.toNat := by
  rw [hO.extract_val hv hs, substr]
  split
  · rw [List.length_take, List.length_drop]
    omega
  · simp

/-- A string `str.++ x₁ … xₙ` has the sum of the lengths of the `xᵢ`. -/
theorem concat_len_str {E R σ Ω : Type} [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
    {val : E → Val σ Ω} (hO : O.Sound A val) {e : E} {xs : List E} (hv : O.view e = .concat xs)
    (he : O.isStr e = true) :
    (val e).word.length = (xs.map fun x => (val x).word.length).sum := by
  rw [hO.concat_val hv he, List.length_flatten, List.map_map]
  rfl

/-- What `bounded_length` and `range` ask of the terms besides `NOps` and
`DOps`. -/
structure SOps (E : Type) where
  /-- `u.str.is_length`, in `range(expr*)`: the sequence `s` of `str.len s`. -/
  len? : E → Option E
  /-- `u.str.max_length`, in `bounded_length`: a bound on the length of a
  sequence, with `UINT_MAX` for no bound. -/
  maxLen : E → Nat
  /-- `m.mk_ite`, in `scalar_comparison`. -/
  mkIte : E → E → E → E

/-- The oracles and the builders of `S` agree with the values `val` of the
terms. `vlen` is the length of the value of a sequence: the length of the word
of a string. The model has no values for the sequences of the other sorts, and
so the lengths of their `str.substr` and `str.++` are trusted (`extract_len`
and `concat_len`). -/
structure SOps.Sound {E R σ Ω : Type} (S : SOps E) (O : NOps E R σ) (val : E → Val σ Ω)
    (vlen : Val σ Ω → Nat) : Prop where
  vlen_str : ∀ w, vlen (.str w) = w.length
  len_val : ∀ {t s}, S.len? t = some s → (val t).num = vlen (val s)
  extract_len : ∀ {e s b n}, O.view e = .extract s b n → O.isStr e = false →
    vlen (val e) ≤ vlen (val s) ∧ vlen (val e) ≤ (val n).num.toNat
  concat_len : ∀ {e xs}, O.view e = .concat xs → O.isStr e = false →
    vlen (val e) = (xs.map fun x => vlen (val x)).sum
  maxLen_le : ∀ e, S.maxLen e ≤ uintMax ∧ (S.maxLen e < uintMax → vlen (val e) ≤ S.maxLen e)
  mkIte_val : ∀ {c y n}, val c = .prop (val c).holds →
    ((val c).holds → val (S.mkIte c y n) = val y) ∧
      (¬ (val c).holds → val (S.mkIte c y n) = val n)

namespace SOps.Sound

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- The length of a string is the length of its word. -/
theorem vlen_of_str (hS : S.Sound O val vlen) (hO : O.Sound A val) {e : E}
    (he : O.isStr e = true) : vlen (val e) = (val e).word.length :=
  (congrArg vlen (hO.str_val he)).trans (hS.vlen_str _)

/-- `str.substr s b n` is no longer than `s` and than `n`. -/
theorem extract_le (hS : S.Sound O val vlen) (hO : O.Sound A val) {e s b n : E}
    (hv : O.view e = .extract s b n) :
    vlen (val e) ≤ vlen (val s) ∧ vlen (val e) ≤ (val n).num.toNat := by
  cases he : O.isStr e
  · exact hS.extract_len hv he
  · have hs : O.isStr s = true := (hO.extract_sort hv).2.2.symm.trans he
    rw [hS.vlen_of_str hO he, hS.vlen_of_str hO hs]
    exact extract_len_str hO hv hs

/-- `str.++ x₁ … xₙ` has the sum of the lengths of the `xᵢ`. -/
theorem concat_eq (hS : S.Sound O val vlen) (hO : O.Sound A val) {e : E} {xs : List E}
    (hv : O.view e = .concat xs) : vlen (val e) = (xs.map fun x => vlen (val x)).sum := by
  cases he : O.isStr e
  · exact hS.concat_len hv he
  · rw [hS.vlen_of_str hO he, concat_len_str hO hv he]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact (hS.vlen_of_str hO ((hO.concat_sort hv x hx).trans he)).symm

end SOps.Sound

/-- The answers of `bl` are right: an answer `b` is at most `UINT_MAX`, and
when it is below `UINT_MAX` it bounds the length of the sequence. -/
def BoundSound {E σ Ω : Type} (val : E → Val σ Ω) (vlen : Val σ Ω → Nat) (bl : E → Option Nat) :
    Prop :=
  ∀ {e b}, bl e = some b → b ≤ uintMax ∧ (b < uintMax → vlen (val e) ≤ b)

/-- The loop of `bounded_length` over the arguments of `str.++`, from the sum
`acc` so far, with `rec` for the recursive calls. -/
def blSum {E : Type} (rec : E → Option Nat) : Nat → List E → Option Nat
  | acc, [] => some acc
  | acc, x :: xs => (rec x).bind fun b => blSum rec (addTrunc acc b) xs

theorem blSum_sound {E σ Ω : Type} {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}
    {rec : E → Option Nat} (hrec : BoundSound val vlen rec) :
    ∀ {acc : Nat} {xs : List E} {b s : Nat}, blSum rec acc xs = some b → acc ≤ uintMax →
      (acc < uintMax → s ≤ acc) →
        b ≤ uintMax ∧ (b < uintMax → s + (xs.map fun x => vlen (val x)).sum ≤ b)
  | acc, [], b, s, h, hacc, hs => by
    cases h
    refine ⟨hacc, fun hb => ?_⟩
    have := hs hb
    simp only [List.map_nil, List.sum_nil]
    omega
  | acc, x :: xs, b, s, h, hacc, hs => by
    obtain ⟨bx, hbx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hbx1, hbx2⟩ := hrec hbx
    have ht : addTrunc acc bx ≤ uintMax := Nat.min_le_right _ _
    obtain ⟨hb1, hb2⟩ := blSum_sound hrec (s := s + vlen (val x)) h ht (fun hlt => by
      unfold addTrunc at hlt ⊢
      have h1 := hs (by omega)
      have h2 := hbx2 (by omega)
      omega)
    refine ⟨hb1, fun hb => ?_⟩
    have := hb2 hb
    simp only [List.map_cons, List.sum_cons]
    omega

namespace SOps

section BoundedLength

variable {E R σ : Type} (S : SOps E) (O : NOps E R σ)

/-- One call of `regular_compiler::bounded_length` that the memo
`regular_compiler::length_bounds` does not answer, with `rec` for its
recursive calls: `none` for a throw. -/
def blStep (aff : E → Option (AffineForm E)) (rec : E → Option Nat) (e : E) : Option Nat :=
  match O.view e with
  | .extract s _ n =>
    (aff n).bind fun l => if l.lenCap = 0 then some 0 else (rec s).map (min l.lenCap)
  | .concat xs => blSum rec 0 xs
  | .ite _ y n => (rec y).bind fun a => (rec n).map (max a)
  | _ => some (S.maxLen e)

/-- `bounded_length`, with the depth counted down in `fuel`, which is
`257 - depth` (its test `depth > 256`). -/
def boundedLength (aff : E → Option (AffineForm E)) : Nat → E → Option Nat
  | 0, _ => none
  | fuel + 1, e => S.blStep O aff (boundedLength aff fuel) e

end BoundedLength

section BoundProofs

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- One call of `bounded_length` over right recursive calls is right. -/
theorem blStep_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {rec : E → Option Nat}
    (hrec : BoundSound val vlen rec) : BoundSound val vlen (S.blStep O aff rec) := by
  intro e b h
  unfold blStep at h
  split at h
  · rename_i s _ n hv
    have hni := (hO.extract_sort hv).2.1
    obtain ⟨hle1, hle2⟩ := hS.extract_le hO hv
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    have hnv := (haff hl hni).2
    have hspec : l.lenCap < uintMax → (val n).num ≤ l.lenCap := by
      intro hlt
      rw [hnv]
      exact AffineForm.lenCap_spec hlt _
    have hcap := AffineForm.lenCap_le l
    split at h
    · rename_i h0
      cases h
      have := hspec (by have := lt_uintMax; omega)
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hb1, hb2⟩ := hrec hbs
      refine ⟨by omega, fun hlt => ?_⟩
      by_cases hc : l.lenCap < uintMax
      · have h1 := hspec hc
        by_cases hd : bs < uintMax
        · have h2 := hb2 hd
          omega
        · omega
      · have h2 := hb2 (by omega)
        omega
  · rename_i xs hv
    obtain ⟨h1, h2⟩ := blSum_sound hrec (s := 0) h (Nat.zero_le _) (fun _ => Nat.le_refl _)
    rw [hS.concat_eq hO hv]
    exact ⟨h1, fun hb => by have := h2 hb; omega⟩
  · rename_i c y n hv
    obtain ⟨-, hcy, hcn⟩ := hO.ite_val hv
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hy1, hy2⟩ := hrec ha
    obtain ⟨hn1, hn2⟩ := hrec ha'
    refine ⟨by omega, fun hlt => ?_⟩
    by_cases hp : (val c).holds
    · rw [hcy hp]
      have := hy2 (by omega)
      omega
    · rw [hcn hp]
      have := hn2 (by omega)
      omega
  · cases h
    exact hS.maxLen_le e

/-- `bounded_length` is right at each depth. -/
theorem boundedLength_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) :
    ∀ fuel, BoundSound val vlen (S.boundedLength O aff fuel)
  | 0 => fun h => by simp [boundedLength] at h
  | fuel + 1 => blStep_sound hS hO haff (boundedLength_sound hS hO haff fuel)

end BoundProofs

end SOps

namespace BoundSound

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- `length_bounds.emplace(e, result)`, in `bounded_length`, keeps the memo
right, as `AffSound.insert` does for `linears`. -/
theorem insert [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {memo : E → Option Nat}
    (hmemo : BoundSound val vlen memo) {e : E} {b : Nat} (h : S.blStep O aff memo e = some b) :
    BoundSound val vlen fun x => if x = e then some b else memo x := by
  intro x b' hx
  dsimp only at hx
  split at hx
  · rename_i hxe
    subst hxe
    cases hx
    exact SOps.blStep_sound hS hO haff hmemo h
  · exact hmemo hx

end BoundSound

/-! ## `range` -/

namespace NOps

variable {E R σ Ω : Type} (O : NOps E R σ)

/-- The answers of `rg` are right: the range of an integer term holds its
value. -/
def RangeSound (val : E → Val σ Ω) (rg : E → Option ScalarRange) : Prop :=
  ∀ {e r}, rg e = some r → O.isInt e = true → r.Has (val e).num

end NOps

/-- The loop of `range(value)` over the terms `ts` of a sum, from the range
`acc` of the part of the sum so far, with `rg` for the ranges of the terms
(the call `range(term, depth, context)`): `none` for a throw. -/
def rangeTerms {E : Type} (rg : E → Option ScalarRange) :
    ScalarRange → List (E × Int) → Option ScalarRange
  | acc, [] => some acc
  | acc, p :: ps => (rg p.1).bind fun r => rangeTerms rg (acc.addTerm r p.2) ps

/-- `range(value)` (the overload `range(linear const&)`): the range of the
sum `l`. -/
def rangeL {E : Type} (rg : E → Option ScalarRange) (l : AffineForm E) : Option ScalarRange :=
  rangeTerms rg ⟨some l.const, some l.const⟩ l.terms

theorem rangeTerms_sound {E R σ Ω : Type} {O : NOps E R σ} {val : E → Val σ Ω}
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg) :
    ∀ {acc : ScalarRange} {ts : List (E × Int)} {r : ScalarRange} {a : Int},
      rangeTerms rg acc ts = some r → acc.Has a → (∀ p ∈ ts, O.isInt p.1 = true) →
        r.Has (a + AffineForm.sumT (fun x => (val x).num) ts)
  | acc, [], r, a, h, ha, _ => by
    cases h
    rw [AffineForm.sumT_nil, Int.add_zero]
    exact ha
  | acc, p :: ps, r, a, h, ha, hts => by
    obtain ⟨rp, hrp, h⟩ := Option.bind_eq_some_iff.mp h
    have hpi := hts p List.mem_cons_self
    have := rangeTerms_sound hrg h (ScalarRange.addTerm_has p.2 ha (hrg hrp hpi))
      (fun q hq => hts q (List.mem_cons_of_mem p hq))
    rw [AffineForm.sumT_cons]
    rwa [Int.add_assoc] at this

/-- The range of a sum of integer terms holds its value. -/
theorem rangeL_sound {E R σ Ω : Type} {O : NOps E R σ} {val : E → Val σ Ω}
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg) {l : AffineForm E}
    {r : ScalarRange} (h : rangeL rg l = some r) (hl : ∀ p ∈ l.terms, O.isInt p.1 = true) :
    r.Has (l.value fun x => (val x).num) := by
  have := rangeTerms_sound hrg h (ScalarRange.has_const l.const) hl
  rwa [AffineForm.value_eq_sumT, Int.add_comm]

namespace SOps

section Range

variable {E R σ : Type} (S : SOps E) (O : NOps E R σ) (D : DOps E R σ)

/-- One call of `range(e)` (the overload `range(expr*)`) that the memo
`regular_compiler::scalar_ranges` does not answer, with `bl` for
`bounded_length` (in the `is_stoi` and `is_length` branches) and `rec` for
the recursive calls (in the `m.is_ite` branch): `none` for a throw. -/
def rangeStep (aff : E → Option (AffineForm E)) (bl : E → Option Nat)
    (rec : E → Option ScalarRange) (e : E) : Option ScalarRange :=
  match D.stoi? e with
  | some s => (bl s).map stoiRange
  | none =>
    match S.len? e with
    | some s => (bl s).map lenRange
    | none =>
      match O.view e with
      | .ite _ y n =>
        (aff y).bind fun ly => (rangeL rec ly).bind fun ry =>
          (aff n).bind fun ln => (rangeL rec ln).map (ScalarRange.join ry)
      | _ => some ⟨none, none⟩

/-- `range(e)`, with the depth counted down in `fuel`, which is
`257 - depth` (its test `depth > 256`). -/
def rangeGo (aff : E → Option (AffineForm E)) (bl : E → Option Nat) :
    Nat → E → Option ScalarRange
  | 0, _ => none
  | fuel + 1, e => S.rangeStep O D aff bl (rangeGo aff bl fuel) e

end Range

section RangeProofs

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {D : DOps E R σ}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- One call of `range(e)` over right recursive calls is right. -/
theorem rangeStep_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {bl : E → Option Nat} (hbl : BoundSound val vlen bl) {rec : E → Option ScalarRange}
    (hrec : O.RangeSound val rec) : O.RangeSound val (S.rangeStep O D aff bl rec) := by
  intro e r h he
  unfold rangeStep at h
  split at h
  · rename_i s hs
    obtain ⟨hss, hv⟩ := hD.stoi_val hs
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, h2⟩ := hbl hb
    rw [hv]
    apply stoiRange_has
    intro h4096
    have := h2 (by have := lt_uintMax; omega)
    rwa [hS.vlen_of_str hO hss] at this
  · split at h
    · rename_i s hs
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := hbl hb
      rw [hS.len_val hs]
      exact lenRange_has h1 h2
    · split at h
      · rename_i c y n hv
        obtain ⟨-, hcy, hcn⟩ := hO.ite_val hv
        obtain ⟨hyi, hni⟩ := hO.ite_sort hv
        rw [he] at hyi hni
        obtain ⟨ly, hly, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ry, hry, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ln, hln, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rn, hrn, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hky, hvy⟩ := haff hly hyi
        obtain ⟨hkn, hvn⟩ := haff hln hni
        have hy := rangeL_sound hrec hry hky
        have hn := rangeL_sound hrec hrn hkn
        rw [← hvy] at hy
        rw [← hvn] at hn
        apply ScalarRange.join_has
        by_cases hp : (val c).holds
        · rw [hcy hp]
          exact .inl hy
        · rw [hcn hp]
          exact .inr hn
      · cases h
        exact ScalarRange.has_top _

/-- `range(e)` is right at each depth. -/
theorem rangeGo_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {bl : E → Option Nat} (hbl : BoundSound val vlen bl) :
    ∀ fuel, O.RangeSound val (S.rangeGo O D aff bl fuel)
  | 0 => fun h _ => by simp [rangeGo] at h
  | fuel + 1 => rangeStep_sound hS hO hD haff hbl (rangeGo_sound hS hO hD haff hbl fuel)

end RangeProofs

end SOps

namespace NOps.RangeSound

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {D : DOps E R σ}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- `cache.emplace(e, result)`, in `range(expr*)`, keeps the memo
`scalar_ranges` right, as `AffSound.insert` does for `linears`. -/
theorem insert [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {bl : E → Option Nat} (hbl : BoundSound val vlen bl) {memo : E → Option ScalarRange}
    (hmemo : O.RangeSound val memo) {e : E} {r : ScalarRange}
    (h : S.rangeStep O D aff bl memo e = some r) :
    O.RangeSound val fun x => if x = e then some r else memo x := by
  intro x r' hx hxi
  dsimp only at hx
  split at hx
  · rename_i hxe
    subst hxe
    cases hx
    exact SOps.rangeStep_sound hS hO hD haff hbl hmemo h hxi
  · exact hmemo hx hxi

end NOps.RangeSound

/-! ## `scalar_comparison` and `lower_scalar` -/

namespace NOps

/-- `boolean(conjunction, [y, n])` (`regular_compiler::boolean`), as the
branch `if (minimum || maximum)` of `scalar_comparison` calls it. -/
theorem bool_pair {E R σ Ω : Type} [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
    {val : E → Val σ Ω} (hO : O.Sound A val) (c : Bool) (y n : E) :
    val (O.bool c [y, n]) =
      .prop (if c = true then (val y).holds ∧ (val n).holds
        else (val y).holds ∨ (val n).holds) := by
  cases c
  · rw [hO.bool_or]
    simp
  · rw [hO.bool_and]
    simp

end NOps

/-- `same(x, y)` (`regular_compiler::same`): `affine(x) == affine(y)`, with
`none` for a throw. -/
def sameO {E : Type} [DecidableEq E] (aff : E → Option (AffineForm E)) (x y : E) :
    Option Bool :=
  (aff x).bind fun lx => (aff y).map fun ly => decide (lx.Same ly)

theorem sameO_sound {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {x y : E}
    (hx : O.isInt x = true) (hy : O.isInt y = true) (h : sameO aff x y = some true) :
    (val x).num = (val y).num := by
  obtain ⟨lx, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ly, hly, hs⟩ := Option.map_eq_some_iff.mp h
  rw [(haff hlx hx).2, (haff hly hy).2]
  exact AffineForm.value_same (of_decide_eq_true hs) _

/-- `a && b` in C++, with `none` for a throw: `b` is not asked when `a` is
false, so that a throw in `b` does not count then. -/
def shortAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | some true, b => b
  | none, _ => none

theorem shortAnd_true : ∀ {a b : Option Bool}, shortAnd a b = some true →
    a = some true ∧ b = some true
  | some true, _, h => ⟨rfl, h⟩
  | some false, _, h => by simp [shortAnd] at h
  | none, _, h => by simp [shortAnd] at h

/-- `minimum` and `maximum` in `scalar_comparison` for the sides `p` and `q`
of the condition, in the order that `ascending` gives them: `p` is `left` and
`q` is `right` when `ascending`, and the other way round else. -/
def minMax? {E : Type} [DecidableEq E] (aff : E → Option (AffineForm E)) (p q y n : E) :
    Option (Bool × Bool) :=
  (shortAnd (sameO aff p y) (sameO aff q n)).bind fun mn =>
    (shortAnd (sameO aff q y) (sameO aff p n)).map fun mx => (mn, mx)

theorem minMax_sound {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {p q y n : E}
    (hp : O.isInt p = true) (hq : O.isInt q = true) (hy : O.isInt y = true)
    (hn : O.isInt n = true) {mn mx : Bool} (h : minMax? aff p q y n = some (mn, mx)) :
    (mn = true → (val p).num = (val y).num ∧ (val q).num = (val n).num) ∧
      (mx = true → (val q).num = (val y).num ∧ (val p).num = (val n).num) := by
  obtain ⟨mn', hmn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mx', hmx, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · subst hm
    obtain ⟨h1, h2⟩ := shortAnd_true hmn
    exact ⟨sameO_sound haff hp hy h1, sameO_sound haff hq hn h2⟩
  · subst hm
    obtain ⟨h1, h2⟩ := shortAnd_true hmx
    exact ⟨sameO_sound haff hq hy h1, sameO_sound haff hp hn h2⟩

namespace DOps

section ScalarLowering

variable {E R σ : Type} (D : DOps E R σ) (O : NOps E R σ)

/-- The lambda `branch` of `regular_compiler::scalar_comparison` on the branch
`x` of an `ite`: the recursive call `rec` on `affine(x)` minus `b`, and
`regular_compiler::comparison` when it gives `nullptr`. -/
def scalarBranch (aff : E → Option (AffineForm E))
    (rec : CmpKind → AffineForm E → Option (Option E)) (op : CmpKind) (b : Int) (x : E) :
    Option E :=
  match aff x with
  | none => none
  | some lx =>
    match rec op ⟨lx.terms, lx.const - b⟩ with
    | none => none
    | some (some r) => some r
    | some none => some (D.comparison O op x b)

/-- The `m.is_not` branch of `regular_compiler::lower_scalar`: `¬(x = y)`,
where `x` is `str.to_int s` and `y` is the numeral `-1`
(`regular_compiler::numeral`), or the other way round, is `x ≥ 0`
(`comparison(ge, x, 0)`): a failed conversion is exactly `-1`. `none` when
the rewrite does not apply. -/
def stoiNeg? (e : E) : Option E :=
  match O.view e, O.args e with
  | .not, some [c] =>
    match O.view c with
    | .eq x y =>
      if (D.stoi? x).isSome ∧ O.num? y = some (-1) then some (D.comparison O .ge x 0)
      else if (D.stoi? y).isSome ∧ O.num? x = some (-1) then some (D.comparison O .ge y 0)
      else none
    | _ => none
  | _, _ => none

end ScalarLowering

section ScalarProofs

variable {E R σ Ω : Type} [DecidableEq σ] {D : DOps E R σ} {O : NOps E R σ} {A : ReAlg R σ}
  {Dg : Digits σ} {val : E → Val σ Ω}

/-- `branch(x)` has the value of `x ⋈ b`. -/
theorem scalarBranch_sound (hO : O.Sound A val) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rec : CmpKind → AffineForm E → Option (Option E)} (hrec : O.CmpSound val id rec)
    {op : CmpKind} {b : Int} {x r : E} (hx : O.isInt x = true)
    (h : D.scalarBranch O aff rec op b x = some r) :
    val r = .prop (op.holds (val x).num b) := by
  unfold scalarBranch at h
  split at h
  · cases h
  · rename_i lx hlx
    obtain ⟨hk, hv⟩ := haff hlx hx
    split at h
    · cases h
    · rename_i r' hres
      obtain rfl := Option.some.inj h
      have h' : val r' = _ := hrec hres hk
      rw [h', AffineForm.value_shift lx b, ← hv]
      exact congrArg Val.prop (propext (CmpKind.holds_sub op _ _))
    · obtain rfl := Option.some.inj h
      exact comparison_val hO hD hx op b

/-- The rewrite of `¬(str.to_int s = -1)` keeps the value of the formula. -/
theorem stoiNeg_sound (hO : O.Sound A val) (hD : D.Sound O A Dg val) {e r : E}
    (h : D.stoiNeg? O e = some r) : val r = val e := by
  have hprop : ∀ p : Prop, (Val.prop p : Val σ Ω).holds = p := fun _ => rfl
  unfold stoiNeg? at h
  split at h
  · rename_i c hv ha
    obtain ⟨x0, hx0, hev⟩ := hO.not_val hv ha
    cases hx0
    split at h
    · rename_i x y hc
      have he := hO.eq_val hc
      have hsort := hO.eq_sort hc
      split at h
      · rename_i hxy
        obtain ⟨hsx, hy⟩ := hxy
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsx
        have hxi := hD.stoi_int hs
        have hyi : O.isInt y = true := hsort.symm.trans hxi
        cases h
        have hx1 := (hD.stoi_val hs).2
        have hx2 := Digits.neg_one_le_toInt (Dg := Dg) (val s).word
        have heq' : val x = val y ↔ (val x).num = -1 := by
          rw [hO.num_val hy hyi]
          exact ⟨congrArg Val.num, fun h' => (hO.int_val hxi).trans (congrArg Val.int h')⟩
        rw [comparison_val hO hD hxi, hev, he, hprop]
        refine congrArg Val.prop (propext ?_)
        show 0 ≤ (val x).num ↔ ¬ (val x = val y)
        rw [heq']
        omega
      · split at h
        · rename_i hxy
          obtain ⟨hsy, hx⟩ := hxy
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsy
          have hyi := hD.stoi_int hs
          have hxi : O.isInt x = true := hsort.trans hyi
          cases h
          have hy1 := (hD.stoi_val hs).2
          have hy2 := Digits.neg_one_le_toInt (Dg := Dg) (val s).word
          have heq' : val x = val y ↔ (val y).num = -1 := by
            rw [hO.num_val hx hxi]
            exact ⟨fun h' => (congrArg Val.num h').symm,
              fun h' => ((hO.int_val hyi).trans (congrArg Val.int h')).symm⟩
          rw [comparison_val hO hD hyi, hev, he, hprop]
          refine congrArg Val.prop (propext ?_)
          show 0 ≤ (val y).num ↔ ¬ (val x = val y)
          rw [heq']
          omega
        · cases h
    · cases h
  · cases h

end ScalarProofs

end DOps

namespace SOps

section ScalarLowering

variable {E R σ : Type} (S : SOps E) (O : NOps E R σ) (D : DOps E R σ)

/-- The end of `regular_compiler::scalar_comparison` on `ite(cnd, y, n) ⋈ b`,
after the formulas `ry` and `rn` of the branches: the fold into
`boolean(minimum == lower, [ry, rn])` when the condition is an order between
`y` and `n`, and `ite(cnd, ry, rn)` else. The model folds on the conditions
that `comparison_operator` reads, the comparisons of integers. -/
def scalarFold [DecidableEq E] (aff : E → Option (AffineForm E)) (op : CmpKind)
    (cnd y n ry rn : E) : Option E :=
  match D.cmp? cnd with
  | some (cop, left, right) =>
    if op.isOrder && cop.isOrder then
      (minMax? aff (if cop.ascending then left else right)
          (if cop.ascending then right else left) y n).map fun p =>
        if p.1 || p.2 then O.bool (decide (p.1 = op.lower)) [ry, rn] else S.mkIte cnd ry rn
    else some (S.mkIte cnd ry rn)
  | none => some (S.mkIte cnd ry rn)

/-- One call of `regular_compiler::scalar_comparison` on `l ⋈ 0`, with `rg`
for `range` and `rec` for its recursive calls: `none` for a throw, `some none`
for `nullptr`, and else the formula. -/
def scalarCall [DecidableEq E] (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (rec : CmpKind → AffineForm E → Option (Option E))
    (op : CmpKind) (l : AffineForm E) : Option (Option E) :=
  match rangeL rg l with
  | none => none
  | some r =>
    match ScalarRange.rangeCmp op r with
    | some v => some (some (D.boolVal v))
    | none =>
      match l.terms with
      | [(t, c)] =>
        if c = 1 ∨ c = -1 then
          match O.view t with
          | .ite cnd y n =>
            match D.scalarBranch O aff rec (op.orient c) (-l.const * c) y,
                D.scalarBranch O aff rec (op.orient c) (-l.const * c) n with
            | some ry, some rn => (S.scalarFold O D aff (op.orient c) cnd y n ry rn).map some
            | _, _ => none
          | _ => some none
        else some none
      | _ => some none

/-- `scalar_comparison`, with the depth counted down in `fuel`, which is
`257 - depth` (its test `depth > 256`). -/
def scalarComparison [DecidableEq E] (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) : Nat → CmpKind → AffineForm E → Option (Option E)
  | 0, _, _ => none
  | fuel + 1, op, l => S.scalarCall O D aff rg (scalarComparison aff rg fuel) op l

/-- `lower_scalar(e)` (`regular_compiler::lower_scalar`), with `none` for a
throw: the new formula. -/
def lowerScalar [DecidableEq E] (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (e : E) : Option E :=
  match D.stoiNeg? O e with
  | some r => some r
  | none =>
    match D.cmp? e with
    | none => some e
    | some (op, x, y) =>
      match aff x, aff y with
      | some lx, some ly =>
        match S.scalarComparison O D aff rg 257 op (lx.add ly (-1)) with
        | none => none
        | some (some r) => some r
        | some none => some e
      | _, _ => none

/-- `cache[cur] = lower_scalar(rebuilt)`: the step of
`regular_compiler::normalize` in its scalar mode. -/
def scalarStep [DecidableEq E] (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (t : E) (xs : List E) : Option E :=
  S.lowerScalar O D aff rg (O.rebuild t xs)

end ScalarLowering

section ScalarProofs

variable {E R σ Ω : Type} [DecidableEq σ] {S : SOps E} {O : NOps E R σ} {D : DOps E R σ}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {vlen : Val σ Ω → Nat}

/-- The fold, or the `ite` that it keeps, has the value of `t ⋈ b` for the
`ite` term `t`, when the formulas of the branches have the values of
`y ⋈ b` and `n ⋈ b`. -/
theorem scalarFold_sound [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {op : CmpKind} {b : Int} {t cnd y n ry rn r : E} (hv : O.view t = .ite cnd y n)
    (ht : O.isInt t = true) (hy : val ry = .prop (op.holds (val y).num b))
    (hn : val rn = .prop (op.holds (val n).num b))
    (h : S.scalarFold O D aff op cnd y n ry rn = some r) :
    val r = .prop (op.holds (val t).num b) := by
  have hprop : ∀ p : Prop, (Val.prop p : Val σ Ω).holds = p := fun _ => rfl
  obtain ⟨hcp, hcy, hcn⟩ := hO.ite_val hv
  obtain ⟨hyi, hni⟩ := hO.ite_sort hv
  rw [ht] at hyi hni
  have hite : val (S.mkIte cnd ry rn) = .prop (op.holds (val t).num b) := by
    obtain ⟨h1, h2⟩ := hS.mkIte_val (y := ry) (n := rn) hcp
    by_cases hp : (val cnd).holds
    · rw [h1 hp, hy, hcy hp]
    · rw [h2 hp, hn, hcn hp]
  unfold scalarFold at h
  split at h
  · rename_i cop left right hcmp
    split at h
    · rename_i hord
      obtain ⟨hop, hcop⟩ := Bool.and_eq_true_iff.mp hord
      obtain ⟨⟨mn, mx⟩, hmm, h⟩ := Option.map_eq_some_iff.mp h
      dsimp only at h
      subst h
      obtain ⟨hli, hri, hcv⟩ := hD.cmp_val hcmp
      have hcnd : (val cnd).holds ↔ cop.holds (val left).num (val right).num := by
        rw [hcv, hprop]
      have hb := CmpKind.fold_bounds hcop hcnd (fun hp => congrArg Val.num (hcy hp))
        (fun hp => congrArg Val.num (hcn hp))
      have hPi : O.isInt (if cop.ascending then left else right) = true := by
        split <;> assumption
      have hQi : O.isInt (if cop.ascending then right else left) = true := by
        split <;> assumption
      obtain ⟨hmn, hmx⟩ := minMax_sound haff hPi hQi hyi hni hmm
      have hite_num : ∀ (c : Bool) (u w : E),
          (val (if c then u else w)).num = if c then (val u).num else (val w).num := by
        intro c u w
        cases c <;> rfl
      rw [hite_num, hite_num] at hmn hmx
      split
      · rename_i hor
        have hT : (val t).num = if mn = true then min (val y).num (val n).num
            else max (val y).num (val n).num := by
          cases mn
          · have : mx = true := by simpa using hor
            obtain ⟨h1, h2⟩ := hmx this
            exact hb.2 h1 h2
          · obtain ⟨h1, h2⟩ := hmn rfl
            exact hb.1 h1 h2
        rw [NOps.bool_pair hO, hy, hn]
        exact congrArg Val.prop (propext (CmpKind.holds_fold hop hT))
      · exact hite
    · cases h
      exact hite
  · cases h
    exact hite

/-- One call of `scalar_comparison` over right recursive calls is right. -/
theorem scalarCall_sound [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg)
    {rec : CmpKind → AffineForm E → Option (Option E)} (hrec : O.CmpSound val id rec) :
    O.CmpSound val id (S.scalarCall O D aff rg rec) := by
  intro op l a h hl
  unfold scalarCall at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · rename_i v hv
      cases h
      show val (D.boolVal v) = _
      rw [hD.boolVal_val]
      exact congrArg Val.prop
        (propext (ScalarRange.rangeCmp_sound hv (rangeL_sound hrg hr hl)))
    · split at h
      · rename_i t c hterms
        rw [AffineForm.value_monomial hterms]
        have ht : O.isInt t = true :=
          hl (t, c) (by rw [hterms]; exact List.mem_singleton_self _)
        split at h
        · rename_i hc
          rw [show op.holds (c * (val t).num + l.const) 0 =
              (op.orient c).holds (val t).num (-l.const * c) from
            propext (CmpKind.holds_unit hc _ _ _)]
          split at h
          · rename_i cnd y n hv
            obtain ⟨hyi, hni⟩ := hO.ite_sort hv
            rw [ht] at hyi hni
            split at h
            · rename_i ry rn hby hbn
              obtain ⟨r', hr', he⟩ := Option.map_eq_some_iff.mp h
              cases he
              exact scalarFold_sound hS hO hD haff hv ht
                (DOps.scalarBranch_sound hO hD haff hrec hyi hby)
                (DOps.scalarBranch_sound hO hD haff hrec hni hbn) hr'
            · cases h
          · cases h
        · cases h
      · cases h

/-- `scalar_comparison` is right at each depth. -/
theorem scalarComparison_sound [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg) :
    ∀ fuel, O.CmpSound val id (S.scalarComparison O D aff rg fuel)
  | 0 => fun h _ => by simp [scalarComparison] at h
  | fuel + 1 =>
    scalarCall_sound hS hO hD haff hrg (scalarComparison_sound hS hO hD haff hrg fuel)

/-- `lower_scalar(e)` has the value of `e`. -/
theorem lowerScalar_sound [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg) {e r : E}
    (h : S.lowerScalar O D aff rg e = some r) : val r = val e := by
  unfold lowerScalar at h
  split at h
  · rename_i r' hneg
    cases h
    exact DOps.stoiNeg_sound hO hD hneg
  · split at h
    · cases h
      rfl
    · rename_i op x y hcmp
      obtain ⟨hx, hy, he⟩ := hD.cmp_val hcmp
      split at h
      · rename_i lx ly hlx hly
        obtain ⟨hkx, hvx⟩ := haff hlx hx
        obtain ⟨hky, hvy⟩ := haff hly hy
        split at h
        · cases h
        · rename_i r' hsc
          obtain rfl := Option.some.inj h
          have hr : val r' = _ := scalarComparison_sound hS hO hD haff hrg 257 hsc
            (AffineForm.add_keys (P := fun x => O.isInt x = true) _ hkx hky)
          rw [hr, AffineForm.value_add, ← hvx, ← hvy, he,
            show (val x).num + -1 * (val y).num = (val x).num - (val y).num by omega]
          exact congrArg Val.prop (propext (CmpKind.holds_sub op _ _))
        · cases h
          rfl
      · cases h

/-- `cache[cur] = lower_scalar(rebuilt)` is a right step of
`regular_compiler::normalize`. -/
theorem scalarStep_sound [DecidableEq E] (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rg : E → Option ScalarRange} (hrg : O.RangeSound val rg) :
    O.StepSound val (S.scalarStep O D aff rg) := by
  intro t ts xs r ht hxs h
  exact (lowerScalar_sound hS hO hD haff hrg h).trans (hO.rebuild_val ht hxs)

end ScalarProofs

end SOps

end Z3SeqProofs.SeqRegular.Compiler
