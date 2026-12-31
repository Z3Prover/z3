import Z3SeqProofs.SeqRegular.Basic
import Z3SeqProofs.Reverse
import Z3SeqProofs.StrFuns

/-
`regular_compiler::preimage` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
rewrites a membership `t(s) ∈ r`, for a term `t(s)` over a string `s`, to a
membership `s ∈ r'`. `PreTerm` lists the terms it handles, `PreTerm.eval`
gives their values by the SMT-LIB functions of `StrFuns.lean`, and
`PreTerm.preimage` builds `r'` as the C++ does.
`PreTerm.preimage_correct`: `s ∈ r' ↔ t(s) ∈ r`.

The cases, with numerals `k` and `n`, a letter `c` and a literal word `u`:

* `str.at s k`: `preCharAt_correct`.
* `str.at s (str.len s - 1)`: `preLastChar_correct`.
* The four cuts of `s` around its first `c` (`Cut`, `regular_compiler::cut`):
  `preCut_correct`.
* `str.substr s 0 (str.len s - k)`: `preDropLast_correct`.
* `str.substr s k (str.len s - k)`: `preDropFirst_correct`.
* `str.substr s k n`: `preExtract_correct`.
* `u ++ s`: `s ∈ u⁻¹r`, `preimage_prepend` in `Reverse.lean`.
* `s ++ u`: `s ∈ rev(rev(u)⁻¹ rev(r))`, `preimage_append` in `Reverse.lean`.

What the model leaves out:

* The C++ recognizes the terms with `regular_compiler::affine`, which reads
  an integer term as a linear form: numerals, `+`, `-` and products with a
  numeral are taken literally, and every other term is an atom. A recognized
  offset or length therefore has the value the theorem gives it.
  `regular_compiler::first_cut` recognizes the cuts this way, from
  `str.indexof s "c" 0`. To recognize `str.substr s k (str.len s - k)`,
  `preimage` also rewrites `str.len s` with `th_rewriter`, which keeps its
  value.
* The C++ takes only `k, n ≤ 64`, and `regular_compiler::length` gives up
  past a budget. These limits only make the rewrite fail; the theorems hold
  for every `k` and `n`.
* `regular_compiler::nullable` asks `seq_rewriter::is_nullable` and gives up
  unless the answer is `true` or `false`. The model uses `null`
  (`null_correct`), and `Derivative.lean` gives `ZRE.nullable`
  (`ZRE.nullable_iff`) for the regexes of `ZRE`.
* `regular_compiler::derivative` folds `regular_compiler::derivative_char`
  over the word, where the model folds the `derivative` of `Derivatives.lean`.
  `foldl_derivative_correct` lifts any correct one-letter derivative to words,
  so a model of `derivative_char` can take its place. `Derivative.lean` gives
  one on `ZRE` (`ZRE.dchar_correct`), and proves the cases `u ++ s` and
  `s ++ u` with it (`prePrepend_correct` and `preAppend_correct`).
* `str.replace s "n" "m"` goes through `regular_compiler::replace_preimage`,
  which `Replace.lean` models (`replacePre_correct`).

`lit(c)` is the class `.pred (cls c)` of the single letter `c`, and
`avoiding(c)` is `avoid (cls c)` (see `Basic.lean`).
-/
namespace Z3SeqProofs.SeqRegular

open Z3SeqProofs.Str

/-- The extracts of `s` around its first `c` that `first_cut` recognizes,
with `p = str.indexof s "c" 0`. When `c` does not occur, `p = -1` and the cut
is ε, except for `tailExcluding`, which is all of `s`. -/
inductive Cut where
  /-- `cut::prefix`, `str.substr s 0 p`: the part before the first `c`. -/
  | prefixExcluding
  /-- `cut::prefix_including`, `str.substr s 0 (p + 1)`: the part up to and
  including the first `c`. -/
  | prefixIncluding
  /-- `cut::tail`, `str.substr s (p + 1) (str.len s - p - 1)`: the part after
  the first `c`. -/
  | tailExcluding
  /-- `cut::tail_including`, `str.substr s p (str.len s - p)`: the part from
  the first `c` on. -/
  | tailIncluding

/-- The terms `t(s)` whose `preimage` the simplifier computes. -/
inductive PreTerm (σ : Type) where
  /-- `str.at s k` -/
  | charAt (k : Nat)
  /-- `str.at s (str.len s - 1)` -/
  | lastChar
  /-- a cut of `s` around its first `c` -/
  | cut (kind : Cut) (c : σ)
  /-- `str.substr s 0 (str.len s - k)` -/
  | dropLast (k : Nat)
  /-- `str.substr s k (str.len s - k)` -/
  | dropFirst (k : Nat)
  /-- `str.substr s k n` -/
  | extract (k n : Nat)
  /-- `u ++ s` -/
  | prepend (u : List σ)
  /-- `s ++ u` -/
  | append (u : List σ)

variable {α σ : Type} [EBA α σ]

/-! ## `str.at` -/

/-- `regular_compiler::preimage` of `str.at s k`:
`Σᵏ·(r ∩ Σ)·Σ* ∪ (ν(r) ? Σ^{0..k} : ∅)`. -/
def preCharAt (r : RE α) (k : Nat) : RE α :=
  .union (cat3 (lenBounded k k) (.inter r allChar) RE.fullSeq)
    (if null r then lenBounded 0 k else .bot)

theorem preCharAt_correct (r : RE α) (k : Nat) (s : List σ) :
    L (preCharAt r k) s ↔ L r (strAt s k) := by
  rw [preCharAt, L_union, L_cat3, L_concat_len_left, L_first_letter, L_ite_bot, L_lenBounded,
    null_correct, strAt_natCast]
  by_cases hk : k < s.length
  · have hne : s.drop k ≠ [] := by
      rw [ne_eq, List.drop_eq_nil_iff]
      omega
    constructor
    · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
      · exact h
      · omega
    · intro h
      exact Or.inl ⟨by omega, hne, h⟩
  · rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
    constructor
    · rintro (⟨-, h, -⟩ | ⟨h, -⟩)
      · exact absurd rfl h
      · exact h
    · intro h
      exact Or.inr ⟨h, by omega, by omega⟩

/-- `regular_compiler::preimage` of `str.at s (str.len s - 1)`:
`Σ*·(r ∩ Σ) ∪ (ν(r) ? ε : ∅)`. -/
def preLastChar (r : RE α) : RE α :=
  .union (.concat RE.fullSeq (.inter r allChar)) (if null r then .eps else .bot)

theorem preLastChar_correct (r : RE α) (s : List σ) :
    L (preLastChar r) s ↔ L r (strAt s ((s.length : Int) - 1)) := by
  rw [preLastChar, L_union, L_last_letter, L_ite_bot, null_correct]
  rcases List.eq_nil_or_concat s with rfl | ⟨s', a, rfl⟩
  · rw [strAt_of_neg _ (by simp)]
    constructor
    · rintro (⟨t', a, h, -⟩ | ⟨h, -⟩)
      · simp at h
      · exact h
    · intro h
      exact Or.inr ⟨h, rfl⟩
  · rw [List.concat_eq_append, strAt_last]
    constructor
    · rintro (⟨t', b, h, hb⟩ | ⟨-, h⟩)
      · rw [(List.append_inj' h rfl).2]
        exact hb
      · simp [L] at h
    · intro h
      exact Or.inl ⟨s', a, rfl, h⟩

/-! ## Cuts around the first occurrence of a letter -/

/-- `preimage` of a cut (the `first_cut` case of `regular_compiler::preimage`),
where `q` is the class `{c}`. The left operand of the union matches the words
with a `c`, the right one the words without. -/
def preCut (r : RE α) (q : α) : Cut → RE α
  | .prefixExcluding =>
    .union (cat3 (.inter r (avoid q)) (.pred q) RE.fullSeq) (if null r then avoid q else .bot)
  | .prefixIncluding =>
    .union (.concat (.inter r (.concat (avoid q) (.pred q))) RE.fullSeq)
      (if null r then avoid q else .bot)
  | .tailExcluding => .union (cat3 (avoid q) (.pred q) r) (.inter (avoid q) r)
  | .tailIncluding =>
    .union (.concat (avoid q) (.inter r (.concat (.pred q) RE.fullSeq)))
      (if null r then avoid q else .bot)

/-- `(r ∩ (Σ∖c)*)·c·Σ*`: `r` holds before the first `c`. -/
theorem L_cut_before {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α)
    (w : List σ) :
    L (cat3 (.inter r (avoid q)) (.pred q) RE.fullSeq) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ L r u := by
  rw [L_cat3]
  constructor
  · rintro ⟨u, w2, rfl, ⟨hr, hu⟩, h2⟩
    obtain ⟨v, rfl, -⟩ := (L_delim hq _ _).mp h2
    exact ⟨u, v, rfl, (L_avoid hq u).mp hu, hr⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    exact ⟨u, c :: v, rfl, ⟨hr, (L_avoid hq u).mpr hu⟩,
      (L_delim hq _ _).mpr ⟨v, rfl, L_fullSeq v⟩⟩

/-- `(r ∩ (Σ∖c)*·c)·Σ*`: `r` holds up to and including the first `c`. -/
theorem L_cut_through {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α)
    (w : List σ) :
    L (.concat (.inter r (.concat (avoid q) (.pred q))) RE.fullSeq) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ L r (u ++ [c]) := by
  constructor
  · rintro ⟨w1, v, rfl, ⟨hr, u, w3, rfl, hu, h3⟩, -⟩
    rw [L_single hq] at h3
    subst h3
    exact ⟨u, v, by simp, (L_avoid hq u).mp hu, hr⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    refine ⟨u ++ [c], v, by simp, ⟨hr, u, [c], rfl, (L_avoid hq u).mpr hu, ?_⟩, L_fullSeq v⟩
    exact (L_single hq _).mpr rfl

/-- `(Σ∖c)*·c·r`: `r` holds after the first `c`. -/
theorem L_cut_after {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α)
    (w : List σ) :
    L (cat3 (avoid q) (.pred q) r) w ↔ ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ L r v := by
  rw [L_cat3]
  constructor
  · rintro ⟨u, w2, rfl, hu, h2⟩
    obtain ⟨v, rfl, hv⟩ := (L_delim hq _ _).mp h2
    exact ⟨u, v, rfl, (L_avoid hq u).mp hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u, c :: v, rfl, (L_avoid hq u).mpr hu, (L_delim hq _ _).mpr ⟨v, rfl, hv⟩⟩

/-- `(Σ∖c)*·(r ∩ c·Σ*)`: `r` holds from the first `c` on. -/
theorem L_cut_from {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α)
    (w : List σ) :
    L (.concat (avoid q) (.inter r (.concat (.pred q) RE.fullSeq))) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ L r (c :: v) := by
  constructor
  · rintro ⟨u, w2, rfl, hu, hr, h2⟩
    obtain ⟨v, rfl, -⟩ := (L_delim hq _ _).mp h2
    exact ⟨u, v, rfl, (L_avoid hq u).mp hu, hr⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    exact ⟨u, c :: v, rfl, (L_avoid hq u).mpr hu, hr,
      (L_delim hq _ _).mpr ⟨v, rfl, L_fullSeq v⟩⟩

theorem take_split_cons (x : List σ) (c : σ) (y : List σ) :
    (x ++ c :: y).take (x.length + 1) = x ++ [c] := by
  rw [List.append_cons x c y, List.take_left' (by simp)]

theorem drop_split_cons (x : List σ) (c : σ) (y : List σ) :
    (x ++ c :: y).drop (x.length + 1) = y := by
  rw [List.append_cons x c y, List.drop_left' (by simp)]

theorem preCut_prefixExcluding [DecidableEq σ] {q : α} {c : σ}
    (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α) (s : List σ) :
    L (preCut r q .prefixExcluding) s ↔ L r (substr s 0 (indexOf s [c] 0)) := by
  rw [preCut, L_union, L_cut_before hq, L_ite_bot, null_correct, L_avoid hq]
  rcases indexOf_single_cases c s with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
  · rw [hp, substr_of_nonpos _ _ (by omega)]
    constructor
    · rintro (⟨u, v, rfl, -, -⟩ | ⟨h, -⟩)
      · exact (hc (by simp)).elim
      · exact h
    · intro h
      exact Or.inr ⟨h, hc⟩
  · rw [hp, substr_eq_of_eq (i' := 0) (n' := x.length) (by omega) rfl, List.drop_zero,
      List.take_left' rfl]
    constructor
    · rintro (⟨u, v, h, hu, hr⟩ | ⟨-, h⟩)
      · obtain ⟨rfl, -⟩ := split_single_unique h hx hu
        exact hr
      · exact (h (by simp)).elim
    · intro h
      exact Or.inl ⟨x, y, rfl, hx, h⟩

theorem preCut_prefixIncluding [DecidableEq σ] {q : α} {c : σ}
    (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α) (s : List σ) :
    L (preCut r q .prefixIncluding) s ↔ L r (substr s 0 (indexOf s [c] 0 + 1)) := by
  rw [preCut, L_union, L_cut_through hq, L_ite_bot, null_correct, L_avoid hq]
  rcases indexOf_single_cases c s with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
  · rw [hp, substr_of_nonpos _ _ (by omega)]
    constructor
    · rintro (⟨u, v, rfl, -, -⟩ | ⟨h, -⟩)
      · exact (hc (by simp)).elim
      · exact h
    · intro h
      exact Or.inr ⟨h, hc⟩
  · rw [hp, substr_eq_of_eq (i' := 0) (n' := x.length + 1) (by omega) (by omega),
      List.drop_zero, take_split_cons]
    constructor
    · rintro (⟨u, v, h, hu, hr⟩ | ⟨-, h⟩)
      · obtain ⟨rfl, -⟩ := split_single_unique h hx hu
        exact hr
      · exact (h (by simp)).elim
    · intro h
      exact Or.inl ⟨x, y, rfl, hx, h⟩

theorem preCut_tailExcluding [DecidableEq σ] {q : α} {c : σ}
    (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α) (s : List σ) :
    L (preCut r q .tailExcluding) s ↔
      L r (substr s (indexOf s [c] 0 + 1) ((s.length : Int) - indexOf s [c] 0 - 1)) := by
  rw [preCut, L_union, L_cut_after hq, L_inter, L_avoid hq]
  rcases indexOf_single_cases c s with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
  · rw [hp, substr_eq_of_eq (i' := 0) (n' := s.length) (by omega) (by omega), List.drop_zero,
      List.take_length]
    constructor
    · rintro (⟨u, v, rfl, -, -⟩ | ⟨-, h⟩)
      · exact (hc (by simp)).elim
      · exact h
    · intro h
      exact Or.inr ⟨hc, h⟩
  · rw [hp, substr_eq_of_eq (i' := x.length + 1) (n' := y.length) (by omega)
      (by simp <;> omega), drop_split_cons, List.take_length]
    constructor
    · rintro (⟨u, v, h, hu, hr⟩ | ⟨h, -⟩)
      · obtain ⟨-, rfl⟩ := split_single_unique h hx hu
        exact hr
      · exact (h (by simp)).elim
    · intro h
      exact Or.inl ⟨x, y, rfl, hx, h⟩

theorem preCut_tailIncluding [DecidableEq σ] {q : α} {c : σ}
    (hq : ∀ d, EBA.models q d = true ↔ d = c) (r : RE α) (s : List σ) :
    L (preCut r q .tailIncluding) s ↔
      L r (substr s (indexOf s [c] 0) ((s.length : Int) - indexOf s [c] 0)) := by
  rw [preCut, L_union, L_cut_from hq, L_ite_bot, null_correct, L_avoid hq]
  rcases indexOf_single_cases c s with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
  · rw [hp, substr_of_neg _ _ (by omega)]
    constructor
    · rintro (⟨u, v, rfl, -, -⟩ | ⟨h, -⟩)
      · exact (hc (by simp)).elim
      · exact h
    · intro h
      exact Or.inr ⟨h, hc⟩
  · rw [hp, substr_eq_of_eq (i' := x.length) (n' := y.length + 1) rfl (by simp <;> omega),
      List.drop_left' rfl, List.take_of_length_le (by simp)]
    constructor
    · rintro (⟨u, v, h, hu, hr⟩ | ⟨-, h⟩)
      · obtain ⟨-, rfl⟩ := split_single_unique h hx hu
        exact hr
      · exact (h (by simp)).elim
    · intro h
      exact Or.inl ⟨x, y, rfl, hx, h⟩

/-- The cut as the term that `first_cut` recognizes. -/
def cutTerm [DecidableEq σ] (c : σ) (s : List σ) : Cut → List σ
  | .prefixExcluding => substr s 0 (indexOf s [c] 0)
  | .prefixIncluding => substr s 0 (indexOf s [c] 0 + 1)
  | .tailExcluding => substr s (indexOf s [c] 0 + 1) ((s.length : Int) - indexOf s [c] 0 - 1)
  | .tailIncluding => substr s (indexOf s [c] 0) ((s.length : Int) - indexOf s [c] 0)

theorem preCut_correct [DecidableEq σ] {q : α} {c : σ}
    (hq : ∀ d, EBA.models q d = true ↔ d = c) (kind : Cut) (r : RE α) (s : List σ) :
    L (preCut r q kind) s ↔ L r (cutTerm c s kind) := by
  cases kind
  · exact preCut_prefixExcluding hq r s
  · exact preCut_prefixIncluding hq r s
  · exact preCut_tailExcluding hq r s
  · exact preCut_tailIncluding hq r s

/-! ## `str.substr` at numeral offsets -/

/-- `regular_compiler::preimage` of `str.substr s 0 (str.len s - k)`:
`r·Σᵏ ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)`. -/
def preDropLast (r : RE α) (k : Nat) : RE α :=
  .union (.concat r (lenBounded k k))
    (if null r ∧ k ≠ 0 then lenBounded 0 (k - 1) else .bot)

theorem preDropLast_correct (r : RE α) (k : Nat) (s : List σ) :
    L (preDropLast r k) s ↔ L r (substr s 0 ((s.length : Int) - k)) := by
  rw [preDropLast, L_union, L_concat_len_right, L_ite_bot, null_correct, L_lenBounded]
  by_cases hk : k ≤ s.length
  · rw [substr_eq_of_eq (i' := 0) (n' := s.length - k) (by omega) (by omega), List.drop_zero]
    constructor
    · rintro (⟨-, h⟩ | ⟨⟨-, hk0⟩, -, h⟩)
      · exact h
      · omega
    · intro h
      exact Or.inl ⟨hk, h⟩
  · rw [substr_of_nonpos _ _ (by omega)]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨h, -⟩, -⟩)
      · omega
      · exact h
    · intro h
      exact Or.inr ⟨⟨h, by omega⟩, by omega, by omega⟩

/-- `regular_compiler::preimage` of `str.substr s k (str.len s - k)`:
`Σᵏ·r ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)`. -/
def preDropFirst (r : RE α) (k : Nat) : RE α :=
  .union (.concat (lenBounded k k) r)
    (if null r ∧ k ≠ 0 then lenBounded 0 (k - 1) else .bot)

theorem preDropFirst_correct (r : RE α) (k : Nat) (s : List σ) :
    L (preDropFirst r k) s ↔ L r (substr s k ((s.length : Int) - k)) := by
  rw [preDropFirst, L_union, L_concat_len_left, L_ite_bot, null_correct, L_lenBounded]
  by_cases hk : k ≤ s.length
  · rw [substr_eq_of_eq (i' := k) (n' := s.length - k) rfl (by omega),
      List.take_of_length_le (by simp)]
    constructor
    · rintro (⟨-, h⟩ | ⟨⟨-, hk0⟩, -, h⟩)
      · exact h
      · omega
    · intro h
      exact Or.inl ⟨hk, h⟩
  · rw [substr_of_nonpos _ _ (by omega)]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨h, -⟩, -⟩)
      · omega
      · exact h
    · intro h
      exact Or.inr ⟨⟨h, by omega⟩, by omega, by omega⟩

/-- The prefix language `prefix` of the case `str.substr s k n` of
`regular_compiler::preimage`, `r ∩ Σ^{0..n-1} ∪ (r ∩ Σⁿ)·Σ*`: the words whose
first `n` letters form a word of `r`. -/
def firstN (r : RE α) (n : Nat) : RE α :=
  .union (.inter r (lenBounded 0 (n - 1))) (.concat (.inter r (lenBounded n n)) RE.fullSeq)

theorem L_firstN (r : RE α) (n : Nat) (t : List σ) : L (firstN r n) t ↔ L r (t.take n) := by
  rw [firstN, L_union, L_inter, L_lenBounded]
  constructor
  · rintro (⟨hr, -, ht⟩ | ⟨w1, w2, rfl, ⟨hr, hw1⟩, -⟩)
    · rwa [List.take_of_length_le (by omega)]
    · rw [L_lenBounded] at hw1
      rwa [List.take_left' (by omega)]
  · intro h
    by_cases hn : t.length < n
    · rw [List.take_of_length_le (by omega)] at h
      exact Or.inl ⟨h, by omega, by omega⟩
    · refine Or.inr ⟨t.take n, t.drop n, (List.take_append_drop n t).symm, ⟨h, ?_⟩, L_fullSeq _⟩
      rw [L_lenBounded, List.length_take]
      omega

/-- `regular_compiler::preimage` of `str.substr s k n`: `ν(r) ? Σ* : ∅` when
`n = 0`, and otherwise `Σᵏ·P ∪ (ν(P) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)` with
`P = firstN r n`. -/
def preExtract (r : RE α) (k n : Nat) : RE α :=
  if n = 0 then (if null r then RE.fullSeq else .bot)
  else
    .union (.concat (lenBounded k k) (firstN r n))
      (if null (firstN r n) ∧ k ≠ 0 then lenBounded 0 (k - 1) else .bot)

theorem preExtract_correct (r : RE α) (k n : Nat) (s : List σ) :
    L (preExtract r k n) s ↔ L r (substr s k n) := by
  rw [substr_natCast, preExtract]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, L_ite_bot, null_correct, hn, List.take_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, L_fullSeq s⟩⟩
  · rw [ite_eq_right hn, L_union, L_concat_len_left, L_ite_bot, null_correct, L_firstN, L_firstN,
      List.take_nil, L_lenBounded]
    by_cases hk : k ≤ s.length
    · constructor
      · rintro (⟨-, h⟩ | ⟨⟨-, hk0⟩, -, h⟩)
        · exact h
        · omega
      · intro h
        exact Or.inl ⟨hk, h⟩
    · rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
      constructor
      · rintro (⟨h, -⟩ | ⟨⟨h, -⟩, -⟩)
        · omega
        · exact h
      · intro h
        exact Or.inr ⟨⟨h, by omega⟩, by omega, by omega⟩

/-! ## All cases -/

/-- The value of `t(s)`. -/
def PreTerm.eval [DecidableEq σ] : PreTerm σ → List σ → List σ
  | .charAt k, s => strAt s k
  | .lastChar, s => strAt s ((s.length : Int) - 1)
  | .cut kind c, s => cutTerm c s kind
  | .dropLast k, s => substr s 0 ((s.length : Int) - k)
  | .dropFirst k, s => substr s k ((s.length : Int) - k)
  | .extract k n, s => substr s k n
  | .prepend u, s => u ++ s
  | .append u, s => s ++ u

/-- `preimage`: the regex `r'` with `s ∈ r' ↔ t(s) ∈ r`. `cls c` is the class
of the single letter `c`. -/
def PreTerm.preimage (cls : σ → α) : PreTerm σ → RE α → RE α
  | .charAt k, r => preCharAt r k
  | .lastChar, r => preLastChar r
  | .cut kind c, r => preCut r (cls c) kind
  | .dropLast k, r => preDropLast r k
  | .dropFirst k, r => preDropFirst r k
  | .extract k n, r => preExtract r k n
  | .prepend u, r => derivWord u r
  | .append u, r => (derivWord u.reverse r.reverse).reverse

/-- `preimage` is correct: `s ∈ r' ↔ t(s) ∈ r`. -/
theorem PreTerm.preimage_correct [DecidableEq σ] (cls : σ → α)
    (hcls : ∀ c d, EBA.models (cls c) d = true ↔ d = c) (t : PreTerm σ) (r : RE α)
    (s : List σ) : L (t.preimage cls r) s ↔ L r (t.eval s) := by
  cases t with
  | charAt k => exact preCharAt_correct r k s
  | lastChar => exact preLastChar_correct r s
  | cut kind c => exact preCut_correct (hcls c) kind r s
  | dropLast k => exact preDropLast_correct r k s
  | dropFirst k => exact preDropFirst_correct r k s
  | extract k n => exact preExtract_correct r k n s
  | prepend u => exact (preimage_prepend u r s).symm
  | append u => exact (preimage_append u r s).symm

end Z3SeqProofs.SeqRegular
