import Z3SeqProofs.SeqRegular.Normalize
import Z3SeqProofs.SeqRegular.Translate

/-
`regular_compiler::preimage`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) is the oracle `pre` of
`translate` (`Builders.pre` in `Translate.lean`). It pulls a membership
`t ∈ r` of a term `t` over a string `s`, such as `str.at s 0`, back to a
membership `s ∈ r'`. `Preimage.lean` shows that the regexes `r'` that the
C++ builds are right, on `RE` and for each shape of `t`
(`PreTerm.preimage_correct`). This file follows `preimage` itself:
`NOps.preimage` reads the shape of `t` as the C++ does, with the views of
`NOps`, the oracles of `PreOps` and the linear forms `aff` of `affine`, and
builds `r'` with the regexes of `ReAlg` and the oracles of `PreAlg`, with
`none` for a throw. `NOps.preimage_sound`: when `NOps.preimage` pulls
`t ∈ r` back to `s ∈ r'`, the word of `s` is in `r'` exactly when the word
of `t` is in `r`, where `NOps.word` gives the words of the strings.
`NOps.preimage_pre_sound` says the same in a `Model` whose strings have
these words, as `Builders.Sound.pre_sound` asks, and `NOps.preimage_sort`
shows that `s` has the sort of `t`, so that `preimage` pulls a string back
to a string, as `Builders.Sound.pre_str` asks. The cases, in the order in
which the C++ tries them:

* `str.replace s u v` for literals `u` and `v` (`replaceLits?`):
  `replace_preimage(r, u, v)`, the oracle `replacePre?`.
* `str.at s i` (`isAt?`, `preAt`): for a numeral `i = k` up to 64,
  `Σᵏ·(r ∩ Σ)·Σ* ∪ (ν(r) ? Σ^{0..k} : ∅)` (`charAtPre`). Otherwise, when
  `affine(i)` is `str.len s - 1`, `Σ*·(r ∩ Σ) ∪ (ν(r) ? ε : ∅)` (`preLast`,
  `lastCharPre`), and `false` when it is not (the `single(offset, slen)`
  test).
* `str.substr s b n` (`preExtract`):
  * A cut of `s` around its first `c` that `regular_compiler::first_cut`
    (`NOps.firstCut`) recognizes: `cutPre`.
  * `b = 0`, and `affine(n)` is `str.len s - k` for a `k` up to 64:
    `r·Σᵏ ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)` (`dropLastPre`).
  * A numeral `b = k` up to 64 (`preOffset`). When `affine(n) + affine(b)`
    is `affine(str.len s)`, before or after `th_rewriter` simplifies
    `str.len s` (`tailTest`): `Σᵏ·r ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)`
    (`dropFirstPre`). Otherwise, for a numeral `n` up to 64 (`preCount`):
    for `n = 0`, `Σ*` when `ν(r)` and `∅` when not, and for `n > 0`,
    `dropFirstPre` of `firstN r n`, the words whose first `n` letters form
    a word of `r`.
  * Otherwise `false`.
* `u ++ s` and `s ++ u` for a literal `u` (`preConcat`): the derivative of
  `r` by `u` (`regular_compiler::derivative`), and the reversal of the
  derivative of the reversal of `r` by the reversal of `u`.
* Every other term (the final `return false`): `false`.

Each step `f` above has its theorem `f_sound`, and `firstCut_src` shows that
a cut reads the source of the extract. `replaceLits_sort`, `preConcat_sort`
and the lemmas `f_src` of the other steps give `preimage_sort`.
`ReAlg.Sound.L_charAtPre`, `L_lastCharPre`, `L_cutPre`, `L_dropLastPre`,
`L_dropFirstPre`, `L_countZero` and `L_countPre` give the languages of the
regexes for every sound `ReAlg`, as `Preimage.lean` does on `RE`, and
`PreAlg.Sound.foldlM_dchar` lifts a sound derivative by a letter to words.
`zrePre` gives the oracles of `PreAlg` on `ZRE`, which are sound
(`zrePre_sound`), and `preimage_sound_range` states `NOps.preimage_sound`
for the regexes of Z3.

What the model leaves out:

* `regular_compiler::tick` and the budgets of `affine`,
  `regular_compiler::length` and `derivative_char` only make the rewrite
  fail, and `++preimages` only counts, so the model has none of them.
* A throw is `none`: `regular_compiler::nullable` when `is_nullable` does
  not decide, `regular_compiler::derivative_char` and
  `regular_compiler::replace_preimage` on a regex that they do not handle,
  and `regular_compiler::affine` past a depth of 256. On `ZRE`, `nullable?`
  is `ZRE.nullable`, which always answers (`ZRE.nullable_iff`), `dchar?` is
  `ZRE.dchar` and `rev` is `ZRE.rev` (`Derivative.lean`), and `replacePre?`
  is `replacePre` (`Replace.lean`).
* `affine` keeps the forms that it computes in `regular_compiler::linears`,
  which only caches them. The model asks the oracle `aff`, which
  `NOps.AffSound` asks to give each integer term a form with its value. The
  `operator==` of `regular_compiler::linear` compares the constants and the
  `std::map`s of the terms, which is `AffineForm.Same`, and `single(l, e)`
  (`regular_compiler::single`) is `l.terms = [(e, 1)]`.
* `u.str.is_at` is the oracle `isAt?`, and the `th_rewriter` that `preimage`
  applies to `str.len s` is `thSimp`, which `PreOps.Sound` asks to keep the
  sort and the value.
* `zrePre` takes the memo `regular_compiler::occurrence_languages` (of
  `regular_compiler::bounded_occurrences`) as a fixed `known` with
  `KnownSound known`. `replace_preimage` adds entries as it goes (its
  `insert_or_assign`), which a later step may read. `replacePreMemo` in
  `Replace.lean` threads the memo as the C++ does and keeps it sound
  (`replacePreMemo_correct`). With the builders of the model, the calls of
  a pass, whose memo starts empty (each `seq_regular_simplifier::reduce`
  constructs a fresh `regular_compiler`), give the results of `zrePre` with
  the empty `known` (`replacePreRun_plain`).
* `cat`, `meet`, `join`, `avoiding`, `lit`, `length` and the regexes `all`,
  `empty`, `epsilon` and `character` are those of `ReAlg`, which
  `ReAlg.Sound` trusts to have their languages. The `str.at` case of
  `preimage` builds `meet(r, character)` before it tests the index, also
  when it then returns `false`, which makes no difference.
* An extract that passes none of the tests falls through to the test for a
  concatenation (`u.str.is_concat`), which fails, so the model gives
  `false` at once.
* `NOps.word` gives the word `ε` to a term that is not a string. `translate`
  only pulls back the memberships of strings
  (`regular_compiler::is_string_membership`), and `preimage` keeps the sort
  of `t` (`NOps.Sound`, `PreOps.Sound`).
-/
namespace Z3SeqProofs.SeqRegular.Compiler

open Z3SeqProofs.Str

/-! ## The regexes of `preimage` -/

namespace ReAlg

variable {R σ : Type} (A : ReAlg R σ)

/-- `str.at s k`: `Σᵏ·(r ∩ Σ)·Σ* ∪ (ν(r) ? Σ^{0..k} : ∅)`, where `nr` is
`nullable(r)`. -/
def charAtPre (r : R) (k : Nat) (nr : Bool) : R :=
  A.join (A.cats [A.lengthBounded k k, A.meet r A.character, A.all])
    (if nr then A.lengthBounded 0 k else A.empty)

/-- `str.at s (str.len s - 1)`: `Σ*·(r ∩ Σ) ∪ (ν(r) ? ε : ∅)`. -/
def lastCharPre (r : R) (nr : Bool) : R :=
  A.join (A.cat A.all (A.meet r A.character)) (if nr then A.epsilon else A.empty)

/-- A cut of `s` around its first `c` (the `first_cut` case of `preimage`):
`present` joined with `absent`, which is `ν(r) ? (Σ∖c)* : ∅` except for the
tail after the `c` (`regular_compiler::cut::tail`). -/
def cutPre (r : R) (c : σ) (nr : Bool) : Cut → R
  | .prefixExcluding =>
    A.join (A.cats [A.meet r (A.avoiding c), A.lit [c], A.all])
      (if nr then A.avoiding c else A.empty)
  | .prefixIncluding =>
    A.join (A.cat (A.meet r (A.cat (A.avoiding c) (A.lit [c]))) A.all)
      (if nr then A.avoiding c else A.empty)
  | .tailExcluding => A.join (A.cats [A.avoiding c, A.lit [c], r]) (A.meet (A.avoiding c) r)
  | .tailIncluding =>
    A.join (A.cat (A.avoiding c) (A.meet r (A.cat (A.lit [c]) A.all)))
      (if nr then A.avoiding c else A.empty)

/-- `str.substr s 0 (str.len s - k)`:
`r·Σᵏ ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)`. -/
def dropLastPre (r : R) (k : Nat) (nr : Bool) : R :=
  A.join (A.cat r (A.lengthBounded k k))
    (if nr = true ∧ k ≠ 0 then A.lengthBounded 0 (k - 1) else A.empty)

/-- `str.substr s k (str.len s - k)`:
`Σᵏ·r ∪ (ν(r) ∧ k ≠ 0 ? Σ^{0..k-1} : ∅)`. The case of a numeral length
`n > 0` builds the same from the prefix language `firstN r n`. -/
def dropFirstPre (r : R) (k : Nat) (nr : Bool) : R :=
  A.join (A.cat (A.lengthBounded k k) r)
    (if nr = true ∧ k ≠ 0 then A.lengthBounded 0 (k - 1) else A.empty)

/-- The prefix language `prefix` of the case of a numeral length `n > 0`,
`r ∩ Σ^{0..n-1} ∪ (r ∩ Σⁿ)·Σ*`: the words whose first `n` letters form a
word of `r`. -/
def firstN (r : R) (n : Nat) : R :=
  A.join (A.meet r (A.lengthBounded 0 (n - 1))) (A.cat (A.meet r (A.lengthBounded n n)) A.all)

end ReAlg

namespace ReAlg.Sound

variable {R σ : Type} {A : ReAlg R σ}

/-- `cat({x, y, z})` is `x·(y·z)`. -/
theorem L_cats3 (hA : A.Sound) (x y z : R) (w : List σ) :
    A.L (A.cats [x, y, z]) w ↔ A.L (A.cat x (A.cat y z)) w := by
  show A.L (A.cat (A.cat (A.cat A.epsilon x) y) z) w ↔ _
  constructor
  · intro h
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (hA.L_cat _ _ _).mp h
    obtain ⟨y1, y2, rfl, h3, h4⟩ := (hA.L_cat _ _ _).mp h1
    obtain ⟨z1, z2, rfl, h5, h6⟩ := (hA.L_cat _ _ _).mp h3
    rw [hA.L_epsilon] at h5
    subst h5
    refine (hA.L_cat _ _ _).mpr ⟨z2, y2 ++ w2, by simp, h6, ?_⟩
    exact (hA.L_cat _ _ _).mpr ⟨y2, w2, rfl, h4, h2⟩
  · intro h
    obtain ⟨w1, w2, rfl, h1, h2⟩ := (hA.L_cat _ _ _).mp h
    obtain ⟨y1, y2, rfl, h3, h4⟩ := (hA.L_cat _ _ _).mp h2
    refine (hA.L_cat _ _ _).mpr ⟨w1 ++ y1, y2, by simp, ?_, h4⟩
    refine (hA.L_cat _ _ _).mpr ⟨w1, y1, rfl, ?_, h3⟩
    exact (hA.L_cat _ _ _).mpr ⟨[], w1, rfl, (hA.L_epsilon []).mpr rfl, h1⟩

/-- A result guarded by a side condition, `p ? x : ∅`. -/
theorem L_ite_empty (hA : A.Sound) (p : Prop) [Decidable p] (x : R) (w : List σ) :
    A.L (if p then x else A.empty) w ↔ p ∧ A.L x w := by
  by_cases h : p
  · rw [ite_eq_left h]
    exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
  · rw [ite_eq_right h]
    exact iff_of_false (hA.L_empty w) fun h' => h h'.1

/-- `Σᵏ·x`: the words with at least `k` letters whose rest after the first `k`
is in `x`. -/
theorem L_cat_len_left (hA : A.Sound) (k : Nat) (x : R) (w : List σ) :
    A.L (A.cat (A.lengthBounded k k) x) w ↔ k ≤ w.length ∧ A.L x (w.drop k) := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    rw [hA.L_lengthBounded] at h1
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rwa [List.drop_left' (by omega)]
  · rintro ⟨hk, hx⟩
    refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, ?_, hx⟩
    rw [hA.L_lengthBounded, List.length_take]
    omega

/-- `x·Σᵏ`: the words with at least `k` letters whose rest before the last
`k` is in `x`. -/
theorem L_cat_len_right (hA : A.Sound) (k : Nat) (x : R) (w : List σ) :
    A.L (A.cat x (A.lengthBounded k k)) w ↔ k ≤ w.length ∧ A.L x (w.take (w.length - k)) := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    rw [hA.L_lengthBounded] at h2
    have hk : (w1 ++ w2).length - k = w1.length := by
      simp only [List.length_append]
      omega
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rwa [hk, List.take_left' rfl]
  · rintro ⟨hk, hx⟩
    refine ⟨w.take (w.length - k), w.drop (w.length - k), (List.take_append_drop _ w).symm,
      hx, ?_⟩
    rw [hA.L_lengthBounded, List.length_drop]
    omega

/-- `(r ∩ Σ)·Σ*`: the nonempty words whose first letter is a word of `r`. -/
theorem L_first_letter (hA : A.Sound) (r : R) (t : List σ) :
    A.L (A.cat (A.meet r A.character) A.all) t ↔ t ≠ [] ∧ A.L r (t.take 1) := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w, t', rfl, h1, -⟩
    rw [hA.L_meet, hA.L_character] at h1
    obtain ⟨hr, a, rfl⟩ := h1
    exact ⟨by simp, by simpa using hr⟩
  · rintro ⟨ht, hr⟩
    obtain ⟨a, t', rfl⟩ := List.exists_cons_of_ne_nil ht
    refine ⟨[a], t', rfl, ?_, hA.L_all t'⟩
    rw [hA.L_meet, hA.L_character]
    exact ⟨by simpa using hr, a, rfl⟩

/-- `Σ*·(r ∩ Σ)`: the nonempty words whose last letter is a word of `r`. -/
theorem L_last_letter (hA : A.Sound) (r : R) (t : List σ) :
    A.L (A.cat A.all (A.meet r A.character)) t ↔ ∃ t' a, t = t' ++ [a] ∧ A.L r [a] := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨t', w, rfl, -, h2⟩
    rw [hA.L_meet, hA.L_character] at h2
    obtain ⟨hr, a, rfl⟩ := h2
    exact ⟨t', a, rfl, hr⟩
  · rintro ⟨t', a, rfl, hr⟩
    refine ⟨t', [a], rfl, hA.L_all t', ?_⟩
    rw [hA.L_meet, hA.L_character]
    exact ⟨hr, a, rfl⟩

/-- `c·x`. -/
theorem L_delim (hA : A.Sound) (c : σ) (x : R) (w : List σ) :
    A.L (A.cat (A.lit [c]) x) w ↔ ∃ v, w = c :: v ∧ A.L x v := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, v, rfl, h1, h2⟩
    rw [hA.L_lit] at h1
    subst h1
    exact ⟨v, rfl, h2⟩
  · rintro ⟨v, rfl, h⟩
    exact ⟨[c], v, rfl, (hA.L_lit _ _).mpr rfl, h⟩

/-- `(r ∩ (Σ∖c)*)·c·Σ*`: `r` holds before the first `c`. -/
theorem L_cut_before (hA : A.Sound) (c : σ) (r : R) (w : List σ) :
    A.L (A.cats [A.meet r (A.avoiding c), A.lit [c], A.all]) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ A.L r u := by
  rw [hA.L_cats3, hA.L_cat]
  constructor
  · rintro ⟨u, w2, rfl, h1, h2⟩
    rw [hA.L_meet, hA.L_avoiding] at h1
    obtain ⟨v, rfl, -⟩ := (hA.L_delim c _ _).mp h2
    exact ⟨u, v, rfl, h1.2, h1.1⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    refine ⟨u, c :: v, rfl, (hA.L_meet _ _ _).mpr ⟨hr, (hA.L_avoiding c u).mpr hu⟩, ?_⟩
    exact (hA.L_delim c _ _).mpr ⟨v, rfl, hA.L_all v⟩

/-- `(r ∩ (Σ∖c)*·c)·Σ*`: `r` holds up to and including the first `c`. -/
theorem L_cut_through (hA : A.Sound) (c : σ) (r : R) (w : List σ) :
    A.L (A.cat (A.meet r (A.cat (A.avoiding c) (A.lit [c]))) A.all) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ A.L r (u ++ [c]) := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, v, rfl, h1, -⟩
    rw [hA.L_meet, hA.L_cat] at h1
    obtain ⟨hr, u, w3, rfl, hu, h3⟩ := h1
    rw [hA.L_avoiding] at hu
    rw [hA.L_lit] at h3
    subst h3
    exact ⟨u, v, by simp, hu, hr⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    refine ⟨u ++ [c], v, by simp, ?_, hA.L_all v⟩
    rw [hA.L_meet, hA.L_cat]
    exact ⟨hr, u, [c], rfl, (hA.L_avoiding c u).mpr hu, (hA.L_lit _ _).mpr rfl⟩

/-- `(Σ∖c)*·c·r`: `r` holds after the first `c`. -/
theorem L_cut_after (hA : A.Sound) (c : σ) (r : R) (w : List σ) :
    A.L (A.cats [A.avoiding c, A.lit [c], r]) w ↔ ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ A.L r v := by
  rw [hA.L_cats3, hA.L_cat]
  constructor
  · rintro ⟨u, w2, rfl, hu, h2⟩
    obtain ⟨v, rfl, hv⟩ := (hA.L_delim c _ _).mp h2
    exact ⟨u, v, rfl, (hA.L_avoiding c u).mp hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u, c :: v, rfl, (hA.L_avoiding c u).mpr hu, (hA.L_delim c _ _).mpr ⟨v, rfl, hv⟩⟩

/-- `(Σ∖c)*·(r ∩ c·Σ*)`: `r` holds from the first `c` on. -/
theorem L_cut_from (hA : A.Sound) (c : σ) (r : R) (w : List σ) :
    A.L (A.cat (A.avoiding c) (A.meet r (A.cat (A.lit [c]) A.all))) w ↔
      ∃ u v, w = u ++ c :: v ∧ c ∉ u ∧ A.L r (c :: v) := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨u, w2, rfl, hu, h2⟩
    rw [hA.L_meet] at h2
    obtain ⟨hr, h2⟩ := h2
    obtain ⟨v, rfl, -⟩ := (hA.L_delim c _ _).mp h2
    exact ⟨u, v, rfl, (hA.L_avoiding c u).mp hu, hr⟩
  · rintro ⟨u, v, rfl, hu, hr⟩
    refine ⟨u, c :: v, rfl, (hA.L_avoiding c u).mpr hu, (hA.L_meet _ _ _).mpr ⟨hr, ?_⟩⟩
    exact (hA.L_delim c _ _).mpr ⟨v, rfl, hA.L_all v⟩

/-- `firstN r n` holds when the first `n` letters form a word of `r`. -/
theorem L_firstN (hA : A.Sound) (r : R) (n : Nat) (t : List σ) :
    A.L (A.firstN r n) t ↔ A.L r (t.take n) := by
  rw [ReAlg.firstN, hA.L_join, hA.L_meet, hA.L_lengthBounded, hA.L_cat]
  constructor
  · rintro (⟨hr, -, ht⟩ | ⟨w1, w2, rfl, h1, -⟩)
    · rwa [List.take_of_length_le (by omega)]
    · rw [hA.L_meet, hA.L_lengthBounded] at h1
      obtain ⟨hr, h1, h2⟩ := h1
      rwa [List.take_left' (by omega)]
  · intro h
    by_cases hn : t.length < n
    · rw [List.take_of_length_le (by omega)] at h
      exact Or.inl ⟨h, by omega, by omega⟩
    · refine Or.inr ⟨t.take n, t.drop n, (List.take_append_drop n t).symm, ?_, hA.L_all _⟩
      rw [hA.L_meet, hA.L_lengthBounded, List.length_take]
      exact ⟨h, by omega, by omega⟩

/-! The languages of the regexes of `preimage`, for `nr` the nullability of
`r`: each holds for `s` exactly when `r` holds for the term of `s`. -/

variable {r : R} {nr : Bool}

theorem L_charAtPre (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (k : Nat) (w : List σ) :
    A.L (A.charAtPre r k nr) w ↔ A.L r (strAt w k) := by
  rw [ReAlg.charAtPre, hA.L_join, hA.L_cats3, hA.L_cat_len_left, hA.L_first_letter,
    hA.L_ite_empty, hnr, hA.L_lengthBounded, strAt_natCast]
  by_cases hk : k < w.length
  · have hne : w.drop k ≠ [] := by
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

theorem L_lastCharPre (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (w : List σ) :
    A.L (A.lastCharPre r nr) w ↔ A.L r (strAt w ((w.length : Int) - 1)) := by
  rw [ReAlg.lastCharPre, hA.L_join, hA.L_last_letter, hA.L_ite_empty, hnr, hA.L_epsilon]
  rcases List.eq_nil_or_concat w with rfl | ⟨w', a, rfl⟩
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
      · simp at h
    · intro h
      exact Or.inl ⟨w', a, rfl, h⟩

theorem L_cutPre [DecidableEq σ] (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (c : σ) (k : Cut)
    (w : List σ) : A.L (A.cutPre r c nr k) w ↔ A.L r (cutTerm c w k) := by
  cases k
  · rw [ReAlg.cutPre, hA.L_join, hA.L_cut_before, hA.L_ite_empty, hnr, hA.L_avoiding]
    simp only [cutTerm]
    rcases indexOf_single_cases c w with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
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
  · rw [ReAlg.cutPre, hA.L_join, hA.L_cut_through, hA.L_ite_empty, hnr, hA.L_avoiding]
    simp only [cutTerm]
    rcases indexOf_single_cases c w with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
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
  · rw [ReAlg.cutPre, hA.L_join, hA.L_cut_after, hA.L_meet, hA.L_avoiding]
    simp only [cutTerm]
    rcases indexOf_single_cases c w with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
    · rw [hp, substr_eq_of_eq (i' := 0) (n' := w.length) (by omega) (by omega),
        List.drop_zero, List.take_length]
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
  · rw [ReAlg.cutPre, hA.L_join, hA.L_cut_from, hA.L_ite_empty, hnr, hA.L_avoiding]
    simp only [cutTerm]
    rcases indexOf_single_cases c w with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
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

theorem L_dropLastPre (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (k : Nat) (w : List σ) :
    A.L (A.dropLastPre r k nr) w ↔ A.L r (substr w 0 ((w.length : Int) - k)) := by
  rw [ReAlg.dropLastPre, hA.L_join, hA.L_cat_len_right, hA.L_ite_empty, hnr, hA.L_lengthBounded]
  by_cases hk : k ≤ w.length
  · rw [substr_eq_of_eq (i' := 0) (n' := w.length - k) (by omega) (by omega), List.drop_zero]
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

theorem L_dropFirstPre (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (k : Nat) (w : List σ) :
    A.L (A.dropFirstPre r k nr) w ↔ A.L r (substr w k ((w.length : Int) - k)) := by
  rw [ReAlg.dropFirstPre, hA.L_join, hA.L_cat_len_left, hA.L_ite_empty, hnr, hA.L_lengthBounded]
  by_cases hk : k ≤ w.length
  · rw [substr_eq_of_eq (i' := k) (n' := w.length - k) rfl (by omega),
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

/-- `str.substr s k n` for `n = 0`: `ν(r) ? Σ* : ∅`. -/
theorem L_countZero (hA : A.Sound) (hnr : nr = true ↔ A.L r []) (i : Int) (w : List σ) :
    A.L (if nr then A.all else A.empty) w ↔ A.L r (substr w i 0) := by
  rw [hA.L_ite_empty, substr_of_nonpos _ _ (by omega), ← hnr]
  exact and_iff_left (hA.L_all w)

/-- `str.substr s k n` for `0 < n`: the regex of
`str.substr s k (str.len s - k)` for the prefix language `firstN r n`. -/
theorem L_countPre (hA : A.Sound) {n : Nat} {np : Bool}
    (hnp : np = true ↔ A.L (A.firstN r n) []) (k : Nat) (w : List σ) :
    A.L (A.dropFirstPre (A.firstN r n) k np) w ↔ A.L r (substr w k n) := by
  rw [hA.L_dropFirstPre hnp, hA.L_firstN, substr_natCast]
  by_cases hk : k ≤ w.length
  · have h1 : (w.drop k).take (w.length - k) = w.drop k := List.take_of_length_le (by simp)
    rw [substr_eq_of_eq (i' := k) (n' := w.length - k) rfl (by omega), h1]
  · rw [substr_of_nonpos _ _ (by omega), List.drop_eq_nil_of_le (by omega)]

end ReAlg.Sound

/-! ## The oracles of `preimage` -/

/-- What `preimage` asks of the regexes besides building them. Each oracle
gives `none` for a throw. -/
structure PreAlg (R σ : Type) where
  /-- `regular_compiler::nullable`. -/
  nullable? : R → Option Bool
  /-- `regular_compiler::derivative_char`: the derivative by a letter. -/
  dchar? : R → σ → Option R
  /-- `regular_compiler::reverse`, `rw.mk_reverse`. -/
  rev : R → R
  /-- `replace_preimage(r, u, v)` (`regular_compiler::replace_preimage`). -/
  replacePre? : R → List σ → List σ → Option R

/-- The oracles of `P` agree with the languages of `A`. -/
structure PreAlg.Sound {R σ : Type} [DecidableEq σ] (P : PreAlg R σ) (A : ReAlg R σ) :
    Prop where
  nullable_sound : ∀ {r b}, P.nullable? r = some b → (b = true ↔ A.L r [])
  dchar_sound : ∀ {r c r'}, P.dchar? r c = some r' → ∀ w, A.L r' w ↔ A.L r (c :: w)
  rev_sound : ∀ r w, A.L (P.rev r) w ↔ A.L r w.reverse
  replace_sound : ∀ {r u v r'}, P.replacePre? r u v = some r' →
    ∀ w, A.L r' w ↔ A.L r (replace w u v)

/-- A sound derivative by a letter lifts to words:
`regular_compiler::derivative`. -/
theorem PreAlg.Sound.foldlM_dchar {R σ : Type} [DecidableEq σ] {P : PreAlg R σ}
    {A : ReAlg R σ} (hP : P.Sound A) :
    ∀ (v : List σ) (r r' : R), v.foldlM P.dchar? r = some r' → ∀ w, A.L r' w ↔ A.L r (v ++ w)
  | [], r, r', h, w => by
    cases h
    exact Iff.rfl
  | c :: v, r, r', h, w => by
    rw [List.foldlM_cons] at h
    cases hc : P.dchar? r c with
    | none => simp [hc] at h
    | some r1 =>
      rw [hc] at h
      rw [foldlM_dchar hP v r1 r' h w, hP.dchar_sound hc]
      exact Iff.rfl

/-- What `preimage` asks of the terms besides `NOps`. -/
structure PreOps (E : Type) where
  /-- `u.str.is_at`: `str.at s i`. -/
  isAt? : E → Option (E × E)
  /-- The `th_rewriter` of `preimage`, which simplifies `str.len s`. -/
  thSimp : E → E

/-- The oracles of `Q` agree with the values `val` of the terms. -/
structure PreOps.Sound {E R σ Ω : Type} (Q : PreOps E) (O : NOps E R σ) (val : E → Val σ Ω) :
    Prop where
  at_sort : ∀ {t s i}, Q.isAt? t = some (s, i) → O.isStr t = O.isStr s ∧ O.isInt i = true
  at_val : ∀ {t s i}, Q.isAt? t = some (s, i) → O.isStr s = true →
    (val t).word = strAt (val s).word (val i).num
  simp_sort : ∀ e, O.isInt (Q.thSimp e) = O.isInt e
  simp_val : ∀ e, val (Q.thSimp e) = val e

/-! ## Words of terms -/

theorem substr_nil {σ : Type} (i n : Int) : substr ([] : List σ) i n = [] := by
  unfold substr
  split <;> simp

theorem strAt_nil {σ : Type} (i : Int) : strAt ([] : List σ) i = [] := substr_nil i 1

theorem cutTerm_nil {σ : Type} [DecidableEq σ] (c : σ) (k : Cut) :
    cutTerm c ([] : List σ) k = [] := by
  cases k <;> exact substr_nil _ _

namespace NOps

section Word

variable {E R σ Ω : Type} (O : NOps E R σ)

/-- The word of a term: the word of its value for a string, and `ε` for the
terms of the other sorts. -/
def word (val : E → Val σ Ω) (e : E) : List σ := if O.isStr e then (val e).word else []

variable {O} {val : E → Val σ Ω}

theorem word_of_str {e : E} (h : O.isStr e = true) : O.word val e = (val e).word :=
  ite_eq_left h

theorem word_of_not_str {e : E} (h : O.isStr e = false) : O.word val e = [] := by
  simp [NOps.word, h]

/-- A term `t` of the sort of `s`, whose word is `f` of the word of `s` when
`s` is a string, for an `f` that keeps `ε`. -/
theorem word_of_sort {t s : E} {f : List σ → List σ} (hsort : O.isStr t = O.isStr s)
    (hf : f [] = []) (hval : O.isStr s = true → (val t).word = f (val s).word) :
    O.word val t = f (O.word val s) := by
  cases hs : O.isStr s
  · rw [word_of_not_str (hsort.trans hs), word_of_not_str hs, hf]
  · rw [word_of_str (hsort.trans hs), word_of_str hs, hval hs]

/-- The membership of `t` in `r` pulls back to the one of `s` in `r'`. -/
theorem pull_of_sort {A : ReAlg R σ} {r r' : R} {t s : E} {f : List σ → List σ}
    (hsort : O.isStr t = O.isStr s) (hf : f [] = [])
    (hval : O.isStr s = true → (val t).word = f (val s).word)
    (hL : ∀ w, A.L r' w ↔ A.L r (f w)) : A.L r' (O.word val s) ↔ A.L r (O.word val t) := by
  rw [word_of_sort hsort hf hval]
  exact hL _

end Word

/-! ## `preimage` -/

section Pre

variable {E R σ : Type} (O : NOps E R σ)

/-- `str.replace s u v` with the literals `u` and `v`. -/
def replaceLits? (t : E) : Option (E × List σ × List σ) :=
  match O.view t with
  | .replace s u v =>
    match O.lit? u, O.lit? v with
    | some nu, some nv => some (s, nu, nv)
    | _, _ => none
  | _ => none

/-- `str.substr s k n` for a numeral `n`. -/
def preCount (A : ReAlg R σ) (P : PreAlg R σ) (s : E) (k : Nat) (n : E) (r : R) :
    Option (Option (E × R)) :=
  match O.num? n with
  | some cnt =>
    if 0 ≤ cnt ∧ cnt ≤ 64 then
      if cnt = 0 then (P.nullable? r).map fun nr => some (s, if nr then A.all else A.empty)
      else
        (P.nullable? (A.firstN r cnt.toNat)).map fun np =>
          some (s, A.dropFirstPre (A.firstN r cnt.toNat) k np)
    else some none
  | none => some none

/-- `a0 ++ a1` with a literal `a0` or `a1`. -/
def preConcat (P : PreAlg R σ) (a0 a1 : E) (r : R) : Option (Option (E × R)) :=
  match O.lit? a0 with
  | some u => (u.foldlM P.dchar? r).map fun d => some (a1, d)
  | none =>
    match O.lit? a1 with
    | some u => (u.reverse.foldlM P.dchar? (P.rev r)).map fun d => some (a0, P.rev d)
    | none => some none

variable [DecidableEq E]

/-- `str.at s i` when `i` is not a numeral up to 64. -/
def preLast (A : ReAlg R σ) (P : PreAlg R σ) (aff : E → Option (AffineForm E)) (s i : E)
    (r : R) : Option (Option (E × R)) :=
  match aff i with
  | none => none
  | some l =>
    if l.terms = [(O.mkLen s, 1)] ∧ l.const = -1 then
      (P.nullable? r).map fun nr => some (s, A.lastCharPre r nr)
    else some none

/-- `str.at s i` in `preimage`. -/
def preAt (A : ReAlg R σ) (P : PreAlg R σ) (aff : E → Option (AffineForm E)) (s i : E)
    (r : R) : Option (Option (E × R)) :=
  match O.num? i with
  | some v =>
    if 0 ≤ v ∧ v ≤ 64 then (P.nullable? r).map fun nr => some (s, A.charAtPre r v.toNat nr)
    else O.preLast A P aff s i r
  | none => O.preLast A P aff s i r

/-- `sum == affine(slen)`, and again after `th_rewriter` simplifies `slen`. -/
def tailTest (Q : PreOps E) (aff : E → Option (AffineForm E)) (s : E) (sum : AffineForm E) :
    Option Bool :=
  match aff (O.mkLen s) with
  | none => none
  | some ls =>
    if sum.Same ls then some true
    else (aff (Q.thSimp (O.mkLen s))).map fun ls' => decide (sum.Same ls')

/-- `str.substr s b n` at a numeral offset `b`, where `l` is the sum of `n`. -/
def preOffset (A : ReAlg R σ) (P : PreAlg R σ) (Q : PreOps E) (aff : E → Option (AffineForm E))
    (s b n : E) (l : AffineForm E) (r : R) : Option (Option (E × R)) :=
  match O.num? b with
  | some v =>
    if 0 ≤ v ∧ v ≤ 64 then
      match aff b with
      | none => none
      | some lb =>
        match O.tailTest Q aff s (l.add lb 1) with
        | none => none
        | some true => (P.nullable? r).map fun nr => some (s, A.dropFirstPre r v.toNat nr)
        | some false => O.preCount A P s v.toNat n r
    else some none
  | none => some none

/-- `str.substr s b n` in `preimage`, for the extract `t`. -/
def preExtract (A : ReAlg R σ) (P : PreAlg R σ) (Q : PreOps E)
    (aff : E → Option (AffineForm E)) (t s b n : E) (r : R) : Option (Option (E × R)) :=
  match O.firstCut aff t with
  | none => none
  | some (some (k, _, c)) => (P.nullable? r).map fun nr => some (s, A.cutPre r c nr k)
  | some none =>
    match aff n with
    | none => none
    | some l =>
      if O.num? b = some 0 ∧ l.terms = [(O.mkLen s, 1)] ∧ l.const ≤ 0 ∧ -64 ≤ l.const then
        (P.nullable? r).map fun nr => some (s, A.dropLastPre r (-l.const).toNat nr)
      else O.preOffset A P Q aff s b n l r

/-- `regular_compiler::preimage`: `some (some (s, r'))` when it pulls
`t ∈ r` back to `s ∈ r'`, `some none` for `false`, and `none` for a
throw. -/
def preimage (A : ReAlg R σ) (P : PreAlg R σ) (Q : PreOps E) (aff : E → Option (AffineForm E))
    (t : E) (r : R) : Option (Option (E × R)) :=
  match O.replaceLits? t with
  | some (s, u, v) => (P.replacePre? r u v).map fun r' => some (s, r')
  | none =>
    match Q.isAt? t with
    | some (s, i) => O.preAt A P aff s i r
    | none =>
      match O.view t with
      | .extract s b n => O.preExtract A P Q aff t s b n r
      | .concat [a0, a1] => O.preConcat P a0 a1 r
      | _ => some none

end Pre

section Sound

variable {E R σ Ω : Type} [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ} {P : PreAlg R σ}
  {val : E → Val σ Ω}

theorem replaceLits_sound (hO : O.Sound A val) {t s : E} {u v : List σ}
    (h : O.replaceLits? t = some (s, u, v)) : O.word val t = replace (O.word val s) u v := by
  unfold replaceLits? at h
  split at h
  · rename_i s₁ u₁ v₁ hv
    split at h
    · rename_i nu nv hu hv'
      obtain ⟨huS, hu2⟩ := hO.lit_val hu
      obtain ⟨-, hv2⟩ := hO.lit_val hv'
      have hu3 : (val u₁).word = nu := congrArg Val.word hu2
      have hv3 : (val v₁).word = nv := congrArg Val.word hv2
      obtain ⟨hsS, -, htS⟩ := hO.replace_sort hv
      have key : O.word val t = replace (O.word val s₁) nu nv := by
        rw [word_of_str (htS.trans huS), word_of_str (hsS.trans huS), hO.replace_val hv huS,
          hu3, hv3]
      cases h
      exact key
    · cases h
  · cases h

theorem preCount_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A) {t s b n p : E}
    {r r' : R} {k : Nat} (hv : O.view t = .extract s b n) (hk : (val b).num = k)
    (h : O.preCount A P s k n r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  obtain ⟨-, hnI, hsort⟩ := hO.extract_sort hv
  unfold preCount at h
  split at h
  · rename_i cnt hcnt
    have hn : (val n).num = cnt := congrArg Val.num (hO.num_val hcnt hnI)
    split at h
    · rename_i hb
      split at h
      · rename_i h0
        obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
        have hf : O.isStr s = true → (val t).word = substr (val s).word (k : Int) 0 := by
          intro hs
          rw [hO.extract_val hv hs, hk, hn, h0]
        have key : A.L (if nr then A.all else A.empty) (O.word val s) ↔ A.L r (O.word val t) :=
          pull_of_sort (f := fun w => substr w (k : Int) 0) hsort (substr_nil _ _) hf
            (hA.L_countZero (hP.nullable_sound hnr) k)
        cases he
        exact key
      · obtain ⟨np, hnp, he⟩ := Option.map_eq_some_iff.mp h
        have hf : O.isStr s = true →
            (val t).word = substr (val s).word (k : Int) ((cnt.toNat : Nat) : Int) := by
          intro hs
          rw [hO.extract_val hv hs, hk, hn, Int.toNat_of_nonneg hb.1]
        have key : A.L (A.dropFirstPre (A.firstN r cnt.toNat) k np) (O.word val s) ↔
            A.L r (O.word val t) :=
          pull_of_sort (f := fun w => substr w (k : Int) ((cnt.toNat : Nat) : Int)) hsort
            (substr_nil _ _) hf (hA.L_countPre (hP.nullable_sound hnp) k)
        cases he
        exact key
    · cases h
  · cases h

theorem preConcat_sound (hO : O.Sound A val) (hP : P.Sound A) {t a0 a1 p : E} {r r' : R}
    (hv : O.view t = .concat [a0, a1]) (h : O.preConcat P a0 a1 r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  have hsort := hO.concat_sort hv
  have h0 : O.isStr a0 = O.isStr t := hsort a0 (by simp)
  have h1 : O.isStr a1 = O.isStr t := hsort a1 (by simp)
  have hcat : O.isStr t = true → (val t).word = (val a0).word ++ (val a1).word := by
    intro ht
    rw [hO.concat_val hv ht]
    simp
  unfold preConcat at h
  split at h
  · rename_i u hu
    obtain ⟨huS, hu2⟩ := hO.lit_val hu
    have hu3 : (val a0).word = u := congrArg Val.word hu2
    have htS : O.isStr t = true := h0.symm.trans huS
    obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp h
    have key : A.L d (O.word val a1) ↔ A.L r (O.word val t) := by
      rw [word_of_str (h1.trans htS), word_of_str htS, hcat htS, hu3]
      exact hP.foldlM_dchar u r d hd _
    cases he
    exact key
  · split at h
    · rename_i u hu
      obtain ⟨huS, hu2⟩ := hO.lit_val hu
      have hu3 : (val a1).word = u := congrArg Val.word hu2
      have htS : O.isStr t = true := h1.symm.trans huS
      obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp h
      have key : A.L (P.rev d) (O.word val a0) ↔ A.L r (O.word val t) := by
        rw [word_of_str (h0.trans htS), word_of_str htS, hcat htS, hu3, hP.rev_sound,
          hP.foldlM_dchar u.reverse (P.rev r) d hd, hP.rev_sound]
        simp only [List.reverse_append, List.reverse_reverse]
      cases he
      exact key
    · cases h

theorem replaceLits_sort (hO : O.Sound A val) {t s : E} {u v : List σ}
    (h : O.replaceLits? t = some (s, u, v)) : O.isStr s = O.isStr t := by
  unfold replaceLits? at h
  split at h
  · rename_i hv
    split at h
    · cases h
      obtain ⟨hsS, -, htS⟩ := hO.replace_sort hv
      exact hsS.trans htS.symm
    · cases h
  · cases h

omit [DecidableEq σ] in
theorem preCount_src {s n p : E} {k : Nat} {r r' : R}
    (h : O.preCount A P s k n r = some (some (p, r'))) : p = s := by
  unfold preCount at h
  split at h
  · split at h
    · split at h
      · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rfl
      · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rfl
    · cases h
  · cases h

theorem preConcat_sort (hO : O.Sound A val) {t a0 a1 p : E} {r r' : R}
    (hv : O.view t = .concat [a0, a1]) (h : O.preConcat P a0 a1 r = some (some (p, r'))) :
    O.isStr p = O.isStr t := by
  have hsort := hO.concat_sort hv
  unfold preConcat at h
  split at h
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact hsort a1 (by simp)
  · split at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact hsort a0 (by simp)
    · cases h

variable [DecidableEq E] {Q : PreOps E} {aff : E → Option (AffineForm E)}

theorem preLast_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (haff : O.AffSound val aff) {t s i p : E} {r r' : R} (hsort : O.isStr t = O.isStr s)
    (hiI : O.isInt i = true)
    (hval : O.isStr s = true → (val t).word = strAt (val s).word (val i).num)
    (h : O.preLast A P aff s i r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  unfold preLast at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · rename_i hc
      obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
      have hi : (val i).num = (val (O.mkLen s)).num + l.const :=
        (haff hl hiI).2.trans (AffineForm.value_single hc.1 _)
      have hf : O.isStr s = true →
          (val t).word = strAt (val s).word (((val s).word.length : Int) - 1) := by
        intro hs
        have hlen := (hO.mkLen_val s).2 hs
        have hi' : (val i).num = ((val s).word.length : Int) - 1 := by
          have := hc.2
          omega
        rw [hval hs, hi']
      have key : A.L (A.lastCharPre r nr) (O.word val s) ↔ A.L r (O.word val t) :=
        pull_of_sort (f := fun w => strAt w ((w.length : Int) - 1)) hsort (strAt_nil _) hf
          (hA.L_lastCharPre (hP.nullable_sound hnr))
      cases he
      exact key
    · cases h

theorem preAt_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A) (hQ : Q.Sound O val)
    (haff : O.AffSound val aff) {t s i p : E} {r r' : R} (hat : Q.isAt? t = some (s, i))
    (h : O.preAt A P aff s i r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  obtain ⟨hsort, hiI⟩ := hQ.at_sort hat
  have hval := hQ.at_val hat
  unfold preAt at h
  split at h
  · rename_i v hv
    split at h
    · rename_i hb
      obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
      have hv' : (val i).num = v := congrArg Val.num (hO.num_val hv hiI)
      have hf : O.isStr s = true →
          (val t).word = strAt (val s).word ((v.toNat : Nat) : Int) := by
        intro hs
        rw [hval hs, hv', Int.toNat_of_nonneg hb.1]
      have key : A.L (A.charAtPre r v.toNat nr) (O.word val s) ↔ A.L r (O.word val t) :=
        pull_of_sort (f := fun w => strAt w ((v.toNat : Nat) : Int)) hsort (strAt_nil _) hf
          (hA.L_charAtPre (hP.nullable_sound hnr) v.toNat)
      cases he
      exact key
    · exact preLast_sound hO hA hP haff hsort hiI hval h
  · exact preLast_sound hO hA hP haff hsort hiI hval h

/-- When `tailTest` holds, the sum has the value of `str.len s`. -/
theorem tailTest_sound (hO : O.Sound A val) (hQ : Q.Sound O val) (haff : O.AffSound val aff)
    {s : E} {sum : AffineForm E} (hs : O.isStr s = true)
    (h : O.tailTest Q aff s sum = some true) :
    sum.value (fun x => (val x).num) = ((val s).word.length : Int) := by
  have hlen := hO.mkLen_val s
  unfold tailTest at h
  split at h
  · cases h
  · rename_i ls hls
    split at h
    · rename_i hsame
      rw [AffineForm.value_same hsame, ← (haff hls hlen.1).2, hlen.2 hs]
    · obtain ⟨ls', hls', he⟩ := Option.map_eq_some_iff.mp h
      have hsame : sum.Same ls' := of_decide_eq_true he
      have hI : O.isInt (Q.thSimp (O.mkLen s)) = true := (hQ.simp_sort _).trans hlen.1
      rw [AffineForm.value_same hsame, ← (haff hls' hI).2, hQ.simp_val, hlen.2 hs]

theorem preOffset_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (hQ : Q.Sound O val) (haff : O.AffSound val aff) {t s b n p : E} {r r' : R}
    {l : AffineForm E} (hv : O.view t = .extract s b n)
    (hl : (val n).num = l.value fun x => (val x).num)
    (h : O.preOffset A P Q aff s b n l r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  obtain ⟨hbI, -, hsort⟩ := hO.extract_sort hv
  unfold preOffset at h
  split at h
  · rename_i v hbv
    have hb' : (val b).num = v := congrArg Val.num (hO.num_val hbv hbI)
    split at h
    · rename_i hrange
      have hk : (val b).num = ((v.toNat : Nat) : Int) := by
        rw [hb', Int.toNat_of_nonneg hrange.1]
      split at h
      · cases h
      · rename_i lb hlb
        split at h
        · cases h
        · rename_i htail
          obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
          have hf : O.isStr s = true → (val t).word =
              substr (val s).word ((v.toNat : Nat) : Int)
                (((val s).word.length : Int) - ((v.toNat : Nat) : Int)) := by
            intro hs
            have hsum := tailTest_sound hO hQ haff hs htail
            rw [AffineForm.value_add, ← hl, ← (haff hlb hbI).2] at hsum
            have hn : (val n).num = ((val s).word.length : Int) - ((v.toNat : Nat) : Int) := by
              omega
            rw [hO.extract_val hv hs, hk, hn]
          have key : A.L (A.dropFirstPre r v.toNat nr) (O.word val s) ↔
              A.L r (O.word val t) :=
            pull_of_sort (f := fun w => substr w ((v.toNat : Nat) : Int)
                ((w.length : Int) - ((v.toNat : Nat) : Int))) hsort (substr_nil _ _) hf
              (hA.L_dropFirstPre (hP.nullable_sound hnr) v.toNat)
          cases he
          exact key
        · exact preCount_sound hO hA hP hv hk h
    · cases h
  · cases h

omit [DecidableEq σ] in
/-- The source of the cut that `first_cut` reads is the source of the
extract. -/
theorem firstCut_src {t s b n s' : E} {k : Cut} {c : σ} (hv : O.view t = .extract s b n)
    (h : O.firstCut aff t = some (some (k, s', c))) : s' = s := by
  unfold firstCut at h
  split at h
  · rename_i s₁ b₁ n₁ hv₁
    rw [hv] at hv₁
    cases hv₁
    split at h
    · split at h
      · cases h
        rfl
      · cases h
      · cases h
    · cases h
  · cases h

theorem preExtract_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (hQ : Q.Sound O val) (haff : O.AffSound val aff) {t s b n p : E} {r r' : R}
    (hv : O.view t = .extract s b n)
    (h : O.preExtract A P Q aff t s b n r = some (some (p, r'))) :
    A.L r' (O.word val p) ↔ A.L r (O.word val t) := by
  obtain ⟨hbI, hnI, hsort⟩ := hO.extract_sort hv
  unfold preExtract at h
  split at h
  · cases h
  · rename_i k s' c hcut
    obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
    have hs' := firstCut_src hv hcut
    obtain ⟨-, hval⟩ := NOps.firstCut_sound hO haff hcut
    rw [hs'] at hval
    have hf : O.isStr s = true → (val t).word = cutTerm c (val s).word k :=
      fun _ => congrArg Val.word hval
    have key : A.L (A.cutPre r c nr k) (O.word val s) ↔ A.L r (O.word val t) :=
      pull_of_sort (f := fun w => cutTerm c w k) hsort (cutTerm_nil c k) hf
        (hA.L_cutPre (hP.nullable_sound hnr) c k)
    cases he
    exact key
  · split at h
    · cases h
    · rename_i l hln
      split at h
      · rename_i hc
        obtain ⟨hb0, hterms, hle, -⟩ := hc
        obtain ⟨nr, hnr, he⟩ := Option.map_eq_some_iff.mp h
        have hb : (val b).num = 0 := congrArg Val.num (hO.num_val hb0 hbI)
        have hn : (val n).num = (val (O.mkLen s)).num + l.const :=
          (haff hln hnI).2.trans (AffineForm.value_single hterms _)
        have hf : O.isStr s = true → (val t).word =
            substr (val s).word 0
              (((val s).word.length : Int) - (((-l.const).toNat : Nat) : Int)) := by
          intro hs
          have hlen := (hO.mkLen_val s).2 hs
          have hk : (((-l.const).toNat : Nat) : Int) = -l.const :=
            Int.toNat_of_nonneg (by omega)
          have hn' : (val n).num =
              ((val s).word.length : Int) - (((-l.const).toNat : Nat) : Int) := by
            omega
          rw [hO.extract_val hv hs, hb, hn']
        have key : A.L (A.dropLastPre r (-l.const).toNat nr) (O.word val s) ↔
            A.L r (O.word val t) :=
          pull_of_sort
            (f := fun w => substr w 0 ((w.length : Int) - (((-l.const).toNat : Nat) : Int)))
            hsort (substr_nil _ _) hf
            (hA.L_dropLastPre (hP.nullable_sound hnr) (-l.const).toNat)
        cases he
        exact key
      · exact preOffset_sound hO hA hP hQ haff hv (haff hln hnI).2 h

/-- `preimage` is sound: when it pulls `t ∈ r` back to `s ∈ r'`, the word of
`s` is in `r'` exactly when the word of `t` is in `r`. -/
theorem preimage_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (hQ : Q.Sound O val) (haff : O.AffSound val aff) {t s : E} {r r' : R}
    (h : O.preimage A P Q aff t r = some (some (s, r'))) :
    A.L r' (O.word val s) ↔ A.L r (O.word val t) := by
  unfold preimage at h
  split at h
  · rename_i s₁ u v hrl
    obtain ⟨r₁, hr, he⟩ := Option.map_eq_some_iff.mp h
    have key : A.L r₁ (O.word val s₁) ↔ A.L r (O.word val t) := by
      rw [replaceLits_sound hO hrl]
      exact hP.replace_sound hr _
    cases he
    exact key
  · split at h
    · rename_i s₁ i hat
      exact preAt_sound hO hA hP hQ haff hat h
    · split at h
      · rename_i s₁ b n hv
        exact preExtract_sound hO hA hP hQ haff hv h
      · rename_i a0 a1 hv
        exact preConcat_sound hO hP hv h
      · cases h

/-- `preimage` meets `Builders.Sound.pre_sound` in a model whose strings have
the words `O.word val`. -/
theorem preimage_pre_sound (hO : O.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (hQ : Q.Sound O val) (haff : O.AffSound val aff) {M : Model E σ}
    (hM : ∀ e, M.str e = O.word val e) {t s : E} {r r' : R}
    (h : O.preimage A P Q aff t r = some (some (s, r'))) :
    A.L r' (M.str s) ↔ A.L r (M.str t) := by
  rw [hM, hM]
  exact preimage_sound hO hA hP hQ haff h

omit [DecidableEq σ] in
theorem preLast_src {s i p : E} {r r' : R}
    (h : O.preLast A P aff s i r = some (some (p, r'))) : p = s := by
  unfold preLast at h
  split at h
  · cases h
  · split at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rfl
    · cases h

omit [DecidableEq σ] in
theorem preAt_src {s i p : E} {r r' : R}
    (h : O.preAt A P aff s i r = some (some (p, r'))) : p = s := by
  unfold preAt at h
  split at h
  · split at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rfl
    · exact preLast_src h
  · exact preLast_src h

omit [DecidableEq σ] in
theorem preOffset_src {s b n p : E} {l : AffineForm E} {r r' : R}
    (h : O.preOffset A P Q aff s b n l r = some (some (p, r'))) : p = s := by
  unfold preOffset at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          rfl
        · exact preCount_src h
    · cases h
  · cases h

omit [DecidableEq σ] in
theorem preExtract_src {t s b n p : E} {r r' : R}
    (h : O.preExtract A P Q aff t s b n r = some (some (p, r'))) : p = s := by
  unfold preExtract at h
  split at h
  · cases h
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rfl
  · split at h
    · cases h
    · split at h
      · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rfl
      · exact preOffset_src h

/-- `preimage` pulls a term back to one of its sort, so a string to a string,
as `Builders.Sound.pre_str` asks. -/
theorem preimage_sort (hO : O.Sound A val) (hQ : Q.Sound O val) {t s : E} {r r' : R}
    (h : O.preimage A P Q aff t r = some (some (s, r'))) : O.isStr s = O.isStr t := by
  unfold preimage at h
  split at h
  · rename_i hrl
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact replaceLits_sort hO hrl
  · split at h
    · rename_i hat
      rw [preAt_src h]
      exact (hQ.at_sort hat).1.symm
    · split at h
      · rename_i hv
        rw [preExtract_src h]
        exact (hO.extract_sort hv).2.2.symm
      · rename_i hv
        exact preConcat_sort hO hv h
      · cases h

end Sound

end NOps

/-! ## The regexes of Z3 -/

section ZREPre

variable {α σ : Type} [EBA α σ] [DecidableEq α] [DecidableEq σ]

/-- The oracles of `preimage` on `ZRE`, where `single c` is the class of the
one letter `c` and `known` is the memo `occurrence_languages`. -/
def zrePre (single : σ → α) (known : Known α σ) : PreAlg (ZRE α σ) σ where
  nullable? r := some r.nullable
  dchar? := ZRE.dchar
  rev := ZRE.rev
  replacePre? r u v := replacePre ZRE.dchar single known u v r

theorem zrePre_sound {single : σ → α} {known : Known α σ}
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) (hknown : KnownSound known) :
    (zrePre single known).Sound (zreAlg single) where
  nullable_sound h := by
    cases h
    exact ZRE.nullable_iff _
  dchar_sound h w := ZRE.dchar_correct h w
  rev_sound r w := ZRE.L_rev r w
  replace_sound h w := replacePre_dchar_correct hsingle hknown h w

end ZREPre

/-- `preimage_sound` for the regexes of Z3. -/
theorem preimage_sound_range {E Ω : Type} [DecidableEq E] {maxChar : Nat}
    {O : NOps E (ZRE (RangePred maxChar) (Alphabet maxChar)) (Alphabet maxChar)}
    {Q : PreOps E} {val : E → Val (Alphabet maxChar) Ω} {aff : E → Option (AffineForm E)}
    {known : Known (RangePred maxChar) (Alphabet maxChar)}
    (hO : O.Sound (zreAlg (rangeSingle maxChar)) val) (hQ : Q.Sound O val)
    (haff : O.AffSound val aff) (hknown : KnownSound known) {t s : E}
    {r r' : ZRE (RangePred maxChar) (Alphabet maxChar)}
    (h : O.preimage (zreAlg (rangeSingle maxChar)) (zrePre (rangeSingle maxChar) known) Q aff
      t r = some (some (s, r'))) :
    r'.L (O.word val s) ↔ r.L (O.word val t) :=
  NOps.preimage_sound hO (rangeAlg_sound maxChar)
    (zrePre_sound (rangeSingle_correct maxChar) hknown) hQ haff h

end Z3SeqProofs.SeqRegular.Compiler
