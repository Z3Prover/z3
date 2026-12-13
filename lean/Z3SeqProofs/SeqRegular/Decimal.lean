import Z3SeqProofs.SeqRegular.Normalize

/-
`regular_compiler::decimal_comparison`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) rewrites a comparison of
`str.to_int s` with a number `b` into the membership of `s` in a regular
language, `decimal_language(op, b)` (`regular_compiler::decimal_language`).
This file defines `str.to_int` and proves that these languages are right: the
words of `decimal_language(op, b)` are the words `w` with `str.to_int w ⋈ b`
(`L_decimalLanguage`).

* `CmpKind` is `regular_compiler::comparison_kind`, the comparisons `⋈`.
* `Digits` gives the digits of the alphabet, the letters `'0' + d` for
  `d < 10` (`Digits.ascii` for the codes `48` to `57` of Z3). `Digits.toInt`
  is `str.to_int`: the number that a word of digits writes, and `-1` for the
  other words, among them `ε`. `decVal` is the number that a list of digits
  writes, and `decText` is `to_string`, the text of a natural number.
* `decimal_range(lo, hi)` (`regular_compiler::decimal_range`) is the oracle
  `DOps.range`, which has the language of `re.range` (`DOps.RangeL`).
* `decimal_greater(t)` (`regular_compiler::decimal_greater`) is
  `DOps.decimalGreater`. Its words are zeros, and then either a word of the
  length of the text of `t` that writes a greater number (`greaterRE`), or a
  longer word that does not start with `0`. These are the words that
  `str.to_int` reads as a number greater than `t` (`L_decimalGreater`).
* `decimal_language(op, b)` is `DOps.decimalLanguage`. Let `valid` be the
  nonempty words of digits, the words that `str.to_int` reads as a number
  (`L_valid`). For a negative `b` the language is empty, all words, `valid`
  or the complement of `valid` (`negLanguage`). For `=` and `≠` it is the
  text of `b` with zeros in front (`ReAlg.numeral`, `L_numeral`), or the
  complement of that. For the orders it is `valid` or `decimal_greater` of
  `b` or of `b - 1`, or the complement of one of these.
* The memo `regular_compiler::decimal_languages` keeps the languages that
  `decimal_language` builds (its memo lookup and its final `emplace`).
  `LangMemo` says that each of them is the one that `decimalLanguage` builds
  for its key, and `LangMemo.insert` that the insertion by `emplace` keeps it
  so. With such a memo, `decimal_language` answers as `decimalLanguage` does
  (`decimalLanguageMemo_eq`), so the model can leave the memo out.

`DL r S` says that the language of `r` is the words of the lists of digits
with `S`, and the `DL_*` lemmas give the languages of the builders in these
terms. `DOps` also gives what `decimal_comparison` asks of the terms besides
`NOps`. The languages only need its ranges.

What the model leaves out:

* The step budget and the cancellation checks (`regular_compiler::tick`)
  only make the rewrite fail, so the model has none of them.
  `regular_compiler::keep` only keeps terms alive.
* The bounds are rationals in the C++, but `decimal_comparison` only gives
  integers to `decimal_language` (it rounds `bound` with `floor` or `ceil`,
  or gives up), so `Int` stands for them. `decimal_greater` gets natural
  numbers (its `SASSERT`).
* `to_string` (`mpq_manager::to_string` in `src/util/mpq.cpp`, and
  `mpz_manager::to_string` and `mpz_manager::display` in `src/util/mpz.cpp`)
  writes an integer in decimal, with a `-` in front of a negative one. Only
  natural numbers are written here, and `decText` writes them. A text of
  more than 4096 digits throws (in `decimal_greater`, and in the case of `=`
  and `≠` of `decimal_language`), which the model gives as `none`.
* `zstring` reads a text of digits letter by letter (the constructor
  `zstring::zstring` from a `char const*`, in `src/util/zstring.cpp`), and
  the letter of the digit `d` is `'0' + d` (in `decimal_range`, and the
  letter `exact` in the loop of `decimal_greater`), which is `Dg.digit d`.
* The regex builders (`Atom.lean`) are trusted (`ReAlg.Sound`), and so is
  `re.range` (`DOps.RangeL`).
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Comparisons -/

/-- `regular_compiler::comparison_kind`: the comparisons that
`regular_compiler::comparison_operator` reads. -/
inductive CmpKind where
  | eq
  | ne
  | le
  | ge
  | lt
  | gt
  deriving DecidableEq

namespace CmpKind

/-- `x ⋈ y`. -/
def holds : CmpKind → Int → Int → Prop
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .le, x, y => x ≤ y
  | .ge, x, y => y ≤ x
  | .lt, x, y => x < y
  | .gt, x, y => y < x

/-- `regular_compiler::reverse_comparison`: the comparison with its sides
swapped. -/
def reverse : CmpKind → CmpKind
  | .eq => .eq
  | .ne => .ne
  | .le => .ge
  | .ge => .le
  | .lt => .gt
  | .gt => .lt

/-- The comparison after a coefficient `c` (the `reverse_comparison` call of
`regular_compiler::decimal_comparison`): reversed when `c` is negative. -/
def orient (op : CmpKind) (c : Int) : CmpKind := if c < 0 then op.reverse else op

theorem holds_sub (op : CmpKind) (x y : Int) : op.holds (x - y) 0 ↔ op.holds x y := by
  cases op <;> simp only [holds] <;> omega

end CmpKind

/-! ## Digits -/

/-- The digits of the alphabet: `digit d` is the letter `'0' + d`, and
`value?` reads a letter as a digit. -/
structure Digits (σ : Type) where
  digit : Nat → σ
  value? : σ → Option Nat
  value?_iff : ∀ c d, value? c = some d ↔ d < 10 ∧ digit d = c

/-- The digits of ASCII and Unicode, `48` to `57`. -/
def Digits.ascii : Digits Nat where
  digit d := 48 + d
  value? c := if 48 ≤ c ∧ c < 58 then some (c - 48) else none
  value?_iff c d := by
    show (if 48 ≤ c ∧ c < 58 then some (c - 48) else none) = some d ↔ d < 10 ∧ 48 + d = c
    by_cases h : 48 ≤ c ∧ c < 58
    · rw [ite_eq_left h, Option.some.injEq]
      omega
    · rw [ite_eq_right h]
      exact iff_of_false (fun h' => nomatch h') (by omega)

/-! ## Decimal numerals -/

/-- A list of digits. -/
def Dig (ds : List Nat) : Prop := ∀ d ∈ ds, d < 10

theorem dig_nil : Dig [] := fun _ h => nomatch h

theorem dig_cons {d : Nat} {ds : List Nat} : Dig (d :: ds) ↔ d < 10 ∧ Dig ds :=
  ⟨fun h => ⟨h d List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem d hx)⟩,
    fun ⟨h1, h2⟩ x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h2 x hx⟩

theorem dig_append {as bs : List Nat} : Dig (as ++ bs) ↔ Dig as ∧ Dig bs :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left bs hx),
      fun x hx => h x (List.mem_append_right as hx)⟩,
    fun ⟨h1, h2⟩ x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx⟩

/-- The number that a list of digits writes, the most significant digit
first. -/
def decVal : List Nat → Nat
  | [] => 0
  | d :: ds => d * 10 ^ ds.length + decVal ds

theorem decVal_append_single (ds : List Nat) (d : Nat) :
    decVal (ds ++ [d]) = 10 * decVal ds + d := by
  induction ds with
  | nil => simp [decVal]
  | cons e ds ih =>
    have h : e * 10 ^ (ds.length + 1) = 10 * (e * 10 ^ ds.length) := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ ds.length) 10, Nat.mul_left_comm]
    simp only [List.cons_append, decVal, List.length_append, List.length_singleton, ih, h]
    omega

theorem decVal_lt {ds : List Nat} (h : Dig ds) : decVal ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [decVal]
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := dig_cons.mp h
    have h1 := ih hds
    have h2 : d * 10 ^ ds.length ≤ 9 * 10 ^ ds.length := Nat.mul_le_mul_right _ (by omega)
    simp only [decVal, List.length_cons, Nat.pow_succ]
    omega

theorem pow_le_decVal {d : Nat} (ds : List Nat) (hd : 0 < d) :
    10 ^ ds.length ≤ decVal (d :: ds) := by
  have := Nat.le_mul_of_pos_left (10 ^ ds.length) hd
  simp only [decVal]
  omega

theorem decVal_zeros (k : Nat) (v : List Nat) :
    decVal (List.replicate k 0 ++ v) = decVal v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decVal, Nat.zero_mul, Nat.zero_add, ih]

/-- A list of digits is some zeros and then a list that does not start with
`0`. -/
theorem strip_zeros : ∀ ds : List Nat, ∃ k v, ds = List.replicate k 0 ++ v ∧
    (v = [] ∨ ∃ d v', v = d :: v' ∧ 0 < d)
  | [] => ⟨0, [], rfl, .inl rfl⟩
  | d :: ds => by
    by_cases hd : d = 0
    · obtain ⟨k, v, rfl, hv⟩ := strip_zeros ds
      subst hd
      exact ⟨k + 1, v, rfl, hv⟩
    · exact ⟨0, d :: ds, rfl, .inr ⟨d, ds, rfl, by omega⟩⟩

theorem mul_add_lt_iff {P a b d e : Nat} (ha : a < P) (hb : b < P) :
    d * P + a < e * P + b ↔ (d = e ∧ a < b) ∨ d < e := by
  rcases Nat.lt_trichotomy d e with h | rfl | h
  · have := Nat.mul_le_mul_right P (show d + 1 ≤ e by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right P (show e + 1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Two lists of digits of the same length compare as words: by their first
digits, and then by the rest. -/
theorem decVal_cons_lt_iff {d e : Nat} {ds es : List Nat} (hds : Dig ds) (hes : Dig es)
    (hl : ds.length = es.length) :
    decVal (d :: ds) < decVal (e :: es) ↔ (d = e ∧ decVal ds < decVal es) ∨ d < e := by
  have h1 := decVal_lt hds
  have h2 := decVal_lt hes
  rw [← hl] at h2
  simp only [decVal, ← hl]
  exact mul_add_lt_iff h1 h2

theorem eq_of_decVal_eq : ∀ {xs ys : List Nat}, Dig xs → Dig ys → xs.length = ys.length →
    decVal xs = decVal ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, hx, hy, hl, he => by
    obtain ⟨_, hx2⟩ := dig_cons.mp hx
    obtain ⟨_, hy2⟩ := dig_cons.mp hy
    have hl' : xs.length = ys.length := by simpa using hl
    have hlt := decVal_cons_lt_iff (d := x) (e := y) hx2 hy2 hl'
    have hgt := decVal_cons_lt_iff (d := y) (e := x) hy2 hx2 hl'.symm
    obtain ⟨rfl, h⟩ : x = y ∧ decVal xs = decVal ys := by omega
    rw [eq_of_decVal_eq hx2 hy2 hl' h]

/-- `to_string` of a natural number (`mpq_manager::to_string`,
`mpz_manager::to_string` and `mpz_manager::display`): its decimal digits, the
most significant first. -/
def decText (b : Nat) : List Nat :=
  if _h : b < 10 then [b] else decText (b / 10) ++ [b % 10]
termination_by b
decreasing_by omega

theorem decText_of_lt {b : Nat} (h : b < 10) : decText b = [b] := by
  rw [decText, dite_eq_left h]

theorem decText_of_ge {b : Nat} (h : ¬ b < 10) : decText b = decText (b / 10) ++ [b % 10] := by
  rw [decText, dite_eq_right h]

theorem decText_zero : decText 0 = [0] := decText_of_lt (by decide)

theorem decText_dig (b : Nat) : Dig (decText b) := by
  induction b using decText.induct with
  | case1 b h =>
    rw [decText_of_lt h]
    exact dig_cons.mpr ⟨h, dig_nil⟩
  | case2 b h ih =>
    rw [decText_of_ge h]
    exact dig_append.mpr ⟨ih, dig_cons.mpr ⟨Nat.mod_lt _ (by decide), dig_nil⟩⟩

theorem decVal_decText (b : Nat) : decVal (decText b) = b := by
  induction b using decText.induct with
  | case1 b h =>
    rw [decText_of_lt h]
    simp [decVal]
  | case2 b h ih =>
    rw [decText_of_ge h, decVal_append_single, ih]
    omega

theorem decText_head (b : Nat) : 0 < b → ∃ e es, decText b = e :: es ∧ 0 < e := by
  induction b using decText.induct with
  | case1 b h => exact fun hb => ⟨b, [], decText_of_lt h, hb⟩
  | case2 b h ih =>
    intro _
    obtain ⟨e, es, he, he0⟩ := ih (by omega)
    exact ⟨e, es ++ [b % 10], by rw [decText_of_ge h, he, List.cons_append], he0⟩

theorem decText_ne_nil (b : Nat) : decText b ≠ [] := by
  by_cases h : b < 10
  · rw [decText_of_lt h]
    exact List.cons_ne_nil _ _
  · rw [decText_of_ge h]
    simp

theorem len_eq_of_bounds {x m n : Nat} (h1 : 10 ^ m ≤ x) (h2 : x < 10 ^ (m + 1))
    (h3 : 10 ^ n ≤ x) (h4 : x < 10 ^ (n + 1)) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := Nat.pow_le_pow_right (show 10 > 0 by decide) (show m + 1 ≤ n by omega)
    omega
  · exact h
  · have := Nat.pow_le_pow_right (show 10 > 0 by decide) (show n + 1 ≤ m by omega)
    omega

/-- A list of digits that does not start with `0` is the text of its
number. -/
theorem decText_unique {e : Nat} {v : List Nat} (hv : Dig (e :: v)) (he : 0 < e) :
    decText (decVal (e :: v)) = e :: v := by
  have h1 := pow_le_decVal v he
  have h2 := decVal_lt hv
  have hp : 0 < 10 ^ v.length := Nat.pow_pos (by decide)
  obtain ⟨f, fs, hf, hf0⟩ := decText_head (decVal (e :: v)) (by omega)
  have hfd := decText_dig (decVal (e :: v))
  have hfv := decVal_decText (decVal (e :: v))
  rw [hf] at hfd hfv
  have h3 := pow_le_decVal fs hf0
  have h4 := decVal_lt hfd
  simp only [List.length_cons] at h2 h4
  have hl : v.length = fs.length := len_eq_of_bounds h1 h2 (by omega) (by omega)
  rw [hf]
  exact eq_of_decVal_eq hfd hv (by simp only [List.length_cons, hl]) hfv

/-- A list of digits shorter than the text of `b` writes a smaller number. -/
theorem decText_short {b : Nat} {v : List Nat} (hv : Dig v) (hne : v ≠ [])
    (hl : v.length < (decText b).length) : decVal v < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [decText_zero] at hl
    cases v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hl
  · obtain ⟨e, es, he, he0⟩ := decText_head b hb
    have h1 := pow_le_decVal es he0
    rw [← he, decVal_decText] at h1
    rw [he, List.length_cons] at hl
    have h2 := Nat.pow_le_pow_right (show 10 > 0 by decide) (show v.length ≤ es.length by omega)
    have h3 := decVal_lt hv
    omega

/-! ## `str.to_int` -/

namespace Digits

variable {σ : Type} (Dg : Digits σ)

/-- `str.to_int`: the number that a word of digits writes, and `-1` for the
other words, among them `ε`. -/
def toInt (w : List σ) : Int :=
  match w.mapM Dg.value? with
  | some (d :: ds) => (decVal (d :: ds) : Int)
  | _ => -1

variable {Dg}

theorem mapM_value? : ∀ {w : List σ} {ds : List Nat}, w.mapM Dg.value? = some ds →
    Dig ds ∧ w = ds.map Dg.digit
  | [], ds, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨dig_nil, rfl⟩
  | c :: w, ds, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    obtain ⟨hd10, rfl⟩ := (Dg.value?_iff c d).mp hd
    obtain ⟨h1, rfl⟩ := mapM_value? hds'
    exact ⟨dig_cons.mpr ⟨hd10, h1⟩, rfl⟩

theorem mapM_digit : ∀ {ds : List Nat}, Dig ds → (ds.map Dg.digit).mapM Dg.value? = some ds
  | [], _ => rfl
  | d :: ds, h => by
    obtain ⟨hd, hds⟩ := dig_cons.mp h
    have h1 : Dg.value? (Dg.digit d) = some d := (Dg.value?_iff _ _).mpr ⟨hd, rfl⟩
    simp [List.mapM_cons, h1, mapM_digit hds]

theorem toInt_eq {w : List σ} {ds : List Nat} (h : w.mapM Dg.value? = some ds)
    (hne : ds ≠ []) : Dg.toInt w = decVal ds := by
  unfold toInt
  rw [h]
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds => rfl

theorem toInt_map {ds : List Nat} (h : Dig ds) (hne : ds ≠ []) :
    Dg.toInt (ds.map Dg.digit) = decVal ds :=
  toInt_eq (mapM_digit h) hne

theorem neg_one_le_toInt (w : List σ) : -1 ≤ Dg.toInt w := by
  unfold toInt
  split
  · omega
  · omega

theorem toInt_spec {w : List σ} (h : 0 ≤ Dg.toInt w) :
    ∃ ds, Dig ds ∧ ds ≠ [] ∧ w = ds.map Dg.digit ∧ Dg.toInt w = decVal ds := by
  cases hm : w.mapM Dg.value? with
  | none =>
    have : Dg.toInt w = -1 := by simp only [toInt, hm]
    omega
  | some ds =>
    cases ds with
    | nil =>
      have : Dg.toInt w = -1 := by simp only [toInt, hm]
      omega
    | cons d ds =>
      obtain ⟨h1, h2⟩ := mapM_value? hm
      exact ⟨d :: ds, h1, List.cons_ne_nil _ _, h2, toInt_eq hm (List.cons_ne_nil _ _)⟩

end Digits

/-! ## Decimal languages -/

/-- What `decimal_comparison` and `lower_decimal` ask of the terms besides
`NOps`, and the ranges of digits that `decimal_range` builds. -/
structure DOps (E R σ : Type) where
  /-- `regular_compiler::comparison_operator`: `x ⋈ y`, for the comparisons of
  two arguments whose first argument is an integer. -/
  cmp? : E → Option (CmpKind × E × E)
  /-- `u.str.is_stoi` (the `is_stoi` branch of
  `regular_compiler::decimal_comparison`): the string `s` of `str.to_int s`. -/
  stoi? : E → Option E
  /-- `m.mk_eq`, `a.mk_le`, `a.mk_ge`, `a.mk_lt` and `a.mk_gt`
  (`regular_compiler::comparison`). -/
  mkRel : CmpKind → E → E → E
  /-- `m.mk_false`, `m.mk_true` and `m.mk_bool_val`
  (`regular_compiler::membership`): the formulas `false` and `true`. -/
  boolVal : Bool → E
  /-- `nullable(derivative(r, u))` (the case of a string constant in
  `regular_compiler::membership`): whether the word `u` is in `r`, with `none`
  for a throw. -/
  accepts? : R → List σ → Option Bool
  /-- `decimal_range(lo, hi)` (`regular_compiler::decimal_range`): `re.range`
  from the letter `'0' + lo` to the letter `'0' + hi`. -/
  range : Nat → Nat → R

/-- The ranges of `D` up to `9` have the languages of `re.range`: the digits
from `lo` to `hi`. -/
def DOps.RangeL {E R σ : Type} (D : DOps E R σ) (A : ReAlg R σ) (Dg : Digits σ) : Prop :=
  ∀ {lo hi : Nat}, hi ≤ 9 → ∀ w, A.L (D.range lo hi) w ↔ ∃ d, lo ≤ d ∧ d ≤ hi ∧ w = [Dg.digit d]

/-- The oracles and the builders of `D` agree with the values `val` of the
terms, and the ranges of `D` have the languages of `A`. -/
structure DOps.Sound {E R σ Ω : Type} (D : DOps E R σ) (O : NOps E R σ) (A : ReAlg R σ)
    (Dg : Digits σ) (val : E → Val σ Ω) : Prop where
  cmp_val : ∀ {e op x y}, D.cmp? e = some (op, x, y) →
    O.isInt x = true ∧ O.isInt y = true ∧ val e = .prop (op.holds (val x).num (val y).num)
  stoi_val : ∀ {t s}, D.stoi? t = some s →
    O.isStr s = true ∧ (val t).num = Dg.toInt (val s).word
  stoi_int : ∀ {t s}, D.stoi? t = some s → O.isInt t = true
  mkRel_val : ∀ {op x y}, op ≠ .ne → O.isInt x = true → O.isInt y = true →
    val (D.mkRel op x y) = .prop (op.holds (val x).num (val y).num)
  boolVal_val : ∀ b, val (D.boolVal b) = .prop (b = true)
  accepts_sound : ∀ {r u b}, D.accepts? r u = some b → (b = true ↔ A.L r u)
  range_L : D.RangeL A Dg

/-- The language of `r` is the words of the lists of digits `ds` with
`S ds`. -/
def DL {R σ : Type} (A : ReAlg R σ) (Dg : Digits σ) (r : R) (S : List Nat → Prop) : Prop :=
  ∀ w, A.L r w ↔ ∃ ds, Dig ds ∧ w = ds.map Dg.digit ∧ S ds

namespace ReAlg

variable {R σ : Type} (A : ReAlg R σ) (Dg : Digits σ)

/-- `star(lit("0"))` (`zeros` in `regular_compiler::decimal_greater` and in
`regular_compiler::decimal_language`): zeros. -/
def zeros : R := A.star (A.lit [Dg.digit 0])

/-- `cat(zeros, lit(text))` (the case of `=` and `≠` of
`regular_compiler::decimal_language`): the text of `b` with zeros in front. -/
def numeral (b : Nat) : R := A.cat (A.zeros Dg) (A.lit ((decText b).map Dg.digit))

end ReAlg

section DigitLanguages

variable {R σ : Type} {A : ReAlg R σ} {Dg : Digits σ}

theorem DL.congr {r : R} {S T : List Nat → Prop} (h : DL A Dg r S)
    (hST : ∀ ds, Dig ds → (S ds ↔ T ds)) : DL A Dg r T := by
  intro w
  rw [h w]
  constructor
  · rintro ⟨ds, hd, rfl, hs⟩
    exact ⟨ds, hd, rfl, (hST ds hd).mp hs⟩
  · rintro ⟨ds, hd, rfl, ht⟩
    exact ⟨ds, hd, rfl, (hST ds hd).mpr ht⟩

theorem DL_empty (hA : A.Sound) : DL A Dg A.empty fun _ => False := fun w =>
  iff_of_false (hA.L_empty w) fun ⟨_, _, _, h⟩ => h

theorem DL_epsilon (hA : A.Sound) : DL A Dg A.epsilon fun ds => ds = [] := by
  intro w
  rw [hA.L_epsilon]
  constructor
  · rintro rfl
    exact ⟨[], dig_nil, rfl, rfl⟩
  · rintro ⟨ds, -, rfl, rfl⟩
    rfl

theorem DL_lit (hA : A.Sound) {u : List Nat} (hu : Dig u) :
    DL A Dg (A.lit (u.map Dg.digit)) fun ds => ds = u := by
  intro w
  rw [hA.L_lit]
  constructor
  · rintro rfl
    exact ⟨u, hu, rfl, rfl⟩
  · rintro ⟨ds, -, rfl, rfl⟩
    rfl

theorem DL_cat (hA : A.Sound) {x y : R} {S T : List Nat → Prop} (hx : DL A Dg x S)
    (hy : DL A Dg y T) : DL A Dg (A.cat x y) fun ds => ∃ a b, ds = a ++ b ∧ S a ∧ T b := by
  intro w
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain ⟨a, ha, rfl, hs⟩ := (hx w1).mp h1
    obtain ⟨b, hb, rfl, ht⟩ := (hy w2).mp h2
    exact ⟨a ++ b, dig_append.mpr ⟨ha, hb⟩, List.map_append.symm, a, b, rfl, hs, ht⟩
  · rintro ⟨_, hd, rfl, a, b, rfl, hs, ht⟩
    obtain ⟨ha, hb⟩ := dig_append.mp hd
    exact ⟨a.map Dg.digit, b.map Dg.digit, List.map_append, (hx _).mpr ⟨a, ha, rfl, hs⟩,
      (hy _).mpr ⟨b, hb, rfl, ht⟩⟩

theorem DL_join (hA : A.Sound) {x y : R} {S T : List Nat → Prop} (hx : DL A Dg x S)
    (hy : DL A Dg y T) : DL A Dg (A.join x y) fun ds => S ds ∨ T ds := by
  intro w
  rw [hA.L_join, hx w, hy w]
  constructor
  · rintro (⟨ds, hd, rfl, hs⟩ | ⟨ds, hd, rfl, ht⟩)
    · exact ⟨ds, hd, rfl, .inl hs⟩
    · exact ⟨ds, hd, rfl, .inr ht⟩
  · rintro ⟨ds, hd, rfl, hs | ht⟩
    · exact .inl ⟨ds, hd, rfl, hs⟩
    · exact .inr ⟨ds, hd, rfl, ht⟩

theorem exists_digits {q : Nat → Prop} : ∀ {w : List σ},
    (∀ c ∈ w, ∃ d, d < 10 ∧ c = Dg.digit d ∧ q d) →
      ∃ ds, Dig ds ∧ w = ds.map Dg.digit ∧ ∀ d ∈ ds, q d
  | [], _ => ⟨[], dig_nil, rfl, fun _ h => nomatch h⟩
  | c :: w, h => by
    obtain ⟨d, hd, rfl, hq⟩ := h c List.mem_cons_self
    obtain ⟨ds, hds, rfl, hall⟩ := exists_digits fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    refine ⟨d :: ds, dig_cons.mpr ⟨hd, hds⟩, rfl, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hq
    · exact hall e he

theorem DL_star (hA : A.Sound) {x : R} {q : Nat → Prop}
    (hx : DL A Dg x fun ds => ∃ d, ds = [d] ∧ q d) :
    DL A Dg (A.star x) fun ds => ∀ d ∈ ds, q d := by
  have hP : ∀ v, A.L x v ↔ ∃ c, v = [c] ∧ ∃ d, d < 10 ∧ c = Dg.digit d ∧ q d := by
    intro v
    rw [hx v]
    constructor
    · rintro ⟨_, hd, rfl, d, rfl, hq⟩
      exact ⟨Dg.digit d, rfl, d, hd d List.mem_cons_self, rfl, hq⟩
    · rintro ⟨_, rfl, d, hd, rfl, hq⟩
      exact ⟨[d], dig_cons.mpr ⟨hd, dig_nil⟩, rfl, d, rfl, hq⟩
  intro w
  rw [hA.L_star, starL_letters (q := fun c => ∃ d, d < 10 ∧ c = Dg.digit d ∧ q d) hP]
  constructor
  · exact exists_digits
  · rintro ⟨ds, hds, rfl, hall⟩ c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨d, hds d hd, rfl, hall d hd⟩

theorem DL_zeros (hA : A.Sound) : DL A Dg (A.zeros Dg) fun ds => ∀ d ∈ ds, d = 0 := by
  have h0 : DL A Dg (A.lit ([0].map Dg.digit)) fun ds => ∃ d, ds = [d] ∧ d = 0 :=
    DL.congr (DL_lit hA (dig_cons.mpr ⟨by decide, dig_nil⟩)) fun _ _ =>
      ⟨fun h => ⟨0, h, rfl⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩
  exact DL_star hA h0

theorem eq_zeros {a : List Nat} (h : ∀ d ∈ a, d = 0) : a = List.replicate a.length 0 :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

theorem DL_numeral (hA : A.Sound) (b : Nat) :
    DL A Dg (A.numeral Dg b) fun ds => ds ≠ [] ∧ decVal ds = b := by
  refine DL.congr (DL_cat hA (DL_zeros hA) (DL_lit hA (decText_dig b))) fun ds hd => ?_
  constructor
  · rintro ⟨a, c, rfl, ha, rfl⟩
    refine ⟨fun h => decText_ne_nil b (List.append_eq_nil_iff.mp h).2, ?_⟩
    rw [eq_zeros ha, decVal_zeros, decVal_decText]
  · rintro ⟨hne, rfl⟩
    obtain ⟨k, v, rfl, hv⟩ := strip_zeros ds
    have hvd := (dig_append.mp hd).2
    rcases hv with rfl | ⟨e, v', rfl, he⟩
    · cases k with
      | zero => exact (hne rfl).elim
      | succ k =>
        refine ⟨List.replicate k 0, [0], ?_, fun d hd => List.eq_of_mem_replicate hd, ?_⟩
        · rw [List.append_nil, List.replicate_succ']
        · rw [decVal_zeros, show decVal ([] : List Nat) = 0 from rfl, decText_zero]
    · refine ⟨List.replicate k 0, e :: v', rfl, fun d hd => List.eq_of_mem_replicate hd, ?_⟩
      rw [decVal_zeros, decText_unique hvd he]

theorem DL.toInt {r : R} {S : List Nat → Prop} {P : Int → Prop} (h : DL A Dg r S)
    (hS : ∀ ds, Dig ds → (S ds ↔ ds ≠ [] ∧ P (decVal ds : Int))) (w : List σ) :
    A.L r w ↔ 0 ≤ Dg.toInt w ∧ P (Dg.toInt w) := by
  rw [h w]
  constructor
  · rintro ⟨ds, hd, rfl, hs⟩
    obtain ⟨hne, hp⟩ := (hS ds hd).mp hs
    rw [Digits.toInt_map hd hne]
    exact ⟨by omega, hp⟩
  · rintro ⟨h0, hp⟩
    obtain ⟨ds, hd, hne, rfl, heq⟩ := Digits.toInt_spec h0
    rw [heq] at hp
    exact ⟨ds, hd, rfl, (hS ds hd).mpr ⟨hne, hp⟩⟩

/-- The numeral of `b` with zeros in front: the words that `str.to_int` reads
as `b`. -/
theorem L_numeral (hA : A.Sound) (b : Nat) (w : List σ) :
    A.L (A.numeral Dg b) w ↔ Dg.toInt w = b :=
  (DL.toInt (P := fun x => x = (b : Int)) (DL_numeral hA b)
    (fun _ _ => and_congr_right fun _ => by omega) w).trans (by omega)

end DigitLanguages

namespace DOps

section Defs

variable {E R σ : Type} (D : DOps E R σ) (A : ReAlg R σ) (Dg : Digits σ)

/-- `decimal_range(0, 9)`: the digits. -/
def digits : R := D.range 0 9

/-- `valid` of `regular_compiler::decimal_language`: the words of digits other
than `ε`, `[0-9][0-9]*`. -/
def valid : R := A.cat D.digits (A.star D.digits)

/-- `suffix` of `regular_compiler::decimal_greater` after the digits `t`:
`[0-9]` for each digit of `t`. -/
def suffixRE : List Nat → R
  | [] => A.epsilon
  | _ :: t => A.cat D.digits (suffixRE t)

/-- `greater` of `regular_compiler::decimal_greater` after the digits `t`: the
words of digits of the length of `t` that write a greater number. The loop of
the C++ builds `suffixRE` and `greaterRE` together, from the last digit of
`t`. -/
def greaterRE : List Nat → R
  | [] => A.empty
  | e :: t =>
    if e < 9 then
      A.join (A.cat (A.lit [Dg.digit e]) (greaterRE t)) (A.cat (D.range (e + 1) 9) (D.suffixRE A t))
    else A.cat (A.lit [Dg.digit e]) (greaterRE t)

/-- `regular_compiler::decimal_greater`, with `none` for a throw: the words of
digits that write a number greater than `t`, with zeros in front. -/
def decimalGreater (t : Nat) : Option R :=
  if 4096 < (decText t).length then none
  else some (A.cat (A.zeros Dg) (A.join (D.greaterRE A Dg (decText t))
    (A.cats [D.range 1 9, D.suffixRE A (decText t), A.star D.digits])))

/-- The language of `regular_compiler::decimal_language` for a negative
bound. -/
def negLanguage : CmpKind → Int → R
  | .eq, b => if b = -1 then A.complement (D.valid A) else A.empty
  | .ne, b => if b = -1 then D.valid A else A.all
  | .le, b => if b = -1 then A.complement (D.valid A) else A.empty
  | .lt, _ => A.empty
  | .ge, _ => A.all
  | .gt, b => if b = -1 then D.valid A else A.all

/-- `decimal_language(op, b)` (`regular_compiler::decimal_language`) without
its memo, with `none` for a throw: the words `w` with `str.to_int w ⋈ b`. -/
def decimalLanguage (op : CmpKind) (b : Int) : Option R :=
  if b < 0 then some (D.negLanguage A op b)
  else if op = .eq ∨ op = .ne then
    if 4096 < (decText b.toNat).length then none
    else if op = .ne then some (A.complement (A.numeral Dg b.toNat))
    else some (A.numeral Dg b.toNat)
  else
    (if (op = .ge ∨ op = .lt) ∧ b = 0 then some (D.valid A)
      else D.decimalGreater A Dg (if op = .ge ∨ op = .lt then b - 1 else b).toNat).map
        fun r => if op = .le ∨ op = .lt then A.complement r else r

/-- `decimal_language(op, b)` with the memo
`regular_compiler::decimal_languages`: the language in the memo for `(op, b)`
(the memo lookup of `decimal_language`), or else a new one. -/
def decimalLanguageMemo (memo : CmpKind × Int → Option R) (op : CmpKind) (b : Int) :
    Option R :=
  match memo (op, b) with
  | some r => some r
  | none => D.decimalLanguage A Dg op b

/-- The memo `decimal_languages` is right: each language in it is the one that
`decimal_language` builds for its key. -/
def LangMemo (memo : CmpKind × Int → Option R) : Prop :=
  ∀ {op b r}, memo (op, b) = some r → D.decimalLanguage A Dg op b = some r

end Defs

section Proofs

variable {E R σ : Type} {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ}

theorem DL_range (hR : D.RangeL A Dg) {lo hi : Nat} (h : hi ≤ 9) :
    DL A Dg (D.range lo hi) fun ds => ∃ d, ds = [d] ∧ lo ≤ d ∧ d ≤ hi := by
  intro w
  rw [hR h]
  constructor
  · rintro ⟨d, h1, h2, rfl⟩
    exact ⟨[d], dig_cons.mpr ⟨by omega, dig_nil⟩, rfl, d, rfl, h1, h2⟩
  · rintro ⟨_, -, rfl, d, rfl, h1, h2⟩
    exact ⟨d, h1, h2, rfl⟩

theorem DL_digits (hR : D.RangeL A Dg) :
    DL A Dg D.digits fun ds => ∃ d, ds = [d] ∧ 0 ≤ d ∧ d ≤ 9 :=
  DL_range hR (Nat.le_refl 9)

theorem DL_star_digits (hA : A.Sound) (hR : D.RangeL A Dg) :
    DL A Dg (A.star D.digits) fun _ => True :=
  DL.congr (DL_star hA (DL_digits hR)) fun _ hd =>
    iff_of_true (fun d h => ⟨Nat.zero_le d, by have := hd d h; omega⟩) trivial

theorem DL_valid (hA : A.Sound) (hR : D.RangeL A Dg) :
    DL A Dg (D.valid A) fun ds => ds ≠ [] := by
  refine DL.congr (DL_cat hA (DL_digits hR) (DL_star_digits hA hR)) fun ds hd => ?_
  constructor
  · rintro ⟨_, b, rfl, ⟨d, rfl, -⟩, -⟩
    exact List.cons_ne_nil d b
  · intro hne
    cases ds with
    | nil => exact (hne rfl).elim
    | cons d b =>
      have := (dig_cons.mp hd).1
      exact ⟨[d], b, rfl, ⟨d, rfl, Nat.zero_le d, by omega⟩, trivial⟩

theorem DL_suffixRE (hA : A.Sound) (hR : D.RangeL A Dg) :
    ∀ t : List Nat, DL A Dg (D.suffixRE A t) fun ds => ds.length = t.length
  | [] => DL.congr (DL_epsilon hA) fun ds _ => by
      constructor
      · rintro rfl
        rfl
      · intro h
        exact List.eq_nil_of_length_eq_zero h
  | _ :: t => by
    refine DL.congr (DL_cat hA (DL_digits hR) (DL_suffixRE hA hR t)) fun ds hd => ?_
    constructor
    · rintro ⟨_, b, rfl, ⟨d, rfl, -⟩, hb⟩
      rw [List.singleton_append, List.length_cons, List.length_cons, hb]
    · intro h
      cases ds with
      | nil => simp at h
      | cons d b =>
        have := (dig_cons.mp hd).1
        have hl : b.length = t.length := by
          simp only [List.length_cons] at h
          omega
        exact ⟨[d], b, rfl, ⟨d, rfl, Nat.zero_le d, by omega⟩, hl⟩

/-- A word of digits of the length of `e :: t` writes a greater number when
it starts with `e` and the rest writes a greater number than `t`, or when it
starts with a greater digit. -/
theorem greater_step {e : Nat} {t ds : List Nat} (ht : Dig t) (hds : Dig ds) :
    (ds.length = t.length + 1 ∧ decVal (e :: t) < decVal ds) ↔
      (∃ b, ds = e :: b ∧ b.length = t.length ∧ decVal t < decVal b) ∨
        ∃ d b, ds = d :: b ∧ e < d ∧ b.length = t.length := by
  cases ds with
  | nil =>
    refine iff_of_false (fun ⟨hl, _⟩ => ?_) ?_
    · rw [List.length_nil] at hl
      omega
    · rintro (⟨_, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩)
  | cons d b =>
    have hb := (dig_cons.mp hds).2
    constructor
    · rintro ⟨hl, hlt⟩
      have hl' : b.length = t.length := by
        simp only [List.length_cons] at hl
        omega
      rcases (decVal_cons_lt_iff ht hb hl'.symm).mp hlt with ⟨rfl, h⟩ | h
      · exact .inl ⟨b, rfl, hl', h⟩
      · exact .inr ⟨d, b, rfl, h, hl'⟩
    · rintro (⟨b', h, hl, hlt⟩ | ⟨d', b', h, hlt, hl⟩)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨by simp only [List.length_cons, hl],
          (decVal_cons_lt_iff ht hb hl.symm).mpr (.inl ⟨rfl, hlt⟩)⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨by simp only [List.length_cons, hl],
          (decVal_cons_lt_iff ht hb hl.symm).mpr (.inr hlt)⟩

theorem DL_greaterRE (hA : A.Sound) (hR : D.RangeL A Dg) : ∀ {t : List Nat}, Dig t →
    DL A Dg (D.greaterRE A Dg t) fun ds => ds.length = t.length ∧ decVal t < decVal ds
  | [], _ => DL.congr (DL_empty hA) fun ds _ => iff_of_false id fun ⟨hl, hlt⟩ => by
      rw [List.eq_nil_of_length_eq_zero hl] at hlt
      exact Nat.lt_irrefl _ hlt
  | e :: t, ht => by
    obtain ⟨he, ht'⟩ := dig_cons.mp ht
    have ih := DL_greaterRE hA hR ht'
    have hlit : DL A Dg (A.lit [Dg.digit e]) fun ds => ds = [e] :=
      DL_lit hA (dig_cons.mpr ⟨he, dig_nil⟩)
    simp only [greaterRE]
    split
    · refine DL.congr (DL_join hA (DL_cat hA hlit ih)
        (DL_cat hA (DL_range hR (lo := e + 1) (Nat.le_refl 9)) (DL_suffixRE hA hR t)))
        fun ds hds => ?_
      rw [List.length_cons, greater_step ht' hds]
      constructor
      · rintro (⟨_, b, rfl, rfl, hl, hlt⟩ | ⟨_, b, rfl, ⟨d, rfl, h1, -⟩, hl⟩)
        · exact .inl ⟨b, rfl, hl, hlt⟩
        · exact .inr ⟨d, b, rfl, h1, hl⟩
      · rintro (⟨b, rfl, hl, hlt⟩ | ⟨d, b, rfl, h1, hl⟩)
        · exact .inl ⟨[e], b, rfl, rfl, hl, hlt⟩
        · have := (dig_cons.mp hds).1
          exact .inr ⟨[d], b, rfl, ⟨d, rfl, h1, by omega⟩, hl⟩
    · refine DL.congr (DL_cat hA hlit ih) fun ds hds => ?_
      rw [List.length_cons, greater_step ht' hds]
      constructor
      · rintro ⟨_, b, rfl, rfl, hl, hlt⟩
        exact .inl ⟨b, rfl, hl, hlt⟩
      · rintro (⟨b, rfl, hl, hlt⟩ | ⟨d, b, rfl, h1, -⟩)
        · exact ⟨[e], b, rfl, rfl, hl, hlt⟩
        · have := (dig_cons.mp hds).1
          omega

theorem DL_longer (hA : A.Sound) (hR : D.RangeL A Dg) (T : List Nat) :
    DL A Dg (A.cats [D.range 1 9, D.suffixRE A T, A.star D.digits])
      fun ds => ∃ d rest, ds = d :: rest ∧ 0 < d ∧ T.length ≤ rest.length := by
  refine DL.congr (DL_cat hA (DL_cat hA (DL_cat hA (DL_epsilon hA)
    (DL_range hR (lo := 1) (Nat.le_refl 9))) (DL_suffixRE hA hR T))
    (DL_star_digits hA hR)) fun ds hds => ?_
  constructor
  · rintro ⟨_, b, rfl, ⟨_, b', rfl, ⟨_, _, rfl, rfl, d, rfl, h1, -⟩, hl⟩, -⟩
    exact ⟨d, b' ++ b, rfl, h1, by rw [List.length_append]; omega⟩
  · rintro ⟨d, rest, rfl, h1, hl⟩
    have hd9 := (dig_cons.mp hds).1
    refine ⟨[d] ++ rest.take T.length, rest.drop T.length, ?_,
      ⟨[d], rest.take T.length, rfl, ⟨[], [d], rfl, rfl, d, rfl, h1, by omega⟩, ?_⟩, trivial⟩
    · rw [List.append_assoc, List.take_append_drop, List.singleton_append]
    · rw [List.length_take]
      omega

/-- The words of `decimal_greater(t)`, as lists of digits: zeros, and then
either a word of the length of the text of `t` that writes a greater number,
or a longer word that does not start with `0`. These are the words of digits
that write a number greater than `t`. -/
theorem greater_iff {t : Nat} {ds : List Nat} (hd : Dig ds) :
    (∃ a c, ds = a ++ c ∧ (∀ d ∈ a, d = 0) ∧
      ((c.length = (decText t).length ∧ decVal (decText t) < decVal c) ∨
        ∃ d rest, c = d :: rest ∧ 0 < d ∧ (decText t).length ≤ rest.length)) ↔
      ds ≠ [] ∧ t < decVal ds := by
  have hlt : t < 10 ^ (decText t).length := by
    have := decVal_lt (decText_dig t)
    rwa [decVal_decText] at this
  constructor
  · rintro ⟨a, c, rfl, ha, h⟩
    have hv : decVal (a ++ c) = decVal c := by rw [eq_zeros ha, decVal_zeros]
    rw [hv]
    rcases h with ⟨hl, hgt⟩ | ⟨d, rest, rfl, hd0, hl⟩
    · refine ⟨fun h => ?_, by rwa [decVal_decText] at hgt⟩
      rw [(List.append_eq_nil_iff.mp h).2, List.length_nil] at hl
      exact decText_ne_nil t (List.eq_nil_of_length_eq_zero hl.symm)
    · refine ⟨fun h => List.cons_ne_nil d rest (List.append_eq_nil_iff.mp h).2, ?_⟩
      have h1 := pow_le_decVal rest hd0
      have h2 := Nat.pow_le_pow_right (show 10 > 0 by decide) hl
      omega
  · rintro ⟨-, hgt⟩
    obtain ⟨k, v, rfl, hv⟩ := strip_zeros ds
    have hvd := (dig_append.mp hd).2
    rw [decVal_zeros] at hgt
    refine ⟨List.replicate k 0, v, rfl, fun d hd => List.eq_of_mem_replicate hd, ?_⟩
    rcases hv with rfl | ⟨e, v', rfl, he⟩
    · have h0 : decVal ([] : List Nat) = 0 := rfl
      omega
    · rcases Nat.lt_trichotomy (e :: v').length (decText t).length with hl | hl | hl
      · have := decText_short hvd (List.cons_ne_nil e v') hl
        omega
      · exact .inl ⟨hl, by rwa [decVal_decText]⟩
      · rw [List.length_cons] at hl
        exact .inr ⟨e, v', rfl, he, by omega⟩

/-- `decimal_greater(t)`: the words that `str.to_int` reads as a number
greater than `t`. -/
theorem L_decimalGreater (hA : A.Sound) (hR : D.RangeL A Dg) {t : Nat} {r : R}
    (h : D.decimalGreater A Dg t = some r) (w : List σ) :
    A.L r w ↔ (t : Int) < Dg.toInt w := by
  unfold decimalGreater at h
  split at h
  · cases h
  · obtain rfl := Option.some.inj h
    have hg := DL_cat hA (DL_zeros hA) (DL_join hA (DL_greaterRE hA hR (decText_dig t))
      (DL_longer hA hR (decText t)))
    exact (DL.toInt (P := fun x => (t : Int) < x) hg
      (fun _ hd => (greater_iff hd).trans (and_congr_right fun _ => by omega)) w).trans
        (by omega)

/-- `valid`: the words that `str.to_int` reads as a number. -/
theorem L_valid (hA : A.Sound) (hR : D.RangeL A Dg) (w : List σ) :
    A.L (D.valid A) w ↔ 0 ≤ Dg.toInt w :=
  (DL.toInt (P := fun _ => True) (DL_valid hA hR) (fun _ _ => ⟨fun h => ⟨h, trivial⟩,
    fun h => h.1⟩) w).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem L_negLanguage (hA : A.Sound) (hR : D.RangeL A Dg) {b : Int} (hb : b < 0)
    (op : CmpKind) (w : List σ) : A.L (D.negLanguage A op b) w ↔ op.holds (Dg.toInt w) b := by
  have h1 := Digits.neg_one_le_toInt (Dg := Dg) w
  cases op <;> simp only [negLanguage, CmpKind.holds]
  · split
    · rw [hA.L_complement, L_valid hA hR] <;> omega
    · exact iff_of_false (hA.L_empty w) (by omega)
  · split
    · rw [L_valid hA hR] <;> omega
    · exact iff_of_true (hA.L_all w) (by omega)
  · split
    · rw [hA.L_complement, L_valid hA hR] <;> omega
    · exact iff_of_false (hA.L_empty w) (by omega)
  · exact iff_of_true (hA.L_all w) (by omega)
  · exact iff_of_false (hA.L_empty w) (by omega)
  · split
    · rw [L_valid hA hR] <;> omega
    · exact iff_of_true (hA.L_all w) (by omega)

/-- `decimal_language(op, b)`: the words `w` with `str.to_int w ⋈ b`. -/
theorem L_decimalLanguage (hA : A.Sound) (hR : D.RangeL A Dg) {op : CmpKind} {b : Int}
    {r : R} (h : D.decimalLanguage A Dg op b = some r) (w : List σ) :
    A.L r w ↔ op.holds (Dg.toInt w) b := by
  unfold decimalLanguage at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    exact L_negLanguage hA hR hb op w
  · have hb' : ((b.toNat : Nat) : Int) = b := Int.toNat_of_nonneg (by omega)
    split at h
    · rename_i hop
      split at h
      · cases h
      · split at h
        · rename_i hne
          obtain rfl := Option.some.inj h
          subst hne
          simp only [CmpKind.holds]
          rw [hA.L_complement, L_numeral hA, hb'] <;> omega
        · rename_i hne
          obtain rfl := Option.some.inj h
          have hop' : op = .eq := hop.resolve_right hne
          subst hop'
          simp only [CmpKind.holds]
          rw [L_numeral hA, hb']
    · rename_i hop
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      cases op with
      | eq => exact (hop (.inl rfl)).elim
      | ne => exact (hop (.inr rfl)).elim
      | le =>
        rw [ite_eq_left (show CmpKind.le = .le ∨ CmpKind.le = .lt from .inl rfl),
          hA.L_complement]
        rw [ite_eq_right (show ¬ ((CmpKind.le = .ge ∨ CmpKind.le = .lt) ∧ b = 0) from
            fun h => absurd h.1 (by decide)),
          ite_eq_right (show ¬ (CmpKind.le = .ge ∨ CmpKind.le = .lt) by decide)] at hr'
        simp only [CmpKind.holds]
        rw [L_decimalGreater hA hR hr', hb'] <;> omega
      | ge =>
        simp only [CmpKind.holds]
        rw [ite_eq_right (show ¬ (CmpKind.ge = .le ∨ CmpKind.ge = .lt) by decide)]
        split at hr'
        · rename_i hz
          obtain rfl := Option.some.inj hr'
          obtain ⟨-, rfl⟩ := hz
          rw [L_valid hA hR]
        · rename_i hz
          have hb0 : b ≠ 0 := fun h0 => hz ⟨.inl rfl, h0⟩
          rw [ite_eq_left (show CmpKind.ge = .ge ∨ CmpKind.ge = .lt from .inl rfl)] at hr'
          have hb1 : (((b - 1).toNat : Nat) : Int) = b - 1 := Int.toNat_of_nonneg (by omega)
          rw [L_decimalGreater hA hR hr', hb1] <;> omega
      | lt =>
        rw [ite_eq_left (show CmpKind.lt = .le ∨ CmpKind.lt = .lt from .inr rfl),
          hA.L_complement]
        simp only [CmpKind.holds]
        split at hr'
        · rename_i hz
          obtain rfl := Option.some.inj hr'
          obtain ⟨-, rfl⟩ := hz
          rw [L_valid hA hR] <;> omega
        · rename_i hz
          have hb0 : b ≠ 0 := fun h0 => hz ⟨.inr rfl, h0⟩
          rw [ite_eq_left (show CmpKind.lt = .ge ∨ CmpKind.lt = .lt from .inr rfl)] at hr'
          have hb1 : (((b - 1).toNat : Nat) : Int) = b - 1 := Int.toNat_of_nonneg (by omega)
          rw [L_decimalGreater hA hR hr', hb1] <;> omega
      | gt =>
        simp only [CmpKind.holds]
        rw [ite_eq_right (show ¬ ((CmpKind.gt = .ge ∨ CmpKind.gt = .lt) ∧ b = 0) from
            fun h => absurd h.1 (by decide)),
          ite_eq_right (show ¬ (CmpKind.gt = .ge ∨ CmpKind.gt = .lt) by decide)] at hr'
        rw [ite_eq_right (show ¬ (CmpKind.gt = .le ∨ CmpKind.gt = .lt) by decide),
          L_decimalGreater hA hR hr', hb']

/-- With a right memo, `decimal_language` builds the same language as without
it. -/
theorem decimalLanguageMemo_eq {memo : CmpKind × Int → Option R}
    (hm : D.LangMemo A Dg memo) (op : CmpKind) (b : Int) :
    D.decimalLanguageMemo A Dg memo op b = D.decimalLanguage A Dg op b := by
  unfold decimalLanguageMemo
  split
  · rename_i r hr
    exact (hm hr).symm
  · rfl

/-- `decimal_languages.emplace(key, language)` (in
`regular_compiler::decimal_language`) keeps the memo right. -/
theorem LangMemo.insert {memo : CmpKind × Int → Option R} (hm : D.LangMemo A Dg memo)
    {op : CmpKind} {b : Int} {r : R} (h : D.decimalLanguage A Dg op b = some r) :
    D.LangMemo A Dg fun k => if k = (op, b) then some r else memo k := by
  intro op' b' r' h'
  dsimp only at h'
  split at h'
  · rename_i hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    cases h'
    exact h
  · exact hm h'

end Proofs

end DOps

end Z3SeqProofs.SeqRegular.Compiler
