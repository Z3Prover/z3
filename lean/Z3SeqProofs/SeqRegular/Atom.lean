import Z3SeqProofs.SeqRegular.Derivative
import Z3SeqProofs.RangePredicate

/-
`regular_compiler::atom` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
reads one Boolean leaf `e` of a formula as a membership `s ∈ r`. When it
answers `true`, it has set `source` to `s` and `language` to `r`. When it
answers `false`, it has not read `e`, and when it throws, the simplifier gives
up. `Ops.atom` follows the C++ case by case, with `none` for a throw,
`some none` for `false` and `some (some (s, r))` for `true`. `atom_correct`:
when `Ops.atom` reads `e` as `s ∈ r`, then `s` is a string and `e` holds
exactly when `s` is in `r`. The cases, in the order in which the C++ tries
them:

* `x = "u"` for a string constant `x` (`regular_compiler::is_literal_binding`):
  `false`.
* `¬ x`: `x` read as `s ∈ r` gives `s ∈ complement r`.
* `s ∈ r`: itself when `s` is a string and `r` is ground, and a throw
  otherwise.
* `str.contains x "u"`: `x ∈ Σ*·u·Σ*`. For a single letter `c` the C++
  builds `complement (avoiding c)` instead, where `avoiding c`
  (`regular_compiler::avoiding`) is `(Σ∖c)*` (`containing`).
* `str.contains "u" y` where `max_length` bounds `|y|` by 1:
  `y ∈ ε ∪ u₁ ∪ … ∪ uₙ`, the empty word and the letters of `u` (`letters`).
* `str.prefixof "u" y` and `str.suffixof "u" y`: `y ∈ u·Σ*` and `y ∈ Σ*·u`.
* `x = "u"` and `"u" = x` for a string `x`: `x ∈ u`.
* A comparison `x ⋈ y` of integers, where `⋈` is one of `=`, `≤`, `≥`, `<`
  and `>`. `regular_compiler::affine` writes `x - y` as a sum
  `a₁·t₁ + … + aₙ·tₙ + b₀` of terms `tᵢ`, and `x ⋈ y` holds when the sum
  `⋈ 0` does.
  * No terms: `"" ∈ Σ*` when `b₀ ⋈ 0` holds and `"" ∈ ∅` when it does not.
  * One term `t`: a coefficient `-1` negates `b₀` and turns the comparison
    around (`Cmp.flip`). Any other coefficient than `1` gives `false`, and
    so does a bound `b = -b₀` outside `[-4096, 4096]`. This leaves `t ⋈ b`.
  * `str.len s ⋈ b` for a string `s`: `s` in the words whose length `n` has
    `n ⋈ b` (`lengthAtom`), built with `regular_compiler::length`.
  * `str.indexof s "u" 0 ⋈ b` when the comparison says that the result is
    `-1` (`= -1`, `≤ -1` and `< 0`) or that it is not (`≥ 0` and `> -1`):
    `s ∉ Σ*·u·Σ*` and `s ∈ Σ*·u·Σ*` (`indexAtom`).
  * Otherwise (the final `if (ge)` loop), a `≥` whose sum is
    `str.indexof s "c" 0 + b₀` with `b₀ ≥ 1`, or
    `-str.indexof s "c" 0 + str.len s + b₀` with `b₀ ≥ -1`, for a single
    letter `c`: `s ∈ Σ*`, since `-1 ≤ str.indexof s "c" 0 < |s|`
    (`tautology`). This never fires after a coefficient `-1` has negated
    `b₀` (`tail_single`), which matters, since `l` then holds `-b₀`.
* Every other leaf: `false`.

`ReAlg` gives the regexes that the compiler builds (`lit`, `cat`, `join`,
`star`, `complement` and the others), and `ReAlg.Sound` says that they have
the languages of their SMT-LIB operators. `zreAlg` builds them as the plain
nodes of `ZRE`, and is sound for every alphabet with singleton classes
(`zreAlg_sound`), among them the classes of `RangePredicate.lean`
(`rangeAlg_sound`), and `atom_correct_range` states `atom_correct` for these.
`Ops` gives what `atom` asks of the terms: the shapes of formulas (`view`) and
of integer terms (`term`), literals, numerals, sorts, `is_literal_binding`,
`is_ground`, `max_length`, `affine`, and the terms that `atom` builds. `Model`
gives the truth of formulas and the values of terms, and `Ops.Sound` says that
these agree with the shapes and the oracles.

What the model leaves out:

* The C++ throws past a recursion depth of 256 (`failure::budget`). The model
  counts the depth down in `fuel`, which is `257 - depth`. The step budget
  and the cancellation checks (`regular_compiler::tick`), and the budget
  check of `regular_compiler::length` (which `str.len s > 4096` reaches),
  only make the rewrite fail, so the model has none of them.
* A `false` answer may leave `source` and `language` set. The callers (the
  recursive call of `regular_compiler::atom` for `¬ x`, and
  `regular_compiler::translate`) read them only after `true`.
* `affine` is the oracle `lin`, with integer coefficients and constant, so
  the check `bound.is_int()` of the one-term case always passes. `l.terms ==
  expected.terms` (in the final `if (ge)` loop) compares two `std::map`s,
  which `List.Perm` models. That loop goes through the terms in the order of
  the map, and the model goes through them in the order of the list. At most
  one term passes the test.
* `lit`, `cat`, `join`, `meet`, `star` and `rw.mk_loop` are smart
  constructors of `seq_rewriter`, and `avoiding` builds its class with
  `range_predicate_to_regex`. `ReAlg.Sound` trusts these to build regexes
  with the right languages (see `Basic.lean` and `SeqRewriter.lean`). `zreAlg`
  builds the plain nodes.
* `is_literal_binding`, `is_ground` and `max_length` are oracles. `isBinding`
  only makes `atom` answer `false`, `in_re` needs `ground`, and `maxLen` must
  bound the length of a string, with `none` for `UINT_MAX`.
* `str.indexof` with an offset is the ternary `seq_util::str::is_index`
  (`seq_decl_plugin.h`).
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Comparisons -/

/-- The comparisons that `regular_compiler::atom` reads. -/
inductive Cmp where
  | eq
  | le
  | ge
  | lt
  | gt
  deriving DecidableEq

namespace Cmp

/-- `x ⋈ y` as a statement about `v = x - y`. -/
def holds : Cmp → Int → Prop
  | .eq, v => v = 0
  | .le, v => v ≤ 0
  | .ge, v => 0 ≤ v
  | .lt, v => v < 0
  | .gt, v => 0 < v

instance decHolds : (k : Cmp) → (v : Int) → Decidable (k.holds v)
  | .eq, v => inferInstanceAs (Decidable (v = 0))
  | .le, v => inferInstanceAs (Decidable (v ≤ 0))
  | .ge, v => inferInstanceAs (Decidable (0 ≤ v))
  | .lt, v => inferInstanceAs (Decidable (v < 0))
  | .gt, v => inferInstanceAs (Decidable (0 < v))

/-- The comparison with its sides swapped (for a coefficient `-1` in
`regular_compiler::atom`). -/
def flip : Cmp → Cmp
  | .eq => .eq
  | .le => .ge
  | .ge => .le
  | .lt => .gt
  | .gt => .lt

theorem flip_holds (k : Cmp) (v : Int) : k.flip.holds (-v) ↔ k.holds v := by
  cases k <;> simp only [flip, holds] <;> omega

end Cmp

/-! ## Affine forms -/

/-- `regular_compiler::linear`: the sum `a₁·t₁ + … + aₙ·tₙ + const`. -/
structure AffineForm (E : Type) where
  terms : List (E × Int)
  const : Int

namespace AffineForm

variable {E : Type}

/-- `a·v(t)` for a term `t` with coefficient `a`. -/
def termValue (v : E → Int) (p : E × Int) : Int := p.2 * v p.1

/-- The value of the sum when each term `t` has the value `v t`. -/
def value (l : AffineForm E) (v : E → Int) : Int := (l.terms.map (termValue v)).sum + l.const

theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The value does not depend on the order of the terms. -/
theorem value_of_perm {l : AffineForm E} {ts : List (E × Int)} (h : l.terms.Perm ts)
    (v : E → Int) : l.value v = (ts.map (termValue v)).sum + l.const := by
  rw [value, sum_perm (h.map _)]

end AffineForm

/-! ## Words of letters -/

section Letters

variable {σ : Type} {P : List σ → Prop} {q : σ → Prop}

/-- If the words of `P` are the letters `d` with `q d`, then the words of `Pᵏ`
are the words of `k` such letters. -/
theorem powL_letters (hP : ∀ v, P v ↔ ∃ d, v = [d] ∧ q d) :
    ∀ (k : Nat) (w : List σ), powL P k w ↔ w.length = k ∧ ∀ d ∈ w, q d
  | 0, w => by
    constructor
    · intro h
      obtain rfl : w = [] := h
      exact ⟨rfl, fun d hd => nomatch hd⟩
    · rintro ⟨hl, -⟩
      exact List.eq_nil_of_length_eq_zero hl
  | k + 1, w => by
    constructor
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      obtain ⟨c, rfl, hc⟩ := (hP w1).mp h1
      obtain ⟨hl, hall⟩ := (powL_letters hP k w2).mp h2
      show (c :: w2).length = k + 1 ∧ ∀ d ∈ c :: w2, q d
      refine ⟨by rw [List.length_cons, hl], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hall d hd
    · rintro ⟨hl, hall⟩
      cases w with
      | nil => cases hl
      | cons c v =>
        have hv : v.length = k := by simpa using hl
        exact ⟨[c], v, rfl, (hP [c]).mpr ⟨c, rfl, hall c (List.mem_cons.mpr (.inl rfl))⟩,
          (powL_letters hP k v).mpr ⟨hv, fun d hd => hall d (List.mem_cons.mpr (.inr hd))⟩⟩

/-- `P{lo,hi}` for such a `P`: the words of such letters with a length in
`[lo, hi]`. -/
theorem loopL_letters (hP : ∀ v, P v ↔ ∃ d, v = [d] ∧ q d) (lo : Nat) (hi : Option Nat)
    (w : List σ) :
    loopL P lo hi w ↔ lo ≤ w.length ∧ (∀ n, hi = some n → w.length ≤ n) ∧ ∀ d ∈ w, q d := by
  constructor
  · rintro ⟨k, hk1, hk2, hp⟩
    obtain ⟨rfl, hall⟩ := (powL_letters hP k w).mp hp
    exact ⟨hk1, hk2, hall⟩
  · rintro ⟨h1, h2, hall⟩
    exact ⟨w.length, h1, h2, (powL_letters hP _ w).mpr ⟨rfl, hall⟩⟩

/-- `P*` for such a `P`: the words of such letters. -/
theorem starL_letters (hP : ∀ v, P v ↔ ∃ d, v = [d] ∧ q d) (w : List σ) :
    starL P w ↔ ∀ d ∈ w, q d := by
  rw [← loopL_zero_none, loopL_letters hP]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, (fun n hn => nomatch hn), h⟩⟩

end Letters

/-! ## Regex algebras -/

/-- The regexes that the compiler builds, with the functions that build them
and the tests that it makes of them. -/
structure ReAlg (R σ : Type) where
  /-- The language of a regex. -/
  L : R → List σ → Prop
  /-- `empty`: `re.empty` (`seq_util::rex::mk_empty`). -/
  empty : R
  /-- `epsilon`: `str.to_re ""` (`seq_util::rex::mk_epsilon`). -/
  epsilon : R
  /-- `all`: `re.all` (`seq_util::rex::mk_full_seq`). -/
  all : R
  /-- `character`: `re.allchar` (`seq_util::rex::mk_full_char`). -/
  character : R
  /-- `regular_compiler::lit`: `str.to_re` of a literal. -/
  lit : List σ → R
  /-- The binary `regular_compiler::cat`. -/
  cat : R → R → R
  /-- `regular_compiler::join`. -/
  join : R → R → R
  /-- `regular_compiler::meet`. -/
  meet : R → R → R
  /-- `regular_compiler::star`. -/
  star : R → R
  /-- `rw.mk_loop` (in `regular_compiler::length`): `r{lo,hi}`. -/
  loop : R → Nat → Nat → R
  /-- `u.re.mk_complement` (in `regular_compiler::complement`). -/
  comp : R → R
  /-- `u.re.is_complement` (in `regular_compiler::complement`): the operand of
  a complement. -/
  isComp? : R → Option R
  /-- `u.re.is_empty` (in `regular_compiler::complement`). -/
  isEmpty : R → Bool
  /-- `u.re.is_full_seq` (in `regular_compiler::complement`). -/
  isFullSeq : R → Bool
  /-- The class of the letters other than `c`, which
  `regular_compiler::avoiding` builds with `range_predicate_to_regex`. -/
  notChar : σ → R

/-- The regexes of `A` have the languages of their SMT-LIB operators, and the
tests of `A` are right. -/
structure ReAlg.Sound {R σ : Type} (A : ReAlg R σ) : Prop where
  L_empty : ∀ w, ¬ A.L A.empty w
  L_epsilon : ∀ w, A.L A.epsilon w ↔ w = []
  L_all : ∀ w, A.L A.all w
  L_character : ∀ w, A.L A.character w ↔ ∃ c, w = [c]
  L_lit : ∀ u w, A.L (A.lit u) w ↔ w = u
  L_cat : ∀ x y w, A.L (A.cat x y) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ A.L x w1 ∧ A.L y w2
  L_join : ∀ x y w, A.L (A.join x y) w ↔ A.L x w ∨ A.L y w
  L_meet : ∀ x y w, A.L (A.meet x y) w ↔ A.L x w ∧ A.L y w
  L_star : ∀ x w, A.L (A.star x) w ↔ starL (A.L x) w
  L_loop : ∀ x lo hi w, A.L (A.loop x lo hi) w ↔ loopL (A.L x) lo (some hi) w
  L_comp : ∀ x w, A.L (A.comp x) w ↔ ¬ A.L x w
  L_isComp : ∀ {x y}, A.isComp? x = some y → ∀ w, A.L x w ↔ ¬ A.L y w
  L_isEmpty : ∀ {x}, A.isEmpty x = true → ∀ w, ¬ A.L x w
  L_isFullSeq : ∀ {x}, A.isFullSeq x = true → ∀ w, A.L x w
  L_notChar : ∀ c w, A.L (A.notChar c) w ↔ ∃ d, w = [d] ∧ d ≠ c

namespace ReAlg

variable {R σ : Type} (A : ReAlg R σ)

/-- `regular_compiler::complement`. -/
def complement (x : R) : R :=
  match A.isComp? x with
  | some y => y
  | none => if A.isEmpty x then A.all else if A.isFullSeq x then A.empty else A.comp x

/-- `cat({x₁, …, xₙ})` (the overload of `regular_compiler::cat` for a list):
`cat` folded from `epsilon`. -/
def cats (xs : List R) : R := xs.foldl A.cat A.epsilon

/-- `avoiding(c)` (`regular_compiler::avoiding`): `(Σ∖c)*`. -/
def avoiding (c : σ) : R := A.star (A.notChar c)

/-- `length(lo, hi)` (`regular_compiler::length`) with a bound `hi`. -/
def lengthBounded (lo hi : Nat) : R :=
  if hi < lo then A.empty
  else if hi = 0 then A.epsilon
  else if lo = 1 ∧ hi = 1 then A.character
  else A.loop A.character lo hi

/-- `length(lo, hi)`, with `none` for `hi = -1`. -/
def lengthRE (lo : Nat) : Option Nat → R
  | some hi => A.lengthBounded lo hi
  | none => if lo = 0 then A.all else A.cat (A.lengthBounded lo lo) A.all

/-- The language of `str.len s ⋈ b` (the `str.len` case of
`regular_compiler::atom`). -/
def lengthAtom : Cmp → Int → R
  | .eq, b => if b < 0 then A.empty else A.lengthRE b.toNat (some b.toNat)
  | .le, b => if b < 0 then A.empty else A.lengthRE 0 (some b.toNat)
  | .ge, b => A.lengthRE (max 0 b).toNat none
  | .lt, b => if b - 1 < 0 then A.empty else A.lengthRE 0 (some (b - 1).toNat)
  | .gt, b => A.lengthRE (max 0 (b + 1)).toNat none

/-- The words with `u` as an infix (the `str.contains x "u"` and `str.indexof`
cases of `regular_compiler::atom`). -/
def containing : List σ → R
  | [c] => A.complement (A.avoiding c)
  | u => A.cats [A.all, A.lit u, A.all]

/-- `join(r, lit(c))`, one step of the loop over the letters of `u` in the
`str.contains "u" y` case of `regular_compiler::atom`. -/
def letterStep (r : R) (c : σ) : R := A.join r (A.lit [c])

/-- `ε ∪ u₁ ∪ … ∪ uₙ` (the `str.contains "u" y` case of
`regular_compiler::atom`): the empty word and the letters of `u`. -/
def letters (u : List σ) : R := u.foldl A.letterStep A.epsilon

/-- The language of `str.indexof s u 0 ⋈ b` when the comparison says whether
the result is `-1` (the `str.indexof` case of `regular_compiler::atom`). -/
def indexAtom (u : List σ) : Cmp → Int → Option R
  | .eq, b => if b = -1 then some (A.complement (A.containing u)) else none
  | .le, b => if b = -1 then some (A.complement (A.containing u)) else none
  | .lt, b => if b = 0 then some (A.complement (A.containing u)) else none
  | .ge, b => if b = 0 then some (A.containing u) else none
  | .gt, b => if b = -1 then some (A.containing u) else none

end ReAlg

namespace ReAlg.Sound

variable {R σ : Type} {A : ReAlg R σ}

theorem L_complement (hA : A.Sound) (x : R) (w : List σ) :
    A.L (A.complement x) w ↔ ¬ A.L x w := by
  unfold ReAlg.complement
  split
  · rename_i y hy
    rw [hA.L_isComp hy w]
    exact Classical.not_not.symm
  · split
    · rename_i h
      exact iff_of_true (hA.L_all w) (hA.L_isEmpty h w)
    · split
      · rename_i h
        exact iff_of_false (hA.L_empty w) (not_not_intro (hA.L_isFullSeq h w))
      · exact hA.L_comp x w

theorem L_avoiding (hA : A.Sound) (c : σ) (w : List σ) : A.L (A.avoiding c) w ↔ c ∉ w := by
  rw [ReAlg.avoiding, hA.L_star, starL_letters (q := fun d => d ≠ c) (hA.L_notChar c)]
  constructor
  · intro h hc
    exact h c hc rfl
  · intro h d hd hdc
    subst hdc
    exact h hd

theorem L_infix (hA : A.Sound) (u w : List σ) :
    A.L (A.cats [A.all, A.lit u, A.all]) w ↔ u <:+: w := by
  show A.L (A.cat (A.cat (A.cat A.epsilon A.all) (A.lit u)) A.all) w ↔ _
  constructor
  · intro h
    obtain ⟨w1, w2, rfl, h1, -⟩ := (hA.L_cat _ _ _).mp h
    obtain ⟨y1, y2, rfl, h3, h4⟩ := (hA.L_cat _ _ _).mp h1
    obtain ⟨z1, z2, rfl, h5, -⟩ := (hA.L_cat _ _ _).mp h3
    rw [hA.L_epsilon] at h5
    rw [hA.L_lit] at h4
    subst h5 h4
    exact ⟨z2, w2, by simp⟩
  · rintro ⟨s, t, rfl⟩
    refine (hA.L_cat _ _ _).mpr ⟨s ++ u, t, rfl, ?_, hA.L_all t⟩
    refine (hA.L_cat _ _ _).mpr ⟨s, u, rfl, ?_, (hA.L_lit u u).mpr rfl⟩
    exact (hA.L_cat _ _ _).mpr ⟨[], s, rfl, (hA.L_epsilon []).mpr rfl, hA.L_all s⟩

theorem L_prefix (hA : A.Sound) (u w : List σ) : A.L (A.cat (A.lit u) A.all) w ↔ u <+: w := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, w2, rfl, h, -⟩
    rw [hA.L_lit] at h
    subst h
    exact ⟨w2, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨u, t, rfl, (hA.L_lit u u).mpr rfl, hA.L_all t⟩

theorem L_suffix (hA : A.Sound) (u w : List σ) : A.L (A.cat A.all (A.lit u)) w ↔ u <:+ w := by
  rw [hA.L_cat]
  constructor
  · rintro ⟨w1, w2, rfl, -, h⟩
    rw [hA.L_lit] at h
    subst h
    exact ⟨w1, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, u, rfl, hA.L_all t, (hA.L_lit u u).mpr rfl⟩

theorem L_containing (hA : A.Sound) : ∀ (u w : List σ), A.L (A.containing u) w ↔ u <:+: w
  | [c], w => by
    show A.L (A.complement (A.avoiding c)) w ↔ _
    rw [hA.L_complement, hA.L_avoiding, Classical.not_not, Str.singleton_infix_iff]
  | [], w => hA.L_infix [] w
  | _ :: _ :: _, w => hA.L_infix _ w

theorem L_foldl_letterStep (hA : A.Sound) :
    ∀ (u : List σ) (r : R) (w : List σ),
      A.L (u.foldl A.letterStep r) w ↔ A.L r w ∨ ∃ c ∈ u, w = [c]
  | [], r, w => by simp
  | c :: u, r, w => by
    rw [List.foldl_cons, L_foldl_letterStep hA u, ReAlg.letterStep, hA.L_join, hA.L_lit]
    constructor
    · rintro ((h | h) | ⟨d, hd, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons.mpr (.inl rfl), h⟩
      · exact Or.inr ⟨d, List.mem_cons.mpr (.inr hd), rfl⟩
    · rintro (h | ⟨d, hd, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨d, hd, rfl⟩

theorem L_letters (hA : A.Sound) (u w : List σ) :
    A.L (A.letters u) w ↔ w = [] ∨ ∃ c ∈ u, w = [c] := by
  rw [ReAlg.letters, hA.L_foldl_letterStep, hA.L_epsilon]

theorem L_lengthBounded (hA : A.Sound) (lo hi : Nat) (w : List σ) :
    A.L (A.lengthBounded lo hi) w ↔ lo ≤ w.length ∧ w.length ≤ hi := by
  have hP : ∀ v, A.L A.character v ↔ ∃ d, v = [d] ∧ True := by
    intro v
    rw [hA.L_character]
    simp
  unfold ReAlg.lengthBounded
  split
  · exact iff_of_false (hA.L_empty w) (by omega)
  · split
    · rw [hA.L_epsilon, ← List.length_eq_zero_iff]
      omega
    · split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        rw [hA.L_character, ← List.length_eq_one_iff]
        omega
      · rw [hA.L_loop, loopL_letters hP]
        simp

theorem L_lengthRE_some (hA : A.Sound) (lo hi : Nat) (w : List σ) :
    A.L (A.lengthRE lo (some hi)) w ↔ lo ≤ w.length ∧ w.length ≤ hi :=
  hA.L_lengthBounded lo hi w

theorem L_lengthRE_none (hA : A.Sound) (lo : Nat) (w : List σ) :
    A.L (A.lengthRE lo none) w ↔ lo ≤ w.length := by
  show A.L (if lo = 0 then A.all else A.cat (A.lengthBounded lo lo) A.all) w ↔ _
  split
  · exact iff_of_true (hA.L_all w) (by omega)
  · rw [hA.L_cat]
    constructor
    · rintro ⟨w1, w2, rfl, h1, -⟩
      rw [hA.L_lengthBounded] at h1
      simp only [List.length_append]
      omega
    · intro h
      refine ⟨w.take lo, w.drop lo, (List.take_append_drop lo w).symm, ?_, hA.L_all _⟩
      rw [hA.L_lengthBounded, List.length_take]
      omega

/-- `lengthAtom k b` holds the words whose length `n` has `n ⋈ b`. -/
theorem L_lengthAtom (hA : A.Sound) (k : Cmp) (b : Int) (w : List σ) :
    A.L (A.lengthAtom k b) w ↔ k.holds ((w.length : Int) - b) := by
  cases k <;> simp only [ReAlg.lengthAtom, Cmp.holds]
  · split
    · exact iff_of_false (hA.L_empty w) (by omega)
    · rw [hA.L_lengthRE_some]
      omega
  · split
    · exact iff_of_false (hA.L_empty w) (by omega)
    · rw [hA.L_lengthRE_some]
      omega
  · rw [hA.L_lengthRE_none]
    omega
  · split
    · exact iff_of_false (hA.L_empty w) (by omega)
    · rw [hA.L_lengthRE_some]
      omega
  · rw [hA.L_lengthRE_none]
    omega

/-- A language from `indexAtom u k b` holds the words `w` with
`str.indexof w u 0 ⋈ b`. -/
theorem L_indexAtom [DecidableEq σ] (hA : A.Sound) {u : List σ} {k : Cmp} {b : Int} {r : R}
    (h : A.indexAtom u k b = some r) (w : List σ) :
    A.L r w ↔ k.holds (Str.indexOf w u 0 - b) := by
  have h1 := Str.neg_one_le_indexOf_zero w u
  have h2 := Str.indexOf_zero_nonneg_iff w u
  cases k <;> simp only [ReAlg.indexAtom] at h <;> split at h <;> cases h <;>
    simp only [hA.L_complement, hA.L_containing, ← h2, Cmp.holds] <;> omega

end ReAlg.Sound

/-! ## Terms and their values -/

/-- The shapes of the formulas that the compiler reads. `rel k x y` is the
comparison `x ⋈ y`, and with `⋈` the equality it is an equation of any
sort. -/
inductive Node (E R : Type) where
  | tt
  | ff
  | and (args : List E)
  | or (args : List E)
  | not (x : E)
  | ite (c y n : E)
  | inRe (s : E) (r : R)
  | contains (x y : E)
  | prefixOf (x y : E)
  | suffixOf (x y : E)
  | rel (k : Cmp) (x y : E)
  | other

/-- The shapes of the integer terms that `atom` reads. -/
inductive Term (E : Type) where
  | len (s : E)
  | index (s y i : E)
  | other

/-- The truth of the formulas and the values of the terms. -/
structure Model (E σ : Type) where
  /-- The truth of a formula. -/
  holds : E → Prop
  /-- The value of a string term. -/
  str : E → List σ
  /-- The value of an integer term. -/
  int : E → Int

/-- What `atom` asks of the terms. -/
structure Ops (E R σ : Type) where
  /-- The shape of a formula: `m.is_not`, `u.str.is_in_re`,
  `u.str.is_contains`, `u.str.is_prefix`, `u.str.is_suffix`, `m.is_eq` and
  the comparisons of `arith_util`. -/
  view : E → Node E R
  /-- The shape of an integer term: `u.str.is_length` and the ternary
  `u.str.is_index`. -/
  term : E → Term E
  /-- `u.str.is_string`: the string literals. -/
  lit? : E → Option (List σ)
  /-- `a.is_numeral`: the integer numerals. -/
  num? : E → Option Int
  /-- `u.is_string` of the sort of a term. -/
  isStr : E → Bool
  /-- `a.is_int`. -/
  isInt : E → Bool
  /-- `regular_compiler::is_literal_binding`. -/
  isBinding : E → Bool
  /-- `u.re.is_ground`. -/
  ground : R → Bool
  /-- `u.str.max_length`, with `none` for `UINT_MAX`. -/
  maxLen : E → Option Nat
  /-- `affine(x)` minus `affine(y)` (in `regular_compiler::atom`), with `none`
  for a throw. -/
  lin : E → E → Option (AffineForm E)
  /-- `u.str.mk_string`. -/
  mkStr : List σ → E
  /-- `u.str.mk_length`. -/
  mkLen : E → E

/-- The shapes and the oracles of `O` agree with the truth of the formulas
and the values of the terms in `M`, and the regexes of the formulas have their
languages in `A`. -/
structure Ops.Sound {E R σ : Type} [DecidableEq σ] (O : Ops E R σ) (A : ReAlg R σ)
    (M : Model E σ) : Prop where
  not_holds : ∀ {e x}, O.view e = .not x → (M.holds e ↔ ¬ M.holds x)
  inRe_holds : ∀ {e s r}, O.view e = .inRe s r → O.isStr s = true → O.ground r = true →
    (M.holds e ↔ A.L r (M.str s))
  contains_sort : ∀ {e x y}, O.view e = .contains x y → O.isStr x = O.isStr y
  contains_holds : ∀ {e x y}, O.view e = .contains x y → O.isStr x = true →
    (M.holds e ↔ M.str y <:+: M.str x)
  prefix_sort : ∀ {e x y}, O.view e = .prefixOf x y → O.isStr x = O.isStr y
  prefix_holds : ∀ {e x y}, O.view e = .prefixOf x y → O.isStr y = true →
    (M.holds e ↔ M.str x <+: M.str y)
  suffix_sort : ∀ {e x y}, O.view e = .suffixOf x y → O.isStr x = O.isStr y
  suffix_holds : ∀ {e x y}, O.view e = .suffixOf x y → O.isStr y = true →
    (M.holds e ↔ M.str x <:+ M.str y)
  eq_holds : ∀ {e x y}, O.view e = .rel .eq x y → O.isStr x = true →
    (M.holds e ↔ M.str x = M.str y)
  rel_holds : ∀ {e k x y}, O.view e = .rel k x y → O.isInt x = true →
    (M.holds e ↔ k.holds (M.int x - M.int y))
  lin_value : ∀ {x y l}, O.lin x y = some l → O.isInt x = true →
    M.int x - M.int y = l.value M.int
  lit_str : ∀ {x u}, O.lit? x = some u → O.isStr x = true ∧ M.str x = u
  num_int : ∀ {x n}, O.num? x = some n → M.int x = n
  maxLen_bound : ∀ {x n}, O.maxLen x = some n → O.isStr x = true → (M.str x).length ≤ n
  len_int : ∀ {t s}, O.term t = .len s → O.isStr s = true → M.int t = (M.str s).length
  index_sort : ∀ {t s y i}, O.term t = .index s y i → O.isStr s = O.isStr y
  index_int : ∀ {t s y i}, O.term t = .index s y i → O.isStr s = true →
    M.int t = Str.indexOf (M.str s) (M.str y) (M.int i)
  mkStr_str : ∀ u, O.isStr (O.mkStr u) = true ∧ M.str (O.mkStr u) = u
  mkLen_term : ∀ s, O.term (O.mkLen s) = .len s

/-! ## The compiler -/

namespace Ops

variable {E R σ : Type} (O : Ops E R σ) (A : ReAlg R σ)

/-- The needle of `str.indexof s y i` when `y` is a literal and `i` is `0`
(in the `str.indexof` case and the final `if (ge)` loop of
`regular_compiler::atom`). -/
def needle? (y i : E) : Option (List σ) := if O.num? i = some 0 then O.lit? y else none

/-- `x = "u"` for a string `x` (the case of `regular_compiler::atom` for
`x = "u"` and `"u" = x`, once the literal is on the right). -/
def strEq? (x y : E) : Option (E × R) :=
  if O.isStr x then (O.lit? y).map fun u => (x, A.lit u) else none

/-- `x = y` with a literal on either side (the case of
`regular_compiler::atom` for `x = "u"` and `"u" = x`). -/
def eqLit? (x y : E) : Option (E × R) :=
  if (O.lit? x).isSome then O.strEq? A y x else O.strEq? A x y

/-- `str.contains x y` (the two `str.contains` cases of
`regular_compiler::atom`). -/
def containsAtom (x y : E) : Option (Option (E × R)) :=
  match O.lit? y with
  | some u => some (some (x, A.containing u))
  | none =>
    match O.lit? x, O.maxLen y with
    | some u, some n => if n ≤ 1 then some (some (y, A.letters u)) else some none
    | _, _ => some none

/-- `str.prefixof x y` (the case of `regular_compiler::atom` for
`str.prefixof` and `str.suffixof`). -/
def prefixAtom (x y : E) : Option (Option (E × R)) :=
  match O.lit? x with
  | some u => some (some (y, A.cat (A.lit u) A.all))
  | none => some none

/-- `str.suffixof x y` (the case of `regular_compiler::atom` for
`str.prefixof` and `str.suffixof`). -/
def suffixAtom (x y : E) : Option (Option (E × R)) :=
  match O.lit? x with
  | some u => some (some (y, A.cat A.all (A.lit u)))
  | none => some none

section Arith

variable [DecidableEq E]

/-- The test in the final `if (ge)` loop of `regular_compiler::atom` for the
term `t` of `l`: the source `s` of `t = str.indexof s "c" 0` when `l` is
`t + b₀` with `b₀ ≥ 1` or `-t + str.len s + b₀` with `b₀ ≥ -1`. -/
def tautologyAt (l : AffineForm E) (t : E) : Option E :=
  match O.term t with
  | .index s y i =>
    match O.needle? y i with
    | some [_] =>
      if (l.terms.Perm [(t, 1)] ∧ 1 ≤ l.const) ∨
          (l.terms.Perm [(t, -1), (O.mkLen s, 1)] ∧ -1 ≤ l.const) then some s
      else none
    | _ => none
  | _ => none

/-- The final `if (ge)` loop of `regular_compiler::atom`. -/
def tautology (l : AffineForm E) : Option E := l.terms.findSome? fun p => O.tautologyAt l p.1

/-- The final `if (ge)` loop of `regular_compiler::atom` and the
`return false` after it: `s ∈ Σ*` for a `≥` that holds for every value of the
terms. -/
def tail (k : Cmp) (l : AffineForm E) : Option (E × R) :=
  if k = .ge then (O.tautology l).map fun s => (s, A.all) else none

/-- `str.indexof s y i ⋈ b` (the `str.indexof` case of
`regular_compiler::atom`), and the tail after it. -/
def indexCase (k : Cmp) (b : Int) (s y i : E) (l : AffineForm E) : Option (Option (E × R)) :=
  match O.needle? y i with
  | some u =>
    match A.indexAtom u k b with
    | some r => some (some (s, r))
    | none => some (O.tail A k l)
  | none => some (O.tail A k l)

/-- `t ⋈ b` for the one term `t` of `l` (the one-term case of
`regular_compiler::atom` from its bound check on), and the tail after it. -/
def single (k : Cmp) (b : Int) (t : E) (l : AffineForm E) : Option (Option (E × R)) :=
  if b < -4096 ∨ 4096 < b then some none
  else
    match O.term t with
    | .len s => if O.isStr s then some (some (s, A.lengthAtom k b)) else some none
    | .index s y i => O.indexCase A k b s y i l
    | .other => some (O.tail A k l)

/-- `l ⋈ 0` (`regular_compiler::atom` after it has built `l`). A coefficient
`-1` negates the constant and turns the comparison around. -/
def arithOf (k : Cmp) (l : AffineForm E) : Option (Option (E × R)) :=
  match l.terms with
  | [] => some (some (O.mkStr [], if k.holds l.const then A.all else A.empty))
  | [(t, a)] =>
    if a = 1 then O.single A k (-l.const) t l
    else if a = -1 then O.single A k.flip l.const t ⟨[(t, a)], -l.const⟩
    else some none
  | _ => some (O.tail A k l)

/-- A comparison `x ⋈ y` of integers (the integer comparisons of
`regular_compiler::atom`). -/
def arithAtom (k : Cmp) (x y : E) : Option (Option (E × R)) :=
  if O.isInt x then
    match O.lin x y with
    | some l => O.arithOf A k l
    | none => none
  else some none

/-- A comparison `x ⋈ y` (the `x = "u"` case and the integer comparisons of
`regular_compiler::atom`). -/
def relAtom (k : Cmp) (x y : E) : Option (Option (E × R)) :=
  if k = .eq then
    match O.eqLit? A x y with
    | some p => some (some p)
    | none => O.arithAtom A k x y
  else O.arithAtom A k x y

/-- `regular_compiler::atom`: `none` for a throw, `some none` for `false`,
and `some (some (s, r))` for `true` with `s ∈ r`. `fuel` is `257 - depth`. -/
def atom : Nat → E → Option (Option (E × R))
  | 0, _ => none
  | fuel + 1, e =>
    if O.isBinding e then some none
    else
      match O.view e with
      | .not x => (atom fuel x).map (Option.map fun p => (p.1, A.complement p.2))
      | .inRe s r => if O.isStr s && O.ground r then some (some (s, r)) else none
      | .contains x y => O.containsAtom A x y
      | .prefixOf x y => O.prefixAtom A x y
      | .suffixOf x y => O.suffixAtom A x y
      | .rel k x y => O.relAtom A k x y
      | _ => some none

end Arith

end Ops

namespace Ops.Sound

variable {E R σ : Type} [DecidableEq σ] {O : Ops E R σ} {A : ReAlg R σ} {M : Model E σ}

theorem needle_some (hO : O.Sound A M) {y i : E} {u : List σ} (h : O.needle? y i = some u) :
    M.int i = 0 ∧ O.isStr y = true ∧ M.str y = u := by
  unfold Ops.needle? at h
  split at h
  · rename_i hi
    exact ⟨hO.num_int hi, hO.lit_str h⟩
  · cases h

omit [DecidableEq σ] in
theorem strEq_some {x y : E} {p : E × R} (h : O.strEq? A x y = some p) :
    O.isStr x = true ∧ ∃ u, O.lit? y = some u ∧ p = (x, A.lit u) := by
  unfold Ops.strEq? at h
  split at h
  · rename_i hx
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hx, u, hu, rfl⟩
  · cases h

theorem eqLit_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {p : E × R}
    (he : O.view e = .rel .eq x y) (h : O.eqLit? A x y = some p) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.eqLit? at h
  split at h
  · obtain ⟨hys, u, hu, rfl⟩ := strEq_some h
    obtain ⟨hxs, hxu⟩ := hO.lit_str hu
    refine ⟨hys, ?_⟩
    show M.holds e ↔ A.L (A.lit u) (M.str y)
    rw [hO.eq_holds he hxs, hA.L_lit, hxu]
    exact eq_comm
  · obtain ⟨hxs, u, hu, rfl⟩ := strEq_some h
    obtain ⟨-, hyu⟩ := hO.lit_str hu
    refine ⟨hxs, ?_⟩
    show M.holds e ↔ A.L (A.lit u) (M.str x)
    rw [hO.eq_holds he hxs, hA.L_lit, hyu]

theorem containsAtom_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {p : E × R}
    (he : O.view e = .contains x y) (h : O.containsAtom A x y = some (some p)) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.containsAtom at h
  split at h
  · rename_i u hu
    cases h
    obtain ⟨hys, hyu⟩ := hO.lit_str hu
    have hxs : O.isStr x = true := (hO.contains_sort he).trans hys
    refine ⟨hxs, ?_⟩
    show M.holds e ↔ A.L (A.containing u) (M.str x)
    rw [hO.contains_holds he hxs, hA.L_containing, hyu]
  · split at h
    · rename_i u n hu hn
      split at h
      · rename_i hle
        cases h
        obtain ⟨hxs, hxu⟩ := hO.lit_str hu
        have hys : O.isStr y = true := (hO.contains_sort he).symm.trans hxs
        refine ⟨hys, ?_⟩
        show M.holds e ↔ A.L (A.letters u) (M.str y)
        rw [hO.contains_holds he hxs, hA.L_letters, hxu,
          Str.infix_of_length_le_one u (Nat.le_trans (hO.maxLen_bound hn hys) hle)]
      · cases h
    · cases h

theorem prefixAtom_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {p : E × R}
    (he : O.view e = .prefixOf x y) (h : O.prefixAtom A x y = some (some p)) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.prefixAtom at h
  split at h
  · rename_i u hu
    cases h
    obtain ⟨hxs, hxu⟩ := hO.lit_str hu
    have hys : O.isStr y = true := (hO.prefix_sort he).symm.trans hxs
    refine ⟨hys, ?_⟩
    show M.holds e ↔ A.L (A.cat (A.lit u) A.all) (M.str y)
    rw [hO.prefix_holds he hys, hA.L_prefix, hxu]
  · cases h

theorem suffixAtom_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {p : E × R}
    (he : O.view e = .suffixOf x y) (h : O.suffixAtom A x y = some (some p)) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.suffixAtom at h
  split at h
  · rename_i u hu
    cases h
    obtain ⟨hxs, hxu⟩ := hO.lit_str hu
    have hys : O.isStr y = true := (hO.suffix_sort he).symm.trans hxs
    refine ⟨hys, ?_⟩
    show M.holds e ↔ A.L (A.cat A.all (A.lit u)) (M.str y)
    rw [hO.suffix_holds he hys, hA.L_suffix, hxu]
  · cases h

section Arith

variable [DecidableEq E]

omit [DecidableEq σ] in
theorem tautologyAt_spec {l : AffineForm E} {t s : E} (h : O.tautologyAt l t = some s) :
    (∃ y i c, O.term t = .index s y i ∧ O.needle? y i = some [c]) ∧
      ((l.terms.Perm [(t, 1)] ∧ 1 ≤ l.const) ∨
        (l.terms.Perm [(t, -1), (O.mkLen s, 1)] ∧ -1 ≤ l.const)) := by
  unfold Ops.tautologyAt at h
  split at h
  · rename_i s' y i ht
    split at h
    · rename_i c hc
      split at h
      · rename_i hv
        cases h
        exact ⟨⟨y, i, c, ht, hc⟩, hv⟩
      · cases h
    · cases h
  · cases h

omit [DecidableEq σ] in
/-- A single term with a coefficient other than `1` never passes the test. -/
theorem tautologyAt_single {t t' : E} {a c : Int} (ha : a ≠ 1) :
    O.tautologyAt ⟨[(t, a)], c⟩ t' = none := by
  cases h : O.tautologyAt ⟨[(t, a)], c⟩ t' with
  | none => rfl
  | some s =>
    obtain ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := tautologyAt_spec h
    · exact absurd (Prod.mk.inj (List.cons.inj (List.perm_singleton.mp hp)).1).2 ha
    · exact absurd hp.length_eq (by simp)

omit [DecidableEq σ] in
/-- After a coefficient `-1` has negated the constant (`l.constant.neg()` in
`regular_compiler::atom`), the tail never fires. -/
theorem tail_single {k : Cmp} {t : E} {a c : Int} (ha : a ≠ 1) :
    O.tail A k ⟨[(t, a)], c⟩ = none := by
  have h1 : O.tautology ⟨[(t, a)], c⟩ = none :=
    List.findSome?_eq_none_iff.mpr fun _ _ => tautologyAt_single ha
  unfold Ops.tail
  rw [h1]
  split <;> rfl

/-- `l ≥ 0` holds for every value of the terms when a term of `l` passes the
test, since `-1 ≤ str.indexof s "c" 0 < |s|`. -/
theorem tautologyAt_some (hO : O.Sound A M) {l : AffineForm E} {t s : E}
    (h : O.tautologyAt l t = some s) : O.isStr s = true ∧ 0 ≤ l.value M.int := by
  obtain ⟨⟨y, i, c, ht, hc⟩, hv⟩ := tautologyAt_spec h
  obtain ⟨hi, hys, hyc⟩ := hO.needle_some hc
  have hss : O.isStr s = true := (hO.index_sort ht).trans hys
  have hidx : M.int t = Str.indexOf (M.str s) [c] 0 := by
    rw [hO.index_int ht hss, hyc, hi]
  have h1 := Str.neg_one_le_indexOf_zero (M.str s) [c]
  have h2 := Str.indexOf_single_lt_length c (M.str s)
  refine ⟨hss, ?_⟩
  rcases hv with ⟨hp, hc1⟩ | ⟨hp, hc1⟩
  · rw [AffineForm.value_of_perm hp]
    simp only [List.map, List.sum_cons, List.sum_nil, AffineForm.termValue]
    omega
  · have hlen := hO.len_int (hO.mkLen_term s) hss
    rw [AffineForm.value_of_perm hp]
    simp only [List.map, List.sum_cons, List.sum_nil, AffineForm.termValue]
    omega

theorem tautology_some (hO : O.Sound A M) {l : AffineForm E} {s : E}
    (h : O.tautology l = some s) : O.isStr s = true ∧ 0 ≤ l.value M.int := by
  obtain ⟨_, -, hp⟩ := List.exists_of_findSome?_eq_some h
  exact hO.tautologyAt_some hp

theorem tail_some (hO : O.Sound A M) {k : Cmp} {l : AffineForm E} {p : E × R}
    (h : O.tail A k l = some p) :
    k = .ge ∧ p.2 = A.all ∧ O.isStr p.1 = true ∧ 0 ≤ l.value M.int := by
  unfold Ops.tail at h
  split at h
  · rename_i hk
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hk, rfl, hO.tautology_some hs⟩
  · cases h

/-- The tail reads `l ⋈ 0` right. -/
theorem tail_reads (hO : O.Sound A M) (hA : A.Sound) {k : Cmp} {l : AffineForm E}
    {p : E × R} (h : O.tail A k l = some p) :
    O.isStr p.1 = true ∧ (k.holds (l.value M.int) ↔ A.L p.2 (M.str p.1)) := by
  obtain ⟨rfl, hp, hs, hv⟩ := hO.tail_some h
  rw [hp]
  exact ⟨hs, iff_of_true hv (hA.L_all _)⟩

theorem indexCase_some (hO : O.Sound A M) (hA : A.Sound) {k : Cmp} {b : Int}
    {t s y i : E} {l : AffineForm E} {p : E × R} (ht : O.term t = .index s y i)
    (h : O.indexCase A k b s y i l = some (some p)) :
    (O.isStr p.1 = true ∧ (k.holds (M.int t - b) ↔ A.L p.2 (M.str p.1))) ∨
      O.tail A k l = some p := by
  unfold Ops.indexCase at h
  split at h
  · rename_i u hu
    split at h
    · rename_i r hr
      cases h
      obtain ⟨hi, hys, hyu⟩ := hO.needle_some hu
      have hss : O.isStr s = true := (hO.index_sort ht).trans hys
      refine Or.inl ⟨hss, ?_⟩
      show k.holds (M.int t - b) ↔ A.L r (M.str s)
      rw [hA.L_indexAtom hr, hO.index_int ht hss, hyu, hi]
    · exact Or.inr (Option.some.inj h)
  · exact Or.inr (Option.some.inj h)

theorem single_some (hO : O.Sound A M) (hA : A.Sound) {k : Cmp} {b : Int} {t : E}
    {l : AffineForm E} {p : E × R} (h : O.single A k b t l = some (some p)) :
    (O.isStr p.1 = true ∧ (k.holds (M.int t - b) ↔ A.L p.2 (M.str p.1))) ∨
      O.tail A k l = some p := by
  unfold Ops.single at h
  split at h
  · cases h
  · split at h
    · rename_i s ht
      split at h
      · rename_i hs
        cases h
        refine Or.inl ⟨hs, ?_⟩
        show k.holds (M.int t - b) ↔ A.L (A.lengthAtom k b) (M.str s)
        rw [hA.L_lengthAtom, hO.len_int ht hs]
      · cases h
    · rename_i s y i ht
      exact hO.indexCase_some hA ht h
    · exact Or.inr (Option.some.inj h)

/-- `arithOf` reads `l ⋈ 0` right. -/
theorem arithOf_some (hO : O.Sound A M) (hA : A.Sound) {k : Cmp} {l : AffineForm E}
    {p : E × R} (h : O.arithOf A k l = some (some p)) :
    O.isStr p.1 = true ∧ (k.holds (l.value M.int) ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.arithOf at h
  split at h
  · rename_i hl
    cases h
    have hv : l.value M.int = l.const := by simp [AffineForm.value, hl]
    refine ⟨(hO.mkStr_str []).1, ?_⟩
    dsimp only
    rw [hv]
    split
    · rename_i hk
      exact iff_of_true hk (hA.L_all _)
    · rename_i hk
      exact iff_of_false hk (hA.L_empty _)
  · rename_i t a hl
    have hv : l.value M.int = a * M.int t + l.const := by
      simp [AffineForm.value, AffineForm.termValue, hl]
    split at h
    · rename_i ha1
      rcases hO.single_some hA h with ⟨hs, hr⟩ | htl
      · have hv' : l.value M.int = M.int t - -l.const := by
          rw [hv, ha1]
          omega
        rw [hv']
        exact ⟨hs, hr⟩
      · exact hO.tail_reads hA htl
    · split at h
      · rename_i ha1 ham
        rcases hO.single_some hA h with ⟨hs, hr⟩ | htl
        · have hv' : -l.value M.int = M.int t - l.const := by
            rw [hv, ham]
            omega
          refine ⟨hs, ?_⟩
          rw [← Cmp.flip_holds k, hv']
          exact hr
        · rw [tail_single ha1] at htl
          cases htl
      · cases h
  · exact hO.tail_reads hA (Option.some.inj h)

theorem arithAtom_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {k : Cmp} {p : E × R}
    (he : O.view e = .rel k x y) (h : O.arithAtom A k x y = some (some p)) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.arithAtom at h
  split at h
  · rename_i hx
    split at h
    · rename_i l hl
      obtain ⟨hs, hr⟩ := hO.arithOf_some hA h
      refine ⟨hs, ?_⟩
      rw [hO.rel_holds he hx, hO.lin_value hl hx]
      exact hr
    · cases h
  · cases h

theorem relAtom_some (hO : O.Sound A M) (hA : A.Sound) {e x y : E} {k : Cmp} {p : E × R}
    (he : O.view e = .rel k x y) (h : O.relAtom A k x y = some (some p)) :
    O.isStr p.1 = true ∧ (M.holds e ↔ A.L p.2 (M.str p.1)) := by
  unfold Ops.relAtom at h
  split at h
  · rename_i hk
    subst hk
    split at h
    · rename_i q hq
      have hr := hO.eqLit_some hA he hq
      cases h
      exact hr
    · exact hO.arithAtom_some hA he h
  · exact hO.arithAtom_some hA he h

/-- `atom` is sound: when it reads `e` as `s ∈ r`, then `s` is a string and `e`
holds exactly when the value of `s` is in `r`. -/
theorem atom_correct (hO : O.Sound A M) (hA : A.Sound) :
    ∀ (fuel : Nat) {e s : E} {r : R}, O.atom A fuel e = some (some (s, r)) →
      O.isStr s = true ∧ (M.holds e ↔ A.L r (M.str s))
  | 0, _, _, _, h => by cases h
  | fuel + 1, e, s, r, h => by
    rw [Ops.atom] at h
    split at h
    · cases h
    · split at h
      · rename_i x hx
        obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨s', r'⟩, rfl, h2⟩ := Option.map_eq_some_iff.mp hq'
        obtain ⟨hs, hr⟩ := atom_correct hO hA fuel hq
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨hs, ?_⟩
        rw [hO.not_holds hx, hr, hA.L_complement]
      · rename_i s0 r0 hx
        split at h
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          have hr := hO.inRe_holds hx hg.1 hg.2
          have hs := hg.1
          cases h
          exact ⟨hs, hr⟩
        · cases h
      · rename_i x y hx
        exact hO.containsAtom_some hA hx h
      · rename_i x y hx
        exact hO.prefixAtom_some hA hx h
      · rename_i x y hx
        exact hO.suffixAtom_some hA hx h
      · rename_i k x y hx
        exact hO.relAtom_some hA hx h
      · cases h

end Arith

end Ops.Sound

/-! ## Z3's regexes -/

section ZREAlg

variable {α σ : Type}

/-- `u.re.is_complement` on `ZRE`. -/
def zreCompArg? : ZRE α σ → Option (ZRE α σ)
  | .comp x => some x
  | _ => none

variable [EBA α σ]

/-- The regexes of `ZRE`, where `single c` is the class of the one letter
`c`. -/
def zreAlg (single : σ → α) : ReAlg (ZRE α σ) σ where
  L := ZRE.L
  empty := .empty
  epsilon := .lit []
  all := .all
  character := .allchar
  lit := .lit
  cat := .concat
  join := .union
  meet := .inter
  star := .star
  loop r lo hi := .loop r lo (some hi)
  comp := .comp
  isComp? := zreCompArg?
  isEmpty := ZRE.isEmpty
  isFullSeq := ZRE.isFullSeq
  notChar c := .cls (EBA.compl (single c))

/-- On `ZRE`, `complement` is `ZRE.complement`. -/
theorem zreAlg_complement (single : σ → α) (x : ZRE α σ) :
    (zreAlg single).complement x = ZRE.complement x := by
  cases x <;> rfl

/-- `zreAlg single` is sound when `single c` holds of `c` alone. -/
theorem zreAlg_sound {single : σ → α}
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) : (zreAlg single).Sound where
  L_empty _ h := h
  L_epsilon _ := Iff.rfl
  L_all _ := trivial
  L_character _ := Iff.rfl
  L_lit _ _ := Iff.rfl
  L_cat _ _ _ := Iff.rfl
  L_join _ _ _ := Iff.rfl
  L_meet _ _ _ := Iff.rfl
  L_star _ _ := Iff.rfl
  L_loop _ _ _ _ := Iff.rfl
  L_comp _ _ := Iff.rfl
  L_isComp := @fun x _ h _ => by
    cases x <;> cases h
    exact Iff.rfl
  L_isEmpty := @fun x h w => ZRE.not_L_of_isEmpty (r := x) h w
  L_isFullSeq := @fun x h w => ZRE.L_of_isFullSeq (r := x) h w
  L_notChar c w := by
    have key : ∀ d, EBA.models (EBA.compl (single c)) d = true ↔ d ≠ c := by
      intro d
      rw [EBA.models_compl, ne_eq, ← hsingle c d]
      cases EBA.models (single c) d <;> simp
    show (∃ d, w = [d] ∧ EBA.models (EBA.compl (single c)) d = true) ↔ _
    simp only [key]

end ZREAlg

/-- `range_predicate::singleton` of a letter. -/
def rangeSingle (maxChar : Nat) (c : Alphabet maxChar) : RangePred maxChar :=
  RangePred.singleton maxChar c.val (Nat.le_of_lt_succ c.isLt)

theorem rangeSingle_correct (maxChar : Nat) (c d : Alphabet maxChar) :
    EBA.models (rangeSingle maxChar c) d = true ↔ d = c := by
  show (RangePred.singleton maxChar c.val _).modelsB d = true ↔ d = c
  rw [RangePred.singleton_correct]
  exact ⟨Fin.ext, congrArg Fin.val⟩

/-- The regexes of Z3: `ZRE` with range predicates as the classes. -/
theorem rangeAlg_sound (maxChar : Nat) : (zreAlg (rangeSingle maxChar)).Sound :=
  zreAlg_sound (rangeSingle_correct maxChar)

/-- `atom_correct` for the regexes of Z3. -/
theorem atom_correct_range {E : Type} [DecidableEq E] {maxChar : Nat}
    {O : Ops E (ZRE (RangePred maxChar) (Alphabet maxChar)) (Alphabet maxChar)}
    {M : Model E (Alphabet maxChar)} (hO : O.Sound (zreAlg (rangeSingle maxChar)) M)
    (fuel : Nat) {e s : E} {r : ZRE (RangePred maxChar) (Alphabet maxChar)}
    (h : O.atom (zreAlg (rangeSingle maxChar)) fuel e = some (some (s, r))) :
    O.isStr s = true ∧ (M.holds e ↔ r.L (M.str s)) :=
  hO.atom_correct (rangeAlg_sound maxChar) fuel h

end Z3SeqProofs.SeqRegular.Compiler
