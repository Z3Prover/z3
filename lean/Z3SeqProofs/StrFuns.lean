/-
SMT-LIB string functions over words `List σ`, as the seq-regular simplifier
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) reasons about them.
Integer arguments are `Int`, as in SMT-LIB 2.6.

* `str.substr w i n` is the longest substring of `w` of length at most `n`
  that starts at position `i`. It is ε when `n` is negative or `i` lies
  outside `[0, |w| - 1]` (`substr_eq_smtlib`).
* `str.at w i` is `str.substr w i 1`.
* `str.indexof w t i` is the first position `j ≥ i` at which `t` occurs in
  `w`, or `-1` if there is none. It is `-1` when `i` lies outside `[0, |w|]`,
  and `i` itself when `t` is empty and `i` lies inside.
* `str.replace w t t'` replaces the first occurrence of `t` in `w` by `t'`.
  For an empty `t` it prepends `t'`; when `t` does not occur, it is `w`.
* `str.replace_all w t t'` is defined only for a one-letter needle `t = [a]`
  (`replaceAllChar`). There it maps every `a` to `t'` and fixes the other
  letters, so it is a monoid morphism.
* `str.contains`, `str.prefixof` and `str.suffixof` are Lean's `<:+:`, `<+:`
  and `<:+`.

`zstring::extract`, `indexofu`, `replace` and `contains`
(`src/util/zstring.cpp`) compute the same functions.

The first-occurrence lemmas are the catalogue's L3 (`firstIdx_single_eq_some_iff`
and the uniqueness of the split, `split_single_unique`) and its version for
longer needles (`firstIdx_eq_some_iff`).
-/
namespace Z3SeqProofs.Str

variable {σ : Type}

/-- `str.substr w i n`. The SMT-LIB conditions `i < |w|` and `0 < n` need no
test of their own: `drop` and `take` already give `[]` there. -/
def substr (w : List σ) (i n : Int) : List σ :=
  if 0 ≤ i then (w.drop i.toNat).take n.toNat else []

/-- `str.at w i`. -/
def strAt (w : List σ) (i : Int) : List σ := substr w i 1

theorem substr_eq_smtlib (w : List σ) (i n : Int) :
    substr w i n =
      if 0 ≤ i ∧ i < w.length ∧ 0 < n then (w.drop i.toNat).take n.toNat else [] := by
  unfold substr
  by_cases h0 : 0 ≤ i
  · by_cases h1 : i < w.length
    · by_cases h2 : 0 < n
      · simp [h0, h1, h2]
      · have h3 : n.toNat = 0 := by omega
        simp [h0, h2, h3]
    · have h3 : w.length ≤ i.toNat := by omega
      simp [h0, h1, List.drop_eq_nil_of_le h3]
  · simp [h0]

theorem substr_of_neg (w : List σ) {i : Int} (n : Int) (h : i < 0) : substr w i n = [] := by
  simp [substr, show ¬ 0 ≤ i by omega]

theorem substr_of_nonpos (w : List σ) (i : Int) {n : Int} (h : n ≤ 0) : substr w i n = [] := by
  unfold substr
  split <;> simp [show n.toNat = 0 by omega]

theorem substr_natCast (w : List σ) (k n : Nat) : substr w k n = (w.drop k).take n := by
  simp [substr]

theorem substr_zero (w : List σ) (n : Int) : substr w 0 n = w.take n.toNat := by
  simp [substr]

/-- `substr` at integer arguments that are known to be naturals. -/
theorem substr_eq_of_eq {w : List σ} {i n : Int} {i' n' : Nat} (hi : i = i') (hn : n = n') :
    substr w i n = (w.drop i').take n' := by
  subst hi hn
  exact substr_natCast w i' n'

theorem strAt_natCast (w : List σ) (k : Nat) : strAt w k = (w.drop k).take 1 := by
  simp [strAt, substr]

theorem strAt_of_neg (w : List σ) {i : Int} (h : i < 0) : strAt w i = [] :=
  substr_of_neg w 1 h

/-- `str.at w (|w| - 1)` is the last letter. -/
theorem strAt_last (w : List σ) (a : σ) :
    strAt (w ++ [a]) (((w ++ [a]).length : Int) - 1) = [a] := by
  have h : ((w ++ [a]).length : Int) - 1 = ((w.length : Nat) : Int) := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [h, strAt_natCast, List.drop_left' rfl]
  rfl

theorem take_one_eq_nil_iff (v : List σ) : v.take 1 = [] ↔ v = [] := by
  cases v <;> simp

theorem prefix_infix {t w : List σ} (h : t <+: w) : t <:+: w :=
  let ⟨y, hy⟩ := h
  ⟨[], y, by simp [hy]⟩

theorem infix_cons_iff' (t : List σ) (a : σ) (w : List σ) :
    t <:+: a :: w ↔ t <+: a :: w ∨ t <:+: w := by
  constructor
  · rintro ⟨s, u, h⟩
    cases s with
    | nil => exact Or.inl ⟨u, by simpa using h⟩
    | cons b s' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨s', u, h.2⟩
  · rintro (h | ⟨s, u, h⟩)
    · exact prefix_infix h
    · exact ⟨a :: s, u, by simp [h]⟩

theorem singleton_infix_iff (c : σ) (w : List σ) : [c] <:+: w ↔ c ∈ w := by
  constructor
  · rintro ⟨s, u, rfl⟩
    simp
  · intro hc
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hc
    exact ⟨x, y, by simp⟩

/-- A word of length at most 1 is an infix of `u` when it is ε or one of the
letters of `u`. -/
theorem infix_of_length_le_one {v : List σ} (u : List σ) (h : v.length ≤ 1) :
    v <:+: u ↔ v = [] ∨ ∃ c ∈ u, v = [c] := by
  match v, h with
  | [], _ => exact ⟨fun _ => Or.inl rfl, fun _ => List.nil_infix⟩
  | [c], _ =>
    rw [singleton_infix_iff]
    constructor
    · intro hc
      exact Or.inr ⟨c, hc, rfl⟩
    · rintro (h | ⟨d, hd, h⟩)
      · cases h
      · simp only [List.cons.injEq, and_true] at h
        subst h
        exact hd
  | _ :: _ :: _, h => simp at h

section Occurrence

variable [DecidableEq σ]

/-- The first position at which `t` occurs in `w`. -/
def firstIdx (t : List σ) : List σ → Option Nat
  | []     => if t.isPrefixOf [] then some 0 else none
  | a :: w => if t.isPrefixOf (a :: w) then some 0 else (firstIdx t w).map (· + 1)

/-- `str.indexof w t i`. -/
def indexOf (w t : List σ) (i : Int) : Int :=
  if 0 ≤ i ∧ i ≤ w.length then
    match firstIdx t (w.drop i.toNat) with
    | some j => i + j
    | none   => -1
  else -1

/-- `str.replace w t t'`. -/
def replace (w t t' : List σ) : List σ :=
  match firstIdx t w with
  | some j => w.take j ++ t' ++ w.drop (j + t.length)
  | none   => w

/-- `str.replace_all w [a] v`: the morphism that maps `a` to `v` and fixes the
other letters. -/
def replaceAllChar (w : List σ) (a : σ) (v : List σ) : List σ :=
  w.flatMap (fun c => if c = a then v else [c])

theorem isPrefixOf_iff (t w : List σ) : t.isPrefixOf w = true ↔ t <+: w :=
  List.isPrefixOf_iff_prefix

/-- The first occurrence of `t` in `w` is at `j`: `w = x ++ t ++ y` with
`|x| = j`, and no occurrence starts earlier. -/
theorem firstIdx_eq_some_iff (t w : List σ) (j : Nat) :
    firstIdx t w = some j ↔
      (∃ x y, w = x ++ t ++ y ∧ x.length = j) ∧
      ∀ x y, w = x ++ t ++ y → j ≤ x.length := by
  induction w generalizing j with
  | nil =>
      simp only [firstIdx]
      by_cases ht : t = []
      · subst ht
        simp only [List.isPrefixOf, ite_true, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨⟨[], [], by simp, rfl⟩, fun _ _ _ => Nat.zero_le _⟩
        · rintro ⟨⟨x, y, hxy, rfl⟩, -⟩
          have : x = [] := by
            cases x with
            | nil => rfl
            | cons _ _ => simp at hxy
          simp [this]
      · have hp : t.isPrefixOf [] = false := by
          cases t with
          | nil => exact absurd rfl ht
          | cons _ _ => rfl
        simp only [hp, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
        rintro ⟨⟨x, y, hxy, -⟩, -⟩
        apply ht
        have := congrArg List.length hxy
        simp only [List.length_append, List.length_nil] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
  | cons a w ih =>
      simp only [firstIdx]
      by_cases hp : t <+: a :: w
      · rw [ite_eq_left ((isPrefixOf_iff t (a :: w)).mpr hp)]
        obtain ⟨y0, hy0⟩ := hp
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨⟨[], y0, by simp [hy0], rfl⟩, fun _ _ _ => Nat.zero_le _⟩
        · rintro ⟨-, hmin⟩
          have := hmin [] y0 (by simp [hy0])
          simp at this
          omega
      · rw [ite_eq_right (fun h => hp ((isPrefixOf_iff t (a :: w)).mp h))]
        constructor
        · intro h
          obtain ⟨j', hj', rfl⟩ : ∃ j', firstIdx t w = some j' ∧ j = j' + 1 := by
            cases hf : firstIdx t w with
            | none => simp [hf] at h
            | some j' => simp [hf] at h; exact ⟨j', rfl, h.symm⟩
          obtain ⟨⟨x, y, hxy, hx⟩, hmin⟩ := (ih j').mp hj'
          refine ⟨⟨a :: x, y, by simp [hxy], by simp [hx]⟩, ?_⟩
          intro x' y' hw
          cases x' with
          | nil => exact absurd ⟨y', by simpa using hw.symm⟩ hp
          | cons b x'' =>
              simp only [List.cons_append, List.cons.injEq] at hw
              have := hmin x'' y' hw.2
              simp
              omega
        · rintro ⟨⟨x, y, hxy, hx⟩, hmin⟩
          cases x with
          | nil => exact absurd ⟨y, by simpa using hxy.symm⟩ hp
          | cons b x'' =>
              simp only [List.cons_append, List.cons.injEq] at hxy
              have hj : j = x''.length + 1 := by simp at hx; omega
              have hin : firstIdx t w = some x''.length := by
                refine (ih _).mpr ⟨⟨x'', y, hxy.2, rfl⟩, ?_⟩
                intro x' y' hw
                have := hmin (a :: x') y' (by simp [hw])
                simp at this
                omega
              simp [hin, hj]

theorem firstIdx_eq_none_iff (t w : List σ) : firstIdx t w = none ↔ ¬ t <:+: w := by
  induction w with
  | nil =>
      simp only [firstIdx]
      by_cases ht : t = []
      · subst ht
        simp [List.isPrefixOf]
      · have hp : t.isPrefixOf [] = false := by
          cases t with
          | nil => exact absurd rfl ht
          | cons _ _ => rfl
        simp only [hp, Bool.false_eq_true, ite_false, true_iff]
        rintro ⟨s, u, h⟩
        apply ht
        have := congrArg List.length h
        simp only [List.length_append, List.length_nil] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
  | cons a w ih =>
      simp only [firstIdx]
      by_cases hp : t <+: a :: w
      · rw [ite_eq_left ((isPrefixOf_iff t (a :: w)).mpr hp)]
        simp only [reduceCtorEq, false_iff, Classical.not_not]
        exact prefix_infix hp
      · rw [ite_eq_right (fun h => hp ((isPrefixOf_iff t (a :: w)).mp h)), infix_cons_iff']
        simp [ih, hp]

theorem firstIdx_single_eq_some_iff (c : σ) (w : List σ) (j : Nat) :
    firstIdx [c] w = some j ↔ ∃ x y, w = x ++ c :: y ∧ c ∉ x ∧ j = x.length := by
  induction w generalizing j with
  | nil =>
      simp only [firstIdx, List.isPrefixOf, Bool.false_eq_true, ite_false, reduceCtorEq,
        false_iff, not_exists, not_and]
      intro x y h
      cases x <;> simp at h
  | cons a w ih =>
      simp only [firstIdx, List.isPrefixOf, Bool.and_true]
      by_cases hca : c = a
      · subst hca
        simp only [beq_self_eq_true, ite_true, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨[], w, rfl, by simp, rfl⟩
        · rintro ⟨x, y, hxy, hcx, rfl⟩
          cases x with
          | nil => rfl
          | cons b x' =>
              simp only [List.cons_append, List.cons.injEq] at hxy
              exact absurd (hxy.1 ▸ List.mem_cons_self) hcx
      · have hb : (c == a) = false := by simp [hca]
        simp only [hb, Bool.false_eq_true, ite_false]
        constructor
        · intro h
          cases hf : firstIdx [c] w with
          | none => simp [hf] at h
          | some j' =>
              simp only [hf, Option.map_some, Option.some.injEq] at h
              obtain ⟨x, y, hxy, hcx, rfl⟩ := (ih j').mp hf
              refine ⟨a :: x, y, by simp [hxy], ?_, by simp [← h]⟩
              simp only [List.mem_cons, not_or]
              exact ⟨hca, hcx⟩
        · rintro ⟨x, y, hxy, hcx, rfl⟩
          cases x with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hxy
              exact absurd hxy.1.symm hca
          | cons b x' =>
              simp only [List.cons_append, List.cons.injEq] at hxy
              simp only [List.mem_cons, not_or] at hcx
              have := (ih x'.length).mpr ⟨x', y, hxy.2, hcx.2, rfl⟩
              simp [this]

theorem firstIdx_single_eq_none_iff (c : σ) (w : List σ) : firstIdx [c] w = none ↔ c ∉ w := by
  rw [firstIdx_eq_none_iff]
  constructor
  · intro h hc
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hc
    exact h ⟨x, y, by simp⟩
  · rintro h ⟨s, u, rfl⟩
    exact h (by simp)

/-- L3, uniqueness: a word splits at most one way around a first `c`. -/
theorem split_single_unique {c : σ} {x y x' y' : List σ}
    (h : x ++ c :: y = x' ++ c :: y') (hx : c ∉ x) (hx' : c ∉ x') : x = x' ∧ y = y' := by
  have h1 := (firstIdx_single_eq_some_iff c (x ++ c :: y) x.length).mpr ⟨x, y, rfl, hx, rfl⟩
  have h2 := (firstIdx_single_eq_some_iff c (x ++ c :: y) x'.length).mpr ⟨x', y', h, hx', rfl⟩
  rw [h1] at h2
  have hl : x.length = x'.length := Option.some.inj h2
  obtain ⟨rfl, h3⟩ := List.append_inj h hl
  exact ⟨rfl, (List.cons.inj h3).2⟩

theorem indexOf_zero (w t : List σ) :
    indexOf w t 0 = match firstIdx t w with
      | some j => (j : Int)
      | none   => -1 := by
  simp only [indexOf, Int.le_refl, Int.natCast_nonneg, and_self, ite_true, Int.toNat_zero,
    List.drop_zero, Int.zero_add]

/-- `str.indexof s c 0` for a letter `c`: either `c` does not occur in `s` and
the index is `-1`, or `s = x ++ c :: y` with no `c` in `x` and the index is
`|x|`. -/
theorem indexOf_single_cases (c : σ) (s : List σ) :
    (c ∉ s ∧ indexOf s [c] 0 = -1) ∨
      ∃ x y, s = x ++ c :: y ∧ c ∉ x ∧ indexOf s [c] 0 = x.length := by
  rw [indexOf_zero]
  cases h : firstIdx [c] s with
  | none => exact Or.inl ⟨(firstIdx_single_eq_none_iff c s).mp h, rfl⟩
  | some j =>
    obtain ⟨x, y, hs, hx, rfl⟩ := (firstIdx_single_eq_some_iff c s j).mp h
    exact Or.inr ⟨x, y, hs, hx, rfl⟩

/-- `str.indexof w t 0` is `-1` when `t` does not occur in `w`, and a position
`≥ 0` when it does. -/
theorem indexOf_zero_cases (w t : List σ) :
    (¬ t <:+: w ∧ indexOf w t 0 = -1) ∨ (t <:+: w ∧ 0 ≤ indexOf w t 0) := by
  rw [indexOf_zero]
  cases h : firstIdx t w with
  | none => exact Or.inl ⟨(firstIdx_eq_none_iff t w).mp h, rfl⟩
  | some j =>
    obtain ⟨⟨x, y, hxy, -⟩, -⟩ := (firstIdx_eq_some_iff t w j).mp h
    exact Or.inr ⟨⟨x, y, hxy.symm⟩, Int.natCast_nonneg j⟩

theorem indexOf_zero_nonneg_iff (w t : List σ) : 0 ≤ indexOf w t 0 ↔ t <:+: w := by
  rcases indexOf_zero_cases w t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h
      omega
    · intro h
      exact absurd h h1
  · exact ⟨fun _ => h1, fun _ => h2⟩

theorem neg_one_le_indexOf_zero (w t : List σ) : -1 ≤ indexOf w t 0 := by
  rcases indexOf_zero_cases w t with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- A letter found in `s` is found at a position before `|s|`. -/
theorem indexOf_single_lt_length (c : σ) (s : List σ) : indexOf s [c] 0 < s.length := by
  rcases indexOf_single_cases c s with ⟨-, h⟩ | ⟨x, y, rfl, -, h⟩
  · omega
  · rw [h]
    simp only [List.length_append, List.length_cons]
    omega

end Occurrence

end Z3SeqProofs.Str
