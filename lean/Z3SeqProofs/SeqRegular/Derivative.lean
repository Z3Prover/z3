import Z3SeqProofs.SeqRegular.Replace
import Z3SeqProofs.Reverse

/-
`regular_compiler::derivative_char`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) takes the derivative of a
regex by a letter. `dchar` builds it over the regexes of `ZRE.lean` as the C++
does, and gives `none` on the nodes on which the C++ gives up.
`dchar_correct`: a result `r'` of `dchar r c` holds the words `w` with
`c :: w` in `r`. The cases, in the order in which the C++ tries them:

* `re.empty` and the full language: `re.empty` and `re.all`.
* A character class `p` (`seq::regex_to_range_predicate`, `asClass?`): ε if
  `c` is in `p`, and `re.empty` if not.
* A literal: the rest of the literal if it starts with `c`, and `re.empty` if
  not.
* `re.union`, `re.inter`, `re.comp` and `re.diff`: the same operator on the
  derivatives of the operands. `re.diff x y` gives the intersection of `dx`
  with the `complement` of `dy`.
* `x·y`: `dx·y`, and `dx·y ∪ dy` when `x` is nullable.
* `x*`: `dx·x*`.
* `x{lo,hi}` for a class `x` and a bound `hi`: `re.empty` when `hi = 0` or `c`
  is not in the class, and `x{lo-1,hi-1}` otherwise, where `lo - 1` stops at
  `0`.
* Every other node: the C++ gives up.

`regular_compiler::nullable` asks `seq_rewriter::is_nullable` whether ε is in
a regex, and gives up unless the answer is `true` or `false`. `ZRE.nullable`
always answers, by the rules of `null` in `Derivatives.lean` extended to the
nodes of `ZRE`, and `nullable_iff` shows that its answers are right. The C++
trusts the answers of `is_nullable` to be right in the same way. Where
`is_nullable` gives no answer, the C++ gives up and the model goes on.

`regular_compiler::reverse` is `seq_rewriter::mk_reverse` (`seq_rewriter.h`).
It pushes the reversal inward with `seq_rewriter::mk_re_reverse`
(`seq_rewriter.cpp`), and keeps a `re.reverse` node only around a node
outside `ZRE`. `rev` does the same: a concatenation swaps its operands, a
literal reverses its word, `re.empty`, `re.all`, `re.allchar` and the classes
stay, `re.reverse` goes away, and the other nodes map through. `L_rev`:
`rev r` holds the reversals of the words of `r`.

`regular_compiler::derivative` folds `derivative_char` over a word, and
`foldlM_dchar_sound` (`Replace.lean`) lifts `dchar_correct` to words. The
rewrites that use it:

* `regular_compiler::replace_preimage` with an empty needle:
  `replacePre_dchar_correct`.
* `regular_compiler::preimage` of `u ++ s` for a literal `u`: `prePrepend`,
  with `s ∈ r' ↔ u ++ s ∈ r` (`prePrepend_correct`).
* `preimage` of `s ++ u` for a literal `u`: `preAppend`, which also uses
  `reverse`, with `s ∈ r' ↔ s ++ u ∈ r` (`preAppend_correct`).
* `regular_compiler::membership`, which decides `t ∈ r` for a literal `t` by
  whether the derivative of `r` by `t` is nullable (`membership_correct`).

What the model leaves out:

* The C++ gives up past a recursion depth of 256 and past a number of steps,
  and when Z3 is canceled (the depth check of `derivative_char`, and
  `regular_compiler::tick`). These limits only make the rewrites fail, so the
  model has none of them.
* `join`, `meet`, `cat` and `rw.mk_loop` build regexes with smart constructors
  of `seq_rewriter`, which the model writes as the plain nodes (see
  `Basic.lean` and `Replace.lean`), and `complement` is `ZRE.complement`.
  `lit` and the literal case of `mk_re_reverse` build `str.to_re` of a literal
  with `seq_rewriter::mk_to_re`, which leaves it unchanged. Otherwise
  `mk_re_reverse` rebuilds its regex with `mk_re_append`, `mk_union`,
  `mk_inter`, `mk_complement`, `mk_star` and `mk_loop`, which
  `SeqRewriter.lean` models, and with `mk_plus`, `mk_opt` and `mk_diff`, which
  the model trusts to keep the languages of `re.+`, `re.opt` and `re.diff`.
* A smart constructor may give a regex of another shape than the plain node,
  so on the next letter of a word the C++ may take another case than the
  model. `foldlM_dchar_sound` needs only that each call gives the derivative
  of the regex it is passed, and `dchar_correct` shows this for every regex
  built from `ZRE` nodes.
* The loop case of `derivative_char` passes `chars` to
  `seq::regex_to_range_predicate` again after the call of the class case
  failed. `regex_to_range_predicate` sets its result on every path that
  succeeds, so what the first call left in `chars` is never read.
* The concatenation case can put `y` into its result without examining it
  (see `ZRE.lean`).
-/
namespace Z3SeqProofs.SeqRegular

open Z3SeqProofs.Str

/-! ## Reversing a repetition -/

section RevPred

variable {σ : Type}

/-- If `P` holds the reversals of the words of `Q`, then `P*` holds the
reversals of the words of `Q*`. -/
theorem starL_rev_iff {P Q : List σ → Prop} (h : ∀ w, P w ↔ Q w.reverse) (w : List σ) :
    starL P w ↔ starL Q w.reverse := by
  constructor
  · intro hw
    have := starL_reverse (starL_mono (fun v hv => (h v).mp hv) hw)
    exact starL_mono (fun v hv => by simpa using hv) this
  · intro hw
    have := starL_reverse hw
    rw [List.reverse_reverse] at this
    exact starL_mono (fun v hv => (h v).mpr hv) this

/-- If `P` holds the reversals of the words of `Q`, then `P{lo,hi}` holds the
reversals of the words of `Q{lo,hi}`. -/
theorem loopL_rev_iff {P Q : List σ → Prop} (h : ∀ w, P w ↔ Q w.reverse) (lo : Nat)
    (hi : Option Nat) (w : List σ) : loopL P lo hi w ↔ loopL Q lo hi w.reverse := by
  constructor
  · rintro ⟨k, h1, h2, hk⟩
    have := powL_reverse (powL_mono (fun v hv => (h v).mp hv) hk)
    exact ⟨k, h1, h2, powL_mono (fun v hv => by simpa using hv) this⟩
  · rintro ⟨k, h1, h2, hk⟩
    have := powL_reverse hk
    rw [List.reverse_reverse] at this
    exact ⟨k, h1, h2, powL_mono (fun v hv => (h v).mpr hv) this⟩

end RevPred

namespace ZRE

section Shape

variable {α σ : Type}

/-- Whether ε is in a regex: what `regular_compiler::nullable` asks
`seq_rewriter::is_nullable`. -/
def nullable : ZRE α σ → Bool
  | .empty => false
  | .all => true
  | .allchar => false
  | .cls _ => false
  | .lit w => w.isEmpty
  | .concat x y => x.nullable && y.nullable
  | .union x y => x.nullable || y.nullable
  | .inter x y => x.nullable && y.nullable
  | .diff x y => x.nullable && !y.nullable
  | .comp x => !x.nullable
  | .star _ => true
  | .plus x => x.nullable
  | .opt _ => true
  | .loop x lo hi => hi.all (fun n => decide (lo ≤ n)) && (lo == 0 || x.nullable)
  | .reverse x => x.nullable

/-- `regular_compiler::reverse`: `seq_rewriter::mk_reverse`, which pushes the
reversal inward. -/
def rev : ZRE α σ → ZRE α σ
  | .empty => .empty
  | .all => .all
  | .allchar => .allchar
  | .cls p => .cls p
  | .lit w => .lit w.reverse
  | .concat x y => .concat y.rev x.rev
  | .union x y => .union x.rev y.rev
  | .inter x y => .inter x.rev y.rev
  | .diff x y => .diff x.rev y.rev
  | .comp x => .comp x.rev
  | .star x => .star x.rev
  | .plus x => .plus x.rev
  | .opt x => .opt x.rev
  | .loop x lo hi => .loop x.rev lo hi
  | .reverse x => x

end Shape

variable {α σ : Type} [EBA α σ]

/-! ## Nullability -/

/-- `nullable` answers whether ε is in the regex. -/
theorem nullable_iff (r : ZRE α σ) : r.nullable = true ↔ r.L [] := by
  induction r with
  | empty => simp [nullable, L]
  | all => simp [nullable, L]
  | allchar => simp [nullable, L]
  | cls p => simp [nullable, L]
  | lit w => cases w <;> simp [nullable, L]
  | concat x y ihx ihy =>
    simp only [nullable, Bool.and_eq_true, ihx, ihy]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨[], [], rfl, hx, hy⟩
    · rintro ⟨w1, w2, h, hx, hy⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      exact ⟨hx, hy⟩
  | union x y ihx ihy => simp only [nullable, Bool.or_eq_true, L, ihx, ihy]
  | inter x y ihx ihy => simp only [nullable, Bool.and_eq_true, L, ihx, ihy]
  | diff x y ihx ihy =>
    show (x.nullable && !y.nullable) = true ↔ x.L [] ∧ ¬ y.L []
    rw [← ihx, ← ihy]
    cases x.nullable <;> cases y.nullable <;> decide
  | comp x ih =>
    show (!x.nullable) = true ↔ ¬ x.L []
    rw [← ih]
    cases x.nullable <;> decide
  | star x => exact iff_of_true rfl starL.nil
  | plus x ih =>
    show x.nullable = true ↔ ∃ w1 w2, [] = w1 ++ w2 ∧ x.L w1 ∧ starL x.L w2
    rw [ih]
    constructor
    · intro hx
      exact ⟨[], [], rfl, hx, starL.nil⟩
    · rintro ⟨w1, w2, h, hx, -⟩
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h.symm
      exact hx
  | opt x => exact iff_of_true rfl (Or.inl rfl)
  | loop x lo hi ih =>
    simp only [nullable, L, loopL, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih,
      powL_nil_iff]
    constructor
    · rintro ⟨hhi, h0 | hx⟩
      · subst h0
        exact ⟨0, Nat.le_refl 0, fun n _ => Nat.zero_le n, Or.inl rfl⟩
      · refine ⟨lo, Nat.le_refl lo, fun n hn => ?_, Or.inr hx⟩
        subst hn
        simpa using hhi
    · rintro ⟨k, hk, hkn, h0 | hx⟩
      · subst h0
        refine ⟨?_, Or.inl (Nat.le_zero.mp hk)⟩
        cases hi with
        | none => rfl
        | some n => simpa using Nat.le_trans hk (hkn n rfl)
      · refine ⟨?_, Or.inr hx⟩
        cases hi with
        | none => rfl
        | some n => simpa using Nat.le_trans hk (hkn n rfl)
  | reverse x ih =>
    show x.nullable = true ↔ x.L []
    exact ih

/-! ## The derivative by a letter -/

theorem L_cls_cons (p : α) (c : σ) (w : List σ) :
    (cls p).L (c :: w) ↔ w = [] ∧ EBA.models p c = true := by
  constructor
  · rintro ⟨d, h, hd⟩
    cases h
    exact ⟨rfl, hd⟩
  · rintro ⟨rfl, h⟩
    exact ⟨c, rfl, h⟩

/-- A word `c :: w` of `x·y` either takes `c` from `x`, or takes ε from `x`
and all of `c :: w` from `y`. -/
theorem L_concat_cons (x y : ZRE α σ) (c : σ) (w : List σ) :
    (concat x y).L (c :: w) ↔
      (∃ w1 w2, w = w1 ++ w2 ∧ x.L (c :: w1) ∧ y.L w2) ∨ (x.L [] ∧ y.L (c :: w)) := by
  constructor
  · rintro ⟨w1, w2, h, hx, hy⟩
    cases w1 with
    | nil =>
      rw [List.nil_append] at h
      subst h
      exact Or.inr ⟨hx, hy⟩
    | cons d w1 =>
      rw [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨w1, w2, rfl, hx, hy⟩
  · rintro (⟨w1, w2, rfl, hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨c :: w1, w2, rfl, hx, hy⟩
    · exact ⟨[], c :: w, rfl, hx, hy⟩

/-- A repetition of a class holds the words over the class whose length is
within the bounds. -/
theorem L_loop_of_class {x : ZRE α σ} {p : α} (hx : x.asClass? = some p) (lo : Nat)
    (hi : Option Nat) (w : List σ) :
    (loop x lo hi).L w ↔
      lo ≤ w.length ∧ (∀ n, hi = some n → w.length ≤ n) ∧ ∀ d ∈ w, EBA.models p d = true := by
  have h1 : ∀ v, x.L v ↔ Z3SeqProofs.L (.pred p : RE α) v := asClass?_sound hx
  exact (loopL_congr h1 lo hi w).trans (loopL_pred p lo hi w)

/-- The first cases of `regular_compiler::derivative_char`: `re.empty`, the
full language and a character class; `k` for every other regex. -/
def dcharTop (r : ZRE α σ) (c : σ) (k : Option (ZRE α σ)) : Option (ZRE α σ) :=
  if r.isEmpty then some .empty
  else if r.isFullSeq then some .all
  else
    match r.asClass? with
    | some p => some (if EBA.models p c then .lit [] else .empty)
    | none => k

theorem dcharTop_sound {r r' : ZRE α σ} {c : σ} {k : Option (ZRE α σ)}
    (hk : ∀ r'', k = some r'' → ∀ w, r''.L w ↔ r.L (c :: w))
    (h : dcharTop r c k = some r') (w : List σ) : r'.L w ↔ r.L (c :: w) := by
  unfold dcharTop at h
  split at h
  · rename_i hr
    cases h
    exact iff_of_false (not_L_of_isEmpty (r := .empty) rfl w) (not_L_of_isEmpty hr _)
  · split at h
    · rename_i hr
      cases h
      exact iff_of_true (L_of_isFullSeq (r := .all) rfl w) (L_of_isFullSeq hr _)
    · split at h
      · rename_i p hp
        cases h
        rw [asClass?_sound hp, L_cls_cons]
        cases EBA.models p c <;> simp [L]
      · exact hk _ h w

/-- `derivative_char(r, c)` (`regular_compiler::derivative_char`), or `none`
where the C++ gives up. -/
def dchar [DecidableEq σ] (r : ZRE α σ) (c : σ) : Option (ZRE α σ) :=
  dcharTop r c <|
    match r with
    | .lit t =>
      some (match t with
        | d :: t' => if d = c then .lit t' else .empty
        | [] => .empty)
    | .union x y => both union (dchar x c) (dchar y c)
    | .inter x y => both inter (dchar x c) (dchar y c)
    | .comp x => (dchar x c).map complement
    | .diff x y => both (fun l s => .inter l (complement s)) (dchar x c) (dchar y c)
    | .concat x y =>
      (dchar x c).bind fun dx =>
        if x.nullable then (dchar y c).map fun dy => .union (.concat dx y) dy
        else some (.concat dx y)
    | .star x => (dchar x c).map fun dx => .concat dx (.star x)
    | .loop x lo (some hi) =>
      x.asClass?.map fun p =>
        if hi = 0 ∨ EBA.models p c = false then .empty else .loop x (lo - 1) (some (hi - 1))
    | _ => none

/-- A result `r'` of `dchar r c` holds the words `w` with `c :: w` in `r`. -/
theorem dchar_correct [DecidableEq σ] {c : σ} :
    ∀ {r r' : ZRE α σ}, dchar r c = some r' → ∀ w, r'.L w ↔ r.L (c :: w) := by
  intro r
  induction r with
  | lit t =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    cases hk
    cases t with
    | nil => simp [L]
    | cons d t =>
      dsimp only
      split
      · rename_i hdc
        subst hdc
        simp [L]
      · rename_i hdc
        simp [L, Ne.symm hdc]
  | concat x y ihx ihy =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨dx, hdx, hk⟩ := Option.bind_eq_some_iff.mp hk
    rw [L_concat_cons]
    split at hk
    · rename_i hnx
      obtain ⟨dy, hdy, rfl⟩ := Option.map_eq_some_iff.mp hk
      show (∃ w1 w2, w = w1 ++ w2 ∧ dx.L w1 ∧ y.L w2) ∨ dy.L w ↔ _
      simp only [ihx hdx, ihy hdy, (nullable_iff x).mp hnx, true_and]
    · rename_i hnx
      cases hk
      have hx0 : ¬ x.L [] := fun h0 => hnx ((nullable_iff x).mpr h0)
      show (∃ w1 w2, w = w1 ++ w2 ∧ dx.L w1 ∧ y.L w2) ↔ _
      simp only [ihx hdx, hx0, false_and, or_false]
  | union x y ihx ihy =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨r1, r2, h1, h2, rfl⟩ := both_eq_some.mp hk
    exact or_congr (ihx h1 w) (ihy h2 w)
  | inter x y ihx ihy =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨r1, r2, h1, h2, rfl⟩ := both_eq_some.mp hk
    exact and_congr (ihx h1 w) (ihy h2 w)
  | diff x y ihx ihy =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨r1, r2, h1, h2, rfl⟩ := both_eq_some.mp hk
    show r1.L w ∧ (complement r2).L w ↔ _
    rw [L_complement]
    exact and_congr (ihx h1 w) (not_congr (ihy h2 w))
  | comp x ih =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [L_complement, ih h1]
    exact Iff.rfl
  | star x ih =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨dx, hdx, rfl⟩ := Option.map_eq_some_iff.mp hk
    show (∃ w1 w2, w = w1 ++ w2 ∧ dx.L w1 ∧ starL x.L w2) ↔ starL x.L (c :: w)
    rw [starL_cons]
    simp only [ih hdx]
  | loop x lo hi =>
    intro r' h w
    rw [dchar.eq_def] at h
    refine dcharTop_sound (fun r'' hk w => ?_) h w
    cases hi with
    | none => simp at hk
    | some n =>
      dsimp only at hk
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [L_loop_of_class hp]
      split
      · rename_i hz
        refine iff_of_false (not_L_of_isEmpty (r := .empty) rfl w) ?_
        rintro ⟨-, hn, hall⟩
        rcases hz with rfl | hpc
        · have := hn 0 rfl
          simp at this
        · have := hall c (List.mem_cons.mpr (.inl rfl))
          rw [hpc] at this
          exact Bool.false_ne_true this
      · rename_i hz
        rw [L_loop_of_class hp]
        have hn0 : n ≠ 0 := fun h0 => hz (.inl h0)
        have hpc : EBA.models p c = true := by
          cases h' : EBA.models p c
          · exact (hz (.inr h')).elim
          · rfl
        simp only [List.length_cons]
        constructor
        · rintro ⟨hlo, hhi, hall⟩
          refine ⟨by omega, fun m hm => ?_, fun d hd => ?_⟩
          · have hnm : n = m := Option.some.inj hm
            have := hhi (n - 1) rfl
            omega
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact hpc
            · exact hall d hd
        · rintro ⟨hlo, hhi, hall⟩
          refine ⟨by omega, fun m hm => ?_, fun d hd => hall d (List.mem_cons_of_mem c hd)⟩
          have hnm : n - 1 = m := Option.some.inj hm
          have := hhi n rfl
          omega
  | _ =>
    intro r' h w
    rw [dchar.eq_def] at h
    exact dcharTop_sound (fun _ hk _ => by simp at hk) h w

/-! ## Reversal -/

/-- `rev r` holds the reversals of the words of `r`. -/
theorem L_rev (r : ZRE α σ) (w : List σ) : r.rev.L w ↔ r.L w.reverse := by
  induction r generalizing w with
  | empty => exact Iff.rfl
  | all => exact Iff.rfl
  | allchar =>
    show (∃ c, w = [c]) ↔ ∃ c, w.reverse = [c]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, h⟩
      exact ⟨c, by simpa using congrArg List.reverse h⟩
  | cls p =>
    show (∃ c, w = [c] ∧ EBA.models p c = true) ↔ ∃ c, w.reverse = [c] ∧ EBA.models p c = true
    constructor
    · rintro ⟨c, rfl, hc⟩
      exact ⟨c, rfl, hc⟩
    · rintro ⟨c, h, hc⟩
      exact ⟨c, by simpa using congrArg List.reverse h, hc⟩
  | lit t =>
    show w = t.reverse ↔ w.reverse = t
    constructor
    · rintro rfl
      exact List.reverse_reverse t
    · rintro rfl
      exact (List.reverse_reverse w).symm
  | concat x y ihx ihy =>
    show (∃ w1 w2, w = w1 ++ w2 ∧ y.rev.L w1 ∧ x.rev.L w2) ↔
      ∃ w1 w2, w.reverse = w1 ++ w2 ∧ x.L w1 ∧ y.L w2
    simp only [ihx, ihy]
    constructor
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      exact ⟨w2.reverse, w1.reverse, List.reverse_append .., h2, h1⟩
    · rintro ⟨v1, v2, h, h1, h2⟩
      refine ⟨v2.reverse, v1.reverse, ?_, by simpa using h2, by simpa using h1⟩
      rw [← List.reverse_append, ← h, List.reverse_reverse]
  | union x y ihx ihy => simp only [rev, L, ihx, ihy]
  | inter x y ihx ihy => simp only [rev, L, ihx, ihy]
  | diff x y ihx ihy => simp only [rev, L, ihx, ihy]
  | comp x ih => simp only [rev, L, ih]
  | star x ih =>
    show starL x.rev.L w ↔ starL x.L w.reverse
    exact starL_rev_iff ih w
  | plus x ih =>
    show (∃ w1 w2, w = w1 ++ w2 ∧ x.rev.L w1 ∧ starL x.rev.L w2) ↔
      ∃ w1 w2, w.reverse = w1 ++ w2 ∧ x.L w1 ∧ starL x.L w2
    exact concat_starL_iff.trans ((loopL_rev_iff ih 1 none w).trans concat_starL_iff.symm)
  | opt x ih =>
    show w = [] ∨ x.rev.L w ↔ w.reverse = [] ∨ x.L w.reverse
    rw [ih, List.reverse_eq_nil_iff]
  | loop x lo hi ih =>
    show loopL x.rev.L lo hi w ↔ loopL x.L lo hi w.reverse
    exact loopL_rev_iff ih lo hi w
  | reverse x =>
    show x.L w ↔ x.L w.reverse.reverse
    rw [List.reverse_reverse]

end ZRE

/-! ## The rewrites that take derivatives -/

variable {α σ : Type} [EBA α σ]

/-- P1 with the derivatives of `dchar`: the result of
`replace_preimage(r, u, v)` holds the words whose first `u`, replaced by `v`,
gives a word of `r`. -/
theorem replacePre_dchar_correct [DecidableEq α] [DecidableEq σ] {single : σ → α}
    {known : Known α σ} (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c)
    (hknown : KnownSound known) {u v : List σ} {r r' : ZRE α σ}
    (h : replacePre ZRE.dchar single known u v r = some r') (w : List σ) :
    r'.L w ↔ r.L (replace w u v) :=
  replacePre_correct (fun _ _ _ h => ZRE.dchar_correct h) hsingle hknown h w

/-- `regular_compiler::preimage` of `u ++ s` for a literal `u`:
`derivative(r, u)`. -/
def prePrepend [DecidableEq σ] (u : List σ) (r : ZRE α σ) : Option (ZRE α σ) :=
  u.foldlM ZRE.dchar r

/-- P6: `s ∈ r' ↔ u ++ s ∈ r`. -/
theorem prePrepend_correct [DecidableEq σ] {u : List σ} {r r' : ZRE α σ}
    (h : prePrepend u r = some r') (s : List σ) : r'.L s ↔ r.L (u ++ s) :=
  foldlM_dchar_sound (fun _ _ _ h => ZRE.dchar_correct h) u r r' h s

/-- `regular_compiler::preimage` of `s ++ u` for a literal `u`:
`reverse(derivative(reverse(r), u.reverse()))`. -/
def preAppend [DecidableEq σ] (u : List σ) (r : ZRE α σ) : Option (ZRE α σ) :=
  (u.reverse.foldlM ZRE.dchar r.rev).map ZRE.rev

/-- P7: `s ∈ r' ↔ s ++ u ∈ r`. -/
theorem preAppend_correct [DecidableEq σ] {u : List σ} {r r' : ZRE α σ}
    (h : preAppend u r = some r') (s : List σ) : r'.L s ↔ r.L (s ++ u) := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ZRE.L_rev, foldlM_dchar_sound (fun _ _ _ h => ZRE.dchar_correct h) u.reverse r.rev d hd,
    ZRE.L_rev]
  simp only [List.reverse_append, List.reverse_reverse]

/-- `membership(source, language)` (`regular_compiler::membership`), where
`src = some t` when the source is the literal `t`: `some b` when the C++
rewrites the membership to the Boolean `b`, and `none` when it keeps the
membership or gives up. -/
def membership [DecidableEq σ] (src : Option (List σ)) (r : ZRE α σ) : Option Bool :=
  if r.isEmpty then some false
  else if r.isFullSeq then some true
  else src.bind fun t => (t.foldlM ZRE.dchar r).map ZRE.nullable

/-- A13: `membership` rewrites `s ∈ r` only to its truth value. -/
theorem membership_correct [DecidableEq σ] {src : Option (List σ)} {r : ZRE α σ} {b : Bool}
    (h : membership src r = some b) (s : List σ) (hs : ∀ t, src = some t → s = t) :
    b = true ↔ r.L s := by
  unfold membership at h
  split at h
  · rename_i hr
    cases h
    exact iff_of_false Bool.false_ne_true (ZRE.not_L_of_isEmpty hr s)
  · split at h
    · rename_i hr
      cases h
      exact iff_of_true rfl (ZRE.L_of_isFullSeq hr s)
    · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ZRE.nullable_iff, foldlM_dchar_sound (fun _ _ _ h => ZRE.dchar_correct h) t r d hd,
        List.append_nil, hs t ht]

end Z3SeqProofs.SeqRegular
