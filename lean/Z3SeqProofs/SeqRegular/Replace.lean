import Z3SeqProofs.SeqRegular.ZRE
import Z3SeqProofs.StrFuns

/-
`regular_compiler::replace_preimage`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) handles the case
`str.replace s u v ∈ r` of `regular_compiler::preimage`, for string literals
`u` and `v`. It builds a regex `r'` with `s ∈ r'` exactly when
`str.replace s u v ∈ r`. `replacePre` builds `r'` as the C++ does, over the
regexes of `ZRE.lean`, and `replacePre_correct` shows
`r'.L w ↔ r.L (replace w u v)` for every word `w`, with `replace` the
`str.replace` of `StrFuns.lean`.

The cases of `replace_preimage`, in the order in which the C++ tries them:

* An empty needle: `replace w [] v = v ++ w` (`replace_nil`), so `r'` is the
  derivative of `r` by `v` (`foldlM_dchar_sound`).
* `r` is `re.empty` or the full language: `r` itself.
* A one-letter needle `a`, a one-letter replacement `b`, and
  `replacement_invariant(r, a, b)`: `r` itself. `replacementInvariant` is
  `regular_compiler::replacement_invariant`, and
  `replacementInvariant_sound` shows that `r` cannot tell `a` from `b`
  (`Indist`): turning one `a` into `b` or back never changes membership in
  `r`. So `replace w [a] [b] ∈ r ↔ w ∈ r` (`replace_of_indist`).
* `re.comp x`: the complement of the preimage of `x`.
* `re.union`, `re.inter` and `re.diff` without a memo entry: the same
  operator on the preimages of the operands.
* A literal `t`: `litPre` takes `t` if its replacement is `t`, and each word
  `x ++ u ++ y` with `t = x ++ v ++ y` whose replacement is `t`. These are
  all the words whose replacement is `t` (`L_litPre`).
* A one-letter needle `a` and a regex with the language of `C* (a C*){0,k}`
  for a class `C`. `occSource` finds `C` and `k` in the memo (the branch
  `if (known_counts)`), in a star `C*`, where `k = 0`, or in the shape
  `C* (a C*){0,k}` itself (the shape test, in the branch
  `else if (!u.re.is_star(r, body))`). For `a ∉ C`, `L_occ` reads
  `C* (a C*){0,k}` as the words over `C` and `a` with at most `k` letters `a`.
  `occPre` gives `r` itself when `a ∈ C`, `k = 0` and `v` is over `C`;
  `(C∖a)*` when `a ∈ C`, `k = 0` and `v` is not over `C`; `r` itself when
  `a ∉ C`, `k = 0` and `v` is not over `C`; and `C* (a C*){0,k+1}` when
  `a ∉ C` and `v` is over `C`, as the replacement then removes one `a` and
  adds none (`occPre_sound`).

The memo `regular_compiler::occurrence_languages` maps each regex
`C* (a C*){0,k+1}` that `replace_preimage` builds to its class, needle and
bound (the `regular_compiler::bounded_occurrences` that
`occurrence_languages.insert_or_assign` stores), and `replace_preimage`
looks a regex up for the needle `u` (`known_counts`, `knownCounts`). The
model takes the memo as a function `known`. `KnownSound known` says that
each entry gives the language of its key, and `KnownSound.insert` shows that
the `insert_or_assign` keeps it so. The memo belongs to the
`regular_compiler`, whose vector `regular_compiler::pin` holds every regex
passed to `regular_compiler::keep`, the keys among them. A key therefore
lives as long as the memo, and its address cannot pass to another regex.

`replacePreMemo` threads the memo through a call as the C++ does. The
`insert_or_assign` adds an entry (`knownInsert`), the preimage of the right
operand of a union, an intersection or a difference sees the entries that
the left one added (`replace_preimage` computes `left`, then `right`), and a
throw keeps the entries added before it. `replacePreMemo_correct` shows
that, from a sound memo, the call gives the preimage and leaves the memo
sound. With the builders of the model, the key that the `insert_or_assign`
records is `C* (a C*){0,k}` itself, from which the shape test reads the same
class and bound, and no key is a union, an intersection or a difference
(`KnownShape`). So the memo changes no result (`replacePreGoMemo_plain`). A
pass (`seq_regular_simplifier::reduce`) makes one compiler, whose memo
starts empty, and `replacePreRun_plain` shows that the calls of a pass give
the results of `replacePre` with the empty memo.

What the model leaves out:

* The C++ gives up past a recursion depth, a needle, replacement or literal
  length, a bound of 64 and a number of steps (the depth, length and bound
  tests of `replace_preimage`, and `regular_compiler::tick`). These limits
  only make the rewrite fail, so the model has none of them. The test of
  `replace_preimage` for an empty needle and its test of the lengths of the
  needle and the replacement depend only on `u` and `v`, which the recursion
  keeps, so `replacePre` tests the needle once.
* `regular_compiler::derivative` folds `regular_compiler::derivative_char`
  over `v`. The model takes `derivative_char` as a function `dchar` that may
  fail, with the hypothesis `hdchar` that each result it gives is the
  derivative. `Derivative.lean` builds `derivative_char` as `ZRE.dchar` and
  proves the hypothesis for it (`ZRE.dchar_correct`);
  `replacePre_dchar_correct` is `replacePre_correct` with it.
* `range_predicate::singleton(a)` is a class `single a`, with
  `hsingle : models (single c) d ↔ d = c` (see `Basic.lean`), and
  `range_predicate_to_regex` (`seq_range_collapse.cpp`) builds a regex with
  the language of its class, which the model writes `cls`.
* `regular_compiler::star`, `regular_compiler::cat`, `regular_compiler::join`
  and `regular_compiler::meet` are constructors of `seq_rewriter`, which the
  model writes as the plain ones (see `Basic.lean`). `regular_compiler::lit`
  is `str.to_re` of the literal, which `seq_rewriter::mk_to_re` leaves
  unchanged. The constructors of `seq_rewriter` may rewrite the regex
  `C* (a C*){0,k+1}` that `replace_preimage` builds, so that its shape test
  no longer finds its class and bound while the memo still does.
  `replacePreMemo_correct` holds for every sound memo, whatever its keys, and
  only `replacePreGoMemo_plain` needs the plain builders.
* Z3 hash-conses its terms, so comparing addresses, as the memo and the shape
  test (`tail != left`) do, compares regexes structurally. The model compares
  `ZRE`s.
-/
namespace Z3SeqProofs.SeqRegular

open Z3SeqProofs.Str

/-! ## Indistinguishable letters -/

section Indist

variable {σ : Type}

/-- `a` and `b` are indistinguishable in `P`: changing one letter of a word
from `a` to `b` neither takes it into `P` nor out of it. -/
def Indist (P : List σ → Prop) (a b : σ) : Prop :=
  ∀ x y, P (x ++ a :: y) ↔ P (x ++ b :: y)

variable {P Q : List σ → Prop} {a b : σ}

theorem Indist.symm (h : Indist P a b) : Indist P b a := fun x y => (h x y).symm

theorem Indist.of_iff (hPQ : ∀ w, P w ↔ Q w) (h : Indist Q a b) : Indist P a b :=
  fun x y => (hPQ _).trans ((h x y).trans (hPQ _).symm)

theorem Indist.not (h : Indist P a b) : Indist (fun w => ¬ P w) a b :=
  fun x y => not_congr (h x y)

theorem Indist.or (hP : Indist P a b) (hQ : Indist Q a b) : Indist (fun w => P w ∨ Q w) a b :=
  fun x y => or_congr (hP x y) (hQ x y)

theorem Indist.and (hP : Indist P a b) (hQ : Indist Q a b) :
    Indist (fun w => P w ∧ Q w) a b :=
  fun x y => and_congr (hP x y) (hQ x y)

theorem Indist.opt (h : Indist P a b) : Indist (fun w => w = [] ∨ P w) a b := fun x y => by
  show x ++ a :: y = [] ∨ P (x ++ a :: y) ↔ x ++ b :: y = [] ∨ P (x ++ b :: y)
  simpa using h x y

/-- Where the letter `a` of `x ++ a :: y` falls when the word is cut in two. -/
theorem split_mid {x y w1 w2 : List σ} (h : x ++ a :: y = w1 ++ w2) :
    (∃ z, w1 = x ++ a :: z ∧ y = z ++ w2) ∨ ∃ z, w2 = z ++ a :: y ∧ x = w1 ++ z := by
  rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · cases c with
    | nil =>
      refine Or.inr ⟨[], ?_, ?_⟩
      · simpa using h2.symm
      · simpa using h1.symm
    | cons d c =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inl ⟨c, h1, rfl⟩
  · exact Or.inr ⟨c, h2, h1⟩

theorem concat_swap (hP : Indist P a b) (hQ : Indist Q a b) {x y : List σ}
    (h : ∃ w1 w2, x ++ a :: y = w1 ++ w2 ∧ P w1 ∧ Q w2) :
    ∃ w1 w2, x ++ b :: y = w1 ++ w2 ∧ P w1 ∧ Q w2 := by
  obtain ⟨w1, w2, hw, h1, h2⟩ := h
  rcases split_mid hw with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · exact ⟨x ++ b :: z, w2, by simp, (hP x z).mp h1, h2⟩
  · exact ⟨w1, z ++ b :: y, by simp, h1, (hQ z y).mp h2⟩

theorem Indist.concat (hP : Indist P a b) (hQ : Indist Q a b) :
    Indist (fun w => ∃ w1 w2, w = w1 ++ w2 ∧ P w1 ∧ Q w2) a b :=
  fun _ _ => ⟨concat_swap hP hQ, concat_swap hP.symm hQ.symm⟩

theorem starL_swap (hP : Indist P a b) {w : List σ} (h : starL P w) :
    ∀ x y, w = x ++ a :: y → starL P (x ++ b :: y) := by
  induction h with
  | nil => intro x y h; simp at h
  | @step w1 w2 hne h1 h2 ih =>
    intro x y hw
    rcases split_mid hw.symm with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · simpa using starL.step (by simp) ((hP x z).mp h1) h2
    · simpa using starL.step hne h1 (ih z y rfl)

theorem Indist.star (hP : Indist P a b) : Indist (starL P) a b :=
  fun x y => ⟨fun h => starL_swap hP h x y rfl, fun h => starL_swap hP.symm h x y rfl⟩

theorem Indist.pow (hP : Indist P a b) : ∀ k, Indist (powL P k) a b
  | 0 => fun x y => by simp [powL]
  | k + 1 => Indist.concat hP (Indist.pow hP k)

theorem Indist.loop (hP : Indist P a b) (lo : Nat) (hi : Option Nat) :
    Indist (loopL P lo hi) a b := fun x y => by
  simp only [loopL]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ =>
    Indist.pow hP k x y

theorem Indist.reverse (hP : Indist P a b) : Indist (fun w => P w.reverse) a b := fun x y => by
  show P (x ++ a :: y).reverse ↔ P (x ++ b :: y).reverse
  simpa using hP y.reverse x.reverse

theorem Indist.single : Indist (fun w : List σ => ∃ c, w = [c]) a b := fun x y => by
  show (∃ c, x ++ a :: y = [c]) ↔ ∃ c, x ++ b :: y = [c]
  rw [← List.length_eq_one_iff, ← List.length_eq_one_iff]
  simp

theorem mid_eq_single {x y : List σ} {c d : σ} :
    x ++ c :: y = [d] ↔ x = [] ∧ c = d ∧ y = [] := by
  cases x <;> simp

theorem Indist.letter {R : σ → Prop} (h : R a ↔ R b) :
    Indist (fun w => ∃ c, w = [c] ∧ R c) a b := fun x y => by
  show (∃ c, x ++ a :: y = [c] ∧ R c) ↔ ∃ c, x ++ b :: y = [c] ∧ R c
  simp only [mid_eq_single]
  constructor
  · rintro ⟨c, ⟨rfl, rfl, rfl⟩, hc⟩
    exact ⟨b, ⟨rfl, rfl, rfl⟩, h.mp hc⟩
  · rintro ⟨c, ⟨rfl, rfl, rfl⟩, hc⟩
    exact ⟨a, ⟨rfl, rfl, rfl⟩, h.mpr hc⟩

theorem Indist.lit {t : List σ} (ha : a ∉ t) (hb : b ∉ t) : Indist (fun w => w = t) a b :=
  fun x y => by
    show x ++ a :: y = t ↔ x ++ b :: y = t
    constructor
    · rintro rfl
      simp at ha
    · rintro rfl
      simp at hb

/-- `str.replace w "a" v`: `w` has no `a`, or `w = x ++ a :: y` with no `a` in
`x` and the `a` is replaced. -/
theorem replace_single_cases [DecidableEq σ] (w : List σ) (a : σ) (v : List σ) :
    (a ∉ w ∧ replace w [a] v = w) ∨
      ∃ x y, w = x ++ a :: y ∧ a ∉ x ∧ replace w [a] v = x ++ v ++ y := by
  unfold replace
  cases h : firstIdx [a] w with
  | none => exact Or.inl ⟨(firstIdx_single_eq_none_iff a w).mp h, rfl⟩
  | some j =>
    obtain ⟨x, y, rfl, hx, rfl⟩ := (firstIdx_single_eq_some_iff a w j).mp h
    exact Or.inr ⟨x, y, rfl, hx, by simp⟩

/-- Replacing the first `a` by `b` keeps a word in a language where `a` and `b`
are indistinguishable. -/
theorem replace_of_indist [DecidableEq σ] (h : Indist P a b) (w : List σ) :
    P (replace w [a] [b]) ↔ P w := by
  rcases replace_single_cases w a [b] with ⟨-, hw⟩ | ⟨x, y, rfl, -, hw⟩
  · rw [hw]
  · rw [hw]
    simpa using (h x y).symm

end Indist

/-! ## `replacement_invariant` -/

section Invariant

variable {α σ : Type} [EBA α σ]

theorem ZRE.indist_cls {p : α} {a b : σ} (h : EBA.models p a = EBA.models p b) :
    Indist (ZRE.cls p : ZRE α σ).L a b :=
  Indist.letter (R := fun c => EBA.models p c = true) (by rw [h])

/-- The answer of `replacement_invariant` for a regex that
`regex_to_range_predicate` reads as a class, and `k` for any other regex. -/
def classInv (a b : σ) (r : ZRE α σ) (k : Bool) : Bool :=
  match r.asClass? with
  | some p => EBA.models p a == EBA.models p b
  | none => k

/-- `regular_compiler::replacement_invariant` past its `from == to` check. -/
def invariantGo [DecidableEq σ] (a b : σ) : ZRE α σ → Bool
  | .empty => true
  | .all => true
  | .allchar => true
  | .cls p => EBA.models p a == EBA.models p b
  | .lit t => decide (a ∉ t ∧ b ∉ t)
  | .concat r s => invariantGo a b r && invariantGo a b s
  | .union r s => classInv a b (.union r s) (invariantGo a b r && invariantGo a b s)
  | .inter r s => classInv a b (.inter r s) (invariantGo a b r && invariantGo a b s)
  | .diff r s => classInv a b (.diff r s) (invariantGo a b r && invariantGo a b s)
  | .comp r => invariantGo a b r
  | .star r => invariantGo a b r
  | .plus r => invariantGo a b r
  | .opt r => invariantGo a b r
  | .loop r _ _ => invariantGo a b r
  | .reverse r => invariantGo a b r

/-- `replacement_invariant(r, a, b)`. -/
def replacementInvariant [DecidableEq σ] (a b : σ) (r : ZRE α σ) : Bool :=
  decide (a = b) || invariantGo a b r

theorem classInv_sound {a b : σ} {r : ZRE α σ} {k : Bool} (h : classInv a b r k = true)
    (hk : k = true → Indist r.L a b) : Indist r.L a b := by
  unfold classInv at h
  split at h
  · rename_i p hp
    exact Indist.of_iff (ZRE.asClass?_sound hp) (ZRE.indist_cls (by simpa using h))
  · exact hk h

theorem invariantGo_sound [DecidableEq σ] {a b : σ} {r : ZRE α σ}
    (h : invariantGo a b r = true) : Indist r.L a b := by
  induction r with
  | empty => exact fun _ _ => Iff.rfl
  | all => exact fun _ _ => Iff.rfl
  | allchar => exact Indist.single
  | cls p => exact ZRE.indist_cls (by simpa [invariantGo] using h)
  | lit t =>
    simp only [invariantGo, decide_eq_true_eq] at h
    exact Indist.lit h.1 h.2
  | concat r s ihr ihs =>
    simp only [invariantGo, Bool.and_eq_true] at h
    exact Indist.concat (ihr h.1) (ihs h.2)
  | union r s ihr ihs =>
    simp only [invariantGo] at h
    refine classInv_sound h fun hk => ?_
    simp only [Bool.and_eq_true] at hk
    exact Indist.or (ihr hk.1) (ihs hk.2)
  | inter r s ihr ihs =>
    simp only [invariantGo] at h
    refine classInv_sound h fun hk => ?_
    simp only [Bool.and_eq_true] at hk
    exact Indist.and (ihr hk.1) (ihs hk.2)
  | diff r s ihr ihs =>
    simp only [invariantGo] at h
    refine classInv_sound h fun hk => ?_
    simp only [Bool.and_eq_true] at hk
    exact Indist.and (ihr hk.1) (ihs hk.2).not
  | comp r ih => exact (ih h).not
  | star r ih => exact (ih h).star
  | plus r ih => exact Indist.concat (ih h) (ih h).star
  | opt r ih => exact (ih h).opt
  | loop r lo hi ih => exact (ih h).loop lo hi
  | reverse r ih => exact (ih h).reverse

/-- What `replacement_invariant` certifies: `a` and `b` are indistinguishable
in the language of `r`. -/
theorem replacementInvariant_sound [DecidableEq σ] {a b : σ} {r : ZRE α σ}
    (h : replacementInvariant a b r = true) : Indist r.L a b := by
  simp only [replacementInvariant, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact fun _ _ => Iff.rfl
  · exact invariantGo_sound h

end Invariant

/-! ## The empty needle and literal targets -/

section Words

variable {σ : Type} [DecidableEq σ]

theorem firstIdx_nil (w : List σ) : firstIdx [] w = some 0 := by
  cases w <;> simp [firstIdx, List.isPrefixOf]

/-- `str.replace w "" v` puts `v` in front of `w`. -/
theorem replace_nil (w v : List σ) : replace w [] v = v ++ w := by
  rw [replace, firstIdx_nil]
  simp

/-- `str.replace w u v` at the first occurrence `w = x ++ u ++ y` of `u`. -/
theorem replace_of_firstIdx {u w : List σ} {j : Nat} (v : List σ) (h : firstIdx u w = some j) :
    ∃ x y, w = x ++ u ++ y ∧ x.length = j ∧ replace w u v = x ++ v ++ y := by
  obtain ⟨⟨x, y, rfl, rfl⟩, -⟩ := (firstIdx_eq_some_iff u w j).mp h
  refine ⟨x, y, rfl, rfl, ?_⟩
  rw [replace, h]
  simp

/-- The candidates of the loop in the literal case of
`regular_compiler::replace_preimage`: the words `x ++ u ++ y` with
`t = x ++ v ++ y` whose replacement gives `t` back. -/
def litCands (t u v : List σ) : List (List σ) :=
  (List.range (t.length + 1)).filterMap fun i =>
    if v.length ≤ t.length - i ∧ (t.drop i).take v.length = v ∧
        replace (t.take i ++ u ++ t.drop (i + v.length)) u v = t then
      some (t.take i ++ u ++ t.drop (i + v.length))
    else none

end Words

section Literal

variable {α σ : Type} [EBA α σ]

/-- `join(… join(acc, lit(w₁)) …, lit(wₙ))`. -/
def joinLits (acc : ZRE α σ) (ws : List (List σ)) : ZRE α σ :=
  ws.foldl (fun r w => .union r (.lit w)) acc

theorem L_joinLits (acc : ZRE α σ) (ws : List (List σ)) (w : List σ) :
    (joinLits acc ws).L w ↔ acc.L w ∨ w ∈ ws := by
  induction ws generalizing acc with
  | nil => simp [joinLits]
  | cons t ws ih =>
    show (joinLits (.union acc (.lit t)) ws).L w ↔ acc.L w ∨ w ∈ t :: ws
    rw [ih, List.mem_cons]
    exact or_assoc

/-- The preimage of the literal `t` in `regular_compiler::replace_preimage`. -/
def litPre [DecidableEq σ] (t u v : List σ) : ZRE α σ :=
  joinLits (if replace t u v = t then .lit t else .empty) (litCands t u v)

/-- The words whose replacement is `t`: `t` itself if its replacement is `t`,
and the candidates. -/
theorem L_litPre [DecidableEq σ] (t u v w : List σ) :
    (litPre t u v : ZRE α σ).L w ↔ replace w u v = t := by
  rw [litPre, L_joinLits]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i ht
        have h : w = t := h
        subst h
        exact ht
      · exact h.elim
    · simp only [litCands, List.mem_filterMap, List.mem_range] at h
      obtain ⟨i, -, hi⟩ := h
      split at hi
      · rename_i hc
        cases hi
        exact hc.2.2
      · cases hi
  · intro h
    cases hj : firstIdx u w with
    | none =>
      have hw : replace w u v = w := by rw [replace, hj]
      rw [hw] at h
      subst h
      left
      rw [ite_eq_left hw]
      exact rfl
    | some j =>
      obtain ⟨x, y, rfl, rfl, hr⟩ := replace_of_firstIdx v hj
      rw [hr] at h
      subst h
      right
      simp only [litCands, List.mem_filterMap, List.mem_range]
      have h1 : (x ++ v ++ y).take x.length = x := by simp
      have h2 : (x ++ v ++ y).drop (x.length + v.length) = y := by simp
      have h3 : ((x ++ v ++ y).drop x.length).take v.length = v := by simp
      refine ⟨x.length, by simp; omega, ?_⟩
      rw [h1, h2, h3, ite_eq_left ⟨by simp, rfl, hr⟩]

end Literal

/-! ## Derivatives -/

/-- A correct one-letter derivative lifts to words:
`regular_compiler::derivative`. -/
theorem foldlM_dchar_sound {α σ : Type} [EBA α σ] {dchar : ZRE α σ → σ → Option (ZRE α σ)}
    (hd : ∀ r c r', dchar r c = some r' → ∀ w, r'.L w ↔ r.L (c :: w)) :
    ∀ (v : List σ) (r r' : ZRE α σ), v.foldlM dchar r = some r' →
      ∀ w, r'.L w ↔ r.L (v ++ w)
  | [], r, r', h, w => by
    cases h
    exact Iff.rfl
  | c :: v, r, r', h, w => by
    rw [List.foldlM_cons] at h
    cases hc : dchar r c with
    | none => simp [hc] at h
    | some r1 =>
      rw [hc] at h
      rw [foldlM_dchar_sound hd v r1 r' h w, hd r c r1 hc]
      exact Iff.rfl

/-! ## Counting the needle -/

section Occ

variable {α σ : Type} [EBA α σ]

/-- `C* (n C*){0,k}`: the regex that `regular_compiler::replace_preimage`
builds at its end, and the shape that its shape test reads back. -/
def occ (C : ZRE α σ) (n : List σ) (k : Nat) : ZRE α σ :=
  .concat (.star C) (.loop (.concat (.lit n) (.star C)) 0 (some k))

theorem L_occ_zero (C : ZRE α σ) (n w : List σ) : (occ C n 0).L w ↔ (ZRE.star C).L w := by
  show (∃ w1 w2, w = w1 ++ w2 ∧ (ZRE.star C).L w1 ∧ loopL _ 0 (some 0) w2) ↔ _
  simp only [loopL_zero_zero]
  constructor
  · rintro ⟨w1, w2, rfl, h1, rfl⟩
    simpa using h1
  · intro h
    exact ⟨w, [], by simp, h, rfl⟩

theorem count_eq_zero_of_class [DecidableEq σ] {p : α} {a : σ} {w : List σ}
    (hw : ∀ d ∈ w, EBA.models p d = true) (ha : EBA.models p a = false) : w.count a = 0 :=
  List.count_eq_zero.mpr fun hm => by
    have := hw a hm
    rw [ha] at this
    cases this

/-- `C* (a C*)ʲ` for a class `C` without `a`: the words over `C` and `a` with
exactly `j` letters `a`. -/
theorem occ_pow [DecidableEq σ] {C : ZRE α σ} {p : α} {a : σ}
    (hC : ∀ w, C.L w ↔ (ZRE.cls p).L w) (ha : EBA.models p a = false) (j : Nat) (w : List σ) :
    (∃ w1 w2, w = w1 ++ w2 ∧ (ZRE.star C).L w1 ∧
        powL (ZRE.concat (.lit [a]) (.star C)).L j w2) ↔
      (∀ d ∈ w, EBA.models p d = true ∨ d = a) ∧ w.count a = j := by
  induction j generalizing w with
  | zero =>
    simp only [powL]
    constructor
    · rintro ⟨w1, w2, rfl, h1, rfl⟩
      have h1 := (ZRE.L_star_of_class hC w1).mp h1
      rw [List.append_nil]
      exact ⟨fun d hd => Or.inl (h1 d hd), count_eq_zero_of_class h1 ha⟩
    · rintro ⟨hover, hcount⟩
      refine ⟨w, [], by simp, (ZRE.L_star_of_class hC w).mpr fun d hd => ?_, rfl⟩
      rcases hover d hd with h | rfl
      · exact h
      · exact absurd hd (List.count_eq_zero.mp hcount)
  | succ j ih =>
    constructor
    · rintro ⟨w1, w2, rfl, h1, u1, u2, rfl, ⟨x1, x2, rfl, hx1, hx2⟩, hpow⟩
      have hx1 : x1 = [a] := hx1
      subst hx1
      have h1 := (ZRE.L_star_of_class hC w1).mp h1
      obtain ⟨hover, hcount⟩ := (ih (x2 ++ u2)).mp ⟨x2, u2, rfl, hx2, hpow⟩
      have e : w1 ++ ([a] ++ x2 ++ u2) = w1 ++ a :: (x2 ++ u2) := by simp
      rw [e]
      refine ⟨fun d hd => ?_, ?_⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact Or.inl (h1 d hd)
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact Or.inr rfl
          · exact hover d hd
      · rw [List.count_append, List.count_cons_self, count_eq_zero_of_class h1 ha, hcount]
        omega
    · rintro ⟨hover, hcount⟩
      have hmem : a ∈ w := List.count_pos_iff.mp (by omega)
      rcases replace_single_cases w a [] with ⟨hn, -⟩ | ⟨x, y, rfl, hx, -⟩
      · exact absurd hmem hn
      simp only [List.forall_mem_append, List.forall_mem_cons, List.count_append,
        List.count_cons_self] at hover hcount
      have hxC : ∀ d ∈ x, EBA.models p d = true := fun d hd =>
        (hover.1 d hd).resolve_right fun h => hx (h ▸ hd)
      have hx0 := count_eq_zero_of_class hxC ha
      obtain ⟨y1, y2, rfl, hy1, hpow⟩ := (ih y).mpr ⟨hover.2.2, by omega⟩
      exact ⟨x, a :: (y1 ++ y2), rfl, (ZRE.L_star_of_class hC x).mpr hxC, a :: y1, y2, rfl,
        ⟨[a], y1, rfl, rfl, hy1⟩, hpow⟩

/-- L6: `C* (a C*){0,k}` for a class `C` without `a` is the set of words over
`C` and `a` with at most `k` letters `a`. -/
theorem L_occ [DecidableEq σ] {C : ZRE α σ} {p : α} {a : σ}
    (hC : ∀ w, C.L w ↔ (ZRE.cls p).L w) (ha : EBA.models p a = false) (k : Nat)
    (w : List σ) :
    (occ C [a] k).L w ↔ (∀ d ∈ w, EBA.models p d = true ∨ d = a) ∧ w.count a ≤ k := by
  show (∃ w1 w2, w = w1 ++ w2 ∧ (ZRE.star C).L w1 ∧ loopL _ 0 (some k) w2) ↔ _
  simp only [loopL]
  constructor
  · rintro ⟨w1, w2, hw, h1, j, -, hj, hp⟩
    obtain ⟨hover, hcount⟩ := (occ_pow hC ha j w).mp ⟨w1, w2, hw, h1, hp⟩
    exact ⟨hover, hcount ▸ hj k rfl⟩
  · rintro ⟨hover, hk⟩
    obtain ⟨w1, w2, hw, h1, hp⟩ := (occ_pow hC ha (w.count a) w).mpr ⟨hover, rfl⟩
    exact ⟨w1, w2, hw, h1, w.count a, Nat.zero_le _, fun n hn => by cases hn; exact hk, hp⟩

end Occ

/-! ## The class branches -/

section OccPre

variable {α σ : Type} [EBA α σ]

theorem L_star_cls (p : α) (w : List σ) :
    (ZRE.star (.cls p) : ZRE α σ).L w ↔ ∀ d ∈ w, EBA.models p d = true :=
  ZRE.L_star_of_class (fun _ => Iff.rfl) w

/-- Replacing the first `a` by `v` keeps all letters in `P` when `a` is in `P`
exactly if all of `v` is. -/
theorem forall_mem_replace_single [DecidableEq σ] {P : σ → Prop} {a : σ} {v : List σ}
    (h : P a ↔ ∀ d ∈ v, P d) (w : List σ) :
    (∀ d ∈ replace w [a] v, P d) ↔ ∀ d ∈ w, P d := by
  rcases replace_single_cases w a v with ⟨-, hw⟩ | ⟨x, y, rfl, -, hw⟩
  · rw [hw]
  · rw [hw]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    rw [h]
    exact and_assoc

/-- Replacing the first `a` by a word without `a` removes one `a`. -/
theorem count_replace_single [DecidableEq σ] {a : σ} {v : List σ} (hv : a ∉ v)
    (w : List σ) : (replace w [a] v).count a = w.count a - 1 := by
  rcases replace_single_cases w a v with ⟨haw, hw⟩ | ⟨x, y, rfl, hx, hw⟩
  · rw [hw]
    have := List.count_eq_zero.mpr haw
    omega
  · rw [hw]
    simp only [List.count_append, List.count_cons_self]
    have := List.count_eq_zero.mpr hx
    have := List.count_eq_zero.mpr hv
    omega

/-- `regular_compiler::replace_preimage` on `r = C* (a C*){0,k}` once it has
the class `C` and the bound `k`, with `C` the class `p` and `single c` the
class `{c}`. -/
def occPre (single : σ → α) (a : σ) (v : List σ) (r C : ZRE α σ) (k : Nat) :
    Option (ZRE α σ) :=
  match C.asClass? with
  | none => none
  | some p =>
    if EBA.models p a = true then
      if k ≠ 0 then none
      else if v.all (EBA.models p) = true then some r
      else some (.star (.cls (EBA.inf p (EBA.compl (single a)))))
    else if v.all (EBA.models p) = false then
      if k ≠ 0 then none else some r
    else some (occ C [a] (k + 1))

theorem occPre_sound [DecidableEq σ] {single : σ → α}
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) {a : σ} {v : List σ}
    {r C r' : ZRE α σ} {k : Nat} (hr : ∀ w, r.L w ↔ (occ C [a] k).L w)
    (h : occPre single a v r C k = some r') (w : List σ) :
    r'.L w ↔ r.L (replace w [a] v) := by
  cases hp : C.asClass? with
  | none => simp [occPre, hp] at h
  | some p =>
    have hC := ZRE.asClass?_sound hp
    have hr0 : k = 0 → ∀ w, r.L w ↔ ∀ d ∈ w, EBA.models p d = true := fun hk w => by
      subst hk
      exact (hr w).trans ((L_occ_zero C [a] w).trans (ZRE.L_star_of_class hC w))
    simp only [occPre, hp] at h
    split at h
    · rename_i hpa
      split at h
      · cases h
      · rename_i hk
        have hr0 := hr0 (by omega)
        split at h
        · -- `a` and all of `v` are in `C`: `r` itself.
          rename_i hv
          cases h
          rw [List.all_eq_true] at hv
          exact (hr0 w).trans ((forall_mem_replace_single (P := fun d => EBA.models p d = true)
            (iff_of_true hpa hv) w).symm.trans (hr0 _).symm)
        · -- `a` is in `C` but some letter of `v` is not: `(C∖a)*`.
          rename_i hv
          cases h
          have hq : ∀ d, EBA.models (EBA.inf p (EBA.compl (single a))) d = true ↔
              EBA.models p d = true ∧ ¬ d = a := fun d => by
            rw [EBA.models_inf, EBA.models_compl, Bool.and_eq_true, Bool.not_eq_true',
              Bool.eq_false_iff, ne_eq, hsingle]
          rw [L_star_cls, hr0]
          rcases replace_single_cases w a v with ⟨haw, hw⟩ | ⟨x, y, rfl, -, hw⟩
          · rw [hw]
            exact forall_congr' fun d => imp_congr_right fun hd =>
              (hq d).trans ⟨fun h => h.1, fun h => ⟨h, fun hda => haw (hda ▸ hd)⟩⟩
          · rw [hw]
            refine iff_of_false (fun h' => ((hq a).mp (h' a (by simp))).2 rfl) fun h' => hv ?_
            exact List.all_eq_true.mpr fun d hd => h' d (by simp [hd])
    · rename_i hpa
      have hpa : EBA.models p a = false := Bool.eq_false_iff.mpr hpa
      split at h
      · -- `a` is not in `C` and neither is some letter of `v`: `r` itself.
        rename_i hv
        split at h
        · cases h
        · rename_i hk
          cases h
          have hr0 := hr0 (by omega)
          have hv' : ¬ ∀ d ∈ v, EBA.models p d = true := fun h' => by
            have h'' := List.all_eq_true.mpr h'
            rw [hv] at h''
            cases h''
          exact (hr0 w).trans ((forall_mem_replace_single (P := fun d => EBA.models p d = true)
            (iff_of_false (fun h' => by cases hpa.symm.trans h') hv') w).symm.trans
            (hr0 _).symm)
      · -- `a` is not in `C` and all of `v` is: one more `a`.
        rename_i hv
        cases h
        have hv : ∀ d ∈ v, EBA.models p d = true := by simpa using hv
        have hav : a ∉ v := fun ha => by
          have := hv a ha
          rw [hpa] at this
          cases this
        rw [L_occ hC hpa, hr, L_occ hC hpa, count_replace_single hav]
        exact and_congr
          (forall_mem_replace_single (P := fun d => EBA.models p d = true ∨ d = a)
            ⟨fun _ d hd => Or.inl (hv d hd), fun _ => Or.inr rfl⟩ w).symm
          ⟨fun h => by omega, fun h => by omega⟩

end OccPre

/-! ## The memo -/

/-- The memo `regular_compiler::occurrence_languages`: the regexes that
`replace_preimage` builds at its end, each with its class, needle and bound
(`regular_compiler::bounded_occurrences`). -/
abbrev Known (α σ : Type) := ZRE α σ → Option (ZRE α σ × List σ × Nat)

section Memo

variable {α σ : Type}

/-- `known_counts` of `regular_compiler::replace_preimage`, and the class and
bound that its branch `if (known_counts)` reads. -/
def knownCounts [DecidableEq σ] (known : Known α σ) (u : List σ) (r : ZRE α σ) :
    Option (ZRE α σ × Nat) :=
  match known r with
  | some (C, n, k) => if n = u then some (C, k) else none
  | none => none

/-- The class `body` and the bound `occurrences` of
`regular_compiler::replace_preimage`: from the memo, from a star `C*`
(bound 0), or from the shape `C* (u C*){0,hi}`. -/
def occSource [DecidableEq α] [DecidableEq σ] (known : Known α σ) (u : List σ)
    (r : ZRE α σ) : Option (ZRE α σ × Nat) :=
  match knownCounts known u r with
  | some ck => some ck
  | none =>
    match r with
    | .star C => some (C, 0)
    | .concat (.star C) (.loop (.concat (.lit n) T) 0 (some hi)) =>
      if T = .star C ∧ n = u then some (C, hi) else none
    | _ => none

end Memo

section MemoSound

variable {α σ : Type} [EBA α σ]

/-- What the memo records: each entry `(C, n, k)` for `r` gives `r` the
language of `C* (n C*){0,k}`. -/
def KnownSound (known : Known α σ) : Prop :=
  ∀ r C n k, known r = some (C, n, k) → ∀ w, r.L w ↔ (occ C n k).L w

/-- The `occurrence_languages.insert_or_assign` of
`regular_compiler::replace_preimage`: the memo with the entry `(C, n, k)`
for `C* (n C*){0,k}`. -/
def knownInsert [DecidableEq α] [DecidableEq σ] (known : Known α σ) (C : ZRE α σ)
    (n : List σ) (k : Nat) : Known α σ :=
  fun s => if s = occ C n k then some (C, n, k) else known s

/-- The `insert_or_assign` keeps the memo sound: it records `C* (n C*){0,k}`
with `(C, n, k)`. -/
theorem KnownSound.insert [DecidableEq α] [DecidableEq σ] {known : Known α σ}
    (hknown : KnownSound known) (C : ZRE α σ) (n : List σ) (k : Nat) :
    KnownSound (knownInsert known C n k) := by
  intro r C' n' k' h w
  dsimp only [knownInsert] at h
  split at h
  · rename_i hr
    cases h
    subst hr
    exact Iff.rfl
  · exact hknown r C' n' k' h w

theorem knownCounts_sound [DecidableEq σ] {known : Known α σ} (hknown : KnownSound known)
    {u : List σ} {r C : ZRE α σ} {k : Nat} (h : knownCounts known u r = some (C, k))
    (w : List σ) : r.L w ↔ (occ C u k).L w := by
  unfold knownCounts at h
  split at h
  · rename_i C' n k' hr
    split at h
    · rename_i hn
      cases h
      subst hn
      exact hknown r _ _ _ hr w
    · cases h
  · cases h

theorem occSource_sound [DecidableEq α] [DecidableEq σ] {known : Known α σ}
    (hknown : KnownSound known) {u : List σ} {r C : ZRE α σ} {k : Nat}
    (h : occSource known u r = some (C, k)) (w : List σ) : r.L w ↔ (occ C u k).L w := by
  unfold occSource at h
  split at h
  · rename_i ck hck
    cases h
    exact knownCounts_sound hknown hck w
  · split at h
    · cases h
      exact (L_occ_zero C u w).symm
    · split at h
      · rename_i hT
        obtain ⟨rfl, rfl⟩ := hT
        cases h
        exact Iff.rfl
      · cases h
    · cases h

end MemoSound

/-! ## `replace_preimage` -/

section Preimage

variable {α σ : Type} [EBA α σ]

/-- The last two cases of `regular_compiler::replace_preimage`: a literal
target, or a class with a counted one-letter needle. -/
def tailPre [DecidableEq α] [DecidableEq σ] (single : σ → α) (known : Known α σ)
    (u v : List σ) (r : ZRE α σ) : Option (ZRE α σ) :=
  match r with
  | .lit t => some (litPre t u v)
  | _ =>
    match u with
    | [a] => (occSource known [a] r).bind fun ck => occPre single a v r ck.1 ck.2
    | _ => none

theorem tailPre_sound [DecidableEq α] [DecidableEq σ] {single : σ → α} {known : Known α σ}
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) (hknown : KnownSound known)
    {u v : List σ} {r r' : ZRE α σ} (h : tailPre single known u v r = some r')
    (w : List σ) : r'.L w ↔ r.L (replace w u v) := by
  unfold tailPre at h
  split at h
  · cases h
    exact L_litPre _ _ _ w
  · split at h
    · obtain ⟨⟨C, k⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      exact occPre_sound hsingle (occSource_sound hknown hs) h w
    · cases h

/-- The guards of `regular_compiler::replace_preimage` that return `r`: `r`
itself when it is empty or full, or when the needle and the replacement are
letters that `replacement_invariant` shows `r` cannot tell apart; `k`
otherwise. -/
def guardPre [DecidableEq σ] (u v : List σ) (r : ZRE α σ) (k : Option (ZRE α σ)) :
    Option (ZRE α σ) :=
  if r.isEmpty || r.isFullSeq then some r
  else
    match u, v with
    | [a], [b] => if replacementInvariant a b r then some r else k
    | _, _ => k

theorem guardPre_sound [DecidableEq σ] {u v : List σ} {r r' : ZRE α σ}
    {k : Option (ZRE α σ)} (hk : ∀ r'', k = some r'' → ∀ w, r''.L w ↔ r.L (replace w u v))
    (h : guardPre u v r k = some r') (w : List σ) : r'.L w ↔ r.L (replace w u v) := by
  unfold guardPre at h
  split at h
  · rename_i hr
    cases h
    rw [Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact iff_of_false (ZRE.not_L_of_isEmpty hr _) (ZRE.not_L_of_isEmpty hr _)
    · exact iff_of_true (ZRE.L_of_isFullSeq hr _) (ZRE.L_of_isFullSeq hr _)
  · split at h
    · split at h
      · rename_i hinv
        cases h
        exact (replace_of_indist (replacementInvariant_sound hinv) w).symm
      · exact hk _ h w
    · exact hk _ h w

/-- `regular_compiler::replace_preimage` for a nonempty needle `u` and a
replacement `v`. -/
def replacePreGo [DecidableEq α] [DecidableEq σ] (single : σ → α) (known : Known α σ)
    (u v : List σ) (r : ZRE α σ) : Option (ZRE α σ) :=
  guardPre u v r <|
    match r with
    | .comp x => (replacePreGo single known u v x).map ZRE.complement
    | .union x y =>
      if (knownCounts known u r).isSome then tailPre single known u v r
      else ZRE.both ZRE.union (replacePreGo single known u v x)
        (replacePreGo single known u v y)
    | .inter x y =>
      if (knownCounts known u r).isSome then tailPre single known u v r
      else ZRE.both ZRE.inter (replacePreGo single known u v x)
        (replacePreGo single known u v y)
    | .diff x y =>
      if (knownCounts known u r).isSome then tailPre single known u v r
      else ZRE.both (fun l s => .inter l (ZRE.complement s)) (replacePreGo single known u v x)
        (replacePreGo single known u v y)
    | _ => tailPre single known u v r

theorem replacePreGo_sound [DecidableEq α] [DecidableEq σ] {single : σ → α}
    {known : Known α σ} (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c)
    (hknown : KnownSound known) {u v : List σ} :
    ∀ {r r' : ZRE α σ}, replacePreGo single known u v r = some r' →
      ∀ w, r'.L w ↔ r.L (replace w u v) := by
  intro r
  induction r with
  | comp x ih =>
    intro r' h w
    rw [replacePreGo.eq_def] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [ZRE.L_complement, ih h1]
    exact Iff.rfl
  | union x y ihx ihy =>
    intro r' h w
    rw [replacePreGo.eq_def] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · exact tailPre_sound hsingle hknown hk w
    · obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      exact or_congr (ihx h1 w) (ihy h2 w)
  | inter x y ihx ihy =>
    intro r' h w
    rw [replacePreGo.eq_def] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · exact tailPre_sound hsingle hknown hk w
    · obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      exact and_congr (ihx h1 w) (ihy h2 w)
  | diff x y ihx ihy =>
    intro r' h w
    rw [replacePreGo.eq_def] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · exact tailPre_sound hsingle hknown hk w
    · obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      show r1.L w ∧ (ZRE.complement r2).L w ↔ _
      rw [ZRE.L_complement]
      exact and_congr (ihx h1 w) (not_congr (ihy h2 w))
  | _ =>
    intro r' h w
    rw [replacePreGo.eq_def] at h
    exact guardPre_sound (fun r'' hk w => tailPre_sound hsingle hknown hk w) h w

/-- `replace_preimage(r, u, v)` (`regular_compiler::replace_preimage`). An
empty needle takes the derivative by `v` (`regular_compiler::derivative`). -/
def replacePre [DecidableEq α] [DecidableEq σ] (dchar : ZRE α σ → σ → Option (ZRE α σ))
    (single : σ → α) (known : Known α σ) (u v : List σ) (r : ZRE α σ) :
    Option (ZRE α σ) :=
  match u with
  | [] => v.foldlM dchar r
  | _ :: _ => replacePreGo single known u v r

/-- P1: the result of `replace_preimage(r, u, v)` holds the words whose first
`u`, replaced by `v`, gives a word of `r`. -/
theorem replacePre_correct [DecidableEq α] [DecidableEq σ]
    {dchar : ZRE α σ → σ → Option (ZRE α σ)} {single : σ → α} {known : Known α σ}
    (hdchar : ∀ r c r', dchar r c = some r' → ∀ w, r'.L w ↔ r.L (c :: w))
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) (hknown : KnownSound known)
    {u v : List σ} {r r' : ZRE α σ} (h : replacePre dchar single known u v r = some r')
    (w : List σ) : r'.L w ↔ r.L (replace w u v) := by
  cases u with
  | nil =>
    rw [replace_nil]
    exact foldlM_dchar_sound hdchar v r r' h w
  | cons c u => exact replacePreGo_sound hsingle hknown h w

end Preimage

/-! ## Threading the memo -/

section Thread

variable {α σ : Type} [EBA α σ]

/-- The guards of `replace_preimage` that return `r`, with the memo: `r`
itself, with the memo as it is, or `k`. -/
def guardMemo [DecidableEq σ] (u v : List σ) (r : ZRE α σ) (known : Known α σ)
    (k : Known α σ × Option (ZRE α σ)) : Known α σ × Option (ZRE α σ) :=
  if r.isEmpty || r.isFullSeq then (known, some r)
  else
    match u, v with
    | [a], [b] => if replacementInvariant a b r then (known, some r) else k
    | _, _ => k

theorem guardMemo_snd [DecidableEq σ] (u v : List σ) (r : ZRE α σ) (known : Known α σ)
    (k : Known α σ × Option (ZRE α σ)) :
    (guardMemo u v r known k).2 = guardPre u v r k.2 := by
  unfold guardMemo guardPre
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem guardMemo_inv [DecidableEq σ] {I : Known α σ → Prop} (u v : List σ) (r : ZRE α σ)
    {known : Known α σ} {k : Known α σ × Option (ZRE α σ)} (h : I known) (hk : I k.1) :
    I (guardMemo u v r known k).1 := by
  unfold guardMemo
  split
  · exact h
  · split
    · split
      · exact h
      · exact hk
    · exact hk

/-- `occPre` with the memo: the result of `occPre`, and the `insert_or_assign`
of `replace_preimage` that records the regex `C* (a C*){0,k+1}` that it
builds at its end. -/
def occPreMemo [DecidableEq α] [DecidableEq σ] (single : σ → α) (a : σ) (v : List σ)
    (r C : ZRE α σ) (k : Nat) (known : Known α σ) : Known α σ × Option (ZRE α σ) :=
  match C.asClass? with
  | some p =>
    if EBA.models p a = false ∧ v.all (EBA.models p) = true then
      (knownInsert known C [a] (k + 1), some (occ C [a] (k + 1)))
    else (known, occPre single a v r C k)
  | none => (known, none)

theorem occPreMemo_snd [DecidableEq α] [DecidableEq σ] (single : σ → α) (a : σ)
    (v : List σ) (r C : ZRE α σ) (k : Nat) (known : Known α σ) :
    (occPreMemo single a v r C k known).2 = occPre single a v r C k := by
  cases hp : C.asClass? with
  | none => simp [occPreMemo, occPre, hp]
  | some p =>
    by_cases h : EBA.models p a = false ∧ v.all (EBA.models p) = true
    · simp [occPreMemo, occPre, hp, h.1, h.2]
    · simp only [occPreMemo, hp, ite_eq_right h]

/-- The last two cases of `replace_preimage` with the memo. -/
def tailPreMemo [DecidableEq α] [DecidableEq σ] (single : σ → α) (u v : List σ)
    (r : ZRE α σ) (known : Known α σ) : Known α σ × Option (ZRE α σ) :=
  match r with
  | .lit t => (known, some (litPre t u v))
  | _ =>
    match u with
    | [a] =>
      match occSource known [a] r with
      | some (C, k) => occPreMemo single a v r C k known
      | none => (known, none)
    | _ => (known, none)

theorem tailPreMemo_snd [DecidableEq α] [DecidableEq σ] (single : σ → α) (u v : List σ)
    (r : ZRE α σ) (known : Known α σ) :
    (tailPreMemo single u v r known).2 = tailPre single known u v r := by
  unfold tailPreMemo tailPre
  split
  · rfl
  · split
    · split
      · next C k heq =>
        rw [heq]
        exact occPreMemo_snd single _ v r C k known
      · next heq =>
        rw [heq]
        rfl
    · rfl

theorem tailPreMemo_inv [DecidableEq α] [DecidableEq σ] {I : Known α σ → Prop}
    (hI : ∀ m C n k, I m → I (knownInsert m C n k)) (single : σ → α) (u v : List σ)
    (r : ZRE α σ) {known : Known α σ} (h : I known) :
    I (tailPreMemo single u v r known).1 := by
  unfold tailPreMemo
  split
  · exact h
  · split
    · split
      · unfold occPreMemo
        split
        · split
          · exact hI _ _ _ _ h
          · exact h
        · exact h
      · exact h
    · exact h

/-- The union, intersection and difference case of `replace_preimage` with the
memo: the preimage of the left operand (`left`), then, unless it throws, that
of the right one (`right`), which sees the memo after the left one, and `f`
of the two. -/
def bothMemo {β M : Type} (f : β → β → β) (x y : M → M × Option β) (m : M) :
    M × Option β :=
  let p := x m
  match p.2 with
  | some a =>
    let q := y p.1
    (q.1, q.2.map (f a))
  | none => (p.1, none)

theorem bothMemo_snd {β M : Type} (f : β → β → β) (x y : M → M × Option β) (m : M) :
    (bothMemo f x y m).2 = ZRE.both f (x m).2 (y (x m).1).2 := by
  unfold bothMemo
  dsimp only
  cases (x m).2 <;> cases (y (x m).1).2 <;> rfl

theorem bothMemo_inv {β M : Type} {I : M → Prop} (f : β → β → β) {x y : M → M × Option β}
    (hx : ∀ m, I m → I (x m).1) (hy : ∀ m, I m → I (y m).1) {m : M} (h : I m) :
    I (bothMemo f x y m).1 := by
  unfold bothMemo
  dsimp only
  cases (x m).2 with
  | none => exact hx m h
  | some a => exact hy _ (hx m h)

/-- `regular_compiler::replace_preimage` for a nonempty needle `u` and a
replacement `v`, with the memo `known` threaded as the C++ threads it: the
memo after the call, and the result. -/
def replacePreGoMemo [DecidableEq α] [DecidableEq σ] (single : σ → α) (u v : List σ)
    (r : ZRE α σ) (known : Known α σ) : Known α σ × Option (ZRE α σ) :=
  guardMemo u v r known <|
    match r with
    | .comp x =>
      let p := replacePreGoMemo single u v x known
      (p.1, p.2.map ZRE.complement)
    | .union x y =>
      if (knownCounts known u r).isSome then tailPreMemo single u v r known
      else
        bothMemo ZRE.union (replacePreGoMemo single u v x) (replacePreGoMemo single u v y)
          known
    | .inter x y =>
      if (knownCounts known u r).isSome then tailPreMemo single u v r known
      else
        bothMemo ZRE.inter (replacePreGoMemo single u v x) (replacePreGoMemo single u v y)
          known
    | .diff x y =>
      if (knownCounts known u r).isSome then tailPreMemo single u v r known
      else
        bothMemo (fun l s => .inter l (ZRE.complement s)) (replacePreGoMemo single u v x)
          (replacePreGoMemo single u v y) known
    | _ => tailPreMemo single u v r known

/-- Each property of the memo that `knownInsert` (the `insert_or_assign`)
keeps holds after the call. -/
theorem replacePreGoMemo_inv [DecidableEq α] [DecidableEq σ] {I : Known α σ → Prop}
    (hI : ∀ m C n k, I m → I (knownInsert m C n k)) (single : σ → α) (u v : List σ) :
    ∀ (r : ZRE α σ) {known : Known α σ}, I known →
      I (replacePreGoMemo single u v r known).1 := by
  intro r
  induction r with
  | comp x ih =>
    intro known h
    rw [replacePreGoMemo.eq_def]
    exact guardMemo_inv u v _ h (ih h)
  | union x y ihx ihy =>
    intro known h
    rw [replacePreGoMemo.eq_def]
    refine guardMemo_inv u v _ h ?_
    dsimp only
    split
    · exact tailPreMemo_inv hI single u v _ h
    · exact bothMemo_inv _ (fun _ h => ihx h) (fun _ h => ihy h) h
  | inter x y ihx ihy =>
    intro known h
    rw [replacePreGoMemo.eq_def]
    refine guardMemo_inv u v _ h ?_
    dsimp only
    split
    · exact tailPreMemo_inv hI single u v _ h
    · exact bothMemo_inv _ (fun _ h => ihx h) (fun _ h => ihy h) h
  | diff x y ihx ihy =>
    intro known h
    rw [replacePreGoMemo.eq_def]
    refine guardMemo_inv u v _ h ?_
    dsimp only
    split
    · exact tailPreMemo_inv hI single u v _ h
    · exact bothMemo_inv _ (fun _ h => ihx h) (fun _ h => ihy h) h
  | _ =>
    intro known h
    rw [replacePreGoMemo.eq_def]
    exact guardMemo_inv u v _ h (tailPreMemo_inv hI single u v _ h)

/-- From a sound memo, `replacePreGoMemo` gives the preimage, as
`replacePreGo` does. -/
theorem replacePreGoMemo_sound [DecidableEq α] [DecidableEq σ] {single : σ → α}
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) {u v : List σ} :
    ∀ {r r' : ZRE α σ} {known : Known α σ}, KnownSound known →
      (replacePreGoMemo single u v r known).2 = some r' →
        ∀ w, r'.L w ↔ r.L (replace w u v) := by
  have hinv : ∀ (r : ZRE α σ) {known : Known α σ}, KnownSound known →
      KnownSound (replacePreGoMemo single u v r known).1 :=
    replacePreGoMemo_inv (fun _ _ _ _ h => h.insert _ _ _) single u v
  intro r
  induction r with
  | comp x ih =>
    intro r' known hknown h w
    rw [replacePreGoMemo.eq_def, guardMemo_snd] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [ZRE.L_complement, ih hknown h1]
    exact Iff.rfl
  | union x y ihx ihy =>
    intro r' known hknown h w
    rw [replacePreGoMemo.eq_def, guardMemo_snd] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · rw [tailPreMemo_snd] at hk
      exact tailPre_sound hsingle hknown hk w
    · rw [bothMemo_snd] at hk
      obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      exact or_congr (ihx hknown h1 w) (ihy (hinv x hknown) h2 w)
  | inter x y ihx ihy =>
    intro r' known hknown h w
    rw [replacePreGoMemo.eq_def, guardMemo_snd] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · rw [tailPreMemo_snd] at hk
      exact tailPre_sound hsingle hknown hk w
    · rw [bothMemo_snd] at hk
      obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      exact and_congr (ihx hknown h1 w) (ihy (hinv x hknown) h2 w)
  | diff x y ihx ihy =>
    intro r' known hknown h w
    rw [replacePreGoMemo.eq_def, guardMemo_snd] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    split at hk
    · rw [tailPreMemo_snd] at hk
      exact tailPre_sound hsingle hknown hk w
    · rw [bothMemo_snd] at hk
      obtain ⟨r1, r2, h1, h2, rfl⟩ := ZRE.both_eq_some.mp hk
      show r1.L w ∧ (ZRE.complement r2).L w ↔ _
      rw [ZRE.L_complement]
      exact and_congr (ihx hknown h1 w) (not_congr (ihy (hinv x hknown) h2 w))
  | _ =>
    intro r' known hknown h w
    rw [replacePreGoMemo.eq_def, guardMemo_snd] at h
    refine guardPre_sound (fun r'' hk w => ?_) h w
    dsimp only at hk
    rw [tailPreMemo_snd] at hk
    exact tailPre_sound hsingle hknown hk w

/-- The memo as the `insert_or_assign` of `replace_preimage` fills it with the
builders of the model: each entry `(C, n, k)` is that of the regex
`C* (n C*){0,k}` itself. -/
def KnownShape (known : Known α σ) : Prop :=
  ∀ r C n k, known r = some (C, n, k) → r = occ C n k

omit [EBA α σ] in
theorem KnownShape.empty : KnownShape (fun _ => none : Known α σ) := fun _ _ _ _ h => nomatch h

omit [EBA α σ] in
theorem KnownShape.insert [DecidableEq α] [DecidableEq σ] {known : Known α σ}
    (h : KnownShape known) (C : ZRE α σ) (n : List σ) (k : Nat) :
    KnownShape (knownInsert known C n k) := by
  intro r C' n' k' hr
  dsimp only [knownInsert] at hr
  split at hr
  · rename_i he
    cases hr
    exact he
  · exact h r C' n' k' hr

omit [EBA α σ] in
theorem knownCounts_empty [DecidableEq σ] (u : List σ) (r : ZRE α σ) :
    knownCounts (fun _ => none : Known α σ) u r = none := rfl

omit [EBA α σ] in
theorem knownCounts_shape [DecidableEq σ] {known : Known α σ} (h : KnownShape known)
    {u : List σ} {r C : ZRE α σ} {k : Nat} (hk : knownCounts known u r = some (C, k)) :
    r = occ C u k := by
  unfold knownCounts at hk
  split at hk
  · rename_i C' n k' hr
    split at hk
    · rename_i hn
      cases hk
      subst hn
      exact h r _ _ _ hr
    · cases hk
  · cases hk

omit [EBA α σ] in
theorem knownCounts_shape_none [DecidableEq σ] {known : Known α σ} (h : KnownShape known)
    {u : List σ} {r : ZRE α σ} (hr : ∀ C k, r ≠ occ C u k) : knownCounts known u r = none := by
  cases hk : knownCounts known u r with
  | none => rfl
  | some ck => exact absurd (knownCounts_shape h hk) (hr ck.1 ck.2)

omit [EBA α σ] in
/-- The shape test of `replace_preimage` reads from a key of the memo the
class and the bound of its entry, so a memo of the model's shape finds
nothing more. -/
theorem occSource_shape [DecidableEq α] [DecidableEq σ] {known : Known α σ}
    (h : KnownShape known) (u : List σ) (r : ZRE α σ) :
    occSource known u r = occSource (fun _ => none) u r := by
  cases hk : knownCounts known u r with
  | none =>
    unfold occSource
    rw [hk, knownCounts_empty]
  | some ck =>
    obtain ⟨C, k⟩ := ck
    obtain rfl := knownCounts_shape h hk
    unfold occSource
    rw [hk, knownCounts_empty]
    simp [occ]

theorem tailPre_shape [DecidableEq α] [DecidableEq σ] {single : σ → α} {known : Known α σ}
    (h : KnownShape known) (u v : List σ) (r : ZRE α σ) :
    tailPre single known u v r = tailPre single (fun _ => none) u v r := by
  unfold tailPre
  simp only [occSource_shape h]

/-- With a memo of the model's shape, `replacePreGoMemo` gives what
`replacePreGo` gives with the empty memo. -/
theorem replacePreGoMemo_plain [DecidableEq α] [DecidableEq σ] {single : σ → α}
    {u v : List σ} :
    ∀ (r : ZRE α σ) {known : Known α σ}, KnownShape known →
      (replacePreGoMemo single u v r known).2 = replacePreGo single (fun _ => none) u v r := by
  have hinv : ∀ (r : ZRE α σ) {known : Known α σ}, KnownShape known →
      KnownShape (replacePreGoMemo single u v r known).1 :=
    replacePreGoMemo_inv (fun _ _ _ _ h => h.insert _ _ _) single u v
  intro r
  induction r with
  | comp x ih =>
    intro known h
    rw [replacePreGoMemo.eq_def, guardMemo_snd, replacePreGo.eq_def]
    dsimp only
    rw [ih h]
  | union x y ihx ihy =>
    intro known h
    have h0 : knownCounts known u (.union x y) = none :=
      knownCounts_shape_none h fun _ _ he => by cases he
    rw [replacePreGoMemo.eq_def, guardMemo_snd, replacePreGo.eq_def]
    dsimp only
    rw [h0, knownCounts_empty]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [bothMemo_snd, ihx h, ihy (hinv x h)]
  | inter x y ihx ihy =>
    intro known h
    have h0 : knownCounts known u (.inter x y) = none :=
      knownCounts_shape_none h fun _ _ he => by cases he
    rw [replacePreGoMemo.eq_def, guardMemo_snd, replacePreGo.eq_def]
    dsimp only
    rw [h0, knownCounts_empty]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [bothMemo_snd, ihx h, ihy (hinv x h)]
  | diff x y ihx ihy =>
    intro known h
    have h0 : knownCounts known u (.diff x y) = none :=
      knownCounts_shape_none h fun _ _ he => by cases he
    rw [replacePreGoMemo.eq_def, guardMemo_snd, replacePreGo.eq_def]
    dsimp only
    rw [h0, knownCounts_empty]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [bothMemo_snd, ihx h, ihy (hinv x h)]
  | _ =>
    intro known h
    rw [replacePreGoMemo.eq_def, guardMemo_snd, replacePreGo.eq_def]
    dsimp only
    rw [tailPreMemo_snd, tailPre_shape h]

/-- `replace_preimage(r, u, v)` with the memo: the memo after the call, and
the result. An empty needle takes the derivative by `v`, which leaves the
memo as it is. -/
def replacePreMemo [DecidableEq α] [DecidableEq σ] (dchar : ZRE α σ → σ → Option (ZRE α σ))
    (single : σ → α) (u v : List σ) (r : ZRE α σ) (known : Known α σ) :
    Known α σ × Option (ZRE α σ) :=
  match u with
  | [] => (known, v.foldlM dchar r)
  | _ :: _ => replacePreGoMemo single u v r known

/-- P1 with the memo: from a sound memo, `replace_preimage(r, u, v)` gives the
words whose first `u`, replaced by `v`, gives a word of `r`, and it leaves the
memo sound. -/
theorem replacePreMemo_correct [DecidableEq α] [DecidableEq σ]
    {dchar : ZRE α σ → σ → Option (ZRE α σ)} {single : σ → α} {known : Known α σ}
    (hdchar : ∀ r c r', dchar r c = some r' → ∀ w, r'.L w ↔ r.L (c :: w))
    (hsingle : ∀ c d, EBA.models (single c) d = true ↔ d = c) (hknown : KnownSound known)
    (u v : List σ) (r : ZRE α σ) :
    KnownSound (replacePreMemo dchar single u v r known).1 ∧
      ∀ r', (replacePreMemo dchar single u v r known).2 = some r' →
        ∀ w, r'.L w ↔ r.L (replace w u v) := by
  cases u with
  | nil =>
    refine ⟨hknown, fun r' h w => ?_⟩
    rw [replace_nil]
    exact foldlM_dchar_sound hdchar v r r' h w
  | cons c u =>
    exact ⟨replacePreGoMemo_inv (fun _ _ _ _ h => h.insert _ _ _) single _ v r hknown,
      fun r' h w => replacePreGoMemo_sound hsingle hknown h w⟩

/-- With a memo of the model's shape, `replace_preimage(r, u, v)` gives what
`replacePre` gives with the empty memo, and the memo keeps its shape. -/
theorem replacePreMemo_plain [DecidableEq α] [DecidableEq σ]
    (dchar : ZRE α σ → σ → Option (ZRE α σ)) (single : σ → α) {known : Known α σ}
    (h : KnownShape known) (u v : List σ) (r : ZRE α σ) :
    KnownShape (replacePreMemo dchar single u v r known).1 ∧
      (replacePreMemo dchar single u v r known).2 =
        replacePre dchar single (fun _ => none) u v r := by
  cases u with
  | nil => exact ⟨h, rfl⟩
  | cons c u =>
    exact ⟨replacePreGoMemo_inv (fun _ _ _ _ h => h.insert _ _ _) single _ v r h,
      replacePreGoMemo_plain r h⟩

/-- The calls `replace_preimage(r, u, v)` of a pass, for the triples
`(u, v, r)` in order, from the memo `known`: the memo after them, and their
results. -/
def replacePreRun [DecidableEq α] [DecidableEq σ] (dchar : ZRE α σ → σ → Option (ZRE α σ))
    (single : σ → α) :
    List (List σ × List σ × ZRE α σ) → Known α σ → Known α σ × List (Option (ZRE α σ))
  | [], known => (known, [])
  | (u, v, r) :: calls, known =>
    let p := replacePreMemo dchar single u v r known
    let q := replacePreRun dchar single calls p.1
    (q.1, p.2 :: q.2)

/-- A pass starts with the empty memo (`seq_regular_simplifier::reduce` makes
one compiler), and the calls of `replace_preimage` in it give the results of
`replacePre` with the empty memo. -/
theorem replacePreRun_plain [DecidableEq α] [DecidableEq σ]
    (dchar : ZRE α σ → σ → Option (ZRE α σ)) (single : σ → α)
    (calls : List (List σ × List σ × ZRE α σ)) :
    (replacePreRun dchar single calls fun _ => none).2 =
      calls.map fun c => replacePre dchar single (fun _ => none) c.1 c.2.1 c.2.2 := by
  suffices h : ∀ known : Known α σ, KnownShape known →
      (replacePreRun dchar single calls known).2 =
        calls.map fun c => replacePre dchar single (fun _ => none) c.1 c.2.1 c.2.2 from
    h _ KnownShape.empty
  induction calls with
  | nil => intro _ _; rfl
  | cons c calls ih =>
    intro known h
    obtain ⟨u, v, r⟩ := c
    obtain ⟨h1, h2⟩ := replacePreMemo_plain dchar single h u v r
    simp only [replacePreRun, List.map_cons, h2, ih _ h1]

end Thread

end Z3SeqProofs.SeqRegular
