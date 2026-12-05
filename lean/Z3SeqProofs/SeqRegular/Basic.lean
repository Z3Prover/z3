import Z3SeqProofs.LoopRules

/-
The regexes that `seq_regular_simplifier`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) builds its results from,
and their languages.

* `character` is `re.allchar`, `allChar`: the one-letter words
  (`L_allChar`).
* `all` is `re.all`, `RE.fullSeq`: every word (`L_fullSeq`).
* `length(lo, hi)` is `lenBounded lo hi` and `length(lo)` is `lenRE lo none`:
  the words whose length lies in `[lo, hi]` (`L_lenBounded`, `L_lenRE`).
  The model follows the case split of the C++. Its budget checks make the
  rewrite fail, so they need no model.
* `avoiding(c)` is `(Σ∖c)*`, `avoid q` with `q` the class `{c}`: the words
  without `c` (`L_avoid`). The abstract EBA has no singleton classes, so the
  lemmas take a class `q` with `models q d ↔ d = c`.
* `lit(c)` for a one-letter string `c` is `str.to_re "c"`, the class
  `.pred q` (`L_single`).

The C++ combines these with `cat`, `join`, `meet`, `star` and `rw.mk_loop`,
which are `mk_re_append`, `mk_union`, `mk_inter`, `mk_star` and `mk_loop`
of `seq_rewriter`. These build regexes with the languages of `.concat`,
`.union`, `.inter`, `.star` and `.loop` (`appendR_correct`,
`unionR_correct`, `interR_correct`, `starR_correct` and `loopR_correct` in
`SeqRewriter.lean`), so the models here and in the files that import this one
use the plain constructors. `cat({x, y, z})` folds the list into `cat` from
`epsilon`; `cat3` builds the same `((ε·x)·y)·z`, and `L_cat3` reads it as
`x·(y·z)`.
-/
namespace Z3SeqProofs.SeqRegular

variable {α σ : Type} [EBA α σ]

theorem L_union (a b : RE α) (w : List σ) : L (.union a b) w ↔ L a w ∨ L b w := Iff.rfl

theorem L_inter (a b : RE α) (w : List σ) : L (.inter a b) w ↔ L a w ∧ L b w := Iff.rfl

/-- `cat({x, y, z})`. -/
def cat3 (x y z : RE α) : RE α := .concat (.concat (.concat .eps x) y) z

theorem L_cat3 (x y z : RE α) (w : List σ) :
    L (cat3 x y z) w ↔ L (.concat x (.concat y z)) w := by
  rw [cat3, L_concat_assoc, L_concat_assoc, L_concat_eps_left]

/-- `character`: `re.allchar`. -/
def allChar : RE α := .pred EBA.top

theorem L_allChar (w : List σ) : L (allChar : RE α) w ↔ w.length = 1 := by
  rw [List.length_eq_one_iff]
  constructor
  · rintro ⟨c, rfl, -⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl, EBA.models_top c⟩

/-- `length(lo, hi)`. -/
def lenBounded (lo hi : Nat) : RE α :=
  if hi < lo then .bot
  else if hi = 0 then .eps
  else if lo = 1 ∧ hi = 1 then allChar
  else .loop allChar lo (some hi)

theorem L_lenBounded (lo hi : Nat) (w : List σ) :
    L (lenBounded lo hi : RE α) w ↔ lo ≤ w.length ∧ w.length ≤ hi := by
  unfold lenBounded
  split
  · simp only [L, false_iff]
    omega
  · split
    · simp only [L]
      rw [← List.length_eq_zero_iff]
      omega
    · split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        rw [L_allChar]
        omega
      · show loopL (L (.pred EBA.top : RE α)) lo (some hi) w ↔ _
        rw [loopL_pred]
        simp [EBA.models_top]

/-- `Σᵏ·A`: the words with at least `k` letters whose rest after the first `k`
is in `A`. -/
theorem L_concat_len_left (k : Nat) (A : RE α) (w : List σ) :
    L (.concat (lenBounded k k) A) w ↔ k ≤ w.length ∧ L A (w.drop k) := by
  show (∃ w1 w2, w = w1 ++ w2 ∧ L (lenBounded k k) w1 ∧ L A w2) ↔ _
  simp only [L_lenBounded]
  constructor
  · rintro ⟨w1, w2, rfl, ⟨h1, h2⟩, hA⟩
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rwa [List.drop_left' (by omega)]
  · rintro ⟨hk, hA⟩
    refine ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, ?_, hA⟩
    simp only [List.length_take]
    omega

/-- `A·Σᵏ`: the words with at least `k` letters whose rest before the last
`k` is in `A`. -/
theorem L_concat_len_right (k : Nat) (A : RE α) (w : List σ) :
    L (.concat A (lenBounded k k)) w ↔ k ≤ w.length ∧ L A (w.take (w.length - k)) := by
  show (∃ w1 w2, w = w1 ++ w2 ∧ L A w1 ∧ L (lenBounded k k) w2) ↔ _
  simp only [L_lenBounded]
  constructor
  · rintro ⟨w1, w2, rfl, hA, ⟨h1, h2⟩⟩
    have hk : (w1 ++ w2).length - k = w1.length := by
      simp only [List.length_append]
      omega
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rwa [hk, List.take_left' rfl]
  · rintro ⟨hk, hA⟩
    refine ⟨w.take (w.length - k), w.drop (w.length - k), (List.take_append_drop _ w).symm,
      hA, ?_⟩
    simp only [List.length_drop]
    omega

/-- `length(lo, hi)` with `hi = none` for the C++ `-1`. -/
def lenRE (lo : Nat) : Option Nat → RE α
  | some hi => lenBounded lo hi
  | none => if lo = 0 then RE.fullSeq else .concat (lenBounded lo lo) RE.fullSeq

theorem L_lenRE (lo : Nat) (hi : Option Nat) (w : List σ) :
    L (lenRE lo hi : RE α) w ↔ lo ≤ w.length ∧ ∀ n, hi = some n → w.length ≤ n := by
  cases hi with
  | some hi => simp [lenRE, L_lenBounded]
  | none =>
    simp only [lenRE]
    split
    · rename_i h
      subst h
      simp [L_fullSeq]
    · rw [L_concat_len_left]
      simp [L_fullSeq]

/-- A star of a class: the words over the class. -/
theorem L_star_pred (p : α) (w : List σ) :
    L (.star (.pred p) : RE α) w ↔ ∀ d ∈ w, EBA.models p d = true := by
  show starL (L (.pred p : RE α)) w ↔ _
  rw [← loopL_zero_none, loopL_pred]
  simp

/-- `str.to_re "c"`, as the class `q = {c}`. -/
theorem L_single {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (w : List σ) :
    L (.pred q : RE α) w ↔ w = [c] := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    rw [(hq d).mp hd]
  · rintro rfl
    exact ⟨c, rfl, (hq c).mpr rfl⟩

/-- `avoiding(c)`: `(Σ∖c)*`, where `q` is the class `{c}`. -/
def avoid (q : α) : RE α := .star (.pred (EBA.compl q))

theorem L_avoid {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (w : List σ) :
    L (avoid q) w ↔ c ∉ w := by
  have key : ∀ d, EBA.models (EBA.compl q) d = true ↔ d ≠ c := by
    intro d
    rw [EBA.models_compl, ne_eq, ← hq d]
    cases EBA.models q d <;> simp
  simp only [avoid, L_star_pred, key]
  constructor
  · intro h hc
    exact h c hc rfl
  · intro h d hd hdc
    subst hdc
    exact h hd

/-- A result guarded by a side condition, `cond ? A : empty`. -/
theorem L_ite_bot (p : Prop) [Decidable p] (A : RE α) (w : List σ) :
    L (if p then A else .bot) w ↔ p ∧ L A w := by
  by_cases h : p <;> simp [h, L]

/-- `(r ∩ Σ)·Σ*`: the nonempty words whose first letter is a word of `r`. -/
theorem L_first_letter (r : RE α) (t : List σ) :
    L (.concat (.inter r allChar) RE.fullSeq) t ↔ t ≠ [] ∧ L r (t.take 1) := by
  constructor
  · rintro ⟨w, t', rfl, ⟨hr, hw⟩, -⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ((L_allChar w).mp hw)
    exact ⟨by simp, by simpa using hr⟩
  · rintro ⟨ht, hr⟩
    obtain ⟨a, t', rfl⟩ := List.exists_cons_of_ne_nil ht
    exact ⟨[a], t', rfl, ⟨by simpa using hr, (L_allChar [a]).mpr rfl⟩, L_fullSeq t'⟩

/-- `Σ*·(r ∩ Σ)`: the nonempty words whose last letter is a word of `r`. -/
theorem L_last_letter (r : RE α) (t : List σ) :
    L (.concat RE.fullSeq (.inter r allChar)) t ↔ ∃ t' a, t = t' ++ [a] ∧ L r [a] := by
  constructor
  · rintro ⟨t', w, rfl, -, hr, hw⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ((L_allChar w).mp hw)
    exact ⟨t', a, rfl, hr⟩
  · rintro ⟨t', a, rfl, hr⟩
    exact ⟨t', [a], rfl, L_fullSeq t', hr, (L_allChar [a]).mpr rfl⟩

/-- `c·A`, where `q` is the class `{c}`. -/
theorem L_delim {q : α} {c : σ} (hq : ∀ d, EBA.models q d = true ↔ d = c) (A : RE α)
    (w : List σ) : L (.concat (.pred q) A) w ↔ ∃ v, w = c :: v ∧ L A v := by
  constructor
  · rintro ⟨w1, v, rfl, h1, h2⟩
    rw [L_single hq] at h1
    subst h1
    exact ⟨v, rfl, h2⟩
  · rintro ⟨v, rfl, h⟩
    exact ⟨[c], v, rfl, (L_single hq _).mpr rfl, h⟩

end Z3SeqProofs.SeqRegular
