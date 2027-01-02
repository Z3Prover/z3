import Z3SeqProofs.SeqSubset
import Z3SeqProofs.RegexOrder

/-
The regex constructors of `seq_rewriter` (`src/ast/rewriter/seq_rewriter.cpp`,
wrappers in `seq_rewriter.h`).
`seq_derive.cpp` holds the rewriter as `seq_rewriter& m_re`
and calls `m_re.mk_union_base`, `m_re.mk_inter`, `m_re.mk_complement`,
`m_re.mk_re_append`, `m_re.mk_star` and `m_re.mk_loop`. The wrappers apply a rewrite
(`mk_re_union`, `mk_re_inter`, `mk_re_complement`, `mk_re_concat`,
`mk_re_star`, and `mk_re_loop` through `mk_app`) and build the raw node on
`BR_FAILED`. They take any other result as is, without rewriting it again.

  Z3               model      theorem
  `mk_union`       `unionR`   `unionR_correct`
  `mk_union_base`  `unionBase` `unionBase_correct`
  `mk_inter`       `interR`   `interR_correct`
  `mk_complement`  `complR`   `complR_correct`
  `mk_re_append`   `appendR`  `appendR_correct`
  `mk_star`        `starR`    `starR_correct`
  `mk_loop`        `loopR`    `loopR_correct`
  `mk_re_power`    `powerR`   `powerR_correct`

Each model applies Z3's rules in Z3's order, so that it builds the regex
that Z3 builds, up to the differences listed below. Each theorem proves
that this regex denotes the language of the raw node.

* `mk_re_union` first tries `loopUnion` on two repetitions of the same body.
  Its fallback `mk_union_base` is also used directly by the derivative to
  preserve its union atoms, and by the recursive constructors below.
  It tries `try_collapse_re_union`, else `mk_regex_union_normalize`,
  and `mk_re_inter` is analogous. Both normalizers end in
  `merge_regex_sets` (`mergeAux`), whose `compose` consults `is_subset`
  (`isSubset`, `SeqSubset.lean`). Z3 orders the merged sets by expression
  id, comparing a complement by the id of its argument; `cmpRE` takes any
  `TotalOrder (RE α)` instead.
* `mk_re_complement` distributes over unions and intersections with
  `mk_inter` and `mk_union_base`, so `complR` calls `interR` and `unionBase`.
* `mk_re_concat` calls `mk_re_append` again for `r*·r → r·r*` and
  `(a1·a2)·b → a1·(a2·b)`, and `mk_re_star` calls `mk_star(mk_union_base(..))`.
  `appendR` recurses structurally. `starR` uses fuel `a.size`, and
  `starRAux_correct` holds for every fuel.
* Between these two rules, `mk_re_concat` merges two repetitions of one
  body (`loopMerge`): `R{l1,h1}·R{l2,h2}` and `R{l1,}·R{l2,}` (`loopPair`),
  then a pass over `a·b` and one over `b·a` that merges a loop with a loop,
  with `R*` or with `R` (`loopIter`). The merged loop is built by `mk_loop`.
* `RE.loop r lo (some hi)` is `((_ re.loop lo hi) r)` and `RE.loop r lo none`
  is the one-parameter `((_ re.loop lo) r)`, i.e. `r{lo,}`. `mk_re_loop`
  applies five rules for empty bounds, an empty body, `{0,0}`, `{0,}` and
  `{1,1}` (`loopHead`), then flattens a nested loop or `R⁺` by calling
  `mk_loop` again, which `loopR` does by structural recursion.
  `mk_re_power` turns `((_ re.^ k) r)` into `mk_loop(r, k, k)`. Z3's bounds
  are `unsigned`; under its overflow guards against `UINT_MAX` (`uintMax`),
  `Nat` arithmetic agrees with Z3's.
* `RE.posLen r` is the `get_info(r).min_length > 0` of the `Σ⁺` rules of
  the normalizers. Nullability is always known on `RE`, and then the two
  agree.

Representation. As in `SeqSubset.lean`, `RE.fullSeq` is `re.all`,
`RE.dotPlus` is `re.+ re.allchar`, and `pred` stands for a character
class. `RE.asStarZ` does not match `RE.fullSeq` and `RE.asConcat` does not
match `RE.dotPlus`, as `is_star` does not match `re.all` and `is_concat`
does not match `re.+`.

Character classes. `RE.rangeOf?` follows `regex_to_range_predicate`
(`seq_range_collapse.cpp`) and `ofPred` follows `range_predicate_to_regex`,
with two differences.

* Z3 materializes a class as `re.none`, `re.allchar`, `to_re "c"`, a
  `re.range`, or a union of these sorted by id. `ofPred` keeps the class
  in one `pred` node, and turns only `EBA.bot` into `bot`.
* `regex_to_range_predicate` accepts `re.range` with concrete bounds,
  `re.allchar`, and `re.of_pred` lambdas whose guard it can translate, but
  not `to_re "c"`, which is how `mk_range` builds a one-character class.
  Where Z3 cannot collapse a pair of classes, it normalizes them, while
  `RE.rangeOf?` accepts every `pred`.

Both results denote the same language, so these differences concern
faithfulness, not soundness. `ClassSpelling.lean` models Z3's side of
both differences and proves this.

Emptiness. `reduceIsEmpty` models `reduce_re_is_empty`, which `reduce_re_eq`
applies to `r = ∅`. It rewrites `r = ∅` to an `EmptyF` formula:

* a union is empty when both operands are, a concatenation when one is;
* a star, `ε` and `re.allchar` are never empty, and neither is `R{0,hi}`
  or `R{0,}`;
* `R{lo,}`, and `R{lo,hi}` with `1 ≤ lo ≤ hi`, are empty when `R` is;
* an intersection with a union operand is distributed over it.

`reduceIsEmpty_sound` assumes a non-empty alphabet, as the rule for
`re.allchar` does. The rules for `re.range` with concrete bounds and for
`to_re` of a non-empty string are not modeled; `pred` stands for both.

Not modeled:

* rules that cannot fire: the two `false &&` xor rules of
  `mk_regex_union_normalize`, and the range hull and range meet rules of
  the normalizers. Their `is_range` accepts only one-character string
  bounds. `mk_union_base` and `mk_re_inter` call `try_collapse` first, which
  collapses such pairs, and the other caller, the distribution
  `Σ*·(u1|u2)` of `mk_re_concat`, never passes ranges;
* `mk_re_union0` and `mk_re_inter0`, which nothing calls;
* the `ite` rules, and `re_and(is_nullable(r2), r1)` for an unknown
  nullability;
* loops whose bounds are terms, `(re.loop r lo)` and `(re.loop r lo hi)`,
  which `mk_re_loop` turns into `mk_loop` when the bounds are numerals;
* nodes that `RE` lacks: `to_re` of anything but the empty string,
  `re.opt`, `re.+` of anything but `re.allchar`, `re.diff` and
  `re.reverse`.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Minimum length -/

/-- `get_info(r).min_length > 0`: `r` has no empty word. `bot` has
`min_length = UINT_MAX`, and a complement has `min_length = 1` exactly
when its argument is nullable. A loop with `hi < lo` has `min_length =
UINT_MAX` (`info::loop`); otherwise its `min_length` is
`mul_truncate(min_length(a), lo)` (`len_abs::loop`), which is positive
exactly when `lo > 0` and `a`'s is. -/
def RE.posLen : RE α → Bool
  | .eps => false
  | .bot => true
  | .pred _ => true
  | .union a b => a.posLen && b.posLen
  | .inter a b => a.posLen || b.posLen
  | .concat a b => a.posLen || b.posLen
  | .star _ => false
  | .compl a => null a
  | .xor _ _ => false
  | .loop a lo hi => !(hi.all (fun n => decide (lo ≤ n))) || (lo != 0 && a.posLen)

/-- The words of a `posLen` regex are non-empty. -/
theorem RE.posLen_sound {r : RE α} (h : r.posLen = true) {w : List σ} (hw : L r w) : w ≠ [] := by
  induction r generalizing w with
  | eps => simp [RE.posLen] at h
  | bot => exact hw.elim
  | pred p => obtain ⟨c, rfl, -⟩ := hw; simp
  | union a b iha ihb =>
    simp only [RE.posLen, Bool.and_eq_true] at h
    rcases hw with hw | hw
    · exact iha h.1 hw
    · exact ihb h.2 hw
  | inter a b iha ihb =>
    simp only [RE.posLen, Bool.or_eq_true] at h
    rcases h with h | h
    · exact iha h hw.1
    · exact ihb h hw.2
  | concat a b iha ihb =>
    simp only [RE.posLen, Bool.or_eq_true] at h
    obtain ⟨w1, w2, rfl, h1, h2⟩ := hw
    intro h'
    rw [List.append_eq_nil_iff] at h'
    rcases h with h | h
    · exact iha h h1 h'.1
    · exact ihb h h2 h'.2
  | star _ => simp [RE.posLen] at h
  | compl a _ =>
    rintro rfl
    exact hw ((null_correct a).mp h)
  | xor _ _ => simp [RE.posLen] at h
  | loop a lo hi iha =>
    obtain ⟨k, hlo, hhi, hk⟩ := hw
    rintro rfl
    have hbound : ∀ n, hi = some n → lo ≤ n := fun n hn => Nat.le_trans hlo (hhi n hn)
    have hall : hi.all (fun n => decide (lo ≤ n)) = true := by
      cases hi with
      | none => rfl
      | some n => simpa using hbound n rfl
    simp only [RE.posLen, hall, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases (powL_nil_iff _ _).mp hk with rfl | hnil
    · exact h.1 (Nat.le_zero.mp hlo)
    · exact iha h.2 hnil rfl

/-! ## Character classes -/

/-- Applies `f` when both options are present. -/
def optMap2 {β : Type} (f : β → β → β) : Option β → Option β → Option β
  | some x, some y => some (f x y)
  | _, _ => none

theorem optMap2_eq_some {β : Type} {f : β → β → β} {a b : Option β} {p : β}
    (h : optMap2 f a b = some p) : ∃ x y, a = some x ∧ b = some y ∧ p = f x y := by
  cases a <;> cases b <;> simp only [optMap2, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- `regex_to_range_predicate`: the class that `r` denotes, if `r` is built
from classes and `bot` with union, intersection, and difference `a ∩ ~c`.
A complement is not a class, as it also has the empty word and longer
words. -/
def RE.rangeOf? : RE α → Option α
  | .bot => some EBA.bot
  | .pred p => some p
  | .union a b => optMap2 EBA.sup a.rangeOf? b.rangeOf?
  | .inter a (.compl c) => optMap2 (fun pa pc => EBA.inf pa (EBA.compl pc)) a.rangeOf? c.rangeOf?
  | .inter (.compl c) b => optMap2 (fun pb pc => EBA.inf pb (EBA.compl pc)) b.rangeOf? c.rangeOf?
  | .inter a b => optMap2 EBA.inf a.rangeOf? b.rangeOf?
  | _ => none

theorem L_pred_inf {p q : α} {w : List σ} :
    L (.pred (EBA.inf p q) : RE α) w ↔ L (.pred p : RE α) w ∧ L (.pred q : RE α) w := by
  simp only [L, EBA.models_inf, Bool.and_eq_true]
  constructor
  · rintro ⟨c, rfl, h1, h2⟩
    exact ⟨⟨c, rfl, h1⟩, ⟨c, rfl, h2⟩⟩
  · rintro ⟨⟨c, rfl, h1⟩, ⟨d, hd, h2⟩⟩
    obtain rfl : c = d := by simpa using hd
    exact ⟨c, rfl, h1, h2⟩

theorem L_pred_sup {p q : α} {w : List σ} :
    L (.pred (EBA.sup p q) : RE α) w ↔ L (.pred p : RE α) w ∨ L (.pred q : RE α) w := by
  simp only [L, EBA.models_sup, Bool.or_eq_true]
  constructor
  · rintro ⟨c, rfl, h | h⟩
    · exact .inl ⟨c, rfl, h⟩
    · exact .inr ⟨c, rfl, h⟩
  · rintro (⟨c, rfl, h⟩ | ⟨c, rfl, h⟩)
    · exact ⟨c, rfl, .inl h⟩
    · exact ⟨c, rfl, .inr h⟩

theorem L_pred_diff {p q : α} {w : List σ} :
    L (.pred (EBA.inf p (EBA.compl q)) : RE α) w ↔ L (.pred p : RE α) w ∧ ¬ L (.pred q : RE α) w := by
  rw [L_pred_inf]
  simp only [L, EBA.models_compl, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨hp, ⟨c, rfl, hc⟩⟩
    refine ⟨hp, ?_⟩
    rintro ⟨d, hd, hd'⟩
    obtain rfl : c = d := by simpa using hd
    rw [hc] at hd'; cases hd'
  · rintro ⟨⟨c, rfl, hc⟩, hn⟩
    refine ⟨⟨c, rfl, hc⟩, c, rfl, ?_⟩
    cases h : EBA.models q c
    · rfl
    · exact absurd ⟨c, rfl, h⟩ hn

/-- The class found by `RE.rangeOf?` denotes the language of `r`. -/
theorem RE.rangeOf?_sound {r : RE α} :
    ∀ {p : α}, r.rangeOf? = some p → ∀ w : List σ, L r w ↔ L (.pred p : RE α) w := by
  induction r using RE.rangeOf?.induct with
  | case1 =>
    intro p h w
    simp only [RE.rangeOf?, Option.some.injEq] at h
    subst h
    simp [L, EBA.models_bot]
  | case2 q =>
    intro p h w
    simp only [RE.rangeOf?, Option.some.injEq] at h
    subst h; rfl
  | case3 a b iha ihb =>
    intro p h w
    obtain ⟨pa, pb, ha, hb, rfl⟩ := optMap2_eq_some h
    rw [L_pred_sup, ← iha ha, ← ihb hb]; rfl
  | case4 a c iha ihc =>
    intro p h w
    obtain ⟨pa, pc, ha, hc, rfl⟩ := optMap2_eq_some h
    rw [L_pred_diff, ← iha ha, ← ihc hc]; rfl
  | case5 c b hb ihb ihc =>
    intro p h w
    rw [RE.rangeOf?] at h
    · obtain ⟨pb, pc, hb', hc, rfl⟩ := optMap2_eq_some h
      rw [L_pred_diff, ← ihb hb', ← ihc hc]
      exact And.comm
    · exact hb
  | case6 a b hb ha iha ihb =>
    intro p h w
    rw [RE.rangeOf?] at h
    · obtain ⟨pa, pb, ha', hb', rfl⟩ := optMap2_eq_some h
      rw [L_pred_inf, ← iha ha', ← ihb hb']; rfl
    all_goals first | exact hb | exact ha
  | case7 t h1 h2 h3 h4 h5 h6 =>
    intro p h w
    rw [RE.rangeOf?] at h
    · cases h
    all_goals assumption

/-- `range_predicate_to_regex`, keeping the class in one node. -/
def ofPred [DecidableEq α] (p : α) : RE α := if p = EBA.bot then .bot else .pred p

theorem L_ofPred [DecidableEq α] (p : α) (w : List σ) :
    L (ofPred p : RE α) w ↔ L (.pred p : RE α) w := by
  unfold ofPred
  split
  · subst p
    simp [L, EBA.models_bot]
  · rfl

/-- `try_collapse_re_union`. -/
def tryCollapseU [DecidableEq α] (a b : RE α) : Option (RE α) :=
  (optMap2 EBA.sup a.rangeOf? b.rangeOf?).map ofPred

/-- `try_collapse_re_inter`. -/
def tryCollapseI [DecidableEq α] (a b : RE α) : Option (RE α) :=
  (optMap2 EBA.inf a.rangeOf? b.rangeOf?).map ofPred

theorem tryCollapseU_sound [DecidableEq α] {a b r : RE α} (h : tryCollapseU a b = some r)
    (w : List σ) : L r w ↔ L (.union a b) w := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨pa, pb, ha, hb, rfl⟩ := optMap2_eq_some hp
  rw [L_ofPred, L_pred_sup, ← RE.rangeOf?_sound ha, ← RE.rangeOf?_sound hb]; rfl

theorem tryCollapseI_sound [DecidableEq α] {a b r : RE α} (h : tryCollapseI a b = some r)
    (w : List σ) : L r w ↔ L (.inter a b) w := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨pa, pb, ha, hb, rfl⟩ := optMap2_eq_some hp
  rw [L_ofPred, L_pred_inf, ← RE.rangeOf?_sound ha, ← RE.rangeOf?_sound hb]; rfl

/-! ## Merging -/

/-- The connective that `merge_regex_sets` merges with: `∨` for unions and
`∧` for intersections. Z3 calls its absorbing element `unit`; it is the
result for a pair of complements, `Σ*` or `∅`. -/
structure ACIOp where
  op : Prop → Prop → Prop
  unit : Prop
  comm : ∀ P Q, op P Q = op Q P
  assoc : ∀ P Q R, op (op P Q) R = op P (op Q R)
  idem : ∀ P, op P P = P
  unit_left : ∀ P, op unit P = unit
  compl : ∀ P, op P (¬ P) = unit

/-- Union. -/
def ACIOp.or : ACIOp where
  op := Or
  unit := True
  comm _ _ := propext or_comm
  assoc _ _ _ := propext or_assoc
  idem := or_self
  unit_left := true_or
  compl P := eq_true (Classical.em P)

/-- Intersection. -/
def ACIOp.and : ACIOp where
  op := And
  unit := False
  comm _ _ := propext and_comm
  assoc _ _ _ := propext and_assoc
  idem := and_self
  unit_left := false_and
  compl _ := eq_false and_not_self

namespace ACIOp
variable (S : ACIOp)

theorem lcomm (P Q R : Prop) : S.op P (S.op Q R) = S.op Q (S.op P R) := by
  rw [← S.assoc, S.comm P Q, S.assoc]

theorem unit_right (P : Prop) : S.op P S.unit = S.unit := by
  rw [S.comm, S.unit_left]

theorem compl' (P : Prop) : S.op (¬ P) P = S.unit := by
  rw [S.comm, S.compl]

theorem absorbR (A Y : Prop) : S.op A (S.op (¬ A) Y) = S.unit := by
  rw [← S.assoc, S.compl, S.unit_left]

theorem absorbR' (A Y : Prop) : S.op (¬ A) (S.op A Y) = S.unit := by
  rw [← S.assoc, S.compl', S.unit_left]

theorem absorbL (A X : Prop) : S.op (S.op A X) (¬ A) = S.unit := by
  rw [S.comm (S.op A X), S.absorbR']

theorem absorbL' (A X : Prop) : S.op (S.op (¬ A) X) A = S.unit := by
  rw [S.comm (S.op (¬ A) X), S.absorbR]

theorem absorb4 (A X Y : Prop) : S.op (S.op A X) (S.op (¬ A) Y) = S.unit := by
  rw [← S.assoc, S.absorbL, S.unit_left]

theorem absorb4' (A X Y : Prop) : S.op (S.op (¬ A) X) (S.op A Y) = S.unit := by
  rw [← S.assoc, S.absorbL', S.unit_left]

theorem dup (A X Y : Prop) : S.op (S.op A X) (S.op A Y) = S.op A (S.op X Y) := by
  rw [S.assoc, S.lcomm X A Y, ← S.assoc A A, S.idem]

theorem dup_left (A X : Prop) : S.op A (S.op A X) = S.op A X := by
  rw [← S.assoc, S.idem]

end ACIOp

theorem L_compl_eq (r : RE α) (w : List σ) : L (.compl r) w = ¬ L r w := rfl

/-- The regex that `merge_regex_sets` orders `r` by: the argument of a
complement, else `r` itself. -/
def RE.stripCompl : RE α → RE α
  | .compl r => r
  | r => r

/-- `composeresult` of `merge_regex_sets`: composes the prefix onto the
suffix `s`, the most recent element first. -/
def composeResult (compose : RE α → RE α → RE α) : List (RE α) → RE α → RE α
  | [], s => s
  | p :: pre, s => composeResult compose pre (compose p s)

/-- The meaning of a prefix, composed onto a suffix that means `P`. -/
def semPre (S : ACIOp) (w : List σ) : List (RE α) → Prop → Prop
  | [], P => P
  | p :: pre, P => semPre S w pre (S.op (L p w) P)

theorem L_composeResult (S : ACIOp) {compose : RE α → RE α → RE α}
    (hcomp : ∀ x y (w : List σ), L (compose x y) w = S.op (L x w) (L y w))
    (pre : List (RE α)) (s : RE α) (w : List σ) :
    L (composeResult compose pre s) w = semPre S w pre (L s w) := by
  induction pre generalizing s with
  | nil => rfl
  | cons p pre ih => rw [composeResult, ih, hcomp]; rfl

theorem semPre_unit (S : ACIOp) (w : List σ) (pre : List (RE α)) : semPre S w pre S.unit = S.unit := by
  induction pre with
  | nil => rfl
  | cons p pre ih => rw [semPre, S.unit_right, ih]

theorem areComplements_op [DecidableEq α] (S : ACIOp) {a b : RE α} (h : RE.areComplements a b = true)
    (w : List σ) : S.op (L a w) (L b w) = S.unit := by
  rcases RE.areComplements_true_iff.mp h with rfl | rfl
  · exact S.compl' _
  · exact S.compl _

section Merge
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `compare` of `merge_regex_sets`: `.eq` on equal regexes, else the order
of their `RE.stripCompl`. Z3 compares expression ids. -/
def cmpRE (x y : RE α) : Ordering :=
  if x = y then .eq
  else if TotalOrder.le x.stripCompl y.stripCompl then .lt
  else .gt

theorem cmpRE_eq {x y : RE α} (h : cmpRE x y = .eq) : x = y := by
  unfold cmpRE at h
  split at h
  · assumption
  · split at h <;> cases h

/-- The loop of `merge_regex_sets`, with fuel. `pre` is the prefix, the
most recent element first. Where only `br` decomposes, Z3 swaps `ar` and
`br`; the `none, some` case is the next iteration with the roles
exchanged. -/
def mergeAux (test : RE α → Option (RE α × RE α)) (compose : RE α → RE α → RE α)
    (unit : RE α) : Nat → List (RE α) → RE α → RE α → RE α
  | 0, pre, ar, br => composeResult compose pre (compose ar br)
  | n + 1, pre, ar, br =>
    if ar = br then composeResult compose pre ar
    else if RE.areComplements ar br then unit
    else match test ar, test br with
      | some (a, ar1), some (b, br1) =>
        if RE.areComplements a b then unit
        else match cmpRE a b with
          | .eq => mergeAux test compose unit n (a :: pre) ar1 br1
          | .lt => mergeAux test compose unit n (a :: pre) ar1 br
          | .gt => mergeAux test compose unit n (b :: pre) ar br1
      | some (a, ar1), none =>
        if RE.areComplements a br then unit
        else match cmpRE a br with
          | .eq => composeResult compose pre ar
          | .lt => mergeAux test compose unit n (a :: pre) ar1 br
          | .gt => composeResult compose (br :: pre) ar
      | none, some (b, br1) =>
        if RE.areComplements b ar then unit
        else match cmpRE b ar with
          | .eq => composeResult compose pre br
          | .lt => mergeAux test compose unit n (b :: pre) br1 ar
          | .gt => composeResult compose (ar :: pre) br
      | none, none =>
        if cmpRE ar br = .lt then composeResult compose (ar :: pre) br
        else composeResult compose (br :: pre) ar

/-- If `test` decomposes, and `compose` and `unit` build, along `S`, the
merge denotes `S.op` of its arguments, under the prefix. -/
theorem mergeAux_L (S : ACIOp) {test : RE α → Option (RE α × RE α)}
    {compose : RE α → RE α → RE α} {unit : RE α}
    (htest : ∀ r x y, test r = some (x, y) → ∀ w : List σ, L r w = S.op (L x w) (L y w))
    (hcomp : ∀ x y (w : List σ), L (compose x y) w = S.op (L x w) (L y w))
    (hunit : ∀ w : List σ, L unit w = S.unit) (w : List σ) :
    ∀ n pre ar br,
      L (mergeAux test compose unit n pre ar br) w = semPre S w pre (S.op (L ar w) (L br w)) := by
  intro n
  induction n with
  | zero => intro pre ar br; rw [mergeAux, L_composeResult S hcomp, hcomp]
  | succ n ih =>
    intro pre ar br
    rw [mergeAux]
    split
    · subst ar; rw [L_composeResult S hcomp, S.idem]
    split
    · rename_i hc; rw [hunit, areComplements_op S hc, semPre_unit]
    split
    · rename_i a ar1 b br1 ha hb
      rw [htest _ _ _ ha w, htest _ _ _ hb w]
      split
      · rename_i hc
        rw [hunit]
        rcases RE.areComplements_true_iff.mp hc with rfl | rfl
        · rw [L_compl_eq, S.absorb4', semPre_unit]
        · rw [L_compl_eq, S.absorb4, semPre_unit]
      split
      · rename_i he; obtain rfl := cmpRE_eq he; rw [ih, semPre, S.dup]
      · rw [ih, semPre, htest _ _ _ hb w, S.assoc]
      · rw [ih, semPre, htest _ _ _ ha w, S.lcomm]
    · rename_i a ar1 ha hb
      rw [htest _ _ _ ha w]
      split
      · rename_i hc
        rw [hunit]
        rcases RE.areComplements_true_iff.mp hc with rfl | rfl
        · rw [L_compl_eq, S.absorbL', semPre_unit]
        · rw [L_compl_eq, S.absorbL, semPre_unit]
      split
      · rename_i he; obtain rfl := cmpRE_eq he
        rw [L_composeResult S hcomp, htest _ _ _ ha w, S.comm (S.op _ _), S.dup_left]
      · rw [ih, semPre, S.assoc]
      · rw [L_composeResult S hcomp, semPre, htest _ _ _ ha w, S.comm]
    · rename_i b br1 ha hb
      rw [htest _ _ _ hb w]
      split
      · rename_i hc
        rw [hunit]
        rcases RE.areComplements_true_iff.mp hc with rfl | rfl
        · rw [L_compl_eq, S.absorbR, semPre_unit]
        · rw [L_compl_eq, S.absorbR', semPre_unit]
      split
      · rename_i he; obtain rfl := cmpRE_eq he
        rw [L_composeResult S hcomp, htest _ _ _ hb w, S.dup_left]
      · rw [ih, semPre, ← S.assoc, S.comm _ (L ar w)]
      · rw [L_composeResult S hcomp, semPre, htest _ _ _ hb w]
    · split
      · rw [L_composeResult S hcomp, semPre]
      · rw [L_composeResult S hcomp, semPre, S.comm]

end Merge

theorem asUnion_test {r x y : RE α} (h : r.asUnion = some (x, y)) (w : List σ) :
    L r w = ACIOp.or.op (L x w) (L y w) := by
  obtain rfl := RE.asUnion_eq_some_iff.mp h; rfl

theorem asInter_test {r x y : RE α} (h : r.asInter = some (x, y)) (w : List σ) :
    L r w = ACIOp.and.op (L x w) (L y w) := by
  obtain rfl := RE.asInter_eq_some_iff.mp h; rfl

section Compose
variable [DecidableEq α]

/-- The `compose` of `mk_regex_union_normalize`. -/
def unionCompose (x y : RE α) : RE α :=
  if isSubset x y then y else if isSubset y x then x else .union x y

/-- The `compose` of `mk_regex_inter_normalize`. -/
def interCompose (x y : RE α) : RE α :=
  if isSubset x y then x else if isSubset y x then y else .inter x y

theorem L_unionCompose (x y : RE α) (w : List σ) :
    L (unionCompose x y) w = (L x w ∨ L y w) := by
  unfold unionCompose
  split
  · rename_i h
    exact propext ⟨Or.inr, fun h' => h'.elim (isSubset_sound h w) id⟩
  split
  · rename_i h
    exact propext ⟨Or.inl, fun h' => h'.elim id (isSubset_sound h w)⟩
  · rfl

theorem L_interCompose (x y : RE α) (w : List σ) :
    L (interCompose x y) w = (L x w ∧ L y w) := by
  unfold interCompose
  split
  · rename_i h
    exact propext ⟨fun hx => ⟨hx, isSubset_sound h w hx⟩, And.left⟩
  split
  · rename_i h
    exact propext ⟨fun hy => ⟨isSubset_sound h w hy, hy⟩, And.right⟩
  · rfl

theorem L_of_isFullSeq {r : RE α} (h : r.isFullSeq = true) (w : List σ) : L r w := by
  rw [RE.isFullSeq_true_iff.mp h]; exact L_fullSeq w

theorem L_of_dotPlus_posLen {d r : RE α} (hd : d.isDotPlus = true) (hr : r.posLen = true)
    {w : List σ} (h : L r w) : L d w :=
  (RE.isDotPlus_lang hd w).mpr (RE.posLen_sound hr h)

end Compose

section Normalize
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `merge_regex_sets(r1, r2, unit, test, compose)`. Each iteration
removes a node, so the fuel `r1.size + r2.size` does not run out;
`mergeRE_L` does not depend on that. -/
def mergeRE (test : RE α → Option (RE α × RE α)) (compose : RE α → RE α → RE α)
    (unit r1 r2 : RE α) : RE α :=
  mergeAux test compose unit (r1.size + r2.size) [] r1 r2

theorem mergeRE_L (S : ACIOp) {test : RE α → Option (RE α × RE α)}
    {compose : RE α → RE α → RE α} {unit : RE α}
    (htest : ∀ r x y, test r = some (x, y) → ∀ w : List σ, L r w = S.op (L x w) (L y w))
    (hcomp : ∀ x y (w : List σ), L (compose x y) w = S.op (L x w) (L y w))
    (hunit : ∀ w : List σ, L unit w = S.unit) (r1 r2 : RE α) (w : List σ) :
    L (mergeRE test compose unit r1 r2) w = S.op (L r1 w) (L r2 w) :=
  mergeAux_L S htest hcomp hunit w _ [] r1 r2

/-- `mk_regex_union_normalize`, without the rules that cannot fire. -/
def unionNorm (r1 r2 : RE α) : RE α :=
  if r1 = r2 ∨ r2.isEmpty ∨ r1.isFullSeq then r1
  else if r1.isEmpty ∨ r2.isFullSeq then r2
  else if r1.isDotPlus ∧ r2.posLen then r1
  else if r2.isDotPlus ∧ r1.posLen then r2
  else mergeRE RE.asUnion unionCompose RE.fullSeq r1 r2

theorem unionNorm_correct (r1 r2 : RE α) (w : List σ) :
    L (unionNorm r1 r2) w ↔ L (.union r1 r2) w := by
  unfold unionNorm
  split
  · rename_i h
    rcases h with rfl | h | h
    · exact ⟨Or.inl, fun h' => h'.elim id id⟩
    · rw [RE.isEmpty_true_iff.mp h]; exact ⟨Or.inl, fun h' => h'.elim id False.elim⟩
    · exact ⟨Or.inl, fun _ => L_of_isFullSeq h w⟩
  split
  · rename_i h
    rcases h with h | h
    · rw [RE.isEmpty_true_iff.mp h]; exact ⟨Or.inr, fun h' => h'.elim False.elim id⟩
    · exact ⟨Or.inr, fun _ => L_of_isFullSeq h w⟩
  split
  · rename_i h
    exact ⟨Or.inl, fun h' => h'.elim id (L_of_dotPlus_posLen h.1 h.2)⟩
  split
  · rename_i h
    exact ⟨Or.inr, fun h' => h'.elim (L_of_dotPlus_posLen h.1 h.2) id⟩
  · rw [mergeRE_L ACIOp.or (test := RE.asUnion) (compose := unionCompose) (unit := RE.fullSeq)
      (fun _ _ _ h => asUnion_test h) L_unionCompose (fun w => eq_true (L_fullSeq w))]
    exact Iff.rfl

/-- `mk_regex_inter_normalize` after its swap, without the rules that
cannot fire. -/
def interCore (r1 r2 : RE α) : RE α :=
  if r1 = r2 ∨ r1.isEmpty ∨ r2.isFullSeq then r1
  else if r2.isEmpty ∨ r1.isFullSeq then r2
  else if r1.isEpsilon then (if null r2 then r1 else .bot)
  else if r1.isDotPlus ∧ r2.posLen then r2
  else if r2.isDotPlus ∧ r1.posLen then r1
  else mergeRE RE.asInter interCompose .bot r1 r2

/-- `mk_regex_inter_normalize`, which first moves an `ε` to the left. -/
def interNorm (r1 r2 : RE α) : RE α :=
  if r2.isEpsilon then interCore r2 r1 else interCore r1 r2

theorem interCore_correct (r1 r2 : RE α) (w : List σ) :
    L (interCore r1 r2) w ↔ L (.inter r1 r2) w := by
  unfold interCore
  split
  · rename_i h
    rcases h with rfl | h | h
    · exact ⟨fun h' => ⟨h', h'⟩, And.left⟩
    · rw [RE.isEmpty_true_iff.mp h]; exact ⟨False.elim, And.left⟩
    · exact ⟨fun h' => ⟨h', L_of_isFullSeq h w⟩, And.left⟩
  split
  · rename_i h
    rcases h with h | h
    · rw [RE.isEmpty_true_iff.mp h]; exact ⟨False.elim, And.right⟩
    · exact ⟨fun h' => ⟨L_of_isFullSeq h w, h'⟩, And.right⟩
  split
  · rename_i h
    obtain rfl := RE.isEpsilon_true_iff.mp h
    split
    · rename_i hn
      refine ⟨fun h' => ⟨h', ?_⟩, And.left⟩
      rw [show w = [] from h']; exact (null_correct r2).mp hn
    · rename_i hn
      refine ⟨False.elim, fun ⟨h1, h2⟩ => hn ?_⟩
      rw [show w = [] from h1] at h2; exact (null_correct r2).mpr h2
  split
  · rename_i h
    exact ⟨fun h' => ⟨L_of_dotPlus_posLen h.1 h.2 h', h'⟩, And.right⟩
  split
  · rename_i h
    exact ⟨fun h' => ⟨h', L_of_dotPlus_posLen h.1 h.2 h'⟩, And.left⟩
  · rw [mergeRE_L ACIOp.and (test := RE.asInter) (compose := interCompose) (unit := .bot)
      (fun _ _ _ h => asInter_test h) L_interCompose (fun _ => rfl)]
    exact Iff.rfl

theorem interNorm_correct (r1 r2 : RE α) (w : List σ) :
    L (interNorm r1 r2) w ↔ L (.inter r1 r2) w := by
  unfold interNorm
  split
  · rw [interCore_correct]; exact And.comm
  · exact interCore_correct r1 r2 w

/-- `mk_union_base` tries `try_collapse_re_union`, else `mk_regex_union_normalize`. -/
def unionBase (a b : RE α) : RE α := (tryCollapseU a b).getD (unionNorm a b)

/-- `mk_inter`, i.e. `mk_re_inter`: `try_collapse_re_inter`, else
`mk_regex_inter_normalize`. -/
def interR (a b : RE α) : RE α := (tryCollapseI a b).getD (interNorm a b)

/-- `mk_union_base` builds the union. -/
theorem unionBase_correct (a b : RE α) (w : List σ) : L (unionBase a b) w ↔ L (.union a b) w := by
  unfold unionBase
  cases h : tryCollapseU a b with
  | some r => exact tryCollapseU_sound h w
  | none => exact unionNorm_correct a b w

/-- `mk_inter` builds the intersection. -/
theorem interR_correct (a b : RE α) (w : List σ) : L (interR a b) w ↔ L (.inter a b) w := by
  unfold interR
  cases h : tryCollapseI a b with
  | some r => exact tryCollapseI_sound h w
  | none => exact interNorm_correct a b w

/-- `mk_complement`: `mk_re_complement`, else the raw complement. The
complement of `ε` is `mk_plus(re.allchar)`, which stays `re.+ re.allchar`,
i.e. `RE.dotPlus`. -/
def complR : RE α → RE α
  | .inter e1 e2 => unionBase (complR e1) (complR e2)
  | .union e1 e2 => interR (complR e1) (complR e2)
  | .bot => RE.fullSeq
  | .compl e => e
  | .eps => RE.dotPlus
  | .star r => if (RE.star r).isFullSeq then .bot else .compl (.star r)
  | .pred p => .compl (.pred p)
  | .concat a b => .compl (.concat a b)
  | .xor a b => .compl (.xor a b)
  | .loop a lo hi => .compl (.loop a lo hi)

/-- `mk_complement` builds the complement. -/
theorem complR_correct (r : RE α) (w : List σ) : L (complR r) w ↔ ¬ L r w := by
  induction r generalizing w with
  | inter e1 e2 ih1 ih2 =>
    rw [complR, unionBase_correct]
    show (L (complR e1) w ∨ L (complR e2) w) ↔ ¬ (L e1 w ∧ L e2 w)
    rw [ih1, ih2]
    exact ⟨fun h ⟨h1, h2⟩ => h.elim (· h1) (· h2),
      fun h => (Classical.em (L e1 w)).elim (fun h1 => .inr fun h2 => h ⟨h1, h2⟩) .inl⟩
  | union e1 e2 ih1 ih2 =>
    rw [complR, interR_correct]
    show (L (complR e1) w ∧ L (complR e2) w) ↔ ¬ (L e1 w ∨ L e2 w)
    rw [ih1, ih2]
    exact not_or.symm
  | bot => rw [complR]; exact ⟨fun _ h => h, fun _ => L_fullSeq w⟩
  | compl e _ => rw [complR]; exact Classical.not_not.symm
  | eps => rw [complR]; exact L_dotPlus w
  | star r _ =>
    rw [complR]
    split
    · rename_i h; exact ⟨False.elim, fun h' => h' (L_of_isFullSeq h w)⟩
    · exact Iff.rfl
  | pred _ => rw [complR]; exact Iff.rfl
  | concat _ _ _ _ => rw [complR]; exact Iff.rfl
  | xor _ _ _ _ => rw [complR]; exact Iff.rfl
  | loop _ _ _ _ => rw [complR]; exact Iff.rfl

end Normalize

/-! ## Concatenation laws -/

theorem L_concat_assoc (a b c : RE α) (w : List σ) :
    L (.concat (.concat a b) c) w ↔ L (.concat a (.concat b c)) w := by
  constructor
  · rintro ⟨_, w3, rfl, ⟨w1, w2, rfl, h1, h2⟩, h3⟩
    exact ⟨w1, w2 ++ w3, List.append_assoc .., h1, w2, w3, rfl, h2, h3⟩
  · rintro ⟨w1, _, rfl, h1, ⟨w2, w3, rfl, h2, h3⟩⟩
    exact ⟨w1 ++ w2, w3, (List.append_assoc ..).symm, ⟨w1, w2, rfl, h1, h2⟩, h3⟩

theorem L_concat_congr_right {a b b' : RE α} (h : ∀ w : List σ, L b w ↔ L b' w)
    (w : List σ) : L (.concat a b) w ↔ L (.concat a b') w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact ⟨w1, w2, rfl, h1, (h w2).mp h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact ⟨w1, w2, rfl, h1, (h w2).mpr h2⟩

theorem L_concat_union_right (a u1 u2 : RE α) (w : List σ) :
    L (.concat a (.union u1 u2)) w ↔ L (.union (.concat a u1) (.concat a u2)) w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2 | h2⟩
    · exact Or.inl ⟨w1, w2, rfl, h1, h2⟩
    · exact Or.inr ⟨w1, w2, rfl, h1, h2⟩
  · rintro (⟨w1, w2, rfl, h1, h2⟩ | ⟨w1, w2, rfl, h1, h2⟩)
    · exact ⟨w1, w2, rfl, h1, Or.inl h2⟩
    · exact ⟨w1, w2, rfl, h1, Or.inr h2⟩

theorem L_concat_eps_left (b : RE α) (w : List σ) : L (.concat .eps b) w ↔ L b w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain rfl : w1 = [] := h1
    exact h2
  · intro h; exact ⟨[], w, rfl, rfl, h⟩

theorem L_concat_eps_right (a : RE α) (w : List σ) : L (.concat a .eps) w ↔ L a w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain rfl : w2 = [] := h2
    rw [List.append_nil]; exact h1
  · intro h; exact ⟨w, [], (List.append_nil w).symm, h, rfl⟩

theorem L_concat_bot_left (b : RE α) (w : List σ) : ¬ L (.concat .bot b) w := by
  rintro ⟨_, _, _, h, _⟩; exact h

theorem L_concat_bot_right (a : RE α) (w : List σ) : ¬ L (.concat a .bot) w := by
  rintro ⟨_, _, _, _, h⟩; exact h

theorem L_star_concat_star (r : RE α) (w : List σ) :
    L (.concat (.star r) (.star r)) w ↔ L (.star r) w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩; exact starL_append h1 h2
  · intro h; exact ⟨w, [], (List.append_nil w).symm, h, L_star_nil r⟩

theorem L_star_concat_star_concat (r b : RE α) (w : List σ) :
    L (.concat (.star r) (.concat (.star r) b)) w ↔ L (.concat (.star r) b) w := by
  constructor
  · rintro ⟨w1, _, rfl, h1, ⟨u, v, rfl, hu, hv⟩⟩
    exact ⟨w1 ++ u, v, (List.append_assoc ..).symm, starL_append h1 hu, hv⟩
  · intro h; exact ⟨[], w, rfl, L_star_nil r, h⟩

theorem starL_snoc {P : List σ → Prop} {v : List σ} (hv : starL P v) :
    ∀ {w1 : List σ}, P w1 → ∃ x y, w1 ++ v = x ++ y ∧ starL P x ∧ P y := by
  induction hv with
  | nil => intro w1 h; exact ⟨[], w1, by simp, .nil, h⟩
  | step _ hp _ ih =>
    intro w1 h
    obtain ⟨x, y, he, hx, hy⟩ := ih hp
    exact ⟨w1 ++ x, y, by rw [he, List.append_assoc], starL_append (starL_single h) hx, hy⟩

/-- `r·r* ≡ r*·r`, behind `mk_re_concat`'s `r*·r → r·r*`. -/
theorem L_concat_star_comm (r : RE α) (w : List σ) :
    L (.concat r (.star r)) w ↔ L (.concat (.star r) r) w := by
  constructor
  · rintro ⟨w1, v, rfl, h1, hv⟩
    exact starL_snoc hv h1
  · rintro ⟨x, y, rfl, hx, hy⟩
    have hx' : starL (L r) x := hx
    cases hx' with
    | nil => exact ⟨y, [], by simp, hy, L_star_nil r⟩
    | step _ hp hrest =>
      exact ⟨_, _, List.append_assoc .., hp, starL_append hrest (starL_single hy)⟩

theorem L_fullSeq_concat_of_null {b : RE α} (hb : null b = true) (w : List σ) :
    L (.concat RE.fullSeq b) w ↔ L (RE.fullSeq : RE α) w :=
  ⟨fun _ => L_fullSeq w,
   fun _ => ⟨w, [], (List.append_nil w).symm, L_fullSeq w, (null_correct b).mp hb⟩⟩

theorem L_concat_fullSeq_of_null {a : RE α} (ha : null a = true) (w : List σ) :
    L (.concat a RE.fullSeq) w ↔ L (RE.fullSeq : RE α) w :=
  ⟨fun _ => L_fullSeq w, fun _ => ⟨[], w, rfl, (null_correct a).mp ha, L_fullSeq w⟩⟩

theorem L_concat_fullSeq_of_closed {a : RE α}
    (hc : ∀ {w : List σ}, L a w → ∀ v, L a (w ++ v)) (w : List σ) :
    L (.concat a RE.fullSeq) w ↔ L a w := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, -⟩; exact hc h1 w2
  · intro h; exact ⟨w, [], (List.append_nil w).symm, h, L_fullSeq []⟩

theorem L_fullSeq_concat_of_closed {b : RE α}
    (hc : ∀ {w : List σ}, L b w → ∀ v, L b (v ++ w)) (w : List σ) :
    L (.concat RE.fullSeq b) w ↔ L b w := by
  constructor
  · rintro ⟨w1, w2, rfl, -, h2⟩; exact hc h2 w1
  · intro h; exact ⟨[], w, rfl, L_fullSeq [], h⟩

section AppendHelpers
variable [DecidableEq α]

/-- `ends_with_full_seq` in `mk_re_concat`: the last factor of a
concatenation chain is `Σ*`. `Σ⁺` is a `re.+` node, not a concatenation. -/
def RE.endsWithFs : RE α → Bool
  | .concat r1 r2 => if r1.isFullChar && r2.isFullSeq then false else r2.endsWithFs
  | .star r => (RE.star r).isFullSeq
  | _ => false

theorem RE.endsWithFs_closed {a : RE α} (h : a.endsWithFs = true) :
    ∀ {w : List σ}, L a w → ∀ v, L a (w ++ v) := by
  induction a with
  | concat r1 r2 _ ih2 =>
    rw [RE.endsWithFs] at h
    split at h
    · cases h
    · rintro _ ⟨w1, w2, rfl, h1, h2⟩ v
      exact ⟨w1, w2 ++ v, List.append_assoc .., h1, ih2 h h2 v⟩
  | star r _ =>
    rw [RE.endsWithFs, RE.isFullSeq_true_iff] at h
    rw [h]; intro _ _ v; exact L_fullSeq _
  | _ => simp [RE.endsWithFs] at h

/-- `starts_with_full_seq` in `mk_re_concat`. -/
def RE.startsWithFs (r : RE α) : Bool :=
  r.isFullSeq || r.asConcat.any (·.1.isFullSeq)

theorem RE.startsWithFs_closed {b : RE α} (h : b.startsWithFs = true) :
    ∀ {w : List σ}, L b w → ∀ v, L b (v ++ w) := by
  simp only [RE.startsWithFs, Bool.or_eq_true] at h
  rcases h with h | h
  · intro _ _ v; exact L_of_isFullSeq h _
  · cases hc : b.asConcat with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨r1, r2⟩ := p
      simp only [hc, Option.any_some] at h
      obtain rfl := RE.asConcat_eq_some hc
      rintro _ ⟨w1, w2, rfl, -, h2⟩ v
      exact ⟨v ++ w1, w2, (List.append_assoc ..).symm, L_of_isFullSeq h _, h2⟩

/-- `all_inter_arms_end_with_full_seq` in `mk_re_concat`. -/
def RE.allInterArmsEndFs : RE α → Bool
  | .inter a b => a.allInterArmsEndFs && b.allInterArmsEndFs
  | r => r.endsWithFs

theorem RE.allInterArmsEndFs_closed {a : RE α} (h : a.allInterArmsEndFs = true) :
    ∀ {w : List σ}, L a w → ∀ v, L a (w ++ v) := by
  induction a with
  | inter a b iha ihb =>
    simp only [RE.allInterArmsEndFs, Bool.and_eq_true] at h
    intro _ hw v
    exact ⟨iha h.1 hw.1 v, ihb h.2 hw.2 v⟩
  | _ => exact RE.endsWithFs_closed (by simpa [RE.allInterArmsEndFs] using h)

/-- `mk_re_concat(Σ*, b)` for a non-union `b`, with the raw concatenation as
the `BR_FAILED` fallback. -/
def appendFsLeaf (b : RE α) : RE α :=
  if b.isFullSeq || null b then RE.fullSeq
  else if b.startsWithFs then b
  else if b.isEmpty then b
  else if b.isFullChar then RE.dotPlus
  else .concat RE.fullSeq b

theorem appendFsLeaf_correct (b : RE α) (w : List σ) :
    L (appendFsLeaf b) w ↔ L (.concat RE.fullSeq b) w := by
  unfold appendFsLeaf
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [RE.isFullSeq_true_iff.mp h]
      exact (L_star_concat_star _ w).symm
    · exact (L_fullSeq_concat_of_null h w).symm
  split
  · rename_i h; exact (L_fullSeq_concat_of_closed (RE.startsWithFs_closed h) w).symm
  split
  · rename_i h; rw [RE.isEmpty_true_iff.mp h]; exact ⟨False.elim, L_concat_bot_right _ w⟩
  split
  · rename_i h
    rw [RE.isFullChar_true_iff.mp h]
    exact (L_dotPlus w).trans (RE.isDotPlus_lang (by simp [RE.isDotPlus]) w).symm
  · exact Iff.rfl

end AppendHelpers

section Append
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `mk_re_append(Σ*, b)`. `Σ*` and `null`, `starts_with_full_seq`, empty and
full-char tests all fail on a union, so a union reaches the distribution
rule `Σ*·(u1|u2) → Σ*·u1 | Σ*·u2` right after the `accepts_empty_word` test. -/
def appendFs : RE α → RE α
  | .union u1 u2 =>
    if null (.union u1 u2) then RE.fullSeq
    else if u1.startsWithFs || u2.startsWithFs then unionNorm (appendFs u1) (appendFs u2)
    else appendFsLeaf (.union u1 u2)
  | b => appendFsLeaf b

theorem appendFs_of_not_union {b : RE α} (h : ∀ u1 u2, b ≠ .union u1 u2) :
    appendFs b = appendFsLeaf b := by
  cases b with
  | union u1 u2 => exact absurd rfl (h u1 u2)
  | _ => rfl

theorem appendFs_correct (b : RE α) (w : List σ) :
    L (appendFs b) w ↔ L (.concat RE.fullSeq b) w := by
  induction b generalizing w with
  | union u1 u2 ih1 ih2 =>
    rw [appendFs]
    split
    · rename_i h; exact (L_fullSeq_concat_of_null h w).symm
    split
    · rw [unionNorm_correct, L_concat_union_right]
      show (L (appendFs u1) w ∨ L (appendFs u2) w) ↔
        (L (.concat RE.fullSeq u1) w ∨ L (.concat RE.fullSeq u2) w)
      rw [ih1, ih2]
    · exact appendFsLeaf_correct _ w
  | _ =>
    rw [appendFs_of_not_union]
    · exact appendFsLeaf_correct _ w
    · intro _ _ h; cases h

/-- The rules of `mk_re_concat` that precede `r*·r → r·r*` and the
re-association of a concatenation, as a partial rewrite. When `a` is `Σ*`,
all of them are `appendFs`'s, whose raw fallback is `BR_FAILED`'s result. -/
def appendPre (a b : RE α) : Option (RE α) :=
  if a.isFullSeq then some (appendFs b)
  else if b.isFullSeq && null a then some b
  else if b.isFullSeq && a.endsWithFs then some a
  else if a.asInter.isSome && b.isFullSeq && a.allInterArmsEndFs then some a
  else if a.isEmpty then some a
  else if b.isEmpty then some b
  else if a.isEpsilon then some b
  else if b.isEpsilon then some a
  else if a.isFullChar && b.isFullSeq then some RE.dotPlus
  else match a.asStarZ with
    | none => none
    | some a1 =>
      if b.asStarZ = some a1 then some a
      else match b.asConcat with
        | some (b1, _) => if b1.asStarZ = some a1 then some b else none
        | none => none

theorem appendPre_sound {a b r : RE α} (h : appendPre a b = some r) (w : List σ) :
    L r w ↔ L (.concat a b) w := by
  unfold appendPre at h
  split at h
  · rename_i ha; cases h; rw [RE.isFullSeq_true_iff.mp ha]; exact appendFs_correct b w
  split at h
  · rename_i hb; cases h; simp only [Bool.and_eq_true] at hb
    rw [RE.isFullSeq_true_iff.mp hb.1]; exact (L_concat_fullSeq_of_null hb.2 w).symm
  split at h
  · rename_i hb; cases h; simp only [Bool.and_eq_true] at hb
    rw [RE.isFullSeq_true_iff.mp hb.1]
    exact (L_concat_fullSeq_of_closed (RE.endsWithFs_closed hb.2) w).symm
  split at h
  · rename_i hb; cases h; simp only [Bool.and_eq_true] at hb
    rw [RE.isFullSeq_true_iff.mp hb.1.2]
    exact (L_concat_fullSeq_of_closed (RE.allInterArmsEndFs_closed hb.2) w).symm
  split at h
  · rename_i ha; cases h; rw [RE.isEmpty_true_iff.mp ha]
    exact ⟨False.elim, L_concat_bot_left _ w⟩
  split at h
  · rename_i hb; cases h; rw [RE.isEmpty_true_iff.mp hb]
    exact ⟨False.elim, L_concat_bot_right _ w⟩
  split at h
  · rename_i ha; cases h; rw [RE.isEpsilon_true_iff.mp ha]; exact (L_concat_eps_left b w).symm
  split at h
  · rename_i hb; cases h; rw [RE.isEpsilon_true_iff.mp hb]; exact (L_concat_eps_right a w).symm
  split at h
  · rename_i hab; cases h; simp only [Bool.and_eq_true] at hab
    rw [RE.isFullChar_true_iff.mp hab.1, RE.isFullSeq_true_iff.mp hab.2]; exact Iff.rfl
  split at h
  · cases h
  · rename_i a1 ha1
    obtain rfl := RE.asStarZ_eq_some ha1
    split at h
    · rename_i hb; cases h; obtain rfl := RE.asStarZ_eq_some hb
      exact (L_star_concat_star a1 w).symm
    split at h
    · rename_i b1 b2 hb
      obtain rfl := RE.asConcat_eq_some hb
      split at h
      · rename_i hb1; cases h; obtain rfl := RE.asStarZ_eq_some hb1
        exact (L_star_concat_star_concat a1 b2 w).symm
      · cases h
    · cases h

end Append

/-- A partial rewrite with a fallback is correct if both parts are. -/
theorem L_getD_iff {o : Option (RE α)} {d t : RE α}
    (ho : ∀ r, o = some r → ∀ w : List σ, L r w ↔ L t w)
    (hd : ∀ w : List σ, L d w ↔ L t w) (w : List σ) : L (o.getD d) w ↔ L t w := by
  cases o with
  | none => exact hd w
  | some r => exact ho r rfl w

/-! ## Star -/

theorem L_star_congr {a b : RE α} (h : ∀ w : List σ, L a w ↔ L b w) (w : List σ) :
    L (.star a) w ↔ L (.star b) w :=
  ⟨starL_mono (fun v => (h v).mp), starL_mono (fun v => (h v).mpr)⟩

theorem L_star_bot (w : List σ) : L (.star (.bot : RE α)) w ↔ w = [] := by
  constructor
  · intro h
    have h' : starL (L (.bot : RE α)) w := h
    cases h' with
    | nil => rfl
    | step _ hp _ => exact False.elim hp
  · rintro rfl; exact starL.nil

theorem L_star_eps (w : List σ) : L (.star (.eps : RE α)) w ↔ w = [] := by
  constructor
  · intro h
    have h' : starL (L (.eps : RE α)) w := h
    cases h' with
    | nil => rfl
    | step hw hp _ => exact (hw hp).elim
  · rintro rfl; exact starL.nil

theorem L_star_dotPlus (w : List σ) : L (.star (RE.dotPlus : RE α)) w := by
  by_cases hw : w = []
  · subst hw; exact starL.nil
  · exact starL_single ((L_dotPlus w).mpr hw)

section Star
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `mk_star`: `mk_re_star`'s rules, then the raw star on `BR_FAILED`. The
recursive calls are Z3's `mk_star`. The fuel only makes the
recursion structural: `starRAux_correct` holds for every fuel, and an
exhausted fuel returns the raw star. -/
def starRAux : Nat → RE α → RE α
  | 0, a => .star a
  | n + 1, a =>
    if a.isStar then a
    else if a.isFullChar then RE.fullSeq
    else if a.isEmpty then .eps
    else if a.isEpsilon then .eps
    else if a == RE.dotPlus then RE.fullSeq
    else match a.asUnion with
      | some (b, c) =>
        match b.asStarZ with
        | some b1 => starRAux n (unionBase b1 c)
        | none =>
          match c.asStarZ with
          | some c1 => starRAux n (unionBase b c1)
          | none =>
            if b.isEpsilon then starRAux n c
            else if c.isEpsilon then starRAux n b
            else .star a
      | none =>
        match a.asConcat with
        | some (b, c) =>
          match b.asStarZ, c.asStarZ with
          | some b1, some c1 => starRAux n (unionBase b1 c1)
          | _, _ => if b.isFullSeq then unionBase .eps a else .star a
        | none => .star a

theorem starRAux_correct (n : Nat) (a : RE α) (w : List σ) :
    L (starRAux n a) w ↔ L (.star a) w := by
  induction n generalizing a w with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [starRAux]
    split
    · rename_i h
      obtain ⟨s, rfl⟩ := RE.isStar_true_iff.mp h
      exact starL_idem.symm
    split
    · rename_i h
      obtain rfl := RE.isFullChar_true_iff.mp h
      exact Iff.rfl
    split
    · rename_i h
      obtain rfl := RE.isEmpty_true_iff.mp h
      exact (L_star_bot w).symm
    split
    · rename_i h
      obtain rfl := RE.isEpsilon_true_iff.mp h
      exact (L_star_eps w).symm
    split
    · rename_i h
      obtain rfl := beq_iff_eq.mp h
      exact ⟨fun _ => L_star_dotPlus w, fun _ => L_fullSeq w⟩
    split
    · rename_i b c hu
      obtain rfl := RE.asUnion_eq_some_iff.mp hu
      split
      · rename_i b1 hb
        obtain rfl := RE.asStarZ_eq_some hb
        rw [ih, L_star_congr (unionBase_correct b1 c)]
        exact (starL_union_absorb_left (P := L b1) (Q := L c)).symm
      · split
        · rename_i c1 hc
          obtain rfl := RE.asStarZ_eq_some hc
          rw [ih, L_star_congr (unionBase_correct b c1)]
          exact (starL_union_absorb_right (P := L b) (Q := L c1)).symm
        · split
          · rename_i hb
            obtain rfl := RE.isEpsilon_true_iff.mp hb
            rw [ih]
            exact (starL_insert_eps (P := L c)).symm
          · split
            · rename_i hc
              obtain rfl := RE.isEpsilon_true_iff.mp hc
              rw [ih]
              exact (starL_insert_eps_right (P := L b)).symm
            · exact Iff.rfl
    · split
      · rename_i b c hc
        obtain rfl := RE.asConcat_eq_some hc
        split
        · rename_i b1 c1 hb1 hc1
          obtain rfl := RE.asStarZ_eq_some hb1
          obtain rfl := RE.asStarZ_eq_some hc1
          rw [ih, L_star_congr (unionBase_correct b1 c1)]
          exact (starL_concat_absorb (P := L b1) (Q := L c1)).symm
        · split
          · rename_i hb
            obtain rfl := RE.isFullSeq_true_iff.mp hb
            rw [unionBase_correct]
            exact (starL_fullSeq_concat_absorb (Q := L c)).symm
          · exact Iff.rfl
      · exact Iff.rfl

/-- `mk_star`, with fuel `a.size`. -/
def starR (a : RE α) : RE α := starRAux a.size a

/-- `mk_star` builds the star. -/
theorem starR_correct (a : RE α) (w : List σ) : L (starR a) w ↔ L (.star a) w :=
  starRAux_correct _ a w

end Star

/-! ## Loops -/

/-- `UINT_MAX`. The overflow guards of `mk_re_loop` and `mk_re_concat`
compare against it. Under the guards, `Nat` arithmetic agrees with Z3's
`unsigned` arithmetic. -/
def uintMax : Nat := 4294967295

section Loop
variable [DecidableEq α] [TotalOrder (RE α)]

/-- The first five rules of `mk_re_loop` for `(loop body lo hi)`, as a
partial rewrite: empty bounds, an empty body, `{0,0}`, `{0,}` and `{1,1}`.
`hi = none` is the one-parameter loop `body{lo,}`. The parameters are read
as `unsigned`, so the tests `hi2 < 0` and `lo2 < 0` are false. -/
def loopHead (body : RE α) (lo : Nat) (hi : Option Nat) : Option (RE α) :=
  if hi.any (fun n => decide (n < lo)) then some .bot
  else if body.isEmpty then some (if lo = 0 then .eps else body)
  else if lo = 0 ∧ hi = some 0 then some .eps
  else if lo = 0 ∧ hi = none then some (starR body)
  else if lo = 1 ∧ hi = some 1 then some body
  else none

theorem loopHead_sound {b r : RE α} {lo : Nat} {hi : Option Nat}
    (h : loopHead b lo hi = some r) (w : List σ) : L r w ↔ L (.loop b lo hi) w := by
  unfold loopHead at h
  split at h
  · rename_i hlt
    cases h
    cases hi with
    | none => simp at hlt
    | some n => exact ⟨False.elim, loopL_of_lt (by simpa using hlt)⟩
  split at h
  · rename_i hb
    cases h
    obtain rfl := RE.isEmpty_true_iff.mp hb
    show _ ↔ loopL (L .bot) lo hi w
    rw [loopL_of_empty (P := L (.bot : RE α)) (fun _ h => h)]
    split
    · rename_i h0
      exact ⟨fun hw => ⟨h0, hw⟩, fun h => h.2⟩
    · rename_i h0
      exact ⟨False.elim, fun h => (h0 h.1).elim⟩
  split at h
  · rename_i h00
    cases h
    obtain ⟨rfl, rfl⟩ := h00
    exact loopL_zero_zero.symm
  split at h
  · rename_i h0n
    cases h
    obtain ⟨rfl, rfl⟩ := h0n
    exact (starR_correct b w).trans loopL_zero_none.symm
  split at h
  · rename_i h11
    cases h
    obtain ⟨rfl, rfl⟩ := h11
    exact loopL_one_one.symm
  · cases h

/-- When no rule of `loopHead` applies, the bounds are consistent, and
`lo = 0` only with a finite `hi ≥ 1`. -/
theorem loopHead_eq_none {b : RE α} {lo : Nat} {hi : Option Nat}
    (h : loopHead b lo hi = none) :
    (∀ n, hi = some n → lo ≤ n) ∧ (lo = 0 → ∃ n, hi = some n ∧ 1 ≤ n) := by
  unfold loopHead at h
  split at h
  · cases h
  rename_i hlt
  split at h
  · cases h
  split at h
  · cases h
  rename_i h00
  split at h
  · cases h
  rename_i h0n
  refine ⟨fun n hn => ?_, fun h0 => ?_⟩
  · subst hn
    simpa using hlt
  · subst h0
    cases hi with
    | none => exact absurd ⟨rfl, rfl⟩ h0n
    | some n =>
      refine ⟨n, rfl, ?_⟩
      have : n ≠ 0 := fun hn => h00 ⟨rfl, by rw [hn]⟩
      omega

theorem loopHead_getD {b d : RE α} {lo : Nat} {hi : Option Nat}
    (hd : loopHead b lo hi = none → ∀ w : List σ, L d w ↔ L (.loop b lo hi) w) (w : List σ) :
    L ((loopHead b lo hi).getD d) w ↔ L (.loop b lo hi) w := by
  cases h : loopHead b lo hi with
  | none => exact hd h w
  | some r => exact loopHead_sound h w

/-- `mk_loop`: `mk_re_loop`'s rules, then the raw loop on `BR_FAILED`. After
`loopHead`:

* `(R+){lo,hi} → R{lo,}`. Its `is_plus` matches only `re.+ re.allchar`,
  which is `RE.dotPlus`, as `mk_re_plus` turns every other `re.+ a` into
  `a·a*`. Its other test matches `a·a*`. On `RE`, both are
  `.concat a (.star a)`;
* `(R{l,}){lo,} → R{lo·l,}`;
* `(R{l,l}){n,n} → R{n·l,n·l}`.

The last two have overflow guards. `is_loop` with one `unsigned` matches
only one-parameter loops, and with two only two-parameter loops. The
recursive calls are `mk_loop`'s. -/
def loopR : RE α → Nat → Option Nat → RE α
  | .concat a (.star c), lo, hi => (loopHead (.concat a (.star c)) lo hi).getD
      (if a = c then loopR a lo none else .loop (.concat a (.star c)) lo hi)
  | .loop a l none, lo, hi => (loopHead (.loop a l none) lo hi).getD
      (if hi = none ∧ (l = 0 ∨ lo ≤ uintMax / l) then loopR a (lo * l) none
       else .loop (.loop a l none) lo hi)
  | .loop a l (some u), lo, hi => (loopHead (.loop a l (some u)) lo hi).getD
      (if l = u ∧ hi = some lo ∧ (l = 0 ∨ lo ≤ uintMax / l)
       then loopR a (lo * l) (some (lo * l))
       else .loop (.loop a l (some u)) lo hi)
  | b, lo, hi => (loopHead b lo hi).getD (.loop b lo hi)
termination_by structural b _ _ => b

theorem loopR_eq_getD {b : RE α} {lo : Nat} {hi : Option Nat}
    (hs : ∀ a c, b ≠ .concat a (.star c)) (hl : ∀ a l u, b ≠ .loop a l u) :
    loopR b lo hi = (loopHead b lo hi).getD (.loop b lo hi) := by
  cases b with
  | concat a s =>
    cases s with
    | star c => exact absurd rfl (hs a c)
    | _ => rfl
  | loop a l u => exact absurd rfl (hl a l u)
  | _ => rfl

/-- `mk_loop` builds the loop. -/
theorem loopR_correct (b : RE α) (lo : Nat) (hi : Option Nat) (w : List σ) :
    L (loopR b lo hi) w ↔ L (.loop b lo hi) w := by
  induction b generalizing lo hi w with
  | concat a s iha _ =>
    cases s with
    | star c =>
      rw [loopR]
      refine loopHead_getD (fun hn w => ?_) w
      split
      · rename_i hac
        subst hac
        obtain ⟨hc, h0⟩ := loopHead_eq_none hn
        rw [iha]
        exact ((loopL_congr (L_concat_star_self _) lo hi w).trans
          (loopL_loopL_one_none hc h0 w)).symm
      · exact Iff.rfl
    | _ =>
      rw [loopR_eq_getD (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)]
      exact loopHead_getD (fun _ _ => Iff.rfl) w
  | loop a l u iha =>
    cases u with
    | none =>
      rw [loopR]
      refine loopHead_getD (fun hn w => ?_) w
      split
      · rename_i hg
        obtain ⟨rfl, -⟩ := hg
        obtain ⟨-, h0⟩ := loopHead_eq_none hn
        have hlo : 1 ≤ lo := by
          refine Nat.pos_of_ne_zero fun h => ?_
          obtain ⟨n, hn', -⟩ := h0 h
          cases hn'
        rw [iha]
        exact (loopL_loopL_none hlo w).symm
      · exact Iff.rfl
    | some u =>
      rw [loopR]
      refine loopHead_getD (fun _ w => ?_) w
      split
      · rename_i hg
        obtain ⟨rfl, rfl, -⟩ := hg
        rw [iha]
        exact (loopL_loopL_exact _ _ w).symm
      · exact Iff.rfl
  | _ =>
    rw [loopR_eq_getD (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)]
    exact loopHead_getD (fun _ _ => Iff.rfl) w

/-- `mk_re_power`: `((_ re.^ k) a)` is `mk_loop(a, k, k)`. -/
def powerR (a : RE α) (k : Nat) : RE α := loopR a k (some k)

/-- `mk_re_power` builds the power. -/
theorem powerR_correct (a : RE α) (k : Nat) (w : List σ) :
    L (powerR a k) w ↔ powL (L a) k w :=
  (loopR_correct a k (some k) w).trans loopL_exact

/-- The first two loop merges of `mk_re_concat`: `R{l1,h1}·R{l2,h2} →
R{l1+l2,h1+h2}` for consistent bounds, and `R{l1,}·R{l2,} → R{l1+l2,}`. -/
def loopPair : RE α → RE α → Option (RE α)
  | .loop a1 l1 (some h1), .loop b1 l2 (some h2) =>
    if l1 ≤ h1 ∧ l2 ≤ h2 ∧ a1 = b1 ∧ h1 ≤ uintMax - h2
    then some (loopR a1 (l1 + l2) (some (h1 + h2))) else none
  | .loop a1 l1 none, .loop b1 l2 none =>
    if a1 = b1 ∧ l1 ≤ uintMax - l2 then some (loopR a1 (l1 + l2) none) else none
  | _, _ => none

theorem loopPair_sound {a b r : RE α} (h : loopPair a b = some r) (w : List σ) :
    L r w ↔ L (.concat a b) w := by
  unfold loopPair at h
  split at h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨hl1, hl2, rfl, -⟩ := hg
      rw [loopR_correct]
      exact (loopL_append (some_bound hl1) (some_bound hl2) w).symm
    · cases h
  · split at h
    · rename_i hg
      cases h
      obtain ⟨rfl, -⟩ := hg
      rw [loopR_correct]
      exact (loopL_append none_bound none_bound w).symm
    · cases h
  · cases h

/-- One pass of the loop of `mk_re_concat` over `x·y`. The second pass
swaps the factors. Its rules, in order: `R{l1,}·R{l2,h2} → R{l1+l2,}`,
`R{l1,h1}·R* → R{l1,}`, `R{l1,}·R* → R{l1,}` and `R{l1,h1}·R →
R{l1+1,h1+1}`, each for consistent bounds and without overflow. -/
def loopIter (x y : RE α) : Option (RE α) :=
  match x with
  | .loop a1 l1 none =>
    match y with
    | .loop b1 l2 (some h2) =>
      if l2 ≤ h2 ∧ a1 = b1 ∧ l1 ≤ uintMax - l2 then some (loopR a1 (l1 + l2) none) else none
    | _ => if y.asStarZ = some a1 then some x else none
  | .loop a1 l1 (some h1) =>
    if l1 ≤ h1 ∧ y.asStarZ = some a1 then some (loopR a1 l1 none)
    else if l1 ≤ h1 ∧ h1 < uintMax ∧ a1 = y then some (loopR a1 (l1 + 1) (some (h1 + 1)))
    else none
  | _ => none

/-- Each rule of `loopIter` merges two repetitions of one language: `R*` is
`R{0,}` and `R` is `R{1,1}`. -/
theorem loopIter_spec {x y r : RE α} (h : loopIter x y = some r) :
    ∃ (P : List σ → Prop) (l1 l2 : Nat) (h1 h2 : Option Nat),
      (∀ n, h1 = some n → l1 ≤ n) ∧ (∀ n, h2 = some n → l2 ≤ n) ∧
      (∀ w, L x w ↔ loopL P l1 h1 w) ∧ (∀ w, L y w ↔ loopL P l2 h2 w) ∧
      (∀ w, L r w ↔ loopL P (l1 + l2) (optAdd h1 h2) w) := by
  unfold loopIter at h
  split at h
  · rename_i a1 l1
    split at h
    · rename_i b1 l2 h2
      split at h
      · rename_i hg
        cases h
        obtain ⟨hl2, rfl, -⟩ := hg
        exact ⟨L a1, l1, l2, none, some h2, none_bound, fun _ hn => by cases hn; exact hl2,
          fun _ => Iff.rfl, fun _ => Iff.rfl, fun w => loopR_correct _ _ _ w⟩
      · cases h
    · split at h
      · rename_i hy
        cases h
        obtain rfl := RE.asStarZ_eq_some hy
        exact ⟨L a1, l1, 0, none, none, none_bound, none_bound,
          fun _ => Iff.rfl, fun _ => loopL_zero_none.symm, fun _ => Iff.rfl⟩
      · cases h
  · rename_i a1 l1 h1
    split at h
    · rename_i hg
      cases h
      obtain ⟨hl1, hy⟩ := hg
      obtain rfl := RE.asStarZ_eq_some hy
      exact ⟨L a1, l1, 0, some h1, none, fun _ hn => by cases hn; exact hl1, none_bound,
        fun _ => Iff.rfl, fun _ => loopL_zero_none.symm, fun w => loopR_correct _ _ _ w⟩
    split at h
    · rename_i hg
      cases h
      obtain ⟨hl1, -, rfl⟩ := hg
      exact ⟨L a1, l1, 1, some h1, some 1, fun _ hn => by cases hn; exact hl1,
        fun _ hn => by cases hn; exact Nat.le_refl 1,
        fun _ => Iff.rfl, fun _ => loopL_one_one.symm, fun w => loopR_correct _ _ _ w⟩
    · cases h
  · cases h

/-- The loop merges of `mk_re_concat`, which follow `r*·r → r·r*`: the two
of `loopPair`, then a pass of `loopIter` over `a·b` and one over `b·a`. -/
def loopMerge (a b : RE α) : Option (RE α) :=
  (loopPair a b).or ((loopIter a b).or (loopIter b a))

theorem loopMerge_sound {a b r : RE α} (h : loopMerge a b = some r) (w : List σ) :
    L r w ↔ L (.concat a b) w := by
  unfold loopMerge at h
  cases hp : loopPair a b with
  | some r' =>
    rw [hp, Option.some_or] at h
    cases h
    exact loopPair_sound hp w
  | none =>
    rw [hp, Option.none_or] at h
    cases hi : loopIter a b with
    | some r' =>
      rw [hi, Option.some_or] at h
      cases h
      obtain ⟨P, l1, l2, h1, h2, hc1, hc2, hx, hy, hr⟩ := loopIter_spec hi
      exact (hr w).trans ((loopL_append hc1 hc2 w).symm.trans (concatL_congr hx hy w).symm)
    | none =>
      rw [hi, Option.none_or] at h
      obtain ⟨P, l1, l2, h1, h2, hc1, hc2, hx, hy, hr⟩ := loopIter_spec h
      exact (hr w).trans
        ((loopL_append_swap hc1 hc2 w).symm.trans (concatL_congr hy hx w).symm)

end Loop

/-! ## Unions of repetitions -/

/-- The body of a loop or a star. -/
def RE.repBody? : RE α → Option (RE α)
  | .loop r _ _ | .star r => some r
  | _ => none

section RepOf
variable [DecidableEq α]

/-- `x` as a repetition `body{lo,hi}`: a loop of `body`, `body* = body{0,}`,
`ε = body{0,0}` or `body = body{1,1}`. -/
def RE.repOf? (body : RE α) : RE α → Option (Nat × Option Nat)
  | .loop r lo hi => if r = body then some (lo, hi) else none
  | .star r => if r = body then some (0, none) else none
  | .eps => some (0, some 0)
  | x => if x = body then some (1, some 1) else none

theorem RE.repOf?_sound {body x : RE α} {lo : Nat} {hi : Option Nat}
    (h : body.repOf? x = some (lo, hi)) (w : List σ) : L x w ↔ loopL (L body) lo hi w := by
  unfold RE.repOf? at h
  split at h
  · split at h
    · rename_i he
      cases h
      subst he
      exact Iff.rfl
    · cases h
  · split at h
    · rename_i he
      cases h
      subst he
      exact loopL_zero_none.symm
    · cases h
  · cases h
    exact loopL_zero_zero.symm
  · split at h
    · rename_i he
      cases h
      subst he
      exact loopL_one_one.symm
    · cases h

end RepOf

section Union
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `x ∪ y → r{min a c, max ha hc}` for repetitions `x = r{a,ha}` and
`y = r{c,hc}` (see `RE.repOf?`) whose intervals touch or overlap. `mk_loop`
builds the result. -/
def loopUnionWith (r x y : RE α) : Option (RE α) :=
  match r.repOf? x, r.repOf? y with
  | some (a, ha), some (c, hc) =>
    if ha.all (fun n => decide (c ≤ n + 1)) = true ∧ hc.all (fun n => decide (a ≤ n + 1)) = true
    then some (loopR r (min a c) (optMax ha hc)) else none
  | _, _ => none

theorem loopUnionWith_sound {r x y z : RE α} (h : loopUnionWith r x y = some z) (w : List σ) :
    L z w ↔ L (.union x y) w := by
  unfold loopUnionWith at h
  rcases hx : r.repOf? x with _ | ⟨a, ha⟩ <;> rcases hy : r.repOf? y with _ | ⟨c, hc⟩ <;>
    simp only [hx, hy, reduceCtorEq] at h
  split at h
  · rename_i hg
    cases h
    obtain ⟨g1, g2⟩ := hg
    rw [loopR_correct]
    exact (loopL_union (fun n hn => of_decide_eq_true ((Option.all_eq_true _ _).mp g1 n hn))
      (fun n hn => of_decide_eq_true ((Option.all_eq_true _ _).mp g2 n hn)) w).symm.trans
      (or_congr (RE.repOf?_sound hx w).symm (RE.repOf?_sound hy w).symm)
  · cases h

/-- Merges a union of two repetitions of the body of a loop or star `x` or `y`
(see `loopUnionWith`). -/
def loopUnion (x y : RE α) : Option (RE α) :=
  match x.repBody?, y.repBody? with
  | some r, _ => loopUnionWith r x y
  | none, some r => loopUnionWith r x y
  | none, none => none

theorem loopUnion_sound {x y z : RE α} (h : loopUnion x y = some z) (w : List σ) :
    L z w ↔ L (.union x y) w := by
  unfold loopUnion at h
  split at h
  · exact loopUnionWith_sound h w
  · exact loopUnionWith_sound h w
  · cases h

/-- `mk_union` calls `mk_re_union`, which merges adjacent or overlapping
repetitions before the usual union normalization. -/
def unionR (a b : RE α) : RE α := (loopUnion a b).getD (unionBase a b)

theorem unionR_correct (a b : RE α) (w : List σ) : L (unionR a b) w ↔ L (.union a b) w := by
  unfold unionR
  cases h : loopUnion a b with
  | some r => exact loopUnion_sound h w
  | none => exact unionBase_correct a b w

end Union

section Append
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `mk_re_append`: `mk_re_concat`'s rules, then the raw concatenation on
`BR_FAILED`. After `appendPre`, `r*·r → r·r*` and `(a1·a2)·b → a1·(a2·b)`
recurse into `mk_re_append`, and the loop merges `loopMerge` come between
them. `re.all` is not a star and `Σ⁺` is not a concatenation, so neither
recursive rule applies to them. -/
def appendR : RE α → RE α → RE α
  | .star a1, b => (appendPre (.star a1) b).getD
      (if !a1.isFullChar && a1 == b then appendR a1 (.star a1)
       else (loopMerge (.star a1) b).getD (.concat (.star a1) b))
  | .concat a1 a2, b => (appendPre (.concat a1 a2) b).getD
      ((loopMerge (.concat a1 a2) b).getD
        (if a1.isFullChar && a2.isFullSeq then .concat (.concat a1 a2) b
         else appendR a1 (appendR a2 b)))
  | a, b => (appendPre a b).getD ((loopMerge a b).getD (.concat a b))
termination_by structural a _ => a

theorem appendR_eq_getD {a b : RE α} (hs : ∀ a1, a ≠ .star a1)
    (hc : ∀ a1 a2, a ≠ .concat a1 a2) :
    appendR a b = (appendPre a b).getD ((loopMerge a b).getD (.concat a b)) := by
  cases a with
  | star a1 => exact absurd rfl (hs a1)
  | concat a1 a2 => exact absurd rfl (hc a1 a2)
  | _ => rfl

theorem appendR_fullSeq (b : RE α) : appendR RE.fullSeq b = appendFs b := by
  have h : (RE.fullSeq : RE α).isFullSeq = true := RE.isFullSeq_true_iff.mpr rfl
  show (appendPre RE.fullSeq b).getD _ = _
  rw [appendPre, ite_eq_left h, Option.getD_some]

/-- `mk_re_append` builds the concatenation. -/
theorem appendR_correct (a b : RE α) (w : List σ) :
    L (appendR a b) w ↔ L (.concat a b) w := by
  induction a generalizing b w with
  | star a1 ih =>
    rw [appendR]
    refine L_getD_iff (fun _ h => appendPre_sound h) (fun w => ?_) w
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨-, rfl⟩ := h
      rw [ih]; exact L_concat_star_comm _ w
    · exact L_getD_iff (fun _ h => loopMerge_sound h) (fun _ => Iff.rfl) w
  | concat a1 a2 ih1 ih2 =>
    rw [appendR]
    refine L_getD_iff (fun _ h => appendPre_sound h) (fun w => ?_) w
    refine L_getD_iff (fun _ h => loopMerge_sound h) (fun w => ?_) w
    split
    · exact Iff.rfl
    · rw [ih1, L_concat_congr_right (fun v => ih2 b v), L_concat_assoc]
  | _ =>
    rw [appendR_eq_getD]
    · exact L_getD_iff (fun _ h => appendPre_sound h)
        (L_getD_iff (fun _ h => loopMerge_sound h) (fun _ => Iff.rfl)) w
    · intro _ h; cases h
    · intro _ _ h; cases h

end Append

/-! ## Emptiness -/

section Emptiness

/-- The formulas that `reduce_re_is_empty` rewrites `r = ∅` to: Boolean
constants, emptiness tests `r = ∅`, conjunctions and disjunctions. -/
inductive EmptyF (α : Type) where
  | const : Bool → EmptyF α
  | isEmpty : RE α → EmptyF α
  | and : EmptyF α → EmptyF α → EmptyF α
  | or : EmptyF α → EmptyF α → EmptyF α

/-- The meaning of an `EmptyF`: `isEmpty r` holds when `r` denotes `∅`. -/
def EmptyF.holds : EmptyF α → Prop
  | .const b => b = true
  | .isEmpty r => ∀ w : List σ, ¬ L r w
  | .and f g => f.holds ∧ g.holds
  | .or f g => f.holds ∨ g.holds

variable [DecidableEq α]

/-- `reduce_re_is_empty`, one rewrite step of `r = ∅`, in Z3's order of
rules; `none` is `BR_FAILED`. -/
def reduceIsEmpty : RE α → Option (EmptyF α)
  | .union r1 r2 => some (.and (.isEmpty r1) (.isEmpty r2))
  | .star _ | .eps => some (.const false)
  | .pred p => if (RE.pred p).isFullChar then some (.const false) else none
  | .concat r1 r2 =>
    if r1.isFullChar && r2.isFullSeq then none else some (.or (.isEmpty r1) (.isEmpty r2))
  | .loop r1 lo hi =>
    if lo = 0 then some (.const false)
    else match hi with
      | none => some (.isEmpty r1)
      | some hi => if lo ≤ hi then some (.isEmpty r1) else none
  | .inter r1 r2 =>
    match r1.asUnion, r2.asUnion with
    | some (r3, r4), _ => some (.isEmpty (.union (.inter r3 r2) (.inter r4 r2)))
    | none, some (r3, r4) => some (.isEmpty (.union (.inter r3 r1) (.inter r4 r1)))
    | none, none => none
  | .bot | .compl _ | .xor _ _ => none

/-- `reduce_re_is_empty` is sound over a non-empty alphabet, which its rule
`re.allchar ≠ ∅` needs. -/
theorem reduceIsEmpty_sound [Nonempty σ] {r : RE α} {f : EmptyF α}
    (h : reduceIsEmpty r = some f) : f.holds ↔ ∀ w : List σ, ¬ L r w := by
  cases r with
  | union r1 r2 =>
    simp only [reduceIsEmpty, Option.some.injEq] at h
    subst h
    simp only [EmptyF.holds, L]
    exact ⟨fun ⟨h1, h2⟩ w hw => hw.elim (h1 w) (h2 w),
      fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩⟩
  | star r1 =>
    simp only [reduceIsEmpty, Option.some.injEq] at h
    subst h
    simp only [EmptyF.holds, L, Bool.false_eq_true, false_iff]
    exact fun h => h [] .nil
  | eps =>
    simp only [reduceIsEmpty, Option.some.injEq] at h
    subst h
    simp only [EmptyF.holds, L, Bool.false_eq_true, false_iff]
    exact fun h => h [] rfl
  | pred p =>
    simp only [reduceIsEmpty] at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      obtain rfl : p = EBA.top := by simpa [RE.isFullChar] using hp
      obtain ⟨c⟩ := ‹Nonempty σ›
      simp only [EmptyF.holds, L, Bool.false_eq_true, false_iff]
      exact fun h => h [c] ⟨c, rfl, EBA.models_top c⟩
    · cases h
  | concat r1 r2 =>
    simp only [reduceIsEmpty] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [EmptyF.holds, L]
      constructor
      · rintro (h1 | h2) w ⟨w1, w2, rfl, hw1, hw2⟩
        · exact h1 w1 hw1
        · exact h2 w2 hw2
      · intro hc
        by_cases h1 : ∀ w : List σ, ¬ L r1 w
        · exact .inl h1
        · exact .inr fun w2 hw2 => h1 fun w1 hw1 => hc (w1 ++ w2) ⟨w1, w2, rfl, hw1, hw2⟩
  | loop r1 lo hi =>
    simp only [reduceIsEmpty] at h
    split at h
    · rename_i hlo
      simp only [Option.some.injEq] at h
      subst h hlo
      simp only [EmptyF.holds, L, Bool.false_eq_true, false_iff]
      exact fun h => h [] ⟨0, Nat.le_refl 0, fun n _ => Nat.zero_le n, rfl⟩
    · rename_i hlo
      rcases hi with _ | n
      · simp only [Option.some.injEq] at h
        subst h
        exact (loopL_empty_iff hlo none_bound).symm
      · simp only at h
        split at h
        · rename_i hb
          simp only [Option.some.injEq] at h
          subst h
          exact (loopL_empty_iff hlo (some_bound hb)).symm
        · cases h
  | inter r1 r2 =>
    simp only [reduceIsEmpty] at h
    rcases hu1 : r1.asUnion with _ | ⟨r3, r4⟩
    · rcases hu2 : r2.asUnion with _ | ⟨r3, r4⟩
      · simp only [hu1, hu2, reduceCtorEq] at h
      · simp only [hu1, hu2, Option.some.injEq] at h
        subst h
        obtain rfl := RE.asUnion_eq_some_iff.mp hu2
        simp only [EmptyF.holds, L]
        refine forall_congr' fun w => not_congr ⟨?_, ?_⟩
        · rintro (⟨h3, h1⟩ | ⟨h4, h1⟩)
          · exact ⟨h1, .inl h3⟩
          · exact ⟨h1, .inr h4⟩
        · rintro ⟨h1, h3 | h4⟩
          · exact .inl ⟨h3, h1⟩
          · exact .inr ⟨h4, h1⟩
    · simp only [hu1, Option.some.injEq] at h
      subst h
      obtain rfl := RE.asUnion_eq_some_iff.mp hu1
      simp only [EmptyF.holds, L]
      refine forall_congr' fun w => not_congr ⟨?_, ?_⟩
      · rintro (⟨h3, h2⟩ | ⟨h4, h2⟩)
        · exact ⟨.inl h3, h2⟩
        · exact ⟨.inr h4, h2⟩
      · rintro ⟨h3 | h4, h2⟩
        · exact .inl ⟨h3, h2⟩
        · exact .inr ⟨h4, h2⟩
  | bot => simp only [reduceIsEmpty, reduceCtorEq] at h
  | compl _ => simp only [reduceIsEmpty, reduceCtorEq] at h
  | xor _ _ => simp only [reduceIsEmpty, reduceCtorEq] at h

end Emptiness

end Z3SeqProofs
