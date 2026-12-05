import Z3SeqProofs.SeqRegular.Basic

/-
The regexes of `seq_util::re` that the regex functions of
`seq_regular_simplifier` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
take apart node by node: `derivative_char` (lines 739–785),
`replacement_invariant` (lines 795–820) and `replace_preimage` (lines
822–904). `RE` describes regexes up to the normal forms of the derivative
engine. `ZRE` instead has a constructor for each kind of node that these
functions match on, so that a model can follow the C++ case by case. Only
regexes over strings reach these functions: their callers pair each regex
with a string literal.

* `empty`, `all` and `allchar` are `re.empty`, `re.all` and `re.allchar`.
* `cls p` is a character class that `regex_to_range_predicate`
  (`src/ast/rewriter/seq_range_collapse.cpp`, lines 92–203) reads as the
  predicate `p`: a `re.range` with constant bounds, or an `re.of_pred` that
  `guard_to_range_predicate` reads.
* `lit w` is `str.to_re` of the string literal `w`. ε is `lit []`.
* `concat`, `union`, `inter`, `diff`, `comp`, `star`, `plus`, `opt`, `loop`
  and `reverse` are `re.++`, `re.union`, `re.inter`, `re.diff`, `re.comp`,
  `re.*`, `re.+`, `re.opt`, `re.loop` and `re.reverse`. `loop r lo (some hi)`
  is `(_ re.loop lo hi) r` and `loop r lo none` is `(_ re.loop lo) r`.
  `ast_manager::mk_app` nests the n-ary forms of the binary operators into
  binary nodes, so binary constructors suffice.

`ZRE.L` gives each node its SMT-LIB language.

* `asClass?` is `regex_to_range_predicate`. It tries the same patterns in the
  same order, and `asClass?_sound` shows that a regex it reads as `p` has the
  language of the class `p`.
* `isEmpty` and `isFullSeq` are `seq_util::re::is_empty` and `is_full_seq`.
  `is_full_seq` accepts `(re.* re.allchar)` as well as `re.all`.
* `complement` is the simplifier's `complement` (lines 390–398). It removes a
  double complement and swaps `re.empty` with the full language
  (`L_complement`).

What the model leaves out: regex variables and other uninterpreted regex
terms, `ite` of regexes, `re.xor`, `(_ re.^ n)`, the internal `re.derivative`,
`re.range` with non-constant bounds, `re.of_pred` that
`guard_to_range_predicate` does not read, and `str.to_re` of a string that is
not a literal. On these nodes
`replacement_invariant` answers `false` and the other functions give up. The
exception is the concatenation case of `derivative_char`, which puts the
second operand into its result without examining it; the model covers the
operands built from `ZRE` nodes.
-/
namespace Z3SeqProofs.SeqRegular

/-- The nodes of `seq_util::re` that the simplifier's regex functions match
on. -/
inductive ZRE (α σ : Type) where
  | empty
  | all
  | allchar
  | cls (p : α)
  | lit (w : List σ)
  | concat (r s : ZRE α σ)
  | union (r s : ZRE α σ)
  | inter (r s : ZRE α σ)
  | diff (r s : ZRE α σ)
  | comp (r : ZRE α σ)
  | star (r : ZRE α σ)
  | plus (r : ZRE α σ)
  | opt (r : ZRE α σ)
  | loop (r : ZRE α σ) (lo : Nat) (hi : Option Nat)
  | reverse (r : ZRE α σ)
  deriving DecidableEq

namespace ZRE

section Shape

variable {α σ : Type}

/-- `seq_util::re::is_empty`: the node `re.empty`. -/
def isEmpty : ZRE α σ → Bool
  | .empty => true
  | _ => false

/-- `seq_util::re::is_full_seq`: `re.all` or `(re.* re.allchar)`. -/
def isFullSeq : ZRE α σ → Bool
  | .all => true
  | .star .allchar => true
  | _ => false

/-- The simplifier's `complement` (lines 390–398). -/
def complement : ZRE α σ → ZRE α σ
  | .comp x => x
  | .empty => .all
  | x => if x.isFullSeq then .empty else .comp x

/-- Both values present: `f` of them. -/
def both {β : Type} (f : β → β → β) : Option β → Option β → Option β
  | some x, some y => some (f x y)
  | _, _ => none

theorem both_eq_some {β : Type} {f : β → β → β} {x y : Option β} {z : β} :
    both f x y = some z ↔ ∃ a b, x = some a ∧ y = some b ∧ z = f a b := by
  cases x <;> cases y <;> simp [both, eq_comm]

end Shape

variable {α σ : Type} [EBA α σ]

/-- The language of a regex. -/
def L : ZRE α σ → List σ → Prop
  | .empty, _ => False
  | .all, _ => True
  | .allchar, w => ∃ c, w = [c]
  | .cls p, w => ∃ c, w = [c] ∧ EBA.models p c = true
  | .lit t, w => w = t
  | .concat r s, w => ∃ w1 w2, w = w1 ++ w2 ∧ L r w1 ∧ L s w2
  | .union r s, w => L r w ∨ L s w
  | .inter r s, w => L r w ∧ L s w
  | .diff r s, w => L r w ∧ ¬ L s w
  | .comp r, w => ¬ L r w
  | .star r, w => starL (L r) w
  | .plus r, w => ∃ w1 w2, w = w1 ++ w2 ∧ L r w1 ∧ starL (L r) w2
  | .opt r, w => w = [] ∨ L r w
  | .loop r lo hi, w => loopL (L r) lo hi w
  | .reverse r, w => L r w.reverse

theorem not_L_of_isEmpty {r : ZRE α σ} (h : r.isEmpty = true) (w : List σ) : ¬ r.L w := by
  cases r <;> simp_all [isEmpty, L]

theorem L_of_isFullSeq {r : ZRE α σ} (h : r.isFullSeq = true) (w : List σ) : r.L w := by
  unfold isFullSeq at h
  split at h
  · trivial
  · show starL (ZRE.L (.allchar : ZRE α σ)) w
    induction w with
    | nil => exact .nil
    | cons c w ih => exact starL.step (w1 := [c]) (by simp) ⟨c, rfl⟩ ih
  · exact absurd h (by simp)

theorem L_complement (x : ZRE α σ) (w : List σ) : (complement x).L w ↔ ¬ x.L w := by
  unfold complement
  split
  · exact Classical.not_not.symm
  · simp [L]
  · split
    · rename_i h
      simp only [L, false_iff, Classical.not_not]
      exact L_of_isFullSeq h w
    · exact Iff.rfl

/-- `regex_to_range_predicate` (`seq_range_collapse.cpp`, lines 92–203): the
character class that a regex spells. -/
def asClass? : ZRE α σ → Option α
  | .empty => some EBA.bot
  | .allchar => some EBA.top
  | .cls p => some p
  | .union x y => both EBA.sup x.asClass? y.asClass?
  | .diff x y => both (fun p q => EBA.inf p (EBA.compl q)) x.asClass? y.asClass?
  | .inter x (.comp y) => both (fun p q => EBA.inf p (EBA.compl q)) x.asClass? y.asClass?
  | .inter (.comp x) y => both (fun p q => EBA.inf p (EBA.compl q)) y.asClass? x.asClass?
  | .inter x y => both EBA.inf x.asClass? y.asClass?
  | _ => none

theorem L_cls_sup (p q : α) (w : List σ) :
    (cls (EBA.sup p q)).L w ↔ (cls p).L w ∨ (cls q).L w := by
  simp only [L, EBA.models_sup, Bool.or_eq_true]
  constructor
  · rintro ⟨c, rfl, h | h⟩
    · exact Or.inl ⟨c, rfl, h⟩
    · exact Or.inr ⟨c, rfl, h⟩
  · rintro (⟨c, rfl, h⟩ | ⟨c, rfl, h⟩)
    · exact ⟨c, rfl, Or.inl h⟩
    · exact ⟨c, rfl, Or.inr h⟩

theorem L_cls_inf (p q : α) (w : List σ) :
    (cls (EBA.inf p q)).L w ↔ (cls p).L w ∧ (cls q).L w := by
  simp only [L, EBA.models_inf, Bool.and_eq_true]
  constructor
  · rintro ⟨c, rfl, hp, hq⟩
    exact ⟨⟨c, rfl, hp⟩, ⟨c, rfl, hq⟩⟩
  · rintro ⟨⟨c, rfl, hp⟩, ⟨d, hd, hq⟩⟩
    obtain rfl : c = d := by simpa using hd
    exact ⟨c, rfl, hp, hq⟩

theorem L_cls_diff (p q : α) (w : List σ) :
    (cls (EBA.inf p (EBA.compl q))).L w ↔ (cls p).L w ∧ ¬ (cls q).L w := by
  rw [L_cls_inf]
  simp only [L, EBA.models_compl, Bool.not_eq_true']
  constructor
  · rintro ⟨hp, ⟨c, rfl, hq⟩⟩
    refine ⟨hp, ?_⟩
    rintro ⟨d, hd, hq'⟩
    obtain rfl : c = d := by simpa using hd
    simp [hq] at hq'
  · rintro ⟨⟨c, rfl, hp⟩, hq⟩
    refine ⟨⟨c, rfl, hp⟩, c, rfl, ?_⟩
    cases h : EBA.models q c
    · rfl
    · exact absurd ⟨c, rfl, h⟩ hq

theorem asClass?_sound {r : ZRE α σ} {p : α} (h : r.asClass? = some p) (w : List σ) :
    r.L w ↔ (cls p).L w := by
  induction r using asClass?.induct generalizing p w with
  | case1 =>
    simp only [asClass?, Option.some.injEq] at h
    subst h
    simp [L, EBA.models_bot]
  | case2 =>
    simp only [asClass?, Option.some.injEq] at h
    subst h
    simp [L, EBA.models_top]
  | case3 q =>
    simp only [asClass?, Option.some.injEq] at h
    subst h
    exact Iff.rfl
  | case4 x y ihx ihy =>
    simp only [asClass?] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := both_eq_some.mp h
    rw [L_cls_sup, ← ihx ha, ← ihy hb]
    exact Iff.rfl
  | case5 x y ihx ihy =>
    simp only [asClass?] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := both_eq_some.mp h
    rw [L_cls_diff, ← ihx ha, ← ihy hb]
    exact Iff.rfl
  | case6 x y ihx ihy =>
    simp only [asClass?] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := both_eq_some.mp h
    rw [L_cls_diff, ← ihx ha, ← ihy hb]
    exact Iff.rfl
  | case7 x y hy ihy ihx =>
    rw [asClass?.eq_7 x y hy] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := both_eq_some.mp h
    rw [L_cls_diff, ← ihx hb, ← ihy ha]
    exact and_comm
  | case8 x y hy hx ihx ihy =>
    rw [asClass?.eq_8 x y hy hx] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := both_eq_some.mp h
    rw [L_cls_inf, ← ihx ha, ← ihy hb]
    exact Iff.rfl
  | case9 r h1 h2 h3 h4 h5 h6 h7 h8 =>
    rw [asClass?.eq_9 r h1 h2 h3 h4 h5 h6 h7 h8] at h
    cases h

/-- The star of a class: the words over the class. -/
theorem L_star_of_class {C : ZRE α σ} {p : α} (hC : ∀ w, C.L w ↔ (cls p).L w)
    (w : List σ) : (star C).L w ↔ ∀ d ∈ w, EBA.models p d = true := by
  have h : (star C).L w ↔ starL (Z3SeqProofs.L (.pred p : RE α)) w :=
    ⟨starL_mono fun v hv => (hC v).mp hv, starL_mono fun v hv => (hC v).mpr hv⟩
  rw [h]
  exact L_star_pred p w

end ZRE

end Z3SeqProofs.SeqRegular
