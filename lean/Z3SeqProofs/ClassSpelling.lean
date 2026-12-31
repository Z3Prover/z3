import Z3SeqProofs.SeqRewriter
import Z3SeqProofs.RangePredicate

/-!
# Spellings of a character class

Z3 spells a character class as a regex term: `re.none`, `re.allchar`,
`(re.range lo hi)` with one-character constant bounds, `(str.to_re "c")`,
and unions, intersections and differences of these. The model writes a
class as one `pred` node over a `RangePred maxChar`. `ClassTerm` is the
syntax of these terms, `toRE` embeds it in `RE`, and `norm` normalizes a
term to one canonical predicate. This module relates the two.

* The spelling makes no semantic difference. `toRE t` denotes the
  language of `.pred (norm t)` (`L_toRE`), and two spellings normalize to
  the same predicate exactly when they denote the same language
  (`norm_eq_iff`). In particular the order of a union does not matter;
  Z3 sorts the unions it materializes by AST id, which the model does not
  express.
* The model's `RE.rangeOf?` normalizes every spelling (`rangeOf?_toRE`),
  so `tryCollapseU` and `tryCollapseI` collapse any two classes.
* Z3's `regex_to_range_predicate` (`decodeZ3`) has no case for
  `str.to_re`. It normalizes exactly the spellings without a literal
  (`decodeZ3_eq`), so `try_collapse_re_union` and `try_collapse_re_inter`
  (`collapseU`, `collapseI`) leave a union or intersection with a literal
  operand to the general normalizers.
* Z3 makes literals itself. `mk_re_range` rewrites `(re.range "c" "c")`
  to `(str.to_re "c")` (`rangeR`), and `range_predicate_to_regex`
  (`materialize`) spells every one-character range of a class as a
  literal, through `mk_range`. So Z3 can decode the class it has just
  materialized only if the class has no one-character range
  (`decodeZ3_materialize`).

Each collapse keeps the language (`collapseU_sound`, `collapseI_sound`),
so the two normalizations differ in the shape of the terms they build,
not in soundness. The shape matters wherever regexes are compared
syntactically, as for the states of the bisimulation. Recognizing
`str.to_re` in `regex_to_range_predicate` would let Z3 normalize every
spelling, as the model does, but it changes the regexes Z3 builds, and
it was measured to cause regressions on regex benchmarks (#11918).

Left out: `re.range` bounds written as `(seq.unit c)`, which Z3 decodes
like one-character strings, and `re.of_pred` lambdas whose guard
`guard_to_range_predicate` translates. Neither bears on the difference
studied here.
-/
namespace Z3SeqProofs

/-- A Z3 regex term that spells a character class. Characters are code
points; `toRE` and `norm` clip them to `maxChar`, as
`range_predicate::range` does. -/
inductive ClassTerm where
  /-- `re.none` -/
  | empty
  /-- `re.allchar` -/
  | allchar
  /-- `(re.range lo hi)` with one-character constant bounds -/
  | range (lo hi : Nat)
  /-- `(str.to_re "c")` for a one-character string -/
  | lit (c : Nat)
  /-- `(re.union a b)` -/
  | union (a b : ClassTerm)
  /-- `(re.inter a b)` -/
  | inter (a b : ClassTerm)
  /-- `(re.diff a b)`, `(re.inter a (re.comp b))` or `(re.inter (re.comp b) a)` -/
  | diff (a b : ClassTerm)
  deriving DecidableEq, Repr

namespace ClassTerm

/-- The regex a spelling denotes. `RE` has no `re.diff` and no `to_re` of
a non-empty string, so a difference is an intersection with a complement
and a literal is a one-character class. -/
def toRE (maxChar : Nat) : ClassTerm → RE (RangePred maxChar)
  | .empty => .bot
  | .allchar => .pred (RangePred.topV maxChar)
  | .range lo hi => .pred (RangePred.range maxChar lo hi)
  | .lit c => .pred (RangePred.range maxChar c c)
  | .union a b => .union (toRE maxChar a) (toRE maxChar b)
  | .inter a b => .inter (toRE maxChar a) (toRE maxChar b)
  | .diff a b => .inter (toRE maxChar a) (.compl (toRE maxChar b))

/-- The class a spelling denotes, as one canonical predicate. -/
def norm (maxChar : Nat) : ClassTerm → RangePred maxChar
  | .empty => RangePred.botV maxChar
  | .allchar => RangePred.topV maxChar
  | .range lo hi => RangePred.range maxChar lo hi
  | .lit c => RangePred.range maxChar c c
  | .union a b => (norm maxChar a).supV (norm maxChar b)
  | .inter a b => (norm maxChar a).infV (norm maxChar b)
  | .diff a b => (norm maxChar a).diffV (norm maxChar b)

/-- The spelling has no literal. -/
def litFree : ClassTerm → Bool
  | .lit _ => false
  | .union a b => a.litFree && b.litFree
  | .inter a b => a.litFree && b.litFree
  | .diff a b => a.litFree && b.litFree
  | _ => true

variable {maxChar : Nat}

/-! ## No semantic difference -/

theorem L_pred_singleton (p : RangePred maxChar) (c : Alphabet maxChar) :
    L (.pred p : RE (RangePred maxChar)) [c] ↔ p.modelsB c = true := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain rfl : c = d := by simpa using hd
    exact h
  · intro h
    exact ⟨c, rfl, h⟩

/-- A spelling denotes the language of its normal form. -/
theorem L_toRE (t : ClassTerm) (w : List (Alphabet maxChar)) :
    L (toRE maxChar t) w ↔ L (.pred (norm maxChar t) : RE (RangePred maxChar)) w := by
  induction t generalizing w with
  | empty =>
    refine ⟨fun h => h.elim, ?_⟩
    rintro ⟨c, -, hc⟩
    have h0 : EBA.models (norm maxChar .empty) c = false := botV_correct maxChar c
    rw [h0] at hc
    exact Bool.false_ne_true hc
  | allchar | range _ _ | lit _ => rfl
  | union a b iha ihb =>
    show L (toRE maxChar a) w ∨ L (toRE maxChar b) w ↔ _
    rw [iha, ihb]
    exact L_pred_sup.symm
  | inter a b iha ihb =>
    show L (toRE maxChar a) w ∧ L (toRE maxChar b) w ↔ _
    rw [iha, ihb]
    exact L_pred_inf.symm
  | diff a b iha ihb =>
    show L (toRE maxChar a) w ∧ ¬ L (toRE maxChar b) w ↔ _
    rw [iha, ihb]
    exact L_pred_diff.symm

/-- Two spellings normalize to the same predicate exactly when they denote
the same language. -/
theorem norm_eq_iff (t t' : ClassTerm) :
    norm maxChar t = norm maxChar t' ↔
      ∀ w : List (Alphabet maxChar), L (toRE maxChar t) w ↔ L (toRE maxChar t') w := by
  constructor
  · intro h w
    rw [L_toRE, L_toRE, h]
  · intro h
    apply RangePred.ext'
    intro c
    apply bool_ext
    rw [← L_pred_singleton, ← L_pred_singleton, ← L_toRE, ← L_toRE]
    exact h [c]

/-! ## The model normalizes every spelling -/

theorem toRE_ne_compl (t : ClassTerm) (c : RE (RangePred maxChar)) :
    toRE maxChar t ≠ .compl c := by
  cases t <;> simp [toRE]

theorem rangeOf?_toRE (t : ClassTerm) : (toRE maxChar t).rangeOf? = some (norm maxChar t) := by
  induction t with
  | empty | allchar | range _ _ | lit _ => rfl
  | union a b iha ihb =>
    simp only [toRE, RE.rangeOf?, iha, ihb, optMap2]
    rfl
  | inter a b iha ihb =>
    rw [toRE, RE.rangeOf?, iha, ihb]
    · rfl
    all_goals exact fun c h => toRE_ne_compl _ c h
  | diff a b iha ihb =>
    simp only [toRE, RE.rangeOf?, iha, ihb, optMap2]
    rfl

theorem tryCollapseU_toRE (a b : ClassTerm) :
    tryCollapseU (toRE maxChar a) (toRE maxChar b) = some (ofPred (norm maxChar (.union a b))) := by
  simp only [tryCollapseU, rangeOf?_toRE, optMap2, Option.map_some]
  rfl

theorem tryCollapseI_toRE (a b : ClassTerm) :
    tryCollapseI (toRE maxChar a) (toRE maxChar b) = some (ofPred (norm maxChar (.inter a b))) := by
  simp only [tryCollapseI, rangeOf?_toRE, optMap2, Option.map_some]
  rfl

/-! ## Z3's decoder -/

/-- `regex_to_range_predicate` (`seq_range_collapse.cpp`) on a spelling.
It has no case for `str.to_re`. -/
def decodeZ3 (maxChar : Nat) : ClassTerm → Option (RangePred maxChar)
  | .empty => some (RangePred.botV maxChar)
  | .allchar => some (RangePred.topV maxChar)
  | .range lo hi => some (RangePred.range maxChar lo hi)
  | .lit _ => Option.none
  | .union a b => optMap2 RangePred.supV (decodeZ3 maxChar a) (decodeZ3 maxChar b)
  | .inter a b => optMap2 RangePred.infV (decodeZ3 maxChar a) (decodeZ3 maxChar b)
  | .diff a b => optMap2 RangePred.diffV (decodeZ3 maxChar a) (decodeZ3 maxChar b)

/-- Z3 decodes exactly the spellings without a literal, to their normal
form. -/
theorem decodeZ3_eq (t : ClassTerm) :
    decodeZ3 maxChar t = if t.litFree then some (norm maxChar t) else Option.none := by
  induction t with
  | empty | allchar | range _ _ | lit _ => rfl
  | union a b iha ihb =>
    simp only [decodeZ3, litFree, iha, ihb]
    by_cases ha : a.litFree = true <;> by_cases hb : b.litFree = true <;>
      simp [ha, hb, optMap2, norm]
  | inter a b iha ihb =>
    simp only [decodeZ3, litFree, iha, ihb]
    by_cases ha : a.litFree = true <;> by_cases hb : b.litFree = true <;>
      simp [ha, hb, optMap2, norm]
  | diff a b iha ihb =>
    simp only [decodeZ3, litFree, iha, ihb]
    by_cases ha : a.litFree = true <;> by_cases hb : b.litFree = true <;>
      simp [ha, hb, optMap2, norm]

theorem decodeZ3_sound {t : ClassTerm} {p : RangePred maxChar}
    (h : decodeZ3 maxChar t = some p) : p = norm maxChar t := by
  rw [decodeZ3_eq] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-! ## Z3's materialization -/

/-- `rex::mk_range` (`seq_decl_plugin.cpp`): the regex for the characters
`lo` to `hi`. -/
def mkRange (maxChar lo hi : Nat) : ClassTerm :=
  if hi < lo then .empty
  else if lo = 0 ∧ hi = maxChar then .allchar
  else if lo = hi then .lit lo
  else .range lo hi

/-- The right-nested union of `mkRange` of the ranges `r :: rs`. -/
def unionOfRanges (maxChar : Nat) : Nat × Nat → List (Nat × Nat) → ClassTerm
  | r, [] => mkRange maxChar r.1 r.2
  | r, r' :: rs => .union (mkRange maxChar r.1 r.2) (unionOfRanges maxChar r' rs)

/-- `range_predicate_to_regex` (`seq_range_collapse.cpp`): `re.none` for
the empty class, and otherwise the right-nested union of `mk_range` of its
ranges. Z3 sorts the union by AST id; here it is in the order of the
ranges. -/
def materialize (p : RangePred maxChar) : ClassTerm :=
  match p.ranges with
  | [] => .empty
  | r :: rs => unionOfRanges maxChar r rs

theorem norm_mkRange_modelsB (lo hi : Nat) (a : Alphabet maxChar) :
    (norm maxChar (mkRange maxChar lo hi)).modelsB a = true ↔ lo ≤ a.val ∧ a.val ≤ hi := by
  have ha := a.isLt
  unfold mkRange
  split
  · show (RangePred.botV maxChar).modelsB a = true ↔ _
    rw [botV_correct]
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · intro h
      omega
  · split
    · show (RangePred.topV maxChar).modelsB a = true ↔ _
      rw [topV_correct]
      constructor
      · intro _
        omega
      · intro _
        rfl
    · split
      · rename_i h
        subst h
        exact RangePred.range_correct maxChar lo lo a
      · exact RangePred.range_correct maxChar lo hi a

theorem norm_unionOfRanges_modelsB (r : Nat × Nat) (rs : List (Nat × Nat))
    (a : Alphabet maxChar) :
    (norm maxChar (unionOfRanges maxChar r rs)).modelsB a = modelsNat maxChar (r :: rs) a.val := by
  induction rs generalizing r with
  | nil =>
    apply bool_ext
    rw [modelsNat_iff]
    simp only [unionOfRanges, norm_mkRange_modelsB, List.mem_singleton, exists_eq_left]
  | cons r' rs ih =>
    show ((norm maxChar (mkRange maxChar r.1 r.2)).supV
      (norm maxChar (unionOfRanges maxChar r' rs))).modelsB a = _
    rw [supV_correct, ih]
    apply bool_ext
    rw [Bool.or_eq_true, norm_mkRange_modelsB, modelsNat_iff, modelsNat_iff]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨r, List.mem_cons_self .., h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rintro ⟨x, hx, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl h
      · exact .inr ⟨x, hx, h⟩

/-- Z3's materialization of a class normalizes back to the class. -/
theorem norm_materialize (p : RangePred maxChar) : norm maxChar (materialize p) = p := by
  apply RangePred.ext'
  intro a
  unfold materialize
  split
  · rename_i h
    show (RangePred.botV maxChar).modelsB a = p.modelsB a
    rw [botV_correct, RangePred.modelsB, h]
    rfl
  · rename_i r rs h
    rw [norm_unionOfRanges_modelsB, RangePred.modelsB, h]

/-- Z3's materialization denotes the language of the model's `ofPred`. -/
theorem L_toRE_materialize (p : RangePred maxChar) (w : List (Alphabet maxChar)) :
    L (toRE maxChar (materialize p)) w ↔ L (ofPred p) w := by
  rw [L_toRE, norm_materialize, L_ofPred]

theorem litFree_mkRange (h0 : 0 < maxChar) (lo hi : Nat) :
    (mkRange maxChar lo hi).litFree = true ↔ lo ≠ hi := by
  unfold mkRange
  split
  · simp only [litFree, true_iff]
    omega
  · split
    · simp only [litFree, true_iff]
      omega
    · split
      · simp only [litFree, Bool.false_eq_true, false_iff, Decidable.not_not]
        assumption
      · simp only [litFree, true_iff]
        assumption

theorem litFree_unionOfRanges (h0 : 0 < maxChar) (r : Nat × Nat) (rs : List (Nat × Nat)) :
    (unionOfRanges maxChar r rs).litFree = true ↔ ∀ x ∈ r :: rs, x.1 ≠ x.2 := by
  induction rs generalizing r with
  | nil =>
    simp only [unionOfRanges, litFree_mkRange h0, List.mem_singleton, forall_eq]
  | cons r' rs ih =>
    simp only [unionOfRanges, litFree, Bool.and_eq_true, litFree_mkRange h0, ih,
      List.forall_mem_cons]

/-- Z3's materialization of a class has no literal exactly when the class
has no one-character range. (With `maxChar = 0`, `mk_range` spells the
only class `[0, 0]` as `re.allchar`.) -/
theorem litFree_materialize (h0 : 0 < maxChar) (p : RangePred maxChar) :
    (materialize p).litFree = true ↔ ∀ r ∈ p.ranges, r.1 ≠ r.2 := by
  unfold materialize
  split
  · rename_i h
    simp only [litFree, h, List.not_mem_nil, false_implies, implies_true]
  · rename_i r rs h
    rw [h]
    exact litFree_unionOfRanges h0 r rs

/-- Z3 decodes the class it has materialized exactly when the class has no
one-character range. -/
theorem decodeZ3_materialize (h0 : 0 < maxChar) (p : RangePred maxChar) :
    decodeZ3 maxChar (materialize p) = some p ↔ ∀ r ∈ p.ranges, r.1 ≠ r.2 := by
  rw [decodeZ3_eq, norm_materialize, ← litFree_materialize h0]
  split <;> simp_all

/-! ## Z3's rewriter -/

/-- `seq_rewriter::mk_re_range` on one-character constant bounds: an
inverted range is `re.none`, and `(re.range "c" "c")` is `(str.to_re "c")`. -/
def rangeR (lo hi : Nat) : ClassTerm :=
  if hi < lo then .empty else if lo = hi then .lit lo else .range lo hi

theorem norm_rangeR (lo hi : Nat) :
    norm maxChar (rangeR lo hi) = RangePred.range maxChar lo hi := by
  unfold rangeR
  split
  · unfold RangePred.range
    split
    · omega
    · rfl
  · split
    · rename_i h
      subst h
      rfl
    · rfl

/-- `try_collapse_re_union` (`seq_rewriter.cpp`): decode both operands,
join, and materialize. -/
def collapseU (maxChar : Nat) (a b : ClassTerm) : Option ClassTerm :=
  (optMap2 RangePred.supV (decodeZ3 maxChar a) (decodeZ3 maxChar b)).map materialize

/-- `try_collapse_re_inter`: decode both operands, meet, and materialize. -/
def collapseI (maxChar : Nat) (a b : ClassTerm) : Option ClassTerm :=
  (optMap2 RangePred.infV (decodeZ3 maxChar a) (decodeZ3 maxChar b)).map materialize

theorem collapseU_eq (a b : ClassTerm) :
    collapseU maxChar a b = if a.litFree && b.litFree
      then some (materialize (norm maxChar (.union a b))) else Option.none := by
  unfold collapseU
  rw [decodeZ3_eq, decodeZ3_eq]
  cases a.litFree <;> cases b.litFree <;> rfl

theorem collapseI_eq (a b : ClassTerm) :
    collapseI maxChar a b = if a.litFree && b.litFree
      then some (materialize (norm maxChar (.inter a b))) else Option.none := by
  unfold collapseI
  rw [decodeZ3_eq, decodeZ3_eq]
  cases a.litFree <;> cases b.litFree <;> rfl

theorem collapseU_sound {a b t : ClassTerm} (h : collapseU maxChar a b = some t) :
    norm maxChar t = norm maxChar (.union a b) := by
  rw [collapseU_eq] at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    exact norm_materialize _
  · cases h

theorem collapseI_sound {a b t : ClassTerm} (h : collapseI maxChar a b = some t) :
    norm maxChar t = norm maxChar (.inter a b) := by
  rw [collapseI_eq] at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    exact norm_materialize _
  · cases h

/-! ## Examples

With `maxChar = 255`, `a`, `b`, `c`, `d`, `e` are 97 to 101. The proofs
run Z3's functions and the model's in the kernel. -/

/-- Z3 spells `[ab]` as a union of two literals, which it cannot decode,
while the model normalizes it to the range `[a-b]`. -/
example : decodeZ3 255 (.union (.lit 97) (.lit 98)) = Option.none := rfl

example : (toRE 255 (.union (.lit 97) (.lit 98))).rangeOf? = some (RangePred.range 255 97 98) := by
  decide +kernel

/-- The rewriter turns a one-character range into a literal. -/
example : rangeR 97 97 = .lit 97 := rfl

/-- `[ac]` is materialized as two literals, which Z3 cannot decode again;
`[a-c]` is materialized as a range, which it can. -/
example : materialize (norm 255 (.union (.range 97 97) (.range 99 99))) =
    .union (.lit 97) (.lit 99) := by
  decide +kernel

example : decodeZ3 255 (materialize (norm 255 (.union (.range 97 97) (.range 99 99)))) =
    Option.none := by
  decide +kernel

example : decodeZ3 255 (materialize (RangePred.range 255 97 99)) =
    some (RangePred.range 255 97 99) := by
  decide +kernel

/-- Z3 collapses `[a-c] ∩ [c-d]` to the literal `c`, and then cannot
collapse it with `[d-e]`. The model collapses the same union to `[c-e]`. -/
example : collapseI 255 (.range 97 99) (.range 99 100) = some (.lit 99) := by
  decide +kernel

example : collapseU 255 (.lit 99) (.range 100 101) = Option.none := rfl

example : tryCollapseU (toRE 255 (.lit 99)) (toRE 255 (.range 100 101)) =
    some (.pred (RangePred.range 255 99 101)) := by
  decide +kernel

end ClassTerm

end Z3SeqProofs
