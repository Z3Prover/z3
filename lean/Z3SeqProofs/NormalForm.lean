import Z3SeqProofs.ClosureFinite
import Z3SeqProofs.LoopRules

/-
Finiteness of the cofactor closure, part 2: what the smart constructors
preserve.

Each smart constructor of `SeqRewriter.lean` and `SmartDerivative.lean`
returns one of its arguments, a sub-term of one, a constant, a raw node over
such results, or the result of another smart constructor. So a property that
holds of the constants, is compositional on the raw nodes, holds of every
concatenation that `appendR` leaves alone, and fails on loops (`NodeClosed`)
is preserved by all of them (`unionR_P`, `appendR_P`, `cleanLeaf_P`, ...).
Two such properties matter:

* loop-freeness (`nodeClosed_loopFree`): every leaf of the derivative of a
  loop-free regex is loop-free (`derivLeaves_loopFree`);
* concat-local stability `RE.CLS` (`nodeClosed_CLS`): every concatenation
  node is a fixpoint of `appendR`.

Hence the cofactor targets of a loop-free regex are loop-free and
concat-locally stable (`cofTargets_loopFree`, `cofTargets_CLS`), and on such
a concatenation `derivLeavesOp` never re-associates
(`derivLeavesOp_concat_of_CLS`).
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

section Plain

/-- A property of the prefix and of the suffix survives `composeResult`. -/
theorem composeResult_P {P : RE α → Prop} {compose : RE α → RE α → RE α}
    (hcomp : ∀ x y, P x → P y → P (compose x y)) :
    ∀ pre s, (∀ x ∈ pre, P x) → P s → P (composeResult compose pre s)
  | [], _, _, hs => hs
  | p :: pre, s, hpre, hs =>
    composeResult_P hcomp pre (compose p s) (fun x hx => hpre x (List.mem_cons_of_mem _ hx))
      (hcomp p s (hpre p List.mem_cons_self) hs)

theorem loopFree_union {x y : RE α} :
    (RE.union x y).loopFree = true ↔ x.loopFree = true ∧ y.loopFree = true := by
  simp [RE.loopFree]

theorem loopFree_inter {x y : RE α} :
    (RE.inter x y).loopFree = true ↔ x.loopFree = true ∧ y.loopFree = true := by
  simp [RE.loopFree]

theorem loopFree_xor {x y : RE α} :
    (RE.xor x y).loopFree = true ↔ x.loopFree = true ∧ y.loopFree = true := by
  simp [RE.loopFree]

theorem loopFree_concat {x y : RE α} :
    (RE.concat x y).loopFree = true ↔ x.loopFree = true ∧ y.loopFree = true := by
  simp [RE.loopFree]

theorem loopFree_loop {x : RE α} {lo : Nat} {hi : Option Nat} :
    (RE.loop x lo hi).loopFree ≠ true := by
  simp [RE.loopFree]

/-- The leaves of `sder` of a loop-free regex are loop-free. -/
theorem sderLeaves_loopFree :
    ∀ r : RE α, r.loopFree = true → ∀ x ∈ sderLeaves r, x.loopFree = true := by
  intro r
  induction r with
  | eps =>
    intro _ x hx
    rw [sderLeaves, List.mem_singleton] at hx
    subst hx
    rfl
  | bot =>
    intro _ x hx
    rw [sderLeaves, List.mem_singleton] at hx
    subst hx
    rfl
  | pred _ =>
    intro _ x hx
    rw [sderLeaves, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  | union r s ihr ihs =>
    intro h x hx
    rw [sderLeaves] at hx
    obtain ⟨hr, hs⟩ := loopFree_union.mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods.mp hx
    exact loopFree_union.mpr ⟨ihr hr a ha, ihs hs b hb⟩
  | inter r s ihr ihs =>
    intro h x hx
    rw [sderLeaves] at hx
    obtain ⟨hr, hs⟩ := loopFree_inter.mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods.mp hx
    exact loopFree_inter.mpr ⟨ihr hr a ha, ihs hs b hb⟩
  | xor r s ihr ihs =>
    intro h x hx
    rw [sderLeaves] at hx
    obtain ⟨hr, hs⟩ := loopFree_xor.mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods.mp hx
    exact loopFree_xor.mpr ⟨ihr hr a ha, ihs hs b hb⟩
  | concat r s ihr ihs =>
    intro h x hx
    obtain ⟨hr, hs⟩ := loopFree_concat.mp h
    have hmap : ∀ y ∈ (sderLeaves r).map (RE.concat · s), y.loopFree = true := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact loopFree_concat.mpr ⟨ihr hr a ha, hs⟩
    rw [sderLeaves] at hx
    split at hx
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prods.mp hx
      exact loopFree_union.mpr ⟨hmap a ha, ihs hs b hb⟩
    · exact hmap x hx
  | star r ih =>
    intro h x hx
    rw [sderLeaves] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact loopFree_concat.mpr ⟨ih h a ha, h⟩
  | compl r ih =>
    intro h x hx
    rw [sderLeaves] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ih h a ha
  | loop _ _ _ _ =>
    intro h
    exact absurd h loopFree_loop

end Plain

/-! ## Properties closed under the smart constructors -/

section Closed
variable [DecidableEq α] [TotalOrder (RE α)]

/-- A property of regexes that every smart constructor preserves: it holds
of `ε`, `∅` and the predicates, is compositional on unions, intersections,
xors, stars and complements, passes from a concatenation to its factors,
holds of every concatenation that `appendR` leaves alone, and fails on
loops. -/
structure NodeClosed (P : RE α → Prop) : Prop where
  eps : P .eps
  bot : P .bot
  pred : ∀ p, P (.pred p)
  union : ∀ x y, P (.union x y) ↔ P x ∧ P y
  inter : ∀ x y, P (.inter x y) ↔ P x ∧ P y
  xor : ∀ x y, P (.xor x y) ↔ P x ∧ P y
  star : ∀ x, P (.star x) ↔ P x
  compl : ∀ x, P (.compl x) ↔ P x
  concat : ∀ x y, P (.concat x y) → P x ∧ P y
  cat : ∀ x y, P x → P y → appendR x y = .concat x y → P (.concat x y)
  loop : ∀ x lo hi, ¬ P (.loop x lo hi)

theorem appendPre_pred_top_fullSeq :
    appendPre (.pred EBA.top : RE α) RE.fullSeq = some RE.dotPlus := by
  have hfs : (RE.fullSeq : RE α).isFullSeq = true := RE.isFullSeq_true_iff.mpr rfl
  have hfc : (RE.pred EBA.top : RE α).isFullChar = true := RE.isFullChar_true_iff.mpr rfl
  unfold appendPre
  rw [hfs, hfc]
  rfl

theorem appendR_pred_top_fullSeq :
    appendR (.pred EBA.top : RE α) RE.fullSeq = RE.dotPlus := by
  show (appendPre (.pred EBA.top : RE α) RE.fullSeq).getD _ = _
  rw [appendPre_pred_top_fullSeq, Option.getD_some]

theorem NodeClosed.fullSeq {P : RE α → Prop} (hP : NodeClosed P) : P RE.fullSeq :=
  (hP.star (.pred EBA.top)).mpr (hP.pred EBA.top)

/-- `Σ⁺ = Σ·Σ*` is the concatenation that `appendR` builds from `Σ` and `Σ*`. -/
theorem NodeClosed.dotPlus {P : RE α → Prop} (hP : NodeClosed P) : P RE.dotPlus :=
  hP.cat (.pred EBA.top) RE.fullSeq (hP.pred _) hP.fullSeq appendR_pred_top_fullSeq

theorem NodeClosed.notLoop {P : RE α → Prop} (hP : NodeClosed P) {a : RE α} (ha : P a) :
    ∀ x lo hi, a ≠ .loop x lo hi :=
  fun x lo hi he => hP.loop x lo hi (he ▸ ha)

theorem loopPair_eq_none {a : RE α} (ha : ∀ x lo hi, a ≠ .loop x lo hi) (b : RE α) :
    loopPair a b = none := by
  cases a with
  | loop x lo hi => exact absurd rfl (ha x lo hi)
  | _ => rfl

theorem loopIter_eq_none {a : RE α} (ha : ∀ x lo hi, a ≠ .loop x lo hi) (b : RE α) :
    loopIter a b = none := by
  cases a with
  | loop x lo hi => exact absurd rfl (ha x lo hi)
  | _ => rfl

/-- The loop merges of `mk_re_concat` need a loop on one side. -/
theorem loopMerge_eq_none {a b : RE α} (ha : ∀ x lo hi, a ≠ .loop x lo hi)
    (hb : ∀ x lo hi, b ≠ .loop x lo hi) : loopMerge a b = none := by
  rw [loopMerge, loopPair_eq_none ha, loopIter_eq_none ha, loopIter_eq_none hb, Option.none_or,
    Option.none_or]

/-! ### Union and intersection -/

/-- `merge_regex_sets` preserves a property that `test` passes to the parts,
`compose` builds, and `unit` has. -/
theorem mergeAux_P {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {compose : RE α → RE α → RE α} {unit : RE α}
    (htest : ∀ r x y, test r = some (x, y) → P r → P x ∧ P y)
    (hcomp : ∀ x y, P x → P y → P (compose x y)) (hunit : P unit) :
    ∀ n pre ar br, (∀ x ∈ pre, P x) → P ar → P br →
      P (mergeAux test compose unit n pre ar br) := by
  intro n
  induction n with
  | zero =>
    intro pre ar br hpre ha hb
    rw [mergeAux]
    exact composeResult_P hcomp pre _ hpre (hcomp ar br ha hb)
  | succ n ih =>
    intro pre ar br hpre ha hb
    have hcons : ∀ x, P x → ∀ y ∈ x :: pre, P y := fun x hx y hy =>
      (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hpre y)
    rw [mergeAux]
    split
    · exact composeResult_P hcomp pre ar hpre ha
    split
    · exact hunit
    split
    · rename_i a ar1 b br1 hta htb
      obtain ⟨hpa, hpar1⟩ := htest ar a ar1 hta ha
      obtain ⟨hpb, hpbr1⟩ := htest br b br1 htb hb
      split
      · exact hunit
      split
      · exact ih _ _ _ (hcons a hpa) hpar1 hpbr1
      · exact ih _ _ _ (hcons a hpa) hpar1 hb
      · exact ih _ _ _ (hcons b hpb) ha hpbr1
    · rename_i a ar1 hta _
      obtain ⟨hpa, hpar1⟩ := htest ar a ar1 hta ha
      split
      · exact hunit
      split
      · exact composeResult_P hcomp pre ar hpre ha
      · exact ih _ _ _ (hcons a hpa) hpar1 hb
      · exact composeResult_P hcomp _ ar (hcons br hb) ha
    · rename_i b br1 _ htb
      obtain ⟨hpb, hpbr1⟩ := htest br b br1 htb hb
      split
      · exact hunit
      split
      · exact composeResult_P hcomp pre br hpre hb
      · exact ih _ _ _ (hcons b hpb) hpbr1 ha
      · exact composeResult_P hcomp _ br (hcons ar ha) hb
    · split
      · exact composeResult_P hcomp _ br (hcons ar ha) hb
      · exact composeResult_P hcomp _ ar (hcons br hb) ha

theorem unionCompose_P {P : RE α → Prop} (hP : NodeClosed P) {x y : RE α} (hx : P x)
    (hy : P y) : P (unionCompose x y) := by
  unfold unionCompose
  split
  · exact hy
  split
  · exact hx
  · exact (hP.union x y).mpr ⟨hx, hy⟩

theorem interCompose_P {P : RE α → Prop} (hP : NodeClosed P) {x y : RE α} (hx : P x)
    (hy : P y) : P (interCompose x y) := by
  unfold interCompose
  split
  · exact hx
  split
  · exact hy
  · exact (hP.inter x y).mpr ⟨hx, hy⟩

theorem unionNorm_P {P : RE α → Prop} (hP : NodeClosed P) {r1 r2 : RE α} (h1 : P r1)
    (h2 : P r2) : P (unionNorm r1 r2) := by
  unfold unionNorm
  split
  · exact h1
  split
  · exact h2
  split
  · exact h1
  split
  · exact h2
  · unfold mergeRE
    exact mergeAux_P (P := P) (test := RE.asUnion) (compose := unionCompose)
      (unit := RE.fullSeq)
      (fun r x y h hr => by
        obtain rfl := RE.asUnion_eq_some_iff.mp h
        exact (hP.union x y).mp hr)
      (fun _ _ hx hy => unionCompose_P hP hx hy) hP.fullSeq _ [] r1 r2
      (fun _ h => absurd h List.not_mem_nil) h1 h2

theorem interCore_P {P : RE α → Prop} (hP : NodeClosed P) {r1 r2 : RE α} (h1 : P r1)
    (h2 : P r2) : P (interCore r1 r2) := by
  unfold interCore
  split
  · exact h1
  split
  · exact h2
  split
  · split
    · exact h1
    · exact hP.bot
  split
  · exact h2
  split
  · exact h1
  · unfold mergeRE
    exact mergeAux_P (P := P) (test := RE.asInter) (compose := interCompose) (unit := .bot)
      (fun r x y h hr => by
        obtain rfl := RE.asInter_eq_some_iff.mp h
        exact (hP.inter x y).mp hr)
      (fun _ _ hx hy => interCompose_P hP hx hy) hP.bot _ [] r1 r2
      (fun _ h => absurd h List.not_mem_nil) h1 h2

theorem interNorm_P {P : RE α → Prop} (hP : NodeClosed P) {r1 r2 : RE α} (h1 : P r1)
    (h2 : P r2) : P (interNorm r1 r2) := by
  unfold interNorm
  split
  · exact interCore_P hP h2 h1
  · exact interCore_P hP h1 h2

theorem ofPred_P {P : RE α → Prop} (hP : NodeClosed P) (p : α) : P (ofPred p : RE α) := by
  unfold ofPred
  split
  · exact hP.bot
  · exact hP.pred p

theorem unionR_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a) (hb : P b) :
    P (unionR a b) := by
  unfold unionR
  cases h : tryCollapseU a b with
  | some r =>
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ofPred_P hP p
  | none => exact unionNorm_P hP ha hb

theorem interR_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a) (hb : P b) :
    P (interR a b) := by
  unfold interR
  cases h : tryCollapseI a b with
  | some r =>
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ofPred_P hP p
  | none => exact interNorm_P hP ha hb

theorem complR_P {P : RE α → Prop} (hP : NodeClosed P) : ∀ r, P r → P (complR r) := by
  intro r
  induction r with
  | inter e1 e2 ih1 ih2 =>
    intro hr
    obtain ⟨h1, h2⟩ := (hP.inter e1 e2).mp hr
    rw [complR]
    exact unionR_P hP (ih1 h1) (ih2 h2)
  | union e1 e2 ih1 ih2 =>
    intro hr
    obtain ⟨h1, h2⟩ := (hP.union e1 e2).mp hr
    rw [complR]
    exact interR_P hP (ih1 h1) (ih2 h2)
  | bot =>
    intro _
    rw [complR]
    exact hP.fullSeq
  | compl e _ =>
    intro hr
    rw [complR]
    exact (hP.compl e).mp hr
  | eps =>
    intro _
    rw [complR]
    exact hP.dotPlus
  | star _ _ =>
    intro hr
    rw [complR]
    split
    · exact hP.bot
    · exact (hP.compl _).mpr hr
  | pred _ =>
    intro hr
    rw [complR]
    exact (hP.compl _).mpr hr
  | concat _ _ _ _ =>
    intro hr
    rw [complR]
    exact (hP.compl _).mpr hr
  | xor _ _ _ _ =>
    intro hr
    rw [complR]
    exact (hP.compl _).mpr hr
  | loop e lo hi _ =>
    intro hr
    exact absurd hr (hP.loop e lo hi)

/-! ### The derivative's union, intersection, complement and xor -/

theorem flatU_P {P : RE α → Prop} (hP : NodeClosed P) : ∀ r, P r → ∀ z ∈ flatU r, P z := by
  intro r
  induction r with
  | union x y ihx ihy =>
    intro hr z hz
    obtain ⟨hx, hy⟩ := (hP.union x y).mp hr
    rw [flatU, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ihx hx z hz
    · exact ihy hy z hz
  | _ =>
    intro hr z hz
    rw [flatU, List.mem_singleton] at hz
    subst hz
    exact hr

theorem foldl_unionR_P {P : RE α → Prop} (hP : NodeClosed P) :
    ∀ (rs : List (RE α)) (acc : RE α), P acc → (∀ x ∈ rs, P x) → P (rs.foldl unionR acc) := by
  intro rs
  induction rs with
  | nil =>
    intro acc hacc _
    exact hacc
  | cons r rs ih =>
    intro acc hacc hrs
    rw [List.foldl_cons]
    exact ih _ (unionR_P hP hacc (hrs r List.mem_cons_self))
      fun x hx => hrs x (List.mem_cons_of_mem _ hx)

theorem foldUnion_P {P : RE α → Prop} (hP : NodeClosed P) :
    ∀ S : List (RE α), (∀ x ∈ S, P x) → P (foldUnion S)
  | [], _ => hP.bot
  | r :: rs, h =>
    foldl_unionR_P hP rs r (h r List.mem_cons_self) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem unionD_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a) (hb : P b) :
    P (unionD a b) := by
  rcases unionD_cases a b with h | h | h | ⟨S, -, hS, h⟩
  · rw [h]
    exact ha
  · rw [h]
    exact hb
  · rw [h]
    exact hP.fullSeq
  · rw [h]
    refine foldUnion_P hP S fun x hx => ?_
    rcases List.mem_append.mp (hS x hx).1 with hx' | hx'
    · exact flatU_P hP a ha x hx'
    · exact flatU_P hP b hb x hx'

theorem interD_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a) (hb : P b) :
    P (interD a b) := by
  unfold interD
  split
  · exact ha
  split
  · exact hb
  split
  · exact hP.bot
  · exact interR_P hP ha hb

theorem complD_P {P : RE α → Prop} (hP : NodeClosed P) : ∀ r, P r → P (complD r) := by
  intro r
  induction r with
  | compl e _ =>
    intro hr
    rw [complD]
    exact (hP.compl e).mp hr
  | bot =>
    intro _
    rw [complD]
    exact hP.fullSeq
  | union x y ihx ihy =>
    intro hr
    obtain ⟨hx, hy⟩ := (hP.union x y).mp hr
    rw [complD]
    exact interD_P hP (ihx hx) (ihy hy)
  | inter x y ihx ihy =>
    intro hr
    obtain ⟨hx, hy⟩ := (hP.inter x y).mp hr
    rw [complD]
    exact unionD_P hP (ihx hx) (ihy hy)
  | _ =>
    intro hr
    rw [complD]
    exact complR_P hP _ hr

theorem smartXor0_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a)
    (hb : P b) : P (smartXor0 a b) := by
  unfold smartXor0
  split
  · exact hP.bot
  split
  · exact hb
  split
  · exact ha
  · exact (hP.xor a b).mpr ⟨ha, hb⟩

/-! ### Star -/

theorem starRAux_P {P : RE α → Prop} (hP : NodeClosed P) :
    ∀ n a, P a → P (starRAux n a) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    exact (hP.star a).mpr ha
  | succ n ih =>
    intro a ha
    rw [starRAux]
    split
    · exact ha
    split
    · exact hP.fullSeq
    split
    · exact hP.eps
    split
    · exact hP.eps
    split
    · exact hP.fullSeq
    split
    · rename_i b c hu
      obtain rfl := RE.asUnion_eq_some_iff.mp hu
      obtain ⟨hb, hc⟩ := (hP.union b c).mp ha
      split
      · rename_i b1 hb1
        obtain rfl := RE.asStarZ_eq_some hb1
        exact ih _ (unionR_P hP ((hP.star b1).mp hb) hc)
      · split
        · rename_i c1 hc1
          obtain rfl := RE.asStarZ_eq_some hc1
          exact ih _ (unionR_P hP hb ((hP.star c1).mp hc))
        · split
          · exact ih _ hc
          · split
            · exact ih _ hb
            · exact (hP.star _).mpr ha
    · split
      · rename_i b c hcat
        obtain rfl := RE.asConcat_eq_some hcat
        obtain ⟨hb, hc⟩ := hP.concat b c ha
        split
        · rename_i b1 c1 hb1 hc1
          obtain rfl := RE.asStarZ_eq_some hb1
          obtain rfl := RE.asStarZ_eq_some hc1
          exact ih _ (unionR_P hP ((hP.star b1).mp hb) ((hP.star c1).mp hc))
        · split
          · exact unionR_P hP hP.eps ha
          · exact (hP.star _).mpr ha
      · exact (hP.star _).mpr ha

theorem starR_P {P : RE α → Prop} (hP : NodeClosed P) {a : RE α} (ha : P a) : P (starR a) :=
  starRAux_P hP _ a ha

/-! ### Concatenation -/

/-- `Σ*·b` for a non-union `b`. Its raw fallback is `appendR`'s own result
on `Σ*` and `b`, so `cat` applies to it. -/
theorem appendFsLeaf_P {P : RE α → Prop} (hP : NodeClosed P) {b : RE α} (hb : P b)
    (he : appendFs b = appendFsLeaf b) : P (appendFsLeaf b) := by
  have hcat := (appendR_fullSeq b).trans he
  generalize hr : appendFsLeaf b = r at hcat ⊢
  unfold appendFsLeaf at hr
  split at hr
  · subst hr
    exact hP.fullSeq
  split at hr
  · subst hr
    exact hb
  split at hr
  · subst hr
    exact hb
  split at hr
  · subst hr
    exact hP.dotPlus
  · subst hr
    exact hP.cat _ _ hP.fullSeq hb hcat

theorem appendFs_P {P : RE α → Prop} (hP : NodeClosed P) : ∀ b, P b → P (appendFs b) := by
  intro b
  induction b with
  | union u1 u2 ih1 ih2 =>
    intro hb
    obtain ⟨h1, h2⟩ := (hP.union u1 u2).mp hb
    by_cases hn : null (RE.union u1 u2) = true
    · rw [appendFs, ite_eq_left hn]
      exact hP.fullSeq
    by_cases hs : (u1.startsWithFs || u2.startsWithFs) = true
    · rw [appendFs, ite_eq_right hn, ite_eq_left hs]
      exact unionNorm_P hP (ih1 h1) (ih2 h2)
    have he : appendFs (RE.union u1 u2) = appendFsLeaf (RE.union u1 u2) := by
      rw [appendFs, ite_eq_right hn, ite_eq_right hs]
    rw [he]
    exact appendFsLeaf_P hP hb he
  | _ =>
    intro hb
    rw [appendFs_of_not_union]
    · exact appendFsLeaf_P hP hb (appendFs_of_not_union fun _ _ hc => by cases hc)
    · intro _ _ hc
      cases hc

/-- Case analysis on one rule `if c then some x else y` of a partial rewrite.
Unlike `split`, it does not re-simplify the remaining rules. -/
theorem ite_some_elim {β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x r : β}
    {y : Option β} (hx : Q x) (hy : y = some r → Q r)
    (h : (if c then some x else y) = some r) : Q r := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    cases h
    exact hx
  · rw [ite_eq_right hc] at h
    exact hy h

theorem appendPre_P {P : RE α → Prop} (hP : NodeClosed P) {a b r : RE α} (ha : P a)
    (hb : P b) (h : appendPre a b = some r) : P r := by
  unfold appendPre at h
  refine ite_some_elim (appendFs_P hP b hb) (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim hP.dotPlus (fun h => ?_) h
  split at h
  · cases h
  · refine ite_some_elim ha (fun h => ?_) h
    split at h
    · exact ite_some_elim hb (fun h => by cases h) h
    · cases h

/-- `appendR` on a left operand that is neither a star nor a concatenation:
`appendPre`, else the raw node, which `appendR` leaves alone. -/
theorem appendR_P_base {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a)
    (hb : P b) (hs : ∀ a1, a ≠ .star a1) (hc : ∀ a1 a2, a ≠ .concat a1 a2) :
    P (appendR a b) := by
  have hm := loopMerge_eq_none (hP.notLoop ha) (hP.notLoop hb)
  rw [appendR_eq_getD hs hc, hm]
  cases hpre : appendPre a b with
  | some r => exact appendPre_P hP ha hb hpre
  | none =>
    refine hP.cat a b ha hb ?_
    rw [appendR_eq_getD hs hc, hpre, hm, Option.getD_none, Option.getD_none]

theorem appendR_P {P : RE α → Prop} (hP : NodeClosed P) :
    ∀ a b, P a → P b → P (appendR a b) := by
  intro a
  induction a with
  | star a1 ih =>
    intro b ha hb
    have ha1 := (hP.star a1).mp ha
    have hm := loopMerge_eq_none (hP.notLoop ha) (hP.notLoop hb)
    rw [appendR]
    cases hpre : appendPre (.star a1) b with
    | some r => exact appendPre_P hP ha hb hpre
    | none =>
      by_cases hc : (!a1.isFullChar && a1 == b) = true
      · rw [Option.getD_none, ite_eq_left hc]
        exact ih (.star a1) ha1 ha
      · rw [Option.getD_none, ite_eq_right hc, hm, Option.getD_none]
        refine hP.cat _ _ ha hb ?_
        rw [appendR, hpre, Option.getD_none, ite_eq_right hc, hm, Option.getD_none]
  | concat a1 a2 ih1 ih2 =>
    intro b ha hb
    obtain ⟨h1, h2⟩ := hP.concat a1 a2 ha
    have hm := loopMerge_eq_none (hP.notLoop ha) (hP.notLoop hb)
    rw [appendR]
    cases hpre : appendPre (.concat a1 a2) b with
    | some r => exact appendPre_P hP ha hb hpre
    | none =>
      rw [Option.getD_none, hm, Option.getD_none]
      by_cases hc : (a1.isFullChar && a2.isFullSeq) = true
      · rw [ite_eq_left hc]
        refine hP.cat _ _ ha hb ?_
        rw [appendR, hpre, Option.getD_none, hm, Option.getD_none, ite_eq_left hc]
      · rw [ite_eq_right hc]
        exact ih1 _ h1 (ih2 b h2 hb)
  | _ =>
    intro b ha hb
    exact appendR_P_base hP ha hb (fun _ h => by cases h) (fun _ _ h => by cases h)

theorem derivConcatL_P {P : RE α → Prop} (hP : NodeClosed P) {d t : RE α} (hd : P d)
    (ht : P t) : P (derivConcatL d t) := by
  unfold derivConcatL
  split
  · exact hd
  split
  · exact ht
  · exact appendR_P hP d t hd ht

/-! ### Leaf cleaning -/

theorem cleanLeaf_P {P : RE α → Prop} (hP : NodeClosed P) :
    ∀ r : RE α, r.loopFree = true → P (cleanLeaf r) := by
  intro r
  induction r with
  | union x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := loopFree_union.mp h
    rw [cleanLeaf]
    exact unionD_P hP (ihx hx) (ihy hy)
  | inter x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := loopFree_inter.mp h
    rw [cleanLeaf]
    exact interD_P hP (ihx hx) (ihy hy)
  | xor x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := loopFree_xor.mp h
    rw [cleanLeaf]
    exact smartXor0_P hP (ihx hx) (ihy hy)
  | concat x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := loopFree_concat.mp h
    rw [cleanLeaf]
    exact appendR_P hP _ _ (ihx hx) (ihy hy)
  | compl _ ih =>
    intro h
    rw [cleanLeaf]
    exact complD_P hP _ (ih h)
  | star _ ih =>
    intro h
    rw [cleanLeaf]
    exact starR_P hP (ih h)
  | loop _ _ _ _ =>
    intro h
    exact absurd h loopFree_loop
  | eps =>
    intro _
    exact hP.eps
  | bot =>
    intro _
    exact hP.bot
  | pred p =>
    intro _
    exact hP.pred p

/-! ## The two instances -/

/-- Concat-local stability: every concatenation node is a fixpoint of
`appendR`, and no loop occurs. -/
def RE.CLS : RE α → Prop
  | .eps | .bot | .pred _ => True
  | .union x y | .inter x y | .xor x y => x.CLS ∧ y.CLS
  | .star x | .compl x => x.CLS
  | .concat x y => appendR x y = .concat x y ∧ x.CLS ∧ y.CLS
  | .loop .. => False

theorem nodeClosed_CLS : NodeClosed (RE.CLS (α := α)) where
  eps := trivial
  bot := trivial
  pred _ := trivial
  union _ _ := Iff.rfl
  inter _ _ := Iff.rfl
  xor _ _ := Iff.rfl
  star _ := Iff.rfl
  compl _ := Iff.rfl
  concat _ _ h := And.right h
  cat _ _ hx hy he := ⟨he, hx, hy⟩
  loop _ _ _ h := h

theorem nodeClosed_loopFree : NodeClosed (fun r : RE α => r.loopFree = true) where
  eps := rfl
  bot := rfl
  pred _ := rfl
  union _ _ := loopFree_union
  inter _ _ := loopFree_inter
  xor _ _ := loopFree_xor
  star _ := Iff.rfl
  compl _ := Iff.rfl
  concat _ _ h := loopFree_concat.mp h
  cat _ _ hx hy _ := loopFree_concat.mpr ⟨hx, hy⟩
  loop _ _ _ := loopFree_loop

theorem CLS_loopFree : ∀ {r : RE α}, r.CLS → r.loopFree = true := by
  intro r
  induction r with
  | eps =>
    intro _
    rfl
  | bot =>
    intro _
    rfl
  | pred _ =>
    intro _
    rfl
  | union _ _ ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := h
    exact loopFree_union.mpr ⟨ihx hx, ihy hy⟩
  | inter _ _ ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := h
    exact loopFree_inter.mpr ⟨ihx hx, ihy hy⟩
  | xor _ _ ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := h
    exact loopFree_xor.mpr ⟨ihx hx, ihy hy⟩
  | concat _ _ ihx ihy =>
    intro h
    obtain ⟨-, hx, hy⟩ := h
    exact loopFree_concat.mpr ⟨ihx hx, ihy hy⟩
  | star _ ih =>
    intro h
    exact ih h
  | compl _ ih =>
    intro h
    exact ih h
  | loop _ _ _ _ =>
    intro h
    exact (h : False).elim

/-! ## The derivative's leaves and the cofactor targets -/

/-- One derivative step keeps the leaves loop-free. -/
theorem derivLeavesOp_loopFree {lam : RE α → List (RE α)}
    (hlam : ∀ r : RE α, r.loopFree = true → ∀ x ∈ lam r, x.loopFree = true) :
    ∀ r : RE α, r.loopFree = true → ∀ x ∈ derivLeavesOp lam r, x.loopFree = true := by
  have hL := nodeClosed_loopFree (α := α)
  intro r h x hx
  cases r with
  | pred _ =>
    rw [derivLeavesOp, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  | concat r1 r2 =>
    obtain ⟨h1, h2⟩ := loopFree_concat.mp h
    have hmap : ∀ y ∈ (lam r1).map (derivConcatL · r2), y.loopFree = true := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      exact derivConcatL_P hL (hlam r1 h1 d hd) h2
    rw [derivLeavesOp] at hx
    split at hx
    · exact hlam _ (appendR_P hL r1 r2 h1 h2) x hx
    split at hx
    · rcases mem_pairs.mp hx with rfl | ⟨a, ha, b, hb, rfl | rfl⟩
      · rfl
      · exact unionD_P hL (hmap a ha) (hlam r2 h2 b hb)
      · exact unionD_P hL (hlam r2 h2 b hb) (hmap a ha)
    · exact hmap x hx
  | union r1 r2 =>
    obtain ⟨h1, h2⟩ := loopFree_union.mp h
    rw [derivLeavesOp] at hx
    rcases mem_pairs.mp hx with rfl | ⟨a, ha, b, hb, rfl | rfl⟩
    · rfl
    · exact unionD_P hL (hlam r1 h1 a ha) (hlam r2 h2 b hb)
    · exact unionD_P hL (hlam r2 h2 b hb) (hlam r1 h1 a ha)
  | xor r1 r2 =>
    obtain ⟨h1, h2⟩ := loopFree_xor.mp h
    rw [derivLeavesOp] at hx
    rcases mem_pairs.mp hx with rfl | ⟨a, ha, b, hb, rfl | rfl⟩
    · rfl
    · exact smartXor0_P hL (hlam r1 h1 a ha) (hlam r2 h2 b hb)
    · exact smartXor0_P hL (hlam r2 h2 b hb) (hlam r1 h1 a ha)
  | inter r1 r2 =>
    obtain ⟨h1, h2⟩ := loopFree_inter.mp h
    rw [derivLeavesOp] at hx
    rcases mem_pairs.mp hx with rfl | ⟨a, ha, b, hb, rfl | rfl⟩
    · rfl
    · exact interD_P hL (hlam r1 h1 a ha) (hlam r2 h2 b hb)
    · exact interD_P hL (hlam r2 h2 b hb) (hlam r1 h1 a ha)
  | compl r1 =>
    rw [derivLeavesOp, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hL.fullSeq
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact complD_P hL d (hlam r1 h d hd)
  | star r1 =>
    rw [derivLeavesOp] at hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact derivConcatL_P hL (hlam r1 h d hd) (starR_P hL (a := r1) h)
  | loop _ _ _ => exact absurd h loopFree_loop
  | eps =>
    rw [derivLeavesOp, List.mem_singleton] at hx
    subst hx
    rfl
  | bot =>
    rw [derivLeavesOp, List.mem_singleton] at hx
    subst hx
    rfl

theorem derivLeaves_loopFree :
    ∀ (n : Nat) (r : RE α), r.loopFree = true → ∀ x ∈ derivLeaves n r, x.loopFree = true := by
  intro n
  induction n with
  | zero =>
    intro r h x hx
    rw [derivLeaves] at hx
    exact sderLeaves_loopFree r h x hx
  | succ n ih =>
    intro r h x hx
    rw [derivLeaves, derivLeavesCore] at hx
    split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      rfl
    split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      rfl
    split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      rfl
    · exact derivLeavesOp_loopFree ih r h x hx

theorem mem_cofTargets {r x : RE α} (hx : x ∈ cofTargets r) :
    ∃ l ∈ derivLeaves 512 r, cleanLeaf l = x :=
  List.mem_map.mp (List.mem_filter.mp hx).1

/-- Every `NodeClosed` property holds of the cofactor targets of a loop-free
regex. -/
theorem cofTargets_P {P : RE α → Prop} (hP : NodeClosed P) {r : RE α}
    (hr : r.loopFree = true) : ∀ x ∈ cofTargets r, P x := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_cofTargets hx
  exact cleanLeaf_P hP l (derivLeaves_loopFree 512 r hr l hl)

theorem cofTargets_CLS {r : RE α} (hr : r.loopFree = true) : ∀ x ∈ cofTargets r, x.CLS :=
  cofTargets_P nodeClosed_CLS hr

theorem cofTargets_loopFree {r : RE α} (hr : r.loopFree = true) :
    ∀ x ∈ cofTargets r, x.loopFree = true :=
  cofTargets_P nodeClosed_loopFree hr

/-- On a concat-locally stable concatenation, `derivLeavesOp` does not
re-associate. -/
theorem derivLeavesOp_concat_of_CLS (lam : RE α → List (RE α)) {r1 r2 : RE α}
    (h : (RE.concat r1 r2).CLS) :
    derivLeavesOp lam (.concat r1 r2) =
      if null r1 then pairs unionD ((lam r1).map (derivConcatL · r2)) (lam r2)
      else (lam r1).map (derivConcatL · r2) := by
  have hn : ¬ (r1.asConcat.isSome ∧ appendR r1 r2 ≠ .concat r1 r2) :=
    fun hc => hc.2 (And.left h)
  rw [derivLeavesOp, ite_eq_right hn]

end Closed

end Z3SeqProofs
