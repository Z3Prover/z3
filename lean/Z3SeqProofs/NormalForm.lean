import Z3SeqProofs.ClosureFinite
import Z3SeqProofs.LoopRules

/-
Finiteness of the cofactor closure, part 2: what the smart constructors
preserve.

Each smart constructor of `SeqRewriter.lean` and `SmartDerivative.lean`
returns one of its arguments, a sub-term of one, a constant, a raw node over
such results, or the result of another smart constructor, and only the
merges (`mergeRE`) build unions and intersections. So a property that holds
of the constants, passes to the operands of unions and intersections and
survives the merges, is compositional on the other raw nodes, holds of every
concatenation that `appendR` leaves alone, and fails on loops (`NodeClosed`)
is preserved by all of them (`unionR_P`, `appendR_P`, `cleanLeaf_P`, ...).
Three such properties matter:

* loop-freeness (`nodeClosed_loopFree`): every leaf of the derivative of a
  loop-free regex is loop-free (`derivLeaves_loopFree`);
* concat-local stability `RE.CLS` (`nodeClosed_CLS`): every concatenation
  node is a fixpoint of `appendR`;
* sorted chains `RE.SSC` (`nodeClosed_SSC`): the operands of every union
  (intersection) chain are sorted strictly by `keyLt`, so none repeats
  (`SSC_chainU_nodup`).

Hence the cofactor targets of a loop-free regex are loop-free and in the
normal form `RE.NF`, concat-locally stable with sorted chains
(`cofTargets_loopFree`, `cofTargets_NF`), and on such a concatenation
`derivLeavesOp` never re-associates (`derivLeavesOp_concat_of_CLS`).

So on a concat-locally stable regex the derivative engine descends only into
operands, its fuel only has to cover the depth `RE.depth` of the regex
(`derivLeaves_fuel`), and up to Z3's depth limit of 512 the cofactor targets
are the cleaned leaves of the structural recursion `derivLeavesS`
(`derivLeavesS_eq`, `cofTargets_eq_S`).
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

/-! ### Chains -/

/-- A regex is the regex under its outer complement, or the complement of
it. -/
theorem RE.stripCompl_cases (a : RE α) : a.stripCompl = a ∨ a = .compl a.stripCompl := by
  cases a with
  | compl _ => exact .inr rfl
  | _ => exact .inl rfl

/-- Two regexes under the same outer complement are equal or complements of
each other. -/
theorem eq_or_areComplements_of_stripCompl [DecidableEq α] {a b : RE α}
    (h : a.stripCompl = b.stripCompl) : a = b ∨ RE.areComplements a b = true := by
  rw [RE.areComplements_true_iff]
  rcases RE.stripCompl_cases a with ha | ha <;> rcases RE.stripCompl_cases b with hb | hb
  · exact .inl (ha.symm.trans (h.trans hb))
  · exact .inr (.inr (hb.trans (congrArg RE.compl (h.symm.trans ha))))
  · exact .inr (.inl (ha.trans (congrArg RE.compl (h.trans hb))))
  · exact .inl (ha.trans ((congrArg RE.compl h).trans hb.symm))

/-- The operands of a union chain `x₁ ∪ (x₂ ∪ (⋯ ∪ xₙ))`. Unlike `flatU`, it
does not flatten the left operands. -/
def chainU : RE α → List (RE α)
  | .union x y => x :: chainU y
  | .eps => [.eps]
  | .bot => [.bot]
  | .pred p => [.pred p]
  | .inter x y => [.inter x y]
  | .concat x y => [.concat x y]
  | .star x => [.star x]
  | .compl x => [.compl x]
  | .xor x y => [.xor x y]
  | .loop x lo hi => [.loop x lo hi]

/-- The operands of an intersection chain `x₁ ∩ (x₂ ∩ (⋯ ∩ xₙ))`. -/
def chainI : RE α → List (RE α)
  | .inter x y => x :: chainI y
  | .eps => [.eps]
  | .bot => [.bot]
  | .pred p => [.pred p]
  | .union x y => [.union x y]
  | .concat x y => [.concat x y]
  | .star x => [.star x]
  | .compl x => [.compl x]
  | .xor x y => [.xor x y]
  | .loop x lo hi => [.loop x lo hi]

theorem chainU_of_asUnion_none {r : RE α} (h : r.asUnion = none) : chainU r = [r] := by
  cases r with
  | union _ _ => cases h
  | _ => rfl

theorem chainI_of_asInter_none {r : RE α} (h : r.asInter = none) : chainI r = [r] := by
  cases r with
  | inter _ _ => cases h
  | _ => rfl

theorem flatU_of_asUnion_none {r : RE α} (h : r.asUnion = none) : flatU r = [r] := by
  cases r with
  | union _ _ => cases h
  | _ => rfl

end Plain

/-! ## Sorted chains

`merge_regex_sets` builds a union (intersection) as a right-nested chain
`x₁ ∪ (x₂ ∪ (⋯ ∪ xₙ))` of operands that are not unions (intersections),
sorted by `cmpRE`. An operand and its complement collapse the chain to the
unit, so the order is strict on the regexes under an outer complement
(`keyLt`), and no operand repeats. -/

section Chains
variable [TotalOrder (RE α)]

/-- The strict order of the operands of a merged chain: by the regex under
an outer complement. -/
def keyLt (x y : RE α) : Prop :=
  TotalOrder.le x.stripCompl y.stripCompl ∧ x.stripCompl ≠ y.stripCompl

theorem keyLt_trans {x y z : RE α} (hxy : keyLt x y) (hyz : keyLt y z) : keyLt x z := by
  obtain ⟨h1, -⟩ := hxy
  obtain ⟨h2, h2'⟩ := hyz
  refine ⟨TotalOrder.le_trans h1 h2, fun he => h2' (TotalOrder.le_antisymm h2 ?_)⟩
  rw [← he]
  exact h1

theorem keyLt_irrefl (x : RE α) : ¬ keyLt x x := fun h => And.right h rfl

theorem ne_of_keyLt {x y : RE α} (h : keyLt x y) : x ≠ y := by
  rintro rfl
  exact keyLt_irrefl x h

/-- Below the least operand of a chain is below the whole chain. -/
theorem keyLt_cons {x a : RE α} {l : List (RE α)} (hxa : keyLt x a)
    (hl : ∀ z ∈ l, keyLt a z) : ∀ z ∈ a :: l, keyLt x z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxa
  · exact keyLt_trans hxa (hl z hz)

theorem keyLt_single {x y : RE α} (h : keyLt x y) : ∀ z ∈ [y], keyLt x z :=
  keyLt_cons h fun _ hz => absurd hz List.not_mem_nil

/-- Sorted chains: the operands of every union (intersection) chain are not
unions (intersections) and are sorted strictly by `keyLt`, and no loop
occurs. -/
def RE.SSC : RE α → Prop
  | .eps | .bot | .pred _ => True
  | .union x y => x.SSC ∧ y.SSC ∧ x.asUnion = none ∧ ∀ z ∈ chainU y, keyLt x z
  | .inter x y => x.SSC ∧ y.SSC ∧ x.asInter = none ∧ ∀ z ∈ chainI y, keyLt x z
  | .xor x y | .concat x y => x.SSC ∧ y.SSC
  | .star x | .compl x => x.SSC
  | .loop .. => False

theorem SSC_chainU_pairwise {r : RE α} (h : r.SSC) : (chainU r).Pairwise keyLt := by
  induction r with
  | union x y _ ihy =>
    rw [chainU]
    exact .cons h.2.2.2 (ihy h.2.1)
  | _ => exact .cons (fun _ h => absurd h List.not_mem_nil) .nil

theorem SSC_chainI_pairwise {r : RE α} (h : r.SSC) : (chainI r).Pairwise keyLt := by
  induction r with
  | inter x y _ ihy =>
    rw [chainI]
    exact .cons h.2.2.2 (ihy h.2.1)
  | _ => exact .cons (fun _ h => absurd h List.not_mem_nil) .nil

/-- No operand of a union chain with sorted chains repeats. -/
theorem SSC_chainU_nodup {r : RE α} (h : r.SSC) : (chainU r).Nodup :=
  (SSC_chainU_pairwise h).imp ne_of_keyLt

theorem SSC_chainI_nodup {r : RE α} (h : r.SSC) : (chainI r).Nodup :=
  (SSC_chainI_pairwise h).imp ne_of_keyLt

/-- With sorted chains, `flatU` is the union chain. -/
theorem SSC_flatU {r : RE α} (h : r.SSC) : flatU r = chainU r := by
  induction r with
  | union x y _ ihy =>
    obtain ⟨-, hy, hx, -⟩ := h
    rw [flatU, chainU, ihy hy, flatU_of_asUnion_none hx, List.singleton_append]
  | _ => rfl

/-! ### The merge keeps chains sorted -/

/-- The prefix of `merge_regex_sets`, the most recent operand first: its
operands have `P`, are not split by `test`, and decrease. -/
def MergePre (P : RE α → Prop) (test : RE α → Option (RE α × RE α)) (pre : List (RE α)) :
    Prop :=
  (∀ p ∈ pre, P p ∧ test p = none) ∧ pre.Pairwise (fun p q => keyLt q p)

/-- Every operand of the prefix is below every regex of `l`. -/
def KeyBelow (pre l : List (RE α)) : Prop := ∀ p ∈ pre, ∀ z ∈ l, keyLt p z

theorem MergePre.nil {P : RE α → Prop} {test : RE α → Option (RE α × RE α)} :
    MergePre P test [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩

theorem MergePre.push {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {pre : List (RE α)} {x : RE α} (h : MergePre P test pre) (hx : P x) (ht : test x = none)
    (hb : ∀ p ∈ pre, keyLt p x) : MergePre P test (x :: pre) := by
  refine ⟨fun p hp => ?_, .cons hb h.2⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨hx, ht⟩
  · exact h.1 p hp

theorem MergePre.pop {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {pre : List (RE α)} {x : RE α} (h : MergePre P test (x :: pre)) : MergePre P test pre :=
  ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp), (List.pairwise_cons.mp h.2).2⟩

theorem KeyBelow.nil (l : List (RE α)) : KeyBelow [] l :=
  fun _ h => absurd h List.not_mem_nil

theorem KeyBelow.head {pre l : List (RE α)} {a : RE α} (h : KeyBelow pre (a :: l)) :
    ∀ p ∈ pre, keyLt p a :=
  fun p hp => h p hp a List.mem_cons_self

theorem KeyBelow.tail {pre l : List (RE α)} {a : RE α} (h : KeyBelow pre (a :: l)) :
    KeyBelow pre l :=
  fun p hp z hz => h p hp z (List.mem_cons_of_mem _ hz)

theorem KeyBelow.push {pre l : List (RE α)} {x : RE α} (h : KeyBelow pre l)
    (hx : ∀ z ∈ l, keyLt x z) : KeyBelow (x :: pre) l := by
  intro p hp z hz
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx z hz
  · exact h p hp z hz

/-- What the sortedness of `merge_regex_sets` needs of `test`, `compose`
and the unit `u`, along the chains `E`: `test` splits a chain into its least
operand and the rest, and `compose` puts an operand below a chain in front
of it, or absorbs one into the other. -/
structure ChainSpec (P : RE α → Prop) (test : RE α → Option (RE α × RE α))
    (E : RE α → List (RE α)) (compose : RE α → RE α → RE α) (u : RE α) : Prop where
  elems_some : ∀ {r x y}, test r = some (x, y) → E r = x :: E y
  elems_none : ∀ {r}, test r = none → E r = [r]
  head : ∀ {r x y}, test r = some (x, y) → P r →
    P x ∧ P y ∧ test x = none ∧ ∀ z ∈ E y, keyLt x z
  size : ∀ {r x y}, test r = some (x, y) → x.size + y.size < r.size
  comp : ∀ {x y}, P x → P y → test x = none → (∀ z ∈ E y, keyLt x z) →
    P (compose x y) ∧ ∀ z ∈ E (compose x y), z = x ∨ z ∈ E y
  unit : P u

/-- Composing a decreasing prefix onto a chain above it keeps `P`. -/
theorem composeResult_sorted {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {E : RE α → List (RE α)} {compose : RE α → RE α → RE α} {u : RE α}
    (hS : ChainSpec P test E compose u) :
    ∀ pre s, P s → MergePre P test pre → KeyBelow pre (E s) →
      P (composeResult compose pre s)
  | [], _, hs, _, _ => hs
  | p :: pre, s, hs, hpre, hb => by
    obtain ⟨hp, htp⟩ := hpre.1 p List.mem_cons_self
    obtain ⟨hc, hcE⟩ := hS.comp hp hs htp (hb p List.mem_cons_self)
    rw [composeResult]
    refine composeResult_sorted hS pre (compose p s) hc hpre.pop fun q hq z hz => ?_
    rcases hcE z hz with rfl | hz
    · exact (List.pairwise_cons.mp hpre.2).1 q hq
    · exact hb q (List.mem_cons_of_mem _ hq) z hz

end Chains

/-! ## Properties closed under the smart constructors -/

section Closed
variable [DecidableEq α] [TotalOrder (RE α)]

/-- A property of regexes that every smart constructor preserves: it holds
of `ε`, `∅` and the predicates, passes from a union or an intersection to its
operands, survives the merges of `merge_regex_sets`, is compositional on xors,
stars and complements, passes from a concatenation to its factors, holds of
every concatenation that `appendR` leaves alone, and fails on loops. The
merges are the only place where unions and intersections are built, so
`P` may constrain how they are built (`nodeClosed_SSC`). -/
structure NodeClosed (P : RE α → Prop) : Prop where
  eps : P .eps
  bot : P .bot
  pred : ∀ p, P (.pred p)
  union : ∀ x y, P (.union x y) → P x ∧ P y
  inter : ∀ x y, P (.inter x y) → P x ∧ P y
  mergeU : ∀ r1 r2, P r1 → P r2 → P (mergeRE RE.asUnion unionCompose RE.fullSeq r1 r2)
  mergeI : ∀ r1 r2, P r1 → P r2 → P (mergeRE RE.asInter interCompose .bot r1 r2)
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

/-! ### Union and intersection normalization -/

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

omit [TotalOrder (RE α)] in
theorem unionCompose_P {P : RE α → Prop} (hu : ∀ x y, P x → P y → P (.union x y)) {x y : RE α}
    (hx : P x) (hy : P y) : P (unionCompose x y) := by
  unfold unionCompose
  split
  · exact hy
  split
  · exact hx
  · exact hu x y hx hy

omit [TotalOrder (RE α)] in
theorem interCompose_P {P : RE α → Prop} (hi : ∀ x y, P x → P y → P (.inter x y)) {x y : RE α}
    (hx : P x) (hy : P y) : P (interCompose x y) := by
  unfold interCompose
  split
  · exact hx
  split
  · exact hy
  · exact hi x y hx hy

/-- A property that is compositional on unions survives the union merge. -/
theorem mergeRE_union_P {P : RE α → Prop} (hu : ∀ x y, P (.union x y) ↔ P x ∧ P y)
    (hfs : P RE.fullSeq) (r1 r2 : RE α) (h1 : P r1) (h2 : P r2) :
    P (mergeRE RE.asUnion unionCompose RE.fullSeq r1 r2) := by
  unfold mergeRE
  exact mergeAux_P (P := P) (test := RE.asUnion) (compose := unionCompose)
    (unit := RE.fullSeq)
    (fun r x y h hr => by
      obtain rfl := RE.asUnion_eq_some_iff.mp h
      exact (hu x y).mp hr)
    (fun _ _ hx hy => unionCompose_P (fun x y hx hy => (hu x y).mpr ⟨hx, hy⟩) hx hy) hfs
    _ [] r1 r2 (fun _ h => absurd h List.not_mem_nil) h1 h2

/-- A property that is compositional on intersections survives the
intersection merge. -/
theorem mergeRE_inter_P {P : RE α → Prop} (hi : ∀ x y, P (.inter x y) ↔ P x ∧ P y)
    (hb : P .bot) (r1 r2 : RE α) (h1 : P r1) (h2 : P r2) :
    P (mergeRE RE.asInter interCompose .bot r1 r2) := by
  unfold mergeRE
  exact mergeAux_P (P := P) (test := RE.asInter) (compose := interCompose) (unit := .bot)
    (fun r x y h hr => by
      obtain rfl := RE.asInter_eq_some_iff.mp h
      exact (hi x y).mp hr)
    (fun _ _ hx hy => interCompose_P (fun x y hx hy => (hi x y).mpr ⟨hx, hy⟩) hx hy) hb
    _ [] r1 r2 (fun _ h => absurd h List.not_mem_nil) h1 h2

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
  · exact hP.mergeU r1 r2 h1 h2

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
  · exact hP.mergeI r1 r2 h1 h2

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
      obtain ⟨hb, hc⟩ := hP.union b c ha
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

/-! ### Intersection and complement -/

/-- Without loops a class repetition is a star or a bare class. -/
theorem classRep_bounds {P : RE α → Prop} (hP : NodeClosed P) {r : RE α} (hr : P r)
    {p : α} {lo : Nat} {hi : Option Nat} (h : r.classRep? = some (p, lo, hi)) :
    (lo = 0 ∧ hi = none) ∨ (lo = 1 ∧ hi = some 1) := by
  unfold RE.classRep? at h
  split at h
  · exact absurd hr (hP.loop _ _ _)
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .inr ⟨rfl, rfl⟩

theorem interR_P {P : RE α → Prop} (hP : NodeClosed P) {a b : RE α} (ha : P a) (hb : P b) :
    P (interR a b) := by
  unfold interR loopInter
  split
  · rename_i p l h q k u hx hy
    -- Two stars give a star. A bare class on either side fixes the length at one.
    rcases classRep_bounds hP ha hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases classRep_bounds hP hb hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold ofPred
      split
      · exact hP.eps
      · exact starR_P hP (hP.pred _)
    all_goals
      unfold ofPred
      split
      · exact hP.bot
      · exact hP.pred _
  · exact interNorm_P hP ha hb

theorem complR_P {P : RE α → Prop} (hP : NodeClosed P) : ∀ r, P r → P (complR r) := by
  intro r
  induction r with
  | inter e1 e2 ih1 ih2 =>
    intro hr
    obtain ⟨h1, h2⟩ := hP.inter e1 e2 hr
    rw [complR]
    exact unionR_P hP (ih1 h1) (ih2 h2)
  | union e1 e2 ih1 ih2 =>
    intro hr
    obtain ⟨h1, h2⟩ := hP.union e1 e2 hr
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
    obtain ⟨hx, hy⟩ := hP.union x y hr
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
    obtain ⟨hx, hy⟩ := hP.union x y hr
    rw [complD]
    exact interD_P hP (ihx hx) (ihy hy)
  | inter x y ihx ihy =>
    intro hr
    obtain ⟨hx, hy⟩ := hP.inter x y hr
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
    obtain ⟨h1, h2⟩ := hP.union u1 u2 hb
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
  union _ _ h := h
  inter _ _ h := h
  mergeU := mergeRE_union_P (fun _ _ => Iff.rfl) trivial
  mergeI := mergeRE_inter_P (fun _ _ => Iff.rfl) trivial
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
  union _ _ := loopFree_union.mp
  inter _ _ := loopFree_inter.mp
  mergeU := mergeRE_union_P (fun _ _ => loopFree_union) rfl
  mergeI := mergeRE_inter_P (fun _ _ => loopFree_inter) rfl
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

/-! ### Sorted chains -/

/-- `cmpRE` puts a regex first that is neither equal to the other one nor
its complement only if its key is smaller. -/
theorem keyLt_of_cmpRE_lt {a b : RE α} (h : cmpRE a b = .lt)
    (hc : ¬ RE.areComplements a b = true) : keyLt a b := by
  unfold cmpRE at h
  split at h
  · cases h
  rename_i hne
  split at h
  · rename_i hle
    refine ⟨hle, fun he => ?_⟩
    rcases eq_or_areComplements_of_stripCompl he with he | he
    · exact hne he
    · exact hc he
  · cases h

theorem keyLt_of_cmpRE_gt {a b : RE α} (h : cmpRE a b = .gt) : keyLt b a := by
  unfold cmpRE at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hnle
  refine ⟨(TotalOrder.le_total a.stripCompl b.stripCompl).resolve_left hnle,
    fun he => hnle ?_⟩
  rw [he]
  exact TotalOrder.le_refl _

theorem keyLt_of_cmpRE_ne_lt {a b : RE α} (h : ¬ cmpRE a b = .lt) (hne : a ≠ b) :
    keyLt b a := by
  cases hc : cmpRE a b with
  | eq => exact absurd (cmpRE_eq hc) hne
  | lt => exact absurd hc h
  | gt => exact keyLt_of_cmpRE_gt hc

/-- `merge_regex_sets` keeps chains sorted: merging two chains above a
decreasing prefix composes a sorted chain. Each step removes a node, so the
fuel does not run out. -/
theorem mergeAux_sorted {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {E : RE α → List (RE α)} {compose : RE α → RE α → RE α} {u : RE α}
    (hS : ChainSpec P test E compose u) :
    ∀ n pre ar br, ar.size + br.size ≤ n + 1 → P ar → P br → MergePre P test pre →
      KeyBelow pre (E ar) → KeyBelow pre (E br) →
        P (mergeAux test compose u n pre ar br) := by
  intro n
  induction n with
  | zero =>
    intro pre ar br hn _ _ _ _ _
    have := RE.size_pos ar
    have := RE.size_pos br
    exfalso
    omega
  | succ n ih =>
    intro pre ar br hn ha hb hpre hba hbb
    rw [mergeAux]
    split
    · exact composeResult_sorted hS pre ar ha hpre hba
    rename_i hne
    split
    · exact hS.unit
    rename_i hnc
    split
    · rename_i a ar1 b br1 hta htb
      obtain ⟨hpa, hpar1, htna, hlta⟩ := hS.head hta ha
      obtain ⟨hpb, hpbr1, htnb, hltb⟩ := hS.head htb hb
      have hsa := hS.size hta
      have hsb := hS.size htb
      have hEa := hS.elems_some hta
      have hEb := hS.elems_some htb
      have hba' : KeyBelow pre (a :: E ar1) := hEa ▸ hba
      have hbb' : KeyBelow pre (b :: E br1) := hEb ▸ hbb
      split
      · exact hS.unit
      rename_i hcab
      split
      · rename_i he
        obtain rfl := cmpRE_eq he
        exact ih _ _ _ (by omega) hpar1 hpbr1 (hpre.push hpa htna hba'.head)
          (hba'.tail.push hlta) (hbb'.tail.push hltb)
      · rename_i hlt
        have hk := keyLt_of_cmpRE_lt hlt hcab
        refine ih _ _ _ (by omega) hpar1 hb (hpre.push hpa htna hba'.head)
          (hba'.tail.push hlta) (hbb.push ?_)
        rw [hEb]
        exact keyLt_cons hk hltb
      · rename_i hgt
        have hk := keyLt_of_cmpRE_gt hgt
        refine ih _ _ _ (by omega) ha hpbr1 (hpre.push hpb htnb hbb'.head) (hba.push ?_)
          (hbb'.tail.push hltb)
        rw [hEa]
        exact keyLt_cons hk hlta
    · rename_i a ar1 hta htb
      obtain ⟨hpa, hpar1, htna, hlta⟩ := hS.head hta ha
      have hsa := hS.size hta
      have hEa := hS.elems_some hta
      have hba' : KeyBelow pre (a :: E ar1) := hEa ▸ hba
      have hbr : ∀ p ∈ pre, keyLt p br := (hS.elems_none htb ▸ hbb : KeyBelow pre [br]).head
      split
      · exact hS.unit
      rename_i hcab
      split
      · exact composeResult_sorted hS pre ar ha hpre hba
      · rename_i hlt
        have hk := keyLt_of_cmpRE_lt hlt hcab
        refine ih _ _ _ (by omega) hpar1 hb (hpre.push hpa htna hba'.head)
          (hba'.tail.push hlta) (hbb.push ?_)
        rw [hS.elems_none htb]
        exact keyLt_single hk
      · rename_i hgt
        have hk := keyLt_of_cmpRE_gt hgt
        refine composeResult_sorted hS _ ar ha (hpre.push hb htb hbr) (hba.push ?_)
        rw [hEa]
        exact keyLt_cons hk hlta
    · rename_i b br1 hta htb
      obtain ⟨hpb, hpbr1, htnb, hltb⟩ := hS.head htb hb
      have hsb := hS.size htb
      have hEb := hS.elems_some htb
      have hbb' : KeyBelow pre (b :: E br1) := hEb ▸ hbb
      have har : ∀ p ∈ pre, keyLt p ar := (hS.elems_none hta ▸ hba : KeyBelow pre [ar]).head
      split
      · exact hS.unit
      rename_i hcba
      split
      · exact composeResult_sorted hS pre br hb hpre hbb
      · rename_i hlt
        have hk := keyLt_of_cmpRE_lt hlt hcba
        refine ih _ _ _ (by omega) hpbr1 ha (hpre.push hpb htnb hbb'.head)
          (hbb'.tail.push hltb) (hba.push ?_)
        rw [hS.elems_none hta]
        exact keyLt_single hk
      · rename_i hgt
        have hk := keyLt_of_cmpRE_gt hgt
        refine composeResult_sorted hS _ br hb (hpre.push ha hta har) (hbb.push ?_)
        rw [hEb]
        exact keyLt_cons hk hltb
    · rename_i hta htb
      have har : ∀ p ∈ pre, keyLt p ar := (hS.elems_none hta ▸ hba : KeyBelow pre [ar]).head
      have hbr : ∀ p ∈ pre, keyLt p br := (hS.elems_none htb ▸ hbb : KeyBelow pre [br]).head
      split
      · rename_i hlt
        have hk := keyLt_of_cmpRE_lt hlt hnc
        refine composeResult_sorted hS _ br hb (hpre.push ha hta har) (hbb.push ?_)
        rw [hS.elems_none htb]
        exact keyLt_single hk
      · rename_i hlt
        have hk := keyLt_of_cmpRE_ne_lt hlt hne
        refine composeResult_sorted hS _ ar ha (hpre.push hb htb hbr) (hba.push ?_)
        rw [hS.elems_none hta]
        exact keyLt_single hk

theorem mergeRE_sorted {P : RE α → Prop} {test : RE α → Option (RE α × RE α)}
    {E : RE α → List (RE α)} {compose : RE α → RE α → RE α} {u : RE α}
    (hS : ChainSpec P test E compose u) {r1 r2 : RE α} (h1 : P r1) (h2 : P r2) :
    P (mergeRE test compose u r1 r2) := by
  unfold mergeRE
  exact mergeAux_sorted hS _ [] r1 r2 (Nat.le_succ _) h1 h2 MergePre.nil (KeyBelow.nil _)
    (KeyBelow.nil _)

theorem unionCompose_sorted {x y : RE α} (hx : x.SSC) (hy : y.SSC) (hxn : x.asUnion = none)
    (hlt : ∀ z ∈ chainU y, keyLt x z) :
    (unionCompose x y).SSC ∧ ∀ z ∈ chainU (unionCompose x y), z = x ∨ z ∈ chainU y := by
  unfold unionCompose
  split
  · exact ⟨hy, fun _ hz => .inr hz⟩
  split
  · refine ⟨hx, fun z hz => .inl ?_⟩
    rw [chainU_of_asUnion_none hxn, List.mem_singleton] at hz
    exact hz
  · refine ⟨⟨hx, hy, hxn, hlt⟩, fun z hz => ?_⟩
    rw [chainU, List.mem_cons] at hz
    exact hz

theorem interCompose_sorted {x y : RE α} (hx : x.SSC) (hy : y.SSC) (hxn : x.asInter = none)
    (hlt : ∀ z ∈ chainI y, keyLt x z) :
    (interCompose x y).SSC ∧ ∀ z ∈ chainI (interCompose x y), z = x ∨ z ∈ chainI y := by
  unfold interCompose
  split
  · refine ⟨hx, fun z hz => .inl ?_⟩
    rw [chainI_of_asInter_none hxn, List.mem_singleton] at hz
    exact hz
  split
  · exact ⟨hy, fun _ hz => .inr hz⟩
  · refine ⟨⟨hx, hy, hxn, hlt⟩, fun z hz => ?_⟩
    rw [chainI, List.mem_cons] at hz
    exact hz

theorem chainSpec_union :
    ChainSpec (RE.SSC (α := α)) RE.asUnion chainU unionCompose RE.fullSeq where
  elems_some h := by
    obtain rfl := RE.asUnion_eq_some_iff.mp h
    rfl
  elems_none h := chainU_of_asUnion_none h
  head h hr := by
    obtain rfl := RE.asUnion_eq_some_iff.mp h
    exact hr
  size h := by
    obtain rfl := RE.asUnion_eq_some_iff.mp h
    exact Nat.lt_succ_self _
  comp hx hy hxn hlt := unionCompose_sorted hx hy hxn hlt
  unit := trivial

theorem chainSpec_inter :
    ChainSpec (RE.SSC (α := α)) RE.asInter chainI interCompose .bot where
  elems_some h := by
    obtain rfl := RE.asInter_eq_some_iff.mp h
    rfl
  elems_none h := chainI_of_asInter_none h
  head h hr := by
    obtain rfl := RE.asInter_eq_some_iff.mp h
    exact hr
  size h := by
    obtain rfl := RE.asInter_eq_some_iff.mp h
    exact Nat.lt_succ_self _
  comp hx hy hxn hlt := interCompose_sorted hx hy hxn hlt
  unit := trivial

theorem nodeClosed_SSC : NodeClosed (RE.SSC (α := α)) where
  eps := trivial
  bot := trivial
  pred _ := trivial
  union _ _ h := ⟨And.left h, And.left (And.right h)⟩
  inter _ _ h := ⟨And.left h, And.left (And.right h)⟩
  mergeU _ _ h1 h2 := mergeRE_sorted chainSpec_union h1 h2
  mergeI _ _ h1 h2 := mergeRE_sorted chainSpec_inter h1 h2
  xor _ _ := Iff.rfl
  star _ := Iff.rfl
  compl _ := Iff.rfl
  concat _ _ h := h
  cat _ _ hx hy _ := ⟨hx, hy⟩
  loop _ _ _ h := h

/-- Two `NodeClosed` properties hold together. -/
theorem NodeClosed.and {P Q : RE α → Prop} (hP : NodeClosed P) (hQ : NodeClosed Q) :
    NodeClosed (fun r => P r ∧ Q r) where
  eps := ⟨hP.eps, hQ.eps⟩
  bot := ⟨hP.bot, hQ.bot⟩
  pred p := ⟨hP.pred p, hQ.pred p⟩
  union x y h :=
    have hp := hP.union x y h.1
    have hq := hQ.union x y h.2
    ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩
  inter x y h :=
    have hp := hP.inter x y h.1
    have hq := hQ.inter x y h.2
    ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩
  mergeU r1 r2 h1 h2 := ⟨hP.mergeU r1 r2 h1.1 h2.1, hQ.mergeU r1 r2 h1.2 h2.2⟩
  mergeI r1 r2 h1 h2 := ⟨hP.mergeI r1 r2 h1.1 h2.1, hQ.mergeI r1 r2 h1.2 h2.2⟩
  xor x y :=
    ⟨fun h => ⟨⟨((hP.xor x y).mp h.1).1, ((hQ.xor x y).mp h.2).1⟩,
        ((hP.xor x y).mp h.1).2, ((hQ.xor x y).mp h.2).2⟩,
      fun h => ⟨(hP.xor x y).mpr ⟨h.1.1, h.2.1⟩, (hQ.xor x y).mpr ⟨h.1.2, h.2.2⟩⟩⟩
  star x := and_congr (hP.star x) (hQ.star x)
  compl x := and_congr (hP.compl x) (hQ.compl x)
  concat x y h :=
    have hp := hP.concat x y h.1
    have hq := hQ.concat x y h.2
    ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩
  cat x y hx hy he := ⟨hP.cat x y hx.1 hy.1 he, hQ.cat x y hx.2 hy.2 he⟩
  loop x lo hi h := hP.loop x lo hi h.1

/-- The normal form of the cofactor targets: concat-locally stable, with
sorted chains. -/
def RE.NF (r : RE α) : Prop := r.CLS ∧ r.SSC

theorem nodeClosed_NF : NodeClosed (RE.NF (α := α)) :=
  nodeClosed_CLS.and nodeClosed_SSC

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

theorem cofTargets_SSC {r : RE α} (hr : r.loopFree = true) : ∀ x ∈ cofTargets r, x.SSC :=
  cofTargets_P nodeClosed_SSC hr

/-- The cofactor targets of a loop-free regex are in normal form. -/
theorem cofTargets_NF {r : RE α} (hr : r.loopFree = true) : ∀ x ∈ cofTargets r, x.NF :=
  cofTargets_P nodeClosed_NF hr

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

/-! ## Fuel

`deriveRec` spends one unit of fuel per node on its way down, and on a
concat-locally stable regex it descends only into operands
(`derivLeavesOp_concat_of_CLS`). So the fuel `RE.depth r` suffices, and
every larger fuel gives the same leaves (`derivLeaves_fuel`): the leaves of a
concat-locally stable regex of depth at most 512 are those of the structural
recursion `derivLeavesS` (`derivLeavesS_eq`, `cofTargets_eq_S`). This is also
when Z3's `derive_rec`, which returns a stuck derivative once `m_depth`
reaches `m_max_depth = 512`, never gets stuck. -/

/-- The depth of a regex; atoms have depth 1. -/
def RE.depth : RE α → Nat
  | .eps | .bot | .pred _ => 1
  | .union x y | .inter x y | .xor x y | .concat x y => max x.depth y.depth + 1
  | .star x | .compl x => x.depth + 1
  | .loop x _ _ => x.depth + 1

theorem RE.depth_pos (r : RE α) : 0 < r.depth := by
  cases r <;> exact Nat.succ_pos _

section Fuel
variable [DecidableEq α] [TotalOrder (RE α)]

/-- On a concat-locally stable regex, `derivLeavesOp` reads `lam` only on
operands. -/
theorem derivLeavesOp_congr {lam1 lam2 : RE α → List (RE α)} {r : RE α} (hr : r.CLS)
    (h : ∀ s : RE α, s.CLS → s.depth < r.depth → lam1 s = lam2 s) :
    derivLeavesOp lam1 r = derivLeavesOp lam2 r := by
  have hl : ∀ x y : RE α, x.depth < max x.depth y.depth + 1 :=
    fun _ _ => Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hr' : ∀ x y : RE α, y.depth < max x.depth y.depth + 1 :=
    fun _ _ => Nat.lt_succ_of_le (Nat.le_max_right _ _)
  cases r with
  | concat r1 r2 =>
    have hc : appendR r1 r2 = .concat r1 r2 ∧ r1.CLS ∧ r2.CLS := hr
    rw [derivLeavesOp_concat_of_CLS lam1 hr, derivLeavesOp_concat_of_CLS lam2 hr,
      h r1 hc.2.1 (hl r1 r2), h r2 hc.2.2 (hr' r1 r2)]
  | union r1 r2 =>
    have hc : r1.CLS ∧ r2.CLS := hr
    rw [derivLeavesOp, derivLeavesOp, h r1 hc.1 (hl r1 r2), h r2 hc.2 (hr' r1 r2)]
  | inter r1 r2 =>
    have hc : r1.CLS ∧ r2.CLS := hr
    rw [derivLeavesOp, derivLeavesOp, h r1 hc.1 (hl r1 r2), h r2 hc.2 (hr' r1 r2)]
  | xor r1 r2 =>
    have hc : r1.CLS ∧ r2.CLS := hr
    rw [derivLeavesOp, derivLeavesOp, h r1 hc.1 (hl r1 r2), h r2 hc.2 (hr' r1 r2)]
  | star r1 => rw [derivLeavesOp, derivLeavesOp, h r1 hr (Nat.lt_succ_self _)]
  | compl r1 => rw [derivLeavesOp, derivLeavesOp, h r1 hr (Nat.lt_succ_self _)]
  | loop _ _ _ => exact (hr : False).elim
  | pred _ => rfl
  | eps => rfl
  | bot => rfl

theorem derivLeavesCore_congr {lam1 lam2 : RE α → List (RE α)} {r : RE α} (hr : r.CLS)
    (h : ∀ s : RE α, s.CLS → s.depth < r.depth → lam1 s = lam2 s) :
    derivLeavesCore lam1 r = derivLeavesCore lam2 r := by
  unfold derivLeavesCore
  rw [derivLeavesOp_congr hr h]

/-- On a concat-locally stable regex, every fuel from its depth on gives the
same leaves. -/
theorem derivLeaves_fuel : ∀ (d : Nat) {r : RE α} {n : Nat}, r.CLS → r.depth ≤ d →
    r.depth ≤ n → derivLeaves n r = derivLeaves r.depth r := by
  intro d
  induction d with
  | zero =>
    intro r _ _ hd _
    exact absurd hd (Nat.not_le_of_gt r.depth_pos)
  | succ d ih =>
    intro r n hr hd hn
    have hp := r.depth_pos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, r.depth = e + 1 := ⟨r.depth - 1, by omega⟩
    rw [he, derivLeaves, derivLeaves]
    refine derivLeavesCore_congr hr fun s hs hsd => ?_
    exact (ih (n := m) hs (by omega) (by omega)).trans
      (ih (n := e) hs (by omega) (by omega)).symm

/-- The leaves of the derivative with just enough fuel. -/
def derivLeavesS (r : RE α) : List (RE α) := derivLeaves r.depth r

theorem derivLeaves_eq_S {r : RE α} (hr : r.CLS) {n : Nat} (hn : r.depth ≤ n) :
    derivLeaves n r = derivLeavesS r :=
  derivLeaves_fuel r.depth hr (Nat.le_refl _) hn

/-- On a concat-locally stable regex, `derivLeavesS` unfolds as a structural
recursion: one step of the derivative engine over `derivLeavesS` of the
operands. -/
theorem derivLeavesS_eq {r : RE α} (hr : r.CLS) :
    derivLeavesS r = derivLeavesCore derivLeavesS r := by
  have hp := r.depth_pos
  obtain ⟨e, he⟩ : ∃ e, r.depth = e + 1 := ⟨r.depth - 1, by omega⟩
  rw [derivLeavesS, he, derivLeaves]
  refine derivLeavesCore_congr hr fun s hs hsd => ?_
  exact derivLeaves_eq_S hs (by omega)

/-- The cofactor targets of a concat-locally stable regex of depth at most
512 are the cleaned leaves of `derivLeavesS`, other than `∅`. -/
theorem cofTargets_eq_S {r : RE α} (hr : r.CLS) (hd : r.depth ≤ 512) :
    cofTargets r = ((derivLeavesS r).map cleanLeaf).filter fun s => !s.isEmpty := by
  rw [cofTargets, derivLeaves_eq_S hr hd]

end Fuel

end Z3SeqProofs
