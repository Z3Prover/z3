import Z3SeqProofs.FramesP

/-
Finiteness of the cofactor closure, part 5: the union constructors on classes of atoms.

The derivative combines the leaves of the operands of a union with `unionD` (`mk_union_core`):
it flattens both operands, drops `∅` and the atoms that another atom contains (`unionSet`), and
folds the rest with `unionBase` (`mk_union_base`), which collapses two character classes into one
(`tryCollapseU`, `try_collapse_re_union`) or else merges the sorted chains (`unionNorm`,
`mk_regex_union_normalize`). Cleaning a leaf rebuilds every union of it with `unionD` again.

So the union atoms of a target come from the union atoms of the leaves, together with `Σ*`,
`∅` and the classes `ofPred p` built by the collapse. A class `A` of atoms is *union closed*
over a list of predicates `Q` (`UnionClosed`) if it contains `Σ*`, `∅` and `ofPred p` for every
`p ∈ Q`, the class of each of its atoms is in `Q`, and `Q` is closed under `sup`. Then every
derivative union constructor keeps all union atoms in `A` (`GR`): `GR_unionNorm`, `GR_unionBase`,
`GR_foldUnion`, `GR_unionD` and `GR_pairs`, the last for the leaves of a union.

The atoms whose cleaned forms have all their union atoms in `A`, with their classes in `Q`
(`Cleaned`), are union closed if `A` is (`UnionClosed.cleaned`), and a leaf whose atoms are
`Cleaned` cleans to a regex whose atoms are in `A` (`GR_cleanLeaf`). The good atoms of the
frames invariant are union closed if `Q` contains `∅` and the classes of the sub-terms of
`r0` and is closed under `sup` (`unionClosed_goodAP`).

`Σ*` in front of a union (`appendFs`, `mk_re_append`) is `Σ*` if the union is nullable.
Otherwise it distributes over the chain while the first atom left starts with `Σ*`, or only two
are left and the second one does, and leaves `Σ*·V` for the rest `V` where it stops
(`mk_re_concat`). On the head `W` of a solo frame this keeps the union atoms in the solo
classes (`SoloAtoms`, `SoloOK.atoms_appendFs`). If all atoms of `W` start with `Σ*`, those of
the result are `Σ*` or atoms of `W` (`GR_appendFs_startsFs`). If all are flat, every atom the
distribution reaches stays flat, since `Σ*` joins its prefix (`flatA_fullSeq_concat`), and a
rest `V` becomes the nested atom `Σ*·V` after atoms that all start with `Σ*`
(`appendFs_soloAtoms`). A constant `c` becomes the frame `[Σ*, c]`, read off a sub-term of
`r0` below the level of the frame (`HasLow`). The atom that lets the distribution proceed
provides one: it starts with `Σ*` and is not nullable, so it is not a constant.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Union atoms -/

/-- Every union atom of `x` has `A`. -/
def GR (A : RE α → Prop) (x : RE α) : Prop := ∀ z ∈ flatU x, A z

theorem GR_union {A : RE α → Prop} {x y : RE α} : GR A (.union x y) ↔ GR A x ∧ GR A y := by
  unfold GR
  rw [flatU]
  constructor
  · intro h
    exact ⟨fun z hz => h z (List.mem_append_left _ hz),
      fun z hz => h z (List.mem_append_right _ hz)⟩
  · intro ⟨hx, hy⟩ z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hx z hz
    · exact hy z hz

/-- The union atoms are not unions. -/
theorem asUnion_of_mem_flatU {x z : RE α} (hz : z ∈ flatU x) : z.asUnion = none := by
  induction x with
  | union a b iha ihb =>
    rw [flatU, List.mem_append] at hz
    exact hz.elim iha ihb
  | _ =>
    rw [flatU, List.mem_singleton] at hz
    subst hz
    rfl

theorem GR_of_asUnion_none {A : RE α → Prop} {x : RE α} (h : x.asUnion = none) :
    GR A x ↔ A x := by
  unfold GR
  rw [flatU_of_asUnion_none h]
  constructor
  · intro h'
    exact h' x List.mem_cons_self
  · intro h' z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact h'

/-- A union atom has `GR A` iff it has `A`. -/
theorem GR_atom {A : RE α → Prop} {x z : RE α} (hz : z ∈ flatU x) : GR A z ↔ A z :=
  GR_of_asUnion_none (asUnion_of_mem_flatU hz)

theorem GR.mono {A B : RE α → Prop} (hAB : ∀ z, A z → B z) {x : RE α} (hx : GR A x) :
    GR B x :=
  fun z hz => hAB z (hx z hz)

theorem GR.and {A B : RE α → Prop} {x : RE α} (hA : GR A x) (hB : GR B x) :
    GR (fun z => A z ∧ B z) x :=
  fun z hz => ⟨hA z hz, hB z hz⟩

theorem GR_fullSeq_of {A : RE α → Prop} (hfs : A RE.fullSeq) : GR A RE.fullSeq :=
  (GR_of_asUnion_none rfl).mpr hfs

/-! ## Union-closed classes -/

section Closed
variable [DecidableEq α]

/-- The class of `z`, if it has one, is in `Q`. -/
def RangeIn (Q : List α) (z : RE α) : Prop := ∀ p, z.rangeOf? = some p → p ∈ Q

/-- A class of union atoms that the union constructors keep, over the predicates `Q`: it
contains `Σ*`, `∅` and the class atom `ofPred p` of every `p ∈ Q` (`cls`), the class of each
of its atoms is in `Q`, and `Q` is closed under `sup`. -/
structure UnionClosed (A : RE α → Prop) (Q : List α) : Prop where
  fullSeq : A RE.fullSeq
  bot : A .bot
  range : ∀ z, A z → z.asUnion = none → RangeIn Q z
  sup : ∀ p ∈ Q, ∀ q ∈ Q, EBA.sup p q ∈ Q
  cls : ∀ p ∈ Q, A (ofPred p)

theorem ofPred_asUnion (p : α) : (ofPred p : RE α).asUnion = none := by
  unfold ofPred
  split <;> rfl

variable {A : RE α → Prop} {Q : List α}

theorem rangeIn_ofPred {p : α} (hp : p ∈ Q) (hbot : EBA.bot ∈ Q) : RangeIn Q (ofPred p) := by
  intro q hq
  unfold ofPred at hq
  split at hq
  · cases hq
    exact hbot
  · cases hq
    exact hp

theorem UnionClosed.bot_mem (hA : UnionClosed A Q) : EBA.bot ∈ Q :=
  hA.range .bot hA.bot rfl EBA.bot rfl

theorem UnionClosed.GR_fullSeq (hA : UnionClosed A Q) : GR A RE.fullSeq :=
  GR_fullSeq_of hA.fullSeq

theorem UnionClosed.GR_bot (hA : UnionClosed A Q) : GR A .bot :=
  (GR_of_asUnion_none rfl).mpr hA.bot

theorem UnionClosed.GR_ofPred (hA : UnionClosed A Q) {p : α} (hp : p ∈ Q) :
    GR A (ofPred p) :=
  (GR_of_asUnion_none (ofPred_asUnion p)).mpr (hA.cls p hp)

/-- The class of a regex whose union atoms have `A` is in `Q`. -/
theorem UnionClosed.rangeIn (hA : UnionClosed A Q) : ∀ {x : RE α}, GR A x → RangeIn Q x := by
  intro x
  induction x with
  | union a b iha ihb =>
    intro hx p hp
    obtain ⟨ha, hb⟩ := GR_union.mp hx
    rw [RE.rangeOf?] at hp
    obtain ⟨pa, pb, h1, h2, rfl⟩ := optMap2_eq_some hp
    exact hA.sup pa (iha ha pa h1) pb (ihb hb pb h2)
  | _ =>
    intro hx
    exact hA.range _ ((GR_of_asUnion_none rfl).mp hx) rfl

theorem UnionClosed.and {B : RE α → Prop} (hA : UnionClosed A Q) (hB : UnionClosed B Q) :
    UnionClosed (fun z => A z ∧ B z) Q where
  fullSeq := ⟨hA.fullSeq, hB.fullSeq⟩
  bot := ⟨hA.bot, hB.bot⟩
  range z hz := hA.range z hz.1
  sup := hA.sup
  cls p hp := ⟨hA.cls p hp, hB.cls p hp⟩

end Closed

/-! ## The union constructors -/

section Constructors
variable [DecidableEq α] [TotalOrder (RE α)] {A : RE α → Prop} {Q : List α}

/-- The merge of two sorted chains: its atoms are atoms of the operands, or `Σ*` when an atom
meets its complement. -/
theorem GR_mergeU (hfs : A RE.fullSeq) {r1 r2 : RE α} (h1 : GR A r1) (h2 : GR A r2) :
    GR A (mergeRE RE.asUnion unionCompose RE.fullSeq r1 r2) :=
  mergeRE_union_P (P := GR A) (fun _ _ => GR_union) (GR_fullSeq_of hfs) r1 r2 h1 h2

/-- `mk_regex_union_normalize`: it needs only `Σ*` in `A`. -/
theorem GR_unionNorm (hfs : A RE.fullSeq) {r1 r2 : RE α} (h1 : GR A r1) (h2 : GR A r2) :
    GR A (unionNorm r1 r2) := by
  unfold unionNorm
  split
  · exact h1
  split
  · exact h2
  split
  · exact h1
  split
  · exact h2
  · exact GR_mergeU hfs h1 h2

/-- `mk_union_base`: a collapsed class is in `Q`, since the classes of both operands are. -/
theorem UnionClosed.GR_unionBase (hA : UnionClosed A Q) {a b : RE α} (ha : GR A a)
    (hb : GR A b) : GR A (unionBase a b) := by
  unfold unionBase
  cases h : tryCollapseU a b with
  | some r =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨pa, pb, h1, h2, rfl⟩ := optMap2_eq_some hp
    exact hA.GR_ofPred (hA.sup pa (hA.rangeIn ha pa h1) pb (hA.rangeIn hb pb h2))
  | none => exact GR_unionNorm hA.fullSeq ha hb

theorem UnionClosed.GR_foldl (hA : UnionClosed A Q) :
    ∀ (rs : List (RE α)) (acc : RE α), GR A acc → (∀ x ∈ rs, GR A x) →
      GR A (rs.foldl unionBase acc) := by
  intro rs
  induction rs with
  | nil =>
    intro acc hacc _
    exact hacc
  | cons r rs ih =>
    intro acc hacc hrs
    rw [List.foldl_cons]
    exact ih _ (hA.GR_unionBase hacc (hrs r List.mem_cons_self))
      fun x hx => hrs x (List.mem_cons_of_mem _ hx)

theorem UnionClosed.GR_foldUnion (hA : UnionClosed A Q) :
    ∀ S : List (RE α), (∀ x ∈ S, GR A x) → GR A (foldUnion S)
  | [], _ => hA.GR_bot
  | r :: rs, h =>
    hA.GR_foldl rs r (h r List.mem_cons_self) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `mk_union_core`: its atoms are atoms of the operands, `Σ*`, `∅` or collapsed classes. -/
theorem UnionClosed.GR_unionD (hA : UnionClosed A Q) {a b : RE α} (ha : GR A a)
    (hb : GR A b) : GR A (unionD a b) := by
  rcases unionD_cases a b with h | h | h | ⟨S, -, hS, h⟩
  · rw [h]
    exact ha
  · rw [h]
    exact hb
  · rw [h]
    exact hA.GR_fullSeq
  · rw [h]
    refine hA.GR_foldUnion S fun x hx => ?_
    rcases List.mem_append.mp (hS x hx).1 with hx' | hx'
    · exact (GR_atom hx').mpr (ha x hx')
    · exact (GR_atom hx').mpr (hb x hx')

/-- The leaves of a union: `∅` and the unions of a leaf of one operand with a leaf of the
other. -/
theorem UnionClosed.GR_pairs (hA : UnionClosed A Q) {X Y : List (RE α)}
    (hX : ∀ x ∈ X, GR A x) (hY : ∀ y ∈ Y, GR A y) : ∀ s ∈ pairs unionD X Y, GR A s := by
  intro s hs
  rcases mem_pairs.mp hs with rfl | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact hA.GR_bot
  · exact hA.GR_unionD (hX a ha) (hY b hb)
  · exact hA.GR_unionD (hY b hb) (hX a ha)

/-! ## Cleaned atoms -/

theorem starR_fullChar : starR (.pred EBA.top : RE α) = RE.fullSeq := by
  have h : (RE.pred EBA.top : RE α).isFullChar = true := RE.isFullChar_true_iff.mpr rfl
  show starRAux (0 + 1) (.pred EBA.top) = RE.fullSeq
  rw [starRAux]
  simp [RE.isStar, h]

theorem cleanLeaf_fullSeq : cleanLeaf (RE.fullSeq : RE α) = RE.fullSeq := by
  show cleanLeaf (.star (.pred EBA.top)) = RE.fullSeq
  rw [cleanLeaf, cleanLeaf, starR_fullChar]

theorem cleanLeaf_ofPred (p : α) : cleanLeaf (ofPred p : RE α) = ofPred p := by
  unfold ofPred
  split <;> rfl

/-- The atoms whose cleaned forms have all their union atoms in `A`, and whose classes are
in `Q`. -/
def Cleaned (A : RE α → Prop) (Q : List α) (z : RE α) : Prop :=
  GR A (cleanLeaf z) ∧ RangeIn Q z

theorem UnionClosed.cleaned (hA : UnionClosed A Q) : UnionClosed (Cleaned A Q) Q where
  fullSeq := ⟨by rw [cleanLeaf_fullSeq]; exact hA.GR_fullSeq, fun _ h => by cases h⟩
  bot := ⟨hA.GR_bot, fun _ h => by cases h; exact hA.bot_mem⟩
  range _ hz _ := hz.2
  sup := hA.sup
  cls p hp := ⟨by rw [cleanLeaf_ofPred]; exact hA.GR_ofPred hp, rangeIn_ofPred hp hA.bot_mem⟩

/-- `clean_leaf` rebuilds every union with `mk_union_core`: a regex whose union atoms clean
to regexes with atoms in `A` cleans to a regex with atoms in `A`. -/
theorem UnionClosed.GR_cleanLeaf (hA : UnionClosed A Q) :
    ∀ {x : RE α}, (∀ z ∈ flatU x, GR A (cleanLeaf z)) → GR A (cleanLeaf x) := by
  intro x
  induction x with
  | union a b iha ihb =>
    intro h
    rw [cleanLeaf]
    rw [flatU] at h
    exact hA.GR_unionD (iha fun z hz => h z (List.mem_append_left _ hz))
      (ihb fun z hz => h z (List.mem_append_right _ hz))
  | _ =>
    intro h
    exact h _ List.mem_cons_self

theorem UnionClosed.GR_cleanLeaf_of_cleaned (hA : UnionClosed A Q) {x : RE α}
    (hx : GR (Cleaned A Q) x) : GR A (cleanLeaf x) :=
  hA.GR_cleanLeaf fun z hz => (hx z hz).1

end Constructors

/-! ## The good atoms are union closed -/

section Good
variable [DecidableEq α]

/-- The hypotheses on the predicates of the constants: `Q` contains `∅`'s class and the
classes of the sub-terms of `r0`, and is closed under `sup`. -/
structure QHyp (r0 : RE α) (Q : List α) : Prop where
  sub : ∀ g ∈ r0.subterms, RangeIn Q g
  bot : EBA.bot ∈ Q
  sup : ∀ p ∈ Q, ∀ q ∈ Q, EBA.sup p q ∈ Q

omit [DecidableEq α] in
theorem rangeIn_fcList {Q : List α} (hbot : EBA.bot ∈ Q) {z : RE α} (hz : z ∈ fcList Q) :
    RangeIn Q z := by
  intro p hp
  simp only [fcList, List.mem_cons, List.mem_map] at hz
  rcases hz with rfl | rfl | rfl | rfl | ⟨q, hq, rfl⟩
  · cases hp
    exact hbot
  · cases hp
  · cases hp
  · cases hp
  · cases hp
    exact hq

theorem ofPred_mem_fcList {Q : List α} {p : α} (hp : p ∈ Q) : (ofPred p : RE α) ∈ fcList Q := by
  unfold ofPred
  split
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))))

/-- A non-union regex with a class is its own spine. -/
theorem spine_of_rangeOf {z : RE α} (hz : z.asUnion = none) {p : α}
    (hp : z.rangeOf? = some p) : spine z = [z] := by
  cases z with
  | union _ _ => cases hz
  | concat _ _ => cases hp
  | star _ => cases hp
  | compl _ => cases hp
  | xor _ _ => cases hp
  | loop _ _ _ => cases hp
  | _ => rfl

/-- The class of a good atom is in `Q`: it is a constant, a sub-term of `r0`, or a front
head, whose atoms are good below a lower level. -/
theorem goodAP_rangeIn {r0 : RE α} {Q : List α} (hQ : QHyp r0 Q) :
    ∀ (lim : Nat) {z : RE α}, GoodAP r0 Q lim z → z.asUnion = none → RangeIn Q z := by
  intro lim
  induction lim using Nat.strongRecOn with
  | _ lim ih =>
    intro z hz hu p hp
    rcases hz with hc | hF
    · exact rangeIn_fcList hQ.bot hc p hp
    rw [spine_of_rangeOf hu hp] at hF
    rcases hF.mem z List.mem_cons_self with hs | hc | hW | ⟨h, hh, hd⟩
    · exact hQ.sub z hs p hp
    · exact rangeIn_fcList hQ.bot hc p hp
    · obtain ⟨a, b, rfl⟩ := hW.1
      cases hu
    · have hzz : z ∈ flatU z := by
        rw [flatU_of_asUnion_none hu]
        exact List.mem_cons_self
      by_cases hc : z ∈ fcList Q
      · exact rangeIn_fcList hQ.bot hc p hp
      · exact ih h hh (.inr (hd z hzz hc)) hu p hp

theorem unionClosed_goodAP {r0 : RE α} {Q : List α} (hQ : QHyp r0 Q) (lim : Nat) :
    UnionClosed (GoodAP r0 Q lim) Q where
  fullSeq := .inl (fullSeq_mem_fcList Q)
  bot := .inl List.mem_cons_self
  range _ hz hu := goodAP_rangeIn hQ lim hz hu
  sup := hQ.sup
  cls _ hp := .inl (ofPred_mem_fcList hp)

end Good

/-! ## `Σ*` and spines -/

/-- `r0` has a sub-term below the level `h`. -/
def HasLow (r0 : RE α) (h : Nat) : Prop := ∃ g ∈ r0.subterms, g.height < h

section Starts
variable [DecidableEq α]

theorem fullSeq_startsFs : (RE.fullSeq : RE α).startsWithFs = true := by
  simp [RE.startsWithFs, RE.fullSeq, RE.isFullSeq]

theorem fullSeq_concat_startsFs (a : RE α) : (RE.concat RE.fullSeq a).startsWithFs = true := by
  simp [RE.startsWithFs, RE.asConcat, RE.isFullChar, RE.fullSeq, RE.isFullSeq]

/-- A regex that starts with `Σ*` is not a union. -/
theorem asUnion_of_startsFs {a : RE α} (h : a.startsWithFs = true) : a.asUnion = none := by
  cases a with
  | union _ _ => simp [RE.startsWithFs, RE.isFullSeq, RE.asConcat] at h
  | _ => rfl

theorem spine_fullSeq_concat (a : RE α) :
    spine (.concat RE.fullSeq a) = RE.fullSeq :: spine a := by
  simp [spine, RE.isFullChar, RE.fullSeq]

/-- A constant is its own spine. -/
theorem spine_of_mem_fcList {Q : List α} {c : RE α} (hc : c ∈ fcList Q) : spine c = [c] := by
  simp only [fcList, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | rfl | rfl | rfl | ⟨q, -, rfl⟩
  · rfl
  · rfl
  · rfl
  · simp [spine, RE.dotPlus, RE.isFullChar, RE.isFullSeq, RE.fullSeq]
  · rfl

/-- A regex whose spine is `Σ*` followed by more starts with `Σ*`. -/
theorem startsWithFs_of_spine {a y : RE α} {l : List (RE α)}
    (h : spine a = RE.fullSeq :: y :: l) : a.startsWithFs = true := by
  cases a with
  | concat x z =>
    rw [spine] at h
    split at h
    · simp at h
    · obtain ⟨rfl, -⟩ := List.cons.inj h
      exact fullSeq_concat_startsFs z
  | _ => simp [spine] at h

/-- `Σ*` is the only constant that starts with `Σ*`, and it is nullable. -/
theorem not_mem_fcList_of_startsFs {Q : List α} {a : RE α} (hs : a.startsWithFs = true)
    (hn : null a = false) : a ∉ fcList Q := by
  intro hc
  simp only [fcList, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | rfl | rfl | rfl | ⟨q, -, rfl⟩
  · simp [RE.startsWithFs, RE.isFullSeq, RE.asConcat] at hs
  · simp [RE.startsWithFs, RE.isFullSeq, RE.asConcat] at hs
  · simp [RE.fullSeq, null] at hn
  · simp [RE.startsWithFs, RE.dotPlus, RE.fullSeq, RE.isFullSeq, RE.asConcat,
      RE.isFullChar] at hs
  · simp [RE.startsWithFs, RE.isFullSeq, RE.asConcat] at hs

/-! ## `Σ*` in front of an atom -/

/-- `mk_re_concat(Σ*, a)` keeps an atom that starts with `Σ*`, unless it is nullable. -/
theorem appendFsLeaf_of_startsFs {a : RE α} (h : a.startsWithFs = true) :
    appendFsLeaf a = RE.fullSeq ∨ appendFsLeaf a = a := by
  unfold appendFsLeaf
  split
  · exact .inl rfl
  · simp

theorem appendFsLeaf_asUnion {a : RE α} (h : a.asUnion = none) :
    (appendFsLeaf a).asUnion = none := by
  unfold appendFsLeaf
  split
  · rfl
  split
  · exact h
  split
  · exact h
  split
  · rfl
  · rfl

/-- `mk_re_concat(Σ*, W)` leaves a union that is not nullable as the concatenation. -/
theorem appendFsLeaf_union {u1 u2 : RE α} (hn : null (.union u1 u2) = false) :
    appendFsLeaf (.union u1 u2) = .concat RE.fullSeq (.union u1 u2) := by
  unfold appendFsLeaf
  split
  · rename_i h
    simp [RE.isFullSeq, hn] at h
  split
  · rename_i h
    simp [RE.startsWithFs, RE.isFullSeq, RE.asConcat] at h
  split
  · rename_i h
    simp [RE.isEmpty] at h
  split
  · rename_i h
    simp [RE.isFullChar] at h
  · rfl

/-- `Σ*·a` for an atom that starts with `Σ*` is `Σ*` or `a`. -/
theorem GR_appendFsLeaf_startsFs {A : RE α → Prop} (hfs : A RE.fullSeq) {a : RE α}
    (hu : a.asUnion = none) (hs : a.startsWithFs = true) (ha : A a) :
    GR A (appendFsLeaf a) := by
  rcases appendFsLeaf_of_startsFs hs with he | he <;> rw [he]
  · exact GR_fullSeq_of hfs
  · exact (GR_of_asUnion_none hu).mpr ha

/-! ## The atoms of a solo head -/

/-- An atom that starts with `Σ*` and is flat or nested below `h`. -/
def STA (r0 : RE α) (Q : List α) (h : Nat) (a : RE α) : Prop :=
  a.startsWithFs = true ∧ (FlatA r0 Q h a ∨ Nested r0 Q h a)

/-- The union atoms of a solo head at level `h`: all flat below `h`, or all start with `Σ*`
and are flat or nested below `h`. -/
def SoloAtoms (r0 : RE α) (Q : List α) (h : Nat) (x : RE α) : Prop :=
  GR (FlatA r0 Q h) x ∨ GR (STA r0 Q h) x

variable {r0 : RE α} {Q : List α}

theorem soloOK_iff {h : Nat} {W : RE α} :
    SoloOK r0 Q h W ↔ W.IsUnion ∧ SoloAtoms r0 Q h W :=
  Iff.rfl

theorem fullSeq_flatA {h : Nat} : FlatA r0 Q h RE.fullSeq := .inl (fullSeq_mem_fcList Q)

theorem fullSeq_STA {h : Nat} : STA r0 Q h RE.fullSeq := ⟨fullSeq_startsFs, .inl fullSeq_flatA⟩

/-- A flat atom that is not a constant is read off a sub-term below `h`. -/
theorem FlatA.hasLow {h : Nat} {a : RE α} (ha : FlatA r0 Q h a) (hc : a ∉ fcList Q) :
    HasLow r0 h := by
  obtain ⟨-, -, g, -, -, hg, hgh, -⟩ := ha.resolve_left hc
  exact ⟨g, hg, hgh⟩

theorem FlatA.hasLow_of_startsFs {h : Nat} {a : RE α} (ha : FlatA r0 Q h a)
    (hs : a.startsWithFs = true) (hn : null a = false) : HasLow r0 h :=
  ha.hasLow (not_mem_fcList_of_startsFs hs hn)

/-- `Σ*·a` for a flat atom `a` that does not start with `Σ*`: `Σ*` joins the prefix of `a`,
and a constant `c` becomes the frame `[Σ*, c]`, read off a sub-term below `h`. -/
theorem flatA_fullSeq_concat {h : Nat} {a : RE α} (ha : FlatA r0 Q h a)
    (hs : a.startsWithFs = false) (hl : HasLow r0 h) :
    FlatA r0 Q h (.concat RE.fullSeq a) := by
  refine .inr ?_
  rw [spine_fullSeq_concat]
  rcases ha with hc | ⟨P, G, g, he, hP, hg, hgh, hU⟩
  · obtain ⟨g, hg, hgh⟩ := hl
    exact ⟨[RE.fullSeq, a], [], g, by simp [spine_of_mem_fcList hc],
      .inr (.inr ⟨a, hc, rfl⟩), hg, hgh, .nil 0 _⟩
  · refine ⟨RE.fullSeq :: P, G, g, by simp [he], ?_, hg, hgh, hU⟩
    rcases hP with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact .inr (.inl ⟨RE.fullSeq, fullSeq_mem_fcList Q, rfl⟩)
    · exact .inr (.inr ⟨c, hc, rfl⟩)
    · rw [startsWithFs_of_spine (y := c) (l := G) (by simp [he])] at hs
      cases hs

/-- `mk_re_concat(Σ*, a)` for a flat atom `a`: `Σ*`, `a`, `Σ⁺` or `Σ*·a`, all flat. -/
theorem appendFsLeaf_flat {h : Nat} {a : RE α} (ha : FlatA r0 Q h a) (hl : HasLow r0 h) :
    FlatA r0 Q h (appendFsLeaf a) := by
  unfold appendFsLeaf
  split
  · exact fullSeq_flatA
  split
  · exact ha
  split
  · exact ha
  split
  · exact .inl (dotPlus_mem_fcList Q)
  · rename_i _ hs _ _
    exact flatA_fullSeq_concat ha (by simpa using hs) hl

/-- `Σ*·W` for a union of flat atoms is nested. -/
theorem nested_fullSeq_concat {h : Nat} {W : RE α} (hW : W.IsUnion)
    (hF : GR (FlatA r0 Q h) W) : Nested r0 Q h (.concat RE.fullSeq W) := by
  refine ⟨W, ?_, hW, hF⟩
  obtain ⟨a, b, rfl⟩ := hW
  exact (spine_fullSeq_concat _).trans rfl

end Starts

/-! ## `Σ*` in front of a solo head -/

section Distribute
variable [DecidableEq α] [TotalOrder (RE α)] {r0 : RE α} {Q : List α}

theorem appendFs_atom {a : RE α} (h : a.asUnion = none) : appendFs a = appendFsLeaf a :=
  appendFs_of_not_union fun _ _ he => by
    subst he
    cases h

theorem GR_appendFs_atom_startsFs {A : RE α → Prop} (hfs : A RE.fullSeq) {a : RE α}
    (hu : a.asUnion = none) (ha : GR (fun z => z.startsWithFs = true ∧ A z) a) :
    GR A (appendFs a) := by
  obtain ⟨hs, ha⟩ := (GR_of_asUnion_none hu).mp ha
  rw [appendFs_atom hu]
  exact GR_appendFsLeaf_startsFs hfs hu hs ha

/-- `Σ*·W` for a union whose atoms all start with `Σ*` (`appendFs`): the distribution reaches
every atom, so the union atoms of the result are `Σ*` and atoms of `W`. -/
theorem GR_appendFs_startsFs {A : RE α → Prop} (hfs : A RE.fullSeq) :
    ∀ {W : RE α}, W.SSC → GR (fun z => z.startsWithFs = true ∧ A z) W →
      GR A (appendFs W) := by
  intro W
  induction W with
  | union u1 u2 _ ih2 =>
    intro hS hW
    obtain ⟨hW1, hW2⟩ := GR_union.mp hW
    obtain ⟨-, hS2, hu1, -⟩ := hS
    rw [appendFs]
    split
    · exact GR_fullSeq_of hfs
    split
    · exact GR_unionNorm hfs (GR_appendFs_atom_startsFs hfs hu1 hW1) (ih2 hS2 hW2)
    · rename_i hn
      simp [((GR_of_asUnion_none hu1).mp hW1).1] at hn
  | _ =>
    intro _ hW
    exact GR_appendFs_atom_startsFs hfs rfl hW

theorem GR_appendFs_STA {h : Nat} {W : RE α} (hS : W.SSC) (hW : GR (STA r0 Q h) W) :
    GR (STA r0 Q h) (appendFs W) :=
  GR_appendFs_startsFs fullSeq_STA hS fun z hz => ⟨(hW z hz).1, hW z hz⟩

theorem appendFs_flat_atom {h : Nat} {a : RE α} (hu : a.asUnion = none)
    (ha : GR (FlatA r0 Q h) a) (hl : HasLow r0 h) : GR (FlatA r0 Q h) (appendFs a) := by
  rw [appendFs_atom hu]
  exact (GR_of_asUnion_none (appendFsLeaf_asUnion hu)).mpr
    (appendFsLeaf_flat ((GR_of_asUnion_none hu).mp ha) hl)

/-- `Σ*·W` for a union `W` of flat atoms below `h` (`appendFs`). While the distribution
proceeds, `Σ*·a` is flat (`appendFsLeaf_flat`); where it is blocked, the rest `V` becomes the
nested atom `Σ*·V`, and every atom before it starts with `Σ*`. So the atoms of the result
are all flat, or all start with `Σ*`. A constant reached by the distribution needs a
sub-term below `h` (`HasLow`), which the atom that lets the distribution proceed provides:
it starts with `Σ*` and is not nullable, so it is not a constant. -/
theorem appendFs_soloAtoms {h : Nat} : ∀ {W : RE α}, W.SSC → GR (FlatA r0 Q h) W →
    (HasLow r0 h ∨ W.IsUnion) → SoloAtoms r0 Q h (appendFs W) := by
  intro W
  induction W with
  | union u1 u2 _ ih2 =>
    intro hS hW _
    obtain ⟨hW1, hW2⟩ := GR_union.mp hW
    obtain ⟨-, hS2, hu1, -⟩ := hS
    have hF1 := (GR_of_asUnion_none hu1).mp hW1
    rw [appendFs]
    split
    · exact .inl (GR_fullSeq_of fullSeq_flatA)
    rename_i hn
    have hn' : null u1 = false ∧ null u2 = false := by simpa [null] using hn
    split
    · rename_i hst
      by_cases hs1 : u1.startsWithFs = true
      · have hl := hF1.hasLow_of_startsFs hs1 hn'.1
        have hX : GR (fun z => FlatA r0 Q h z ∧ STA r0 Q h z) (appendFs u1) :=
          GR_appendFs_atom_startsFs ⟨fullSeq_flatA, fullSeq_STA⟩ hu1
            ((GR_of_asUnion_none hu1).mpr ⟨hs1, hF1, hs1, .inl hF1⟩)
        rcases ih2 hS2 hW2 (.inl hl) with hY | hY
        · exact .inl (GR_unionNorm fullSeq_flatA (hX.mono fun _ hz => hz.1) hY)
        · exact .inr (GR_unionNorm fullSeq_STA (hX.mono fun _ hz => hz.2) hY)
      · have hs2 : u2.startsWithFs = true := by simpa [hs1] using hst
        have hu2 := asUnion_of_startsFs hs2
        have hl := ((GR_of_asUnion_none hu2).mp hW2).hasLow_of_startsFs hs2 hn'.2
        exact .inl (GR_unionNorm fullSeq_flatA (appendFs_flat_atom hu1 hW1 hl)
          (appendFs_flat_atom hu2 hW2 hl))
    · rw [appendFsLeaf_union (by simpa using hn)]
      exact .inr ((GR_of_asUnion_none rfl).mpr
        ⟨fullSeq_concat_startsFs _, .inr (nested_fullSeq_concat ⟨u1, u2, rfl⟩ hW)⟩)
  | _ =>
    intro _ hW hl
    refine .inl (appendFs_flat_atom rfl hW (hl.resolve_right fun hU => ?_))
    obtain ⟨_, _, he⟩ := hU
    cases he

/-- `Σ*·W` for a solo head `W` at level `h`: its atoms are those of a solo head at `h`. -/
theorem SoloOK.atoms_appendFs {h : Nat} {W : RE α} (hW : SoloOK r0 Q h W) (hS : W.SSC) :
    SoloAtoms r0 Q h (appendFs W) := by
  rcases hW.2 with hF | hT
  · exact appendFs_soloAtoms hS hF (.inr hW.1)
  · exact .inr (GR_appendFs_STA hS hT)

end Distribute

end Z3SeqProofs
