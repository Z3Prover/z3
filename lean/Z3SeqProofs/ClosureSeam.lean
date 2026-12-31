import Z3SeqProofs.ClosureUnion

/-
Finiteness of the cofactor closure, part 6: chains and seams.

`mk_re_append` (`appendR`) re-associates a concatenation to the right, so the concatenations of
the normal form are right-nested: no left factor passes `is_concat` (`RE.RN`, `CLS_RN`). The
only concatenation that may stand on the left is `Σ⁺ = Σ·Σ*`, which `is_concat` does not match.
So the elements of the spine of a stable regex are not concatenations, except `Σ⁺`
(`RN.spine_asConcat`).

Appending a regex `T` to a stable chain `x` appends it element by element from the right:
`appendR x T = (spine x).foldr appendR T` (`appendR_spine`). The rules of `mk_re_concat` that
may fire on a concatenation `a·b` on the left are those with `T = Σ*`, `T = ∅` and `T = ε`
(`appendPre_concat_cases`), and on a stable `a·b` each of them gives what appending `T` to `b`
and then the result to `a` gives (`appendR_concat_CLS`): `∅` and `ε` are units on the right for
every left operand (`appendR_bot_right`, `appendR_eps_right`), `Σ*` absorbs a nullable left
operand (`appendR_fullSeq_right_of_null`) and is absorbed by one that ends with `Σ*` and is
not nullable, and a stable chain that ends with `Σ*` and is nullable is `Σ*`
(`CLS_endsWithFs_null`).

The second half proves the facts about block splits (`FrB`) that appending at a seam needs, one
for each thing `mk_re_concat` may do there: a block split stays one when elements are deleted or
absorbed (`FrB.sublist`), when a last `Σ*` merges into `Σ⁺` (`FrB.last_plus`), when blocks from
level `m` on follow blocks below `m` (`FrB.append`), and when a star `a*` is unrolled in place
at the cost of one more level (`FrB.unroll_at`, for the swap `a*·a → a·a*`); a union in a
block split is a solo head at one of its levels (`FrB.union_mem`).

The junction lemma that combines them is not proved yet: appending a stable chain `T ≠ ε`
whose spine is a block split from level `m` on to a chain whose spine is a block split below
`m` gives a block split. Its proof goes by induction on the chain with `appendR_concat_CLS`,
one case per event above. The case that needs more design is `Σ*` distributed over a union at
the seam, where the union has to be shown to come from `T`.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Units on the right -/

section Units
variable [DecidableEq α] [TotalOrder (RE α)]

/-- `appendR` is `appendPre`'s result when a rule of `mk_re_concat` fires. -/
theorem appendR_of_appendPre {a b r : RE α} (h : appendPre a b = some r) : appendR a b = r := by
  cases a with
  | star a1 => rw [appendR, h, Option.getD_some]
  | concat a1 a2 => rw [appendR, h, Option.getD_some]
  | _ =>
    rw [appendR_eq_getD (fun _ he => by cases he) (fun _ _ he => by cases he), h,
      Option.getD_some]

omit [TotalOrder (RE α)] in
theorem appendFsLeaf_fullSeq : appendFsLeaf (RE.fullSeq : RE α) = RE.fullSeq := by
  have h : (RE.fullSeq : RE α).isFullSeq = true := RE.isFullSeq_true_iff.mpr rfl
  unfold appendFsLeaf
  rw [ite_eq_left (by rw [h, Bool.true_or])]

theorem appendFs_fullSeq : appendFs (RE.fullSeq : RE α) = RE.fullSeq := by
  rw [appendFs_of_not_union (fun _ _ he => by cases he), appendFsLeaf_fullSeq]

/-- `ε` is a unit on the right. -/
theorem appendPre_eps_right (a : RE α) : appendPre a .eps = some a := by
  unfold appendPre
  split
  · rename_i h
    rw [RE.isFullSeq_true_iff.mp h]
    rfl
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rfl
  split
  · rename_i h
    simp [RE.isEmpty] at h
  split
  · rename_i h
    rw [RE.isEpsilon_true_iff.mp h]
  split
  · rfl
  · rename_i h
    exact absurd rfl h

theorem appendR_eps_right (a : RE α) : appendR a .eps = a :=
  appendR_of_appendPre (appendPre_eps_right a)

/-- `∅` is absorbing on the right. -/
theorem appendPre_bot_right (a : RE α) : appendPre a .bot = some .bot := by
  unfold appendPre
  split
  · rfl
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rename_i h
    simp [RE.isFullSeq] at h
  split
  · rename_i h
    rw [RE.isEmpty_true_iff.mp h]
  split
  · rfl
  · rename_i h
    exact absurd rfl h

theorem appendR_bot_right (a : RE α) : appendR a .bot = .bot :=
  appendR_of_appendPre (appendPre_bot_right a)

/-- `Σ*` absorbs a nullable left operand. -/
theorem appendPre_fullSeq_right_of_null {a : RE α} (hn : null a = true) :
    appendPre a RE.fullSeq = some RE.fullSeq := by
  have hfs : (RE.fullSeq : RE α).isFullSeq = true := RE.isFullSeq_true_iff.mpr rfl
  unfold appendPre
  split
  · rw [appendFs_fullSeq]
  · rw [ite_eq_left (by rw [hfs, hn, Bool.and_self])]

theorem appendR_fullSeq_right_of_null {a : RE α} (hn : null a = true) :
    appendR a RE.fullSeq = RE.fullSeq :=
  appendR_of_appendPre (appendPre_fullSeq_right_of_null hn)

/-- `Σ*` is absorbed by a left operand that ends with `Σ*` and is not nullable. -/
theorem appendPre_fullSeq_right_of_endsWithFs {a : RE α} (hn : null a = false)
    (he : a.endsWithFs = true) : appendPre a RE.fullSeq = some a := by
  have hfs : (RE.fullSeq : RE α).isFullSeq = true := RE.isFullSeq_true_iff.mpr rfl
  unfold appendPre
  rw [ite_eq_right (fun h => by rw [RE.isFullSeq_true_iff.mp h] at hn; cases hn),
    ite_eq_right (by rw [hn, Bool.and_false]; exact Bool.false_ne_true),
    ite_eq_left (by rw [hfs, he, Bool.and_self])]

theorem appendR_fullSeq_right_of_endsWithFs {a : RE α} (hn : null a = false)
    (he : a.endsWithFs = true) : appendR a RE.fullSeq = a :=
  appendR_of_appendPre (appendPre_fullSeq_right_of_endsWithFs hn he)

end Units

/-! ## Right-nested chains -/

section RightNested
variable [DecidableEq α]

/-- Right-nested and loop-free: the left factor of every concatenation fails `is_concat`
(`RE.asConcat`), so it is not a concatenation or it is `Σ⁺`. -/
def RE.RN : RE α → Prop
  | .eps | .bot | .pred _ => True
  | .union x y | .inter x y | .xor x y => x.RN ∧ y.RN
  | .star x | .compl x => x.RN
  | .concat x y => x.asConcat = none ∧ x.RN ∧ y.RN
  | .loop .. => False

theorem RE.asConcat_eq_none_of {a : RE α} (hc : ∀ a1 a2, a ≠ .concat a1 a2) :
    a.asConcat = none := by
  cases a with
  | concat a1 a2 => exact absurd rfl (hc a1 a2)
  | _ => rfl

/-- `Σ⁺` is the only concatenation that `is_concat` does not match. -/
theorem RE.asConcat_concat_eq_none {a1 a2 : RE α} :
    (RE.concat a1 a2).asConcat = none ↔ (a1.isFullChar && a2.isFullSeq) = true := by
  unfold RE.asConcat
  split <;> simp_all

omit [DecidableEq α] in
theorem RE.concat_ne_left (x y : RE α) : RE.concat x y ≠ x := by
  intro h
  have := congrArg RE.size h
  simp only [RE.size] at this
  omega

omit [DecidableEq α] in
theorem RE.concat_ne_right (x y : RE α) : RE.concat x y ≠ y := by
  intro h
  have := congrArg RE.size h
  simp only [RE.size] at this
  omega

theorem RN_fullSeq : (RE.fullSeq : RE α).RN := trivial

theorem RN_dotPlus : (RE.dotPlus : RE α).RN := ⟨rfl, trivial, RN_fullSeq⟩

theorem RE.RN.notLoop {a : RE α} (ha : a.RN) : ∀ x lo hi, a ≠ .loop x lo hi := by
  intro x lo hi he
  subst he
  exact ha

/-- The elements of the spine of a right-nested regex are not concatenations, except `Σ⁺`. -/
theorem RE.RN.spine_asConcat : ∀ {x : RE α}, x.RN → ∀ e ∈ spine x, e.asConcat = none := by
  intro x
  induction x with
  | concat a b _ ihb =>
    intro hx e he
    rw [spine] at he
    split at he
    · rename_i hdp
      rw [List.mem_singleton.mp he]
      exact RE.asConcat_concat_eq_none.mpr hdp
    · rcases List.mem_cons.mp he with rfl | he
      · exact hx.1
      · exact ihb hx.2.2 e he
  | _ =>
    intro _ e he
    simp only [spine, List.mem_singleton] at he
    subst he
    rfl

section Constructors
variable [TotalOrder (RE α)]

theorem unionNorm_RN {r1 r2 : RE α} (h1 : r1.RN) (h2 : r2.RN) : (unionNorm r1 r2).RN := by
  unfold unionNorm
  split
  · exact h1
  split
  · exact h2
  split
  · exact h1
  split
  · exact h2
  · exact mergeRE_union_P (fun _ _ => Iff.rfl) RN_fullSeq r1 r2 h1 h2

omit [TotalOrder (RE α)] in
theorem appendFsLeaf_RN {b : RE α} (hb : b.RN) : (appendFsLeaf b).RN := by
  unfold appendFsLeaf
  split
  · exact RN_fullSeq
  split
  · exact hb
  split
  · exact hb
  split
  · exact RN_dotPlus
  · exact ⟨rfl, RN_fullSeq, hb⟩

theorem appendFs_RN : ∀ {b : RE α}, b.RN → (appendFs b).RN := by
  intro b
  induction b with
  | union u1 u2 ih1 ih2 =>
    intro hb
    rw [appendFs]
    split
    · exact RN_fullSeq
    split
    · exact unionNorm_RN (ih1 hb.1) (ih2 hb.2)
    · exact appendFsLeaf_RN hb
  | _ =>
    intro hb
    rw [appendFs_of_not_union (fun _ _ he => by cases he)]
    exact appendFsLeaf_RN hb

theorem appendPre_RN {a b r : RE α} (ha : a.RN) (hb : b.RN) (h : appendPre a b = some r) :
    r.RN := by
  unfold appendPre at h
  refine ite_some_elim (appendFs_RN hb) (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim hb (fun h => ?_) h
  refine ite_some_elim ha (fun h => ?_) h
  refine ite_some_elim RN_dotPlus (fun h => ?_) h
  split at h
  · cases h
  · refine ite_some_elim ha (fun h => ?_) h
    split at h
    · exact ite_some_elim hb (fun h => by cases h) h
    · cases h

theorem appendR_RN_base {a b : RE α} (ha : a.RN) (hb : b.RN) (hs : ∀ a1, a ≠ .star a1)
    (hc : ∀ a1 a2, a ≠ .concat a1 a2) : (appendR a b).RN := by
  rw [appendR_eq_getD hs hc, loopMerge_eq_none ha.notLoop hb.notLoop]
  cases hpre : appendPre a b with
  | some r => exact appendPre_RN ha hb hpre
  | none => exact ⟨RE.asConcat_eq_none_of hc, ha, hb⟩

/-- `mk_re_append` keeps concatenations right-nested. -/
theorem appendR_RN : ∀ (a b : RE α), a.RN → b.RN → (appendR a b).RN := by
  intro a
  induction a with
  | star a1 ih =>
    intro b ha hb
    have hm := loopMerge_eq_none (a := .star a1) (fun _ _ _ he => by cases he) hb.notLoop
    rw [appendR]
    cases hpre : appendPre (.star a1) b with
    | some r => exact appendPre_RN ha hb hpre
    | none =>
      rw [Option.getD_none]
      split
      · exact ih _ ha ha
      · rw [hm, Option.getD_none]
        exact ⟨rfl, ha, hb⟩
  | concat a1 a2 ih1 ih2 =>
    intro b ha hb
    have hm := loopMerge_eq_none (a := .concat a1 a2) (fun _ _ _ he => by cases he) hb.notLoop
    rw [appendR]
    cases hpre : appendPre (.concat a1 a2) b with
    | some r => exact appendPre_RN ha hb hpre
    | none =>
      rw [Option.getD_none, hm, Option.getD_none]
      split
      · rename_i hdp
        exact ⟨RE.asConcat_concat_eq_none.mpr hdp, ha, hb⟩
      · exact ih1 _ ha.2.1 (ih2 _ ha.2.2 hb)
  | _ =>
    intro b ha hb
    exact appendR_RN_base ha hb (fun _ he => by cases he) (fun _ _ he => by cases he)

/-- The rules of `mk_re_concat` that fire on a concatenation on the left: `Σ*` on the right,
absorbed or absorbing, `∅` and `ε`. -/
theorem appendPre_concat_cases {a1 a2 b r : RE α} (h : appendPre (.concat a1 a2) b = some r) :
    (b = RE.fullSeq ∧ null (.concat a1 a2) = true ∧ r = RE.fullSeq) ∨
    (b = RE.fullSeq ∧ null (.concat a1 a2) = false ∧ (RE.concat a1 a2).endsWithFs = true ∧
      r = .concat a1 a2) ∨
    (b = .bot ∧ r = .bot) ∨ (b = .eps ∧ r = .concat a1 a2) := by
  unfold appendPre at h
  rw [ite_eq_right (by simp [RE.isFullSeq])] at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have hb := RE.isFullSeq_true_iff.mp hc.1
    exact .inl ⟨hb, hc.2, hb⟩
  rename_i hn
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    simp only [hc.1, Bool.true_and, Bool.not_eq_true] at hn
    exact .inr (.inl ⟨RE.isFullSeq_true_iff.mp hc.1, hn, hc.2, rfl⟩)
  split at h
  · rename_i hc
    simp [RE.asInter] at hc
  split at h
  · rename_i hc
    simp [RE.isEmpty] at hc
  split at h
  · rename_i hc
    cases h
    have hb := RE.isEmpty_true_iff.mp hc
    exact .inr (.inr (.inl ⟨hb, hb⟩))
  split at h
  · rename_i hc
    simp [RE.isEpsilon] at hc
  split at h
  · rename_i hc
    cases h
    exact .inr (.inr (.inr ⟨RE.isEpsilon_true_iff.mp hc, rfl⟩))
  split at h
  · rename_i hc
    simp [RE.isFullChar] at hc
  · simp [RE.asStarZ] at h

/-- The normal form is right-nested. -/
theorem CLS_RN : ∀ {r : RE α}, r.CLS → r.RN := by
  intro r
  induction r with
  | eps | bot | pred _ =>
    intro _
    trivial
  | union _ _ ihx ihy | inter _ _ ihx ihy | xor _ _ ihx ihy =>
    intro h
    exact ⟨ihx h.1, ihy h.2⟩
  | star _ ih | compl _ ih =>
    intro h
    exact ih h
  | loop _ _ _ _ =>
    intro h
    exact h
  | concat x y ihx ihy =>
    intro h
    obtain ⟨he, hx, hy⟩ := h
    have hxr := ihx hx
    have hyr := ihy hy
    refine ⟨?_, hxr, hyr⟩
    cases hxc : x.asConcat with
    | none => rfl
    | some p =>
      obtain ⟨x1, x2⟩ := p
      obtain rfl := RE.asConcat_eq_some hxc
      have hdp : ¬ (x1.isFullChar && x2.isFullSeq) = true := fun hdp => by
        rw [RE.asConcat_concat_eq_none.mpr hdp] at hxc
        cases hxc
      have hm := loopMerge_eq_none (a := .concat x1 x2) (fun _ _ _ he => by cases he)
        hyr.notLoop
      rw [appendR] at he
      cases hpre : appendPre (.concat x1 x2) y with
      | some r =>
        rw [hpre, Option.getD_some] at he
        rcases appendPre_concat_cases hpre with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩ |
          ⟨-, rfl⟩
        · simp [RE.fullSeq] at he
        · exact absurd he.symm (RE.concat_ne_left _ _)
        · cases he
        · exact absurd he.symm (RE.concat_ne_left _ _)
      | none =>
        rw [hpre, Option.getD_none, hm, Option.getD_none, ite_eq_right hdp] at he
        have hr := appendR_RN x1 _ hxr.2.1 (appendR_RN x2 y hxr.2.2 hyr)
        rw [he] at hr
        exact absurd (RE.asConcat_concat_eq_none.mp hr.1) hdp

end Constructors

end RightNested

/-! ## Refolding -/

section Refold
variable [DecidableEq α] [TotalOrder (RE α)]

/-- A stable chain that ends with `Σ*` and is nullable is `Σ*`: before a last `Σ*`, a stable
chain has a factor that is not nullable. -/
theorem CLS_endsWithFs_null : ∀ {b : RE α}, b.CLS → b.endsWithFs = true → null b = true →
    b = RE.fullSeq := by
  intro b
  induction b with
  | concat b1 b2 _ ih2 =>
    intro hc he hn
    obtain ⟨hcat, -, hc2⟩ := hc
    rw [RE.endsWithFs] at he
    split at he
    · cases he
    · simp only [null, Bool.and_eq_true] at hn
      obtain rfl := ih2 hc2 he hn.2
      rw [appendR_fullSeq_right_of_null hn.1] at hcat
      cases hcat
  | star b1 _ =>
    intro _ he _
    rw [RE.endsWithFs, RE.isFullSeq_true_iff] at he
    exact he
  | _ =>
    intro _ he _
    simp [RE.endsWithFs] at he

/-- `mk_re_append` re-associates a stable concatenation that is not `Σ⁺`:
`(a·b)·T = a·(b·T)`. -/
theorem appendR_concat_CLS {a b T : RE α} (hc : (RE.concat a b).CLS)
    (hdp : ¬ (a.isFullChar && b.isFullSeq) = true) (hT : ∀ x lo hi, T ≠ .loop x lo hi) :
    appendR (.concat a b) T = appendR a (appendR b T) := by
  obtain ⟨hcat, -, hb⟩ := hc
  have hm := loopMerge_eq_none (a := .concat a b) (fun _ _ _ he => by cases he) hT
  rw [appendR]
  cases hpre : appendPre (.concat a b) T with
  | none => rw [Option.getD_none, hm, Option.getD_none, ite_eq_right hdp]
  | some r =>
    rw [Option.getD_some]
    rcases appendPre_concat_cases hpre with ⟨rfl, hn, rfl⟩ | ⟨rfl, -, he, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · simp only [null, Bool.and_eq_true] at hn
      rw [appendR_fullSeq_right_of_null hn.2, appendR_fullSeq_right_of_null hn.1]
    · rw [RE.endsWithFs, ite_eq_right hdp] at he
      cases hnb : null b with
      | true =>
        obtain rfl := CLS_endsWithFs_null hb he hnb
        rw [appendR_fullSeq_right_of_null hnb, hcat]
      | false =>
        rw [appendR_fullSeq_right_of_endsWithFs hnb he, hcat]
    · rw [appendR_bot_right, appendR_bot_right]
    · rw [appendR_eps_right, hcat]

/-- Appending to a stable chain appends to its elements from the right. -/
theorem appendR_spine {T : RE α} (hT : ∀ x lo hi, T ≠ .loop x lo hi) :
    ∀ {x : RE α}, x.CLS → appendR x T = (spine x).foldr appendR T := by
  intro x
  induction x with
  | concat a b _ ihb =>
    intro hx
    rw [spine]
    split
    · rfl
    · rename_i hdp
      rw [appendR_concat_CLS hx hdp hT, List.foldr_cons, ihb hx.2.2]
  | _ =>
    intro _
    rfl

end Refold

/-! ## Lists and block utilities -/

section Lists

/-- An element of `P ++ G ++ F` lies in `P`, in `G` or in `F`. -/
theorem list_split3 {β : Type} {P G F L R : List β} {x : β} (h : P ++ G ++ F = L ++ x :: R) :
    (∃ P1 P2, P = P1 ++ x :: P2 ∧ L = P1 ∧ R = P2 ++ G ++ F) ∨
    (∃ G1 G2, G = G1 ++ x :: G2 ∧ L = P ++ G1 ∧ R = G2 ++ F) ∨
    (∃ F1, F = F1 ++ x :: R ∧ L = P ++ G ++ F1) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, rfl, rfl⟩ | ⟨bs, hPG, hR⟩
  · exact .inr (.inr ⟨as, rfl, rfl⟩)
  · rcases List.cons_eq_append_iff.mp hR with ⟨rfl, rfl⟩ | ⟨bs', rfl, rfl⟩
    · rw [List.append_nil] at hPG
      exact .inr (.inr ⟨[], rfl, by rw [List.append_nil, hPG]⟩)
    · rcases List.append_eq_append_iff.mp hPG with ⟨as, rfl, rfl⟩ | ⟨cs, rfl, hc⟩
      · exact .inr (.inl ⟨as, bs', rfl, rfl, rfl⟩)
      · rcases List.cons_eq_append_iff.mp hc with ⟨rfl, rfl⟩ | ⟨cs', rfl, rfl⟩
        · exact .inr (.inl ⟨[], bs', rfl, by simp, rfl⟩)
        · exact .inl ⟨L, cs', rfl, rfl, rfl⟩

/-- Every regex has a sub-term of height `0`. -/
theorem RE.exists_height_zero (r : RE α) : ∃ g ∈ r.subterms, g.height = 0 := by
  induction r with
  | eps | bot | pred _ => exact ⟨_, RE.mem_subterms_self _, rfl⟩
  | union a b iha _ | inter a b iha _ | concat a b iha _ | xor a b iha _ =>
    obtain ⟨g, hg, h0⟩ := iha
    exact ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ hg), h0⟩
  | star a ih | compl a ih | loop a _ _ ih =>
    obtain ⟨g, hg, h0⟩ := ih
    exact ⟨g, List.mem_cons_of_mem _ hg, h0⟩

theorem PreOK.sublist {Q : List α} {P X : List (RE α)} (hP : PreOK Q P)
    (hs : List.Sublist X P) : PreOK Q X := by
  rcases hP with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rw [List.sublist_nil.mp hs]
    exact PreOK.nil Q
  · rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · rw [List.sublist_nil.mp h1]
      exact PreOK.nil Q
    · rw [List.sublist_nil.mp h1]
      exact .inr (.inl ⟨c, hc, rfl⟩)
  · rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨r', rfl, h2⟩
      · rw [List.sublist_nil.mp h2]
        exact PreOK.nil Q
      · rw [List.sublist_nil.mp h2]
        exact .inr (.inl ⟨c, hc, rfl⟩)
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨r', rfl, h2⟩
      · rw [List.sublist_nil.mp h2]
        exact .inr (.inl ⟨RE.fullSeq, fullSeq_mem_fcList Q, rfl⟩)
      · rw [List.sublist_nil.mp h2]
        exact .inr (.inr ⟨c, hc, rfl⟩)

/-- A last `Σ*` of a prefix may become `Σ⁺`. -/
theorem PreOK.last_plus {Q : List α} {P : List (RE α)} (h : PreOK Q (P ++ [RE.fullSeq])) :
    PreOK Q (P ++ [RE.dotPlus]) := by
  rcases P with _ | ⟨d, _ | ⟨e, P⟩⟩
  · exact .inr (.inl ⟨RE.dotPlus, dotPlus_mem_fcList Q, rfl⟩)
  · rcases h with h | ⟨c, _, h⟩ | ⟨c, _, h⟩
    · cases h
    · cases h
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inr (.inr ⟨RE.dotPlus, dotPlus_mem_fcList Q, rfl⟩)
  · have := h.length_le
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at this
    omega

end Lists

section Blocks
variable [DecidableEq α]

theorem spine_of_asConcat_none {a : RE α} (h : a.asConcat = none) : spine a = [a] := by
  cases a with
  | concat a1 a2 => rw [spine, ite_eq_left (RE.asConcat_concat_eq_none.mp h)]
  | _ => rfl

theorem spine_concat_of_not_dp {a b : RE α} (h : ¬(a.isFullChar && b.isFullSeq) = true) :
    spine (.concat a b) = a :: spine b := by
  rw [spine, ite_eq_right h]

theorem isFullChar_of_star_eq_fullSeq {a : RE α} (h : RE.star a = RE.fullSeq) :
    a.isFullChar = true := by
  unfold RE.fullSeq at h
  injection h with h
  exact RE.isFullChar_true_iff.mpr h

/-- A star other than `Σ*` is not a constant. -/
theorem star_not_mem_fcList {Q : List α} {a : RE α} (ha : a.isFullChar = false) :
    RE.star a ∉ fcList Q := by
  intro h
  unfold fcList at h
  rcases List.mem_cons.mp h with h | h
  · cases h
  rcases List.mem_cons.mp h with h | h
  · cases h
  rcases List.mem_cons.mp h with h | h
  · rw [isFullChar_of_star_eq_fullSeq h] at ha
    cases ha
  rcases List.mem_cons.mp h with h | h
  · unfold RE.dotPlus at h
    cases h
  obtain ⟨_, _, h⟩ := List.mem_map.mp h
  cases h

omit [DecidableEq α] in
theorem union_not_mem_fcList {Q : List α} {x : RE α} (hx : x.IsUnion) : x ∉ fcList Q := by
  obtain ⟨a, b, rfl⟩ := hx
  simp [fcList, RE.fullSeq, RE.dotPlus]

omit [DecidableEq α] in
theorem fullSeq_not_union : ¬ (RE.fullSeq : RE α).IsUnion := fun ⟨_, _, h⟩ => by
  simp [RE.fullSeq] at h

omit [DecidableEq α] in
theorem dotPlus_not_union : ¬ (RE.dotPlus : RE α).IsUnion := fun ⟨_, _, h⟩ => by
  simp [RE.dotPlus] at h

theorem Unr.sublist {u : Nat} {G c : List (RE α)} (h : Unr u G c) :
    ∀ {G'}, List.Sublist G' G → Unr u G' c := by
  induction h with
  | nil u c =>
    intro G' hs
    rw [List.sublist_nil.mp hs]
    exact .nil u c
  | skip x _ ih =>
    intro G' hs
    exact .skip x (ih hs)
  | take x _ ih =>
    intro G' hs
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · exact .skip x (ih h1)
    · exact .take x (ih h1)
  | plus _ ih =>
    intro G' hs
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · exact .skip _ (ih h1)
    · exact .plus (ih h1)
  | unroll a _ ih =>
    intro G' hs
    exact .unroll a (ih hs)

/-- A last `Σ*` read off a chain may be read as `Σ⁺`. -/
theorem Unr.last_plus {u : Nat} {G c : List (RE α)} (h : Unr u G c) :
    ∀ {G0}, G = G0 ++ [RE.fullSeq] → Unr u (G0 ++ [RE.dotPlus]) c := by
  induction h with
  | nil =>
    intro G0 hG
    cases G0 <;> cases hG
  | skip x _ ih =>
    intro G0 hG
    exact .skip x (ih hG)
  | @take u G c x _ ih =>
    intro G0 hG
    rcases G0 with _ | ⟨y, G0⟩
    · simp only [List.nil_append, List.cons.injEq] at hG
      obtain ⟨rfl, rfl⟩ := hG
      exact .plus (.nil u c)
    · simp only [List.cons_append, List.cons.injEq] at hG
      obtain ⟨rfl, hG⟩ := hG
      exact .take _ (ih hG)
  | plus _ ih =>
    intro G0 hG
    rcases G0 with _ | ⟨y, G0⟩
    · simp only [List.nil_append, List.cons.injEq] at hG
      exact absurd hG.1 (by simp [RE.dotPlus, RE.fullSeq])
    · simp only [List.cons_append, List.cons.injEq] at hG
      obtain ⟨rfl, hG⟩ := hG
      exact .plus (ih hG)
  | unroll a _ ih =>
    intro G0 hG
    exact .unroll a (ih hG)

theorem Unr.prefix {u : Nat} {G c : List (RE α)} (h : Unr u G c) :
    ∀ l : List (RE α), Unr u (l ++ G) (l ++ c)
  | [] => h
  | x :: l => .take x (Unr.prefix h l)

/-- A last star `a*` read off a chain may be unrolled in place, with one more unroll. -/
theorem Unr.unrollAt {u : Nat} {G c : List (RE α)} (h : Unr u G c) (a : RE α) :
    ∀ {G1}, G = G1 ++ [RE.star a] → Unr (u + 1) (G1 ++ spine a ++ [RE.star a]) c := by
  induction h with
  | nil =>
    intro G1 hG
    cases G1 <;> cases hG
  | skip x _ ih =>
    intro G1 hG
    exact .skip x (ih hG)
  | @take u G c x _ ih =>
    intro G1 hG
    rcases G1 with _ | ⟨y, G1⟩
    · simp only [List.nil_append, List.cons.injEq] at hG
      obtain ⟨rfl, rfl⟩ := hG
      rw [List.nil_append]
      exact .unroll a (Unr.prefix (.take _ (.nil u c)) (spine a))
    · simp only [List.cons_append, List.cons.injEq] at hG
      obtain ⟨rfl, hG⟩ := hG
      exact .take _ (ih hG)
  | plus _ ih =>
    intro G1 hG
    rcases G1 with _ | ⟨y, G1⟩
    · simp only [List.nil_append, List.cons.injEq] at hG
      exact absurd hG.1 (by simp [RE.dotPlus])
    · simp only [List.cons_append, List.cons.injEq] at hG
      obtain ⟨rfl, hG⟩ := hG
      exact .plus (ih hG)
  | unroll b _ ih =>
    intro G1 hG
    exact .unroll b (ih hG)

variable {r0 : RE α} {Q : List α}

/-- A union sub-term of height at most `h` is a solo head at level `h`. -/
theorem soloOK_of_subterm {x : RE α} (hx : x ∈ r0.subterms) (hU : x.IsUnion) {h : Nat}
    (hh : x.height ≤ h) : SoloOK r0 Q h x := by
  refine ⟨hU, .inl fun z hz => .inr ⟨[], spine z, z, (List.nil_append _).symm, PreOK.nil Q,
    RE.subterms_trans hx (flatU_subterms hz), ?_, Unr.refl 0 _⟩⟩
  obtain ⟨a, b, rfl⟩ := hU
  simp only [flatU, List.mem_append] at hz
  simp only [RE.height] at hh
  rcases hz with hz | hz
  · have := RE.height_le_of_mem_subterms (flatU_subterms hz)
    omega
  · have := RE.height_le_of_mem_subterms (flatU_subterms hz)
    omega

theorem FrB.sublist {lo lim : Nat} {F : List (RE α)} (hF : FrB r0 Q lo lim F) :
    ∀ {X}, List.Sublist X F → FrB r0 Q lo lim X := by
  induction hF with
  | nil lo lim =>
    intro X hs
    rw [List.sublist_nil.mp hs]
    exact .nil lo lim
  | frame hlo hlt hg hgh hP hU _ ih =>
    intro X hs
    obtain ⟨X12, X3, rfl, hs12, hs3⟩ := List.sublist_append_iff.mp hs
    obtain ⟨X1, X2, rfl, hs1, hs2⟩ := List.sublist_append_iff.mp hs12
    exact .frame hlo hlt hg hgh (hP.sublist hs1) (hU.sublist hs2) (ih hs3)
  | solo hlo hlt hW _ ih =>
    intro X hs
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · exact (ih h1).lower (by omega)
    · exact .solo hlo hlt hW (ih h1)
  | @soloFs lo lim h W F hlo hlt hW _ ih =>
    intro X hs
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨r', rfl, h2⟩
      · exact (ih h2).lower (by omega)
      · exact .solo hlo hlt hW (ih h2)
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨r', rfl, h2⟩
      · obtain ⟨g0, hg0, h0⟩ := RE.exists_height_zero r0
        have hB := FrB.frame (r0 := r0) (Q := Q) (lo := lo) (lim := lim) (h := h) (u := 0)
          (P := [RE.fullSeq]) (G := []) hlo (by omega) hg0 (by omega)
          (.inr (.inl ⟨RE.fullSeq, fullSeq_mem_fcList Q, rfl⟩)) (.nil 0 (spine g0)) (ih h2)
        simpa using hB
      · exact .soloFs hlo hlt hW (ih h2)

theorem FrB.lt_of_ne_nil {lo lim : Nat} {F : List (RE α)} (hF : FrB r0 Q lo lim F)
    (hne : F ≠ []) : lo < lim := by
  cases hF with
  | nil => exact absurd rfl hne
  | frame hlo hlt _ _ _ _ _ => omega
  | solo hlo hlt _ _ => omega
  | soloFs hlo hlt _ _ => omega

/-- Blocks below `m` followed by blocks from `m` on. -/
theorem FrB.append {lo m lim : Nat} {Z F : List (RE α)} (hZ : FrB r0 Q lo m Z)
    (hF : FrB r0 Q m lim F) (hlo : lo ≤ m) (hml : m ≤ lim) : FrB r0 Q lo lim (Z ++ F) := by
  induction hZ with
  | nil => exact hF.lower hlo
  | frame hlo' hlt hg hgh hP hU _ ih =>
    rw [List.append_assoc]
    exact .frame hlo' (by omega) hg hgh hP hU (ih hF (by omega) hml)
  | solo hlo' hlt hW _ ih => exact .solo hlo' (by omega) hW (ih hF (by omega) hml)
  | soloFs hlo' hlt hW _ ih => exact .soloFs hlo' (by omega) hW (ih hF (by omega) hml)

/-- A union in a block split is a solo head at some level of the split. -/
theorem FrB.union_mem {lo lim : Nat} {F : List (RE α)} (hF : FrB r0 Q lo lim F) :
    ∀ x ∈ F, x.IsUnion → ∃ h, lo ≤ h ∧ h < lim ∧ SoloOK r0 Q h x := by
  induction hF with
  | nil => intro _ hx; cases hx
  | @frame lo lim h u g P G F hlo hlt hg hgh hP hU _ ih =>
    intro x hx hxU
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd (hP.mem x hx) (union_not_mem_fcList hxU)
      · have hstar : ∀ a, (RE.star a ∈ r0.subterms ∧ (RE.star a).height ≤ g.height) →
            ∀ y ∈ spine a, y ∈ r0.subterms ∧ y.height ≤ g.height := by
          intro a ⟨ha, hah⟩ y hy
          refine ⟨star_spine_subterms ha hy, ?_⟩
          have := RE.height_le_of_mem_subterms (spine_subterms hy)
          simp only [RE.height] at hah
          omega
        rcases hU.mem (P := fun y => y ∈ r0.subterms ∧ y.height ≤ g.height) hstar
            (fun y hy => ⟨RE.subterms_trans hg (spine_subterms hy),
              RE.height_le_of_mem_subterms (spine_subterms hy)⟩) x hx with ⟨hs, hxh⟩ | rfl
        · exact ⟨h, hlo, by omega, soloOK_of_subterm hs hxU (by omega)⟩
        · exact absurd hxU dotPlus_not_union
    · obtain ⟨h', hh', hlt', hW⟩ := ih x hx hxU
      exact ⟨h', by omega, hlt', hW⟩
  | @solo lo lim h W F hlo hlt hW _ ih =>
    intro x hx hxU
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h, hlo, hlt, hW⟩
    · obtain ⟨h', hh', hlt', hW'⟩ := ih x hx hxU
      exact ⟨h', by omega, hlt', hW'⟩
  | @soloFs lo lim h W F hlo hlt hW _ ih =>
    intro x hx hxU
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxU fullSeq_not_union
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h, hlo, hlt, hW⟩
    · obtain ⟨h', hh', hlt', hW'⟩ := ih x hx hxU
      exact ⟨h', by omega, hlt', hW'⟩

/-- A last `Σ*` may become `Σ⁺` (the merge `Σ·Σ* = Σ⁺` of `mk_re_concat`). -/
theorem FrB.last_plus {lo lim : Nat} {F : List (RE α)} (hF : FrB r0 Q lo lim F) :
    ∀ {L}, F = L ++ [RE.fullSeq] → FrB r0 Q lo lim (L ++ [RE.dotPlus]) := by
  induction hF with
  | nil =>
    intro L hL
    cases L <;> cases hL
  | @frame lo lim h u g P G F hlo hlt hg hgh hP hU hF ih =>
    intro L hL
    rcases list_split3 hL with ⟨P1, P2, rfl, rfl, hR⟩ | ⟨G1, G2, rfl, rfl, hR⟩ |
      ⟨F1, rfl, rfl⟩
    · have h3 := List.append_eq_nil_iff.mp hR.symm
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h3.1
      obtain rfl := h3.2
      have hB := FrB.frame hlo hlt hg hgh hP.last_plus hU hF
      simpa using hB
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR.symm
      have hB := FrB.frame hlo hlt hg hgh hP (hU.last_plus rfl) hF
      simpa using hB
    · have hB := FrB.frame hlo hlt hg hgh hP hU (ih rfl)
      simpa using hB
  | @solo lo lim h W F hlo hlt hW _ ih =>
    intro L hL
    rcases List.cons_eq_append_iff.mp hL with ⟨rfl, hR⟩ | ⟨L', rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj hR
      exact absurd hW.1 fullSeq_not_union
    · exact .solo hlo hlt hW (ih rfl)
  | @soloFs lo lim h W F hlo hlt hW _ ih =>
    intro L hL
    rcases List.cons_eq_append_iff.mp hL with ⟨rfl, hR⟩ | ⟨L', rfl, hL'⟩
    · cases (List.cons.inj hR).2
    rcases List.cons_eq_append_iff.mp hL' with ⟨rfl, hR⟩ | ⟨L'', rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj hR
      exact absurd hW.1 fullSeq_not_union
    · exact .soloFs hlo hlt hW (ih rfl)

/-- A star `a*` other than `Σ*` in a block split below `m < lim` may be unrolled in place,
dropping what follows it: the unroll takes one more level. -/
theorem FrB.unroll_at {a : RE α} (ha : a.isFullChar = false) {lo m : Nat}
    {F : List (RE α)} (hF : FrB r0 Q lo m F) :
    ∀ {lim L R}, m < lim → F = L ++ RE.star a :: R →
      FrB r0 Q lo lim (L ++ spine a ++ [RE.star a]) := by
  induction hF with
  | nil =>
    intro lim L R _ hL
    cases L <;> cases hL
  | @frame lo m h u g P G F hlo hlt hg hgh hP hU _ ih =>
    intro lim L R hml hL
    rcases list_split3 hL with ⟨P1, P2, rfl, rfl, -⟩ | ⟨G1, G2, rfl, rfl, -⟩ |
      ⟨F1, rfl, rfl⟩
    · exact absurd (hP.mem _ (List.mem_append_right _ List.mem_cons_self))
        (star_not_mem_fcList ha)
    · have hU1 := hU.sublist ((List.Sublist.cons_cons (RE.star a)
        (List.nil_sublist G2)).append_left G1)
      have hB := FrB.frame (lim := lim) (u := u + 1) (F := []) hlo (by omega) hg hgh hP
        (hU1.unrollAt a rfl) (.nil _ _)
      simpa using hB
    · have hB := FrB.frame (lim := lim) hlo (by omega) hg hgh hP hU (ih hml rfl)
      simpa using hB
  | @solo lo m h W F hlo hlt hW _ ih =>
    intro lim L R hml hL
    rcases List.cons_eq_append_iff.mp hL with ⟨rfl, hR⟩ | ⟨L', rfl, rfl⟩
    · obtain ⟨b, c, rfl⟩ := hW.1
      cases hR
    · exact .solo hlo (by omega) hW (ih hml rfl)
  | @soloFs lo m h W F hlo hlt hW _ ih =>
    intro lim L R hml hL
    rcases List.cons_eq_append_iff.mp hL with ⟨rfl, hR⟩ | ⟨L', rfl, hL'⟩
    · rw [isFullChar_of_star_eq_fullSeq (List.cons.inj hR).1] at ha
      cases ha
    rcases List.cons_eq_append_iff.mp hL' with ⟨rfl, hR⟩ | ⟨L'', rfl, rfl⟩
    · obtain ⟨b, c, rfl⟩ := hW.1
      cases hR
    · exact .soloFs hlo (by omega) hW (ih hml rfl)

end Blocks

end Z3SeqProofs
