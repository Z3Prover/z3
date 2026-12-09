import Z3SeqProofs.NSeq.LenAbs
import Z3SeqProofs.NSeq.LetterCount

/-!
# Length refutations from `rex::info`

`seq_util::rex::info` (`mk_info_rec`, `seq_decl_plugin.cpp:1765-1890`, and
the combinators at 1918-2094) computes, for each regex, its nullability and a
length abstraction `len_abs` (`LenAbs.lean`). Three steps use the length
abstraction:

* The min- and max-length lemmas of the mem facet
  (`seq_mem_facet.cpp:687-709`). An active plain membership `s ∈ R` adds
  `len(s) ≥ re.min_length(R)` if the bound is positive, and
  `len(s) ≤ re.max_length(R)` if the bound is below `UINT_MAX`, both with the
  membership's dependency. `re.min_length` and `re.max_length` are the bounds
  of `info` (`seq_decl_plugin.cpp:1181-1189`).
* `can_be_member` (`seq_decl_plugin.cpp:933-940`), which the rewriter uses to
  rewrite `str.in_re s R` to `false` (`seq_rewriter.cpp:4233`). The lengths of
  `s` have the shape `cst + g·k` (`str.length_shape`); if none of them has a
  residue that the abstraction of `R` admits, `s ∉ R`.
* `mem_parikh_split` (`seq_mem_facet.cpp:2011-2069`, off by default: the
  parameter `seq.mem_parikh`). It meets the abstractions of the memberships of
  one variable; an empty meet is a conflict whose dependency joins theirs.

This file models `info` on `ZRE` and shows these steps sound.

* `nl r` is the nullability of `info`, `none` for `l_undef`. `nl_sound`:
  `some true` means `ε ∈ L(r)`, `some false` means `ε ∉ L(r)`.
* `infoLen r` is the length abstraction of `info`. `infoLen_wf`: it is
  well-formed. `infoLen_sound`: it contains the length of every word of
  `L(r)`. The corollaries `lo_le_length`, `length_le_hi` and
  `not_L_of_isEmpty_infoLen` read off `re.min_length`, `re.max_length` and
  emptiness.
* `lengthShape` is `str.length_shape` on a token word. `lenW_shape`: every
  value of the word has a length `cst + g·k`. `canBeMember_sound`: if a value
  of the word is in `L(z)`, `canBeMember z w` is true.
* `foldl_meet_sound`: a meet of abstractions that all contain a length
  contains it.
* `WalkInv.mem_min_length` and `WalkInv.mem_max_length` are the lemmas of the
  mem facet (O1). `WalkInv.parikh_conflict` is the conflict of
  `mem_parikh_split` (O3).

Modelling choices:

* The model covers the regexes built from the nodes of `ZRE`, on which `info`
  is always known. `ZRE` leaves out nodes that `info` also handles (`ite`,
  `re.xor`, the `re.range` and `re.of_pred` nodes that are not character
  classes, `str.to_re` of a string that is not a literal) and nodes on which
  it is unknown (`(_ re.^ n)`, uninterpreted regexes); regexes with such nodes
  are outside the model. When `info` of a whole regex is unknown,
  `can_be_member` answers `true`, and `re.min_length` and `re.max_length` are
  `0` and `UINT_MAX`, so the mem facet adds nothing.
* `Fits r`: the literal lengths and the lower loop bounds of `r` are at most
  `UINT_MAX`, as the `unsigned` values of the C++ are.
* A loop with one bound, `(_ re.loop lo) r`, has upper bound `UINT_MAX`, which
  `len_abs` reads as unbounded (`upperOf`). A loop with `lo > hi` is empty,
  and `info::loop` checks this before it reads the child.
* Nullability: `concat` and `inter` are nullable if both sides are, and not
  nullable if either side is not; `union` is nullable if either side is, and
  not if neither is; `diff` is nullable for (nullable, not nullable) and not
  nullable if its left side is not; `comp` flips and keeps `l_undef`; `star`
  and `opt` are nullable; `plus` and `reverse` keep the child's; a loop is
  nullable if `lo = 0` or the child is, and otherwise keeps the child's.
* `re.comp r` has the bounds `[1, ∞)` if `info` knows that `r` is nullable and
  `[0, ∞)` otherwise. `re.diff r s` and `re.reverse r` have the abstraction of
  `r`.
* The sequence of a membership is a token word (`Word`): a string literal is a
  word of units, `seq.unit` is a character token, and every other leaf of the
  concatenation is a string variable. `length_shape` keys leaves by `expr*`,
  which hash-consing makes the same as structural equality. The length of the
  word is `lenW`, which is what the mem facet's `len_str` sums.
* `length_shape` keeps `cst` and the multiplicities in `unsigned`; the model
  assumes that they do not wrap. It folds `std::gcd`, from `0`, over the
  multiplicities of the distinct leaves in the order of its `obj_map`.
  `lengthShape` takes them in the order of `eraseDups`; the gcd does not
  depend on the order.
* `info` of `re.*`, `re.+` and `re.loop` calls `gcd()` of `len_abs`, which
  the model answers with `1` when its scan bound is `UINT_MAX`; there the C++
  does not always terminate (`LenAbs.lean`).
* A membership is read twice, as in the letter-count check
  (`LetterCount.lean`). Its fact is `w ∈ memb q`, while `info` reads the Z3
  regex `z` of the view (`m_state`). The caller vouches that `L(q) ⊆ L(z)`.
* `mem_parikh_split` takes the plain memberships whose word is a single
  variable token, and needs at least two of them. `WalkInv.parikh_conflict`
  holds for any word and any number of memberships.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

namespace LengthAbs

open Z3SeqProofs.SeqRegular

theorem one_le_uintMax : 1 ≤ uintMax := by
  rw [LenAbs.uintMax_eq]; omega

/-! ## Nullability -/

/-- The upper bound of a loop: `UINT_MAX`, read as unbounded, if it has
none. -/
def upperOf : Option Nat → Nat
  | some n => n
  | none => uintMax

/-- The literal lengths and the lower loop bounds fit in `unsigned`. -/
def Fits : ZRE α σ → Prop
  | .lit w => w.length ≤ uintMax
  | .concat r s => Fits r ∧ Fits s
  | .union r s => Fits r ∧ Fits s
  | .inter r s => Fits r ∧ Fits s
  | .diff r s => Fits r ∧ Fits s
  | .comp r => Fits r
  | .star r => Fits r
  | .plus r => Fits r
  | .opt r => Fits r
  | .loop r lo _ => Fits r ∧ lo ≤ uintMax
  | .reverse r => Fits r
  | _ => True

/-- The nullability of `concat` and `inter` (`info::concat`, `info::conj`). -/
def nlAnd : Option Bool → Option Bool → Option Bool
  | some true, some true => some true
  | some false, _ => some false
  | _, some false => some false
  | _, _ => none

/-- The nullability of `union` (`info::disj`). -/
def nlOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- The nullability of `diff` (`info::diff`). -/
def nlDiff : Option Bool → Option Bool → Option Bool
  | some true, some false => some true
  | some false, _ => some false
  | _, _ => none

theorem nlAnd_true {a b : Option Bool} (h : nlAnd a b = some true) :
    a = some true ∧ b = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlAnd_false {a b : Option Bool} (h : nlAnd a b = some false) :
    a = some false ∨ b = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlOr_true {a b : Option Bool} (h : nlOr a b = some true) :
    a = some true ∨ b = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlOr_false {a b : Option Bool} (h : nlOr a b = some false) :
    a = some false ∧ b = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlDiff_true {a b : Option Bool} (h : nlDiff a b = some true) :
    a = some true ∧ b = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlDiff_false {a b : Option Bool} (h : nlDiff a b = some false) : a = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlNot_true {a : Option Bool} (h : a.map (fun b => !b) = some true) : a = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> revert h <;> decide

theorem nlNot_false {a : Option Bool} (h : a.map (fun b => !b) = some false) :
    a = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> revert h <;> decide

/-- The nullability of `info` (`mk_info_rec`): `some b` if it is known. -/
def nl : ZRE α σ → Option Bool
  | .empty => some false
  | .all => some true
  | .allchar => some false
  | .cls _ => some false
  | .lit w => some w.isEmpty
  | .concat r s => nlAnd (nl r) (nl s)
  | .union r s => nlOr (nl r) (nl s)
  | .inter r s => nlAnd (nl r) (nl s)
  | .diff r s => nlDiff (nl r) (nl s)
  | .comp r => (nl r).map fun b => !b
  | .star _ => some true
  | .plus r => nl r
  | .opt _ => some true
  | .loop r lo hi =>
    if upperOf hi < lo then some false
    else if nl r = some true ∨ lo = 0 then some true else nl r
  | .reverse r => nl r

/-- `nl` is sound: `some true` means `ε ∈ L(r)`, `some false` means
`ε ∉ L(r)`. -/
theorem nl_sound [EBA α σ] (r : ZRE α σ) :
    Fits r → (nl r = some true → r.L []) ∧ (nl r = some false → ¬ r.L []) := by
  induction r with
  | empty => intro _; exact ⟨fun h => by simp [nl] at h, fun _ h => h⟩
  | all => intro _; exact ⟨fun _ => trivial, fun h => by simp [nl] at h⟩
  | allchar =>
    intro _
    refine ⟨fun h => by simp [nl] at h, fun _ h => ?_⟩
    obtain ⟨_, h⟩ := h
    cases h
  | cls _ =>
    intro _
    refine ⟨fun h => by simp [nl] at h, fun _ h => ?_⟩
    obtain ⟨_, h, _⟩ := h
    cases h
  | lit t =>
    intro _
    cases t with
    | nil => exact ⟨fun _ => rfl, fun h => by simp [nl] at h⟩
    | cons _ _ =>
      refine ⟨fun h => by simp [nl] at h, fun _ h => ?_⟩
      cases h
  | concat r s ihr ihs =>
    intro hf
    obtain ⟨hfr, hfs⟩ := hf
    obtain ⟨hr1, hr2⟩ := ihr hfr
    obtain ⟨hs1, hs2⟩ := ihs hfs
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · obtain ⟨h1, h2⟩ := nlAnd_true (h : nlAnd (nl r) (nl s) = some true)
      exact ⟨[], [], rfl, hr1 h1, hs1 h2⟩
    · obtain ⟨w1, w2, he, h1, h2⟩ := hl
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      rcases nlAnd_false (h : nlAnd (nl r) (nl s) = some false) with h' | h'
      · exact hr2 h' h1
      · exact hs2 h' h2
  | union r s ihr ihs =>
    intro hf
    obtain ⟨hfr, hfs⟩ := hf
    obtain ⟨hr1, hr2⟩ := ihr hfr
    obtain ⟨hs1, hs2⟩ := ihs hfs
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · rcases nlOr_true (h : nlOr (nl r) (nl s) = some true) with h' | h'
      · exact Or.inl (hr1 h')
      · exact Or.inr (hs1 h')
    · obtain ⟨h1, h2⟩ := nlOr_false (h : nlOr (nl r) (nl s) = some false)
      rcases hl with hl | hl
      · exact hr2 h1 hl
      · exact hs2 h2 hl
  | inter r s ihr ihs =>
    intro hf
    obtain ⟨hfr, hfs⟩ := hf
    obtain ⟨hr1, hr2⟩ := ihr hfr
    obtain ⟨hs1, hs2⟩ := ihs hfs
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · obtain ⟨h1, h2⟩ := nlAnd_true (h : nlAnd (nl r) (nl s) = some true)
      exact ⟨hr1 h1, hs1 h2⟩
    · obtain ⟨h1, h2⟩ := hl
      rcases nlAnd_false (h : nlAnd (nl r) (nl s) = some false) with h' | h'
      · exact hr2 h' h1
      · exact hs2 h' h2
  | diff r s ihr ihs =>
    intro hf
    obtain ⟨hfr, hfs⟩ := hf
    obtain ⟨hr1, hr2⟩ := ihr hfr
    obtain ⟨_, hs2⟩ := ihs hfs
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · obtain ⟨h1, h2⟩ := nlDiff_true (h : nlDiff (nl r) (nl s) = some true)
      exact ⟨hr1 h1, hs2 h2⟩
    · obtain ⟨h1, _⟩ := hl
      exact hr2 (nlDiff_false (h : nlDiff (nl r) (nl s) = some false)) h1
  | comp r ih =>
    intro hf
    obtain ⟨h1, h2⟩ := ih hf
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · exact h2 (nlNot_true (h : (nl r).map (fun b => !b) = some true))
    · exact hl (h1 (nlNot_false (h : (nl r).map (fun b => !b) = some false)))
  | star _ _ =>
    intro _
    exact ⟨fun _ => starL.nil, fun h => by simp [nl] at h⟩
  | plus _ ih =>
    intro hf
    obtain ⟨h1, h2⟩ := ih hf
    refine ⟨fun h => ⟨[], [], rfl, h1 h, starL.nil⟩, fun h hl => ?_⟩
    obtain ⟨w1, w2, he, hw1, _⟩ := hl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact h2 h hw1
  | opt _ _ =>
    intro _
    exact ⟨fun _ => Or.inl rfl, fun h => by simp [nl] at h⟩
  | loop r lo hi ih =>
    intro hf
    obtain ⟨hfr, hlo⟩ := hf
    obtain ⟨h1, h2⟩ := ih hfr
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · rw [nl] at h
      split at h
      · cases h
      · rename_i hn
        show loopL r.L lo hi []
        refine ⟨lo, Nat.le_refl _, fun n hn' => ?_, (powL_nil_iff _ lo).mpr ?_⟩
        · subst hn'
          simp only [upperOf] at hn
          omega
        · split at h
          · rename_i hc
            rcases hc with hc | hc
            · exact Or.inr (h1 hc)
            · exact Or.inl hc
          · exact Or.inr (h1 h)
    · rw [nl] at h
      obtain ⟨k, hk1, hk2, hk3⟩ := hl
      split at h
      · rename_i hc
        cases hi with
        | none =>
          simp only [upperOf] at hc
          omega
        | some n =>
          have := hk2 n rfl
          simp only [upperOf] at hc
          omega
      · split at h
        · cases h
        · rename_i hc
          rcases (powL_nil_iff _ k).mp hk3 with hk | hk
          · exact hc (Or.inr (by omega))
          · exact h2 h hk
  | reverse _ ih =>
    intro hf
    exact ih hf

/-! ## Lengths -/

/-- The length abstraction of `info` (`mk_info_rec`,
`seq_decl_plugin.cpp:1765-1890`). -/
def infoLen : ZRE α σ → LenAbs
  | .empty => LenAbs.bounds uintMax 0
  | .all => LenAbs.bounds 0 uintMax
  | .allchar => LenAbs.bounds 1 1
  | .cls _ => LenAbs.bounds 1 1
  | .lit w => LenAbs.bounds w.length w.length
  | .concat r s => (infoLen r).concat (infoLen s)
  | .union r s => (infoLen r).unite (infoLen s)
  | .inter r s => (infoLen r).meet (infoLen s)
  | .diff r _ => infoLen r
  | .comp r => LenAbs.bounds (if nl r = some true then 1 else 0) uintMax
  | .star r => (infoLen r).star
  | .plus r => (infoLen r).plus
  | .opt r => (infoLen r).opt
  | .loop r lo hi =>
    if upperOf hi < lo then LenAbs.bounds uintMax 0 else (infoLen r).loop lo (upperOf hi)
  | .reverse r => infoLen r

theorem infoLen_wf (r : ZRE α σ) : Fits r → (infoLen r).WF := by
  induction r with
  | empty => intro _; exact LenAbs.wf_bounds (Nat.le_refl _) (Nat.zero_le _)
  | all => intro _; exact LenAbs.wf_bounds (Nat.zero_le _) (Nat.le_refl _)
  | allchar => intro _; exact LenAbs.wf_bounds one_le_uintMax one_le_uintMax
  | cls _ => intro _; exact LenAbs.wf_bounds one_le_uintMax one_le_uintMax
  | lit _ => intro hf; exact LenAbs.wf_bounds hf hf
  | concat _ _ ihr ihs =>
    intro hf
    obtain ⟨hr, hs⟩ := hf
    exact LenAbs.wf_concat (ihr hr) (ihs hs)
  | union _ _ ihr ihs =>
    intro hf
    obtain ⟨hr, hs⟩ := hf
    exact LenAbs.wf_unite (ihr hr) (ihs hs)
  | inter _ _ ihr ihs =>
    intro hf
    obtain ⟨hr, hs⟩ := hf
    exact LenAbs.wf_meet (ihr hr) (ihs hs)
  | diff _ _ ihr _ =>
    intro hf
    obtain ⟨hr, _⟩ := hf
    exact ihr hr
  | comp _ _ =>
    intro _
    rw [infoLen]
    refine LenAbs.wf_bounds ?_ (Nat.le_refl _)
    rw [LenAbs.uintMax_eq]
    split <;> omega
  | star _ _ => intro _; exact LenAbs.wf_star _
  | plus _ ih => intro hf; exact LenAbs.wf_plus (ih hf)
  | opt _ ih => intro hf; exact LenAbs.wf_opt (ih hf)
  | loop _ _ _ _ =>
    intro _
    rw [infoLen]
    split
    · exact LenAbs.wf_bounds (Nat.le_refl _) (Nat.zero_le _)
    · exact LenAbs.wf_loop _ _
  | reverse _ ih => intro hf; exact ih hf

/-- The lengths of a word of `P*` are a sum of lengths of words of `P`. -/
theorem starL_lengths {P : List σ → Prop} {M : Nat → Prop} (hP : ∀ u, P u → M u.length)
    {w : List σ} (h : starL P w) : ∃ ns : List Nat, (∀ n ∈ ns, M n) ∧ ns.sum = w.length := by
  induction h with
  | nil => exact ⟨[], fun _ hn => by simp at hn, rfl⟩
  | @step w1 w2 _ h1 _ ih =>
    obtain ⟨ns, hns, hsum⟩ := ih
    refine ⟨w1.length :: ns, fun n hn => ?_, ?_⟩
    · rcases List.mem_cons.mp hn with rfl | hn
      · exact hP _ h1
      · exact hns n hn
    · rw [List.sum_cons, hsum, List.length_append]

/-- The lengths of a word of `Pᵏ` are a sum of `k` lengths of words of `P`. -/
theorem powL_lengths {P : List σ → Prop} {M : Nat → Prop} (hP : ∀ u, P u → M u.length) :
    ∀ (k : Nat) {w : List σ}, powL P k w →
      ∃ ns : List Nat, ns.length = k ∧ (∀ n ∈ ns, M n) ∧ ns.sum = w.length
  | 0, w, h => by
    have hw : w = [] := h
    subst hw
    exact ⟨[], rfl, fun _ hn => by simp at hn, rfl⟩
  | k + 1, _, h => by
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    obtain ⟨ns, hlen, hns, hsum⟩ := powL_lengths hP k h2
    refine ⟨w1.length :: ns, by rw [List.length_cons, hlen], fun n hn => ?_, ?_⟩
    · rcases List.mem_cons.mp hn with rfl | hn
      · exact hP _ h1
      · exact hns n hn
    · rw [List.sum_cons, hsum, List.length_append]

/-- `info` is sound: the abstraction contains the length of every word of the
regex. -/
theorem infoLen_sound [EBA α σ] (r : ZRE α σ) :
    ∀ (w : List σ), Fits r → r.L w → (infoLen r).Mem w.length := by
  induction r with
  | empty => intro _ _ h; exact False.elim h
  | all => intro _ _ _; exact LenAbs.mem_bounds.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  | allchar =>
    intro _ _ h
    obtain ⟨_, rfl⟩ := h
    exact LenAbs.mem_bounds.mpr ⟨Nat.le_refl _, Or.inr (Nat.le_refl _)⟩
  | cls _ =>
    intro _ _ h
    obtain ⟨_, rfl, _⟩ := h
    exact LenAbs.mem_bounds.mpr ⟨Nat.le_refl _, Or.inr (Nat.le_refl _)⟩
  | lit t =>
    intro w _ h
    have hw : w = t := h
    subst hw
    exact LenAbs.mem_bounds.mpr ⟨Nat.le_refl _, Or.inr (Nat.le_refl _)⟩
  | concat r s ihr ihs =>
    intro _ hf h
    obtain ⟨hr, hs⟩ := hf
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    rw [List.length_append]
    exact LenAbs.concat_sound (infoLen_wf r hr) (infoLen_wf s hs) (ihr w1 hr h1) (ihs w2 hs h2)
  | union r s ihr ihs =>
    intro w hf h
    obtain ⟨hr, hs⟩ := hf
    rcases h with h | h
    · exact LenAbs.unite_sound_left (infoLen_wf r hr) (infoLen_wf s hs) (ihr w hr h)
    · exact LenAbs.unite_sound_right (infoLen_wf r hr) (infoLen_wf s hs) (ihs w hs h)
  | inter r s ihr ihs =>
    intro w hf h
    obtain ⟨hr, hs⟩ := hf
    obtain ⟨h1, h2⟩ := h
    exact LenAbs.meet_sound (infoLen_wf r hr) (infoLen_wf s hs) (ihr w hr h1) (ihs w hs h2)
  | diff _ _ ihr _ =>
    intro w hf h
    obtain ⟨hr, _⟩ := hf
    obtain ⟨h1, _⟩ := h
    exact ihr w hr h1
  | comp r _ =>
    intro w hf h
    rw [infoLen]
    refine LenAbs.mem_bounds.mpr ⟨?_, Or.inl rfl⟩
    split
    · rename_i hn
      have h0 := (nl_sound r hf).1 hn
      cases w with
      | nil => exact absurd h0 h
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.zero_le _
  | star r ih =>
    intro w hf h
    have h' : starL r.L w := h
    obtain ⟨ns, hns, hsum⟩ :=
      starL_lengths (M := (infoLen r).Mem) (fun u hu => ih u hf hu) h'
    rw [← hsum]
    exact LenAbs.star_sound (infoLen_wf r hf) hns
  | plus r ih =>
    intro _ hf h
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    obtain ⟨ns, hns, hsum⟩ :=
      starL_lengths (M := (infoLen r).Mem) (fun u hu => ih u hf hu) h2
    rw [List.length_append, ← hsum]
    exact LenAbs.plus_sound (infoLen_wf r hf) (ih w1 hf h1) hns
  | opt _ ih =>
    intro w hf h
    rcases h with rfl | h
    · exact LenAbs.opt_zero _
    · exact LenAbs.opt_sound (ih w hf h)
  | loop r lo hi ih =>
    intro w hf h
    obtain ⟨hfr, hlo⟩ := hf
    obtain ⟨k, hk1, hk2, hk3⟩ := h
    rw [infoLen]
    split
    · rename_i hc
      exfalso
      cases hi with
      | none =>
        simp only [upperOf] at hc
        omega
      | some n =>
        have := hk2 n rfl
        simp only [upperOf] at hc
        omega
    · obtain ⟨ns, hlen, hns, hsum⟩ :=
        powL_lengths (M := (infoLen r).Mem) (fun u hu => ih u hfr hu) k hk3
      rw [← hsum]
      refine LenAbs.loop_sound (infoLen_wf r hfr) hns (by omega) ?_
      cases hi with
      | none => exact Or.inl rfl
      | some n =>
        have := hk2 n rfl
        exact Or.inr (by show ns.length ≤ n; omega)
  | reverse r ih =>
    intro w hf h
    have h' : r.L w.reverse := h
    have := ih _ hf h'
    rw [List.length_reverse] at this
    exact this

/-- `re.min_length` (`rex::min_length`) is a lower bound. -/
theorem lo_le_length [EBA α σ] {r : ZRE α σ} (hf : Fits r) {w : List σ} (h : r.L w) :
    (infoLen r).lo ≤ w.length := by
  obtain ⟨h1, _, _⟩ := infoLen_sound r w hf h
  exact h1

/-- `re.max_length` (`rex::max_length`) is an upper bound unless it is
`UINT_MAX`. -/
theorem length_le_hi [EBA α σ] {r : ZRE α σ} (hf : Fits r) (hhi : (infoLen r).hi ≠ uintMax)
    {w : List σ} (h : r.L w) : w.length ≤ (infoLen r).hi := by
  obtain ⟨_, h2, _⟩ := infoLen_sound r w hf h
  exact h2.resolve_left hhi

/-- A regex whose abstraction is empty has no words. -/
theorem not_L_of_isEmpty_infoLen [EBA α σ] {r : ZRE α σ} (hf : Fits r)
    (he : (infoLen r).isEmpty = true) (w : List σ) : ¬ r.L w :=
  fun h => LenAbs.not_mem_of_isEmpty (infoLen_wf r hf).lo_le he (infoLen_sound r w hf h)

/-! ## The shape of a word's length -/

/-- The character tokens of a word: the units of `length_shape`. -/
def numCh : Word σ S C → Nat
  | [] => 0
  | .ch _ :: w => numCh w + 1
  | .var _ :: w => numCh w

/-- The string tokens of a word, with repetitions: the other leaves of
`length_shape`. -/
def varToks : Word σ S C → List S
  | [] => []
  | .ch _ :: w => varToks w
  | .var x :: w => x :: varToks w

/-- `str.length_shape` (`seq_decl_plugin.cpp:1149-1179`): the number of units,
and the gcd of the multiplicities of the other leaves. -/
def lengthShape [DecidableEq S] (w : Word σ S C) : Nat × Nat :=
  (numCh w, ((varToks w).eraseDups.map fun x => (varToks w).count x).foldl Nat.gcd 0)

theorem lengthShape_fst [DecidableEq S] (w : Word σ S C) : (lengthShape w).1 = numCh w := rfl

theorem lenW_eq (V : Asg σ S C I) (w : Word σ S C) :
    lenW V w = numCh w + ((varToks w).map fun x => (V.str x).length).sum := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    unfold lenW at *
    cases t with
    | ch _ =>
      rw [length_evalW_cons, Tok.length_eval_ch, ih]
      simp only [numCh, varToks]
      omega
    | var x =>
      rw [length_evalW_cons, ih]
      simp only [numCh, varToks, List.map_cons, List.sum_cons, Tok.eval]
      omega

/-- A sum over a list splits into the occurrences of `x` and the rest. -/
theorem sum_map_split [DecidableEq S] (x : S) (f : S → Nat) (l : List S) :
    (l.map f).sum = l.count x * f x + ((l.filter (· != x)).map f).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : y = x
    · have e1 : (y :: l).filter (· != x) = l.filter (· != x) := by simp [h]
      have e2 : (y :: l).count x = l.count x + 1 := by simp [h]
      rw [e1, e2, Nat.add_mul, Nat.one_mul, h]
      omega
    · have e1 : (y :: l).filter (· != x) = y :: l.filter (· != x) := by simp [h]
      have e2 : (y :: l).count x = l.count x := by simp [h]
      rw [e1, e2, List.map_cons, List.sum_cons]
      omega

/-- If `g` divides the multiplicity of every element of a list, it divides
every sum over the list. -/
theorem dvd_sum_map [DecidableEq S] {g : Nat} (f : S → Nat) :
    ∀ (n : Nat) (l : List S), l.length ≤ n → (∀ x ∈ l, g ∣ l.count x) → g ∣ (l.map f).sum
  | _, [], _, _ => Nat.dvd_zero g
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, x :: l, hn, hc => by
    rw [sum_map_split x f (x :: l)]
    have hfl : (x :: l).filter (· != x) = l.filter (· != x) := by simp
    rw [hfl]
    refine Nat.dvd_add (Nat.dvd_trans (hc x List.mem_cons_self) (Nat.dvd_mul_right _ _)) ?_
    refine dvd_sum_map f n _ ?_ ?_
    · have := List.length_filter_le (· != x) l
      simp only [List.length_cons] at hn
      omega
    · intro y hy
      have hy' := List.mem_filter.mp hy
      have hyx : y ≠ x := by simpa using hy'.2
      rw [List.count_filter (p := fun z => z != x) (a := y) hy'.2]
      have e : (x :: l).count y = l.count y := by simp [Ne.symm hyx]
      rw [← e]
      exact hc y (List.mem_cons_of_mem _ hy'.1)

/-- Every value of a word has a length `cst + g·k`, where `(cst, g)` is its
length shape. -/
theorem lenW_shape [DecidableEq S] (V : Asg σ S C I) (w : Word σ S C) :
    ∃ k, lenW V w = (lengthShape w).1 + (lengthShape w).2 * k := by
  have hg : ∀ x ∈ varToks w, (lengthShape w).2 ∣ (varToks w).count x := fun x hx =>
    (LenAbs.foldl_gcd_dvd _ 0).2 _ (List.mem_map.mpr ⟨x, List.mem_eraseDups.mpr hx, rfl⟩)
  obtain ⟨k, hk⟩ := dvd_sum_map (fun x => (V.str x).length) _ _ (Nat.le_refl _) hg
  exact ⟨k, by rw [lenW_eq, hk, lengthShape_fst]⟩

/-! ## `can_be_member` -/

/-- `can_be_member(r, seq)` (`seq_decl_plugin.cpp:933-940`): `false` if no
length of the shape of `seq` has a residue that the abstraction of `r`
admits. -/
def canBeMember [DecidableEq S] (z : ZRE α σ) (w : Word σ S C) : Bool :=
  if (infoLen z).period ≤ 1 then true
  else LenAbs.residueReachable (infoLen z).period (infoLen z).res (lengthShape w).1
    (lengthShape w).2

theorem canBeMember_sound [DecidableEq S] [EBA α σ] {z : ZRE α σ} (hf : Fits z)
    {V : Asg σ S C I} {w : Word σ S C} (h : z.L (evalW V w)) : canBeMember z w = true := by
  unfold canBeMember
  split
  · rfl
  · rename_i hp
    obtain ⟨k, hk⟩ := lenW_shape V w
    obtain ⟨_, _, h3⟩ := infoLen_sound z _ hf h
    have hk' : (evalW V w).length = (lengthShape w).1 + (lengthShape w).2 * k := hk
    rw [hk'] at h3
    exact LenAbs.residueReachable_sound (by omega) h3

/-- The rewrite of `str.in_re s r` to `false` (`seq_rewriter.cpp:4233`) is
sound: no value of `s` is in `L(r)`. -/
theorem not_L_of_canBeMember [DecidableEq S] [EBA α σ] {z : ZRE α σ} (hf : Fits z)
    (V : Asg σ S C I) {w : Word σ S C} (h : canBeMember z w = false) : ¬ z.L (evalW V w) :=
  fun hl => by
    rw [canBeMember_sound hf hl] at h
    cases h

/-! ## Meets -/

/-- The meet of the abstractions of `z₀, zs` (`mem_parikh_split`), in the order
of the C++ fold. -/
def parikhMeet (z₀ : ZRE α σ) (zs : List (ZRE α σ)) : LenAbs :=
  zs.foldl (fun a z => a.meet (infoLen z)) (infoLen z₀)

/-- A meet of well-formed abstractions that all contain `n` is well-formed and
contains `n`. -/
theorem foldl_meet_sound {n : Nat} : ∀ (zs : List (ZRE α σ)) (a : LenAbs), a.WF → a.Mem n →
    (∀ z ∈ zs, (infoLen z).WF ∧ (infoLen z).Mem n) →
    (zs.foldl (fun a z => a.meet (infoLen z)) a).WF ∧
      (zs.foldl (fun a z => a.meet (infoLen z)) a).Mem n
  | [], _, wa, ha, _ => ⟨wa, ha⟩
  | z :: zs, a, wa, ha, hz => by
    rw [List.foldl_cons]
    obtain ⟨wz, hzn⟩ := hz z List.mem_cons_self
    exact foldl_meet_sound zs _ (LenAbs.wf_meet wa wz) (LenAbs.meet_sound wa wz ha hzn)
      fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')

/-! ## Facts -/

/-- A membership fact `w ∈ memb q`, whose Z3 regex `z` contains `L(q)`, puts the
length of `w` in the abstraction of `z`. -/
theorem mem_len_of_holds [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {w : Word σ S C}
    {q : RE α} {z : ZRE α σ} (hqz : ∀ u, Z3SeqProofs.L q u → z.L u) (hf : Fits z)
    (h : (Cstr.mem w (.memb q) : Cstr α σ S C I).Holds T V) : (infoLen z).Mem (lenW V w) :=
  infoLen_sound z _ hf (hqz _ ((View.holds_memb (m := .brz) T q _).mp h))

end LengthAbs

/-- The min-length lemma of the mem facet (O1, `seq_mem_facet.cpp:687-709`): a
membership `w ∈ memb q` whose Z3 regex is `z` gives `len(w) ≥ re.min_length(z)`
with the membership's dependency. The C++ adds it when the bound is
positive. -/
theorem WalkInv.mem_min_length [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {q : RE α}
    {z : SeqRegular.ZRE α σ} {dep : List Λ}
    (hmem : (⟨.mem w (.memb q), dep⟩ : DFact α σ S C I Λ) ∈ fs)
    (hqz : ∀ u, L q u → z.L u) (hf : LengthAbs.Fits z) :
    WalkInv T V D (⟨Cstr.lenGe w (LengthAbs.infoLen z).lo, dep⟩ :: fs) := by
  refine h.derive (ps := [⟨.mem w (.memb q), dep⟩]) ?_ ?_ fun hps => ?_
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact hmem
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact List.Subset.refl _
  · obtain ⟨h1, _, _⟩ := LengthAbs.mem_len_of_holds hqz hf (hps _ List.mem_cons_self)
    exact h1

/-- The max-length lemma of the mem facet (O1, `seq_mem_facet.cpp:687-709`): a
membership `w ∈ memb q` whose Z3 regex is `z` gives `len(w) ≤ re.max_length(z)`
when the bound is not `UINT_MAX`. -/
theorem WalkInv.mem_max_length [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {q : RE α}
    {z : SeqRegular.ZRE α σ} {dep : List Λ}
    (hmem : (⟨.mem w (.memb q), dep⟩ : DFact α σ S C I Λ) ∈ fs)
    (hqz : ∀ u, L q u → z.L u) (hf : LengthAbs.Fits z)
    (hhi : (LengthAbs.infoLen z).hi ≠ uintMax) :
    WalkInv T V D (⟨Cstr.lenLe w (LengthAbs.infoLen z).hi, dep⟩ :: fs) := by
  refine h.derive (ps := [⟨.mem w (.memb q), dep⟩]) ?_ ?_ fun hps => ?_
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact hmem
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact List.Subset.refl _
  · obtain ⟨_, h2, _⟩ := LengthAbs.mem_len_of_holds hqz hf (hps _ List.mem_cons_self)
    exact h2.resolve_left hhi

/-- The conflict of `mem_parikh_split` (O3, `seq_mem_facet.cpp:2011-2069`):
memberships of one word whose dependencies lie in `D` cannot have an empty
meet of abstractions. -/
theorem WalkInv.parikh_conflict [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C}
    {m₀ : LetterCount.MemIn α σ S C Λ} {mems : List (LetterCount.MemIn α σ S C Λ)}
    (hmems : ∀ mi ∈ m₀ :: mems, mi.w = w ∧ mi.fact ∈ fs ∧ mi.dep ⊆ D ∧
      LengthAbs.Fits mi.z ∧ ∀ u, L mi.q u → mi.z.L u)
    (he : (LengthAbs.parikhMeet m₀.z (mems.map (·.z))).isEmpty = true) : False := by
  have hlen : ∀ mi ∈ m₀ :: mems,
      (LengthAbs.infoLen mi.z).WF ∧ (LengthAbs.infoLen mi.z).Mem (lenW V w) := by
    intro mi hmi
    obtain ⟨hw, hfs, hd, hf, hqz⟩ := hmems mi hmi
    refine ⟨LengthAbs.infoLen_wf _ hf, ?_⟩
    rw [← hw]
    exact LengthAbs.mem_len_of_holds (T := T) hqz hf (h _ hfs hd)
  obtain ⟨w0, m0⟩ := hlen m₀ List.mem_cons_self
  obtain ⟨wf, hm⟩ := LengthAbs.foldl_meet_sound (mems.map (·.z)) _ w0 m0 (by
    intro z hz
    obtain ⟨mi, hmi, rfl⟩ := List.mem_map.mp hz
    exact hlen mi (List.mem_cons_of_mem _ hmi))
  exact LenAbs.not_mem_of_isEmpty wf.lo_le he hm

end Z3SeqProofs.NSeq
