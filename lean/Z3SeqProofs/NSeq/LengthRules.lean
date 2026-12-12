import Z3SeqProofs.NSeq.Constraint
import Z3SeqProofs.SeqRegular.Basic
import Z3SeqProofs.SeqRegular.ZRE

/-!
# Length rules of the word-equation and membership facets

Three rules of the nseq search add a length fact or a membership that
bounds a length. This module proves them sound for the walk of
`Constraint.lean`.

* `seq-eq-position` (`eq_propagation::propagate`, `seq_eq_facet.cpp`)
  reads the first active equation. If it has the shape `x·a·r₁ = p·b·r₂`,
  where `x` and `p` are sequence variables and `a` and `b` are units with
  distinct values (`m.are_distinct`), it adds `len(x) ≠ len(p)` with the
  dependency of the equation: different characters cannot occupy the same
  position. `lenW_ne_of_eq_units` is the step, for any prefixes before the
  units, and `WalkInv.eq_position` is the rule (O1).
* `seq-mem-disjoint-letter-length` (`mem_propagation::propagate`,
  `seq_mem_facet.cpp`) reads a disequation `x ≠ y` of two single
  tokens with memberships `x ∈ c*` and `y ∈ c'*` (`star_letter`), where `c`
  and `c'` are different letters. It adds `len(x) + len(y) > 0` with the
  join of the dependencies of the three facts, and removes the
  disequation. Words of `c*` and `c'*` are equal only if both are `ε`, so
  under the two memberships the disequation and the length fact are
  equivalent (`disjoint_letter_iff`). One direction is the rule; the other
  says that the removal loses no solution. The disequation alone implies
  the length fact, so `WalkInv.disjoint_letter` holds for any dependency
  that contains the disequation's, and also when facts are dropped.
* `seq-mem-length-bounds` (`mem_var_bounds_propagation::propagate`,
  `seq_mem_facet.cpp`) reads, for each variable `x` of an active
  membership, the bounds `lo ≤ len(x)` and `len(x) ≤ hi` that the
  arithmetic solver knows, and adds the membership `x ∈ Σ{lo,hi}` with the
  join of the dependencies of the bounds. `varBoundsRE` is the regex that
  it builds, by the same cases, and `loopProper` is
  `seq_util::rex::mk_loop_proper`. `L_varBoundsRE`: its words are those
  whose length is within the bounds. `WalkInv.mem_length_bounds` is the
  rule.
* The bounds are assumption literals.
  `theory_nseq_ambient_context::lower_bound` and
  `theory_nseq_ambient_context::upper_bound` (`seq_nseq_ambient_context.h`)
  read a bound of the arithmetic solver and return, as its dependency, a
  leaf for the literal `len(x) ≥ lo` or `len(x) ≤ hi` itself
  (`ambient_context_i::add_conditional_dep`, `seq_ambient_context.h`). A
  fact that its own dependency entails keeps the walk invariant
  (`WalkInv.assume`).

Modelling choices:

* `seq-eq-position` examines only the first active equation. It needs at
  least three tokens on each side, and sequence variables as the heads.
  Soundness needs none of this, so the rule is stated for any equation of
  the node and any heads. `are_distinct` holds only of distinct values, so
  the units are literals `a ≠ b`.
* `star_letter` matches the Z3 regex of a plain membership's view:
  `re.* (str.to_re "c")` with a one-character string. As in
  `LetterCount.lean`, a membership is read twice: as the fact
  `[x] ∈ memb q`, and as the Z3 regex `z = (lit [c])*` that the C++ matches.
  The caller vouches that `L(q) ⊆ L(z)`. The rule runs only when the eq
  facet is satisfied and the mem facet is structurally satisfied; its
  soundness does not depend on this.
* `mem_var_bounds_propagation` forwards a bound only if it fits an
  `unsigned`; a bound is `none` when it is unknown or does not fit. If
  `hi < lo` it skips the variable: that is an arithmetic conflict, left to
  the arithmetic solver. It marks each variable it handles (`m_done`), which
  only decides when the rule fires. The C++ adds the membership for a single
  variable token; the lemma holds for any word. The C++ joins the
  dependency of each bound that it has; the lemma takes `dlo` and `dhi` as
  given, so a missing bound may come with any dependency, `[]` included.
* With proofs enabled, `lower_bound` and `upper_bound` also add each bound
  literal as a hypothesis of the proof (`add_premise(mk_hypothesis(bound))`),
  and the step `seq-mem-length-bounds` cites the proof of the membership
  that it was read from. The new membership follows from the bounds, not
  from that premise: a proof checker must take them from the hypotheses,
  as `WalkInv.assume` does here.
* The same loop of `mem_propagation::propagate` turns a disequation
  `x ≠ "abc"` into the membership `x ∈ ∁{"abc"}` (`seq-mem-exclude-literal`).
  It is not a length rule: `MemRules.lean` models it
  (`WalkInv.exclude_literal`).
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## Assumption literals -/

/-- An assumption literal (`add_conditional_dep`): under a valuation that
satisfies `D`, a fact that its own dependency entails keeps the walk
invariant. The arithmetic bounds that the mem facet reads are such facts,
with the bound itself as their literal. -/
theorem WalkInv.assume [EBA α σ] {sem : Λ → Asg σ S C I → Prop} {T : Transitions α}
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    (hD : SatDeps sem V D) {c : Cstr α σ S C I} {d : List Λ}
    (hc : SatDeps sem V d → c.Holds T V) : WalkInv T V D (⟨c, d⟩ :: fs) := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hc (hD.mono hfD)
  · exact h f hf hfD

/-! ## `seq-eq-position` -/

/-- `len(u) ≠ len(w)`. -/
def Cstr.lenNe (u w : Word σ S C) : Cstr α σ S C I := .ari fun V => lenW V u ≠ lenW V w

/-- Units whose characters differ cannot occupy the same position: if
`u₁·a·r₁ = u₂·b·r₂` and `a ≠ b`, then the prefixes `u₁` and `u₂` differ in
length. -/
theorem lenW_ne_of_eq_units (V : Asg σ S C I) {u₁ u₂ r₁ r₂ : Word σ S C} {a b : CharTerm σ C}
    (h : evalW V (u₁ ++ .ch a :: r₁) = evalW V (u₂ ++ .ch b :: r₂)) (hab : a.eval V ≠ b.eval V) :
    lenW V u₁ ≠ lenW V u₂ := by
  intro hl
  rw [evalW_append, evalW_append] at h
  exact hab ((evalW_ch_cons_eq_iff V a b r₁ r₂).mp (List.append_inj h hl).2).1

/-- `seq-eq-position` (O1, `eq_propagation::propagate`): the equation
`x·a·r₁ = p·b·r₂` with distinct literals `a ≠ b` gives `len(x) ≠ len(p)`,
with the dependency of the equation. -/
theorem WalkInv.eq_position [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {x p : Tok σ S C} {a b : σ}
    {r₁ r₂ : Word σ S C} {dep : List Λ}
    (heq : (⟨.eq (x :: .ch (.lit a) :: r₁) (p :: .ch (.lit b) :: r₂), dep⟩ :
      DFact α σ S C I Λ) ∈ fs) (hab : a ≠ b) :
    WalkInv T V D (⟨Cstr.lenNe [x] [p], dep⟩ :: fs) := by
  refine h.derive (ps := [⟨.eq (x :: .ch (.lit a) :: r₁) (p :: .ch (.lit b) :: r₂), dep⟩]) ?_ ?_
    fun hps => ?_
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact heq
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact List.Subset.refl _
  · exact lenW_ne_of_eq_units V (u₁ := [x]) (u₂ := [p]) (a := .lit a) (b := .lit b)
      (hps _ List.mem_cons_self) hab

/-! ## `seq-mem-disjoint-letter-length` -/

/-- Every letter of a word of `re.* (str.to_re "c")` is `c`. -/
theorem L_starLetter [EBA α σ] {c : σ} {u : List σ}
    (h : (SeqRegular.ZRE.star (.lit [c]) : SeqRegular.ZRE α σ).L u) : ∀ d ∈ u, d = c := by
  have h' : starL (SeqRegular.ZRE.L (.lit [c] : SeqRegular.ZRE α σ)) u := h
  clear h
  induction h' with
  | nil => exact fun d hd => nomatch hd
  | step _ h1 _ ih =>
    intro d hd
    have h1' : _ = [c] := h1
    rcases List.mem_append.mp hd with hd | hd
    · rw [h1'] at hd
      exact List.mem_singleton.mp hd
    · exact ih d hd

/-- Two different words do not both have length `0`. -/
theorem length_pos_of_ne {X Y : List σ} (h : X ≠ Y) : 0 < X.length + Y.length := by
  apply Nat.pos_of_ne_zero
  intro h0
  apply h
  rw [List.eq_nil_of_length_eq_zero (show X.length = 0 by omega),
    List.eq_nil_of_length_eq_zero (show Y.length = 0 by omega)]

/-- A word over the letter `c` and a word over a different letter `c'`
are equal only if both are empty. -/
theorem ne_of_letters {X Y : List σ} {c c' : σ} (hcc : c ≠ c') (hX : ∀ d ∈ X, d = c)
    (hY : ∀ d ∈ Y, d = c') (hpos : 0 < X.length + Y.length) : X ≠ Y := by
  intro hXY
  cases X with
  | nil =>
    subst hXY
    simp at hpos
  | cons a X =>
    have ha : a ∈ Y := by
      rw [← hXY]
      exact List.mem_cons_self
    exact hcc ((hX a List.mem_cons_self).symm.trans (hY a ha))

theorem lenW_pair (V : Asg σ S C I) (tx ty : Tok σ S C) :
    lenW V [tx, ty] = (evalW V [tx]).length + (evalW V [ty]).length := by
  show (evalW V ([tx] ++ [ty])).length = _
  rw [evalW_append, List.length_append]

/-- Under memberships `x ∈ c*` and `y ∈ c'*` with `c ≠ c'`, the disequation
`x ≠ y` and the length fact `len(x) + len(y) > 0` are equivalent: the
length fact follows from the disequation (the rule), and implies it back
(removing the disequation loses no solution). -/
theorem disjoint_letter_iff [EBA α σ] {T : Transitions α} {V : Asg σ S C I}
    {tx ty : Tok σ S C} {qx qy : RE α} {c c' : σ} (hcc : c ≠ c')
    (hqx : ∀ u, L qx u → (SeqRegular.ZRE.star (.lit [c]) : SeqRegular.ZRE α σ).L u)
    (hqy : ∀ u, L qy u → (SeqRegular.ZRE.star (.lit [c']) : SeqRegular.ZRE α σ).L u)
    (hx : (Cstr.mem [tx] (.memb qx) : Cstr α σ S C I).Holds T V)
    (hy : (Cstr.mem [ty] (.memb qy) : Cstr α σ S C I).Holds T V) :
    (Cstr.neq [tx] [ty] : Cstr α σ S C I).Holds T V ↔
      (Cstr.lenPos [tx, ty] : Cstr α σ S C I).Holds T V := by
  show evalW V [tx] ≠ evalW V [ty] ↔ 0 < lenW V [tx, ty]
  rw [lenW_pair]
  exact ⟨length_pos_of_ne, ne_of_letters hcc
    (L_starLetter (hqx _ ((View.holds_memb (m := .brz) T qx _).mp hx)))
    (L_starLetter (hqy _ ((View.holds_memb (m := .brz) T qy _).mp hy)))⟩

/-- `seq-mem-disjoint-letter-length` (O1, `mem_propagation::propagate`): the
disequation `x ≠ y` gives `len(x) + len(y) > 0`, here with the dependency of
the disequation joined with any `e` (the C++ joins the dependencies of the
two memberships), and the disequation may then be dropped (`fs' ⊆ fs`). -/
theorem WalkInv.disjoint_letter [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {tx ty : Tok σ S C} {d : List Λ}
    (hd : (⟨.neq [tx] [ty], d⟩ : DFact α σ S C I Λ) ∈ fs) (e : List Λ)
    {fs' : List (DFact α σ S C I Λ)} (hsub : fs' ⊆ fs) :
    WalkInv T V D (⟨Cstr.lenPos [tx, ty], d ++ e⟩ :: fs') := by
  have h' : WalkInv T V D (⟨Cstr.lenPos [tx, ty], d ++ e⟩ :: fs) := by
    refine h.derive (ps := [⟨.neq [tx] [ty], d⟩]) ?_ ?_ fun hps => ?_
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact hd
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact List.subset_append_left _ _
    · show 0 < lenW V [tx, ty]
      rw [lenW_pair]
      exact length_pos_of_ne (hps _ List.mem_cons_self)
  exact h'.mono (List.cons_subset_cons _ hsub)

/-! ## `seq-mem-length-bounds` -/

/-- `mk_loop_proper(r, lo, hi)` (`seq_util::rex::mk_loop_proper`): `ε` for
`{0,0}`, `r` itself for `{1,1}`, and the loop `r{lo,hi}` otherwise. -/
def loopProper (r : RE α) (lo hi : Nat) : RE α :=
  if lo = 0 ∧ hi = 0 then .eps
  else if lo = 1 ∧ hi = 1 then r
  else .loop r lo (some hi)

theorem L_loopProper [EBA α σ] (r : RE α) (lo hi : Nat) (w : List σ) :
    L (loopProper r lo hi) w ↔ loopL (L r) lo (some hi) w := by
  unfold loopProper
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    show w = [] ↔ ∃ k, 0 ≤ k ∧ (∀ n, some 0 = some n → k ≤ n) ∧ powL (L r) k w
    constructor
    · intro hw
      exact ⟨0, Nat.le_refl 0, fun n hn => by cases hn; exact Nat.le_refl 0, hw⟩
    · rintro ⟨k, -, hk, hp⟩
      obtain rfl : k = 0 := by
        have := hk 0 rfl
        omega
      exact hp
  · split
    · rename_i _ h
      obtain ⟨rfl, rfl⟩ := h
      show L r w ↔ ∃ k, 1 ≤ k ∧ (∀ n, some 1 = some n → k ≤ n) ∧ powL (L r) k w
      constructor
      · intro hw
        refine ⟨1, Nat.le_refl 1, fun n hn => by cases hn; exact Nat.le_refl 1, ?_⟩
        show ∃ w1 w2, w = w1 ++ w2 ∧ L r w1 ∧ powL (L r) 0 w2
        exact ⟨w, [], (List.append_nil w).symm, hw, rfl⟩
      · rintro ⟨k, hk1, hk, hp⟩
        obtain rfl : k = 1 := by
          have := hk 1 rfl
          omega
        obtain ⟨w1, w2, rfl, h1, h2⟩ := hp
        obtain rfl : w2 = [] := h2
        rwa [List.append_nil]
    · exact Iff.rfl

/-- A repetition of `re.allchar`: the words whose length is within the
bounds. -/
theorem loopL_allChar [EBA α σ] (lo : Nat) (hi : Option Nat) (w : List σ) :
    loopL (L (SeqRegular.allChar : RE α)) lo hi w ↔
      lo ≤ w.length ∧ ∀ n, hi = some n → w.length ≤ n := by
  show loopL (L (.pred EBA.top : RE α)) lo hi w ↔ _
  rw [loopL_pred]
  simp [EBA.models_top]

/-- The membership that `mem_var_bounds_propagation` adds for a variable
with the bounds `lo ≤ len(x)` and `len(x) ≤ hi`, where `none` is no bound:
`mk_loop_proper(re.allchar, lo, hi)` for both bounds, `(_ re.loop lo)
re.allchar` for a lower bound only, `mk_loop_proper(re.allchar, 0, hi)` for
an upper bound only, and nothing without bounds or for `hi < lo`. -/
def varBoundsRE [EBA α σ] : Option Nat → Option Nat → Option (RE α)
  | some lo, some hi =>
    if hi < lo then none else some (loopProper SeqRegular.allChar lo hi)
  | some lo, none => some (.loop SeqRegular.allChar lo none)
  | none, some hi => some (loopProper SeqRegular.allChar 0 hi)
  | none, none => none

theorem L_varBoundsRE [EBA α σ] {lo hi : Option Nat} {r : RE α}
    (h : varBoundsRE lo hi = some r) (w : List σ) :
    L r w ↔ (∀ l, lo = some l → l ≤ w.length) ∧ ∀ n, hi = some n → w.length ≤ n := by
  rcases lo with _ | l <;> rcases hi with _ | n
  · cases h
  · obtain rfl : loopProper SeqRegular.allChar 0 n = r := Option.some.inj h
    rw [L_loopProper, loopL_allChar]
    simp
  · obtain rfl : RE.loop SeqRegular.allChar l none = r := Option.some.inj h
    show loopL (L (SeqRegular.allChar : RE α)) l none w ↔ _
    rw [loopL_allChar]
    simp
  · by_cases hnl : n < l
    · rw [varBoundsRE, ite_eq_left hnl] at h
      cases h
    · rw [varBoundsRE, ite_eq_right hnl] at h
      obtain rfl := Option.some.inj h
      rw [L_loopProper, loopL_allChar]
      simp

/-! The cases of `mem_var_bounds_propagation` and of `mk_loop_proper`. -/

example [EBA α σ] : varBoundsRE (σ := σ) (some 2) (some 1) = (none : Option (RE α)) := rfl

example [EBA α σ] : varBoundsRE (σ := σ) (some 0) (some 0) = some (.eps : RE α) := rfl

example [EBA α σ] : varBoundsRE (σ := σ) none (some 0) = some (.eps : RE α) := rfl

example [EBA α σ] :
    varBoundsRE (σ := σ) (some 1) (some 1) = some (SeqRegular.allChar (σ := σ) : RE α) := rfl

example [EBA α σ] :
    varBoundsRE (σ := σ) (some 3) none = some (.loop (SeqRegular.allChar (σ := σ)) 3 none : RE α) :=
  rfl

example [EBA α σ] :
    varBoundsRE (σ := σ) none (some 4) =
      some (.loop (SeqRegular.allChar (σ := σ)) 0 (some 4) : RE α) := rfl

/-- `seq-mem-length-bounds` (O1, `mem_var_bounds_propagation::propagate`):
the bounds `lo ≤ len(w)` and `len(w) ≤ hi`, as facts of the node with
dependencies `dlo` and `dhi`, give `w ∈ varBoundsRE lo hi` with the
dependency `dlo ++ dhi`. -/
theorem WalkInv.mem_length_bounds [EBA α σ] {T : Transitions α} {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C}
    {lo hi : Option Nat} {dlo dhi : List Λ}
    (hlo : ∀ l, lo = some l → (⟨Cstr.lenGe w l, dlo⟩ : DFact α σ S C I Λ) ∈ fs)
    (hhi : ∀ n, hi = some n → (⟨Cstr.lenLe w n, dhi⟩ : DFact α σ S C I Λ) ∈ fs)
    {r : RE α} (hr : varBoundsRE lo hi = some r) :
    WalkInv T V D (⟨.mem w (.memb r), dlo ++ dhi⟩ :: fs) := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · show (View.memb r : View α .brz).Holds T (evalW V w)
    rw [View.holds_memb, L_varBoundsRE hr]
    exact ⟨fun l hl => h _ (hlo l hl) (List.Subset.trans (List.subset_append_left _ _) hfD),
      fun n hn => h _ (hhi n hn) (List.Subset.trans (List.subset_append_right _ _) hfD)⟩
  · exact h f hf hfD

end Z3SeqProofs.NSeq
