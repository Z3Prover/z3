import Z3SeqProofs.NSeq.NielsenSplit
import Z3SeqProofs.NSeq.LengthAbs

/-!
# Equation rules of the word-equation facet

Before the splits of `NielsenSplit.lean`, the word-equation facet
(`seq_eq_facet.cpp`) simplifies each equation, and it keeps a log of the
substitutions it has made. This module proves the simplification steps
sound and extends the walk invariant of `Constraint.lean` to the log.

* **The log.** `apply_subst` (lines 48-68) pushes each substitution on the
  log of the node, with its dependency (line 54), and joins the dependencies
  of the facts it rewrites (lines 61-63); a child node clones the log
  (line 73). `LogInv` says that every entry of the log whose dependency is
  assumed holds, and `NodeInv` pairs it with `WalkInv`. The steps that
  substitute push on the log (`NodeInv.subst`, `NodeInv.apply`); the others
  keep it (`NodeInv.withWalk`).
* **Elimination.** `eliminate` (lines 135-158) replaces each token that has
  an entry in the log (`get_subst`, lines 116-127, newest entry first) by
  the elimination of its substitute, and joins the dependencies of the
  entries it uses. `elim` models it with fuel, and `elim_sound` proves it
  sound for any fuel. The facts of a node are eliminated on entry
  (`tokenize`, `theory_nseq.cpp:396-401`): `NodeInv.elimEq`,
  `NodeInv.elimNeq`, `NodeInv.elimMem`.
* **`simplify_equation`** (lines 196-322):
  - `reduce_eq` (line 208) either finds a clash (lines 208-216,
    `WalkInv.reduce_clash`) or replaces the sides (lines 219-226,
    `WalkInv.reduce`).
  - The new equations of `reduce_eq` (lines 230-283) get the dependency of
    the equation (line 234) and are eliminated (lines 243 and 246,
    `NodeInv.elimEq`). Element equations are wrapped as unit equations
    (lines 237-240, `NodeInv.elimChEq`); the others are added as facts
    (`seq-eq-factor`, lines 281-282).
  - A unit equation `a = b` is a conflict if `a` and `b` are distinct
    values (`are_distinct`, lines 255-258, `WalkInv.chEq_dist`) or if the
    context has `a ≠ b` (`literal_if_false`, lines 260-266,
    `WalkInv.chEq_conflict`). Otherwise it becomes `a = b` (`seq-eq-unit`,
    line 267, `WalkInv.unitEq`), and a non-value is substituted by a value
    (lines 268-278, `NodeInv.unitSubst`). Equations of other sorts get the
    same checks and become assumptions, without a substitution.
  - `seq-eq-empty` (lines 288-302): if one side is empty, so is every token
    of the other side. A unit there is a conflict (lines 294-298,
    `WalkInv.emptySide_conflict`); a variable is substituted by `ε` (line
    300, `NodeInv.emptySide`). An equation with both sides empty is removed
    (lines 304-306).
  - `seq-eq-solve` (lines 308-320): an equation `x = r` substitutes `x := r`
    (`NodeInv.solve`).
* **`reduce_eq`** (`seq_rewriter.cpp:5771-5791`) chains reductions. Its
  contract, `ReduceSound`, is closed under chaining (`ReduceSound.andThen`)
  and iteration (`ReduceSound.iter`). `reduceDir` models `reduce_front` and
  `reduce_back` (lines 5643 and 5579, `reduceDir_sound`), and `bagCutFront`
  and `bagCutBack` model `split_bag` (lines 5719-5762). The other steps
  (lines 6107, 6198, 6236, 6263 and 6321) are covered by the contract only.
* **`eq_split::split`** (lines 888-962) cuts an equation at a split point
  (`find_eq_split_point`, lines 821-886) where the two prefixes have the
  same multiset of variables, so that their lengths differ by a constant
  (`splitPad_eq`). If the constant is not zero, a fresh pad (line 919) is
  appended to the shorter prefix and prepended to the other suffix. The two
  equations and their length constraints (lines 947-956) are committed
  (`WalkInv.eqSplit`); the pad is a skolem (`eqSplitSk`).
* **Lifts.** The steps of `NielsenSplit.lean` keep the node invariant:
  `NodeInv.fiveWay`, `NodeInv.blockSplit`, `NodeInv.charEq`,
  `NodeInv.lengthAlign`. Model completion (lines 1299-1761) substitutes
  assumptions (lines 1349, 1427 and 1761): `NodeInv.assumeSubst`.

Modelling choices:

* The cycle guard of `eliminate` is vacuous: it marks a token (line 141),
  but resets the marks (line 148) before it tests them (line 150). So
  `elim` takes fuel, and it is sound for any fuel.
* `are_distinct`, `literal_if_false` and `is_var` are oracles. The occurs
  check of `seq-eq-solve` (line 315) only serves termination.
* String literals are sequences of units (`ofLit`). `reduceDir` reports a
  clash wherever `dist` does, while the C++ leaves a unit against a literal
  to line 255. Both are sound, and which side is which does not matter.
* `split_bag` cuts the same number of tokens from the two sides: its back
  loop counts from the ends (line 5729), its front loop from the starts
  (line 5745). `bagCutBack` and `bagCutFront` take the cut points as
  functions of the sides, which covers both loops; each cut is one step,
  and `reduceIter` repeats a reduction.
* The pad is keyed by the two sides of the equation (line 919), and the
  split point is a function of them, so there is one definition per key.
* `NewEq.other` is an arithmetic fact; its conflicts go through
  `WalkInv.conflict`.
* Dropping facts is `WalkInv.mono` and `NodeInv.mono`.
* Powers are not modelled, nor the power substitutions of the membership
  facet (`seq_mem_facet.cpp:1070` and 1099).
-/

namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## The substitution log -/

/-- An entry `tok := repl` of the substitution log of a node, with its
dependency (`apply_subst`, line 54). -/
structure SubstEntry (σ S C Λ : Type) where
  tok : Tok σ S C
  repl : Word σ S C
  dep : List Λ

/-- The log invariant: every entry whose dependency lies in `D` holds under
`V`. -/
def LogInv (V : Asg σ S C I) (D : List Λ) (log : List (SubstEntry σ S C Λ)) : Prop :=
  ∀ e ∈ log, e.dep ⊆ D → evalW V e.repl = e.tok.eval V

theorem LogInv.nil (V : Asg σ S C I) (D : List Λ) :
    LogInv V D ([] : List (SubstEntry σ S C Λ)) :=
  fun _ he => absurd he List.not_mem_nil

/-- Pushing a substitution that is justified under its dependency keeps the
log invariant. -/
theorem LogInv.push {V : Asg σ S C I} {D : List Λ} {log : List (SubstEntry σ S C Λ)}
    (h : LogInv V D log) {x : Tok σ S C} {r : Word σ S C} {d : List Λ}
    (hx : d ⊆ D → evalW V r = x.eval V) : LogInv V D (⟨x, r, d⟩ :: log) := by
  intro e he heD
  rcases List.mem_cons.mp he with rfl | he
  · exact hx heD
  · exact h e he heD

/-- The log of a branch: its substitution, if any, is pushed with the
dependency of the split. -/
def logPush (d : List Λ) (log : List (SubstEntry σ S C Λ)) :
    Option (Tok σ S C × Word σ S C) → List (SubstEntry σ S C Λ)
  | some (x, r) => ⟨x, r, d⟩ :: log
  | none => log

theorem LogInv.rest {V : Asg σ S C I} {D : List Λ} {log : List (SubstEntry σ S C Λ)}
    (h : LogInv V D log) {d : List Λ} {s : Option (Tok σ S C × Word σ S C)}
    (hs : d ⊆ D → SubstHolds V s) : LogInv V D (logPush d log s) := by
  rcases s with _ | ⟨x, r⟩
  · exact h
  · exact h.push hs

/-! ## The node invariant -/

section Node
variable [EBA α σ]

/-- The invariant of a node: its facts (`WalkInv`) and its log
(`LogInv`). -/
structure NodeInv (T : Transitions α) (V : Asg σ S C I) (D : List Λ)
    (fs : List (DFact α σ S C I Λ)) (log : List (SubstEntry σ S C Λ)) : Prop where
  walk : WalkInv T V D fs
  logInv : LogInv V D log

/-- Dropping facts keeps the node invariant. -/
theorem NodeInv.mono {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs fs' : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) (hsub : fs' ⊆ fs) : NodeInv T V D fs' log :=
  ⟨h.walk.mono hsub, h.logInv⟩

/-- A step that keeps the log. -/
theorem NodeInv.withWalk {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs fs' : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) (hw : WalkInv T V D fs') : NodeInv T V D fs' log :=
  ⟨hw, h.logInv⟩

/-- Adding a fact that holds under its dependency keeps the walk
invariant. -/
theorem WalkInv.cons {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {c : Cstr α σ S C I} {d : List Λ}
    (hc : d ⊆ D → c.Holds T V) : WalkInv T V D (⟨c, d⟩ :: fs) := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hc hfD
  · exact h f hf hfD

/-- The root: facts that their own dependency entails, and an empty log. -/
theorem NodeInv.root {sem : Λ → Asg σ S C I → Prop} {T : Transitions α} {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)}
    (hfs : ∀ f ∈ fs, SatDeps sem V f.dep → f.cstr.Holds T V) (hD : SatDeps sem V D) :
    NodeInv T V D fs ([] : List (SubstEntry σ S C Λ)) :=
  ⟨walkInv_of_entailed hfs hD, LogInv.nil V D⟩

end Node

/-! ## Reductions -/

/-- A new equation of a reduction: of words, of units, or another fact. -/
inductive NewEq (σ S C I : Type) where
  | word (l r : Word σ S C)
  | elem (a b : CharTerm σ C)
  | other (p : Asg σ S C I → Prop)

def NewEq.Holds (V : Asg σ S C I) : NewEq σ S C I → Prop
  | .word l r => evalW V l = evalW V r
  | .elem a b => a.eval V = b.eval V
  | .other p => p V

/-- The fact of a new equation. -/
def NewEq.toCstr : NewEq σ S C I → Cstr α σ S C I
  | .word l r => .eq l r
  | .elem a b => .chEq a b
  | .other p => .ari p

theorem NewEq.holds_toCstr [EBA α σ] (T : Transitions α) (V : Asg σ S C I)
    (e : NewEq σ S C I) : (e.toCstr : Cstr α σ S C I).Holds T V ↔ e.Holds V := by
  cases e <;> exact Iff.rfl

/-- The result of a reduction: the new sides and the new equations. -/
structure Reduced (σ S C I : Type) where
  lhs : Word σ S C
  rhs : Word σ S C
  new : List (NewEq σ S C I)

/-- The contract of a reduction of an equation (`reduce_eq`): if the
equation holds, the reduction does not report a clash (`none`), and the new
sides and the new equations hold. -/
def ReduceSound (V : Asg σ S C I)
    (reduce : Word σ S C → Word σ S C → Option (Reduced σ S C I)) : Prop :=
  ∀ L R, evalW V L = evalW V R →
    ∃ res, reduce L R = some res ∧ evalW V res.lhs = evalW V res.rhs ∧
      ∀ e ∈ res.new, e.Holds V

/-- Two reductions in sequence; the new equations accumulate. -/
def reduceThen (r r' : Word σ S C → Word σ S C → Option (Reduced σ S C I))
    (L R : Word σ S C) : Option (Reduced σ S C I) :=
  (r L R).bind fun res =>
    (r' res.lhs res.rhs).map fun res' => ⟨res'.lhs, res'.rhs, res.new ++ res'.new⟩

theorem ReduceSound.andThen {V : Asg σ S C I}
    {r r' : Word σ S C → Word σ S C → Option (Reduced σ S C I)}
    (h : ReduceSound V r) (h' : ReduceSound V r') : ReduceSound V (reduceThen r r') := by
  intro L R hLR
  obtain ⟨res, hr, he, hn⟩ := h L R hLR
  obtain ⟨res', hr', he', hn'⟩ := h' res.lhs res.rhs he
  refine ⟨⟨res'.lhs, res'.rhs, res.new ++ res'.new⟩, ?_, he', ?_⟩
  · unfold reduceThen
    rw [hr, Option.bind_some, hr', Option.map_some]
  · intro e hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hn e hm
    · exact hn' e hm

/-- The reduction that does nothing. -/
def reduceId (L R : Word σ S C) : Option (Reduced σ S C I) := some ⟨L, R, []⟩

theorem ReduceSound.id (V : Asg σ S C I) : ReduceSound V (reduceId (I := I)) :=
  fun L R h => ⟨⟨L, R, []⟩, rfl, h, fun _ he => absurd he List.not_mem_nil⟩

/-- A reduction repeated `n` times. -/
def reduceIter (r : Word σ S C → Word σ S C → Option (Reduced σ S C I)) :
    Nat → Word σ S C → Word σ S C → Option (Reduced σ S C I)
  | 0 => reduceId
  | n + 1 => reduceThen r (reduceIter r n)

theorem ReduceSound.iter {V : Asg σ S C I}
    {r : Word σ S C → Word σ S C → Option (Reduced σ S C I)} (h : ReduceSound V r) :
    ∀ n, ReduceSound V (reduceIter r n)
  | 0 => ReduceSound.id V
  | n + 1 => h.andThen (ReduceSound.iter h n)

/-! ## Words -/

theorem lenW_cons (V : Asg σ S C I) (t : Tok σ S C) (w : Word σ S C) :
    lenW V (t :: w) = (t.eval V).length + lenW V w :=
  length_evalW_cons V t w

/-- Words with the same tokens have the same length. -/
theorem lenW_perm (V : Asg σ S C I) {u w : Word σ S C} (h : u.Perm w) :
    lenW V u = lenW V w := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [lenW_cons, lenW_cons, ih]
  | swap _ _ _ => simp only [lenW_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `p·p' = q·q'` with `q` no longer than `p` cuts `p` after `q`. -/
theorem append_split_of_le {β : Type} {p p' q q' : List β} (h : p ++ p' = q ++ q')
    (hl : q.length ≤ p.length) :
    p = q ++ p.drop q.length ∧ p.drop q.length ++ p' = q' := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · rw [List.length_append] at hl
    obtain rfl : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp
  · rw [List.drop_left]
    exact ⟨rfl, rfl⟩

/-- If a word evaluates to `ε`, so does each of its tokens. -/
theorem evalW_eq_nil_of_mem {V : Asg σ S C I} {w : Word σ S C} {t : Tok σ S C}
    (hw : evalW V w = []) (ht : t ∈ w) : t.eval V = [] := by
  have hl := length_le_of_mem V ht
  rw [hw, List.length_nil] at hl
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)

theorem varsW_mono {u w : Word σ S C} (h : u ⊆ w) :
    (varsW u : List (Var S C I)) ⊆ varsW w := by
  intro v hv
  obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨t, h ht, hvt⟩

theorem Asg.oriented_oriented (V : Asg σ S C I) (fwd : Bool) :
    (V.oriented fwd).oriented fwd = V := by
  cases fwd
  · exact Asg.rev_rev V
  · rfl

/-! ## Equation split -/

/-- The difference of the numbers of units of the prefixes `L[..i]` and
`R[..j]`. -/
def splitPad (L R : Word σ S C) (i j : Nat) : Int :=
  (LengthAbs.numCh (L.take i) : Int) - LengthAbs.numCh (R.take j)

/-- If the prefixes have the same variables, their lengths differ by
`splitPad`. -/
theorem splitPad_eq (V : Asg σ S C I) {L R : Word σ S C} {i j : Nat}
    (hbal : (LengthAbs.varToks (L.take i)).Perm (LengthAbs.varToks (R.take j))) :
    (lenW V (L.take i) : Int) - lenW V (R.take j) = splitPad L R i j := by
  rw [LengthAbs.lenW_eq V (L.take i), LengthAbs.lenW_eq V (R.take j)]
  have hs := (hbal.map fun x => (V.str x).length).sum_nat
  unfold splitPad
  omega

/-- The two equations of `eq_split::split` (lines 947-956) at the split
point `(i, j)`, with the pad `p` (line 919) after the shorter prefix and
before the other suffix. -/
def eqSplitEqs (L R : Word σ S C) (i j : Nat) (p : S) :
    (Word σ S C × Word σ S C) × (Word σ S C × Word σ S C) :=
  if splitPad L R i j = 0 then ((L.take i, R.take j), (L.drop i, R.drop j))
  else if 0 < splitPad L R i j then
    ((L.take i, R.take j ++ [.var p]), (.var p :: L.drop i, R.drop j))
  else ((L.take i ++ [.var p], R.take j), (L.drop i, .var p :: R.drop j))

/-- The definitional value of the pad: the excess of the longer prefix. -/
def padVal (V : Asg σ S C I) (L R : Word σ S C) (i j : Nat) : List σ :=
  if 0 < splitPad L R i j then (evalW V (L.take i)).drop (lenW V (R.take j))
  else (evalW V (R.take j)).drop (lenW V (L.take i))

/-- Both equations of the split hold if the equation does and the pad has
its definitional value. -/
theorem eqSplitEqs_holds {V : Asg σ S C I} {L R : Word σ S C} {i j : Nat} {p : S}
    (he : evalW V L = evalW V R)
    (hbal : (LengthAbs.varToks (L.take i)).Perm (LengthAbs.varToks (R.take j)))
    (hp : splitPad L R i j ≠ 0 → V.str p = padVal V L R i j) :
    evalW V (eqSplitEqs L R i j p).1.1 = evalW V (eqSplitEqs L R i j p).1.2 ∧
      evalW V (eqSplitEqs L R i j p).2.1 = evalW V (eqSplitEqs L R i j p).2.2 := by
  have hP : evalW V (L.take i) ++ evalW V (L.drop i) =
      evalW V (R.take j) ++ evalW V (R.drop j) := by
    rw [← evalW_append, ← evalW_append, List.take_append_drop, List.take_append_drop]
    exact he
  have hk := splitPad_eq V hbal
  have hlL : (evalW V (L.take i)).length = lenW V (L.take i) := rfl
  have hlR : (evalW V (R.take j)).length = lenW V (R.take j) := rfl
  unfold eqSplitEqs
  rcases Int.lt_trichotomy (splitPad L R i j) 0 with hneg | h0 | hpos
  · have hne : splitPad L R i j ≠ 0 := by omega
    have hnpos : ¬(0 < splitPad L R i j) := by omega
    rw [ite_eq_right hne, ite_eq_right hnpos]
    have hpv : V.str p = (evalW V (R.take j)).drop (lenW V (L.take i)) := by
      rw [hp hne]
      unfold padVal
      rw [ite_eq_right hnpos]
    obtain ⟨e₁, e₂⟩ := append_split_of_le hP.symm (by omega)
    refine ⟨?_, ?_⟩
    · show evalW V (L.take i ++ [.var p]) = evalW V (R.take j)
      rw [evalW_append, evalW_singleton]
      show evalW V (L.take i) ++ V.str p = evalW V (R.take j)
      rw [hpv]
      exact e₁.symm
    · show evalW V (L.drop i) = V.str p ++ evalW V (R.drop j)
      rw [hpv]
      exact e₂.symm
  · rw [ite_eq_left h0]
    have hlen : (evalW V (L.take i)).length = (evalW V (R.take j)).length := by omega
    exact List.append_inj hP hlen
  · have hne : splitPad L R i j ≠ 0 := by omega
    rw [ite_eq_right hne, ite_eq_left hpos]
    have hpv : V.str p = (evalW V (L.take i)).drop (lenW V (R.take j)) := by
      rw [hp hne]
      unfold padVal
      rw [ite_eq_left hpos]
    obtain ⟨e₁, e₂⟩ := append_split_of_le hP (by omega)
    refine ⟨?_, ?_⟩
    · show evalW V (L.take i) = evalW V (R.take j ++ [.var p])
      rw [evalW_append, evalW_singleton]
      show evalW V (L.take i) = evalW V (R.take j) ++ V.str p
      rw [hpv]
      exact e₁
    · show V.str p ++ evalW V (L.drop i) = evalW V (R.drop j)
      rw [hpv]
      exact e₂

/-- The length of the pad is the difference of the lengths of the
prefixes. -/
theorem lenW_pad {V : Asg σ S C I} {L R : Word σ S C} {i j : Nat} {p : S}
    (hbal : (LengthAbs.varToks (L.take i)).Perm (LengthAbs.varToks (R.take j)))
    (hp : splitPad L R i j ≠ 0 → V.str p = padVal V L R i j) (hz : splitPad L R i j ≠ 0) :
    lenW V [.var p] = (splitPad L R i j).natAbs := by
  have hk := splitPad_eq V hbal
  have hlL : (evalW V (L.take i)).length = lenW V (L.take i) := rfl
  have hlR : (evalW V (R.take j)).length = lenW V (R.take j) := rfl
  rw [lenW_var, hp hz]
  unfold padVal
  by_cases hpos : 0 < splitPad L R i j
  · rw [ite_eq_left hpos, List.length_drop]
    omega
  · rw [ite_eq_right hpos, List.length_drop]
    omega

/-- The facts of `eq_split::split` (lines 947-956): the two equations, the
length of the pad if there is one, and the length equations of the two
equations. -/
def eqSplitCstrs (L R : Word σ S C) (i j : Nat) (p : S) : List (Cstr α σ S C I) :=
  [.eq (eqSplitEqs L R i j p).1.1 (eqSplitEqs L R i j p).1.2,
    .eq (eqSplitEqs L R i j p).2.1 (eqSplitEqs L R i j p).2.2] ++
  (if splitPad L R i j = 0 then [] else
    [.ari fun W => lenW W [.var p] = (splitPad L R i j).natAbs]) ++
  [.lenEq (eqSplitEqs L R i j p).1.1 (eqSplitEqs L R i j p).1.2,
    .lenEq (eqSplitEqs L R i j p).2.1 (eqSplitEqs L R i j p).2.2]

section Pad
variable [DecidableEq S]

/-- The pad of `eq_split::split` (line 919) as a skolem. Its definitional
value, the excess of the longer prefix, reads the two sides. -/
def eqSplitSk (L R : Word σ S C) (i j : Nat) (p : S)
    (hp : Var.str p ∉ (varsW L ++ varsW R : List (Var S C I))) : Skolem σ S C I :=
  Skolem.ofStr p (varsW L ++ varsW R) (fun V => padVal V L R i j) hp fun V V' hr => by
    have hL : ∀ n, evalW V (L.take n) = evalW V' (L.take n) := fun n =>
      evalW_congr_vars fun v hv =>
        hr v (List.mem_append_left _ (varsW_mono (List.take_subset n L) hv))
    have hR : ∀ n, evalW V (R.take n) = evalW V' (R.take n) := fun n =>
      evalW_congr_vars fun v hv =>
        hr v (List.mem_append_right _ (varsW_mono (List.take_subset n R) hv))
    show padVal V L R i j = padVal V' L R i j
    unfold padVal lenW
    rw [hL i, hR j]

theorem eqSplitSk_def {L R : Word σ S C} {i j : Nat} {p : S}
    {hp : Var.str p ∉ (varsW L ++ varsW R : List (Var S C I))}
    {ks : List (Skolem σ S C I)} {V : Asg σ S C I} (hk : eqSplitSk L R i j p hp ∈ ks)
    (hV : SkSat ks V) : V.str p = padVal V L R i j :=
  hV _ hk

end Pad

/-! ## The steps keep the walk invariant -/

section Steps
variable [EBA α σ]

theorem eqSplitCstrs_holds (T : Transitions α) {V : Asg σ S C I} {L R : Word σ S C}
    {i j : Nat} {p : S} (he : evalW V L = evalW V R)
    (hbal : (LengthAbs.varToks (L.take i)).Perm (LengthAbs.varToks (R.take j)))
    (hp : splitPad L R i j ≠ 0 → V.str p = padVal V L R i j) :
    ∀ c ∈ (eqSplitCstrs L R i j p : List (Cstr α σ S C I)), c.Holds T V := by
  obtain ⟨e₁, e₂⟩ := eqSplitEqs_holds (p := p) he hbal hp
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact e₁
      · obtain rfl := List.mem_singleton.mp hc
        exact e₂
    · by_cases hz : splitPad L R i j = 0
      · rw [ite_eq_left hz] at hc
        exact absurd hc List.not_mem_nil
      · rw [ite_eq_right hz] at hc
        obtain rfl := List.mem_singleton.mp hc
        exact lenW_pad hbal hp hz
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact congrArg List.length e₁
    · obtain rfl := List.mem_singleton.mp hc
      exact congrArg List.length e₂

/-- `eq_split::split` (lines 888-962) keeps the walk invariant: at a split
point where the prefixes have the same variables, if the pad has its
definitional value, its facts hold with the dependency of the equation. -/
theorem WalkInv.eqSplit {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.eq L R, d⟩ : DFact α σ S C I Λ) ∈ fs) {i j : Nat} {p : S}
    (hbal : (LengthAbs.varToks (L.take i)).Perm (LengthAbs.varToks (R.take j)))
    (hp : splitPad L R i j ≠ 0 → V.str p = padVal V L R i j) :
    WalkInv T V D ((eqSplitCstrs L R i j p).map (fun c => DFact.mk c d) ++ fs) := by
  intro f hf' hfD
  rcases List.mem_append.mp hf' with hf' | hf'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf'
    exact eqSplitCstrs_holds T (h _ hf hfD) hbal hp c hc
  · exact h f hf' hfD

/-- A clash of `reduce_eq` (lines 208-216) is a conflict. -/
theorem WalkInv.reduce_clash {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {reduce : Word σ S C → Word σ S C → Option (Reduced σ S C I)} (hred : ReduceSound V reduce)
    {L R : Word σ S C} {d : List Λ} (hf : (⟨.eq L R, d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hnone : reduce L R = none) (hdD : d ⊆ D) : False := by
  obtain ⟨_, hr, _⟩ := hred L R (h _ hf hdD)
  exact Option.some_ne_none _ (hr.symm.trans hnone)

/-- `reduce_eq` replaces the sides (lines 219-226) and adds the new
equations (lines 230-283), all with the dependency of the equation. -/
theorem WalkInv.reduce {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {reduce : Word σ S C → Word σ S C → Option (Reduced σ S C I)} (hred : ReduceSound V reduce)
    {L R : Word σ S C} {d : List Λ} (hf : (⟨.eq L R, d⟩ : DFact α σ S C I Λ) ∈ fs)
    {res : Reduced σ S C I} (hr : reduce L R = some res) :
    WalkInv T V D (⟨.eq res.lhs res.rhs, d⟩ ::
      (res.new.map (fun e => (⟨e.toCstr, d⟩ : DFact α σ S C I Λ)) ++ fs)) := by
  have hres : d ⊆ D → evalW V res.lhs = evalW V res.rhs ∧ ∀ e ∈ res.new, e.Holds V := by
    intro hdD
    obtain ⟨res', hr', he, hn⟩ := hred L R (h _ hf hdD)
    obtain rfl : res = res' := Option.some.inj (hr.symm.trans hr')
    exact ⟨he, hn⟩
  intro f hf' hfD
  rcases List.mem_cons.mp hf' with rfl | hf'
  · exact (hres hfD).1
  · rcases List.mem_append.mp hf' with hf' | hf'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf'
      exact (NewEq.holds_toCstr T V e).mpr ((hres hfD).2 e he)
    · exact h f hf' hfD

/-- `seq-eq-unit` (line 267): a unit equation becomes an equation of its
elements. -/
theorem WalkInv.unitEq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {a b : CharTerm σ C} {d : List Λ}
    (hf : (⟨.eq [.ch a] [.ch b], d⟩ : DFact α σ S C I Λ) ∈ fs) :
    WalkInv T V D (⟨.chEq a b, d⟩ :: fs) :=
  h.cons fun hdD => ((evalW_ch_cons_eq_iff V a b [] []).mp (h _ hf hdD)).1

/-- `are_distinct` (lines 255-258): an equation of distinct values is a
conflict. -/
theorem WalkInv.chEq_dist {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) {a b : CharTerm σ C} {d : List Λ}
    (hf : (⟨.chEq a b, d⟩ : DFact α σ S C I Λ) ∈ fs) (hd : dist a b = true) (hdD : d ⊆ D) :
    False :=
  hdist a b hd (h _ hf hdD)

/-- `literal_if_false` (lines 260-266): an equation whose disequation is in
the context is a conflict. -/
theorem WalkInv.chEq_conflict {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {a b : CharTerm σ C}
    {d d' : List Λ} (hf : (⟨.chEq a b, d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hne : (⟨.chNe a b, d'⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ++ d' ⊆ D) : False := by
  have hdD' := List.append_subset.mp hdD
  exact h _ hne hdD'.2 (h _ hf hdD'.1)

/-- `seq-eq-empty` (lines 288-302): the other side of an equation with an
empty side is empty, under any dependency `d` that contains the
equation's. -/
theorem WalkInv.emptySide_nil {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {df d : List Λ}
    (hf : (⟨.eq [] w, df⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq w [], df⟩ : DFact α σ S C I Λ) ∈ fs)
    (hd : df ⊆ d) (hdD : d ⊆ D) : evalW V w = [] := by
  rcases hf with hf | hf
  · exact Eq.symm (h _ hf (List.Subset.trans hd hdD))
  · exact h _ hf (List.Subset.trans hd hdD)

/-- `seq-eq-empty` (lines 294-298): a unit against an empty side is a
conflict. -/
theorem WalkInv.emptySide_conflict {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {df d : List Λ}
    (hf : (⟨.eq [] w, df⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq w [], df⟩ : DFact α σ S C I Λ) ∈ fs)
    (hd : df ⊆ d) {c : CharTerm σ C} (hc : Tok.ch c ∈ w) (hdD : d ⊆ D) : False :=
  List.cons_ne_nil _ _ (evalW_eq_nil_of_mem (h.emptySide_nil hf hd hdD) hc)

end Steps

/-! ## Elimination and the reductions of `reduce_eq` -/

section Elim
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `get_subst` (lines 116-127): the newest entry of the log for the token
`t`. -/
def getSubst (log : List (SubstEntry σ S C Λ)) (t : Tok σ S C) :
    Option (SubstEntry σ S C Λ) :=
  log.find? fun e => decide (e.tok = t)

/-- One token of `eliminate`: a token with an entry in the log is replaced
by the elimination `k` of its substitute, and the dependencies are
joined. -/
def elimStep (log : List (SubstEntry σ S C Λ)) (k : Word σ S C → Word σ S C × List Λ)
    (t : Tok σ S C) (acc : Word σ S C × List Λ) : Word σ S C × List Λ :=
  match getSubst log t with
  | some e => ((k e.repl).1 ++ acc.1, e.dep ++ (k e.repl).2 ++ acc.2)
  | none => (t :: acc.1, acc.2)

/-- `eliminate` (lines 135-158), with fuel for the recursion. -/
def elim (log : List (SubstEntry σ S C Λ)) : Nat → Word σ S C → Word σ S C × List Λ
  | 0, w => (w, [])
  | n + 1, w => w.foldr (elimStep log (elim log n)) ([], [])

theorem elimStep_sound {V : Asg σ S C I} {D : List Λ} {log : List (SubstEntry σ S C Λ)}
    (hl : LogInv V D log) {k : Word σ S C → Word σ S C × List Λ}
    (hk : ∀ w, (k w).2 ⊆ D → evalW V (k w).1 = evalW V w) (t : Tok σ S C)
    {w : Word σ S C} {acc : Word σ S C × List Λ}
    (hacc : acc.2 ⊆ D → evalW V acc.1 = evalW V w) :
    (elimStep log k t acc).2 ⊆ D → evalW V (elimStep log k t acc).1 = evalW V (t :: w) := by
  unfold elimStep
  cases hfind : getSubst log t with
  | none =>
    show acc.2 ⊆ D → evalW V (t :: acc.1) = evalW V (t :: w)
    intro hD
    rw [evalW_cons, evalW_cons, hacc hD]
  | some e =>
    show e.dep ++ (k e.repl).2 ++ acc.2 ⊆ D →
      evalW V ((k e.repl).1 ++ acc.1) = evalW V (t :: w)
    intro hD
    have hfind' : log.find? (fun x => decide (x.tok = t)) = some e := hfind
    have he := List.mem_of_find?_eq_some hfind'
    have hp := List.find?_some hfind'
    have ht : e.tok = t := of_decide_eq_true hp
    have hD' := List.append_subset.mp hD
    have hD'' := List.append_subset.mp hD'.1
    rw [evalW_append, hk _ hD''.2, hacc hD'.2, hl e he hD''.1, ht, evalW_cons]

/-- Elimination is sound under the log invariant, for any fuel: under its
dependency, the eliminated word has the value of the word. -/
theorem elim_sound {V : Asg σ S C I} {D : List Λ} {log : List (SubstEntry σ S C Λ)}
    (hl : LogInv V D log) :
    ∀ (n : Nat) (w : Word σ S C), (elim log n w).2 ⊆ D →
      evalW V (elim log n w).1 = evalW V w
  | 0, _ => fun _ => rfl
  | n + 1, w => by
    induction w with
    | nil => exact fun _ => rfl
    | cons t w ih => exact elimStep_sound hl (elim_sound hl n) t ih

/-- `reduce_front` (`seq_rewriter.cpp:5643`) on tokens: equal heads are
dropped, unit heads that `dist` separates clash, and other unit heads become
new element equations. -/
def stripFront (dist : CharTerm σ C → CharTerm σ C → Bool) :
    Word σ S C → Word σ S C →
      Option (Word σ S C × Word σ S C × List (CharTerm σ C × CharTerm σ C))
  | .ch a :: L, .ch b :: R =>
    if a = b then stripFront dist L R
    else if dist a b then none
    else (stripFront dist L R).map fun res => (res.1, res.2.1, (a, b) :: res.2.2)
  | .var x :: L, .var y :: R =>
    if x = y then stripFront dist L R else some (.var x :: L, .var y :: R, [])
  | L, R => some (L, R, [])

theorem stripFront_sound {V : Asg σ S C I} {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) :
    ∀ L R : Word σ S C, evalW V L = evalW V R →
      ∃ res, stripFront dist L R = some res ∧ evalW V res.1 = evalW V res.2.1 ∧
        ∀ p ∈ res.2.2, p.1.eval V = p.2.eval V
  | .ch a :: L, .ch b :: R, h => by
    obtain ⟨hab, hLR⟩ := (evalW_ch_cons_eq_iff V a b L R).mp h
    obtain ⟨res, hr, he, hp⟩ := stripFront_sound hdist L R hLR
    by_cases hab' : a = b
    · refine ⟨res, ?_, he, hp⟩
      rw [stripFront, ite_eq_left hab', hr]
    · cases hd : dist a b with
      | true => exact absurd hab (hdist a b hd)
      | false =>
        refine ⟨(res.1, res.2.1, (a, b) :: res.2.2), ?_, he, ?_⟩
        · rw [stripFront, ite_eq_right hab', hd, ite_eq_right Bool.false_ne_true, hr, Option.map_some]
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact hab
          · exact hp p hp'
  | .var x :: L, .var y :: R, h => by
    by_cases hxy : x = y
    · have h' : V.str x ++ evalW V L = V.str y ++ evalW V R := h
      rw [hxy] at h'
      obtain ⟨res, hr, he, hp⟩ := stripFront_sound hdist L R (List.append_cancel_left h')
      refine ⟨res, ?_, he, hp⟩
      rw [stripFront, ite_eq_left hxy, hr]
    · refine ⟨(.var x :: L, .var y :: R, []), ?_, h, fun _ hp => absurd hp List.not_mem_nil⟩
      rw [stripFront, ite_eq_right hxy]
  | [], R, h => ⟨([], R, []), rfl, h, fun _ hp => absurd hp List.not_mem_nil⟩
  | .ch a :: L, [], h => ⟨(.ch a :: L, [], []), rfl, h, fun _ hp => absurd hp List.not_mem_nil⟩
  | .ch a :: L, .var y :: R, h =>
    ⟨(.ch a :: L, .var y :: R, []), rfl, h, fun _ hp => absurd hp List.not_mem_nil⟩
  | .var x :: L, [], h => ⟨(.var x :: L, [], []), rfl, h, fun _ hp => absurd hp List.not_mem_nil⟩
  | .var x :: L, .ch b :: R, h =>
    ⟨(.var x :: L, .ch b :: R, []), rfl, h, fun _ hp => absurd hp List.not_mem_nil⟩

/-- `reduce_front` (`fwd = true`) and `reduce_back` (`fwd = false`,
`seq_rewriter.cpp:5579`) as reductions. -/
def reduceDir (dist : CharTerm σ C → CharTerm σ C → Bool) (fwd : Bool) (L R : Word σ S C) :
    Option (Reduced σ S C I) :=
  (stripFront dist (orient fwd L) (orient fwd R)).map fun res =>
    ⟨orient fwd res.1, orient fwd res.2.1, res.2.2.map fun p => .elem p.1 p.2⟩

theorem reduceDir_sound {V : Asg σ S C I} {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) (fwd : Bool) :
    ReduceSound V (reduceDir (I := I) dist fwd) := by
  intro L R h
  have hdist' : ∀ a b, dist a b = true →
      a.eval (V.oriented fwd) ≠ b.eval (V.oriented fwd) := by
    intro a b hd
    rw [CharTerm.eval_oriented, CharTerm.eval_oriented]
    exact hdist a b hd
  have h' : evalW (V.oriented fwd) (orient fwd L) = evalW (V.oriented fwd) (orient fwd R) := by
    rw [evalW_orient_eq_iff, Asg.oriented_oriented]
    exact h
  obtain ⟨res, hr, he, hp⟩ := stripFront_sound hdist' _ _ h'
  refine ⟨⟨orient fwd res.1, orient fwd res.2.1, res.2.2.map fun p => .elem p.1 p.2⟩,
    ?_, ?_, ?_⟩
  · unfold reduceDir
    rw [hr, Option.map_some]
  · show evalW V (orient fwd res.1) = evalW V (orient fwd res.2.1)
    rw [evalW_orient_eq_iff]
    exact he
  · intro e he'
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp he'
    have e' := hp p hp'
    show p.1.eval V = p.2.eval V
    rw [CharTerm.eval_oriented, CharTerm.eval_oriented] at e'
    exact e'

/-- `split_bag` (`seq_rewriter.cpp:5719-5762`) at the front: if the first
`i` tokens of the left side and the first `j` of the right side are the same
multiset, they are cut off and become a new equation. -/
def bagCutFront (i j : Word σ S C → Word σ S C → Nat) (L R : Word σ S C) :
    Option (Reduced σ S C I) :=
  if (L.take (i L R)).Perm (R.take (j L R)) then
    some ⟨L.drop (i L R), R.drop (j L R), [.word (L.take (i L R)) (R.take (j L R))]⟩
  else some ⟨L, R, []⟩

theorem bagCutFront_sound (V : Asg σ S C I) (i j : Word σ S C → Word σ S C → Nat) :
    ReduceSound V (bagCutFront (I := I) i j) := by
  intro L R h
  unfold bagCutFront
  by_cases hperm : (L.take (i L R)).Perm (R.take (j L R))
  · rw [ite_eq_left hperm]
    have hP : evalW V (L.take (i L R)) ++ evalW V (L.drop (i L R)) =
        evalW V (R.take (j L R)) ++ evalW V (R.drop (j L R)) := by
      rw [← evalW_append, ← evalW_append, List.take_append_drop, List.take_append_drop]
      exact h
    obtain ⟨e₁, e₂⟩ := List.append_inj hP (lenW_perm V hperm)
    refine ⟨⟨L.drop (i L R), R.drop (j L R), [.word (L.take (i L R)) (R.take (j L R))]⟩,
      rfl, e₂, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact e₁
  · rw [ite_eq_right hperm]
    exact ⟨⟨L, R, []⟩, rfl, h, fun _ he => absurd he List.not_mem_nil⟩

/-- `split_bag` at the back: if the tokens after `i` on the left and after
`j` on the right are the same multiset, they are cut off and become a new
equation. -/
def bagCutBack (i j : Word σ S C → Word σ S C → Nat) (L R : Word σ S C) :
    Option (Reduced σ S C I) :=
  if (L.drop (i L R)).Perm (R.drop (j L R)) then
    some ⟨L.take (i L R), R.take (j L R), [.word (L.drop (i L R)) (R.drop (j L R))]⟩
  else some ⟨L, R, []⟩

theorem bagCutBack_sound (V : Asg σ S C I) (i j : Word σ S C → Word σ S C → Nat) :
    ReduceSound V (bagCutBack (I := I) i j) := by
  intro L R h
  unfold bagCutBack
  by_cases hperm : (L.drop (i L R)).Perm (R.drop (j L R))
  · rw [ite_eq_left hperm]
    have hP : evalW V (L.take (i L R)) ++ evalW V (L.drop (i L R)) =
        evalW V (R.take (j L R)) ++ evalW V (R.drop (j L R)) := by
      rw [← evalW_append, ← evalW_append, List.take_append_drop, List.take_append_drop]
      exact h
    obtain ⟨e₁, e₂⟩ := List.append_inj' hP (lenW_perm V hperm)
    refine ⟨⟨L.take (i L R), R.take (j L R), [.word (L.drop (i L R)) (R.drop (j L R))]⟩,
      rfl, e₁, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact e₂
  · rw [ite_eq_right hperm]
    exact ⟨⟨L, R, []⟩, rfl, h, fun _ he => absurd he List.not_mem_nil⟩

end Elim

/-! ## The steps keep the node invariant -/

section NodeWalk
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]

/-- A substitution justified under its dependency keeps the node invariant:
it rewrites the facts (`apply_subst`) and is pushed on the log. -/
theorem NodeInv.subst {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {x : Tok σ S C} {r : Word σ S C} {d : List Λ}
    (hx : d ⊆ D → evalW V r = x.eval V) :
    NodeInv T V D (substFacts x r d fs) (⟨x, r, d⟩ :: log) :=
  ⟨walkInv_substFacts h.walk hx, h.logInv.push hx⟩

/-- Model completion (lines 1349, 1427 and 1761) substitutes assumptions: a
substitution entailed by its own dependency keeps the node invariant. -/
theorem NodeInv.assumeSubst {sem : Λ → Asg σ S C I → Prop} {T : Transitions α}
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)}
    {log : List (SubstEntry σ S C Λ)} (h : NodeInv T V D fs log) (hD : SatDeps sem V D)
    {x : Tok σ S C} {r : Word σ S C} {d : List Λ}
    (hx : SatDeps sem V d → evalW V r = x.eval V) :
    NodeInv T V D (substFacts x r d fs) (⟨x, r, d⟩ :: log) :=
  h.subst fun hdD => hx (hD.mono hdD)

/-- Entering a branch that holds keeps the node invariant, after dropping
any facts; its substitution, if any, is pushed on the log. -/
theorem NodeInv.apply {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs fs' : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {b : Branch α σ S C I} {d : List Λ}
    (hb : d ⊆ D → b.Holds T V) (hsub : fs' ⊆ fs) :
    NodeInv T V D (b.apply d fs') (logPush d log b.subst) :=
  ⟨walkInv_apply (h.walk.mono hsub) hb, h.logInv.rest fun hdD => (hb hdD).1⟩

/-- A split (O2) keeps the node invariant: `WalkInv.split` with the log. -/
theorem NodeInv.split {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs ps : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) (hps : ps ⊆ fs) {d : List Λ} (hd : ∀ p ∈ ps, p.dep ⊆ d)
    (hdD : d ⊆ D) {bs : List (Branch α σ S C I)}
    (hex : (∀ p ∈ ps, p.cstr.Holds T V) → ∃ b ∈ bs, b.Holds T V) :
    ∃ b ∈ bs, ∀ fs', fs' ⊆ fs → NodeInv T V D (b.apply d fs') (logPush d log b.subst) := by
  obtain ⟨b, hb, hB⟩ := hex fun p hp => h.walk p (hps hp) (List.Subset.trans (hd p hp) hdD)
  exact ⟨b, hb, fun _ hsub => h.apply (fun _ => hB) hsub⟩

/-- Eliminating an equation (lines 243 and 246, and `tokenize`) keeps the
node invariant; the dependencies of the entries used are joined. -/
theorem NodeInv.elimEq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {l r : Word σ S C} {d : List Λ}
    (hc : d ⊆ D → evalW V l = evalW V r) (n : Nat) :
    NodeInv T V D (⟨.eq (elim log n l).1 (elim log n r).1,
      d ++ (elim log n l).2 ++ (elim log n r).2⟩ :: fs) log := by
  refine h.withWalk (h.walk.cons fun hdD => ?_)
  have hdD' := List.append_subset.mp hdD
  have hdD'' := List.append_subset.mp hdD'.1
  show evalW V (elim log n l).1 = evalW V (elim log n r).1
  rw [elim_sound h.logInv n l hdD''.2, elim_sound h.logInv n r hdD'.2]
  exact hc hdD''.1

/-- Eliminating a disequation keeps the node invariant. -/
theorem NodeInv.elimNeq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {l r : Word σ S C} {d : List Λ}
    (hc : d ⊆ D → evalW V l ≠ evalW V r) (n : Nat) :
    NodeInv T V D (⟨.neq (elim log n l).1 (elim log n r).1,
      d ++ (elim log n l).2 ++ (elim log n r).2⟩ :: fs) log := by
  refine h.withWalk (h.walk.cons fun hdD => ?_)
  have hdD' := List.append_subset.mp hdD
  have hdD'' := List.append_subset.mp hdD'.1
  show evalW V (elim log n l).1 ≠ evalW V (elim log n r).1
  rw [elim_sound h.logInv n l hdD''.2, elim_sound h.logInv n r hdD'.2]
  exact hc hdD''.1

/-- Eliminating a membership keeps the node invariant. -/
theorem NodeInv.elimMem {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {w : Word σ S C} {v : View α .brz} {d : List Λ}
    (hc : d ⊆ D → v.Holds T (evalW V w)) (n : Nat) :
    NodeInv T V D (⟨.mem (elim log n w).1 v, d ++ (elim log n w).2⟩ :: fs) log := by
  refine h.withWalk (h.walk.cons fun hdD => ?_)
  have hdD' := List.append_subset.mp hdD
  show v.Holds T (evalW V (elim log n w).1)
  rw [elim_sound h.logInv n w hdD'.2]
  exact hc hdD'.1

/-- An element equation of `reduce_eq` is wrapped as a unit equation and
eliminated (lines 237-240); if both units eliminate to units, their
equation keeps the node invariant. -/
theorem NodeInv.elimChEq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {a b a' b' : CharTerm σ C} {d da db : List Λ}
    (hf : (⟨.chEq a b, d⟩ : DFact α σ S C I Λ) ∈ fs) {n : Nat}
    (ha : elim log n [.ch a] = ([.ch a'], da)) (hb : elim log n [.ch b] = ([.ch b'], db)) :
    NodeInv T V D (⟨.chEq a' b', d ++ da ++ db⟩ :: fs) log := by
  refine h.withWalk (h.walk.cons fun hdD => ?_)
  have hdD' := List.append_subset.mp hdD
  have hdD'' := List.append_subset.mp hdD'.1
  have ea := elim_sound h.logInv n [.ch a]
  have eb := elim_sound h.logInv n [.ch b]
  rw [ha] at ea
  rw [hb] at eb
  have ea' : [a'.eval V] = [a.eval V] := ea hdD''.2
  have eb' : [b'.eval V] = [b.eval V] := eb hdD'.2
  show a'.eval V = b'.eval V
  rw [(List.cons.inj ea').1, (List.cons.inj eb').1]
  exact h.walk _ hf hdD''.1

/-- The element substitution of `simplify_equation` (lines 268-278): one
unit of an element equation by the other. -/
theorem NodeInv.unitSubst {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {a b : CharTerm σ C} {d : List Λ}
    (hf : (⟨.chEq a b, d⟩ : DFact α σ S C I Λ) ∈ fs) {t t' : CharTerm σ C}
    (htt : t = a ∧ t' = b ∨ t = b ∧ t' = a) :
    NodeInv T V D (substFacts (.ch t) [.ch t'] d fs) (⟨.ch t, [.ch t'], d⟩ :: log) :=
  h.subst fun hdD => charEq_subst (h.walk _ hf hdD) htt

/-- `seq-eq-empty` (line 300): a token of the side against an empty side is
substituted by `ε`. -/
theorem NodeInv.emptySide {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {w : Word σ S C} {df d : List Λ}
    (hf : (⟨.eq [] w, df⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq w [], df⟩ : DFact α σ S C I Λ) ∈ fs)
    (hd : df ⊆ d) {t : Tok σ S C} (ht : t ∈ w) :
    NodeInv T V D (substFacts t [] d fs) (⟨t, [], d⟩ :: log) :=
  h.subst fun hdD => (evalW_eq_nil_of_mem (h.walk.emptySide_nil hf hd hdD) ht).symm

/-- `seq-eq-solve` (lines 308-320): an equation `x = r` substitutes
`x := r`. -/
theorem NodeInv.solve {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {x : Tok σ S C} {r : Word σ S C} {d : List Λ}
    (hf : (⟨.eq [x] r, d⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq r [x], d⟩ : DFact α σ S C I Λ) ∈ fs) :
    NodeInv T V D (substFacts x r d fs) (⟨x, r, d⟩ :: log) := by
  refine h.subst fun hdD => ?_
  rcases hf with hf | hf
  · exact Eq.trans (Eq.symm (h.walk _ hf hdD)) (evalW_singleton V x)
  · exact Eq.trans (h.walk _ hf hdD) (evalW_singleton V x)

/-- The five-way split keeps the node invariant. -/
theorem NodeInv.fiveWay {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {fwd : Bool} {x₁ x₂ y₁ y₂ : S} {L R : Word σ S C}
    {d : List Λ}
    (hf : (⟨.eq (orient fwd (.var x₁ :: L)) (orient fwd (.var x₂ :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D)
    (hy₁ : V.str y₁ = cut fwd (V.str x₂).length (V.str x₁))
    (hy₂ : V.str y₂ = cut fwd (V.str x₁).length (V.str x₂)) :
    ∃ b ∈ fiveWay (α := α) (σ := σ) (C := C) (I := I) fwd x₁ x₂ y₁ y₂,
      ∀ fs', fs' ⊆ fs → NodeInv T V D (b.apply d fs') (logPush d log b.subst) := by
  obtain ⟨b, hb, hB⟩ := fiveWay_exhaustive T hy₁ hy₂ (h.walk _ hf hdD)
  exact ⟨b, hb, fun _ hsub => h.apply (fun _ => hB) hsub⟩

/-- The block split keeps the node invariant. -/
theorem NodeInv.blockSplit {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) {fwd : Bool} {x y : S}
    {blk : List (CharTerm σ C)} {r r' : Word σ S C} {d : List Λ}
    (hf : (⟨.eq (orient fwd (.var x :: r)) (orient fwd (blk.map Tok.ch ++ r')), d⟩ :
        DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq (orient fwd (blk.map Tok.ch ++ r')) (orient fwd (.var x :: r)), d⟩ :
        DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (hy : V.str y = cut fwd blk.length (V.str x)) :
    ∃ b ∈ blockSplit (α := α) (I := I) dist fwd x y blk r.head?,
      ∀ fs', fs' ⊆ fs → NodeInv T V D (b.apply d fs') (logPush d log b.subst) := by
  have he : evalW V (orient fwd (.var x :: r)) =
      evalW V (orient fwd (blk.map Tok.ch ++ r')) := by
    rcases hf with hf | hf
    · exact h.walk _ hf hdD
    · exact Eq.symm (h.walk _ hf hdD)
  obtain ⟨b, hb, hB⟩ := blockSplit_exhaustive T hdist hy he
  exact ⟨b, hb, fun _ hsub => h.apply (fun _ => hB) hsub⟩

/-- `seq-eq-char` keeps the node invariant; its substitution is pushed on
the log. -/
theorem NodeInv.charEq {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {fwd : Bool} {a b : CharTerm σ C} {L R : Word σ S C}
    {d : List Λ}
    (hf : (⟨.eq (orient fwd (.ch a :: L)) (orient fwd (.ch b :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ fs)
    {t t' : CharTerm σ C} (htt : t = a ∧ t' = b ∨ t = b ∧ t' = a) :
    NodeInv T V D (⟨.chEq a b, d⟩ :: substFacts (.ch t) [.ch t'] d fs)
      (⟨.ch t, [.ch t'], d⟩ :: log) :=
  ⟨h.walk.charEq hf htt,
    h.logInv.push fun hdD => charEq_subst (charEq_heads (h.walk _ hf hdD)) htt⟩

/-- Length alignment keeps the node invariant; its substitution is pushed
on the log. -/
theorem NodeInv.lengthAlign {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {fwd : Bool} {x : S} {c : CharTerm σ C} {r r' : Word σ S C}
    {d dl : List Λ}
    (hf : (⟨.eq (orient fwd (.var x :: r)) (orient fwd (.ch c :: r')), d⟩ :
        DFact α σ S C I Λ) ∈ fs ∨
      (⟨.eq (orient fwd (.ch c :: r')) (orient fwd (.var x :: r)), d⟩ :
        DFact α σ S C I Λ) ∈ fs)
    (hl : (⟨Cstr.lenEq [.var x] [.ch c], dl⟩ : DFact α σ S C I Λ) ∈ fs) :
    NodeInv T V D (substFacts (.var x) [.ch c] (d ++ dl) fs)
      (⟨.var x, [.ch c], d ++ dl⟩ :: log) := by
  refine h.subst fun hdD => ?_
  have hdD' := List.append_subset.mp hdD
  have he : evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (.ch c :: r')) := by
    rcases hf with hf | hf
    · exact h.walk _ hf hdD'.1
    · exact Eq.symm (h.walk _ hf hdD'.1)
  exact lengthAlign_subst he (h.walk _ hl hdD'.2)

end NodeWalk

/-! ## Examples -/

section Examples

/-- With the log `x₁ := 6` (newest) and `x₀ := x₁·5`, eliminating `x₀·x₂`
gives `6·5·x₂` and joins the dependencies of both entries. -/
example : elim (σ := Nat) (S := Nat) (C := Nat) (Λ := Nat)
    [⟨.var 1, [.ch (.lit 6)], [11]⟩, ⟨.var 0, [.var 1, .ch (.lit 5)], [10]⟩] 2
    [.var 0, .var 2] = ([.ch (.lit 6), .ch (.lit 5), .var 2], [10, 11]) := rfl

/-- `reduce_front` turns the unit heads `c₀` and `5` into an element
equation. -/
example : reduceDir (σ := Nat) (S := Nat) (C := Nat) (I := Nat) litDist true
    [.ch (.cvar 0), .var 0] [.ch (.lit 5), .var 1] =
    some ⟨[.var 0], [.var 1], [.elem (.cvar 0) (.lit 5)]⟩ := rfl

/-- Distinct literal heads clash. -/
example : reduceDir (σ := Nat) (S := Nat) (C := Nat) (I := Nat) litDist true
    [.ch (.lit 1), .var 0] [.ch (.lit 2), .var 1] = none := rfl

/-- `reduce_back` drops the common last unit. -/
example : reduceDir (σ := Nat) (S := Nat) (C := Nat) (I := Nat) litDist false
    [.var 0, .ch (.lit 5)] [.var 1, .ch (.lit 5)] = some ⟨[.var 0], [.var 1], []⟩ := rfl

/-- `x₀·5·x₁ = x₀·x₁` split after `x₀·5` and `x₀`: the left prefix has one
more unit, so the pad `x₂` goes after the right prefix and before the left
suffix. -/
example : eqSplitEqs (σ := Nat) (S := Nat) (C := Nat)
    [.var 0, .ch (.lit 5), .var 1] [.var 0, .var 1] 2 1 2 =
    (([.var 0, .ch (.lit 5)], [.var 0, .var 2]), ([.var 2, .var 1], [.var 1])) := rfl

/-- `split_bag` cuts the prefixes `x₀·x₁` and `x₁·x₀`. -/
example : bagCutFront (σ := Nat) (S := Nat) (C := Nat) (I := Nat) (fun _ _ => 2)
    (fun _ _ => 2) [.var 0, .var 1, .ch (.lit 5)] [.var 1, .var 0, .var 2] =
    some ⟨[.ch (.lit 5)], [.var 2], [.word [.var 0, .var 1] [.var 1, .var 0]]⟩ := rfl

end Examples

end Z3SeqProofs.NSeq
