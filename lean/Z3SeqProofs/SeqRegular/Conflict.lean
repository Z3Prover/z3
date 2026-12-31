import Z3SeqProofs.SeqRegular.SafeReplace

/-
`arithmetic_conflict(inputs, simplified)`
(`regular_compiler::arithmetic_conflict` in
`src/ast/simplifiers/seq_regular_simplifier.cpp`) looks for a conflict among
bounds on integer terms. Its first loop walks the inputs from the top: it
peels the negations of a literal, decides the constants, opens the positive
conjunctions, and reads each other comparison `y ⋈ z` of integers as
`y - z ⋈ 0` (through `regular_compiler::affine`). A constant sum decides the
literal. A sum `c·t + k` with a single term bounds `t` by `-k / c` in a
`bound_propagator` (`src/ast/simplifiers/bound_propagator.cpp`), whose
`bound_propagator::assert_lower_core` and `bound_propagator::assert_upper_core`
round the bounds of an integer variable and keep the better ones. The first
literal on `t` also asserts the range of `t` (`range(term)` when
`variables.emplace` adds `t`), and the inputs have a conflict when the bounds
of `t` cross (`bound_propagator::inconsistent`, after
`bound_propagator::check_feasibility`). The other sums are skipped. When the
caller asks for `simplified` and the loop has bounded some terms, the second
loop takes the bounds as a context for `regular_compiler::range`, and
replaces each comparison of integers whose sum has more than one term, and
whose range in the context decides it, with its truth value
(`regular_compiler::range_comparison`). The simplified inputs are the inputs
with these replacements, with the literals that gave the bounds (`premises`)
in front of the first one, as the replacements hold only with them.
`regular_compiler::consequence_implied` asks whether the inputs imply a
consequence `c`: they do when the inputs and `¬c` have a conflict, and when
`c` is `¬(w ⊑ s)` for a literal needle `w` with a character that is not a
digit and the inputs and `str.to_int s < 0` have a conflict, as a decimal
numeral has no such needle. `seq_regular_simplifier::reduce` refutes its
formulas with a conflict (the pre-check
`compiler.arithmetic_conflict(originals)`), and
`regular_compiler::prepare_conversions` decides guards with conflicts (the
loop that fills `decisions`), keeps the consequences of its decisions that
the outputs do not imply (`retained`), and simplifies its outputs with
`simplified` (`propagated`).

* `lowerRound` and `upperRound` are the bounds that `assert_lower` and
  `assert_upper` keep for an integer variable, and `litBounds` are the bounds
  that a literal `c·t + k ⋈ 0` asserts (in the first loop). They hold the
  value of `t` when the literal holds (`litBounds_sound`). `raiseLo`,
  `lowerHi` and `boundsClash` keep the better bounds and check whether they
  cross.
* `NOps.peel` is the loop that peels the negations (`peel_holds`).
* `COps` is what the two functions ask of the terms besides `NOps` and
  `DOps`, and `COps.Sound` says that it agrees with the values of the terms.
* `CState` is the state of the first loop. `startBounds`, `termStep`,
  `COps.cmpStep` and `COps.litStep` are a round of it, and
  `COps.conflictLoop` is the loop. `CInv` is its invariant: when the inputs
  hold, so do the formulas in `todo` and the premises, and when the premises
  hold, the bounds hold the values of the terms (`conflictLoop_ok`).
  `COps.arithConflict` is `arithmetic_conflict` without `simplified`. A
  conflict refutes the inputs (`arithConflict_sound`).
* `SOps.rangeCtx` is `range` with a context, which it reads and fills, and
  `rangeLCtx` is `range` on a sum. `NOps.CtxSound` says that the ranges are
  right and keep the context right (`rangeCtx_sound`). `seedCtx` is the
  context from the bounds (`context`, which the second loop starts from),
  which is right when the bounds hold (`seedCtx_sound`).
* `SOps.cmpSub` is a term of the second loop, and `SOps.subLoop` is the loop.
  In a right context, its replacements keep the values (`subLoop_sound`).
* `COps.arithConflictSimp` is `arithmetic_conflict` with `simplified`. A
  conflict refutes the inputs, and the simplified inputs hold exactly when
  the inputs do (`arithConflictSimp_sound`).
* `COps.consequenceImplied` is `consequence_implied`. When it answers yes,
  the inputs imply the consequence (`consequenceImplied_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`.
* The comparisons of reals (the `a.is_real` test of the first loop): the
  model has values only for integers, and gives `none` on them
  (`COps.realCmp`).
* `affine`, and `range` without a context, are the oracles `aff` and `rg`,
  and `bounded_length` is `bl`, as in `LowerScalar.lean`. The recognizers
  `DOps.cmp?`, `COps.bool?`, `COps.realCmp` and `COps.occurs?` are oracles as
  well, whose answers are right.
* Of the `bound_propagator`, the model keeps only the bounds of the
  variables. The loop adds no constraints and does not call `propagate`, so
  that only `assert_lower`, `assert_upper` and `inconsistent` matter.
* The loops have no bound in the C++. The model counts their rounds down in
  `fuel`, and `none` stands for a `fuel` that is too small. `safeReplace`
  reuses the `fuel` of the loops.
* A term with the coefficient `0`, which `linear` does not keep, gives
  `none`.
* `simplified` is empty when the C++ is called (`propagated` in
  `prepare_conversions`).
* The cache of `expr_safe_replace` is computed again on each call, as in
  `SafeReplace.lean`.
* The order in which the context gets the bounds of the variables (the loop
  over `variables` that fills `context`), which does not matter, as the
  variables differ.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Bounds of integer variables -/

/-- The lower bound `x ≥ p / q` or `x > p / q` (strict, `s`) for `0 < q` that
`assert_lower` (`bound_propagator::assert_lower_core` in `bound_propagator.cpp`)
keeps for an integer variable: `⌈p / q⌉`, and `p / q + 1` for a strict bound
when `p / q` is an integer. -/
def lowerRound (p q : Int) (s : Bool) : Int :=
  if p % q = 0 then (if s then p / q + 1 else p / q) else p / q + 1

/-- The upper bound `x ≤ p / q` or `x < p / q` (strict, `s`) for `0 < q` that
`assert_upper` (`bound_propagator::assert_upper_core` in `bound_propagator.cpp`)
keeps for an integer variable: `⌊p / q⌋`, and `p / q - 1` for a strict bound
when `p / q` is an integer. -/
def upperRound (p q : Int) (s : Bool) : Int :=
  if p % q = 0 then (if s then p / q - 1 else p / q) else p / q

/-- A strict lower bound of an integer rounds to a lower bound. -/
theorem lowerRound_le_of_lt {p q v : Int} (s : Bool) (hq : 0 < q) (h : p < v * q) :
    lowerRound p q s ≤ v := by
  have := (Int.ediv_lt_iff_lt_mul hq).mpr h
  unfold lowerRound
  split
  · cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · omega

/-- A lower bound of an integer rounds to a lower bound. -/
theorem lowerRound_le_of_le {p q v : Int} (hq : 0 < q) (h : p ≤ v * q) :
    lowerRound p q false ≤ v := by
  unfold lowerRound
  split
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : p < (v + 1) * q := by rw [Int.add_mul, Int.one_mul]; omega
    have := (Int.ediv_lt_iff_lt_mul hq).mpr h1
    omega
  · rename_i hd
    have hne : p ≠ v * q := fun he => hd (by rw [he, Int.mul_emod_left])
    have := (Int.ediv_lt_iff_lt_mul hq).mpr (show p < v * q by omega)
    omega

/-- A strict upper bound of an integer rounds to an upper bound. -/
theorem le_upperRound_of_lt {p q v : Int} (s : Bool) (hq : 0 < q) (h : v * q < p) :
    v ≤ upperRound p q s := by
  have := (Int.le_ediv_iff_mul_le hq).mpr (Int.le_of_lt h)
  unfold upperRound
  split
  · rename_i hd
    have := (Int.lt_ediv_iff_mul_lt hq (Int.dvd_of_emod_eq_zero hd)).mpr h
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · omega

/-- An upper bound of an integer rounds to an upper bound. -/
theorem le_upperRound_of_le {p q v : Int} (hq : 0 < q) (h : v * q ≤ p) :
    v ≤ upperRound p q false := by
  have := (Int.le_ediv_iff_mul_le hq).mpr h
  unfold upperRound
  split
  · simp only [Bool.false_eq_true, ite_false]
    omega
  · omega

namespace CmpKind

/-- `strict` (in `regular_compiler::arithmetic_conflict`):
`is_lt(e) || is_gt(e)`. -/
def strict : CmpKind → Bool
  | .eq => false
  | .ne => false
  | .le => false
  | .ge => false
  | .lt => true
  | .gt => true

/-- `x ⋈ y` is decidable. -/
instance decHolds : (op : CmpKind) → (x y : Int) → Decidable (op.holds x y)
  | .eq, x, y => inferInstanceAs (Decidable (x = y))
  | .ne, x, y => inferInstanceAs (Decidable (x ≠ y))
  | .le, x, y => inferInstanceAs (Decidable (x ≤ y))
  | .ge, x, y => inferInstanceAs (Decidable (y ≤ x))
  | .lt, x, y => inferInstanceAs (Decidable (x < y))
  | .gt, x, y => inferInstanceAs (Decidable (y < x))

end CmpKind

/-- The bounds that the literal `c·t + k ⋈ 0` with the polarity `pos` asserts
on an integer term `t` (the flags `equality`, `lower` and `strict`, and the
asserts of the first loop of `regular_compiler::arithmetic_conflict`): the
limit `-k / c` (`limit`) as a lower bound when the comparison bounds `t` from
below, and as an upper bound when it bounds `t` from above, with the
direction flipped by a negative polarity (`if (!positive)`) and by a negative
coefficient (`coefficient.is_neg()`), and rounded as `bound_propagator`
rounds them. -/
def litBounds (op : CmpKind) (pos : Bool) (c k : Int) : Option Int × Option Int :=
  let equality := decide (op = .eq)
  let lower1 := if pos then op.lower else !op.lower
  let strict := if pos then op.strict else !op.strict
  let lower := if c < 0 then !lower1 else lower1
  let p := if 0 < c then -k else k
  let q := if 0 < c then c else -c
  (if equality || lower then some (lowerRound p q strict) else none,
    if equality || !lower then some (upperRound p q strict) else none)

/-- When the literal `c·v + k ⋈ 0` has the polarity `pos`, the bounds that it
asserts hold `v`. The loop skips the disequalities (which are none of
`equality`, `lower`, `is_le` and `is_lt`) and the negated equalities
(`equality && !positive`) before it asks for the bounds. -/
theorem litBounds_sound {op : CmpKind} {pos : Bool} {c k v : Int} (hne : op ≠ .ne)
    (hc : c ≠ 0) (heq : op = .eq → pos = true) (h : op.holds (c * v + k) 0 ↔ pos = true) :
    (∀ a, (litBounds op pos c k).1 = some a → a ≤ v) ∧
      (∀ b, (litBounds op pos c k).2 = some b → v ≤ b) := by
  rcases Int.lt_or_lt_of_ne hc with hn | hp
  · have hq : 0 < -c := by omega
    have hvq : v * -c = -(c * v) := by rw [Int.mul_neg, Int.mul_comm]
    have hn' : ¬ 0 < c := by omega
    simp only [litBounds, hn, hn', ite_true, ite_false]
    generalize c * v = m at h hvq
    cases op <;> cases pos <;>
      simp only [CmpKind.holds, CmpKind.lower, CmpKind.strict, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, Bool.or_false, Bool.or_true, decide_true,
        decide_false, ite_true, ite_false, iff_true, iff_false, ne_eq, not_true_eq_false,
        reduceCtorEq, Option.some.injEq, forall_eq', false_implies, implies_true,
        true_implies, true_and, and_true] at h heq hne ⊢ <;>
      first
        | exact ⟨lowerRound_le_of_le hq (by omega), le_upperRound_of_le hq (by omega)⟩
        | exact lowerRound_le_of_le hq (by omega)
        | exact lowerRound_le_of_lt _ hq (by omega)
        | exact le_upperRound_of_le hq (by omega)
        | exact le_upperRound_of_lt _ hq (by omega)
  · have hvq : v * c = c * v := Int.mul_comm v c
    have hp' : ¬ c < 0 := by omega
    simp only [litBounds, hp, hp', ite_true, ite_false]
    generalize c * v = m at h hvq
    cases op <;> cases pos <;>
      simp only [CmpKind.holds, CmpKind.lower, CmpKind.strict, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, Bool.or_false, Bool.or_true, decide_true,
        decide_false, ite_true, ite_false, iff_true, iff_false, ne_eq, not_true_eq_false,
        reduceCtorEq, Option.some.injEq, forall_eq', false_implies, implies_true,
        true_implies, true_and, and_true] at h heq hne ⊢ <;>
      first
        | exact ⟨lowerRound_le_of_le hp (by omega), le_upperRound_of_le hp (by omega)⟩
        | exact lowerRound_le_of_le hp (by omega)
        | exact lowerRound_le_of_lt _ hp (by omega)
        | exact le_upperRound_of_le hp (by omega)
        | exact le_upperRound_of_lt _ hp (by omega)

/-- The greater of two lower bounds, each of which may be missing: a new
lower bound replaces the old one when it is greater (`old_lower` in
`bound_propagator::assert_lower_core`). -/
def raiseLo (a b : Option Int) : Option Int :=
  match a, b with
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

/-- The smaller of two upper bounds, each of which may be missing: a new
upper bound replaces the old one when it is smaller (`old_upper` in
`bound_propagator::assert_upper_core`). -/
def lowerHi (a b : Option Int) : Option Int :=
  match a, b with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- `bound_propagator::check_feasibility` on the bounds of an integer
variable, which are not strict: the upper bound is below the lower bound. -/
def boundsClash (a b : Option Int) : Bool :=
  match a, b with
  | some a, some b => decide (b < a)
  | some _, none => false
  | none, _ => false

/-- The greater of two lower bounds of `v` is one. -/
theorem raiseLo_le {a b : Option Int} {v : Int} (ha : ∀ x, a = some x → x ≤ v)
    (hb : ∀ x, b = some x → x ≤ v) : ∀ x, raiseLo a b = some x → x ≤ v := by
  intro x h
  cases a with
  | none =>
    simp only [raiseLo] at h
    exact hb x h
  | some a =>
    cases b with
    | none =>
      simp only [raiseLo, Option.some.injEq] at h
      subst h
      exact ha _ rfl
    | some b =>
      simp only [raiseLo, Option.some.injEq] at h
      have := ha a rfl
      have := hb b rfl
      omega

/-- The smaller of two upper bounds of `v` is one. -/
theorem lowerHi_le {a b : Option Int} {v : Int} (ha : ∀ x, a = some x → v ≤ x)
    (hb : ∀ x, b = some x → v ≤ x) : ∀ x, lowerHi a b = some x → v ≤ x := by
  intro x h
  cases a with
  | none =>
    simp only [lowerHi] at h
    exact hb x h
  | some a =>
    cases b with
    | none =>
      simp only [lowerHi, Option.some.injEq] at h
      subst h
      exact ha _ rfl
    | some b =>
      simp only [lowerHi, Option.some.injEq] at h
      have := ha a rfl
      have := hb b rfl
      omega

/-- Bounds that cross hold no value. -/
theorem boundsClash_false {a b : Option Int} {v : Int} (h : boundsClash a b = true)
    (ha : ∀ x, a = some x → x ≤ v) (hb : ∀ x, b = some x → v ≤ x) : False := by
  cases a with
  | none => simp [boundsClash] at h
  | some a =>
    cases b with
    | none => simp [boundsClash] at h
    | some b =>
      simp only [boundsClash, decide_eq_true_eq] at h
      have := ha a rfl
      have := hb b rfl
      omega

/-! ## The first loop of `arithmetic_conflict` -/

namespace NOps

variable {E R σ : Type} (O : NOps E R σ)

/-- The loop `while (m.is_not(e, e))` of `regular_compiler::arithmetic_conflict`:
`e` without its negations, and its polarity `positive`, flipped by each of
them. The C++ has no bound on the loop, and `none` stands for a `fuel` that
is too small. -/
def peel : Nat → E → Bool → Option (E × Bool)
  | 0, _, _ => none
  | fuel + 1, e, pos =>
    match O.view e, O.args e with
    | .not, some [x] => peel fuel x (!pos)
    | _, _ => some (e, pos)

variable {O} {A : ReAlg R σ} {Ω : Type} [DecidableEq σ] {val : E → Val σ Ω}

/-- Peeling keeps the literal: `e` holds with polarity `p` iff the peeled
term holds with the peeled polarity. -/
theorem peel_holds (hO : O.Sound A val) :
    ∀ {fuel : Nat} {e : E} {p : Bool} {x : E} {q : Bool}, O.peel fuel e p = some (x, q) →
      (((val e).holds ↔ p = true) ↔ ((val x).holds ↔ q = true))
  | 0, _, _, _, _, h => by simp [peel] at h
  | fuel + 1, e, p, x, q, h => by
    simp only [peel] at h
    split at h
    · rename_i y hv ha
      obtain ⟨y', hy, hval⟩ := hO.not_val hv ha
      simp only [List.cons.injEq, and_true] at hy
      subst hy
      rw [← peel_holds hO h, hval]
      cases p <;> simp [Val.holds]
    · cases h
      exact Iff.rfl

end NOps

/-- What `arithmetic_conflict` and `consequence_implied` ask of the terms
besides `NOps` and `DOps`. -/
structure COps (E : Type) where
  /-- `m.is_true` and `m.is_false` (in `arithmetic_conflict`): the truth
  value of the constants `true` and `false`. -/
  bool? : E → Option Bool
  /-- The comparisons of two arguments whose first argument is a real (the
  `a.is_real` test of `arithmetic_conflict`), which `DOps.cmp?` does not
  read. -/
  realCmp : E → Bool
  /-- `u.str.is_prefix(p, w, s)`, `u.str.is_suffix(p, w, s)` and
  `u.str.is_contains(p, s, w)` (in `regular_compiler::consequence_implied`):
  the needle `w` and the source `s`. -/
  occurs? : E → Option (E × E)
  /-- `u.str.mk_stoi` (in `regular_compiler::consequence_implied`). -/
  mkStoi : E → E

/-- The oracles and the builders of `C` agree with the values `val` of the
terms. -/
structure COps.Sound {E R σ Ω : Type} (C : COps E) (O : NOps E R σ) (Dg : Digits σ)
    (val : E → Val σ Ω) : Prop where
  bool_val : ∀ {e b}, C.bool? e = some b → val e = .prop (b = true)
  occurs_val : ∀ {p w s}, C.occurs? p = some (w, s) → O.isStr s = O.isStr w ∧
    (O.isStr s = true → (val p).holds → ∃ a b, (val s).word = a ++ (val w).word ++ b)
  mkStoi_val : ∀ s, O.isInt (C.mkStoi s) = true ∧
    (O.isStr s = true → (val (C.mkStoi s)).num = Dg.toInt (val s).word)

/-- The state of the first loop of `arithmetic_conflict`. -/
structure CState (E : Type) where
  /-- `todo`, top first. -/
  todo : List E
  /-- `seen` -/
  seen : List E
  /-- The terms of `variables`, in the order of their numbers. -/
  vars : List E
  /-- `premises` -/
  prem : List E
  /-- The lower bounds of the variables in `bounds`. -/
  lo : E → Option Int
  /-- The upper bounds of the variables in `bounds`. -/
  hi : E → Option Int

/-- The state before the first loop of `arithmetic_conflict`. -/
def CState.init {E : Type} (inputs : List E) : CState E :=
  ⟨inputs.reverse, [], [], [], fun _ => none, fun _ => none⟩

/-- A round of the loop: a conflict (`return true`), or the next state. -/
inductive CStep (E : Type) where
  | conflict
  | next (st : CState E)

section Steps

variable {E : Type} [DecidableEq E]

/-- The bounds of `t` before its literal is asserted: those in `bounds` for a
variable, and else the range of the fresh variable from `rg` (`range(term)`
in the `fresh` branch), which `variables.emplace` adds. -/
def startBounds (rg : E → Option ScalarRange) (st : CState E) (t : E) :
    Option (Option Int × Option Int × List E) :=
  if t ∈ st.vars then some (st.lo t, st.hi t, st.vars)
  else (rg t).map fun r => (r.lo, r.hi, st.vars ++ [t])

/-- The literal `lit`, read as `l ⋈ 0` with the polarity `pos` (the first loop
of `regular_compiler::arithmetic_conflict` after `affine`). A constant
decides the literal. A single term `c·t` bounds `t` with `litBounds`, unless
the literal is a negated equality, and is a conflict when the bounds of `t`
cross (`bounds.inconsistent()`). The other sums are skipped. `none` for a
coefficient `0`, which `linear` does not keep, and for a throw of
`range`. -/
def termStep (rg : E → Option ScalarRange) (st : CState E) (lit : E) (op : CmpKind)
    (pos : Bool) (l : AffineForm E) : Option (CStep E) :=
  match l.terms with
  | [] => some (if decide (op.holds l.const 0) = pos then .next st else .conflict)
  | [(t, c)] =>
    if op = .eq ∧ pos = false then some (.next st)
    else if c = 0 then none
    else (startBounds rg st t).map fun q =>
      let a := raiseLo q.1 (litBounds op pos c l.const).1
      let b := lowerHi q.2.1 (litBounds op pos c l.const).2
      if boundsClash a b then .conflict
      else .next { st with
        vars := q.2.2
        prem := st.prem ++ [lit]
        lo := fun x => if x = t then a else st.lo x
        hi := fun x => if x = t then b else st.hi x }
  | _ => some (.next st)

end Steps

namespace COps

section Conflict

variable {E R σ : Type} [DecidableEq E] (C : COps E) (O : NOps E R σ) (D : DOps E R σ)

/-- A literal `x` with the polarity `pos` that is neither a constant nor a
positive conjunction, and `lit` before its negations were peeled (the rest
of the first loop of `arithmetic_conflict`): a comparison `y ⋈ z` of two
integers other than a disequality as `y - z ⋈ 0` (`affine`), and else
skipped. `none` for the comparisons of reals, which the model leaves out,
and for a throw of `affine`. -/
def cmpStep (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (st : CState E)
    (lit x : E) (pos : Bool) : Option (CStep E) :=
  match D.cmp? x with
  | none => if C.realCmp x then none else some (.next st)
  | some (op, y, z) =>
    if op = .ne then some (.next st)
    else (aff y).bind fun ly => (aff z).bind fun lz => termStep rg st lit op pos (ly.add lz (-1))

/-- The literal `e` popped from `todo` (a round of the first loop): its
negations peeled, a constant decided, the arguments of a positive
conjunction pushed, and else `cmpStep`. -/
def litStep (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (fuel : Nat)
    (st : CState E) (e : E) : Option (CStep E) :=
  (O.peel fuel e true).bind fun q =>
    match C.bool? q.1 with
    | some b => some (if b = q.2 then .next st else .conflict)
    | none =>
      match q.2, O.view q.1, O.args q.1 with
      | true, .and, some ts => some (.next { st with todo := ts.reverse ++ st.todo })
      | _, _, _ => C.cmpStep D aff rg st e q.1 q.2

/-- The first loop of `arithmetic_conflict`, one round per `fuel`. -/
def conflictLoop (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) :
    Nat → CState E → Option (CStep E)
  | 0, _ => none
  | fuel + 1, st =>
    match st.todo with
    | [] => some (.next st)
    | e :: rest =>
      if e ∈ st.seen then conflictLoop aff rg fuel { st with todo := rest }
      else
        (C.litStep O D aff rg fuel { st with todo := rest, seen := e :: st.seen } e).bind
          fun s => match s with
            | .conflict => some .conflict
            | .next st' => conflictLoop aff rg fuel st'

/-- `arithmetic_conflict(inputs)` (`regular_compiler::arithmetic_conflict`)
without `simplified`. -/
def arithConflict (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (fuel : Nat)
    (inputs : List E) : Option Bool :=
  (C.conflictLoop O D aff rg fuel (CState.init inputs)).map fun s => match s with
    | .conflict => true
    | .next _ => false

end Conflict

end COps

/-- All the formulas `xs` hold. -/
def AllHold {E σ Ω : Type} (val : E → Val σ Ω) (xs : List E) : Prop := ∀ x ∈ xs, (val x).holds

/-- The bounds `lo` and `hi` hold the values of the terms. -/
def BoundsHold {E σ Ω : Type} (val : E → Val σ Ω) (lo hi : E → Option Int) : Prop :=
  ∀ t, (∀ a, lo t = some a → a ≤ (val t).num) ∧ (∀ b, hi t = some b → (val t).num ≤ b)

/-- The invariant of the first loop: when the inputs hold, so do the
formulas in `todo` and the premises, and when the premises hold, so do the
bounds. -/
structure CInv {E σ Ω : Type} (val : E → Val σ Ω) (inputs : List E) (st : CState E) :
    Prop where
  todo : AllHold val inputs → AllHold val st.todo
  prem : AllHold val inputs → AllHold val st.prem
  bounds : AllHold val st.prem → BoundsHold val st.lo st.hi

/-- A round is right: a conflict refutes the inputs, and the next state keeps
the invariant. -/
def CStep.Ok {E σ Ω : Type} (val : E → Val σ Ω) (inputs : List E) : CStep E → Prop
  | .conflict => ¬ AllHold val inputs
  | .next st => CInv val inputs st

/-- The state before the loop keeps the invariant. -/
theorem CInv.init {E σ Ω : Type} {val : E → Val σ Ω} (inputs : List E) :
    CInv val inputs (CState.init inputs) where
  todo hall x hx := hall x (List.mem_reverse.mp hx)
  prem _ _ hx := nomatch hx
  bounds _ _ := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

section TermProofs

variable {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
  {rg : E → Option ScalarRange}

/-- New bounds of `t` that hold its value keep the bounds right. -/
theorem boundsHold_update {lo hi : E → Option Int} (hb : BoundsHold val lo hi) {t : E}
    {a b : Option Int} (ha : ∀ x, a = some x → x ≤ (val t).num)
    (hb' : ∀ x, b = some x → (val t).num ≤ x) :
    BoundsHold val (fun x => if x = t then a else lo x) (fun x => if x = t then b else hi x) := by
  intro x
  dsimp only
  by_cases hx : x = t
  · rw [ite_eq_left hx, ite_eq_left hx]
    subst hx
    exact ⟨ha, hb'⟩
  · rw [ite_eq_right hx, ite_eq_right hx]
    exact hb x

/-- The bounds of `t` before its literal is asserted hold its value. -/
theorem startBounds_sound (hrg : O.RangeSound val rg) {st : CState E} {t : E}
    {q : Option Int × Option Int × List E} (h : startBounds rg st t = some q)
    (ht : O.isInt t = true) (hb : BoundsHold val st.lo st.hi) :
    (∀ a, q.1 = some a → a ≤ (val t).num) ∧ (∀ b, q.2.1 = some b → (val t).num ≤ b) := by
  unfold startBounds at h
  split at h
  · obtain rfl := Option.some.inj h
    exact hb t
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have := hrg hr ht
    exact ⟨this.lo, this.hi⟩

/-- A round on a sum is right. -/
theorem termStep_ok (hrg : O.RangeSound val rg) {inputs : List E} {st : CState E}
    (hinv : CInv val inputs st) {lit : E} (hlit : AllHold val inputs → (val lit).holds)
    {op : CmpKind} (hne : op ≠ .ne) {pos : Bool} {l : AffineForm E}
    (hkeys : ∀ p ∈ l.terms, O.isInt p.1 = true)
    (hval : (val lit).holds → (op.holds (l.value fun x => (val x).num) 0 ↔ pos = true))
    {r : CStep E} (h : termStep rg st lit op pos l = some r) : r.Ok val inputs := by
  unfold termStep at h
  split at h
  · rename_i hl
    obtain rfl := Option.some.inj h
    split
    · exact hinv
    · rename_i hd
      intro hall
      have hv := hval (hlit hall)
      rw [AffineForm.value_eq_sumT, hl, AffineForm.sumT_nil, Int.zero_add] at hv
      apply hd
      cases pos
      · exact decide_eq_false fun h' => nomatch hv.mp h'
      · exact decide_eq_true (hv.mpr rfl)
  · rename_i t c hl
    have hti : O.isInt t = true := hkeys (t, c) (by rw [hl]; exact List.mem_singleton_self _)
    split at h
    · obtain rfl := Option.some.inj h
      exact hinv
    · rename_i hop
      split at h
      · cases h
      · rename_i hc
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        have heq : op = .eq → pos = true := fun he => by
          cases pos
          · exact absurd ⟨he, rfl⟩ hop
          · rfl
        have hlb : (val lit).holds →
            (∀ a, (litBounds op pos c l.const).1 = some a → a ≤ (val t).num) ∧
              (∀ b, (litBounds op pos c l.const).2 = some b → (val t).num ≤ b) := fun hl' => by
          have hv := hval hl'
          rw [AffineForm.value_monomial hl] at hv
          exact litBounds_sound hne hc heq hv
        dsimp only
        split
        · rename_i hclash
          intro hall
          obtain ⟨hq1, hq2⟩ := startBounds_sound hrg hq hti (hinv.bounds (hinv.prem hall))
          obtain ⟨hl1, hl2⟩ := hlb (hlit hall)
          exact boundsClash_false hclash (raiseLo_le hq1 hl1) (lowerHi_le hq2 hl2)
        · show CInv val inputs _
          refine ⟨hinv.todo, fun hall x hx => ?_, fun hall => ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact hinv.prem hall x hx
            · rw [List.mem_singleton] at hx
              subst hx
              exact hlit hall
          · have hp : AllHold val st.prem := fun x hx => hall x (List.mem_append_left _ hx)
            have hl' : (val lit).holds :=
              hall lit (List.mem_append_right _ (List.mem_singleton_self _))
            have hb := hinv.bounds hp
            obtain ⟨hq1, hq2⟩ := startBounds_sound hrg hq hti hb
            obtain ⟨hl1, hl2⟩ := hlb hl'
            exact boundsHold_update hb (raiseLo_le hq1 hl1) (lowerHi_le hq2 hl2)
  · obtain rfl := Option.some.inj h
    exact hinv

end TermProofs

namespace COps

section ConflictProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {C : COps E} {O : NOps E R σ}
  {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}

omit [DecidableEq σ] in
/-- A round on a comparison is right. -/
theorem cmpStep_ok (hD : D.Sound O A Dg val) (haff : O.AffSound val aff)
    (hrg : O.RangeSound val rg) {inputs : List E} {st : CState E} (hinv : CInv val inputs st)
    {lit x : E} {pos : Bool} (hlit : AllHold val inputs → (val lit).holds)
    (hx : (val lit).holds → ((val x).holds ↔ pos = true)) {r : CStep E}
    (h : C.cmpStep D aff rg st lit x pos = some r) : r.Ok val inputs := by
  unfold cmpStep at h
  split at h
  · split at h
    · cases h
    · obtain rfl := Option.some.inj h
      exact hinv
  · rename_i op y z hc
    split at h
    · obtain rfl := Option.some.inj h
      exact hinv
    · rename_i hne
      obtain ⟨ly, hly, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lz, hlz, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hyi, hzi, hval⟩ := hD.cmp_val hc
      obtain ⟨hky, hvy⟩ := haff hly hyi
      obtain ⟨hkz, hvz⟩ := haff hlz hzi
      refine termStep_ok hrg hinv hlit hne
        (AffineForm.add_keys (P := fun x => O.isInt x = true) (-1) hky hkz) (fun hl => ?_) h
      have hv := hx hl
      rw [hval] at hv
      rw [AffineForm.value_add, ← hvy, ← hvz,
        show (val y).num + -1 * (val z).num = (val y).num - (val z).num by omega,
        CmpKind.holds_sub]
      exact hv

/-- A round on a literal is right. -/
theorem litStep_ok (hO : O.Sound A val) (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hrg : O.RangeSound val rg) {inputs : List E}
    {st : CState E} (hinv : CInv val inputs st) {e : E}
    (he : AllHold val inputs → (val e).holds) {fuel : Nat} {r : CStep E}
    (h : C.litStep O D aff rg fuel st e = some r) : r.Ok val inputs := by
  unfold litStep at h
  obtain ⟨⟨x, q⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  have hx : (val e).holds → ((val x).holds ↔ q = true) := fun h' =>
    (NOps.peel_holds hO hp).mp (iff_of_true h' rfl)
  dsimp only at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    split
    · exact hinv
    · rename_i hne
      intro hall
      have hv := hx (he hall)
      rw [hC.bool_val hb] at hv
      exact hne (Bool.eq_iff_iff.mpr hv)
  · split at h
    · rename_i ts hv ha
      obtain rfl := Option.some.inj h
      show CInv val inputs _
      refine ⟨fun hall y hy => ?_, hinv.prem, hinv.bounds⟩
      rcases List.mem_append.mp hy with hy | hy
      · have hxh := (hx (he hall)).mpr rfl
        rw [hO.and_val hv ha] at hxh
        exact hxh y (List.mem_reverse.mp hy)
      · exact hinv.todo hall y hy
    · exact cmpStep_ok hD haff hrg hinv he hx h

/-- The loop is right: a conflict refutes the inputs, and the final state
keeps the invariant. -/
theorem conflictLoop_ok (hO : O.Sound A val) (hC : C.Sound O Dg val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    {inputs : List E} :
    ∀ {fuel : Nat} {st : CState E} {r : CStep E}, CInv val inputs st →
      C.conflictLoop O D aff rg fuel st = some r → r.Ok val inputs
  | 0, _, _, _, h => by simp [conflictLoop] at h
  | fuel + 1, st, r, hinv, h => by
    simp only [conflictLoop] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact hinv
    · rename_i e rest htodo
      have hall_e : AllHold val inputs → (val e).holds ∧ AllHold val rest := fun hall => by
        have ht := hinv.todo hall
        rw [htodo] at ht
        exact ⟨ht e List.mem_cons_self, fun y hy => ht y (List.mem_cons_of_mem e hy)⟩
      split at h
      · exact conflictLoop_ok hO hC hD haff hrg (st := { st with todo := rest })
          ⟨fun hall => (hall_e hall).2, hinv.prem, hinv.bounds⟩ h
      · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
        have hok := litStep_ok hO hC hD haff hrg
          (st := { st with todo := rest, seen := e :: st.seen })
          ⟨fun hall => (hall_e hall).2, hinv.prem, hinv.bounds⟩ (fun hall => (hall_e hall).1) hs
        cases s with
        | conflict =>
          obtain rfl := Option.some.inj h
          exact hok
        | next st' => exact conflictLoop_ok hO hC hD haff hrg hok h

/-- When `arithmetic_conflict` finds a conflict, the inputs do not all
hold. -/
theorem arithConflict_sound (hO : O.Sound A val) (hC : C.Sound O Dg val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    {fuel : Nat} {inputs : List E} (h : C.arithConflict O D aff rg fuel inputs = some true) :
    ¬ AllHold val inputs := by
  unfold arithConflict at h
  obtain ⟨s, hs, hb⟩ := Option.map_eq_some_iff.mp h
  have hok := conflictLoop_ok hO hC hD haff hrg (CInv.init inputs) hs
  cases s with
  | conflict => exact hok
  | next _ => cases hb

end ConflictProofs

end COps

/-! ## The second loop of `arithmetic_conflict` -/

/-- A `regular_compiler::range_map`: the ranges of some terms. -/
abbrev RangeMap (E : Type) : Type := E → Option ScalarRange

/-- `context.emplace(e, r)` (`cache.emplace` in `regular_compiler::range`): `r`
for `e`, unless the context has a range for `e` already. -/
def emplace {E : Type} [DecidableEq E] (ctx : RangeMap E) (e : E) (r : ScalarRange) (x : E) :
    Option ScalarRange :=
  match ctx x with
  | some r' => some r'
  | none => if x = e then some r else none

/-- The loop of `range(value, depth, context)` (`regular_compiler::range` of a
`linear`) over the terms `ts` of a sum, from the range `acc` of the part of
the sum so far, with `f` for the ranges of the terms
(`range(term, depth, context)`), which read and fill the context. -/
def rangeTermsCtx {E : Type} (f : RangeMap E → E → Option (ScalarRange × RangeMap E)) :
    RangeMap E → ScalarRange → List (E × Int) → Option (ScalarRange × RangeMap E)
  | ctx, acc, [] => some (acc, ctx)
  | ctx, acc, p :: ps =>
    (f ctx p.1).bind fun q => rangeTermsCtx f q.2 (acc.addTerm q.1 p.2) ps

/-- `range(value, depth, context)` (`regular_compiler::range` of a `linear`):
the range of the sum `l`, and the context after it. -/
def rangeLCtx {E : Type} (f : RangeMap E → E → Option (ScalarRange × RangeMap E))
    (ctx : RangeMap E) (l : AffineForm E) : Option (ScalarRange × RangeMap E) :=
  rangeTermsCtx f ctx ⟨some l.const, some l.const⟩ l.terms

namespace NOps

variable {E R σ Ω : Type} (O : NOps E R σ)

/-- The ranges that `f` finds from a right context are right, and so is the
context that `f` leaves. -/
def CtxSound (val : E → Val σ Ω) (f : RangeMap E → E → Option (ScalarRange × RangeMap E)) :
    Prop :=
  ∀ {ctx : RangeMap E} {e : E} {r : ScalarRange} {ctx' : RangeMap E}, O.RangeSound val ctx →
    f ctx e = some (r, ctx') → O.RangeSound val ctx' ∧ (O.isInt e = true → r.Has (val e).num)

end NOps

/-- A right range of `e` keeps a right context right. -/
theorem emplace_sound {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
    {ctx : RangeMap E} (hctx : O.RangeSound val ctx) {e : E} {r : ScalarRange}
    (hr : O.isInt e = true → r.Has (val e).num) : O.RangeSound val (emplace ctx e r) := by
  intro x r' hx hxi
  unfold emplace at hx
  split at hx
  · rename_i r'' hc
    cases hx
    exact hctx hc hxi
  · split at hx
    · rename_i hxe
      cases hx
      subst hxe
      exact hr hxi
    · cases hx

/-- From a right context, the loop over the terms `ts` leaves a right
context, and when the terms are integers, its range holds `a` plus the value
of `ts` for each value `a` that `acc` holds. -/
theorem rangeTermsCtx_sound {E R σ Ω : Type} {O : NOps E R σ} {val : E → Val σ Ω}
    {f : RangeMap E → E → Option (ScalarRange × RangeMap E)} (hf : O.CtxSound val f) :
    ∀ {ctx : RangeMap E} {acc : ScalarRange} {ts : List (E × Int)} {r : ScalarRange}
      {ctx' : RangeMap E}, O.RangeSound val ctx → rangeTermsCtx f ctx acc ts = some (r, ctx') →
        O.RangeSound val ctx' ∧ ((∀ p ∈ ts, O.isInt p.1 = true) →
          ∀ a, acc.Has a → r.Has (a + AffineForm.sumT (fun x => (val x).num) ts))
  | ctx, acc, [], r, ctx', hctx, h => by
    cases h
    refine ⟨hctx, fun _ a ha => ?_⟩
    rw [AffineForm.sumT_nil, Int.add_zero]
    exact ha
  | ctx, acc, p :: ps, r, ctx', hctx, h => by
    obtain ⟨⟨rp, c1⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hrp⟩ := hf hctx hq
    obtain ⟨hc', hr⟩ := rangeTermsCtx_sound hf hc1 h
    refine ⟨hc', fun hts a ha => ?_⟩
    have := hr (fun q hq => hts q (List.mem_cons_of_mem p hq)) _
      (ScalarRange.addTerm_has p.2 ha (hrp (hts p List.mem_cons_self)))
    rw [AffineForm.sumT_cons]
    rwa [Int.add_assoc] at this

/-- The range of a sum of integer terms from a right context holds its value,
and the context after it is right. -/
theorem rangeLCtx_sound {E R σ Ω : Type} {O : NOps E R σ} {val : E → Val σ Ω}
    {f : RangeMap E → E → Option (ScalarRange × RangeMap E)} (hf : O.CtxSound val f)
    {ctx : RangeMap E} {l : AffineForm E} {r : ScalarRange} {ctx' : RangeMap E}
    (hctx : O.RangeSound val ctx) (h : rangeLCtx f ctx l = some (r, ctx')) :
    O.RangeSound val ctx' ∧
      ((∀ p ∈ l.terms, O.isInt p.1 = true) → r.Has (l.value fun x => (val x).num)) := by
  obtain ⟨hc, hr⟩ := rangeTermsCtx_sound hf hctx h
  refine ⟨hc, fun hl => ?_⟩
  have := hr hl _ (ScalarRange.has_const l.const)
  rwa [AffineForm.value_eq_sumT, Int.add_comm]

/-- The context of the second loop (`context` in
`regular_compiler::arithmetic_conflict`): the bounds of the variables. -/
def seedCtx {E : Type} [DecidableEq E] (vars : List E) (lo hi : E → Option Int) (x : E) :
    Option ScalarRange :=
  if x ∈ vars then some ⟨lo x, hi x⟩ else none

/-- When the bounds hold, the context of the second loop is right. -/
theorem seedCtx_sound {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
    {vars : List E} {lo hi : E → Option Int} (hb : BoundsHold val lo hi) :
    O.RangeSound val (seedCtx vars lo hi) := by
  intro x r hx _
  unfold seedCtx at hx
  split at hx
  · cases hx
    exact ⟨(hb x).1, (hb x).2⟩
  · cases hx

/-- The state of the second loop of `arithmetic_conflict`. -/
structure SState (E : Type) where
  /-- `todo`, top first. -/
  todo : List E
  /-- `seen` -/
  seen : List E
  /-- `context` -/
  ctx : RangeMap E
  /-- The pairs of `sub`, in the order of `sub.insert`. -/
  subs : List (E × E)

namespace SOps

section CtxRange

variable {E R σ : Type} [DecidableEq E] (S : SOps E) (O : NOps E R σ) (D : DOps E R σ)

/-- One call of `range(e, depth, context)` (`regular_compiler::range` of a
term) that the context does not answer, with `rec` for the recursive calls
(on the branches of an `ite`), which read and fill the context: `none` for a
throw. -/
def rangeCtxStep (aff : E → Option (AffineForm E)) (bl : E → Option Nat)
    (rec : RangeMap E → E → Option (ScalarRange × RangeMap E)) (ctx : RangeMap E) (e : E) :
    Option (ScalarRange × RangeMap E) :=
  match D.stoi? e with
  | some s => (bl s).map fun b => (stoiRange b, ctx)
  | none =>
    match S.len? e with
    | some s => (bl s).map fun b => (lenRange b, ctx)
    | none =>
      match O.view e with
      | .ite _ y n =>
        (aff y).bind fun ly => (rangeLCtx rec ctx ly).bind fun qy =>
          (aff n).bind fun ln => (rangeLCtx rec qy.2 ln).map fun qn =>
            (ScalarRange.join qy.1 qn.1, qn.2)
      | _ => some (⟨none, none⟩, ctx)

/-- `range(e, depth, context)` (`regular_compiler::range` of a term), with the
depth counted down in `fuel`, which is `257 - depth` (the `depth > 256`
budget check). Only the context answers (the cache lookup, with `context` as
the cache), and it keeps the range found (`cache.emplace`). -/
def rangeCtx (aff : E → Option (AffineForm E)) (bl : E → Option Nat) :
    Nat → RangeMap E → E → Option (ScalarRange × RangeMap E)
  | 0, _, _ => none
  | fuel + 1, ctx, e =>
    match ctx e with
    | some r => some (r, ctx)
    | none =>
      (S.rangeCtxStep O D aff bl (rangeCtx aff bl fuel) ctx e).map fun q =>
        (q.1, emplace q.2 e q.1)

/-- The term `e` of the second loop: a comparison `y ⋈ z` of two integers
(`regular_compiler::comparison_operator`) with more than one term in `y - z`
(`value.terms.size() > 1`), which its range in the context decides
(`regular_compiler::range_comparison`), is replaced with its truth value
(`sub.insert`). The context after the call, and the new pairs of `sub`;
`none` for a throw. -/
def cmpSub (aff : E → Option (AffineForm E)) (bl : E → Option Nat) (ctx : RangeMap E)
    (e : E) : Option (RangeMap E × List (E × E)) :=
  match D.cmp? e with
  | none => some (ctx, [])
  | some (op, y, z) =>
    (aff y).bind fun ly => (aff z).bind fun lz =>
      if 1 < (ly.add lz (-1)).terms.length then
        (rangeLCtx (S.rangeCtx O D aff bl 257) ctx (ly.add lz (-1))).map fun q =>
          (q.2, match ScalarRange.rangeCmp op q.1 with
            | some b => [(e, D.boolVal b)]
            | none => [])
      else some (ctx, [])

/-- The second loop of `arithmetic_conflict`, one round per `fuel`. -/
def subLoop (aff : E → Option (AffineForm E)) (bl : E → Option Nat) :
    Nat → SState E → Option (SState E)
  | 0, _ => none
  | fuel + 1, st =>
    match st.todo with
    | [] => some st
    | e :: rest =>
      if e ∈ st.seen then subLoop aff bl fuel { st with todo := rest }
      else
        match O.args e with
        | none => subLoop aff bl fuel { st with todo := rest, seen := e :: st.seen }
        | some ts =>
          (S.cmpSub O D aff bl st.ctx e).bind fun q =>
            subLoop aff bl fuel ⟨ts.reverse ++ rest, e :: st.seen, q.1, st.subs ++ q.2⟩

end CtxRange

section CtxProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {S : SOps E} {O : NOps E R σ}
  {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {vlen : Val σ Ω → Nat} {aff : E → Option (AffineForm E)} {bl : E → Option Nat}

omit [DecidableEq E] in
/-- One call of `range(e, depth, context)` over right recursive calls is
right. -/
theorem rangeCtxStep_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hbl : BoundSound val vlen bl)
    {rec : RangeMap E → E → Option (ScalarRange × RangeMap E)} (hrec : O.CtxSound val rec) :
    O.CtxSound val (S.rangeCtxStep O D aff bl rec) := by
  intro ctx e r ctx' hctx h
  unfold rangeCtxStep at h
  split at h
  · rename_i s hs
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    refine ⟨hctx, fun _ => ?_⟩
    obtain ⟨hss, hv⟩ := hD.stoi_val hs
    obtain ⟨-, h2⟩ := hbl hb
    rw [hv]
    apply stoiRange_has
    intro h4096
    have := h2 (by have := lt_uintMax; omega)
    rwa [hS.vlen_of_str hO hss] at this
  · split at h
    · rename_i s hs
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      refine ⟨hctx, fun _ => ?_⟩
      obtain ⟨h1, h2⟩ := hbl hb
      rw [hS.len_val hs]
      exact lenRange_has h1 h2
    · split at h
      · rename_i c y n hv
        obtain ⟨ly, hly, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨ry, cy⟩, hry, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ln, hln, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨rn, cn⟩, hrn, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨hcy, hy⟩ := rangeLCtx_sound hrec hctx hry
        obtain ⟨hcn, hn⟩ := rangeLCtx_sound hrec hcy hrn
        refine ⟨hcn, fun he => ?_⟩
        obtain ⟨-, hiy, hin⟩ := hO.ite_val hv
        obtain ⟨hyi, hni⟩ := hO.ite_sort hv
        rw [he] at hyi hni
        obtain ⟨hky, hvy⟩ := haff hly hyi
        obtain ⟨hkn, hvn⟩ := haff hln hni
        have hy' := hy hky
        have hn' := hn hkn
        rw [← hvy] at hy'
        rw [← hvn] at hn'
        apply ScalarRange.join_has
        by_cases hp : (val c).holds
        · rw [hiy hp]
          exact .inl hy'
        · rw [hin hp]
          exact .inr hn'
      · cases h
        exact ⟨hctx, fun _ => ScalarRange.has_top _⟩

/-- `range(e, depth, context)` is right at each depth. -/
theorem rangeCtx_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hbl : BoundSound val vlen bl) :
    ∀ fuel, O.CtxSound val (S.rangeCtx O D aff bl fuel)
  | 0 => fun _ h => by simp [rangeCtx] at h
  | fuel + 1 => by
    intro hctx h
    simp only [rangeCtx] at h
    split at h
    · rename_i r' hr'
      cases h
      exact ⟨hctx, hctx hr'⟩
    · obtain ⟨⟨r1, c1⟩, hq, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨hc1, hr1⟩ :=
        rangeCtxStep_sound hS hO hD haff hbl (rangeCtx_sound hS hO hD haff hbl fuel) hctx hq
      exact ⟨emplace_sound hc1 hr1, hr1⟩

/-- A term of the second loop keeps a right context right, and its pairs of
`sub` replace terms with terms of the same value. -/
theorem cmpSub_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hbl : BoundSound val vlen bl)
    {ctx : RangeMap E} {e : E} {q : RangeMap E × List (E × E)} (hctx : O.RangeSound val ctx)
    (h : S.cmpSub O D aff bl ctx e = some q) :
    O.RangeSound val q.1 ∧ ∀ p ∈ q.2, val p.2 = val p.1 := by
  unfold cmpSub at h
  split at h
  · cases h
    exact ⟨hctx, fun _ hp => (nomatch hp)⟩
  · rename_i op y z hc
    obtain ⟨ly, hly, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lz, hlz, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨⟨r, c'⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hyi, hzi, hval⟩ := hD.cmp_val hc
      obtain ⟨hky, hvy⟩ := haff hly hyi
      obtain ⟨hkz, hvz⟩ := haff hlz hzi
      obtain ⟨hc', hrv⟩ := rangeLCtx_sound (rangeCtx_sound hS hO hD haff hbl 257) hctx hr
      have hhas := hrv (AffineForm.add_keys (P := fun x => O.isInt x = true) (-1) hky hkz)
      rw [AffineForm.value_add, ← hvy, ← hvz,
        show (val y).num + -1 * (val z).num = (val y).num - (val z).num by omega] at hhas
      refine ⟨hc', ?_⟩
      dsimp only
      split
      · rename_i b hb
        intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        show val (D.boolVal b) = val e
        rw [hD.boolVal_val, hval]
        exact congrArg Val.prop
          (propext ((ScalarRange.rangeCmp_sound hb hhas).trans (CmpKind.holds_sub op _ _)))
      · intro _ hp
        exact nomatch hp
    · cases h
      exact ⟨hctx, fun _ hp => (nomatch hp)⟩

/-- From a right context, the second loop finds pairs of `sub` that replace
terms with terms of the same value. -/
theorem subLoop_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hbl : BoundSound val vlen bl) :
    ∀ {fuel : Nat} {st st' : SState E}, S.subLoop O D aff bl fuel st = some st' →
      O.RangeSound val st.ctx → (∀ p ∈ st.subs, val p.2 = val p.1) →
        ∀ p ∈ st'.subs, val p.2 = val p.1
  | 0, _, _, h, _, _ => by simp [subLoop] at h
  | fuel + 1, st, st', h, hctx, hsubs => by
    simp only [subLoop] at h
    split at h
    · cases h
      exact hsubs
    · split at h
      · exact subLoop_sound hS hO hD haff hbl h hctx hsubs
      · split at h
        · exact subLoop_sound hS hO hD haff hbl h hctx hsubs
        · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hc, hs⟩ := cmpSub_sound hS hO hD haff hbl hctx hq
          refine subLoop_sound hS hO hD haff hbl h hc fun p hp => ?_
          rcases List.mem_append.mp hp with hp | hp
          · exact hsubs p hp
          · exact hs p hp

end CtxProofs

end SOps

/-! ## `arithmetic_conflict` and `consequence_implied` -/

/-- Lists of terms with the same values hold together. -/
theorem allHold_of_map {E σ Ω : Type} {val : E → Val σ Ω} {xs ys : List E}
    (h : xs.map val = ys.map val) (hx : AllHold val xs) : AllHold val ys := by
  intro y hy
  have hm : val y ∈ xs.map val := by
    rw [h]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨x, hx', hxy⟩ := List.mem_map.mp hm
  rw [← hxy]
  exact hx x hx'

namespace COps

section Simp

variable {E R σ : Type} [DecidableEq E] (C : COps E) (O : NOps E R σ) (D : DOps E R σ)
  (S : SOps E)

/-- `arithmetic_conflict(inputs, &simplified)`
(`regular_compiler::arithmetic_conflict`): whether the inputs have a
conflict, and the simplified inputs, with `[]` when the call leaves
`simplified` empty (when `variables` or `sub` is empty). The simplified
inputs are the inputs with `sub` applied, with the premises in front of the
first one (`boolean(true, premises)`). -/
def arithConflictSimp (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange)
    (bl : E → Option Nat) (fuel : Nat) (inputs : List E) : Option (Bool × List E) :=
  (C.conflictLoop O D aff rg fuel (CState.init inputs)).bind fun s =>
    match s with
    | .conflict => some (true, [])
    | .next st =>
      if st.vars.isEmpty then some (false, [])
      else
        (S.subLoop O D aff bl fuel ⟨inputs.reverse, [], seedCtx st.vars st.lo st.hi, []⟩).bind
          fun s2 =>
            if s2.subs.isEmpty then some (false, [])
            else
              (inputs.mapM (O.safeReplace s2.subs fuel)).bind fun outs =>
                match outs with
                | [] => none
                | o :: os => some (false, O.bool true (st.prem ++ [o]) :: os)

/-- `consequence_implied(c, inputs)` (`regular_compiler::consequence_implied`):
whether the inputs imply `c`. They do when the inputs and `¬c` have an
arithmetic conflict, and when `c` is `¬(w ⊑ s)` for a needle `w` with a
character that is not a digit and the inputs and `str.to_int s < 0` have a
conflict, as a decimal string `s` has no such needle. -/
def consequenceImplied (Dg : Digits σ) (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (fuel : Nat) (c : E) (inputs : List E) : Option Bool :=
  (C.arithConflict O D aff rg fuel (inputs ++ [O.neg c])).bind fun b =>
    if b then some true
    else
      match O.view c, O.args c with
      | .not, some [p] =>
        match C.occurs? p with
        | some (w, s) =>
          match O.lit? w with
          | some u =>
            if u.any fun ch => (Dg.value? ch).isNone then
              C.arithConflict O D aff rg fuel (inputs ++ [D.comparison O .lt (C.mkStoi s) 0])
            else some false
          | none => some false
        | none => some false
      | _, _ => some false

end Simp

section SimpProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {C : COps E} {O : NOps E R σ}
  {D : DOps E R σ} {S : SOps E} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {vlen : Val σ Ω → Nat} {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}
  {bl : E → Option Nat}

/-- When `arithmetic_conflict` finds a conflict, the inputs do not all hold,
and when it simplifies the inputs, the simplified inputs hold exactly when
the inputs do. -/
theorem arithConflictSimp_sound (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val) (haff : O.AffSound val aff)
    (hrg : O.RangeSound val rg) (hbl : BoundSound val vlen bl) {fuel : Nat}
    {inputs : List E} {b : Bool} {outs : List E}
    (h : C.arithConflictSimp O D S aff rg bl fuel inputs = some (b, outs)) :
    (b = true → ¬ AllHold val inputs) ∧
      (outs ≠ [] → (AllHold val inputs ↔ AllHold val outs)) := by
  unfold arithConflictSimp at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  have hok := conflictLoop_ok hO hC hD haff hrg (CInv.init inputs) hs
  cases s with
  | conflict =>
    dsimp only at h
    cases h
    exact ⟨fun _ => hok, fun h' => absurd rfl h'⟩
  | next st =>
    have hinv : CInv val inputs st := hok
    dsimp only at h
    split at h
    · cases h
      exact ⟨fun h' => (nomatch h'), fun h' => absurd rfl h'⟩
    · obtain ⟨s2, hs2, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        exact ⟨fun h' => (nomatch h'), fun h' => absurd rfl h'⟩
      · obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        · rename_i o os
          cases h
          have key : AllHold val st.prem → (o :: os).map val = inputs.map val := fun hp =>
            CacheSound.mapM_vals (NOps.safeReplace_sound hO (SOps.subLoop_sound hS hO hD haff
              hbl hs2 (seedCtx_sound (hinv.bounds hp)) fun _ h' => (nomatch h')) fuel) hxs
          refine ⟨fun h' => (nomatch h'), fun _ => ⟨fun hall => ?_, fun hall => ?_⟩⟩
          · have hp := hinv.prem hall
            have ho := allHold_of_map (key hp).symm hall
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [hO.bool_and]
              intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hp y hy
              · rw [List.mem_singleton] at hy
                subst hy
                exact ho _ List.mem_cons_self
            · exact ho x (List.mem_cons_of_mem _ hx)
          · have h0 := hall _ List.mem_cons_self
            rw [hO.bool_and] at h0
            have hp : AllHold val st.prem := fun y hy => h0 y (List.mem_append_left _ hy)
            refine allHold_of_map (key hp) fun x hx => ?_
            rcases List.mem_cons.mp hx with rfl | hx
            · exact h0 _ (List.mem_append_right _ (List.mem_singleton_self _))
            · exact hall x (List.mem_cons_of_mem _ hx)

/-- When `consequence_implied` answers yes, the inputs imply the
consequence. -/
theorem consequenceImplied_sound (hO : O.Sound A val) (hC : C.Sound O Dg val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    {fuel : Nat} {c : E} {inputs : List E}
    (h : C.consequenceImplied O D Dg aff rg fuel c inputs = some true)
    (hall : AllHold val inputs) : (val c).holds := by
  have hcons : ∀ {x}, C.arithConflict O D aff rg fuel (inputs ++ [x]) = some true →
      ¬ (val x).holds := by
    intro x hx hv
    apply arithConflict_sound hO hC hD haff hrg hx
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hall y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hv
  unfold consequenceImplied at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  apply Classical.byContradiction
  intro hn
  split at h
  · rename_i hbt
    subst hbt
    apply hcons hb
    rw [hO.neg_val]
    exact hn
  · split at h
    · rename_i p hv ha
      obtain ⟨x, hx, hvc⟩ := hO.not_val hv ha
      have hxp : p = x := by
        simp only [List.cons.injEq, and_true] at hx
        exact hx
      rw [← hxp] at hvc
      have hp : (val p).holds := by
        rw [hvc] at hn
        exact Classical.byContradiction hn
      split at h
      · rename_i w s hoc
        split at h
        · rename_i u hlit
          split at h
          · rename_i hany
            obtain ⟨hsw, hocc⟩ := hC.occurs_val hoc
            obtain ⟨hwstr, hwv⟩ := hO.lit_val hlit
            have hss : O.isStr s = true := hsw.trans hwstr
            obtain ⟨a, b', hword⟩ := hocc hss hp
            have hwu : (val w).word = u := congrArg Val.word hwv
            rw [hwu] at hword
            have hneg : Dg.toInt (val s).word < 0 := by
              apply Classical.byContradiction
              intro hnn
              obtain ⟨ds, hd, -, hw, -⟩ :=
                Digits.toInt_spec (Dg := Dg) (show 0 ≤ Dg.toInt (val s).word by omega)
              obtain ⟨ch, hch, hnone⟩ := List.any_eq_true.mp hany
              have hmem : ch ∈ (val s).word := by
                rw [hword]
                exact List.mem_append_left _ (List.mem_append_right _ hch)
              rw [hw] at hmem
              obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hmem
              rw [(Dg.value?_iff (Dg.digit d) d).mpr ⟨hd d hdm, rfl⟩] at hnone
              cases hnone
            apply hcons h
            rw [DOps.comparison_val hO hD (hC.mkStoi_val s).1 .lt 0, (hC.mkStoi_val s).2 hss]
            exact hneg
          · cases h
        · cases h
      · cases h
    · cases h

end SimpProofs

end COps

end Z3SeqProofs.SeqRegular.Compiler
