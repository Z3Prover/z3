import Z3SeqProofs.EBA
import Z3SeqProofs.TotalOrder
import Z3SeqProofs.RangePredicate.Extensionality

/-!
# `seq::range_predicate` as an effective Boolean algebra

`RangePred maxChar` (`RangePredicate/Basic.lean`) is the canonical range
vector of `seq::range_predicate` (`src/ast/rewriter/seq_range_predicate.{h,cpp}`):
sorted, disjoint, non-adjacent, non-empty ranges within `[0, maxChar]`.
This module packages it as the `EBA` at which the generic regex,
derivative and bisimulation development is instantiated for Z3's
character guards.

## Link to Z3

`range_predicate` is Z3's canonical representation of character sets. It
enters the regex and derivative code in three places.

* `seq::predicate_algebra` (`guard_set.{h,cpp}`) is Z3's concrete EBA
  over character guards, i.e. Boolean expressions over the derivative
  variable `(:var 0)`. For `Char` it translates a guard into a
  `range_predicate` (`guard_to_range_predicate` in
  `seq_range_collapse.cpp`, mapping `not`/`and`/`or` to `~`/`&`/`|`)
  and back (`from_ranges`). `normalize`, and with it `mk_and`, `mk_or`
  and `mk_not`, is the round trip `from_ranges ∘ guard_to_range_predicate`,
  so guards denoting the same character set become the same AST. `eval`
  (and `guard_set::eval`, for a conjunction of guards) decides whether a
  guard is satisfiable and returns a witness if it is, or returns
  `l_undef` if the guard does not translate. The bisimulation
  (`regex_bisim::are_equivalent_core`) evaluates the guard of every
  derivative leaf with `eval`; see "Leaf pruning" below.
* `derive::mk_ite` (`seq_derive.cpp`) normalizes the condition of every
  transition-regex `ite` in this way, so its `true`/`false` tests are
  `p = topV` and `p = botV`.
* The rewriter fast paths `try_collapse_re_union`, `try_collapse_re_inter`
  and the inline one of `mk_re_diff` (`seq_rewriter.cpp`) translate both
  operands with `regex_to_range_predicate`, combine them with `|`, `&` or
  `-`, and materialize the result with `range_predicate_to_regex`. They
  are the predicate-atom cases of `RE.tryCollapseUnion`,
  `RE.tryCollapseInter` and `smartDiff`, and of `tryCollapseU` and
  `tryCollapseI` (`SeqRewriter.lean`).

The operations of this module are those `range_predicate` operations:

* `empty`, `top`, `singleton`, `range` are `botV`, `topV`,
  `RangePred.singleton`, `RangePred.range` (including the clipping of
  `hi` to `max_char`).
* `is_singleton` is `RangePred.singleton?`. It returns `some c` exactly
  when `c` is the only character in the set (`RangePred.singleton?_iff`).
* `operator|`, `operator&`, `operator~` are `supV`, `infV`, `complV`,
  which model the C++ linear sweeps step by step (`unionAux`,
  `interAux`, `complAux`) and are proven to preserve canonical form.
* `operator-` and `operator^` are `diffV` and `xorV`. `xorV` is literally
  `(p | q) - (p & q)`, as in C++. `diffV` is defined as `p & ~q` rather
  than as the C++ nested sweep. Since canonical form is unique
  (`RangePred.ext'`), any correct implementation of `operator-` returns
  exactly the value of `diffV`; only the correctness of the C++ sweep
  itself is not verified here.
* `equals` (`operator==`) is `DecidableEq`: elementwise equality of the
  range vectors, which decides semantic equivalence by `RangePred.ext'`.
  In particular `is_empty` and `is_top` are `p = botV` and `p = topV`,
  complete by `RangePred.eq_botV_iff` and `RangePred.eq_topV_iff`, so the
  smart constructors' `== EBA.top` tests are semantic at this instance.
* `operator<` is the `TotalOrder` instance: lexicographic on the range
  sequence, with each range compared by `lo` and then `hi`, and a proper
  prefix ordered first. Z3 does not currently call it:
  `predicate_algebra::less` orders normalized guards by AST id. The
  canonical-union development needs only some fixed decidable total
  order (`TotalOrder.lean`), and `operator<` is one that depends only on
  the character set.
* `predicate_algebra::eval` and `guard_set::eval` on a translated guard
  are `RangePred.wit`: `l_false` is `none`, and the witness of `l_true`
  is the lower bound of the first range, i.e. the least satisfying
  character (`RangePred.wit_least`). By `wit_sound` and `wit_complete`,
  `evOfWit RangePred.wit` meets `EvSat` and `EvUnsat`, the hypotheses on
  the guard evaluation of the bisimulation theorems in `BisimUF.lean`.

## Gaps

* `contains` is a binary search; `modelsB` is a linear `List.any`. They
  agree on canonical vectors, but the binary search is not modeled.
* `hash`, `cardinality` and `display` are not modeled.
* `equals` and `operator<` first compare `max_char`; here `maxChar` is a
  type index, so both operands always share it.
* `unionAux` and `interAux` are well-founded recursive and `complAux` is
  structural. So closed instances of `supV` and `infV` are evaluated by
  `#eval` and `decide +kernel`, but plain `decide` gets stuck on them,
  because well-founded definitions are irreducible for the elaborator.
* Materialization. `range_predicate_to_regex` returns `re.empty` for the
  empty predicate, and otherwise the union of `mk_range` of its ranges:
  `re.allchar` for the full range, `to_re "c"` for a one-character range,
  and a `re.range` for any other (`ClassTerm.materialize` in
  `ClassSpelling.lean`). The collapses `RE.tryCollapseUnion`,
  `RE.tryCollapseInter` and `smartDiff` always return `.pred p`, so an
  empty result is `.pred botV` here where Z3 builds `re.empty` (`.bot`).
  Both denote the empty language; they differ as syntax, which matters
  where states are identified syntactically, as in the bisimulation.
  `ofPred` (`SeqRewriter.lean`), with which `tryCollapseU` and
  `tryCollapseI` materialize, returns `.bot` for `botV`, as Z3 does.
* Leaf pruning. Z3 cleans the cofactor list in two stages. First,
  `derive::get_cofactors` prunes the paths its own path state refutes
  (signed atoms and an interval set; `push`, `eval_path_cond`). This is
  exact for conjunctions of single-range literals, the only guards that
  derivatives of `str.to_re` and literal `re.range` produce, but other
  guards, such as the multi-range disjunctions emitted by `from_ranges`,
  can survive unsatisfiable. Second, `are_equivalent_core` (pass 1)
  evaluates every remaining guard with `eval` and drops the leaves it
  refutes. The liveness search of the sequence solver (`seq::live_states`
  in `seq_regex_live.cpp`) has no second stage: it adds a successor state
  for every leaf whose target is not `re.empty`. In `BisimUF.lean` the
  cofactor function `z3Cofs` prunes nothing, and pass 1 (`cofLive`) drops
  the leaves the guard evaluation refutes. With `evOfWit RangePred.wit`,
  which is `eval` on translatable guards, pass 1 keeps exactly the
  leaves with a satisfiable guard, as Z3's two stages do. The cofactor
  function `z3CofsS` (`SmartDerivative.lean`) also models the first
  stage, with the path state as a parameter that is assumed only to be
  sound; the mechanism of the path state is not modeled. Its instance
  `witCfg RangePred.wit` decides every path, and so prunes every path
  that Z3 prunes. `PathPruning.lean` shows abstractly that pruning with
  any sound refutation is harmless.
* Uncertain guards. A guard that does not translate, such as the `select`
  guard of `re.of.pred` over an uninterpreted array, evaluates to
  `l_undef`. (`derive_of_pred` expands `store` chains, so the array
  `store(store(K(false), 'a', true), 'c', true)` still yields the
  translatable guard `e = 'c' ∨ e = 'a'`.) Z3 keeps such a leaf but marks
  its path uncertain: a nullable or distinguishing leaf on an uncertain
  path rules out `l_true` without proving `l_false`, so the verdict is
  `l_undef` unless a certain path decides `l_false`. `bisimLoop` in
  `BisimUF.lean` models this tracking for any guard evaluation, but such
  guards have no counterpart here: every predicate of an
  `RE (RangePred maxChar)` is a concrete character set, so
  `evOfWit RangePred.wit` decides every guard and every path is certain.
  `Example.lean` runs the model with evaluations that decide fewer
  guards.
-/

namespace Z3SeqProofs

/-! ## The `EBA` instance -/

instance rangePredEBA (maxChar : Nat) : EBA (RangePred maxChar) (Alphabet maxChar) where
  models       := RangePred.modelsB
  bot          := RangePred.botV maxChar
  top          := RangePred.topV maxChar
  compl        := RangePred.complV
  inf          := RangePred.infV
  sup          := RangePred.supV
  models_bot   := botV_correct maxChar
  models_top   := topV_correct maxChar
  models_compl := complV_correct
  models_inf   := infV_correct
  models_sup   := supV_correct

/-! ## Equality and order -/

/-- `range_predicate::equals`: elementwise equality of the range vectors. -/
instance (maxChar : Nat) : DecidableEq (RangePred maxChar) := fun p q =>
  decidable_of_iff (p.ranges = q.ranges) ⟨RangePred.eq_of_ranges_eq, congrArg RangePred.ranges⟩

/-- `range_predicate::operator<`. -/
instance (maxChar : Nat) : TotalOrder (RangePred maxChar) where
  le p q := TotalOrder.le p.ranges q.ranges
  le_refl p := TotalOrder.le_refl p.ranges
  le_trans hpq hqr := TotalOrder.le_trans hpq hqr
  le_antisymm hpq hqp := RangePred.eq_of_ranges_eq (TotalOrder.le_antisymm hpq hqp)
  le_total p q := TotalOrder.le_total p.ranges q.ranges
  decLe p q := TotalOrder.decLe p.ranges q.ranges

/-- `range_predicate::is_empty` is semantically complete. -/
theorem RangePred.eq_botV_iff {maxChar : Nat} (p : RangePred maxChar) :
    p = RangePred.botV maxChar ↔ ∀ c, p.modelsB c = false := by
  constructor
  · rintro rfl c
    exact botV_correct maxChar c
  · intro h
    exact RangePred.ext' _ _ fun c => by rw [h c, botV_correct]

/-- `range_predicate::is_top` is semantically complete. -/
theorem RangePred.eq_topV_iff {maxChar : Nat} (p : RangePred maxChar) :
    p = RangePred.topV maxChar ↔ ∀ c, p.modelsB c = true := by
  constructor
  · rintro rfl c
    exact topV_correct maxChar c
  · intro h
    exact RangePred.ext' _ _ fun c => by rw [h c, topV_correct]

/-! ## Factories -/

/-- `range_predicate::singleton`. -/
def RangePred.singleton (maxChar c : Nat) (h : c ≤ maxChar) : RangePred maxChar :=
  ⟨[(c, c)], ⟨Nat.le_refl c, h⟩⟩

theorem RangePred.singleton_correct (maxChar c : Nat) (h : c ≤ maxChar) (a : Alphabet maxChar) :
    (RangePred.singleton maxChar c h).modelsB a = true ↔ a.val = c := by
  rw [modelsB_iff]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hr
    omega
  · intro ha
    exact ⟨(c, c), List.mem_singleton_self _, by omega, by omega⟩

/-- `range_predicate::range`: the characters in `[lo, hi]`, with `hi`
clipped to `maxChar`, and the empty predicate if `hi < lo` or
`maxChar < lo`. -/
def RangePred.range (maxChar lo hi : Nat) : RangePred maxChar :=
  if h : lo ≤ hi ∧ lo ≤ maxChar then
    ⟨[(lo, min hi maxChar)], ⟨Nat.le_min.mpr h, Nat.min_le_right hi maxChar⟩⟩
  else
    RangePred.botV maxChar

theorem RangePred.range_correct (maxChar lo hi : Nat) (a : Alphabet maxChar) :
    (RangePred.range maxChar lo hi).modelsB a = true ↔ lo ≤ a.val ∧ a.val ≤ hi := by
  have ha := a.isLt
  unfold RangePred.range
  split
  next =>
    rw [modelsB_iff]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      obtain rfl := List.mem_singleton.mp hr
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(lo, min hi maxChar), List.mem_singleton_self _, by omega, by omega⟩
  next h =>
    rw [botV_correct]
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · rintro ⟨h1, h2⟩
      exact absurd ⟨Nat.le_trans h1 h2, by omega⟩ h

/-! ## Singleton recognition -/

/-- `range_predicate::is_singleton` succeeds when the only range has equal
endpoints. On success the output character is its lower endpoint. -/
def RangePred.singleton? {maxChar : Nat} : RangePred maxChar → Option (Alphabet maxChar)
  | ⟨[(lo, hi)], h⟩ =>
    if lo = hi then some ⟨lo, Nat.lt_succ_of_le (Nat.le_trans h.1 h.2)⟩ else none
  | _ => none

/-- A canonical predicate accepts just `c` iff its range list is `[(c, c)]`. -/
theorem RangePred.singleton?_iff {maxChar : Nat} (p : RangePred maxChar) (c : Alphabet maxChar) :
    p.singleton? = some c ↔ ∀ a, p.modelsB a = true ↔ a = c := by
  have hc : c.val ≤ maxChar := Nat.le_of_lt_succ c.isLt
  have hs (a : Alphabet maxChar) :
      (RangePred.singleton maxChar c.val hc).modelsB a = true ↔ a = c := by
    rw [RangePred.singleton_correct, Fin.ext_iff]
  constructor
  · intro h
    match p with
    | ⟨[], _⟩ | ⟨_ :: _ :: _, _⟩ => contradiction
    | ⟨[(lo, hi)], _⟩ =>
      simp only [RangePred.singleton?] at h
      split at h
      · rename_i heq
        subst hi
        obtain rfl := Option.some.inj h
        exact hs
      · contradiction
  · intro h
    have hp := RangePred.ext' p (RangePred.singleton maxChar c.val hc) fun a =>
      bool_ext ((h a).trans (hs a).symm)
    rw [hp]
    simp [RangePred.singleton, RangePred.singleton?]

/-! ## Difference and symmetric difference -/

/-- `range_predicate::operator-`, by value (see the module docstring). -/
def RangePred.diffV {maxChar : Nat} (p q : RangePred maxChar) : RangePred maxChar :=
  p.infV q.complV

theorem diffV_correct {maxChar : Nat} (p q : RangePred maxChar) (c : Alphabet maxChar) :
    (p.diffV q).modelsB c = (p.modelsB c && !(q.modelsB c)) := by
  rw [RangePred.diffV, infV_correct, complV_correct]

/-- `range_predicate::operator^`: `(p | q) - (p & q)`. -/
def RangePred.xorV {maxChar : Nat} (p q : RangePred maxChar) : RangePred maxChar :=
  (p.supV q).diffV (p.infV q)

theorem xorV_correct {maxChar : Nat} (p q : RangePred maxChar) (c : Alphabet maxChar) :
    (p.xorV q).modelsB c = (p.modelsB c ^^ q.modelsB c) := by
  rw [RangePred.xorV, diffV_correct, supV_correct, infV_correct]
  cases p.modelsB c <;> cases q.modelsB c <;> rfl

/-! ## Witnesses -/

/-- The witness `guard_set::eval` and `predicate_algebra::eval` extract
from a satisfiable character guard: `ranges[0].first`, or `none` for the
empty predicate. -/
def RangePred.wit {maxChar : Nat} : RangePred maxChar → Option (Alphabet maxChar)
  | ⟨[], _⟩ => none
  | ⟨r :: _, hc⟩ => some ⟨r.1, by obtain ⟨h1, h2⟩ := hc.head; omega⟩

theorem RangePred.wit_sound {maxChar : Nat} :
    ∀ (p : RangePred maxChar) (a : Alphabet maxChar), p.wit = some a → p.modelsB a = true
  | ⟨[], _⟩, _, h => nomatch h
  | ⟨r :: _, hc⟩, _, h => by
      obtain rfl := Option.some.inj h
      obtain ⟨h1, _⟩ := hc.head
      rw [modelsB_iff]
      exact ⟨r, List.mem_cons_self .., Nat.le_refl _, h1⟩

theorem RangePred.wit_complete {maxChar : Nat} :
    ∀ (p : RangePred maxChar), p.wit = none → ∀ a : Alphabet maxChar, p.modelsB a = false
  | ⟨[], _⟩, _, _ => rfl
  | ⟨_ :: _, _⟩, h, _ => nomatch h

/-- The witness is the least character satisfying the predicate. -/
theorem RangePred.wit_least {maxChar : Nat} :
    ∀ (p : RangePred maxChar) (a b : Alphabet maxChar), p.wit = some a → p.modelsB b = true →
      a.val ≤ b.val
  | ⟨[], _⟩, _, _, h, _ => nomatch h
  | ⟨r :: _, hc⟩, _, b, h, hb => by
      obtain rfl := Option.some.inj h
      rw [modelsB_iff] at hb
      obtain ⟨r', hr', h1, _⟩ := hb
      show r.1 ≤ b.val
      rcases List.mem_cons.mp hr' with rfl | hmem
      · exact h1
      · exact Nat.le_trans (IsCanonical.le_head_of_mem hc r' hmem) h1

end Z3SeqProofs
