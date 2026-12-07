import Z3SeqProofs.SeqRegular.Prepare

/-
`reduce` (`src/ast/simplifiers/seq_regular_simplifier.cpp`, lines
1987–2100) normalizes each formula of `prepared`, the outputs of
`prepare_conversions`, in the decimal mode of `normalize` (lines 2024–2027).
This mode lowers each node with `lower_decimal` (`LowerDecimal.lean`), which
pushes a record `{original, replacement, magnitude}` to `decimal_rewrites`
for each comparison that it changes (line 712). The cache
`decimal_normalized` and the records start empty: they belong to the
`regular_compiler` of the call (line 2000), and no other line runs the
decimal mode (line 2025) or `lower_decimal` (line 1810).
`retain_shared_conversions` (lines 1715–1763) then puts back some of the
comparisons in the new formulas `decimals`, and when it gives back `false`,
`reduce` goes back to `prepared` (lines 2028–2031). This file covers these
lines, the decimal stage of `reduce`.

`retain_shared_conversions` gives back `true` at once when there are no
records (line 1716). Else it walks through the subterms of the formulas, and
collects the terms `str.to_int s` among them in `shared` (lines 1717–1728).
It gives back `true` when there are none (line 1729), and `false` when no
record is a magnitude bound (lines 1730–1732). Else, for each record whose
replacement is not `true` or `false`, it walks through the subterms of the
comparison of the record, and when one of them is in `shared`, that is, when
the formulas still have a term `str.to_int s` of the comparison, it pairs the
replacement with the comparison, conjoined with the replacement when the
record is a magnitude bound (lines 1734–1754). The comparison keeps the
arithmetic of `str.to_int s`, which the formulas still have, and the
conjunction also keeps the membership of a magnitude bound, a new regex
lemma, whereas the membership of the other records only says whether `s` is
a number, which a digit-language axiom already does (the comment at lines
1749–1750). Last, when there are pairs, `expr_safe_replace` replaces their
sources by their targets in each formula (lines 1755–1761).

Each record replaces a comparison by a formula with its value
(`RewritesSound`), so that the target of each pair has the value of its
source, whichever records the walks pick: for a record that is not a
magnitude bound, the target is the comparison, and for a magnitude bound,
the conjunction of the comparison with its replacement, which has the value
of the comparison, as the comparison is a formula. So `expr_safe_replace`
keeps the value of each formula (`safeReplace_sound`). The decimal mode
keeps the value of each formula and the records right (`normalize_sound`,
with `RewritesSound` as the invariant of its state). So the decimal stage
keeps the value of each formula, and is a phase that leaves `contextual`
alone.

* `DOps.decimalPass` is the loop of lines 2024–2027. It keeps the value of
  each formula and the records right (`decimalPass_sound`).
* `NOps.walk` is the walks of lines 1717–1728 and 1736–1747, and
  `NOps.shared` is `shared` after the first one.
* `KOps` is what `retain_shared_conversions` asks of the terms besides
  `NOps`, `DOps` and `COps`: `m.mk_and`, which builds the conjunction as it
  is, unlike `br.mk_and` (`NOps.bool`). `KOps.Sound` says that it has the
  value of a conjunction.
* `KOps.retainPairs` is the loop of lines 1734–1754. The targets of its
  pairs have the values of their sources (`retainPairs_sound`).
* `KOps.retainShared` is `retain_shared_conversions`, which keeps the value
  of each formula (`retainShared_sound`).
* `KOps.decimalStage` is lines 2024–2031, which keep the value of each
  formula (`decimalStage_val`), and so are a phase (`decimalStage_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`.
* The sets `shared` and `seen` have the addresses of the terms as keys,
  which are the same exactly for equal terms, as the terms are hash-consed.
  The model keeps them as lists.
* The loops have no bound in the C++. The model counts their rounds down in
  `fuel`, and `none` stands for a `fuel` that is too small, and for a throw.
  `reduce` catches the throws of lines 2024–2031 and keeps its formulas
  (lines 2035–2040).
* Quantifiers, as in `SafeReplace.lean`.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## The decimal pass (lines 2024–2027) -/

namespace DOps

section Pass

variable {E R σ : Type} [DecidableEq E] (D : DOps E R σ) (O : NOps E R σ) (A : ReAlg R σ)
  (Dg : Digits σ)

/-- The loop of lines 2024–2027 from the cache `decimal_normalized` and the
records `decimal_rewrites`: each formula normalized in the decimal mode, and
the records after the loop. -/
def decimalPass (aff : E → Option (AffineForm E)) (fuel : Nat) :
    (E → Option E) → List (E × E × Bool) → List E → Option (List E × List (E × E × Bool))
  | _, rws, [] => some ([], rws)
  | cache, rws, e :: es =>
    (O.normalize (D.decimalStep O A Dg aff) fuel cache rws e).bind fun p =>
      (decimalPass aff fuel p.2.1 p.2.2 es).map fun q => (p.1 :: q.1, q.2)

end Pass

section PassProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {D : DOps E R σ} {O : NOps E R σ}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {aff : E → Option (AffineForm E)}

/-- The decimal pass keeps the value of each formula, and keeps the records
right. -/
theorem decimalPass_sound (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) {fuel : Nat} :
    ∀ {cache : E → Option E} {rws rws' : List (E × E × Bool)} {ins outs : List E},
      CacheSound val cache → RewritesSound val rws →
      D.decimalPass O A Dg aff fuel cache rws ins = some (outs, rws') →
      outs.map val = ins.map val ∧ RewritesSound val rws'
  | _, _, _, [], _, _, hrws, h => by
    simp only [decimalPass, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hrws⟩
  | _, _, _, e :: es, _, hc, hrws, h => by
    simp only [decimalPass] at h
    obtain ⟨⟨r, c, s⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rs, s'⟩, hq, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hr, hc', hs⟩ := NOps.normalize_sound (Inv := RewritesSound val)
      (decimalStep_sound hO hA hD haff) (RewritesSound.decimalStep hO hA hD haff) hc hrws hp
    obtain ⟨hrs, hs'⟩ := decimalPass_sound hO hA hD haff hc' hs hq
    exact ⟨by simp only [List.map_cons, hr, hrs], hs'⟩

end PassProofs

end DOps

/-! ## The walks (lines 1717–1728 and 1736–1747) -/

namespace NOps

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- The walks of lines 1717–1728 and 1736–1747 on the stack `todo`, top
first, with the terms seen so far in `seen`: a popped term that is not in
`seen` is put in it, and the arguments of an application are pushed in their
order, so that the last one is on top. The answer is `seen` once the stack
is empty. -/
def walk : Nat → List E → List E → Option (List E)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, e :: todo, seen =>
    if e ∈ seen then walk fuel todo seen
    else walk fuel (((O.args e).getD []).reverse ++ todo) (e :: seen)

/-- `shared` after lines 1717–1728: the terms `str.to_int s`
(`u.str.is_stoi`) that the walk from the formulas `fs`, whose last one is on
top (line 1719), meets. -/
def shared (D : DOps E R σ) (fuel : Nat) (fs : List E) : Option (List E) :=
  (O.walk fuel fs.reverse []).map fun seen => seen.filter fun e => (D.stoi? e).isSome

end NOps

/-! ## `retain_shared_conversions` (lines 1715–1763) -/

/-- What `retain_shared_conversions` asks of the terms besides `NOps`, `DOps`
and `COps`. -/
structure KOps (E : Type) where
  /-- `m.mk_and(a, b)` (line 1752), which builds the conjunction as it is,
  unlike `br.mk_and` (`NOps.bool`). -/
  mkAnd : E → E → E

/-- The conjunctions of `K` have the values of conjunctions. -/
structure KOps.Sound {E σ Ω : Type} (K : KOps E) (val : E → Val σ Ω) : Prop where
  mkAnd_val : ∀ a b, val (K.mkAnd a b) = .prop ((val a).holds ∧ (val b).holds)

namespace KOps

section Retain

variable {E R σ : Type} [DecidableEq E] (K : KOps E) (O : NOps E R σ) (C : COps E)
  (D : DOps E R σ)

/-- The pairs of `sub` after the loop of lines 1734–1754 over the records
`rws` of `decimal_rewrites`, as triples `(o, r, m)`, with the terms `shared`
of lines 1717–1728. A record whose replacement `r` is `true` or `false` is
skipped (line 1735). Else, when the walk from its comparison `o` meets a term
in `shared` (lines 1736–1748), the record pairs `r` with `o`, conjoined with
`r` when the record is a magnitude bound (lines 1751–1753). -/
def retainPairs (shared : List E) (fuel : Nat) : List (E × E × Bool) → Option (List (E × E))
  | [] => some []
  | (o, r, m) :: rws =>
    if (C.bool? r).isSome then retainPairs shared fuel rws
    else
      (O.walk fuel [o] []).bind fun seen =>
        if seen.any (fun e => decide (e ∈ shared)) then
          (retainPairs shared fuel rws).map fun ps => (r, if m then K.mkAnd o r else o) :: ps
        else retainPairs shared fuel rws

/-- `retain_shared_conversions(formulas)` (lines 1715–1763) on the formulas
`fs`, with the records `rws` of `decimal_rewrites`: what it gives back and
the formulas after it, with `none` for a throw. It leaves the formulas alone
and gives back `true` when there are no records (line 1716), no terms in
`shared` (line 1729) or no pairs (line 1755), and `false` when no record is
a magnitude bound (lines 1730–1732). Else it replaces the sources of the
pairs by their targets in each formula (lines 1756–1762). -/
def retainShared (fuel : Nat) (rws : List (E × E × Bool)) (fs : List E) :
    Option (Bool × List E) :=
  if rws = [] then some (true, fs)
  else
    (O.shared D fuel fs).bind fun shared =>
      if shared = [] then some (true, fs)
      else if !rws.any (fun p => p.2.2) then some (false, fs)
      else
        (K.retainPairs O C shared fuel rws).bind fun subs =>
          if subs = [] then some (true, fs)
          else (fs.mapM (O.safeReplace subs fuel)).map fun fs' => (true, fs')

/-- Lines 2024–2031 of `reduce`: the formulas `prepared` normalized in the
decimal mode, from the empty cache `decimal_normalized` and no records, then
`retain_shared_conversions` on them, and `prepared` again when it gives back
`false`, with `none` for a throw. -/
def decimalStage (A : ReAlg R σ) (Dg : Digits σ) (aff : E → Option (AffineForm E))
    (fuel : Nat) (prepared : List E) : Option (List E) :=
  (D.decimalPass O A Dg aff fuel (fun _ => none) [] prepared).bind fun p =>
    (K.retainShared O C D fuel p.2 p.1).map fun q => if q.1 then q.2 else prepared

end Retain

section RetainProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {K : KOps E} {O : NOps E R σ}
  {C : COps E} {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {aff : E → Option (AffineForm E)}

omit [DecidableEq σ] in
/-- With right records, the target of each pair has the value of its
source. -/
theorem retainPairs_sound (hK : K.Sound val) {shared : List E} {fuel : Nat} :
    ∀ {rws : List (E × E × Bool)} {subs : List (E × E)}, RewritesSound val rws →
      K.retainPairs O C shared fuel rws = some subs → ∀ p ∈ subs, val p.2 = val p.1
  | [], _, _, h => by
    simp only [retainPairs, Option.some.injEq] at h
    subst h
    intro p hp
    cases hp
  | (o, r, m) :: rws, _, hrws, h => by
    have hrest : RewritesSound val rws := by
      intro o' r' m' hmem
      exact hrws (List.mem_cons_of_mem _ hmem)
    simp only [retainPairs] at h
    split at h
    · exact retainPairs_sound hK hrest h
    · obtain ⟨seen, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨hbool, hro⟩ := hrws List.mem_cons_self
          dsimp only
          split
          · rw [hK.mkAnd_val, hro, and_self]
            exact hbool.symm
          · exact hro.symm
        · exact retainPairs_sound hK hrest hps p hp
      · exact retainPairs_sound hK hrest h

/-- With right records, `retain_shared_conversions` keeps the value of each
formula. -/
theorem retainShared_sound (hO : O.Sound A val) (hK : K.Sound val) {fuel : Nat}
    {rws : List (E × E × Bool)} {fs fs' : List E} {b : Bool} (hrws : RewritesSound val rws)
    (h : K.retainShared O C D fuel rws fs = some (b, fs')) : fs'.map val = fs.map val := by
  unfold retainShared at h
  split at h
  · cases h
    rfl
  · obtain ⟨shared, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      rfl
    · split at h
      · cases h
        rfl
      · obtain ⟨subs, hsubs, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
          rfl
        · obtain ⟨fs'', hfs, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact CacheSound.mapM_vals
            (NOps.safeReplace_sound hO (retainPairs_sound hK hrws hsubs) fuel) hfs

/-- The decimal stage keeps the value of each formula. -/
theorem decimalStage_val (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hK : K.Sound val) {fuel : Nat} {prepared decimals : List E}
    (h : K.decimalStage O C D A Dg aff fuel prepared = some decimals) :
    decimals.map val = prepared.map val := by
  unfold decimalStage at h
  obtain ⟨⟨outs, rws⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, fs'⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨houts, hrws⟩ :=
    DOps.decimalPass_sound hO hA hD haff CacheSound.empty RewritesSound.nil hp
  dsimp only
  split
  · exact (retainShared_sound hO hK hrws hq).trans houts
  · rfl

/-- The decimal stage is a phase that leaves `contextual` alone. -/
theorem decimalStage_sound (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hK : K.Sound val) {fuel : Nat} {prepared decimals : List E}
    (h : K.decimalStage O C D A Dg aff fuel prepared = some decimals) :
    Rewrites val prepared decimals false :=
  Rewrites.of_map (decimalStage_val hO hA hD haff hK h)

end RetainProofs

end KOps

end Z3SeqProofs.SeqRegular.Compiler
