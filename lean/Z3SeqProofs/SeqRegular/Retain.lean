import Z3SeqProofs.SeqRegular.Prepare

/-
`seq_regular_simplifier::reduce`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) normalizes each formula
of `prepared`, the outputs of `regular_compiler::prepare_conversions`, in
the decimal mode of `regular_compiler::normalize`
(`normalization_kind::decimal`). This mode lowers each node with
`regular_compiler::lower_decimal` (`LowerDecimal.lean`), which pushes a
record `{original, replacement, magnitude}` to `decimal_rewrites` for each
comparison that it changes. The cache `decimal_normalized` and the records
start empty: they belong to the `regular_compiler` that `reduce` constructs
for the call, only the loop of `reduce` over `prepared` runs the decimal
mode, and only that mode of `normalize` calls `lower_decimal`.
`regular_compiler::retain_shared_conversions` then puts back some of the
comparisons in the new formulas `decimals`, and when it gives back `false`,
`reduce` goes back to `prepared`. This file covers this code, the decimal
stage of `reduce`.

`retain_shared_conversions` gives back `true` at once when there are no
records. Else it walks through the subterms of the formulas, and collects
the terms `str.to_int s` among them in `shared`. It gives back `true` when
there are none, and `false` when no record is a magnitude bound. Else, for
each record whose replacement is not `true` or `false`, it walks through the
subterms of the comparison of the record, and when one of them is in
`shared`, that is, when the formulas still have a term `str.to_int s` of the
comparison, it pairs the replacement with the comparison, conjoined with the
replacement when the record is a magnitude bound (its loop over
`decimal_rewrites`). The comparison keeps the arithmetic of `str.to_int s`,
which the formulas still have, and the conjunction also keeps the membership
of a magnitude bound, a new regex lemma, whereas the membership of the other
records only says whether `s` is a number, which a digit-language axiom
already does (the comment in that loop). Last, when there are pairs,
`expr_safe_replace` replaces their sources by their targets in each formula.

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

* `DOps.decimalPass` is the loop of `reduce` over `prepared`. It keeps the
  value of each formula and the records right (`decimalPass_sound`).
* `NOps.walk` is the two walks of `retain_shared_conversions` over `todo`,
  and `NOps.shared` is `shared` after the first one.
* `KOps` is what `retain_shared_conversions` asks of the terms besides
  `NOps`, `DOps` and `COps`: `m.mk_and`, which builds the conjunction as it
  is, unlike `br.mk_and` (`NOps.bool`). `KOps.Sound` says that it has the
  value of a conjunction.
* `KOps.retainPairs` is the loop of `retain_shared_conversions` over
  `decimal_rewrites`. The targets of its pairs have the values of their
  sources (`retainPairs_sound`).
* `KOps.retainShared` is `retain_shared_conversions`, which keeps the value
  of each formula (`retainShared_sound`).
* `KOps.decimalStage` is the loop over `prepared` and the call of
  `retain_shared_conversions` after it, with the fallback to `prepared`,
  which keep the value of each formula (`decimalStage_val`), and so are a
  phase (`decimalStage_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`.
* The sets `shared` and `seen` have the addresses of the terms as keys,
  which are the same exactly for equal terms, as the terms are hash-consed.
  The model keeps them as lists.
* The loops have no bound in the C++. The model counts their rounds down in
  `fuel`, and `none` stands for a `fuel` that is too small, and for a throw.
  `reduce` catches the throws of the decimal stage and keeps its formulas
  (the `catch` handler of its first `try` block, which returns).
* Quantifiers, as in `SafeReplace.lean`.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## The decimal pass (the loop of `reduce` over `prepared`) -/

namespace DOps

section Pass

variable {E R σ : Type} [DecidableEq E] (D : DOps E R σ) (O : NOps E R σ) (A : ReAlg R σ)
  (Dg : Digits σ)

/-- The loop of `reduce` over `prepared` from the cache `decimal_normalized`
and the records `decimal_rewrites`: each formula normalized in the decimal
mode, and the records after the loop. -/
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

/-! ## The walks of `retain_shared_conversions` -/

namespace NOps

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- The walks of `regular_compiler::retain_shared_conversions` on the stack
`todo`, top first, with the terms seen so far in `seen`: a popped term that
is not in `seen` is put in it, and the arguments of an application are
pushed in their order, so that the last one is on top. The answer is `seen`
once the stack is empty. -/
def walk : Nat → List E → List E → Option (List E)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, e :: todo, seen =>
    if e ∈ seen then walk fuel todo seen
    else walk fuel (((O.args e).getD []).reverse ++ todo) (e :: seen)

/-- `shared` after the first walk: the terms `str.to_int s`
(`u.str.is_stoi`) that the walk from the formulas `fs`, whose last one is on
top (`todo.append`), meets. -/
def shared (D : DOps E R σ) (fuel : Nat) (fs : List E) : Option (List E) :=
  (O.walk fuel fs.reverse []).map fun seen => seen.filter fun e => (D.stoi? e).isSome

end NOps

/-! ## `regular_compiler::retain_shared_conversions` -/

/-- What `retain_shared_conversions` asks of the terms besides `NOps`, `DOps`
and `COps`. -/
structure KOps (E : Type) where
  /-- `m.mk_and(a, b)` (in `retain_shared_conversions`), which builds the
  conjunction as it is, unlike `br.mk_and` (`NOps.bool`). -/
  mkAnd : E → E → E

/-- The conjunctions of `K` have the values of conjunctions. -/
structure KOps.Sound {E σ Ω : Type} (K : KOps E) (val : E → Val σ Ω) : Prop where
  mkAnd_val : ∀ a b, val (K.mkAnd a b) = .prop ((val a).holds ∧ (val b).holds)

namespace KOps

section Retain

variable {E R σ : Type} [DecidableEq E] (K : KOps E) (O : NOps E R σ) (C : COps E)
  (D : DOps E R σ)

/-- The pairs of `sub` after the loop of `retain_shared_conversions` over
the records `rws` of `decimal_rewrites`, as triples `(o, r, m)`, with the
terms `shared` of the first walk. A record whose replacement `r` is `true`
or `false` is skipped. Else, when the walk from its comparison `o` meets a
term in `shared` (`uses_shared`), the record pairs `r` with `o`, conjoined
with `r` when the record is a magnitude bound (`rewrite.magnitude`). -/
def retainPairs (shared : List E) (fuel : Nat) : List (E × E × Bool) → Option (List (E × E))
  | [] => some []
  | (o, r, m) :: rws =>
    if (C.bool? r).isSome then retainPairs shared fuel rws
    else
      (O.walk fuel [o] []).bind fun seen =>
        if seen.any (fun e => decide (e ∈ shared)) then
          (retainPairs shared fuel rws).map fun ps => (r, if m then K.mkAnd o r else o) :: ps
        else retainPairs shared fuel rws

/-- `retain_shared_conversions(formulas)`
(`regular_compiler::retain_shared_conversions`) on the formulas `fs`, with
the records `rws` of `decimal_rewrites`: what it gives back and the formulas
after it, with `none` for a throw. It leaves the formulas alone and gives
back `true` when there are no records, no terms in `shared` or no pairs, and
`false` when no record is a magnitude bound. Else it replaces the sources of
the pairs by their targets in each formula. -/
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

/-- The decimal stage of `seq_regular_simplifier::reduce`: the formulas
`prepared` normalized in the decimal mode, from the empty cache
`decimal_normalized` and no records, then `retain_shared_conversions` on
them, and `prepared` again when it gives back `false`, with `none` for a
throw. -/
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
