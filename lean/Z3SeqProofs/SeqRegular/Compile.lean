import Z3SeqProofs.SeqRegular.Dispatch
import Z3SeqProofs.SeqRegular.Prepare

/-
`compile(e)` (`regular_compiler::compile`,
`src/ast/simplifiers/seq_regular_simplifier.cpp`) turns a formula into one
that `regular_compiler::is_root_regular` accepts: a formula built with
`and`, `or` and `not` from `true`, `false`, the literal bindings of
`regular_compiler::is_literal_binding`, and the memberships of string
constants in ground regexes. It gives back `e` when `is_root_regular`
accepts it. Else it normalizes `e` in the structural mode of
`regular_compiler::normalize`, throws when
`regular_compiler::has_nonregular_arithmetic` finds a comparison whose
linear form has a term other than `str.len` and `str.indexof`, translates
the normal form with `regular_compiler::translate`, and throws when
`is_root_regular` does not accept the translation.
`seq_regular_simplifier::reduce` calls `compile` on each formula of
`decimals` when one of the formulas has a dependency (the `labeled`
branch), and else once on their conjunction `mk_and(decimals)`, with `true`
for each other formula (the unlabeled branch). The calls share the cache
`normalized`, which starts empty with the `regular_compiler` that `reduce`
constructs for the call. This file covers these calls.

Only `regular_compiler::compile_definitions` sets up definitions (its
`definitions.emplace`), and `reduce` calls it only after these calls throw
(in their `catch` handler), so these calls run the structural mode without
definitions, which expands none (the flag `expand` of `normalize`): the
loop of `NOps.normalize` with the step `normalize_node`
(`NOps.normalizeNode`), which keeps the value of the formula
(`normalizeNode_step`, `normalize_sound`). `translate` reads the terms with
`Ops`, and builds with `Builders`, which `compile` takes from `normalize`,
`regular_compiler::membership` and `preimage`. These builders are sound in
the `Model` that the values of the terms give (`builders_sound`), so the
translation holds exactly when the normal form does
(`Ops.translate_correct`). The hypotheses of `compile_sound` hold together
on the terms of `Instance.lean` (`Instance.compile_ok`).

* `NOps.model` is the `Model` that the values `val` give: the truth of the
  formulas, the words of the strings (`NOps.word`) and the numbers of the
  integers.
* `NOps.builders` gives `translate` `regular_compiler::boolean` and
  `regular_compiler::neg`, `mk_in_re`, `nullable(derivative(r, u))` (in
  `regular_compiler::membership`) and `preimage` (`Dispatch.lean`). They
  are sound in `NOps.model` when `Ops` and `NOps` agree on the strings
  (`builders_sound`).
* `GOps` is what `compile`, `compile_definitions` and `reduce` ask of the
  terms besides `NOps` and `Ops`: `is_root_regular`,
  `has_nonregular_arithmetic`, `is_uninterp_const` (`Definitions.lean`) and
  `mk_and` (`src/ast/ast_util.cpp`). `GOps.Sound` says that `mk_and` holds
  exactly when its formulas all do.
* `GOps.compile` is `compile`. Its result holds exactly when its input does,
  and it keeps the cache right (`compile_sound`).
* `GOps.compileAll` is the calls of the `labeled` branch. Each result holds
  exactly when its input does, so they are a phase that leaves `contextual`
  alone (`compileAll_sound`), and `reduce` keeps the dependency of each
  formula (in its final `m_fmls.update`).
* `GOps.compileJoint` is the call of the unlabeled branch. Its results hold
  together exactly when its inputs do, but the first one stands for all of
  them, so the model counts it as a phase that sets `contextual`
  (`compileJoint_sound`). The C++ does not set it, but takes this call only
  when no formula has a dependency (`labeled` is false), so the dependency
  that `reduce` keeps for each formula (in its final `m_fmls.update`),
  `nullptr`, is also the join of all of them.

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`.
* `is_root_regular` and `has_nonregular_arithmetic` are the oracles
  `rootRegular` and `nonregular`, which need no theorem, as `compile_sound`
  holds whatever they answer. A throw of `has_nonregular_arithmetic`, in
  the depth check of `regular_compiler::affine`, makes `compile` fail, as
  does the answer `true`.
* `mk_and` is trusted (`GOps.Sound`).
* The C++ has no bound on the loop of `normalize` or on the replacement
  chains of `normalize_node`. The model counts both down in one `fuel`, and
  `none` stands for a `fuel` that is too small, and for a throw, which
  `reduce` catches (in the `catch` handler of these calls).
* The call of `compile` in `compile_definitions`, which expands definitions
  (`Definitions.lean`), the early return of the unlabeled branch when the
  conjunction comes back unchanged and the decimal stage changed nothing,
  and the rest of `reduce`.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## The model and the builders of `translate` -/

namespace NOps

section Defs

variable {E R σ Ω : Type} (N : NOps E R σ)

/-- The `Model` of `translate` that the values `val` give: the truth of the
formulas, the words of the strings and the numbers of the integers. -/
def model (val : E → Val σ Ω) : Model E σ where
  holds e := (val e).holds
  str := N.word val
  int e := (val e).num

/-- The builders and the oracles that `compile` gives `translate`:
`regular_compiler::boolean` and `regular_compiler::neg`; from
`regular_compiler::membership`, `u.re.mk_in_re`, `m.mk_bool_val` as `bv`
and `nullable(derivative(r, u))`, which takes the derivatives by the letters
of `u` in turn (`regular_compiler::derivative`) and asks whether the result
holds the empty word (`regular_compiler::nullable`); and
`regular_compiler::preimage`. -/
def builders [DecidableEq E] (A : ReAlg R σ) (P : PreAlg R σ) (Q : PreOps E)
    (aff : E → Option (AffineForm E)) (bv : Bool → E) : Builders E R σ where
  val := bv
  bool := N.bool
  neg := N.neg
  inRe := N.mkInRe
  accepts? r u := (u.foldlM P.dchar? r).bind P.nullable?
  pre := N.preimage A P Q aff

end Defs

section Proofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {N : NOps E R σ} {O : Ops E R σ}
  {A : ReAlg R σ} {P : PreAlg R σ} {Q : PreOps E} {aff : E → Option (AffineForm E)}
  {val : E → Val σ Ω} {bv : Bool → E}

/-- The builders of `compile` are sound in the model of the values, when
`Ops` and `NOps` agree on the strings and `bv` builds `true` and `false`. -/
theorem builders_sound (hN : N.Sound A val) (hA : A.Sound) (hP : P.Sound A)
    (hQ : Q.Sound N val) (haff : N.AffSound val aff) (hstr : ∀ e, O.isStr e = N.isStr e)
    (hbv : ∀ b, val (bv b) = .prop (b = true)) :
    (N.builders A P Q aff bv).Sound O A (N.model val) where
  val_holds b := by
    show (val (bv b)).holds ↔ b = true
    rw [hbv]
    exact Iff.rfl
  bool_and xs := by
    show (val (N.bool true xs)).holds ↔ ∀ x ∈ xs, (val x).holds
    rw [hN.bool_and]
    exact Iff.rfl
  bool_or xs := by
    show (val (N.bool false xs)).holds ↔ ∃ x ∈ xs, (val x).holds
    rw [hN.bool_or]
    exact Iff.rfl
  neg_holds x := by
    show (val (N.neg x)).holds ↔ ¬ (val x).holds
    rw [hN.neg_val]
    exact Iff.rfl
  inRe_holds := fun {s} r hs => by
    rw [hstr] at hs
    show (val (N.mkInRe s r)).holds ↔ A.L r (N.word val s)
    rw [hN.mkInRe_val r hs, word_of_str hs]
    exact Iff.rfl
  accepts_sound := fun {r u b} h => by
    have h' : (u.foldlM P.dchar? r).bind P.nullable? = some b := h
    obtain ⟨r', hr', hb⟩ := Option.bind_eq_some_iff.mp h'
    rw [hP.nullable_sound hb, hP.foldlM_dchar u r r' hr' [], List.append_nil]
  pre_str := fun {s r p r'} h hs => by
    have h' : N.preimage A P Q aff s r = some (some (p, r')) := h
    rw [hstr] at hs
    rw [hstr, preimage_sort hN hQ h']
    exact hs
  pre_sound := fun {s r p r'} h => by
    have h' : N.preimage A P Q aff s r = some (some (p, r')) := h
    exact preimage_pre_sound (M := N.model val) hN hA hP hQ haff (fun _ => rfl) h'

end Proofs

end NOps

/-! ## `regular_compiler::compile` -/

/-- What `compile`, `compile_definitions` and `reduce` ask of the terms besides `NOps` and
`Ops`. -/
structure GOps (E : Type) where
  /-- `regular_compiler::is_root_regular`. -/
  rootRegular : E → Bool
  /-- `regular_compiler::has_nonregular_arithmetic`, which is `true` also
  for a throw. -/
  nonregular : E → Bool
  /-- `mk_and` (`src/ast/ast_util.cpp`): `true` for no formula, the formula
  itself for one, and `m.mk_and` for more. -/
  mkAnd : List E → E
  /-- `is_uninterp_const`, which `compile_definitions` asks of the sides of
  its equations (in its loop over `equations`). -/
  isConst : E → Bool

/-- `mk_and` holds exactly when its formulas all do. Its value need not be
the one of a conjunction, as it gives back a single formula itself. -/
structure GOps.Sound {E σ Ω : Type} (G : GOps E) (val : E → Val σ Ω) : Prop where
  mkAnd_holds : ∀ xs, (val (G.mkAnd xs)).holds ↔ AllHold val xs

namespace GOps

section Defs

variable {E R σ : Type} [DecidableEq E] [DecidableEq σ] (G : GOps E) (N : NOps E R σ)
  (O : Ops E R σ) (A : ReAlg R σ) (B : Builders E R σ) (S : Sched E R)
  (aff : E → Option (AffineForm E))

/-- `compile(e)` (`regular_compiler::compile`) without definitions, from the
cache `normalized`: the result and the cache after it, and `none` for a
throw. `normalize` runs the step `regular_compiler::normalize_node`, and
`fuel` bounds both its loop and the replacement chains of `normalize_node`.
`translate` starts at the depth `0`, that is, with the `fuel` `257` (the
depth check of `regular_compiler::translate`), and builds with `B`, which
is `NOps.builders` in the C++. -/
def compile (fuel : Nat) (cache : E → Option E) (e : E) : Option (E × (E → Option E)) :=
  if G.rootRegular e then some (e, cache)
  else
    (N.normalize (NOps.plain (N.normalizeNode A aff fuel)) fuel cache () e).bind fun q =>
      if G.nonregular q.1 then none
      else
        (O.translate A B S 257 false q.1).bind fun t =>
          if G.rootRegular t then some (t, q.2.1) else none

/-- The calls of the `labeled` branch of `reduce`: `compile` on each formula
in turn, which share the cache `normalized`. -/
def compileAll (fuel : Nat) : (E → Option E) → List E → Option (List E)
  | _, [] => some []
  | cache, e :: es =>
    (G.compile N O A B S aff fuel cache e).bind fun p =>
      (compileAll fuel p.2 es).map fun rs => p.1 :: rs

/-- The call of the unlabeled branch of `reduce` on the formulas `x :: xs`:
`compile` on their conjunction `mk_and`, and `true` for each other formula.
`reduce` has a formula (it returns at once when `qhead() == qtail()`), and
the model gives `none` for none. -/
def compileJoint (fuel : Nat) (cache : E → Option E) : List E → Option (List E)
  | [] => none
  | x :: xs =>
    (G.compile N O A B S aff fuel cache (G.mkAnd (x :: xs))).map fun p =>
      p.1 :: List.replicate xs.length N.mkTrue

end Defs

section Proofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {G : GOps E} {N : NOps E R σ}
  {O : Ops E R σ} {A : ReAlg R σ} {B : Builders E R σ} {S : Sched E R}
  {aff : E → Option (AffineForm E)} {val : E → Val σ Ω}

/-- `compile` is sound: its result holds exactly when its input does, and it
keeps the cache right. -/
theorem compile_sound (hN : N.Sound A val) (hA : A.Sound) (haff : N.AffSound val aff)
    (hO : O.Sound A (N.model val)) (hV : O.BoolSound A (N.model val))
    (hB : B.Sound O A (N.model val)) {fuel : Nat} {cache : E → Option E} {e : E}
    {r : E × (E → Option E)} (hc : CacheSound val cache)
    (h : G.compile N O A B S aff fuel cache e = some r) :
    ((val r.1).holds ↔ (val e).holds) ∧ CacheSound val r.2 := by
  unfold compile at h
  split at h
  · cases h
    exact ⟨Iff.rfl, hc⟩
  · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, hc', -⟩ := NOps.normalize_sound (Inv := fun _ => True)
      (NOps.plain_sound (NOps.normalizeNode_step hN hA haff fuel)) (fun _ _ => trivial) hc
      trivial hq
    split at h
    · cases h
    · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        refine ⟨?_, hc'⟩
        rw [← hv]
        exact Ops.translate_correct hO hV hA hB 257 false ht
      · cases h

/-- Each result of the calls of the `labeled` branch holds exactly when its
input does. -/
theorem compileAll_holds (hN : N.Sound A val) (hA : A.Sound) (haff : N.AffSound val aff)
    (hO : O.Sound A (N.model val)) (hV : O.BoolSound A (N.model val))
    (hB : B.Sound O A (N.model val)) {fuel : Nat} :
    ∀ {cache : E → Option E} {ins outs : List E}, CacheSound val cache →
      G.compileAll N O A B S aff fuel cache ins = some outs →
      outs.map (fun x => (val x).holds) = ins.map (fun x => (val x).holds)
  | _, [], outs, _, h => by
    simp only [compileAll, Option.some.injEq] at h
    subst h
    rfl
  | _, e :: es, outs, hc, h => by
    simp only [compileAll] at h
    obtain ⟨⟨r, c⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hr, hc'⟩ := compile_sound hN hA haff hO hV hB hc hp
    simp only [List.map_cons, compileAll_holds hN hA haff hO hV hB hc' hrs, hr]

/-- The calls of the `labeled` branch are a phase that leaves `contextual`
alone. -/
theorem compileAll_sound (hN : N.Sound A val) (hA : A.Sound) (haff : N.AffSound val aff)
    (hO : O.Sound A (N.model val)) (hV : O.BoolSound A (N.model val))
    (hB : B.Sound O A (N.model val)) {fuel : Nat} {cache : E → Option E} {ins outs : List E}
    (hc : CacheSound val cache) (h : G.compileAll N O A B S aff fuel cache ins = some outs) :
    Rewrites val ins outs false :=
  Rewrites.of_holds (compileAll_holds hN hA haff hO hV hB hc h)

omit [DecidableEq E] in
/-- A formula followed by `true`s holds exactly when the formula does. -/
theorem allHold_trues (hN : N.Sound A val) {y : E} {n : Nat} :
    AllHold val (y :: List.replicate n N.mkTrue) ↔ (val y).holds := by
  refine ⟨fun h => h y List.mem_cons_self, fun hy z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hy
  · rw [List.eq_of_mem_replicate hz, hN.mkTrue_val]
    trivial

/-- The call of the unlabeled branch is a phase whose results hold exactly
when its inputs do. -/
theorem compileJoint_sound (hG : G.Sound val) (hN : N.Sound A val) (hA : A.Sound)
    (haff : N.AffSound val aff) (hO : O.Sound A (N.model val))
    (hV : O.BoolSound A (N.model val)) (hB : B.Sound O A (N.model val)) {fuel : Nat}
    {cache : E → Option E} {ins outs : List E} (hc : CacheSound val cache)
    (h : G.compileJoint N O A B S aff fuel cache ins = some outs) :
    Rewrites val ins outs true := by
  cases ins with
  | nil => cases h
  | cons x xs =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hr, -⟩ := compile_sound hN hA haff hO hV hB hc hp
    refine ⟨?_, ?_, fun h => nomatch h⟩
    · rw [allHold_trues hN, hr, hG.mkAnd_holds]
    · simp only [List.length_cons, List.length_replicate]

end Proofs

end GOps

end Z3SeqProofs.SeqRegular.Compiler
