import Z3SeqProofs.SeqRegular.Compile

/-
`compile_definitions(e, count)` (`regular_compiler::compile_definitions`,
`src/ast/simplifiers/seq_regular_simplifier.cpp`) is what
`seq_regular_simplifier::reduce` tries when `compile` throws `unsupported`
(the `failure::unsupported` case of the `catch` handler of its calls of
`compile`), on the conjunction `mk_and(decimals)` of the formulas. It walks
down the conjunctions of `e` and collects the equations that it meets (its
walk over `todo`). From each of them in turn, `x = y`, it takes the
definition `x ↦ y` when `x` is a constant of sort string, other than `y`,
that has no definition yet, and `y` is an application with arguments, or,
when one of the equations has a `str.replace_all` on a side, a string
literal or a constant, and else `y ↦ x` when that holds the other way (its
loop over `equations`). It throws when it takes no definition, and else
clears the cache `normalized` and compiles `e`, whose
`regular_compiler::normalize` now expands the definitions (its flag
`expand`): a definition formula becomes `true`, a defined constant becomes
the answer for its definition, and a cycle through the definitions throws
(the check of `active` in its `push`). Its answer is the conjunction
`boolean(true, …)` of the definition formulas and the compiled formula,
which keeps the definitions for the solver and for the models (its `return`
and the comment above it). `reduce` puts it first, `true` for each other
formula, and sets `contextual`. The members `regular_compiler::definitions`
and `regular_compiler::definition_formulas` are empty before, as `reduce`
calls `compile_definitions` at most once on the `regular_compiler` that it
constructs for the call.

The definition formulas are conjuncts of `e`, so they hold when `e` does.
When they hold, the expansion keeps the value of each term, so `compile`
keeps the truth of `e`, and the answer holds exactly when `e` does. When one
of them does not, neither the answer nor `e` holds. The hypotheses of
`compileDefinitions_sound` hold together on the terms of `Instance.lean`
(`Instance.compileDefinitions_ok`).

* `DefsHold` says that the definitions hold: each defined constant has the
  value of its definition, and each definition formula is true.
* `NOps.expandLoop` and `NOps.normalizeExpand` are the loop of `normalize`
  and `normalize` in the structural mode with definitions. When the
  definitions hold, they keep the cache right and the value of the term
  (`normalizeExpand_sound`).
* `GOps.compileExpand` is `compile` when `normalize` expands definitions,
  that is, `GOps.compile` with `normalizeExpand`. When the definitions hold,
  its answer holds exactly when its input does (`compileExpand_sound`).
* `NOps.collectEqs` is the walk of `compile_definitions` over `todo`. The
  equations that it collects hold when `e` does (`collectEqs_conj`).
* `GOps.chooseDefs` is the choice, the loop of `compile_definitions` over
  `equations`. Each definition comes from a definition formula, an equation
  between the constant and its definition (`chooseDefs_ok`), so the
  definitions hold when their formulas do (`DefsOk.hold`).
* `GOps.compileDefinitions` is `compile_definitions`, whose answer holds
  exactly when its input does (`compileDefinitions_sound`).
* `GOps.recover` is the call of `compile_definitions` in `reduce`, a phase
  that sets `contextual` (`recover_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`, and the count of the
  definitions (`count`, which `reduce` adds to `m_definitions`).
* `is_uninterp_const` is the oracle `GOps.isConst`, which needs no theorem:
  the definition formulas hold when `e` does, whatever it answers.
* The C++ has no bound on the walk, on the loop of `normalize` or on the
  replacement chains of `normalize_node`. The model counts them down in one
  `fuel`, and `none` stands for a `fuel` that is too small, and for a throw,
  which `reduce` catches (the `catch (failure reason)` after the call).
* The rest of `reduce`, among it the kind of the throw of `compile` (the
  test of `why` that guards the call of `compile_definitions`).
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Definitions -/

/-- The definitions `defs` (`definitions`, from a constant to its
definition) and the definition formulas `dfs` (`definition_formulas`) hold
in `val`: each defined constant has the value of its definition, and each
definition formula is true. -/
structure DefsHold {E σ Ω : Type} (val : E → Val σ Ω) (defs : E → Option E) (dfs : E → Bool) :
    Prop where
  defs_val : ∀ {x d}, defs x = some d → val d = val x
  dfs_val : ∀ {f}, dfs f = true → val f = .prop True

/-- An answer with the value of its term keeps the cache right. -/
theorem CacheSound.set {E σ Ω : Type} [DecidableEq E] {val : E → Val σ Ω}
    {cache : E → Option E} {t r : E} (hc : CacheSound val cache) (h : val r = val t) :
    CacheSound val fun x => if x = t then some r else cache x := by
  intro x r' hx
  dsimp only at hx
  split at hx
  · rename_i hxt
    subst hxt
    cases hx
    exact h
  · exact hc hx

/-! ## `regular_compiler::normalize` with definitions -/

namespace NOps

section Defs

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- The loop of `regular_compiler::normalize` in the structural mode with
the definitions `defs` and the definition formulas `dfs`, which it expands
(its flag `expand`). It runs as `normLoop` with the step `step` (the call of
`normalize_node`), and besides: a definition formula gets `true` and is
popped (the lookup in `definition_formulas`), a defined constant gets the
answer for its definition, which it pushes first when it is not in the cache
yet (the lookup in `definitions`), and the push of a term that is on `todo`
already, which only a cycle through the definitions makes, throws (the
check of `active` in `push`). -/
def expandLoop (step : E → List E → Option E) (defs : E → Option E) (dfs : E → Bool) :
    Nat → List E → (E → Option E) → Option (E → Option E)
  | _, [], cache => some cache
  | 0, _ :: _, _ => none
  | fuel + 1, cur :: rest, cache =>
    match cache cur with
    | some _ => expandLoop step defs dfs fuel rest cache
    | none =>
      if dfs cur then
        expandLoop step defs dfs fuel rest fun x => if x = cur then some O.mkTrue else cache x
      else
        match defs cur with
        | some d =>
          match cache d with
          | some r =>
            expandLoop step defs dfs fuel rest fun x => if x = cur then some r else cache x
          | none =>
            if d ∈ cur :: rest then none
            else expandLoop step defs dfs fuel (d :: cur :: rest) cache
        | none =>
          match O.args cur with
          | none => none
          | some ts =>
            match ts.find? fun t => (cache t).isNone with
            | some t =>
              if t ∈ cur :: rest then none
              else expandLoop step defs dfs fuel (t :: cur :: rest) cache
            | none =>
              (ts.mapM cache).bind fun xs =>
                (step cur xs).bind fun r =>
                  expandLoop step defs dfs fuel rest fun x => if x = cur then some r else cache x

/-- `normalize(e)` (`regular_compiler::normalize`) in the structural mode
with definitions: the answer `cache[e]` that it returns and the cache after
the loop. -/
def normalizeExpand (step : E → List E → Option E) (defs : E → Option E) (dfs : E → Bool)
    (fuel : Nat) (cache : E → Option E) (e : E) : Option (E × (E → Option E)) :=
  (O.expandLoop step defs dfs fuel [e] cache).bind fun c => (c e).map fun r => (r, c)

/-- `u.str.is_replace_all` -/
def isReplaceAll (x : E) : Bool :=
  match O.view x with
  | .replaceAll _ _ _ => true
  | _ => false

/-- The walk of `regular_compiler::compile_definitions` on `todo`, top
first, with the terms `seen`, the equations `eqs` that it has collected, in
order, and whether one of them has a `str.replace_all` on a side (`rep`). It
pops a term and skips it when it has seen it. Else it pushes the conjuncts
of a conjunction, the last one on top, and collects an equation (in
`equations`). The answer is the equations and `rep`. -/
def collectEqs : Nat → List E → List E → List E → Bool → Option (List E × Bool)
  | _, [], _, eqs, rep => some (eqs, rep)
  | 0, _ :: _, _, _, _ => none
  | fuel + 1, cur :: todo, seen, eqs, rep =>
    if cur ∈ seen then collectEqs fuel todo seen eqs rep
    else
      match O.view cur with
      | .and =>
        match O.args cur with
        | some ts => collectEqs fuel (ts.reverse ++ todo) (cur :: seen) eqs rep
        | none => collectEqs fuel todo (cur :: seen) eqs rep
      | .eq x y =>
        collectEqs fuel todo (cur :: seen) (eqs ++ [cur])
          (rep || O.isReplaceAll x || O.isReplaceAll y)
      | _ => collectEqs fuel todo (cur :: seen) eqs rep

end Defs

section Proofs

variable {E R σ Ω : Type} [DecidableEq E] {O : NOps E R σ} {val : E → Val σ Ω}
  {step : E → List E → Option E} {defs : E → Option E} {dfs : E → Bool}

/-- When the definitions hold, the loop with a right step keeps the cache
right. -/
theorem expandLoop_sound (hstep : O.StepSound val step) (hD : DefsHold val defs dfs)
    (htrue : val O.mkTrue = .prop True) :
    ∀ {fuel : Nat} {todo : List E} {cache c : E → Option E}, CacheSound val cache →
      O.expandLoop step defs dfs fuel todo cache = some c → CacheSound val c
  | _, [], _, _, hc, h => by
    simp only [expandLoop, Option.some.injEq] at h
    subst h
    exact hc
  | 0, _ :: _, _, _, _, h => by simp [expandLoop] at h
  | fuel + 1, cur :: rest, cache, c, hc, h => by
    simp only [expandLoop] at h
    split at h
    · exact expandLoop_sound hstep hD htrue hc h
    · split at h
      · rename_i hf
        exact expandLoop_sound hstep hD htrue (hc.set (htrue.trans (hD.dfs_val hf).symm)) h
      · split at h
        · rename_i d hd
          split at h
          · rename_i r hr
            exact expandLoop_sound hstep hD htrue (hc.set ((hc hr).trans (hD.defs_val hd))) h
          · split at h
            · cases h
            · exact expandLoop_sound hstep hD htrue hc h
        · split at h
          · cases h
          · rename_i ts hts
            split at h
            · split at h
              · cases h
              · exact expandLoop_sound hstep hD htrue hc h
            · obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
              exact expandLoop_sound hstep hD htrue (CacheSound.insert hstep hc hts hxs hr) h

/-- When the definitions hold, `normalize` with a right step keeps the value
of the term and the cache right. -/
theorem normalizeExpand_sound (hstep : O.StepSound val step) (hD : DefsHold val defs dfs)
    (htrue : val O.mkTrue = .prop True) {fuel : Nat} {cache : E → Option E} {e : E}
    {q : E × (E → Option E)} (hc : CacheSound val cache)
    (h : O.normalizeExpand step defs dfs fuel cache e = some q) :
    val q.1 = val e ∧ CacheSound val q.2 := by
  unfold normalizeExpand at h
  obtain ⟨c, hc', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs : CacheSound val c := expandLoop_sound hstep hD htrue hc hc'
  exact ⟨hs hr, hs⟩

/-- The equations that the walk collects hold when `P` does, when the terms
on `todo` and the equations collected before do. -/
theorem collectEqs_conj [DecidableEq σ] {A : ReAlg R σ} (hO : O.Sound A val) {P : Prop} :
    ∀ {fuel : Nat} {todo seen eqs : List E} {rep : Bool} {p : List E × Bool},
      (∀ t ∈ todo, P → (val t).holds) → (∀ t ∈ eqs, P → (val t).holds) →
      O.collectEqs fuel todo seen eqs rep = some p → ∀ t ∈ p.1, P → (val t).holds
  | _, [], _, _, _, _, _, heqs, h => by
    simp only [collectEqs, Option.some.injEq] at h
    subst h
    exact heqs
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [collectEqs] at h
  | fuel + 1, cur :: todo, seen, eqs, rep, p, htodo, heqs, h => by
    have hcur : P → (val cur).holds := htodo cur List.mem_cons_self
    have hrest : ∀ t ∈ todo, P → (val t).holds :=
      fun t ht => htodo t (List.mem_cons_of_mem cur ht)
    simp only [collectEqs] at h
    split at h
    · exact collectEqs_conj hO hrest heqs h
    · split at h
      · rename_i hv
        split at h
        · rename_i ts hts
          refine collectEqs_conj hO (fun t ht hP => ?_) heqs h
          rcases List.mem_append.mp ht with ht | ht
          · have hc := hcur hP
            rw [hO.and_val hv hts] at hc
            exact hc t (List.mem_reverse.mp ht)
          · exact hrest t ht hP
        · exact collectEqs_conj hO hrest heqs h
      · refine collectEqs_conj hO hrest (fun t ht => ?_) h
        rcases List.mem_append.mp ht with ht | ht
        · exact heqs t ht
        · rw [List.mem_singleton.mp ht]
          exact hcur
      · exact collectEqs_conj hO hrest heqs h

end Proofs

end NOps

/-! ## The choice of the definitions (the loop over `equations`) -/

/-- What the choice keeps: the definition formulas `ret` hold when `P` does
and are equations, and each definition comes from one of them, an equation
between the constant and its definition. -/
structure DefsOk {E R σ Ω : Type} (N : NOps E R σ) (val : E → Val σ Ω) (P : Prop)
    (defs : E → Option E) (ret : List E) : Prop where
  conj : ∀ f ∈ ret, P → (val f).holds
  eqn : ∀ f ∈ ret, ∃ x y, N.view f = .eq x y
  defs_eq : ∀ {z d}, defs z = some d → ∃ f ∈ ret, N.view f = .eq z d ∨ N.view f = .eq d z

namespace DefsOk

variable {E R σ Ω : Type} {N : NOps E R σ} {val : E → Val σ Ω} {P : Prop}

/-- No definition yet. -/
theorem empty : DefsOk N val P (fun _ => none) [] where
  conj _ h := nomatch h
  eqn _ h := nomatch h
  defs_eq h := by cases h

variable [DecidableEq E]

/-- The definition `x ↦ y` from the formula `f`. -/
theorem push {defs : E → Option E} {ret : List E} {f x y : E} (hok : DefsOk N val P defs ret)
    (hf : P → (val f).holds) (hv : N.view f = .eq x y ∨ N.view f = .eq y x) :
    DefsOk N val P (fun z => if z = x then some y else defs z) (ret ++ [f]) where
  conj g hg := (List.mem_append.mp hg).elim (hok.conj g) fun hg => by
    rw [List.mem_singleton.mp hg]
    exact hf
  eqn g hg := (List.mem_append.mp hg).elim (hok.eqn g) fun hg => by
    rw [List.mem_singleton.mp hg]
    exact hv.elim (fun h => ⟨x, y, h⟩) fun h => ⟨y, x, h⟩
  defs_eq := fun {z d} hz => by
    split at hz
    · rename_i hzx
      subst hzx
      cases hz
      exact ⟨f, List.mem_append_right _ List.mem_cons_self, hv⟩
    · obtain ⟨g, hg, hgv⟩ := hok.defs_eq hz
      exact ⟨g, List.mem_append_left _ hg, hgv⟩

/-- When the definition formulas hold, so do the definitions. -/
theorem hold [DecidableEq σ] {A : ReAlg R σ} {defs : E → Option E} {ret : List E}
    (hN : N.Sound A val) (hok : DefsOk N val P defs ret) (hall : AllHold val ret) :
    DefsHold val defs fun f => decide (f ∈ ret) where
  defs_val := fun {z d} hz => by
    obtain ⟨f, hf, hv⟩ := hok.defs_eq hz
    have hfh := hall f hf
    rcases hv with hv | hv
    · rw [hN.eq_val hv] at hfh
      exact Eq.symm hfh
    · rw [hN.eq_val hv] at hfh
      exact hfh
  dfs_val := fun {f} hf => by
    have hf' : f ∈ ret := of_decide_eq_true hf
    obtain ⟨x, y, hv⟩ := hok.eqn f hf'
    have hfh := hall f hf'
    rw [hN.eq_val hv] at hfh ⊢
    have hxy : val x = val y := hfh
    rw [eq_true hxy]

end DefsOk

/-! ## `regular_compiler::compile_definitions` -/

namespace GOps

section Defs

variable {E R σ : Type} [DecidableEq E] [DecidableEq σ] (G : GOps E) (N : NOps E R σ)
  (O : Ops E R σ) (A : ReAlg R σ) (B : Builders E R σ) (S : Sched E R)
  (aff : E → Option (AffineForm E))

/-- `compile(e)` (`regular_compiler::compile`) when `normalize` expands the
definitions `defs` and the definition formulas `dfs`: `compile` with
`normalizeExpand`, from the cache `cache`. It gives the result alone, as
nothing reads the cache after the call of `compile` in
`compile_definitions`. -/
def compileExpand (defs : E → Option E) (dfs : E → Bool) (fuel : Nat) (cache : E → Option E)
    (e : E) : Option E :=
  if G.rootRegular e then some e
  else
    (N.normalizeExpand (N.normalizeNode A aff fuel) defs dfs fuel cache e).bind fun q =>
      if G.nonregular q.1 then none
      else
        (O.translate A B S 257 false q.1).bind fun t =>
          if G.rootRegular t then some t else none

omit [DecidableEq σ] in
/-- Whether `compile_definitions` takes the definition `x ↦ y` (the test in
its loop over `equations`): `x` is a constant of sort string, other than
`y`, that has no definition yet, and `y` is an application with arguments,
or, when `rep`, a string literal or a constant. -/
def canDefine (rep : Bool) (defs : E → Option E) (x y : E) : Bool :=
  decide (x ≠ y) && G.isConst x && N.isStr x &&
    (match N.args y with
      | some (_ :: _) => true
      | some [] => rep && ((N.lit? y).isSome || G.isConst y)
      | none => false) &&
    (defs x).isNone

omit [DecidableEq σ] in
/-- The loop of `compile_definitions` over the equations `eqs`, in order,
with the definitions `defs` and the definition formulas `ret` (`retained`)
taken before: `x ↦ y` from `x = y`, or else `y ↦ x`. A term that is not an
equation, which the walk does not collect, gives `none` (the `VERIFY` of
`m.is_eq`). -/
def chooseDefs (rep : Bool) :
    List E → (E → Option E) → List E → Option ((E → Option E) × List E)
  | [], defs, ret => some (defs, ret)
  | cur :: eqs, defs, ret =>
    match N.view cur with
    | .eq x y =>
      if G.canDefine N rep defs x y then
        chooseDefs rep eqs (fun z => if z = x then some y else defs z) (ret ++ [cur])
      else if G.canDefine N rep defs y x then
        chooseDefs rep eqs (fun z => if z = y then some x else defs z) (ret ++ [cur])
      else chooseDefs rep eqs defs ret
    | _ => none

/-- `compile_definitions(e, count)` (`regular_compiler::compile_definitions`):
the walk from `e`, the choice from no definition, a throw when it takes none
(`retained.empty()`), and else `compile(e)` with the definitions, from the
empty cache (`normalized.clear()`), and the conjunction of the definition
formulas and its answer (`boolean(true, retained)`). -/
def compileDefinitions (fuel : Nat) (e : E) : Option E :=
  (N.collectEqs fuel [e] [] [] false).bind fun p =>
    (G.chooseDefs N p.2 p.1 (fun _ => none) []).bind fun q =>
      if q.2.isEmpty then none
      else
        (G.compileExpand N O A B S aff q.1 (fun f => decide (f ∈ q.2)) fuel (fun _ => none)
          e).map fun r => N.bool true (q.2 ++ [r])

/-- The call that `reduce` makes on the formulas `x :: xs` when `compile`
throws `unsupported`: `compile_definitions` on their conjunction `mk_and`,
and `true` for each other formula. `reduce` has a formula (it returns at
once when `qhead() == qtail()`), and the model gives `none` for none. -/
def recover (fuel : Nat) : List E → Option (List E)
  | [] => none
  | x :: xs =>
    (G.compileDefinitions N O A B S aff fuel (G.mkAnd (x :: xs))).map fun r =>
      r :: List.replicate xs.length N.mkTrue

end Defs

section Proofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {G : GOps E} {N : NOps E R σ}
  {O : Ops E R σ} {A : ReAlg R σ} {B : Builders E R σ} {S : Sched E R}
  {aff : E → Option (AffineForm E)} {val : E → Val σ Ω}

/-- When the definitions hold, the answer of `compile` holds exactly when its
input does. -/
theorem compileExpand_sound (hN : N.Sound A val) (hA : A.Sound) (haff : N.AffSound val aff)
    (hO : O.Sound A (N.model val)) (hV : O.BoolSound A (N.model val))
    (hB : B.Sound O A (N.model val)) {defs : E → Option E} {dfs : E → Bool}
    (hD : DefsHold val defs dfs) {fuel : Nat} {cache : E → Option E} {e r : E}
    (hc : CacheSound val cache)
    (h : G.compileExpand N O A B S aff defs dfs fuel cache e = some r) :
    (val r).holds ↔ (val e).holds := by
  unfold compileExpand at h
  split at h
  · cases h
    exact Iff.rfl
  · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, -⟩ := NOps.normalizeExpand_sound (NOps.normalizeNode_step hN hA haff fuel) hD
      hN.mkTrue_val hc hq
    split at h
    · cases h
    · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        rw [← hv]
        exact Ops.translate_correct hO hV hA hB 257 false ht
      · cases h

omit [DecidableEq σ] in
/-- The choice keeps `DefsOk`, when the equations hold when `P` does. -/
theorem chooseDefs_ok {P : Prop} {rep : Bool} :
    ∀ {eqs ret : List E} {defs : E → Option E} {q : (E → Option E) × List E},
      (∀ f ∈ eqs, P → (val f).holds) → DefsOk N val P defs ret →
      G.chooseDefs N rep eqs defs ret = some q → DefsOk N val P q.1 q.2
  | [], _, _, _, _, hok, h => by
    simp only [chooseDefs, Option.some.injEq] at h
    subst h
    exact hok
  | cur :: eqs, ret, defs, q, heqs, hok, h => by
    have hcur := heqs cur List.mem_cons_self
    have hrest : ∀ f ∈ eqs, P → (val f).holds :=
      fun f hf => heqs f (List.mem_cons_of_mem cur hf)
    simp only [chooseDefs] at h
    split at h
    · rename_i x y hv
      split at h
      · exact chooseDefs_ok hrest (hok.push hcur (Or.inl hv)) h
      · split at h
        · exact chooseDefs_ok hrest (hok.push hcur (Or.inr hv)) h
        · exact chooseDefs_ok hrest hok h
    · cases h

/-- `compile_definitions` is sound: its answer holds exactly when its input
does. -/
theorem compileDefinitions_sound (hN : N.Sound A val) (hA : A.Sound)
    (haff : N.AffSound val aff) (hO : O.Sound A (N.model val))
    (hV : O.BoolSound A (N.model val)) (hB : B.Sound O A (N.model val)) {fuel : Nat}
    {e r : E} (h : G.compileDefinitions N O A B S aff fuel e = some r) :
    (val r).holds ↔ (val e).holds := by
  unfold compileDefinitions at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    have heqs := NOps.collectEqs_conj hN (P := (val e).holds)
      (fun t ht hP => by rw [List.mem_singleton.mp ht]; exact hP) (fun _ h => by cases h) hp
    have hok := chooseDefs_ok heqs DefsOk.empty hq
    rw [hN.bool_and]
    show (∀ x ∈ q.2 ++ [r'], (val x).holds) ↔ (val e).holds
    by_cases hall : AllHold val q.2
    · have hr := compileExpand_sound hN hA haff hO hV hB (hok.hold hN hall) CacheSound.empty hr'
      refine ⟨fun hx => hr.mp (hx r' (List.mem_append_right _ List.mem_cons_self)),
        fun he x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hall x hx
      · rw [List.mem_singleton.mp hx]
        exact hr.mpr he
    · exact ⟨fun hx => (hall fun x h => hx x (List.mem_append_left _ h)).elim,
        fun he => (hall fun x h => hok.conj x h he).elim⟩

/-- The call of `compile_definitions` in `reduce` is a phase whose results
hold exactly when its inputs do. -/
theorem recover_sound (hG : G.Sound val) (hN : N.Sound A val) (hA : A.Sound)
    (haff : N.AffSound val aff) (hO : O.Sound A (N.model val))
    (hV : O.BoolSound A (N.model val)) (hB : B.Sound O A (N.model val)) {fuel : Nat}
    {ins outs : List E} (h : G.recover N O A B S aff fuel ins = some outs) :
    Rewrites val ins outs true := by
  cases ins with
  | nil => cases h
  | cons x xs =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hr' := compileDefinitions_sound hN hA haff hO hV hB hr
    refine ⟨?_, ?_, fun h => nomatch h⟩
    · rw [allHold_trues hN, hr', hG.mkAnd_holds]
    · simp only [List.length_cons, List.length_replicate]

end Proofs

end GOps

end Z3SeqProofs.SeqRegular.Compiler
