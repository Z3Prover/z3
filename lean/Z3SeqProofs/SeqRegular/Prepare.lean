import Z3SeqProofs.SeqRegular.Conflict

/-
`prepare_conversions(inputs, outputs, contextual, finite)`
(`regular_compiler::prepare_conversions` in
`src/ast/simplifiers/seq_regular_simplifier.cpp`) gets the formulas of
`reduce` ready for the conversions of `str.to_int`. It first looks for a
term `str.to_int s` whose source `s` is not a literal and has a
`bounded_length` of at most `4096`, and gives back the inputs when there is
none. Else it simplifies each input with `th_rewriter`, normalizes it in the
scalar mode of `regular_compiler::normalize`, which lowers each node with
`lower_scalar`, and simplifies it again (C1). It then collects facts from
the outputs (C2). It goes down through the negations, the conjunctions that
it meets positively and the disjunctions that it meets negatively, and files
each other formula that it reaches, negated when it meets it negatively, as
an unconditional fact. When it is under no guard yet, it also goes down the
two branches of an `ite`, and files the facts that it finds there under the
branch of the condition of the `ite`, their guard. A guard is decided when
the facts of one of its branches, with the unconditional ones, have an
arithmetic conflict. The decided guards are then replaced by their values in
the outputs, which are simplified again, and the consequences of the
decisions that the new outputs do not imply
(`regular_compiler::consequence_implied`) are conjoined in front of the
first one. Last, `regular_compiler::arithmetic_conflict` on the outputs (C4)
either refutes them, which makes the first output `false`, or gives
simplified outputs, which are simplified again. Each decision and each
change of C4 sets `contextual`. `Conversions.lean` covers the conversions
that come after these phases, and `prepare_conversions` as a whole
(`POps.prepareConversions_sound`).

The phases C1, C2 and C4 each give formulas that hold exactly when their
inputs do, as many as their inputs, and each of which holds exactly when its
input does unless they set `contextual`, and so do the three together
(`POps.arithPhases_sound`).

* `Rewrites val ins outs ctx` is what a phase keeps: the outputs hold exactly
  when the inputs do, there are as many of them, and when `ctx` is `false`
  each of them holds exactly when its input does, so that
  `seq_regular_simplifier::reduce` can keep the dependencies of its input (in
  its final `m_fmls.update`). `Rewrites.trans` composes two phases.
  `Rewrites.of_holds` makes a phase of one each of whose outputs holds
  exactly when its input does, and `Rewrites.of_map` of one that keeps the
  value of each formula.
* `NOps.normLoop` is the loop of `normalize` when it expands no definitions,
  and `NOps.normalize` is `normalize` then. Their steps thread a state: the
  records of `decimal_rewrites` in the decimal mode (`Retain.lean`), and
  nothing (`NOps.plain`) in the scalar mode and in the structural mode
  without definitions, which `compile` runs (`Compile.lean`). With a right
  step, they keep the cache right and the value of the term, and an
  invariant of the state that each step keeps (`normalize_sound`).
* `POps` is what `prepare_conversions` asks of the terms besides `NOps`,
  `DOps`, `SOps` and `COps`: `th_rewriter`, and the order of the keys of
  `guarded`. `POps.Sound` says that the first keeps the values of the terms
  and the second is a permutation.
* `NOps.bounded` is the first test of `prepare_conversions`, the search for
  `bounded`. It needs no theorem: when it fails, the C++ gives back the
  inputs, a phase by `Rewrites.refl`.
* `POps.scalarPass` is C1, which keeps the value of each formula
  (`scalarPass_sound`).
* `Facts` are the facts that `collect` gathers, and `NOps.collect` and
  `NOps.collectAll` are `collect` and its calls on the outputs. The guards
  are formulas, and when the outputs hold, so do the unconditional facts and,
  for each guard, the facts of the branch that its value picks
  (`collectAll_ok`).
* `COps.decideGuard` and `COps.decideAll` are the decisions, and
  `COps.retain` keeps the consequences that the outputs do not imply. A
  decision is right (`DecisionOk`): when the outputs hold, so does its
  consequence, and when its consequence holds, the guard has the value of the
  decision (`decideAll_ok`).
* `POps.decisions` is the decisions of C2 with the replacement of the
  decided guards, and a phase (`decisions_sound`).
* `POps.propagate` is C4, and a phase (`propagate_sound`).
* `POps.arithPhases` is C1, C2 and C4 one after another, and a phase
  (`arithPhases_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`, and the counter `finite`, which
  these phases do not change.
* `th_rewriter` is the oracle `POps.simp`, whose answers keep the values of
  the terms.
* `seen` in the search for `bounded`: the model visits each occurrence of a
  subterm, which gives the same answer, as `bl` gives a term the same answer
  each time.
* `m.is_bool(e)` in the `ite` test of `collect`: `collect` sees only
  formulas.
* The `std::map` `guarded` sorts its keys by their addresses, which the model
  leaves to the oracle `POps.byAddress`, a permutation.
* The expansion of definitions in `regular_compiler::normalize` (`expand`),
  which only the structural mode does.
* The loops have no bound in the C++. The model counts their rounds down in
  `fuel`, and the depth of `collect` down from `257` (its check
  `depth > 256`), and `none` stands for a `fuel` that is too small, and for a
  throw. `seq_regular_simplifier::reduce` catches the throws of
  `prepare_conversions` and keeps its formulas (in its first `catch`).
* The first output when there is none (the decisions and C4 set it), which
  cannot happen, as a guard comes from an output and a conflict needs a
  formula: `POps.decisions` gives `none` then, and `POps.propagate` leaves
  the outputs alone.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Phases -/

/-- A phase of `reduce` that turns the formulas `ins` into the formulas
`outs`, and sets `contextual` when `ctx` is `true`: the outputs hold exactly
when the inputs do, there are as many outputs as inputs, and in a phase that
leaves `contextual` alone, each output holds exactly when its input does. -/
structure Rewrites {E σ Ω : Type} (val : E → Val σ Ω) (ins outs : List E) (ctx : Bool) :
    Prop where
  iff : AllHold val ins ↔ AllHold val outs
  length : outs.length = ins.length
  plain : ctx = false → outs.map (fun x => (val x).holds) = ins.map (fun x => (val x).holds)

namespace Rewrites

variable {E σ Ω : Type} {val : E → Val σ Ω}

/-- A phase that changes nothing. -/
theorem refl (xs : List E) : Rewrites val xs xs false :=
  ⟨Iff.rfl, rfl, fun _ => rfl⟩

/-- Formulas with the values of others hold exactly when they do. -/
theorem holds_of_map {xs ys : List E} (h : ys.map val = xs.map val) :
    ys.map (fun x => (val x).holds) = xs.map (fun x => (val x).holds) := by
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map Val.holds) h

/-- Formulas hold together exactly when the list of their truths does. -/
theorem allHold_iff_map {xs : List E} :
    AllHold val xs ↔ ∀ p ∈ xs.map (fun x => (val x).holds), p := by
  simp only [AllHold, List.forall_mem_map]

/-- A phase each of whose outputs holds exactly when its input does. -/
theorem of_holds {xs ys : List E}
    (h : ys.map (fun x => (val x).holds) = xs.map (fun x => (val x).holds)) :
    Rewrites val xs ys false where
  iff := by rw [allHold_iff_map, allHold_iff_map, h]
  length := by simpa only [List.length_map] using congrArg List.length h
  plain _ := h

/-- A phase that keeps the value of each formula. -/
theorem of_map {xs ys : List E} (h : ys.map val = xs.map val) : Rewrites val xs ys false :=
  of_holds (holds_of_map h)

/-- One phase after another, which sets `contextual` when either of them
does. -/
theorem trans {xs ys zs : List E} {c d : Bool} (h₁ : Rewrites val xs ys c)
    (h₂ : Rewrites val ys zs d) : Rewrites val xs zs (c || d) where
  iff := h₁.iff.trans h₂.iff
  length := h₂.length.trans h₁.length
  plain h := by
    obtain ⟨hc, hd⟩ := Bool.or_eq_false_iff.mp h
    rw [h₂.plain hd, h₁.plain hc]

end Rewrites

/-! ## Lists -/

/-- `mapM` in `Option` keeps the length. -/
theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | _ :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, ys', hys, rfl⟩ := h
    simp only [List.length_cons, mapM_length hys]

/-- A reflexive and transitive relation that holds across each call of a fold
in `Option` holds across the fold. -/
theorem foldlM_rel {α β : Type} {f : β → α → Option β} {Rel : β → β → Prop}
    (hrefl : ∀ b, Rel b b) (htrans : ∀ {a b c}, Rel a b → Rel b c → Rel a c) :
    ∀ {l : List α} {b b' : β}, (∀ x ∈ l, ∀ {c c'}, f c x = some c' → Rel c c') →
      l.foldlM f b = some b' → Rel b b'
  | [], b, _, _, h => by
    cases h
    exact hrefl b
  | x :: _, _, _, hf, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact htrans (hf x List.mem_cons_self hc)
      (foldlM_rel hrefl htrans (fun y hy => hf y (List.mem_cons_of_mem x hy)) h)

/-- Two lists of formulas that hold hold together. -/
theorem allHold_append {E σ Ω : Type} {val : E → Val σ Ω} {xs ys : List E}
    (hx : AllHold val xs) (hy : AllHold val ys) : AllHold val (xs ++ ys) :=
  fun z hz => (List.mem_append.mp hz).elim (hx z) (hy z)

/-- A formula that holds. -/
theorem allHold_single {E σ Ω : Type} {val : E → Val σ Ω} {x : E} (h : (val x).holds) :
    AllHold val [x] := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact h

/-- The empty cache is right. -/
theorem CacheSound.empty {E σ Ω : Type} {val : E → Val σ Ω} : CacheSound val fun _ => none := by
  intro t r h
  cases h

/-! ## The loop of `normalize` -/

namespace NOps

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- The loop of `regular_compiler::normalize` when it expands no definitions
(`expand` is false): in the decimal and the scalar modes, and in the
structural mode without definitions. It runs on `todo`, top first, the cache
and a state `s`, with `step` for the step on `kind` (`lower_decimal` or
`lower_scalar` of the rebuilt node, or `normalize_node`). The steps thread
the state: the records that `regular_compiler::lower_decimal` pushes to
`decimal_rewrites` in the decimal mode, and nothing in the other modes
(`plain`). A term in the cache is popped, a term that is not an application
throws, the first argument that is not in the cache is pushed, and else the
term gets the answer of `step` on the answers for its arguments, and is
popped. The C++ has no bound on the loop, and `none` stands for a `fuel`
that is too small. -/
def normLoop {τ : Type} (step : E → List E → τ → Option (E × τ)) :
    Nat → List E → (E → Option E) → τ → Option ((E → Option E) × τ)
  | _, [], cache, s => some (cache, s)
  | 0, _ :: _, _, _ => none
  | fuel + 1, cur :: rest, cache, s =>
    match cache cur with
    | some _ => normLoop step fuel rest cache s
    | none =>
      match O.args cur with
      | none => none
      | some ts =>
        match ts.find? fun t => (cache t).isNone with
        | some t => normLoop step fuel (t :: cur :: rest) cache s
        | none =>
          (ts.mapM cache).bind fun xs =>
            (step cur xs s).bind fun p =>
              normLoop step fuel rest (fun x => if x = cur then some p.1 else cache x) p.2

/-- `normalize(e, kind)` (`regular_compiler::normalize`) when it expands no
definitions: the answer `cache[e]` that it returns, the cache after the loop,
and the state. -/
def normalize {τ : Type} (step : E → List E → τ → Option (E × τ)) (fuel : Nat)
    (cache : E → Option E) (s : τ) (e : E) : Option (E × (E → Option E) × τ) :=
  (O.normLoop step fuel [e] cache s).bind fun p => (p.1 e).map fun r => (r, p.1, p.2)

/-- The step `step` with a state that it leaves alone: the steps of the
scalar and the structural modes, which push no records. -/
def plain {τ : Type} (step : E → List E → Option E) : E → List E → τ → Option (E × τ) :=
  fun t xs s => (step t xs).map fun r => (r, s)

variable {O} {Ω : Type} {val : E → Val σ Ω}

omit [DecidableEq E] in
/-- A right step that leaves the state alone is right from each state. -/
theorem plain_sound {τ : Type} {step : E → List E → Option E} (hstep : O.StepSound val step)
    (s : τ) : O.StepSound val fun t xs => (plain step t xs s).map Prod.fst := by
  intro t ts xs r ht hxs h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hp
  exact hstep ht hxs hr'

variable {τ : Type} {step : E → List E → τ → Option (E × τ)} {Inv : τ → Prop}

/-- With a step that is right from each state and keeps `Inv` of the state,
the loop keeps the cache right and `Inv` of the state. -/
theorem normLoop_sound (hstep : ∀ s, O.StepSound val fun t xs => (step t xs s).map Prod.fst)
    (hinv : ∀ {t xs s p}, step t xs s = some p → Inv s → Inv p.2) :
    ∀ {fuel : Nat} {todo : List E} {cache : E → Option E} {s : τ}
      {c : (E → Option E) × τ}, CacheSound val cache → Inv s →
      O.normLoop step fuel todo cache s = some c → CacheSound val c.1 ∧ Inv c.2
  | _, [], _, _, _, hc, hs, h => by
    simp only [normLoop, Option.some.injEq] at h
    subst h
    exact ⟨hc, hs⟩
  | 0, _ :: _, _, _, _, _, _, h => by simp [normLoop] at h
  | fuel + 1, cur :: rest, cache, s, c, hc, hs, h => by
    simp only [normLoop] at h
    split at h
    · exact normLoop_sound hstep hinv hc hs h
    · split at h
      · cases h
      · rename_i ts hts
        split at h
        · exact normLoop_sound hstep hinv hc hs h
        · obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
          have hr : (step cur xs s).map Prod.fst = some q.1 := by rw [hq]; rfl
          exact normLoop_sound hstep hinv (CacheSound.insert (hstep s) hc hts hxs hr)
            (hinv hq hs) h

/-- With such a step, a right cache and a state with `Inv`, `normalize` keeps
the value of the term, the cache right and `Inv` of the state. -/
theorem normalize_sound (hstep : ∀ s, O.StepSound val fun t xs => (step t xs s).map Prod.fst)
    (hinv : ∀ {t xs s p}, step t xs s = some p → Inv s → Inv p.2) {fuel : Nat}
    {cache : E → Option E} {s : τ} {e : E} {q : E × (E → Option E) × τ}
    (hc : CacheSound val cache) (hs : Inv s) (h : O.normalize step fuel cache s e = some q) :
    val q.1 = val e ∧ CacheSound val q.2.1 ∧ Inv q.2.2 := by
  unfold normalize at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hc', hs'⟩ := normLoop_sound hstep hinv hc hs hp
  exact ⟨hc' hr, hc', hs'⟩

end NOps

/-! ## `prepare_conversions` -/

/-- What `prepare_conversions` asks of the terms besides `NOps`, `DOps`,
`SOps` and `COps`. -/
structure POps (E : Type) where
  /-- `th_rewriter simplify(m)` (in `prepare_conversions`). -/
  simp : E → E
  /-- The keys of the `std::map` `guarded` of `prepare_conversions` in its
  order, the order of their addresses. -/
  byAddress : List E → List E

/-- `th_rewriter` keeps the values of the terms, and `byAddress` only sorts
the keys. -/
structure POps.Sound {E σ Ω : Type} (P : POps E) (val : E → Val σ Ω) : Prop where
  simp_val : ∀ e, val (P.simp e) = val e
  byAddress_perm : ∀ l, (P.byAddress l).Perm l

/-! ## The test of `prepare_conversions` -/

namespace NOps

variable {E R σ : Type} (O : NOps E R σ) (D : DOps E R σ)

/-- The test that updates `bounded` for the term `e`: whether `e` is
`str.to_int s` for a string `s` that is not a literal (`u.str.is_string`) and
whose `bounded_length` is at most `4096`, with `none` for a throw of
`bounded_length`. -/
def boundedStoi (bl : E → Option Nat) (e : E) : Option Bool :=
  match D.stoi? e with
  | none => some false
  | some s => if (O.lit? s).isSome then some false else (bl s).map fun b => decide (b ≤ 4096)

/-- The search for `bounded` through the subterms of `e`. The C++ visits each
subterm once (`seen`), and the model each occurrence, which gives the same
answer, as `bl` gives a term the same answer each time. The C++ has no bound
on the depth, and `none` stands for a `fuel` that is too small. -/
def boundedGo (bl : E → Option Nat) : Nat → E → Option Bool
  | 0, _ => none
  | fuel + 1, e =>
    (O.boundedStoi D bl e).bind fun b =>
      match O.args e with
      | none => some b
      | some ts => (ts.mapM (boundedGo bl fuel)).map fun bs => b || bs.any id

/-- `bounded` after the search of `prepare_conversions` through the inputs. -/
def bounded (bl : E → Option Nat) (fuel : Nat) (inputs : List E) : Option Bool :=
  (inputs.mapM (O.boundedGo D bl fuel)).map fun bs => bs.any id

end NOps

/-! ## C1: the scalar pass -/

namespace POps

section Scalar

variable {E R σ : Type} [DecidableEq E] (P : POps E) (O : NOps E R σ) (D : DOps E R σ)
  (S : SOps E)

/-- The loop of C1 over the inputs, from the cache `scalar_normalized`: each
input simplified, normalized in the scalar mode, and simplified again. -/
def scalarPass (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (fuel : Nat) :
    (E → Option E) → List E → Option (List E)
  | _, [] => some []
  | cache, e :: es =>
    (O.normalize (NOps.plain (S.scalarStep O D aff rg)) fuel cache () (P.simp e)).bind fun p =>
      (scalarPass aff rg fuel p.2.1 es).map fun rs => P.simp p.1 :: rs

end Scalar

section ScalarProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {P : POps E} {O : NOps E R σ}
  {D : DOps E R σ} {S : SOps E} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {vlen : Val σ Ω → Nat} {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}

/-- The scalar pass keeps the value of each formula. -/
theorem scalarPass_sound (hP : P.Sound val) (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    {fuel : Nat} :
    ∀ {cache : E → Option E} {ins outs : List E}, CacheSound val cache →
      P.scalarPass O D S aff rg fuel cache ins = some outs → outs.map val = ins.map val
  | _, [], outs, _, h => by
    simp only [scalarPass, Option.some.injEq] at h
    subst h
    rfl
  | _, e :: es, outs, hc, h => by
    simp only [scalarPass] at h
    obtain ⟨⟨r, c, u⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hr, hc', -⟩ := NOps.normalize_sound (Inv := fun _ => True)
      (NOps.plain_sound (SOps.scalarStep_sound hS hO hD haff hrg)) (fun _ _ => trivial) hc
      trivial hp
    simp only [List.map_cons, hP.simp_val, hr,
      scalarPass_sound hP hS hO hD haff hrg hc' hrs]

end ScalarProofs

end POps

/-! ## C2: the facts -/

/-- The facts that `collect` gathers: `unconditional`, and the facts of the
two branches of each guard in `guarded` (both locals of
`prepare_conversions`). -/
structure Facts (E : Type) where
  /-- `unconditional` -/
  uncond : List E
  /-- The keys of `guarded`, in the order in which `collect` adds them. -/
  guards : List E
  /-- The facts of the branch where a guard holds (`bs.first`). -/
  yes : E → List E
  /-- The facts of the branch where it fails (`bs.second`). -/
  no : E → List E

namespace Facts

variable {E : Type} [DecidableEq E]

/-- No facts. -/
def empty : Facts E := ⟨[], [], fun _ => [], fun _ => []⟩

/-- The keys after `try_emplace(c, …)` in `collect`. -/
def addGuard (F : Facts E) (c : E) : List E :=
  if c ∈ F.guards then F.guards else F.guards ++ [c]

/-- The fact `f` filed by `collect`: as unconditional when there is no
guard, and else under the branch `b` of the guard `c`. -/
def push (F : Facts E) : Option (E × Bool) → E → Facts E
  | none, f => { F with uncond := F.uncond ++ [f] }
  | some (c, true), f =>
    { F with guards := F.addGuard c, yes := fun x => if x = c then F.yes x ++ [f] else F.yes x }
  | some (c, false), f =>
    { F with guards := F.addGuard c, no := fun x => if x = c then F.no x ++ [f] else F.no x }

end Facts

namespace NOps

variable {E R σ : Type} [DecidableEq E] (O : NOps E R σ)

/-- `collect(e, positive, guard, branch, depth)` (the lambda in
`regular_compiler::prepare_conversions`), with the depth counted down in
`depth`, which is `257 - depth`, as `collect` throws when `depth > 256`, and
with `some (c, b)` for the guard `c` and the branch `b`, and `none` for
`nullptr`: the negations peeled, the arguments of a positive conjunction or
of a negative disjunction collected, the branches of an `ite` without a
guard collected under its condition, and else the literal filed. `fuel`
bounds the loop that peels the negations. -/
def collect (fuel : Nat) : Nat → Option (E × Bool) → Facts E → E → Bool → Option (Facts E)
  | 0, _, _, _, _ => none
  | depth + 1, g, F, e, pos =>
    (O.peel fuel e pos).bind fun q =>
      match q.2, O.view q.1, O.args q.1 with
      | true, .and, some ts => ts.foldlM (fun F' x => collect fuel depth g F' x true) F
      | false, .or, some ts => ts.foldlM (fun F' x => collect fuel depth g F' x false) F
      | _, _, _ =>
        match g, O.view q.1 with
        | none, .ite c y n =>
          (collect fuel depth (some (c, true)) F y q.2).bind fun F' =>
            collect fuel depth (some (c, false)) F' n q.2
        | _, _ => some (F.push g (if q.2 then q.1 else O.neg q.1))

/-- `for (expr* input : outputs) collect(input, true, nullptr, false, 0)`
(in `prepare_conversions`). -/
def collectAll (fuel : Nat) (outs : List E) : Option (Facts E) :=
  outs.foldlM (fun F o => O.collect fuel 257 none F o true) Facts.empty

end NOps

namespace Facts

section Invariant

variable {E σ Ω : Type} (val : E → Val σ Ω)

/-- `P` in the branch of the guard: `P`, when there is no guard, and else `P`
when the guard `c` has the truth value `b`. -/
def Under : Option (E × Bool) → Prop → Prop
  | none, P => P
  | some (c, b), P => ((val c).holds ↔ b = true) → P

/-- The guard is a formula. -/
def GuardOk : Option (E × Bool) → Prop
  | none => True
  | some (c, _) => val c = .prop (val c).holds

/-- The keys of `guarded` are formulas. -/
def Guards (F : Facts E) : Prop := ∀ c ∈ F.guards, val c = .prop (val c).holds

/-- The facts hold: the unconditional ones, and for each guard those of the
branch that its value picks. -/
structure Ok (F : Facts E) : Prop where
  uncond : AllHold val F.uncond
  yes : ∀ c, (val c).holds → AllHold val (F.yes c)
  no : ∀ c, ¬ (val c).holds → AllHold val (F.no c)

/-- `collect` goes from the facts `F` to the facts `F'`: the keys stay
formulas, and when `L` holds, the facts stay true. -/
def Grows (L : Prop) (F F' : Facts E) : Prop :=
  (Guards val F → Guards val F') ∧ (L → Ok val F → Ok val F')

end Invariant

variable {E σ Ω : Type} {val : E → Val σ Ω}

theorem Under.mono {g : Option (E × Bool)} {P Q : Prop} (hpq : P → Q) :
    Under val g P → Under val g Q :=
  match g with
  | none => hpq
  | some _ => fun h hc => hpq (h hc)

theorem Grows.refl {L : Prop} {F : Facts E} : Grows val L F F :=
  ⟨id, fun _ => id⟩

theorem Grows.trans {L : Prop} {F G H : Facts E} (h₁ : Grows val L F G) (h₂ : Grows val L G H) :
    Grows val L F H :=
  ⟨fun h => h₂.1 (h₁.1 h), fun hl h => h₂.2 hl (h₁.2 hl h)⟩

theorem Grows.mono {L L' : Prop} {F F' : Facts E} (h : Grows val L F F') (hl : L' → L) :
    Grows val L' F F' :=
  ⟨h.1, fun hl' => h.2 (hl hl')⟩

theorem guards_empty : Guards val (empty : Facts E) :=
  fun _ h => nomatch h

theorem ok_empty : Ok val (empty : Facts E) :=
  ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

variable [DecidableEq E]

theorem mem_addGuard {F : Facts E} {c x : E} (h : x ∈ F.addGuard c) :
    x ∈ F.guards ∨ x = c := by
  unfold addGuard at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

/-- Filing a fact under a formula keeps the keys formulas. -/
theorem push_guards {F : Facts E} {g : Option (E × Bool)} (hg : GuardOk val g)
    (hF : Guards val F) (f : E) : Guards val (F.push g f) := by
  match g, hg with
  | none, _ => exact hF
  | some (c, true), hg =>
    intro x hx
    rcases mem_addGuard hx with hx | rfl
    · exact hF x hx
    · exact hg
  | some (c, false), hg =>
    intro x hx
    rcases mem_addGuard hx with hx | rfl
    · exact hF x hx
    · exact hg

/-- Filing a fact that holds in its branch keeps the facts true. -/
theorem push_ok {F : Facts E} {g : Option (E × Bool)} {f : E} (hf : Under val g (val f).holds)
    (hF : Ok val F) : Ok val (F.push g f) := by
  match g, hf with
  | none, hf => exact ⟨allHold_append hF.uncond (allHold_single hf), hF.yes, hF.no⟩
  | some (c, true), hf =>
    refine ⟨hF.uncond, fun x hx => ?_, hF.no⟩
    show AllHold val (if x = c then F.yes x ++ [f] else F.yes x)
    split
    · rename_i hxc
      subst hxc
      exact allHold_append (hF.yes x hx) (allHold_single (hf (iff_of_true hx rfl)))
    · exact hF.yes x hx
  | some (c, false), hf =>
    refine ⟨hF.uncond, hF.yes, fun x hx => ?_⟩
    show AllHold val (if x = c then F.no x ++ [f] else F.no x)
    split
    · rename_i hxc
      subst hxc
      exact allHold_append (hF.no x hx) (allHold_single (hf (iff_of_false hx Bool.false_ne_true)))
    · exact hF.no x hx

end Facts

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω}

omit [DecidableEq E] in
/-- The literal that `collect` files holds when the term holds with its
polarity. -/
theorem lit_holds (hO : O.Sound A val) {x : E} {q : Bool} (h : (val x).holds ↔ q = true) :
    (val (if q = true then x else O.neg x)).holds := by
  cases q with
  | true =>
    show (val x).holds
    exact h.mpr rfl
  | false =>
    show (val (O.neg x)).holds
    rw [hO.neg_val]
    exact fun hx => Bool.false_ne_true (h.mp hx)

open Facts in
/-- `collect` keeps the keys formulas, and when its literal holds in its
branch, keeps the facts true. -/
theorem collect_ok (hO : O.Sound A val) {fuel : Nat} :
    ∀ {depth : Nat} {g : Option (E × Bool)} {F F' : Facts E} {e : E} {pos : Bool},
      GuardOk val g → O.collect fuel depth g F e pos = some F' →
        Grows val (Under val g ((val e).holds ↔ pos = true)) F F'
  | 0, _, _, _, _, _, _, h => by simp [collect] at h
  | depth + 1, g, F, F', e, pos, hg, h => by
    simp only [collect, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, q⟩, hp, h⟩ := h
    have hx := NOps.peel_holds hO hp
    dsimp only at h
    split at h
    · rename_i ts hv ha
      refine foldlM_rel (fun _ => Grows.refl) (fun h₁ h₂ => h₁.trans h₂)
        (fun t ht c c' hc => ?_) h
      refine (collect_ok hO hg hc).mono (Under.mono fun hl => ?_)
      have hxt := (hx.mp hl).mpr rfl
      rw [hO.and_val hv ha] at hxt
      exact iff_of_true (hxt t ht) rfl
    · rename_i ts hv ha
      refine foldlM_rel (fun _ => Grows.refl) (fun h₁ h₂ => h₁.trans h₂)
        (fun t ht c c' hc => ?_) h
      refine (collect_ok hO hg hc).mono (Under.mono fun hl => ?_)
      have hxf := hx.mp hl
      rw [hO.or_val hv ha] at hxf
      exact iff_of_false
        (fun htt => Bool.false_ne_true (hxf.mp (show ∃ y ∈ ts, (val y).holds from ⟨t, ht, htt⟩)))
        Bool.false_ne_true
    · split at h
      · rename_i c y n hv
        obtain ⟨F1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hcp, hcy, hcn⟩ := hO.ite_val hv
        refine ((collect_ok hO (g := some (c, true)) hcp h1).mono ?_).trans
          ((collect_ok hO (g := some (c, false)) hcp h2).mono ?_)
        · intro hl hc
          rw [← hcy (hc.mpr rfl)]
          exact hx.mp hl
        · intro hl hc
          rw [← hcn fun hc' => Bool.false_ne_true (hc.mp hc')]
          exact hx.mp hl
      · cases h
        exact ⟨fun hF => push_guards hg hF _,
          fun hl hok => push_ok (Under.mono (fun hl' => lit_holds hO (hx.mp hl')) hl) hok⟩

open Facts in
/-- After `collect` on each output, the keys are formulas, and when the
outputs hold, so do the facts. -/
theorem collectAll_ok (hO : O.Sound A val) {fuel : Nat} {outs : List E} {F : Facts E}
    (h : O.collectAll fuel outs = some F) :
    Guards val F ∧ (AllHold val outs → Ok val F) := by
  unfold collectAll at h
  have hg := foldlM_rel (Rel := Grows val (AllHold val outs)) (fun _ => Grows.refl)
    (fun h₁ h₂ => h₁.trans h₂)
    (fun o ho _ _ hc => (collect_ok hO (g := none) trivial hc).mono
      fun hall => iff_of_true (hall o ho) rfl) h
  exact ⟨hg.1 guards_empty, fun hall => hg.2 hall ok_empty⟩

end NOps

/-! ## C2: the decisions -/

namespace COps

section Decide

variable {E R σ : Type} [DecidableEq E] (C : COps E) (O : NOps E R σ) (D : DOps E R σ)

/-- The decision on the guard `g` (one round of the loop over `guarded` in
`prepare_conversions`): when the facts of the branch where `g` holds have a
conflict, `g` is `false` and its consequence is `¬g`, and else when those of
the branch where it fails have one, `g` is `true` and its consequence is
`g`. The pair for `decisions` and the consequence, `none` when there is no
decision, and `none` for a throw. -/
def decideGuard (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (fuel : Nat)
    (F : Facts E) (g : E) : Option (Option ((E × E) × E)) :=
  (C.arithConflict O D aff rg fuel (F.uncond ++ F.yes g)).bind fun b =>
    if b then some (some ((g, D.boolVal false), O.neg g))
    else
      (C.arithConflict O D aff rg fuel (F.uncond ++ F.no g)).map fun b' =>
        if b' then some ((g, D.boolVal true), g) else none

/-- The loop over the guards `gs` (`guarded` in `prepare_conversions`): the
decisions, in order. -/
def decideAll (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange) (fuel : Nat)
    (F : Facts E) : List E → Option (List ((E × E) × E))
  | [] => some []
  | g :: gs =>
    (C.decideGuard O D aff rg fuel F g).bind fun d =>
      (decideAll aff rg fuel F gs).map fun ds =>
        match d with
        | some x => x :: ds
        | none => ds

/-- The loop over `consequences` in `prepare_conversions`: the consequences
`cs` that the outputs do not imply (`regular_compiler::consequence_implied`). -/
def retain (Dg : Digits σ) (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange)
    (fuel : Nat) (outs : List E) : List E → Option (List E)
  | [] => some []
  | c :: cs =>
    (C.consequenceImplied O D Dg aff rg fuel c outs).bind fun b =>
      (retain Dg aff rg fuel outs cs).map fun ks =>
        match b with
        | true => ks
        | false => c :: ks

end Decide

/-- A decision on the guard `g`, with the value `v` and the consequence `c`,
is right: when `H` holds, so does the consequence, and when the consequence
holds, the guard has the value `v`. -/
structure DecisionOk {E σ Ω : Type} (val : E → Val σ Ω) (H : Prop) (g v c : E) : Prop where
  forward : H → (val c).holds
  backward : (val c).holds → val v = val g

section DecideProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {C : COps E} {O : NOps E R σ}
  {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}

/-- A decision on a guard that is a formula is right when the facts hold
under `H`. -/
theorem decideGuard_ok (hO : O.Sound A val) (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hrg : O.RangeSound val rg) {fuel : Nat} {F : Facts E}
    {H : Prop} (hF : H → Facts.Ok val F) {g g' v c : E} (hg : val g = .prop (val g).holds)
    (h : C.decideGuard O D aff rg fuel F g = some (some ((g', v), c))) :
    DecisionOk val H g' v c := by
  unfold decideGuard at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hbt
    subst hbt
    cases h
    refine ⟨fun hH => ?_, fun hn => ?_⟩
    · show (val (O.neg g)).holds
      rw [hO.neg_val]
      intro hgh
      have hok := hF hH
      exact arithConflict_sound hO hC hD haff hrg hb (allHold_append hok.uncond (hok.yes g hgh))
    · have hn' : ¬ (val g).holds := by
        rw [hO.neg_val] at hn
        exact hn
      rw [hD.boolVal_val, hg]
      exact congrArg Val.prop (propext ⟨fun h' => (nomatch h'), fun h' => absurd h' hn'⟩)
  · obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hbt
      subst hbt
      cases h
      refine ⟨fun hH => ?_, fun hgh => ?_⟩
      · apply Classical.byContradiction
        intro hng
        have hok := hF hH
        exact arithConflict_sound hO hC hD haff hrg hb' (allHold_append hok.uncond (hok.no g hng))
      · rw [hD.boolVal_val, hg]
        exact congrArg Val.prop (propext (iff_of_true rfl hgh))
    · cases h

/-- The decisions on guards that are formulas are right when the facts hold
under `H`. -/
theorem decideAll_ok (hO : O.Sound A val) (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hrg : O.RangeSound val rg) {fuel : Nat} {F : Facts E}
    {H : Prop} (hF : H → Facts.Ok val F) :
    ∀ {gs : List E} {ds : List ((E × E) × E)}, (∀ g ∈ gs, val g = .prop (val g).holds) →
      C.decideAll O D aff rg fuel F gs = some ds → ∀ d ∈ ds, DecisionOk val H d.1.1 d.1.2 d.2
  | [], ds, _, h => by
    simp only [decideAll, Option.some.injEq] at h
    subst h
    intro d hd
    nomatch hd
  | g :: gs, ds, hgs, h => by
    simp only [decideAll] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := decideAll_ok hO hC hD haff hrg hF
      (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) hds'
    cases o with
    | none => exact ih
    | some d =>
      intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · obtain ⟨⟨g', v⟩, c⟩ := d'
        exact decideGuard_ok hO hC hD haff hrg hF (hgs g List.mem_cons_self) ho
      · exact ih d' hd'

/-- The kept consequences are consequences, and when the outputs and the
kept consequences hold, so do all the consequences. -/
theorem retain_ok (hO : O.Sound A val) (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val)
    (haff : O.AffSound val aff) (hrg : O.RangeSound val rg) {fuel : Nat} {outs : List E} :
    ∀ {cs ks : List E}, C.retain O D Dg aff rg fuel outs cs = some ks →
      (∀ k ∈ ks, k ∈ cs) ∧ (AllHold val outs → AllHold val ks → AllHold val cs)
  | [], ks, h => by
    simp only [retain, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => h, fun _ _ _ h => nomatch h⟩
  | c :: cs, ks, h => by
    simp only [retain] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ks', hks', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hsub, himp⟩ := retain_ok hO hC hD haff hrg hks'
    cases b with
    | true =>
      refine ⟨fun k hk => List.mem_cons_of_mem c (hsub k hk), fun hall hks x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact consequenceImplied_sound hO hC hD haff hrg hb hall
      · exact himp hall hks x hx
    | false =>
      refine ⟨fun k hk => ?_, fun hall hks x hx => ?_⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub k hk)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hks _ List.mem_cons_self
        · exact himp hall (fun y hy => hks y (List.mem_cons_of_mem _ hy)) x hx

end DecideProofs

end COps

namespace POps

section Decisions

variable {E R σ : Type} [DecidableEq E] (P : POps E) (C : COps E) (O : NOps E R σ)
  (D : DOps E R σ)

/-- The decisions of `prepare_conversions`: the decisions on the guards of
`F` in the order of `guarded`, and when there are some, the outputs with the
guards replaced by their values (`decisions`) and simplified, and the
consequences that these do not imply in front of the first one. The new
outputs, and whether they are contextual (each decision sets
`contextual`). -/
def decisions (Dg : Digits σ) (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange)
    (fuel : Nat) (F : Facts E) (outs : List E) : Option (List E × Bool) :=
  (C.decideAll O D aff rg fuel F (P.byAddress F.guards)).bind fun ds =>
    if ds.isEmpty then some (outs, false)
    else
      (outs.mapM fun o => (O.safeReplace (ds.map (·.1)) fuel o).map P.simp).bind fun outs' =>
        (C.retain O D Dg aff rg fuel outs' (ds.map (·.2))).bind fun kept =>
          match outs' with
          | [] => none
          | o :: os => some (O.bool true (kept ++ [o]) :: os, true)

end Decisions

section DecisionProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {P : POps E} {C : COps E}
  {O : NOps E R σ} {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}

/-- The decisions are a phase. -/
theorem decisions_sound (hP : P.Sound val) (hO : O.Sound A val) (hC : C.Sound O Dg val)
    (hD : D.Sound O A Dg val) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    {fuel : Nat} {F : Facts E} {outs outs' : List E} {ctx : Bool} (hg : Facts.Guards val F)
    (hF : AllHold val outs → Facts.Ok val F)
    (h : P.decisions C O D Dg aff rg fuel F outs = some (outs', ctx)) :
    Rewrites val outs outs' ctx := by
  unfold decisions at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨ds, hds, h⟩ := h
  have hok := COps.decideAll_ok hO hC hD haff hrg hF
    (fun g hg' => hg g ((hP.byAddress_perm _).mem_iff.mp hg')) hds
  split at h
  · cases h
    exact Rewrites.refl _
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨xs, hxs, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨kept, hkept, h⟩ := h
    split at h
    · cases h
    · rename_i o os
      cases h
      have key : (∀ d ∈ ds, (val d.2).holds) → (o :: os).map val = outs.map val := by
        intro hc
        refine CacheSound.mapM_vals (fun {t r} ht => ?_) hxs
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp ht
        rw [hP.simp_val]
        refine NOps.safeReplace_sound hO (fun p hp => ?_) fuel hr'
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
        exact (hok d hd).backward (hc d hd)
      obtain ⟨hsub, himp⟩ := COps.retain_ok hO hC hD haff hrg hkept
      refine ⟨⟨fun hall => ?_, fun hall => ?_⟩, ?_, fun h' => (nomatch h')⟩
      · have hc : ∀ d ∈ ds, (val d.2).holds := fun d hd => (hok d hd).forward hall
        have hos := allHold_of_map (key hc).symm hall
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hO.bool_and]
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hsub y hy)
            exact hc d hd
          · rw [List.mem_singleton.mp hy]
            exact hos o List.mem_cons_self
        · exact hos x (List.mem_cons_of_mem o hx)
      · have h0 := hall _ List.mem_cons_self
        rw [hO.bool_and] at h0
        have hos : AllHold val (o :: os) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h0 _ (List.mem_append_right _ (List.mem_singleton_self _))
          · exact hall x (List.mem_cons_of_mem _ hx)
        have hcs := himp hos fun y hy => h0 y (List.mem_append_left _ hy)
        exact allHold_of_map (key fun d hd => hcs _ (List.mem_map_of_mem hd)) hos
      · simpa only [List.length_cons] using mapM_length hxs

end DecisionProofs

end POps

/-! ## C4: the propagation -/

namespace COps

section Length

variable {E R σ : Type} [DecidableEq E] {C : COps E} {O : NOps E R σ} {D : DOps E R σ}
  {S : SOps E} {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange}
  {bl : E → Option Nat}

/-- The simplified inputs of `arithmetic_conflict`, when there are some, are
as many as the inputs. -/
theorem arithConflictSimp_length {fuel : Nat} {inputs : List E} {b : Bool} {p : E}
    {ps : List E} (h : C.arithConflictSimp O D S aff rg bl fuel inputs = some (b, p :: ps)) :
    (p :: ps).length = inputs.length := by
  unfold arithConflictSimp at h
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases s with
  | conflict => cases h
  | next st =>
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨s2, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        · cases h
          simpa only [List.length_cons] using mapM_length hxs

end Length

end COps

namespace POps

section Propagate

variable {E R σ : Type} [DecidableEq E] (P : POps E) (C : COps E) (O : NOps E R σ)
  (D : DOps E R σ) (S : SOps E)

/-- C4 in `prepare_conversions`: `arithmetic_conflict(outputs, &propagated)`.
A conflict makes the first output `false`, and else the simplified formulas,
when there are some, are simplified and become the outputs. Both are
contextual. -/
def propagate (aff : E → Option (AffineForm E)) (rg : E → Option ScalarRange)
    (bl : E → Option Nat) (fuel : Nat) (outs : List E) : Option (List E × Bool) :=
  (C.arithConflictSimp O D S aff rg bl fuel outs).map fun p =>
    match p with
    | (true, _) => (outs.set 0 (D.boolVal false), true)
    | (false, []) => (outs, false)
    | (false, p :: ps) => ((p :: ps).map P.simp, true)

end Propagate

section PropagateProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {P : POps E} {C : COps E}
  {O : NOps E R σ} {D : DOps E R σ} {S : SOps E} {A : ReAlg R σ} {Dg : Digits σ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat} {aff : E → Option (AffineForm E)}
  {rg : E → Option ScalarRange} {bl : E → Option Nat}

/-- The propagation is a phase. -/
theorem propagate_sound (hP : P.Sound val) (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val) (haff : O.AffSound val aff)
    (hrg : O.RangeSound val rg) (hbl : BoundSound val vlen bl) {fuel : Nat}
    {outs outs' : List E} {ctx : Bool}
    (h : P.propagate C O D S aff rg bl fuel outs = some (outs', ctx)) :
    Rewrites val outs outs' ctx := by
  unfold propagate at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨b, ps⟩, hp, h⟩ := h
  have hs := COps.arithConflictSimp_sound hS hO hC hD haff hrg hbl hp
  cases b with
  | true =>
    dsimp only at h
    cases h
    have hno := hs.1 rfl
    refine ⟨⟨fun hall => absurd hall hno, fun hall => ?_⟩, List.length_set,
      fun h' => (nomatch h')⟩
    exfalso
    cases outs with
    | nil => exact hno fun _ h' => (nomatch h')
    | cons o os =>
      have h0 := hall (D.boolVal false) (by simp)
      rw [hD.boolVal_val] at h0
      exact Bool.false_ne_true h0
  | false =>
    cases ps with
    | nil =>
      dsimp only at h
      cases h
      exact Rewrites.refl _
    | cons p ps =>
      dsimp only at h
      cases h
      have hmap : ((p :: ps).map P.simp).map val = (p :: ps).map val := by
        rw [List.map_map]
        exact List.map_congr_left fun x _ => hP.simp_val x
      have hiff := hs.2 (List.cons_ne_nil p ps)
      refine ⟨⟨fun hall => allHold_of_map hmap.symm (hiff.mp hall),
        fun hall => hiff.mpr (allHold_of_map hmap hall)⟩, ?_, fun h' => (nomatch h')⟩
      rw [List.length_map]
      exact COps.arithConflictSimp_length hp

end PropagateProofs

/-! ## C1, C2 and C4 -/

section Phases

variable {E R σ : Type} [DecidableEq E] (P : POps E) (C : COps E) (O : NOps E R σ)
  (D : DOps E R σ) (S : SOps E)

/-- The phases of `prepare_conversions` after its test and before the
conversions: the scalar pass from the empty cache `scalar_normalized` (C1),
`collect` and the decisions (C2), and the propagation (C4). The outputs, and
whether they are contextual. -/
def arithPhases (Dg : Digits σ) (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (bl : E → Option Nat) (fuel : Nat) (inputs : List E) :
    Option (List E × Bool) :=
  (P.scalarPass O D S aff rg fuel (fun _ => none) inputs).bind fun outs =>
    (O.collectAll fuel outs).bind fun F =>
      (P.decisions C O D Dg aff rg fuel F outs).bind fun q =>
        (P.propagate C O D S aff rg bl fuel q.1).map fun r => (r.1, q.2 || r.2)

end Phases

section PhaseProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {P : POps E} {C : COps E}
  {O : NOps E R σ} {D : DOps E R σ} {S : SOps E} {A : ReAlg R σ} {Dg : Digits σ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat} {aff : E → Option (AffineForm E)}
  {rg : E → Option ScalarRange} {bl : E → Option Nat}

/-- The phases C1, C2 and C4 together are a phase. -/
theorem arithPhases_sound (hP : P.Sound val) (hS : S.Sound O val vlen) (hO : O.Sound A val)
    (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val) (haff : O.AffSound val aff)
    (hrg : O.RangeSound val rg) (hbl : BoundSound val vlen bl) {fuel : Nat}
    {inputs outs : List E} {ctx : Bool}
    (h : P.arithPhases C O D S Dg aff rg bl fuel inputs = some (outs, ctx)) :
    Rewrites val inputs outs ctx := by
  unfold arithPhases at h
  obtain ⟨o1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨o2, c2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨o3, c4⟩, h3, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  have r1 := Rewrites.of_map (scalarPass_sound hP hS hO hD haff hrg CacheSound.empty h1)
  obtain ⟨hg, hok⟩ := NOps.collectAll_ok hO hF
  have r := (r1.trans (decisions_sound hP hO hC hD haff hrg hg hok h2)).trans
    (propagate_sound hP hS hO hC hD haff hrg hbl h3)
  rw [Bool.false_or] at r
  exact r

end PhaseProofs

end POps

end Z3SeqProofs.SeqRegular.Compiler
