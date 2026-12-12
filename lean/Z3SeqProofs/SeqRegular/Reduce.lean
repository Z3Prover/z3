import Z3SeqProofs.SeqRegular.Conversions
import Z3SeqProofs.SeqRegular.Retain
import Z3SeqProofs.SeqRegular.Definitions

/-
`seq_regular_simplifier::reduce`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) is the pass of
`seq_regular` on the formulas of its state from `qhead()` to `qtail()`, each
with its dependency: the assumptions that it comes from, `nullptr` for none.
It returns at once when it is off or has no formula, when it runs
automatically and `seq_regular_simplifier::has_string_terms` finds no string
term, and when proofs are on or a formula has a quantifier. Else it joins
the dependencies into `context_dep`, and notes whether one of them is not
`nullptr` (`labeled`). When `regular_compiler::arithmetic_conflict` refutes
the formulas, it replaces the first one by `false` with the join of the
dependencies, and returns. Else `regular_compiler::prepare_conversions` and
the decimal stage give `decimals`, and `decimal_changed` notes whether one
of them differs from its formula. A throw of `arithmetic_conflict` or of
these stages makes it return (the `catch` of the first `try` block). Then
`regular_compiler::compile` gives one result for each of `decimals` when the
formulas are labeled, and else one for their conjunction, followed by `true`
for each other formula (the second `try` block). In the second case,
`reduce` returns when the conjunction comes back unchanged and
`decimal_changed` is not set. When `compile` throws `unsupported`,
`regular_compiler::compile_definitions` on the conjunction gives the results
in the same way, and sets `contextual`. When it throws too, or `compile`
threw something else, `reduce` returns when `decimal_changed` is not set or
the last throw is a cancellation, and else takes `decimals` as the results
(the `!recovered` branch of the `catch`). When it runs automatically, it
also returns when `decimal_changed` is not set, the compiler built no
preimage and some result is neither `true` nor `false`. Last, it replaces
each formula that differs from its result by the result, with `context_dep`
when `contextual` is set and its own dependency else, and stops when the
state becomes inconsistent.

A pass must keep what the formulas mean and what their dependencies say
(`PassOk`): the new formulas hold together exactly when the old ones do, so
that the two have the same models, there are as many of them, and each new
formula either has the dependency of its old one and holds exactly when it
does, or has the join of all the dependencies (`Kept`). Then each new formula
holds as soon as the assumptions of its dependency do, when each old one does
(`PassOk.supported`), which is what makes the unsat cores right. `reduce`
keeps to it (`reduce_sound`). Its phases are sound, and set `contextual` in
the model when a result need not hold exactly when its formula does. The C++
does not set it for the call of `compile` on the conjunction, but takes this
call only when no formula has a dependency, so that the dependency of each
formula, `nullptr`, is the join of all of them. The new formulas are the
results as long as the state is consistent, and when a result `false` makes it
inconsistent, neither the old nor the new formulas hold together. The
hypotheses of `reduce_sound` hold together on the terms of `Instance.lean`
(`Instance.reduce_ok`), so that it is not vacuous.

Three states run `reduce`. `asserted_formulas` runs it when the manager has
sequences (the constructor `asserted_formulas::asserted_formulas` in
`src/solver/assertions/asserted_formulas.cpp` registers it), on a
`base_dependent_expr_state` whose formulas have no dependency
(`asserted_formulas::simplify`), and `simplifier_solver` runs it on its
`dep_expr_state` when it is the simplifier of a solver, as after
`set-simplifier` with `seq-regular` (the `Z3_ADD_SIMPLIFIER` of
`src/ast/simplifiers/seq_regular_simplifier.h`). Their `update`
(`base_dependent_expr_state::update` in
`src/ast/simplifiers/dependent_expr_state.h`, and
`simplifier_solver::dep_expr_state::update` in
`src/solver/simplifier_solver.cpp`) replaces the formula, and makes the
state inconsistent when the new one is `false` (their `check_false`), which
it stays during `reduce`. This is the state of the model. The default tactic
runs it on the state of a tactic (`automatic_seq_regular_tactic`, the first
tactic of `mk_default_tactic` in `src/tactic/portfolio/default_tactic.cpp`),
which the model leaves out.

* `Kept`, `PassOk` and `PassOk.supported` are the contract.
* `install` is the last loop of `reduce`, from a state that is inconsistent
  or not. It keeps to the contract when each result keeps to its formula with
  the dependency that the loop gives it (`install_ok`).
* `Failure` is the kind of a throw of `regular_compiler`: the enum `failure`
  (`failure::unsupported`, `failure::budget`, `failure::canceled`).
* `Pass` is what `reduce` asks of the terms and of the dependencies: the
  oracles of its stages, `m.mk_bool_val` (`bv`), whose `false` is
  `m.mk_false()`, `nullptr` (`nil`) and `mk_join` (`join`). `Pass.Sound` says
  that they are all sound, and that `mk_join` of two `nullptr`s is `nullptr`
  (the first branch of `dependency_manager::mk_join` in
  `src/util/dependency.h`). `Pass.B` is the builders of `compile`, which are
  sound then (`Pass.Sound.B`).
* `Env` is what the model does not compute: the settings, the answer of
  `has_string_terms`, the proofs and the quantifiers, whether the compiler
  built a preimage, the kinds of the throws of `compile` and
  `compile_definitions`, and whether the state is inconsistent before the last
  loop. `Env.last` is the kind of the last of these throws, which the
  `failure::canceled` test of `reduce` reads.
* `joinAll` is the join of the dependencies into `context_dep` and into the
  `dep` of the refutation, which is `nullptr` when they all are
  (`joinAll_nil`). The refutation keeps to the contract, as the formulas do
  not hold together (`refute_ok`).
* `Pass.stage1` is the calls of `prepare_conversions`, of `normalize` in the
  decimal mode and of `retain_shared_conversions` in `reduce`, a phase
  (`stage1_sound`).
* `Pass.compiled` is the calls of `compile` in the second `try` block of
  `reduce`, a phase that sets `contextual` for the call on the conjunction
  (`compiled_sound`).
* `Pass.results` is the second `try` block of `reduce` with its `catch`: the
  results, and whether they are contextual. They are a phase that sets
  `contextual` in the model only when the C++ sets it or no formula has a
  dependency (`results_sound`).
* `Pass.run` is `reduce` from the loop that fills `context_dep` to its end,
  with `none` when `reduce` returns before it changes a formula, and
  `Pass.reduce` is `reduce()`. They keep to the contract (`run_sound`,
  `reduce_sound`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`, the counters of the statistics,
  `finite`, the count of the definitions and the watch.
* The settings, `has_string_terms`, which also answers `false` when the
  manager is canceled (its `m.inc()` test), `proofs_enabled()`,
  `has_quantifiers()`, the count `m_preimages`, the kinds of the throws and
  whether the state is inconsistent before the last loop are free (`Env`), and
  the theorems hold whatever they are.
* `mk_join` is trusted only to give `nullptr` for two `nullptr`s.
* The state of the default tactic (`dependent_expr_state_tactic` in
  `src/tactic/dependent_expr_state_tactic.h`) ignores `update` once it is
  inconsistent (`dependent_expr_state_tactic::update`), and else calls
  `update` of its `goal` (`goal::update`, with `goal::quick_process` and
  `goal::push_back`, in `src/tactic/goal.cpp`). That one puts the first part
  of the new formula in place and appends the others, where the parts are
  those of a conjunction or of a negated disjunction. When the first part is
  `false`, it keeps the old formula and appends the new one instead. It
  drops an appended `true`, and becomes the single formula `false` when it
  appends `false`. This keeps what the formulas mean and what their
  dependencies say, but not the number of the formulas.
* The loops have no bound in the C++. The model counts their rounds down in
  one `fuel`, and the `none` of a stage stands for a `fuel` that is too small,
  and for a throw of the stage, whose kind, when `reduce` reads it, is in
  `Env`. The throws that are not a `failure` leave `reduce`, and are not in
  the model.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## The contract of a pass -/

section Contract

variable {E σ Ω Δ : Type}

/-- The new formula `n` keeps to its old one `o`, where `J` is the join of
the dependencies of all the old formulas: it has the dependency of `o` and
holds exactly when `o` does, or it has `J`. -/
def Kept (val : E → Val σ Ω) (J : Δ) (o n : E × Δ) : Prop :=
  (n.2 = o.2 ∧ ((val n.1).holds ↔ (val o.1).holds)) ∨ n.2 = J

/-- The contract of a pass that replaces the formulas `olds`, each with its
dependency, by `news`, where `J` is the join of the dependencies of `olds`:
the new formulas hold together exactly when the old ones do, there are as
many of them, and each keeps to its old one. -/
structure PassOk (val : E → Val σ Ω) (J : Δ) (olds news : List (E × Δ)) : Prop where
  iff : AllHold val (olds.map Prod.fst) ↔ AllHold val (news.map Prod.fst)
  length : news.length = olds.length
  kept : ∀ o n, (o, n) ∈ olds.zip news → Kept val J o n

/-- A formula keeps to itself. -/
theorem Kept.refl {val : E → Val σ Ω} {J : Δ} (o : E × Δ) : Kept val J o o :=
  Or.inl ⟨rfl, Iff.rfl⟩

/-- Formulas hold together when the first one does and the others do. -/
theorem allHold_cons {val : E → Val σ Ω} {x : E} {xs : List E} :
    AllHold val (x :: xs) ↔ (val x).holds ∧ AllHold val xs :=
  List.forall_mem_cons

/-- The zip of a list with itself pairs each element with itself. -/
theorem eq_of_mem_zip_self {α : Type} : ∀ {l : List α} {a b : α}, (a, b) ∈ l.zip l → a = b
  | [], _, _, h => by simp at h
  | _ :: _, _, _, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      rfl
    · exact eq_of_mem_zip_self h

/-- Each element of a list has a partner in a list as long. -/
theorem exists_mem_zip_right {α β : Type} :
    ∀ {xs : List α} {ys : List β} {b : β}, ys.length = xs.length → b ∈ ys →
      ∃ a, (a, b) ∈ xs.zip ys
  | _, [], _, _, h => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | x :: _, _ :: _, _, h, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, by rw [List.zip_cons_cons]; exact List.mem_cons_self⟩
    · obtain ⟨a, ha⟩ := exists_mem_zip_right (Nat.succ.inj h) hb
      exact ⟨a, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ ha⟩

/-- When a list maps to the image of another, the two elements of each pair
of their zip have the same image. -/
theorem eq_of_map_eq_of_mem_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, ys.map g = xs.map f → ∀ {a b}, (a, b) ∈ xs.zip ys →
      g b = f a
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, hm, _, _, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hm
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact hm.1
    · exact eq_of_map_eq_of_mem_zip hm.2 h

/-- A pass that changes nothing keeps to the contract. -/
theorem PassOk.refl {val : E → Val σ Ω} {J : Δ} (olds : List (E × Δ)) :
    PassOk val J olds olds where
  iff := Iff.rfl
  length := rfl
  kept o n h := by
    obtain rfl := eq_of_mem_zip_self h
    exact Kept.refl o

/-- The contract keeps what the dependencies say. Let `B d` say that the
assumptions of the dependency `d` hold, so that those of the join `J` give
those of each old dependency. When each old formula holds as soon as the
assumptions of its dependency do, so does each new one. -/
theorem PassOk.supported {val : E → Val σ Ω} {J : Δ} {olds news : List (E × Δ)}
    (hok : PassOk val J olds news) {B : Δ → Prop} (hJ : B J → ∀ o ∈ olds, B o.2)
    (hold : ∀ o ∈ olds, B o.2 → (val o.1).holds) : ∀ n ∈ news, B n.2 → (val n.1).holds := by
  intro n hn hB
  obtain ⟨o, ho⟩ := exists_mem_zip_right hok.length hn
  rcases hok.kept o n ho with ⟨hd, hv⟩ | hd
  · rw [hd] at hB
    exact hv.mpr (hold o (List.of_mem_zip ho).1 hB)
  · rw [hd] at hB
    refine hok.iff.mp (fun x hx => ?_) n.1 (List.mem_map_of_mem hn)
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hx
    exact hold o' ho' (hJ hB o' ho')

/-- The join of the dependencies `ds` from `nil`: `context_dep`, and the
`dep` of the refutation in `seq_regular_simplifier::reduce`. -/
def joinAll (nil : Δ) (join : Δ → Δ → Δ) (ds : List Δ) : Δ :=
  ds.foldl join nil

/-- The join of dependencies that are all `nil` is `nil`, when the join of
`nil` with itself is. -/
theorem joinAll_nil {nil : Δ} {join : Δ → Δ → Δ} (hj : join nil nil = nil) :
    ∀ {ds : List Δ}, (∀ d ∈ ds, d = nil) → joinAll nil join ds = nil
  | [], _ => rfl
  | d :: ds, h => by
    unfold joinAll
    rw [List.foldl_cons, h d List.mem_cons_self, hj]
    exact joinAll_nil hj fun d' hd' => h d' (List.mem_cons_of_mem d hd')

/-- The refutation of `reduce` (its `arithmetic_conflict` branch), which
makes the first formula `f`, which does not hold, with the join `J`, keeps
to the contract when the formulas do not hold together. -/
theorem refute_ok {val : E → Val σ Ω} {J : Δ} {f : E} (hf : ¬ (val f).holds)
    {olds : List (E × Δ)} (hn : ¬ AllHold val (olds.map Prod.fst)) :
    PassOk val J olds ((f, J) :: olds.tail) := by
  cases olds with
  | nil => exact absurd (fun _ h => by simp at h) hn
  | cons o os =>
    refine ⟨⟨fun h => absurd h hn, fun h => absurd (h f List.mem_cons_self) hf⟩, rfl, ?_⟩
    intro o' n hm
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
      exact Or.inr rfl
    · obtain rfl := eq_of_mem_zip_self hm
      exact Kept.refl o'

end Contract

/-! ## The last loop of `reduce` -/

section Install

variable {E σ Ω Δ : Type} [DecidableEq E]

/-- The last loop of `seq_regular_simplifier::reduce` from a state that is
inconsistent or not (`inc`): each formula of `olds` that differs from its
result in `rs` gets the result, with `dep` of its dependency, until a result
`false`, for which `isFalse` holds, makes the state inconsistent
(`check_false`). -/
def install (isFalse : E → Bool) (dep : Δ → Δ) : Bool → List (E × Δ) → List E → List (E × Δ)
  | true, olds, _ => olds
  | false, [], _ => []
  | false, o :: os, [] => o :: os
  | false, o :: os, r :: rs =>
    if r = o.1 then o :: install isFalse dep false os rs
    else (r, dep o.2) :: install isFalse dep (isFalse r) os rs

/-- The loop keeps the number of the formulas. -/
theorem install_length {isFalse : E → Bool} {dep : Δ → Δ} :
    ∀ (inc : Bool) (olds : List (E × Δ)) (rs : List E),
      (install isFalse dep inc olds rs).length = olds.length
  | true, _, _ => by simp only [install]
  | false, [], _ => by simp only [install]
  | false, _ :: _, [] => by simp only [install]
  | false, _ :: os, r :: rs => by
    simp only [install]
    split <;> simp only [List.length_cons, install_length]

/-- Each formula after the loop keeps to its old one, when each result keeps
to its formula with `dep` of the dependency of the formula. -/
theorem install_kept {val : E → Val σ Ω} {J : Δ} {isFalse : E → Bool} {dep : Δ → Δ} :
    ∀ (inc : Bool) (olds : List (E × Δ)) (rs : List E),
      (∀ o r, (o, r) ∈ olds.zip rs → Kept val J o (r, dep o.2)) →
      ∀ o n, (o, n) ∈ olds.zip (install isFalse dep inc olds rs) → Kept val J o n
  | true, _, _, _, o, _, h => by
    simp only [install] at h
    obtain rfl := eq_of_mem_zip_self h
    exact Kept.refl o
  | false, [], _, _, _, _, h => by simp [install] at h
  | false, _ :: _, [], _, o, _, h => by
    simp only [install] at h
    obtain rfl := eq_of_mem_zip_self h
    exact Kept.refl o
  | false, o :: os, r :: rs, hk, o', n, h => by
    have hrest : ∀ o r, (o, r) ∈ os.zip rs → Kept val J o (r, dep o.2) := fun o r hm =>
      hk o r (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm)
    simp only [install] at h
    split at h
    · rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact Kept.refl o
      · exact install_kept false os rs hrest o' n h
    · rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact hk o r (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      · exact install_kept _ os rs hrest o' n h

/-- From a consistent state, the formulas after the loop hold together
exactly when the results do, when a result for which `isFalse` holds does
not hold. -/
theorem install_holds {val : E → Val σ Ω} {isFalse : E → Bool} {dep : Δ → Δ}
    (hf : ∀ r, isFalse r = true → ¬ (val r).holds) :
    ∀ (olds : List (E × Δ)) (rs : List E), rs.length = olds.length →
      (AllHold val ((install isFalse dep false olds rs).map Prod.fst) ↔ AllHold val rs)
  | [], [], _ => by simp only [install, List.map_nil]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | o :: os, r :: rs, h => by
    have hlen : rs.length = os.length := Nat.succ.inj h
    simp only [install]
    split
    · rename_i hr
      rw [List.map_cons, allHold_cons, allHold_cons, ← hr]
      exact and_congr Iff.rfl (install_holds hf os rs hlen)
    · cases hr : isFalse r
      · rw [List.map_cons, allHold_cons, allHold_cons]
        exact and_congr Iff.rfl (install_holds hf os rs hlen)
      · have hn := hf r hr
        rw [List.map_cons, allHold_cons, allHold_cons]
        exact ⟨fun h => absurd h.1 hn, fun h => absurd h.1 hn⟩

/-- The loop keeps to the contract when the results hold together exactly
when the old formulas do, there are as many of them, each keeps to its
formula with `dep` of the dependency of the formula, and a result for which
`isFalse` holds does not hold. -/
theorem install_ok {val : E → Val σ Ω} {J : Δ} {isFalse : E → Bool} {dep : Δ → Δ}
    (hf : ∀ r, isFalse r = true → ¬ (val r).holds) {olds : List (E × Δ)} {rs : List E}
    (hiff : AllHold val (olds.map Prod.fst) ↔ AllHold val rs) (hlen : rs.length = olds.length)
    (hk : ∀ o r, (o, r) ∈ olds.zip rs → Kept val J o (r, dep o.2)) (inc : Bool) :
    PassOk val J olds (install isFalse dep inc olds rs) where
  iff := by
    cases inc
    · exact hiff.trans (install_holds hf olds rs hlen).symm
    · simp only [install]
  length := install_length inc olds rs
  kept := install_kept inc olds rs hk

end Install

/-! ## The pass -/

/-- The kinds of a throw of `regular_compiler` (the enum `failure`). -/
inductive Failure where
  | unsupported
  | budget
  | canceled
  deriving DecidableEq

/-- What `reduce` asks of the terms and of the dependencies `Δ`: the oracles
of its stages, `m.mk_bool_val`, `nullptr` and `mk_join`. -/
structure Pass (E R σ Δ : Type) where
  /-- `th_rewriter` and the order of `guarded` (`Prepare.lean`). -/
  P : POps E
  /-- `m.is_true`, `m.is_false` and the oracles of `arithmetic_conflict`
  (`Conflict.lean`). -/
  C : COps E
  /-- The oracles of the conversions (`Conversions.lean`). -/
  V : VOps E σ
  /-- The oracles of `normalize` (`Normalize.lean`). -/
  N : NOps E R σ
  /-- The oracles of the decimal mode (`Decimal.lean`). -/
  D : DOps E R σ
  /-- The oracles of `bounded_length` and `range` (`LowerScalar.lean`). -/
  S : SOps E
  /-- `m.mk_and` of `retain_shared_conversions` (`Retain.lean`). -/
  K : KOps E
  /-- `is_root_regular`, `has_nonregular_arithmetic`, `is_uninterp_const`
  and `mk_and` (`Compile.lean`). -/
  G : GOps E
  /-- What `translate` reads of the terms (`Atom.lean`). -/
  O : Ops E R σ
  /-- The choices of `translate` (`Translate.lean`). -/
  T : Sched E R
  /-- The regexes and their languages (`Atom.lean`). -/
  A : ReAlg R σ
  /-- The oracles of `preimage` on the regexes (`Dispatch.lean`). -/
  Pre : PreAlg R σ
  /-- The oracles of `preimage` on the terms (`Dispatch.lean`). -/
  Q : PreOps E
  /-- The digits (`Decimal.lean`). -/
  Dg : Digits σ
  /-- `affine` (`Normalize.lean`). -/
  aff : E → Option (AffineForm E)
  /-- `range` (`LowerScalar.lean`). -/
  rg : E → Option ScalarRange
  /-- `bounded_length` (`LowerScalar.lean`). -/
  bl : E → Option Nat
  /-- `m.mk_bool_val`, whose `false` is `m.mk_false()`. -/
  bv : Bool → E
  /-- `nullptr`, the dependency on no assumption. -/
  nil : Δ
  /-- `mk_join` (`dependency_manager::mk_join`, `src/util/dependency.h`). -/
  join : Δ → Δ → Δ

/-- The oracles of `π` agree with the values `val` of the terms, where `vlen`
is the length of the value of a sequence and `lang` the language of a regex:
the oracles of the stages are sound, `Ops` and `NOps` agree on the strings,
`m.mk_bool_val` builds `true` and `false`, and `mk_join` of two `nullptr`s
is `nullptr` (the first branch of `dependency_manager::mk_join`). -/
structure Pass.Sound {E R σ Ω Δ : Type} [DecidableEq σ] (π : Pass E R σ Δ)
    (val : E → Val σ Ω) (vlen : Val σ Ω → Nat) (lang : E → List σ → Prop) : Prop where
  P : π.P.Sound val
  C : π.C.Sound π.N π.Dg val
  V : π.V.Sound π.N π.D π.Dg val lang
  N : π.N.Sound π.A val
  D : π.D.Sound π.N π.A π.Dg val
  S : π.S.Sound π.N val vlen
  K : π.K.Sound val
  G : π.G.Sound val
  O : π.O.Sound π.A (π.N.model val)
  OBool : π.O.BoolSound π.A (π.N.model val)
  A : π.A.Sound
  Pre : π.Pre.Sound π.A
  Q : π.Q.Sound π.N val
  aff : π.N.AffSound val π.aff
  rg : π.N.RangeSound val π.rg
  bl : BoundSound val vlen π.bl
  str : ∀ e, π.O.isStr e = π.N.isStr e
  bv : ∀ b, val (π.bv b) = .prop (b = true)
  join_nil : π.join π.nil π.nil = π.nil

/-- What the model of `reduce` does not compute. Its theorem holds for each
of them. -/
structure Env where
  /-- `seq_regular_simplifier::m_enabled`. -/
  enabled : Bool
  /-- `seq_regular_simplifier::m_automatic`. -/
  automatic : Bool
  /-- Whether `has_string_terms` finds a string term in one of the formulas
  (the `has_strings` loop of `reduce`). -/
  strings : Bool
  /-- `proofs_enabled() || m_fmls.has_quantifiers()` in `reduce`. -/
  skip : Bool
  /-- `m_preimages == preimages_before`: the compiler built no preimage
  during `reduce`. -/
  noPreimage : Bool
  /-- The kind of a throw of `compile`, caught as `why`. -/
  why : Failure
  /-- The kind of a throw of `compile_definitions`, caught as `reason`. -/
  why' : Failure
  /-- `m_fmls.inconsistent()` before the last loop of `reduce`. -/
  inconsistent : Bool

/-- The kind of the last throw of the calls of `compile` and
`compile_definitions` in `reduce`, which its `failure::canceled` test reads:
that of `compile_definitions` when `compile` threw `unsupported`, and that
of `compile` else. -/
def Env.last (env : Env) : Failure :=
  if env.why = .unsupported then env.why' else env.why

namespace Pass

section Defs

variable {E R σ Δ : Type} [DecidableEq E] [DecidableEq σ] (π : Pass E R σ Δ)

/-- The builders of `compile` (`NOps.builders`). -/
def B : Builders E R σ :=
  π.N.builders π.A π.Pre π.Q π.aff π.bv

/-- `prepare_conversions` and the decimal stage of `reduce` on the formulas
`fs`: `decimals`, and whether `prepare_conversions` set `contextual`, with
`none` for a throw. -/
def stage1 (fuel : Nat) (fs : List E) : Option (List E × Bool) :=
  (π.P.prepareConversions π.C π.V π.N π.D π.S π.Dg π.aff π.rg π.bl fuel fs).bind fun p =>
    (π.K.decimalStage π.N π.C π.D π.A π.Dg π.aff fuel p.1).map fun ds => (ds, p.2)

/-- The calls of `compile` in the second `try` block of `reduce` on
`decimals`: on each of them when they are `labeled`, and else on their
conjunction, with `true` for each other formula, with `none` for a throw.
The calls share the cache `normalized`, which is empty before them, as only
`compile` fills it (its call of `regular_compiler::normalize`). -/
def compiled (fuel : Nat) (labeled : Bool) (decimals : List E) : Option (List E) :=
  if labeled then π.G.compileAll π.N π.O π.A π.B π.T π.aff fuel (fun _ => none) decimals
  else π.G.compileJoint π.N π.O π.A π.B π.T π.aff fuel (fun _ => none) decimals

/-- The second `try` block of `reduce` and its `catch` on `decimals`, with
`labeled`, `decimal_changed` (`changed`) and `contextual` (`ctx`): the
results and whether they are contextual, with `none` when `reduce`
stops. -/
def results (env : Env) (fuel : Nat) (labeled changed ctx : Bool) (decimals : List E) :
    Option (List E × Bool) :=
  match π.compiled fuel labeled decimals with
  | some rs =>
    if labeled = false ∧ rs.head? = some (π.G.mkAnd decimals) ∧ changed = false then none
    else some (rs, ctx)
  | none =>
    match (if env.why = .unsupported then π.G.recover π.N π.O π.A π.B π.T π.aff fuel decimals
      else none) with
    | some rs => some (rs, true)
    | none => if changed = false ∨ env.last = .canceled then none else some (decimals, ctx)

end Defs

section Run

variable {E R σ Δ : Type} [DecidableEq E] [DecidableEq σ] [DecidableEq Δ] (π : Pass E R σ Δ)

/-- `reduce` from the loop that fills `context_dep` to its end, on the
formulas `olds`, each with its dependency: the formulas after it, with
`none` when `reduce` stops and leaves them alone. -/
def run (env : Env) (fuel : Nat) (olds : List (E × Δ)) : Option (List (E × Δ)) :=
  (π.C.arithConflict π.N π.D π.aff π.rg fuel (olds.map Prod.fst)).bind fun refuted =>
    if refuted then some ((π.bv false, joinAll π.nil π.join (olds.map Prod.snd)) :: olds.tail)
    else
      (π.stage1 fuel (olds.map Prod.fst)).bind fun p =>
        (π.results env fuel (olds.any fun o => decide (o.2 ≠ π.nil))
            (!decide (p.1 = olds.map Prod.fst)) p.2 p.1).bind fun q =>
          if env.automatic = true ∧ p.1 = olds.map Prod.fst ∧ env.noPreimage = true ∧
              (q.1.all fun r => (π.C.bool? r).isSome) = false then none
          else
            some (install (fun r => decide (π.C.bool? r = some false))
              (fun d => if q.2 then joinAll π.nil π.join (olds.map Prod.snd) else d)
              env.inconsistent olds q.1)

/-- `seq_regular_simplifier::reduce` on the formulas `olds` from `qhead()`
to `qtail()`, each with its dependency: the formulas after it. -/
def reduce (env : Env) (fuel : Nat) (olds : List (E × Δ)) : List (E × Δ) :=
  if env.enabled = false ∨ olds = [] ∨ (env.automatic = true ∧ env.strings = false) ∨
      env.skip = true then olds
  else (π.run env fuel olds).getD olds

end Run

section Proofs

variable {E R σ Ω Δ : Type} [DecidableEq E] [DecidableEq σ] {π : Pass E R σ Δ}
  {val : E → Val σ Ω} {vlen : Val σ Ω → Nat} {lang : E → List σ → Prop}

/-- The builders of `compile` are sound. -/
theorem Sound.B (h : π.Sound val vlen lang) : π.B.Sound π.O π.A (π.N.model val) :=
  NOps.builders_sound h.N h.A h.Pre h.Q h.aff h.str h.bv

/-- `prepare_conversions` and the decimal stage are a phase. -/
theorem stage1_sound (h : π.Sound val vlen lang) {fuel : Nat} {fs ds : List E} {ctx : Bool}
    (hs : π.stage1 fuel fs = some (ds, ctx)) : Rewrites val fs ds ctx := by
  unfold stage1 at hs
  obtain ⟨⟨ps, c⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨ds', hd, hs⟩ := Option.map_eq_some_iff.mp hs
  cases hs
  simpa only [Bool.or_false] using
    (POps.prepareConversions_sound h.P h.S h.N h.C h.D h.V h.aff h.rg h.bl hp).trans
      (KOps.decimalStage_sound h.N h.A h.D h.aff h.K hd)

/-- The calls of `compile` are a phase, which sets `contextual` for the call
on the conjunction. -/
theorem compiled_sound (h : π.Sound val vlen lang) {fuel : Nat} {labeled : Bool}
    {decimals rs : List E} (hc : π.compiled fuel labeled decimals = some rs) :
    Rewrites val decimals rs !labeled := by
  unfold compiled at hc
  cases labeled
  · exact GOps.compileJoint_sound h.G h.N h.A h.aff h.O h.OBool h.B CacheSound.empty hc
  · exact GOps.compileAll_sound h.N h.A h.aff h.O h.OBool h.B CacheSound.empty hc

/-- The second `try` block of `reduce` and its `catch` are a phase, which
sets `contextual` in the model only when the C++ sets it or no formula has
a dependency. -/
theorem results_sound (h : π.Sound val vlen lang) {env : Env} {fuel : Nat}
    {labeled changed ctx ctx' : Bool} {decimals rs : List E}
    (hr : π.results env fuel labeled changed ctx decimals = some (rs, ctx')) :
    ∃ c, Rewrites val decimals rs c ∧ (ctx = true → ctx' = true) ∧
      (c = true → ctx' = true ∨ labeled = false) := by
  unfold results at hr
  split at hr
  · rename_i rs' hc
    split at hr
    · cases hr
    · cases hr
      exact ⟨!labeled, compiled_sound h hc, id, fun hl => Or.inr (by simpa using hl)⟩
  · split at hr
    · rename_i rs' hc
      cases hr
      split at hc
      · exact ⟨true, GOps.recover_sound h.G h.N h.A h.aff h.O h.OBool h.B hc, fun _ => rfl,
          fun _ => Or.inl rfl⟩
      · cases hc
    · split at hr
      · cases hr
      · cases hr
        exact ⟨false, Rewrites.refl decimals, id, fun h => nomatch h⟩

/-- `reduce` from the loop that fills `context_dep` keeps to the
contract. -/
theorem run_sound [DecidableEq Δ] (h : π.Sound val vlen lang) {env : Env} {fuel : Nat}
    {olds news : List (E × Δ)} (hrun : π.run env fuel olds = some news) :
    PassOk val (joinAll π.nil π.join (olds.map Prod.snd)) olds news := by
  unfold run at hrun
  obtain ⟨refuted, hc, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  split at hrun
  · rename_i hr
    cases hrun
    subst hr
    refine refute_ok ?_ (COps.arithConflict_sound h.N h.C h.D h.aff h.rg hc)
    rw [h.bv false]
    exact Bool.false_ne_true
  · obtain ⟨⟨ds, ctx⟩, hs, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨rs, ctx'⟩, hr, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    split at hrun
    · cases hrun
    · cases hrun
      obtain ⟨c, hrw, hctx, hc'⟩ := results_sound h hr
      have h1 := (stage1_sound h hs).trans hrw
      refine install_ok (fun r hf hv => ?_) h1.iff (by rw [h1.length, List.length_map])
        (fun o r hm => ?_) _
      · rw [h.C.bool_val (of_decide_eq_true hf)] at hv
        exact Bool.false_ne_true hv
      · cases ctx'
        · cases hk : ctx || c
          · have hp := h1.plain hk
            rw [List.map_map] at hp
            exact Or.inl ⟨rfl, (eq_of_map_eq_of_mem_zip hp hm).to_iff⟩
          · have hl : (olds.any fun o => decide (o.2 ≠ π.nil)) = false := by
              rcases Bool.or_eq_true_iff.mp hk with hk | hk
              · exact absurd (hctx hk) Bool.false_ne_true
              · exact (hc' hk).resolve_left Bool.false_ne_true
            have hnil : ∀ o ∈ olds, o.2 = π.nil := fun o ho => by
              simpa using List.any_eq_false.mp hl o ho
            have hJ : joinAll π.nil π.join (olds.map Prod.snd) = π.nil :=
              joinAll_nil h.join_nil fun d hd => by
                obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hd
                exact hnil o' ho'
            refine Or.inr ?_
            show o.2 = _
            rw [hJ, hnil o (List.of_mem_zip hm).1]
        · exact Or.inr rfl

/-- `reduce()` keeps to the contract of a pass. -/
theorem reduce_sound [DecidableEq Δ] (h : π.Sound val vlen lang) (env : Env) (fuel : Nat)
    (olds : List (E × Δ)) :
    PassOk val (joinAll π.nil π.join (olds.map Prod.snd)) olds (π.reduce env fuel olds) := by
  unfold reduce
  split
  · exact PassOk.refl olds
  · cases hrun : π.run env fuel olds with
    | none => exact PassOk.refl olds
    | some news => exact run_sound h hrun

end Proofs

end Pass

end Z3SeqProofs.SeqRegular.Compiler
