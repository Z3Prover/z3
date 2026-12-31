import Z3SeqProofs.NSeq.LightAntimirov
import Z3SeqProofs.NSeq.Word

/-!
# Constraints, dependencies and skolems

A search node of the nseq solver holds atomic facts in its facets: word
equations and disequations (`seq_eq_facet.h`), memberships of a token list
in a view (`str_mem`, `seq_mem_facet.h`), and arithmetic and character
facts in the solver facet. Each fact carries a dependency
(`eq_tree::dep_tracker`): the input literals it was derived from.

This module fixes the semantics that the rule lemmas build on.

* `View α m` is a view in mode `m` (the abstract of `seq_view.h`). A
  membership view `memb q` holds of a value `u` iff `u ∈ L(q)`, in either
  mode (`View.holds_memb`). A reach view `reach q t` holds iff `u` drives
  `q` to `t`: along the first-match run (`ReachB`) in Brzozowski mode,
  along some run (`ReachA`) in light-Antimirov mode. The mem facet steps
  its views in Brzozowski mode (its `view_witness`, `mem_facet::m_vw`, is
  built with `transition_mode::brzozowski_tm`), so `Cstr.mem` takes a
  `View α .brz`. The convention of `seq_view.h` for reach views is a
  typing invariant.
* `Transitions` holds the cofactor functions of both modes. They are
  cached per regex and fixed for a solve. `z3Transitions` is the
  solver's choice, and it meets `Transitions.Contract`.
* `Cstr` and `Cstr.Holds` are the atomic facts. Arithmetic is an opaque
  predicate, with smart constructors for the length atoms that rules
  generate.
* `DFact` is a fact with its dependency. `WalkInv` is the invariant of the
  walk argument: under a valuation that satisfies the final dependency `D`,
  every fact whose dependency lies in `D` holds. Propagation (O1,
  `WalkInv.derive`), entering a branch of an exhaustive split (O2,
  `WalkInv.split`) and substitution (`walkInv_substFacts`) keep it, so a
  conflict (O3) on facts with dependencies in `D` is impossible
  (`WalkInv.conflict`).
* Substitution is `broadcast_subst` (`seq_eq_facet.cpp`). Every sink facet
  (`subst_sink_i`) rewrites the facts in which the token occurs
  (`subst_in_trailed`) and joins the substitution's dependency into theirs
  (`eq_facet::apply_subst`, `deq_facet::apply_subst`,
  `mem_facet::apply_subst`); then a length equation is added. A branch of
  `word_eq_split` substitutes and adds a guard, both under the branch's
  dependency (`word_eq_split::iterator::next`).
* `SatDeps` and `unsat_of_core` treat dependencies as finite literal sets.
* `Skolem` is a fresh symbol. Fresh symbols are memoized per (caller,
  arguments) for the whole solve (`ambient_context_i::mk_fresh_var`). Each
  gets a definitional value, and any valuation extends to one that meets
  every definition without changing the base variables (`exists_skExt`,
  `satDeps_skExt`). `Skolem.ofStr`, `Skolem.ofCh` and `Skolem.ofInt` build
  string, character and integer skolems from a definitional value. A table
  with distinct symbols that no definition reads is well-ordered
  (`skWellOrdered_of_nodup`).

Modelling choices:

* Dropping a fact (a solved or deactivated constraint) keeps the invariant
  (`WalkInv.mono`).
* The C++ joins the substitution's dependency into a touched fact only
  when it is not null. A null dependency is empty, so this is the same as
  always joining. The mem facet replaces a touched membership (remove, then
  add) instead of updating it in place; the resulting facts are the same.
* `substFacts` always adds the length equation; the C++ adds it only for
  sequence-sorted tokens. It holds whenever the substitution is justified,
  so this is harmless.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## Views -/

/-- The transition mode of the engine that produced a view
(`seq::transition_mode`). -/
inductive Mode where
  | brz
  | lant
  deriving DecidableEq, Repr

/-- A view `View(q, t)` in mode `m` (the abstract of `seq_view.h`): `memb q`
is a membership view (no target), `reach q t` a reach view. The mode is a
phantom index: a reach view is read with the transitions of its own mode. -/
inductive View (α : Type) (m : Mode) where
  | memb (q : RE α)
  | reach (q t : RE α)
  deriving DecidableEq

/-- The cofactor functions of the two modes: `derivative_cofactors`, and
its light-Antimirov post-processing. -/
structure Transitions (α : Type) where
  brz : RE α → List (α × RE α)
  lant : RE α → List (α × RE α)

/-! ## Constraints -/

/-- An atomic fact of a search node. -/
inductive Cstr (α σ S C I : Type) where
  /-- A word equation (`eq_facet`). -/
  | eq (u w : Word σ S C)
  /-- A word disequation (`deq_facet`). -/
  | neq (u w : Word σ S C)
  /-- A membership of a token list in a stored view (`str_mem`). -/
  | mem (w : Word σ S C) (v : View α .brz)
  /-- An arithmetic fact, as an opaque predicate. -/
  | ari (p : Asg σ S C I → Prop)
  /-- A character equality. -/
  | chEq (c d : CharTerm σ C)
  /-- A character disequality. -/
  | chNe (c d : CharTerm σ C)

/-- The length of a word's value. -/
def lenW (V : Asg σ S C I) (w : Word σ S C) : Nat := (evalW V w).length

namespace Cstr

/-- `len(u) = len(w)`. -/
def lenEq (u w : Word σ S C) : Cstr α σ S C I := .ari fun V => lenW V u = lenW V w

/-- `len(u) < len(w)`. -/
def lenLt (u w : Word σ S C) : Cstr α σ S C I := .ari fun V => lenW V u < lenW V w

/-- `0 < len(w)`. -/
def lenPos (w : Word σ S C) : Cstr α σ S C I := .ari fun V => 0 < lenW V w

/-- `len(w) ≤ k`. -/
def lenLe (w : Word σ S C) (k : Nat) : Cstr α σ S C I := .ari fun V => lenW V w ≤ k

/-- `k ≤ len(w)`. -/
def lenGe (w : Word σ S C) (k : Nat) : Cstr α σ S C I := .ari fun V => k ≤ lenW V w

/-- The tokens of a fact: where a substitution can rewrite it. -/
def toks : Cstr α σ S C I → Word σ S C
  | .eq u w | .neq u w => u ++ w
  | .mem w _ => w
  | .ari _ | .chEq _ _ | .chNe _ _ => []

end Cstr

/-- A fact with its dependency, the input literals it rests on (`m_dep`).
A join of dependencies is an append. -/
structure DFact (α σ S C I Λ : Type) where
  cstr : Cstr α σ S C I
  dep : List Λ

/-- A branch of a split: an optional substitution `x := r`, broadcast to
every facet, and facts to add. All of them carry the branch's dependency
(`word_eq_split::iterator::next`). -/
structure Branch (α σ S C I : Type) where
  subst : Option (Tok σ S C × Word σ S C)
  adds : List (Cstr α σ S C I)

/-- The equation `x = r` that justifies a substitution `x := r`. -/
def SubstHolds (V : Asg σ S C I) : Option (Tok σ S C × Word σ S C) → Prop
  | some (x, r) => evalW V r = x.eval V
  | none => True

/-! ## Dependencies -/

/-- `V` satisfies every literal of `D`, where `sem ℓ` is the meaning of the
input literal `ℓ`. -/
def SatDeps (sem : Λ → Asg σ S C I → Prop) (V : Asg σ S C I) (D : List Λ) : Prop :=
  ∀ ℓ ∈ D, sem ℓ V

theorem SatDeps.mono {sem : Λ → Asg σ S C I → Prop} {V : Asg σ S C I} {D D' : List Λ}
    (h : SatDeps sem V D) (hsub : D' ⊆ D) : SatDeps sem V D' :=
  fun ℓ hℓ => h ℓ (hsub hℓ)

theorem satDeps_append {sem : Λ → Asg σ S C I → Prop} {V : Asg σ S C I} {D D' : List Λ} :
    SatDeps sem V (D ++ D') ↔ SatDeps sem V D ∧ SatDeps sem V D' :=
  ⟨fun h => ⟨fun ℓ hℓ => h ℓ (List.mem_append_left _ hℓ),
      fun ℓ hℓ => h ℓ (List.mem_append_right _ hℓ)⟩,
    fun ⟨h₁, h₂⟩ ℓ hℓ => (List.mem_append.mp hℓ).elim (h₁ ℓ) (h₂ ℓ)⟩

/-- Core minimization (`minimize_core`, the core of `seq::monadic`): a core
inside `D` that no valuation satisfies refutes `D`. -/
theorem unsat_of_core {sem : Λ → Asg σ S C I → Prop} {core D : List Λ} (hcore : core ⊆ D)
    (h : ∀ V, ¬SatDeps sem V core) (V : Asg σ S C I) : ¬SatDeps sem V D :=
  fun hD => h V (hD.mono hcore)

/-! ## Substitution -/

section Subst
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `apply_subst` on one fact. The eq, deq and mem facets rewrite their
token lists; the solver facet is not a sink. -/
def Cstr.subst (x : Tok σ S C) (r : Word σ S C) : Cstr α σ S C I → Cstr α σ S C I
  | .eq u w => .eq (substW x r u) (substW x r w)
  | .neq u w => .neq (substW x r u) (substW x r w)
  | .mem w v => .mem (substW x r w) v
  | .ari p => .ari p
  | .chEq c d => .chEq c d
  | .chNe c d => .chNe c d

theorem Cstr.subst_of_not_mem (x : Tok σ S C) (r : Word σ S C) {c : Cstr α σ S C I}
    (h : x ∉ c.toks) : c.subst x r = c := by
  cases c with
  | eq u w =>
    have h' : x ∉ u ++ w := h
    rw [List.mem_append, not_or] at h'
    show Cstr.eq (substW x r u) (substW x r w) = .eq u w
    rw [substW_of_not_mem x r h'.1, substW_of_not_mem x r h'.2]
  | neq u w =>
    have h' : x ∉ u ++ w := h
    rw [List.mem_append, not_or] at h'
    show Cstr.neq (substW x r u) (substW x r w) = .neq u w
    rw [substW_of_not_mem x r h'.1, substW_of_not_mem x r h'.2]
  | mem w v =>
    have h' : x ∉ w := h
    show Cstr.mem (substW x r w) v = .mem w v
    rw [substW_of_not_mem x r h']
  | ari p => rfl
  | chEq c d => rfl
  | chNe c d => rfl

/-- `apply_subst` on a fact with its dependency: a fact in which the token
occurs is rewritten and its dependency joined with the substitution's; any
other fact is kept as it is. -/
def DFact.subst (x : Tok σ S C) (r : Word σ S C) (d : List Λ) (f : DFact α σ S C I Λ) :
    DFact α σ S C I Λ :=
  if x ∈ f.cstr.toks then ⟨f.cstr.subst x r, f.dep ++ d⟩ else f

/-- `broadcast_subst` of `x := r` with dependency `d`: the length equation
`len(x) = len(r)`, and every fact rewritten. -/
def substFacts (x : Tok σ S C) (r : Word σ S C) (d : List Λ) (fs : List (DFact α σ S C I Λ)) :
    List (DFact α σ S C I Λ) :=
  ⟨.lenEq [x] r, d⟩ :: fs.map (DFact.subst x r d)

/-- The facts after a branch's substitution, if it has one. -/
def Branch.rest (d : List Λ) (fs : List (DFact α σ S C I Λ)) :
    Option (Tok σ S C × Word σ S C) → List (DFact α σ S C I Λ)
  | some (x, r) => substFacts x r d fs
  | none => fs

/-- Entering a branch with dependency `d`: substitute, then add the
branch's facts. -/
def Branch.apply (b : Branch α σ S C I) (d : List Λ) (fs : List (DFact α σ S C I Λ)) :
    List (DFact α σ S C I Λ) :=
  b.adds.map (fun c => DFact.mk c d) ++ Branch.rest d fs b.subst

end Subst

/-! ## Semantics and the walk invariant -/

section Semantics
variable [EBA α σ]

/-- The value `u` satisfies a view: a membership view in either mode, a
reach view along the transitions of its mode. -/
def View.Holds (T : Transitions α) {m : Mode} (v : View α m) (u : List σ) : Prop :=
  match m, v with
  | _, .memb q => L q u
  | .brz, .reach q t => ReachB T.brz q u t
  | .lant, .reach q t => ReachA T.lant q u t

/-- A membership view means the same in both modes. -/
theorem View.holds_memb (T : Transitions α) {m : Mode} (q : RE α) (u : List σ) :
    (View.memb q : View α m).Holds T u ↔ L q u := by
  cases m <;> exact Iff.rfl

def Cstr.Holds (T : Transitions α) (V : Asg σ S C I) : Cstr α σ S C I → Prop
  | .eq u w => evalW V u = evalW V w
  | .neq u w => evalW V u ≠ evalW V w
  | .mem w v => v.Holds T (evalW V w)
  | .ari p => p V
  | .chEq c d => c.eval V = d.eval V
  | .chNe c d => c.eval V ≠ d.eval V

/-- A branch holds: its substitution is justified and its facts hold. Split
exhaustiveness (O2) says that some branch holds whenever the premises of
the split do. -/
def Branch.Holds (T : Transitions α) (V : Asg σ S C I) (b : Branch α σ S C I) : Prop :=
  SubstHolds V b.subst ∧ ∀ c ∈ b.adds, c.Holds T V

/-- What the views need of the transitions: the Brzozowski contract, and
the Antimirov contract for the light-Antimirov cofactors, of which `∅` is
also a sink. -/
structure Transitions.Contract (T : Transitions α) : Prop where
  brz : BrzContract (σ := σ) T.brz
  soundA : CofsSoundA (σ := σ) T.lant
  completeA : CofsCompleteA (σ := σ) T.lant
  botSinkA : BotSink T.lant

/-- The walk invariant: every fact whose dependency lies in `D` holds under
`V`. -/
def WalkInv (T : Transitions α) (V : Asg σ S C I) (D : List Λ)
    (fs : List (DFact α σ S C I Λ)) : Prop :=
  ∀ f ∈ fs, f.dep ⊆ D → f.cstr.Holds T V

/-- Dropping facts keeps the invariant. -/
theorem WalkInv.mono {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs fs' : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (hsub : fs' ⊆ fs) :
    WalkInv T V D fs' :=
  fun f hf => h f (hsub hf)

/-- The root: facts that their own dependency entails, such as the input
facts. -/
theorem walkInv_of_entailed {sem : Λ → Asg σ S C I → Prop} {T : Transitions α}
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)}
    (hfs : ∀ f ∈ fs, SatDeps sem V f.dep → f.cstr.Holds T V) (hD : SatDeps sem V D) :
    WalkInv T V D fs :=
  fun f hf hsub => hfs f hf (hD.mono hsub)

/-- Propagation (O1): a fact concluded from premises of the node keeps the
invariant if its dependency contains theirs. -/
theorem WalkInv.derive {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs ps : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (hps : ps ⊆ fs)
    {c : Cstr α σ S C I} {d : List Λ} (hd : ∀ p ∈ ps, p.dep ⊆ d)
    (hrule : (∀ p ∈ ps, p.cstr.Holds T V) → c.Holds T V) : WalkInv T V D (⟨c, d⟩ :: fs) := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hrule fun p hp => h p (hps hp) (List.Subset.trans (hd p hp) hfD)
  · exact h f hf hfD

/-- Conflict soundness (O3) ends the walk: premises whose dependencies lie
in `D` cannot be refuted. -/
theorem WalkInv.conflict {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs ps : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (hps : ps ⊆ fs)
    (hD : ∀ p ∈ ps, p.dep ⊆ D) (hrule : (∀ p ∈ ps, p.cstr.Holds T V) → False) : False :=
  hrule fun p hp => h p (hps hp) (hD p hp)

end Semantics

section Walk
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]

/-- Under the equation `x = r`, a substitution does not change whether a
fact holds. -/
theorem Cstr.holds_subst (T : Transitions α) {V : Asg σ S C I} {x : Tok σ S C}
    {r : Word σ S C} (h : evalW V r = x.eval V) (c : Cstr α σ S C I) :
    (c.subst x r).Holds T V ↔ c.Holds T V := by
  cases c with
  | eq u w =>
    show evalW V (substW x r u) = evalW V (substW x r w) ↔ evalW V u = evalW V w
    rw [evalW_substW h, evalW_substW h]
  | neq u w =>
    show evalW V (substW x r u) ≠ evalW V (substW x r w) ↔ evalW V u ≠ evalW V w
    rw [evalW_substW h, evalW_substW h]
  | mem w v =>
    show v.Holds T (evalW V (substW x r w)) ↔ v.Holds T (evalW V w)
    rw [evalW_substW h]
  | ari p => exact Iff.rfl
  | chEq c d => exact Iff.rfl
  | chNe c d => exact Iff.rfl

/-- A substitution keeps the invariant if it is justified whenever its
dependency lies in `D`. -/
theorem walkInv_substFacts {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {x : Tok σ S C} {r : Word σ S C}
    {d : List Λ} (hx : d ⊆ D → evalW V r = x.eval V) :
    WalkInv T V D (substFacts x r d fs) := by
  intro f hf hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · show (evalW V [x]).length = (evalW V r).length
    rw [evalW_singleton, hx hfD]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    by_cases hm : x ∈ g.cstr.toks
    · have e : DFact.subst x r d g = ⟨g.cstr.subst x r, g.dep ++ d⟩ := ite_eq_left hm
      rw [e] at hfD ⊢
      have hfD' : g.dep ⊆ D ∧ d ⊆ D := List.append_subset.mp hfD
      exact (Cstr.holds_subst T (hx hfD'.2) g.cstr).mpr (h g hg hfD'.1)
    · have e : DFact.subst x r d g = g := ite_eq_right hm
      rw [e] at hfD ⊢
      exact h g hg hfD

theorem walkInv_rest {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {d : List Λ}
    {s : Option (Tok σ S C × Word σ S C)} (hs : d ⊆ D → SubstHolds V s) :
    WalkInv T V D (Branch.rest d fs s) := by
  rcases s with _ | ⟨x, r⟩
  · exact h
  · exact walkInv_substFacts h hs

/-- Entering a branch keeps the invariant if the branch holds whenever its
dependency lies in `D`. -/
theorem walkInv_apply {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {b : Branch α σ S C I}
    {d : List Λ} (hb : d ⊆ D → b.Holds T V) : WalkInv T V D (b.apply d fs) := by
  intro f hf hfD
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact (hb hfD).2 c hc
  · exact walkInv_rest h (fun hd => (hb hd).1) f hf hfD

/-- Split exhaustiveness (O2): if some branch holds whenever the premises
do, then the walk can enter a branch and keep the invariant. -/
theorem WalkInv.split {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs ps : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (hps : ps ⊆ fs)
    {d : List Λ} (hd : ∀ p ∈ ps, p.dep ⊆ d) (hdD : d ⊆ D) {bs : List (Branch α σ S C I)}
    (hex : (∀ p ∈ ps, p.cstr.Holds T V) → ∃ b ∈ bs, b.Holds T V) :
    ∃ b ∈ bs, WalkInv T V D (b.apply d fs) := by
  obtain ⟨b, hb, hbh⟩ := hex fun p hp => h p (hps hp) (List.Subset.trans (hd p hp) hdD)
  exact ⟨b, hb, walkInv_apply h fun _ => hbh⟩

end Walk

section Z3
variable [EBA α σ] [DecidableEq α] [TotalOrder (RE α)]

/-- The solver's transitions: `derivative_cofactors` (`z3CofsS`) and its
light-Antimirov post-processing (`z3LantCofs`), for one configuration of
the derivative engine. -/
def z3Transitions (cfg : DeriveCfg α) : Transitions α :=
  ⟨z3CofsS (σ := σ) cfg, z3LantCofs (σ := σ) cfg⟩

theorem z3Transitions_contract {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    (z3Transitions (σ := σ) cfg).Contract (σ := σ) :=
  ⟨z3CofsS_contract hcfg, z3LantCofs_soundA hcfg, z3LantCofs_completeA hcfg,
    z3LantCofs_botSink cfg⟩

end Z3

/-! ## Skolems -/

/-- A variable of a valuation. -/
inductive Var (S C I : Type) where
  | str (x : S)
  | ch (x : C)
  | int (x : I)
  deriving DecidableEq, Repr

/-- `V` and `V'` give the variable `v` the same value. -/
def Asg.AgreeOn (V V' : Asg σ S C I) : Var S C I → Prop
  | .str x => V.str x = V'.str x
  | .ch x => V.ch x = V'.ch x
  | .int x => V.int x = V'.int x

theorem Asg.AgreeOn.refl (V : Asg σ S C I) (v : Var S C I) : V.AgreeOn V v := by
  cases v <;> exact rfl

theorem Asg.AgreeOn.symm {V V' : Asg σ S C I} {v : Var S C I} (h : V.AgreeOn V' v) :
    V'.AgreeOn V v := by
  cases v with
  | str x => exact (show V.str x = V'.str x from h).symm
  | ch x => exact (show V.ch x = V'.ch x from h).symm
  | int x => exact (show V.int x = V'.int x from h).symm

theorem Asg.AgreeOn.trans {V₁ V₂ V₃ : Asg σ S C I} {v : Var S C I} (h₁ : V₁.AgreeOn V₂ v)
    (h₂ : V₂.AgreeOn V₃ v) : V₁.AgreeOn V₃ v := by
  cases v with
  | str x => exact (show V₁.str x = V₂.str x from h₁).trans h₂
  | ch x => exact (show V₁.ch x = V₂.ch x from h₁).trans h₂
  | int x => exact (show V₁.int x = V₂.int x from h₁).trans h₂

/-- The variables a character term reads. -/
def CharTerm.vars : CharTerm σ C → List (Var S C I)
  | .lit _ => []
  | .cvar x => [.ch x]

/-- The variables a token reads. -/
def Tok.vars : Tok σ S C → List (Var S C I)
  | .ch c => c.vars
  | .var x => [.str x]

/-- The variables a word reads. -/
def varsW (w : Word σ S C) : List (Var S C I) := w.flatMap Tok.vars

theorem CharTerm.eval_congr_vars {V V' : Asg σ S C I} {c : CharTerm σ C}
    (h : ∀ v ∈ c.vars, V.AgreeOn V' v) : c.eval V = c.eval V' := by
  cases c with
  | lit a => rfl
  | cvar x => exact h (.ch x) (List.mem_singleton_self _)

theorem Tok.eval_congr_vars {V V' : Asg σ S C I} {t : Tok σ S C}
    (h : ∀ v ∈ t.vars, V.AgreeOn V' v) : t.eval V = t.eval V' := by
  cases t with
  | ch c => exact congrArg (fun a => [a]) (CharTerm.eval_congr_vars h)
  | var x => exact h (.str x) (List.mem_singleton_self _)

/-- A word's value depends only on the variables it reads. -/
theorem evalW_congr_vars {V V' : Asg σ S C I} {w : Word σ S C}
    (h : ∀ v ∈ varsW w, V.AgreeOn V' v) : evalW V w = evalW V' w :=
  evalW_congr fun t ht => Tok.eval_congr_vars fun v hv => h v (List.mem_flatMap.mpr ⟨t, ht, hv⟩)

/-- A fresh symbol `seq.fresh(caller, args)` with its definitional meaning:
`set` gives `var` its definitional value, computed from `reads`, and `Def`
says that a valuation does so. -/
structure Skolem (σ S C I : Type) where
  var : Var S C I
  reads : List (Var S C I)
  Def : Asg σ S C I → Prop
  set : Asg σ S C I → Asg σ S C I
  def_set : ∀ V, Def (set V)
  set_agree : ∀ V v, v ≠ var → (set V).AgreeOn V v
  def_local : ∀ V V', V.AgreeOn V' var → (∀ v ∈ reads, V.AgreeOn V' v) → Def V → Def V'

/-- The skolem table, in creation order, oldest first: each symbol is
defined once, and no skolem reads a younger one. -/
def SkWellOrdered (ks : List (Skolem σ S C I)) : Prop :=
  ks.Pairwise fun k k' => k'.var ≠ k.var ∧ k'.var ∉ k.reads

/-- Give every skolem its definitional value, oldest first. -/
def Skolem.extend (ks : List (Skolem σ S C I)) (V : Asg σ S C I) : Asg σ S C I :=
  ks.foldl (fun V k => k.set V) V

/-- `v` is not a symbol of the skolem table. -/
def IsBase (ks : List (Skolem σ S C I)) (v : Var S C I) : Prop :=
  ∀ k ∈ ks, k.var ≠ v

/-- `V` meets every skolem definition. -/
def SkSat (ks : List (Skolem σ S C I)) (V : Asg σ S C I) : Prop :=
  ∀ k ∈ ks, k.Def V

theorem Skolem.extend_agree :
    ∀ (ks : List (Skolem σ S C I)) (V : Asg σ S C I) (v : Var S C I), IsBase ks v →
      (Skolem.extend ks V).AgreeOn V v
  | [], V, v, _ => Asg.AgreeOn.refl V v
  | k :: ks, V, v, hv =>
    (Skolem.extend_agree ks (k.set V) v fun k' hk' => hv k' (List.mem_cons_of_mem _ hk')).trans
      (k.set_agree V v fun he => hv k (List.mem_cons_self ..) he.symm)

theorem Skolem.extend_sat :
    ∀ (ks : List (Skolem σ S C I)), SkWellOrdered ks → ∀ V, SkSat ks (Skolem.extend ks V)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | k :: ks, hw, V => by
    rw [SkWellOrdered, List.pairwise_cons] at hw
    obtain ⟨hk, hw⟩ := hw
    have hdef : k.Def (Skolem.extend ks (k.set V)) :=
      k.def_local (k.set V) _
        (Skolem.extend_agree ks (k.set V) k.var fun k' hk' => (hk k' hk').1).symm
        (fun v hv => (Skolem.extend_agree ks (k.set V) v fun k' hk' he =>
          (hk k' hk').2 (he ▸ hv)).symm)
        (k.def_set V)
    intro k' hk'
    rcases List.mem_cons.mp hk' with he | hk'
    · rw [he]
      exact hdef
    · exact Skolem.extend_sat ks hw (k.set V) k' hk'

/-- Every valuation extends to one that meets every skolem definition and
keeps the base variables. -/
theorem exists_skExt {ks : List (Skolem σ S C I)} (hw : SkWellOrdered ks) (V : Asg σ S C I) :
    ∃ V', SkSat ks V' ∧ ∀ v, IsBase ks v → V'.AgreeOn V v :=
  ⟨Skolem.extend ks V, Skolem.extend_sat ks hw V, Skolem.extend_agree ks V⟩

/-- `P` reads only the variables in `base`. -/
def ReadsOnly (base : Var S C I → Prop) (P : Asg σ S C I → Prop) : Prop :=
  ∀ V V', (∀ v, base v → V.AgreeOn V' v) → P V → P V'

/-- The first step of the walk argument. Input literals do not mention
skolem symbols, so a valuation of the final dependency extends to one that
also meets every skolem definition. -/
theorem satDeps_skExt {ks : List (Skolem σ S C I)} (hw : SkWellOrdered ks)
    {sem : Λ → Asg σ S C I → Prop} {D : List Λ}
    (hlit : ∀ ℓ ∈ D, ReadsOnly (IsBase ks) (sem ℓ)) {V : Asg σ S C I}
    (hD : SatDeps sem V D) : ∃ V', SkSat ks V' ∧ SatDeps sem V' D :=
  ⟨Skolem.extend ks V, Skolem.extend_sat ks hw V,
    fun ℓ hℓ => hlit ℓ hℓ V _ (fun v hv => (Skolem.extend_agree ks V v hv).symm) (hD ℓ hℓ)⟩

theorem SkSat.mono {ks ks' : List (Skolem σ S C I)} {V : Asg σ S C I} (h : SkSat ks V)
    (hsub : ks' ⊆ ks) : SkSat ks' V :=
  fun k hk => h k (hsub hk)

/-- A table with distinct symbols, none of which a definition reads, is
well-ordered in any order. -/
theorem skWellOrdered_of_nodup {ks : List (Skolem σ S C I)} (hnd : (ks.map Skolem.var).Nodup)
    (hreads : ∀ k ∈ ks, ∀ k' ∈ ks, k'.var ∉ k.reads) : SkWellOrdered ks :=
  (List.pairwise_map.mp hnd).imp_of_mem fun hk hk' hne => ⟨Ne.symm hne, hreads _ hk _ hk'⟩

/-- Younger skolems can join a well-ordered table if their symbols are
fresh: no older skolem has or reads one of them. -/
theorem SkWellOrdered.append {ks ks' : List (Skolem σ S C I)} (h : SkWellOrdered ks)
    (h' : SkWellOrdered ks')
    (hfresh : ∀ k ∈ ks, ∀ k' ∈ ks', k'.var ≠ k.var ∧ k'.var ∉ k.reads) :
    SkWellOrdered (ks ++ ks') :=
  List.pairwise_append.mpr ⟨h, h', hfresh⟩

section SkolemStr
variable [DecidableEq S]

theorem Asg.setStr_self (V : Asg σ S C I) (x : S) (s : List σ) : (V.setStr x s).str x = s := by
  show (if x = x then s else V.str x) = s
  exact ite_eq_left rfl

theorem Asg.setStr_agree (V : Asg σ S C I) (x : S) (s : List σ) {v : Var S C I}
    (h : v ≠ .str x) : (V.setStr x s).AgreeOn V v := by
  cases v with
  | str y =>
    show (if y = x then s else V.str y) = V.str y
    exact ite_eq_right fun hy => h (congrArg Var.str hy)
  | ch y => exact rfl
  | int y => exact rfl

/-- A string skolem `x` whose definitional value `f` reads only `reads`,
which do not include `x`. -/
def Skolem.ofStr (x : S) (reads : List (Var S C I)) (f : Asg σ S C I → List σ)
    (hx : Var.str x ∉ reads) (hf : ∀ V V', (∀ v ∈ reads, V.AgreeOn V' v) → f V = f V') :
    Skolem σ S C I where
  var := .str x
  reads := reads
  Def V := V.str x = f V
  set V := V.setStr x (f V)
  def_set V := by
    show (V.setStr x (f V)).str x = f (V.setStr x (f V))
    rw [Asg.setStr_self]
    exact (hf (V.setStr x (f V)) V fun v hv =>
      Asg.setStr_agree V x (f V) fun he => hx (he ▸ hv)).symm
  set_agree V _ h := Asg.setStr_agree V x (f V) h
  def_local V V' hxa hr hd := by
    have hd' : V.str x = f V := hd
    have hxa' : V.str x = V'.str x := hxa
    show V'.str x = f V'
    rw [← hxa', hd']
    exact hf V V' hr

end SkolemStr

section SkolemInt
variable [DecidableEq I]

def Asg.setInt (V : Asg σ S C I) (x : I) (n : Int) : Asg σ S C I :=
  { V with int := fun y => if y = x then n else V.int y }

theorem Asg.setInt_self (V : Asg σ S C I) (x : I) (n : Int) : (V.setInt x n).int x = n := by
  show (if x = x then n else V.int x) = n
  exact ite_eq_left rfl

theorem Asg.setInt_agree (V : Asg σ S C I) (x : I) (n : Int) {v : Var S C I}
    (h : v ≠ .int x) : (V.setInt x n).AgreeOn V v := by
  cases v with
  | str y => exact rfl
  | ch y => exact rfl
  | int y =>
    show (if y = x then n else V.int y) = V.int y
    exact ite_eq_right fun hy => h (congrArg Var.int hy)

/-- An integer skolem `x` whose definitional value `f` reads only `reads`,
which do not include `x`. -/
def Skolem.ofInt (x : I) (reads : List (Var S C I)) (f : Asg σ S C I → Int)
    (hx : Var.int x ∉ reads) (hf : ∀ V V', (∀ v ∈ reads, V.AgreeOn V' v) → f V = f V') :
    Skolem σ S C I where
  var := .int x
  reads := reads
  Def V := V.int x = f V
  set V := V.setInt x (f V)
  def_set V := by
    show (V.setInt x (f V)).int x = f (V.setInt x (f V))
    rw [Asg.setInt_self]
    exact (hf (V.setInt x (f V)) V fun v hv =>
      Asg.setInt_agree V x (f V) fun he => hx (he ▸ hv)).symm
  set_agree V _ h := Asg.setInt_agree V x (f V) h
  def_local V V' hxa hr hd := by
    have hd' : V.int x = f V := hd
    have hxa' : V.int x = V'.int x := hxa
    show V'.int x = f V'
    rw [← hxa', hd']
    exact hf V V' hr

end SkolemInt

section SkolemCh
variable [DecidableEq C]

theorem Asg.setCh_self (V : Asg σ S C I) (x : C) (c : σ) : (V.setCh x c).ch x = c := by
  show (if x = x then c else V.ch x) = c
  exact ite_eq_left rfl

theorem Asg.setCh_agree (V : Asg σ S C I) (x : C) (c : σ) {v : Var S C I}
    (h : v ≠ .ch x) : (V.setCh x c).AgreeOn V v := by
  cases v with
  | str y => exact rfl
  | ch y =>
    show (if y = x then c else V.ch y) = V.ch y
    exact ite_eq_right fun hy => h (congrArg Var.ch hy)
  | int y => exact rfl

/-- A character skolem `x` whose definitional value `f` reads only `reads`,
which do not include `x`. -/
def Skolem.ofCh (x : C) (reads : List (Var S C I)) (f : Asg σ S C I → σ)
    (hx : Var.ch x ∉ reads) (hf : ∀ V V', (∀ v ∈ reads, V.AgreeOn V' v) → f V = f V') :
    Skolem σ S C I where
  var := .ch x
  reads := reads
  Def V := V.ch x = f V
  set V := V.setCh x (f V)
  def_set V := by
    show (V.setCh x (f V)).ch x = f (V.setCh x (f V))
    rw [Asg.setCh_self]
    exact (hf (V.setCh x (f V)) V fun v hv =>
      Asg.setCh_agree V x (f V) fun he => hx (he ▸ hv)).symm
  set_agree V _ h := Asg.setCh_agree V x (f V) h
  def_local V V' hxa hr hd := by
    have hd' : V.ch x = f V := hd
    have hxa' : V.ch x = V'.ch x := hxa
    show V'.ch x = f V'
    rw [← hxa', hd']
    exact hf V V' hr

end SkolemCh

/-! ## Examples -/

section Examples

/-- The Nielsen substitution `x₀ := 5·x₁` with dependency `[9]` rewrites
the equation that mentions `x₀`, joining its dependency, and keeps the
membership that does not. -/
example :
    substFacts (α := Nat) (I := Nat) (σ := Nat) (S := Nat) (C := Nat) (.var 0)
        [.ch (.lit 5), .var 1] [9]
        [⟨.eq [.var 0] [.var 2], [1]⟩, ⟨.mem [.var 2] (.memb .eps), [2]⟩] =
      [⟨.lenEq [.var 0] [.ch (.lit 5), .var 1], [9]⟩,
        ⟨.eq [.ch (.lit 5), .var 1] [.var 2], [1, 9]⟩, ⟨.mem [.var 2] (.memb .eps), [2]⟩] :=
  rfl

/-- Entering the branch `x₀ := 5·x₁` with the guard `0 < len(x₁)`: both
carry the branch's dependency. -/
example :
    (Branch.mk (some (.var 0, [.ch (.lit 5), .var 1])) [.lenPos [.var 1]] :
        Branch Nat Nat Nat Nat Nat).apply [9] ([] : List (DFact Nat Nat Nat Nat Nat Nat)) =
      [⟨.lenPos [.var 1], [9]⟩, ⟨.lenEq [.var 0] [.ch (.lit 5), .var 1], [9]⟩] :=
  rfl

end Examples

end Z3SeqProofs.NSeq
