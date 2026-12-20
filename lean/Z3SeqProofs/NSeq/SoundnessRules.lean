import Z3SeqProofs.NSeq.Soundness
import Z3SeqProofs.NSeq.MemRules

/-!
# The rules of the soundness theorem

Apart from the lookup, the obligations that `Soundness.lean` places on the
engine (`NContract`) concern rules. The steps, splits and conflicts of
propagation and of the split loop must be rules of the full invariant
`FullInv`, the node invariant of `EqRules.lean`. And every entry that an
insertion adds must be refuted under the relative invariant `RelInv`, at
the node it is taken at. The two invariants survive the same writes and
differ only in what a rule may read. This module states the rules once,
for every invariant that survives the writes, lifts the rule lemmas of the
other modules to `FullInv`, and gives the reads under which a rule is also
one of `RelInv`.

## Writes

A rule writes a node in two ways: it drops facts, or it enters a branch
(`Node.branch`), which substitutes, pushes the substitution on the log,
and adds facts. An invariant is `Stable` if dropping facts keeps it, and
so does entering a branch that holds whenever its dependency lies in `D`.
Adding a fact (`Stable.cons`) and substituting (`Stable.subst`) are
branches. Both invariants are stable: `fullInv_stable`, and
`relInv_stable` if a substitution never makes an invisible fact visible
(`VisClosed`), since then a visible rewritten fact comes from a visible
one.

## Reads

`Entails ks sem Inv n d P` says that under `Inv` at `n`, the dependency
`d` entails `P`. The generic rules take their premises as entailments and
hold for every stable invariant: `step_drop`, `step_derive`, `step_subst`,
`step_rewriteEq` and `step_rewriteNeq`; `split_of_branches`,
`split_of_exhaustive`, `split_fiveWay` and `split_blockSplit`; and
`conflict_of_entails`. `split_steps` composes a split with a step in each
branch. Every invariant reads the literals of the dependency
(`entails_of_lit`), and that distinct character literals differ
(`entails_litDist`).

* `FullInv` reads every fact (`entails_of_fact`) and the whole log
  (`entails_elim`). `step_elimEq` and `step_elimNeq` rederive two
  eliminations of `EqRules.lean` this way.
* `RelInv T vis base` reads the visible facts (`rel_entails_of_fact`). Its
  log is `pre ++ base`, where `pre` was pushed in the subtree of the node
  the entry is taken at. Write `base` as `mid ++ root`: `root` is the log
  of the root frame, which stays entailed (`RootOK.steps`), and `mid` was
  pushed in between, by the splits and by the propagation of the frames
  they opened. A read through the log is sound if it gives the same result
  without `mid` (`rel_entails_elim`, `rel_step_elimEq`,
  `rel_step_elimNeq`). Adding an invisible fact is free
  (`rel_step_invisible`), since nothing reads it.

So a rule that reads only visible facts, and the log only outside `mid`,
is a rule of both invariants with the same proof (`rel_split_fiveWay`).
K1 (#12027) read an invisible fact, an entailment of the solver facet. K3
reads an entry of `mid` (`K3.read_excluded`). A refutation relative to the
node's own log is one under the full invariant (`refuted_full_of_rel`);
`K3.refuted` and `K3.not_rel` show that the converse fails.

## Visibility

`sigVis` is the visibility of the cache signature. The facets of
equations, disequations, memberships and `str.contains` disequations
contribute (`eq_facet::contributes_to_signature`, and the overrides in
`deq_facet`, `mem_facet` and `ncontains_facet`); the last is not modelled.
The others keep the default false (`facet_i::contributes_to_signature`):
the signature lists only the constraints of contributing facets
(`search_tree::compute_constraints`), and a node with an unsatisfied facet
that does not contribute is not eligible (`search_tree::cache_eligible`).
The `.ari` facts live in the solver facet, such as the length equation of
`broadcast_subst` (`solver_facet_i::add_length_constraint`). So do the
character equations and disequations: `seq-eq-unit` and `seq-deq-char`
add them as assumptions, which go to the solver and the assumption facets
(`ambient_ref::add_assumption`), and `seq-eq-char` adds them to both (in
`word_eq_split::split`). A substitution keeps the kind of a fact, so
`sigVis` is closed under it (`sigVis_closed`).

## Adapters

The rule lemmas of the other modules are stated for the walk invariant,
and lift to `FullInv`: `step_walk` lifts the steps that keep the log,
`conflict_walk` the conflicts, and `split_walk` the splits that do not
substitute. `split_deq`, `split_memSplit`, `split_charSplit` and
`split_decline` lift `WalkInv.deqSplit`, `WalkInv.memSplit`,
`WalkInv.charSplit` and `WalkInv.decline`, and `conflict_memSplit` and
`conflict_charSplit` lift the conflicts of empty splits. The branches of
`word_eq_split` substitute, so `split_fiveWay` and `split_blockSplit`
state them directly. The walk lemmas say nothing of the log or of
visibility, so they do not lift to `RelInv`: a rule of `RelInv` is stated
through `Entails`, which makes its reads explicit.
-/

namespace Z3SeqProofs.NSeq

namespace Soundness

variable {α σ S C I Λ : Type}

/-! ## Entailment -/

/-- Under the invariant `Inv` at the node `n`, the dependency `d` entails
`P`: at every good valuation, if `d` lies in `D`, the invariant gives
`P`. -/
def Entails (ks : List (Skolem σ S C I)) (sem : Λ → Asg σ S C I → Prop)
    (Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop) (n : Node α σ S C I Λ)
    (d : List Λ) (P : Asg σ S C I → Prop) : Prop :=
  ∀ V D, Good ks sem V D → d ⊆ D → Inv V D n → P V

theorem Entails.imp {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {n : Node α σ S C I Λ}
    {d : List Λ} {P Q : Asg σ S C I → Prop} (h : Entails ks sem Inv n d P)
    (hPQ : ∀ V, P V → Q V) : Entails ks sem Inv n d Q :=
  fun V D hG hdD hi => hPQ V (h V D hG hdD hi)

/-- Two entailments give their conjunction under the join of their
dependencies. -/
theorem Entails.join {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {n : Node α σ S C I Λ}
    {d d' : List Λ} {P Q : Asg σ S C I → Prop} (h : Entails ks sem Inv n d P)
    (h' : Entails ks sem Inv n d' Q) : Entails ks sem Inv n (d ++ d') fun V => P V ∧ Q V :=
  fun V D hG hdD hi =>
    ⟨h V D hG (List.append_subset.mp hdD).1 hi, h' V D hG (List.append_subset.mp hdD).2 hi⟩

/-- A literal of the dependency entails its meaning. -/
theorem entails_of_lit {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {n : Node α σ S C I Λ}
    {d : List Λ} {ℓ : Λ} (hℓ : ℓ ∈ d) : Entails ks sem Inv n d (sem ℓ) :=
  fun _ _ hG hdD _ => hG.2 ℓ (hdD hℓ)

/-- Conflict soundness (O3): a dependency that entails `False` is a
conflict. -/
theorem conflict_of_entails {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {n : Node α σ S C I Λ}
    {d : List Λ} (h : Entails ks sem Inv n d fun _ => False) :
    (rules ks sem Inv).Conflict n d :=
  h

/-! ## Writes -/

/-- Entering the branch `b` with the dependency `d`: substitute, push the
substitution on the log, and add the facts of the branch. -/
def Node.branch [DecidableEq σ] [DecidableEq S] [DecidableEq C] (n : Node α σ S C I Λ)
    (d : List Λ) (b : Branch α σ S C I) : Node α σ S C I Λ :=
  ⟨b.apply d n.fs, logPush d n.log b.subst⟩

/-- An invariant that survives the writes of the rules. -/
structure Stable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    (T : Transitions α) (Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop) : Prop where
  /-- Dropping facts keeps the invariant. -/
  drop : ∀ {V : Asg σ S C I} {D : List Λ} {n : Node α σ S C I Λ}
    {fs : List (DFact α σ S C I Λ)}, fs ⊆ n.fs → Inv V D n → Inv V D ⟨fs, n.log⟩
  /-- Entering a branch that holds whenever its dependency lies in `D` keeps
  the invariant. -/
  branch : ∀ {V : Asg σ S C I} {D : List Λ} {n : Node α σ S C I Λ} {d : List Λ}
    {b : Branch α σ S C I}, (d ⊆ D → b.Holds T V) → Inv V D n → Inv V D (n.branch d b)

/-- Adding a fact is a branch without a substitution. -/
theorem Stable.cons [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop}
    (hS : Stable T Inv) {V : Asg σ S C I} {D : List Λ} {n : Node α σ S C I Λ}
    {c : Cstr α σ S C I} {d : List Λ} (hc : d ⊆ D → c.Holds T V) (hi : Inv V D n) :
    Inv V D ⟨⟨c, d⟩ :: n.fs, n.log⟩ :=
  hS.branch (n := n) (d := d) (b := ⟨none, [c]⟩)
    (fun hdD => ⟨trivial, fun c' hc' => by
      rcases List.mem_singleton.mp hc' with rfl
      exact hc hdD⟩) hi

/-- A substitution is a branch without facts. -/
theorem Stable.subst [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop}
    (hS : Stable T Inv) {V : Asg σ S C I} {D : List Λ} {n : Node α σ S C I Λ}
    {x : Tok σ S C} {r : Word σ S C} {d : List Λ} (hx : d ⊆ D → evalW V r = x.eval V)
    (hi : Inv V D n) : Inv V D ⟨substFacts x r d n.fs, ⟨x, r, d⟩ :: n.log⟩ :=
  hS.branch (n := n) (d := d) (b := ⟨some (x, r), []⟩)
    (fun hdD => ⟨hx hdD, fun _ hc => absurd hc List.not_mem_nil⟩) hi

/-! ## The rules of a stable invariant -/

theorem step_drop [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs) :
    (rules ks sem Inv).Step n ⟨fs, n.log⟩ :=
  fun _ _ _ hi => hS.drop hsub hi

/-- Propagation (O1): a fact that its dependency entails may be added. -/
theorem step_derive [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {c : Cstr α σ S C I} {d : List Λ}
    (h : Entails ks sem Inv n d fun V => c.Holds T V) :
    (rules ks sem Inv).Step n ⟨⟨c, d⟩ :: n.fs, n.log⟩ :=
  fun V D hG hi => hS.cons (fun hdD => h V D hG hdD hi) hi

/-- A substitution that its dependency entails may be applied. -/
theorem step_subst [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {x : Tok σ S C} {r : Word σ S C} {d : List Λ}
    (h : Entails ks sem Inv n d fun V => evalW V r = x.eval V) :
    (rules ks sem Inv).Step n ⟨substFacts x r d n.fs, ⟨x, r, d⟩ :: n.log⟩ :=
  fun V D hG hi => hS.subst (fun hdD => h V D hG hdD hi) hi

/-- Rewriting an equation `l = r` that `d` entails: if `dl` entails
`l' = l` and `dr` entails `r' = r`, then `l' = r'` may be added with the
join of the three. -/
theorem step_rewriteEq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {l r l' r' : Word σ S C} {d dl dr : List Λ}
    (he : Entails ks sem Inv n d fun V => evalW V l = evalW V r)
    (hl : Entails ks sem Inv n dl fun V => evalW V l' = evalW V l)
    (hr : Entails ks sem Inv n dr fun V => evalW V r' = evalW V r) :
    (rules ks sem Inv).Step n ⟨⟨.eq l' r', d ++ dl ++ dr⟩ :: n.fs, n.log⟩ :=
  step_derive (c := .eq l' r') hS
    (((he.join hl).join hr).imp fun _ h => h.1.2.trans (h.1.1.trans h.2.symm))

/-- Rewriting a disequation, as `step_rewriteEq`. -/
theorem step_rewriteNeq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {l r l' r' : Word σ S C} {d dl dr : List Λ}
    (he : Entails ks sem Inv n d fun V => evalW V l ≠ evalW V r)
    (hl : Entails ks sem Inv n dl fun V => evalW V l' = evalW V l)
    (hr : Entails ks sem Inv n dr fun V => evalW V r' = evalW V r) :
    (rules ks sem Inv).Step n ⟨⟨.neq l' r', d ++ dl ++ dr⟩ :: n.fs, n.log⟩ :=
  step_derive (c := .neq l' r') hS
    (((he.join hl).join hr).imp fun _ h heq => h.1.1 ((h.1.2.symm.trans heq).trans h.2))

/-- A split followed by a step in each branch is a split. -/
theorem split_steps {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} {n : Node α σ S C I Λ}
    {cs cs' : List (Node α σ S C I Λ)} (h : (rules ks sem Inv).Split n cs)
    (hs : ∀ c ∈ cs, ∃ c' ∈ cs', (rules ks sem Inv).Step c c') :
    (rules ks sem Inv).Split n cs' := by
  intro V D hG hi
  obtain ⟨c, hc, hci⟩ := h V D hG hi
  obtain ⟨c', hc', hs'⟩ := hs c hc
  exact ⟨c', hc', hs' V D hG hci⟩

/-- A split with the dependency `d`, after dropping facts: if `d` lies in
`D`, some branch keeps the invariant. If it does not, every branch does,
since the facts of a branch carry `d`. -/
theorem split_of_branches [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs) {d : List Λ}
    {bs : List (Branch α σ S C I)} (hne : bs ≠ [])
    (h : ∀ V D, Good ks sem V D → d ⊆ D → Inv V D n →
      ∃ b ∈ bs, Inv V D (Node.branch ⟨fs, n.log⟩ d b)) :
    (rules ks sem Inv).Split n (bs.map (Node.branch ⟨fs, n.log⟩ d)) := by
  intro V D hG hi
  rcases Classical.em (d ⊆ D) with hdD | hdD
  · obtain ⟨b, hb, hbi⟩ := h V D hG hdD hi
    exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, hbi⟩
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil bs hne
    exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩,
      hS.branch (fun hd => absurd hd hdD) (hS.drop hsub hi)⟩

/-- Split exhaustiveness (O2): a split whose dependency entails that some
branch holds. -/
theorem split_of_exhaustive [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs) {d : List Λ}
    {bs : List (Branch α σ S C I)} (hne : bs ≠ [])
    (hex : Entails ks sem Inv n d fun V => ∃ b ∈ bs, b.Holds T V) :
    (rules ks sem Inv).Split n (bs.map (Node.branch ⟨fs, n.log⟩ d)) :=
  split_of_branches hS hsub hne fun V D hG hdD hi => by
    obtain ⟨b, hb, hB⟩ := hex V D hG hdD hi
    exact ⟨b, hb, hS.branch (fun _ => hB) (hS.drop hsub hi)⟩

/-- The five-way split of `word_eq_split`, for an equation that `d`
entails, with the skolems of the extensions in the table. -/
theorem split_fiveWay [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {fwd : Bool} {x₁ x₂ y₁ y₂ : S}
    {hy₁ : Var.str y₁ ∉ ([.str x₁, .str x₂] : List (Var S C I))}
    {hy₂ : Var.str y₂ ∉ ([.str x₂, .str x₁] : List (Var S C I))}
    (hk₁ : nielsenSk fwd y₁ x₁ x₂ hy₁ ∈ ks) (hk₂ : nielsenSk fwd y₂ x₂ x₁ hy₂ ∈ ks)
    {L R : Word σ S C} {d : List Λ}
    (he : Entails ks sem Inv n d fun V =>
      evalW V (orient fwd (.var x₁ :: L)) = evalW V (orient fwd (.var x₂ :: R))) :
    (rules ks sem Inv).Split n
      ((fiveWay (α := α) (σ := σ) (C := C) (I := I) fwd x₁ x₂ y₁ y₂).map (Node.branch n d)) :=
  split_of_exhaustive hS (List.Subset.refl _) (List.cons_ne_nil _ _) fun V D hG hdD hi =>
    fiveWay_exhaustive T (nielsenSk_def hk₁ hG.1) (nielsenSk_def hk₂ hG.1) (he V D hG hdD hi)

/-- The block split of `word_eq_split`, for an equation that `d` entails,
with a sound `dist` and the skolem of the extension in the table. -/
theorem split_blockSplit [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop} (hS : Stable T Inv)
    {n : Node α σ S C I Λ} {dist : CharTerm σ C → CharTerm σ C → Bool} {fwd : Bool} {x y : S}
    {blk : List (CharTerm σ C)} {hy : Var.str y ∉ ([.str x] : List (Var S C I))}
    (hk : blockSk fwd blk.length y x hy ∈ ks) {r r' : Word σ S C} {d : List Λ}
    (hdist : Entails ks sem Inv n d fun V => ∀ a b, dist a b = true → a.eval V ≠ b.eval V)
    (he : Entails ks sem Inv n d fun V =>
      evalW V (orient fwd (.var x :: r)) = evalW V (orient fwd (blk.map Tok.ch ++ r'))) :
    (rules ks sem Inv).Split n
      ((blockSplit (α := α) (I := I) dist fwd x y blk r.head?).map (Node.branch n d)) :=
  split_of_exhaustive hS (List.Subset.refl _) (List.cons_ne_nil _ _) fun V D hG hdD hi =>
    blockSplit_exhaustive T (hdist V D hG hdD hi) (blockSk_def hk hG.1) (he V D hG hdD hi)

/-- `are_distinct` on literals is sound under every dependency. -/
theorem entails_litDist [DecidableEq σ] {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {Inv : Asg σ S C I → List Λ → Node α σ S C I Λ → Prop}
    {n : Node α σ S C I Λ} {d : List Λ} :
    Entails ks sem Inv n d fun V =>
      ∀ a b : CharTerm σ C, litDist a b = true → a.eval V ≠ b.eval V :=
  fun V _ _ _ _ => litDist_sound V

/-! ## The full invariant -/

theorem fullInv_stable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    (T : Transitions α) : Stable T (FullInv (σ := σ) (S := S) (C := C) (I := I) (Λ := Λ) T) where
  drop hsub h := h.mono hsub
  branch hb h := h.apply hb (List.Subset.refl _)

/-- The full invariant weakens as `D` shrinks. -/
theorem fullInv_anti [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D D' : List Λ}
    {n : Node α σ S C I Λ} (hD : D ⊆ D') (h : FullInv T V D' n) : FullInv T V D n :=
  ⟨fun f hf hfD => h.walk f hf (List.Subset.trans hfD hD),
    fun e he heD => h.logInv e he (List.Subset.trans heD hD)⟩

/-- `FullInv` reads every fact. -/
theorem entails_of_fact [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {c : Cstr α σ S C I}
    {df d : List Λ} (hf : (⟨c, df⟩ : DFact α σ S C I Λ) ∈ n.fs) (hd : df ⊆ d) :
    Entails ks sem (FullInv T) n d fun V => c.Holds T V :=
  fun _ _ _ hdD hi => hi.walk _ hf (List.Subset.trans hd hdD)

/-- `FullInv` reads the whole log: elimination is sound. -/
theorem entails_elim [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} (k : Nat) (w : Word σ S C) :
    Entails ks sem (FullInv T) n (elim n.log k w).2
      fun V => evalW V (elim n.log k w).1 = evalW V w :=
  fun _ _ _ hdD hi => elim_sound hi.logInv k w hdD

/-- A step of the walk invariant that keeps the log. -/
theorem step_walk [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)}
    (h : ∀ V D, Good ks sem V D → WalkInv T V D n.fs → WalkInv T V D fs) :
    (rules ks sem (FullInv T)).Step n ⟨fs, n.log⟩ :=
  fun V D hG hi => hi.withWalk (h V D hG hi.walk)

/-- A conflict of the walk invariant. -/
theorem conflict_walk [EBA α σ] {T : Transitions α} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {c : List Λ}
    (h : ∀ V D, Good ks sem V D → c ⊆ D → WalkInv T V D n.fs → False) :
    (rules ks sem (FullInv T)).Conflict n c :=
  fun V D hG hc hi => h V D hG hc hi.walk

/-- A split of the walk invariant whose branches do not substitute. -/
theorem split_walk [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs) {d : List Λ}
    {bs : List (Branch α σ S C I)} (hne : bs ≠ []) (hns : ∀ b ∈ bs, b.subst = none)
    (h : ∀ V D, Good ks sem V D → d ⊆ D → WalkInv T V D n.fs →
      ∃ b ∈ bs, WalkInv T V D (b.apply d fs)) :
    (rules ks sem (FullInv T)).Split n (bs.map (Node.branch ⟨fs, n.log⟩ d)) :=
  split_of_branches (fullInv_stable T) hsub hne fun V D hG hdD hi => by
    obtain ⟨b, hb, hw⟩ := h V D hG hdD hi.walk
    refine ⟨b, hb, ?_⟩
    show NodeInv T V D (b.apply d fs) (logPush d n.log b.subst)
    rw [hns b hb]
    exact ⟨hw, hi.logInv⟩

/-- Eliminating an equation through the log (`NodeInv.elimEq`). -/
theorem step_elimEq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} {l r : Word σ S C} {d : List Λ}
    (hf : (⟨.eq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (k : Nat) :
    (rules ks sem (FullInv T)).Step n
      ⟨⟨.eq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteEq (l := l) (r := r) (fullInv_stable T) (entails_of_fact hf (List.Subset.refl _))
    (entails_elim k l) (entails_elim k r)

/-- Eliminating a disequation through the log (`NodeInv.elimNeq`). -/
theorem step_elimNeq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} {l r : Word σ S C} {d : List Λ}
    (hf : (⟨.neq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (k : Nat) :
    (rules ks sem (FullInv T)).Step n
      ⟨⟨.neq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteNeq (l := l) (r := r) (fullInv_stable T) (entails_of_fact hf (List.Subset.refl _))
    (entails_elim k l) (entails_elim k r)

/-! ### Adapters for the splits and conflicts of the other modules -/

/-- `deq_split` (`WalkInv.deqSplit`), with its skolems in the table. -/
theorem split_deq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs)
    {L R : Word σ S C} {d : List Λ} (hf : (⟨.neq L R, d⟩ : DFact α σ S C I Λ) ∈ n.fs)
    {dflt : σ} {w u v : S} {a b : C}
    {hfresh : ∀ x ∈ ([.str w, .ch a, .ch b, .str u, .str v] : List (Var S C I)),
      x ∉ (varsW L ++ varsW R : List (Var S C I))}
    (hks : deqSks dflt L R w a b u v hfresh ⊆ ks) :
    (rules ks sem (FullInv T)).Split n
      ((deqSplit (α := α) (I := I) L R w a b u v).map (Node.branch ⟨fs, n.log⟩ d)) :=
  split_walk hsub (List.cons_ne_nil _ _) (fun _ hb => deqSplit_subst hb)
    fun _ _ hG hdD hw => by
      obtain ⟨br, hbr, hB⟩ := hw.deqSplit hf hdD (deqSks_agrees hks hG.1)
      exact ⟨br, hbr, hB fs hsub⟩

/-- `mem_monadic_split` (`WalkInv.memSplit`), for a run that does not give
up and returns branches. -/
theorem split_memSplit [DecidableEq σ] [DecidableEq S] [DecidableEq C] [DecidableEq α]
    [EBA α σ] {T : Transitions α} (hT : T.Contract (σ := σ)) {O : SplitOracle α σ}
    (hO : O.Sound T) {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs)
    {w : Word σ S C} {v : View α .brz} {d : List Λ}
    (hf : (⟨.mem w v, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (ht : v.target ≠ some .bot)
    {bs : List (SplitBranch α S)} (hrun : Run (memSplit O w v) bs false) (hne : bs ≠ []) :
    (rules ks sem (FullInv T)).Split n
      ((bs.map (SplitBranch.toBranch (σ := σ) (C := C) (I := I))).map
        (Node.branch ⟨fs, n.log⟩ d)) :=
  split_walk hsub (fun h => hne (List.map_eq_nil_iff.mp h))
    (fun _ hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rfl)
    fun _ _ _ hdD hw => by
      obtain ⟨b, hb, hB⟩ := hw.memSplit hT hO hf hdD ht hrun
      exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, hB fs hsub⟩

/-- A run of `mem_monadic_split` that returns no branch is a conflict
(`WalkInv.memSplit_conflict`). -/
theorem conflict_memSplit [DecidableEq α] [EBA α σ] {T : Transitions α}
    (hT : T.Contract (σ := σ)) {O : SplitOracle α σ} (hO : O.Sound T)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ}
    {w : Word σ S C} {v : View α .brz} {d : List Λ}
    (hf : (⟨.mem w v, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (ht : v.target ≠ some .bot)
    (hrun : Run (memSplit O w v) [] false) : (rules ks sem (FullInv T)).Conflict n d :=
  conflict_walk fun _ _ _ hdD hw => hw.memSplit_conflict hT hO hf hdD ht hrun

/-- `mem_char_split` (`WalkInv.charSplit`), for a state with cofactors. -/
theorem split_charSplit [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} (hT : T.Contract (σ := σ))
    {der : Option (RE α) → RE α → σ → Option (RE α)} (hd : DerSound T der)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ}
    {fs : List (DFact α σ S C I Λ)} (hsub : fs ⊆ n.fs) {pre : List σ} {ch : CharTerm σ C}
    {rest : Word σ S C} {v v' : View α .brz} {d : List Λ}
    (hf : (⟨.mem (ofLit pre ++ Tok.ch ch :: rest) v, d⟩ : DFact α σ S C I Λ) ∈ n.fs)
    (ht : v.target ≠ some .bot) (hw : derWord der v pre = some v')
    (hne : T.brz v'.root ≠ []) :
    (rules ks sem (FullInv T)).Split n
      ((charSplit (I := I) T ch rest v').map (Node.branch ⟨fs, n.log⟩ d)) :=
  split_walk hsub (fun h => hne (List.map_eq_nil_iff.mp h))
    (fun _ hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rfl)
    fun _ _ _ hdD hW => by
      obtain ⟨b, hb, hB⟩ := hW.charSplit hT hd hf hdD ht hw
      exact ⟨b, hb, hB fs hsub⟩

/-- A state without cofactors is a conflict (`WalkInv.charSplit_conflict`). -/
theorem conflict_charSplit [EBA α σ] {T : Transitions α} (hT : T.Contract (σ := σ))
    {der : Option (RE α) → RE α → σ → Option (RE α)} (hd : DerSound T der)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ}
    {pre : List σ} {ch : CharTerm σ C} {rest : Word σ S C} {v v' : View α .brz} {d : List Λ}
    (hf : (⟨.mem (ofLit pre ++ Tok.ch ch :: rest) v, d⟩ : DFact α σ S C I Λ) ∈ n.fs)
    (ht : v.target ≠ some .bot) (hw : derWord der v pre = some v')
    (hnil : T.brz v'.root = []) : (rules ks sem (FullInv T)).Conflict n d :=
  conflict_walk fun _ _ _ hdD hW => hW.charSplit_conflict hT hd hf hdD ht hw hnil

/-- The splits of `mem_leaf_split` (`WalkInv.decline`): the second child is
the node unchanged. -/
theorem split_decline [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {n : Node α σ S C I Λ} (d : List Λ) (adds : List (Cstr α σ S C I)) :
    (rules ks sem (FullInv T)).Split n
      (([⟨none, adds⟩, ⟨none, []⟩] : List (Branch α σ S C I)).map (Node.branch n d)) :=
  split_walk (List.Subset.refl _) (List.cons_ne_nil _ _)
    (fun _ hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · rcases List.mem_singleton.mp hb with rfl
        rfl)
    fun _ _ _ _ hw => hw.decline d adds

/-! ## The relative invariant -/

/-- A visibility that a substitution cannot create: a fact is visible if
its rewritten form is. -/
def VisClosed [DecidableEq σ] [DecidableEq S] [DecidableEq C] (vis : Cstr α σ S C I → Prop) :
    Prop :=
  ∀ (x : Tok σ S C) (r : Word σ S C) (c : Cstr α σ S C I), vis (c.subst x r) → vis c

/-- The facts that contribute to the cache signature: equations,
disequations and memberships. -/
def sigVis : Cstr α σ S C I → Prop
  | .eq _ _ | .neq _ _ | .mem _ _ => True
  | .ari _ | .chEq _ _ | .chNe _ _ => False

theorem sigVis_closed [DecidableEq σ] [DecidableEq S] [DecidableEq C] :
    VisClosed (sigVis (α := α) (σ := σ) (S := S) (C := C) (I := I)) := by
  intro x r c hv
  cases c <;> exact hv

/-- `walkInv_substFacts` for the visible facts. -/
theorem visWalk_substFacts [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : VisWalk T vis V D fs)
    {x : Tok σ S C} {r : Word σ S C} {d : List Λ} (hx : d ⊆ D → evalW V r = x.eval V) :
    VisWalk T vis V D (substFacts x r d fs) := by
  intro f hf hv hfD
  rcases List.mem_cons.mp hf with rfl | hf
  · show (evalW V [x]).length = (evalW V r).length
    rw [evalW_singleton, hx hfD]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    by_cases hm : x ∈ g.cstr.toks
    · have e : DFact.subst x r d g = ⟨g.cstr.subst x r, g.dep ++ d⟩ := ite_eq_left hm
      rw [e] at hv hfD ⊢
      have hfD' : g.dep ⊆ D ∧ d ⊆ D := List.append_subset.mp hfD
      exact (Cstr.holds_subst T (hx hfD'.2) g.cstr).mpr (h g hg (hvis x r g.cstr hv) hfD'.1)
    · have e : DFact.subst x r d g = g := ite_eq_right hm
      rw [e] at hv hfD ⊢
      exact h g hg hv hfD

theorem visWalk_rest [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : VisWalk T vis V D fs)
    {d : List Λ} {s : Option (Tok σ S C × Word σ S C)} (hs : d ⊆ D → SubstHolds V s) :
    VisWalk T vis V D (Branch.rest d fs s) := by
  rcases s with _ | ⟨x, r⟩
  · exact h
  · exact visWalk_substFacts hvis h hs

/-- `walkInv_apply` for the visible facts. -/
theorem visWalk_apply [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : VisWalk T vis V D fs)
    {b : Branch α σ S C I} {d : List Λ} (hb : d ⊆ D → b.Holds T V) :
    VisWalk T vis V D (b.apply d fs) := by
  intro f hf hv hfD
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact (hb hfD).2 c hc
  · exact visWalk_rest hvis h (fun hd => (hb hd).1) f hf hv hfD

theorem logPush_append (d : List Λ) (pre base : List (SubstEntry σ S C Λ))
    (s : Option (Tok σ S C × Word σ S C)) :
    logPush d (pre ++ base) s = logPush d pre s ++ base := by
  rcases s with _ | ⟨x, r⟩ <;> rfl

theorem logInv_append {V : Asg σ S C I} {D : List Λ} {l l' : List (SubstEntry σ S C Λ)}
    (h : LogInv V D l) (h' : LogInv V D l') : LogInv V D (l ++ l') :=
  fun e he => (List.mem_append.mp he).elim (h e) (h' e)

theorem relInv_branch [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {base : List (SubstEntry σ S C Λ)} {V : Asg σ S C I} {D : List Λ} {n : Node α σ S C I Λ}
    {d : List Λ} {b : Branch α σ S C I} (hb : d ⊆ D → b.Holds T V)
    (h : RelInv T vis base V D n) : RelInv T vis base V D (n.branch d b) := by
  obtain ⟨hw, pre, hl, hp⟩ := h
  refine ⟨visWalk_apply hvis hw hb, logPush d pre b.subst, ?_, hp.rest fun hdD => (hb hdD).1⟩
  show logPush d n.log b.subst = logPush d pre b.subst ++ base
  rw [hl, logPush_append]

theorem relInv_stable [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    (T : Transitions α) {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    (base : List (SubstEntry σ S C Λ)) : Stable T (RelInv T vis base) where
  drop hsub h := ⟨fun f hf => h.1 f (hsub hf), h.2⟩
  branch hb h := relInv_branch hvis hb h

/-- `RelInv` reads the visible facts. -/
theorem rel_entails_of_fact [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {base : List (SubstEntry σ S C Λ)} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {c : Cstr α σ S C I}
    {df d : List Λ} (hf : (⟨c, df⟩ : DFact α σ S C I Λ) ∈ n.fs) (hv : vis c) (hd : df ⊆ d) :
    Entails ks sem (RelInv T vis base) n d fun V => c.Holds T V :=
  fun _ _ _ hdD hi => hi.1 _ hf hv (List.Subset.trans hd hdD)

/-- Adding an invisible fact keeps `RelInv`, whatever its dependency. -/
theorem rel_step_invisible [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {base : List (SubstEntry σ S C Λ)} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {c : Cstr α σ S C I}
    (hc : ¬vis c) (d : List Λ) :
    (rules ks sem (RelInv T vis base)).Step n ⟨⟨c, d⟩ :: n.fs, n.log⟩ := by
  intro _ _ _ hi
  refine ⟨fun f hf hv hfD => ?_, hi.2⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact absurd hv hc
  · exact hi.1 f hf hv hfD

/-- Under `RelInv` with the base `mid ++ root`, the entries above `mid`
hold, and so do those of an entailed `root`. -/
theorem relInv_logInv [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {pre mid root : List (SubstEntry σ S C Λ)} (hroot : EntailedLog ks sem root)
    {n : Node α σ S C I Λ} (hpre : n.log = pre ++ (mid ++ root)) {V : Asg σ S C I}
    {D : List Λ} (hG : Good ks sem V D) (h : RelInv T vis (mid ++ root) V D n) :
    LogInv V D (pre ++ root) := by
  obtain ⟨-, pre', hl, hp⟩ := h
  obtain rfl : pre' = pre := List.append_cancel_right (hl.symm.trans hpre)
  exact logInv_append hp (hroot.logInv hG)

/-- `RelInv` reads the log outside `mid`: an elimination is sound if it
gives the same result without `mid`. -/
theorem rel_entails_elim [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {pre mid root : List (SubstEntry σ S C Λ)}
    (hroot : EntailedLog ks sem root) {n : Node α σ S C I Λ}
    (hpre : n.log = pre ++ (mid ++ root)) (k : Nat) (w : Word σ S C)
    (hw : elim n.log k w = elim (pre ++ root) k w) :
    Entails ks sem (RelInv T vis (mid ++ root)) n (elim n.log k w).2
      fun V => evalW V (elim n.log k w).1 = evalW V w := by
  intro V D hG hdD hi
  have e := elim_sound (relInv_logInv hroot hpre hG hi) k w
  rw [← hw] at e
  exact e hdD

/-- Eliminating a visible equation through the log outside `mid`. -/
theorem rel_step_elimEq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {pre mid root : List (SubstEntry σ S C Λ)} (hroot : EntailedLog ks sem root)
    {n : Node α σ S C I Λ} (hpre : n.log = pre ++ (mid ++ root)) {l r : Word σ S C}
    {d : List Λ} (hf : (⟨.eq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (hv : vis (.eq l r))
    (k : Nat) (hl : elim n.log k l = elim (pre ++ root) k l)
    (hr : elim n.log k r = elim (pre ++ root) k r) :
    (rules ks sem (RelInv T vis (mid ++ root))).Step n
      ⟨⟨.eq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteEq (l := l) (r := r) (relInv_stable T hvis _)
    (rel_entails_of_fact hf hv (List.Subset.refl _)) (rel_entails_elim hroot hpre k l hl)
    (rel_entails_elim hroot hpre k r hr)

/-- Eliminating a visible disequation through the log outside `mid`. -/
theorem rel_step_elimNeq [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop}
    {pre mid root : List (SubstEntry σ S C Λ)} (hroot : EntailedLog ks sem root)
    {n : Node α σ S C I Λ} (hpre : n.log = pre ++ (mid ++ root)) {l r : Word σ S C}
    {d : List Λ} (hf : (⟨.neq l r, d⟩ : DFact α σ S C I Λ) ∈ n.fs) (hv : vis (.neq l r))
    (k : Nat) (hl : elim n.log k l = elim (pre ++ root) k l)
    (hr : elim n.log k r = elim (pre ++ root) k r) :
    (rules ks sem (RelInv T vis (mid ++ root))).Step n
      ⟨⟨.neq (elim n.log k l).1 (elim n.log k r).1,
        d ++ (elim n.log k l).2 ++ (elim n.log k r).2⟩ :: n.fs, n.log⟩ :=
  step_rewriteNeq (l := l) (r := r) (relInv_stable T hvis _)
    (rel_entails_of_fact hf hv (List.Subset.refl _)) (rel_entails_elim hroot hpre k l hl)
    (rel_entails_elim hroot hpre k r hr)

/-- The five-way split under `RelInv`, for a visible equation: the same
rule as for `FullInv`, with a different read. -/
theorem rel_split_fiveWay [DecidableEq σ] [DecidableEq S] [DecidableEq C] [EBA α σ]
    {T : Transitions α} {vis : Cstr α σ S C I → Prop} (hvis : VisClosed vis)
    {base : List (SubstEntry σ S C Λ)} {ks : List (Skolem σ S C I)}
    {sem : Λ → Asg σ S C I → Prop} {n : Node α σ S C I Λ} {fwd : Bool} {x₁ x₂ y₁ y₂ : S}
    {hy₁ : Var.str y₁ ∉ ([.str x₁, .str x₂] : List (Var S C I))}
    {hy₂ : Var.str y₂ ∉ ([.str x₂, .str x₁] : List (Var S C I))}
    (hk₁ : nielsenSk fwd y₁ x₁ x₂ hy₁ ∈ ks) (hk₂ : nielsenSk fwd y₂ x₂ x₁ hy₂ ∈ ks)
    {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.eq (orient fwd (.var x₁ :: L)) (orient fwd (.var x₂ :: R)), d⟩ :
      DFact α σ S C I Λ) ∈ n.fs)
    (hv : vis (.eq (orient fwd (.var x₁ :: L)) (orient fwd (.var x₂ :: R)))) :
    (rules ks sem (RelInv T vis base)).Split n
      ((fiveWay (α := α) (σ := σ) (C := C) (I := I) fwd x₁ x₂ y₁ y₂).map (Node.branch n d)) :=
  split_fiveWay (relInv_stable T hvis base) hk₁ hk₂
    (rel_entails_of_fact hf hv (List.Subset.refl _))

/-! ## Relative and full refutations -/

theorem relInv_of_fullInv [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {pre base : List (SubstEntry σ S C Λ)} {V : Asg σ S C I} {D : List Λ}
    {n : Node α σ S C I Λ} (h : FullInv T V D n) (hl : n.log = pre ++ base) :
    RelInv T vis base V D n :=
  ⟨fun f hf _ hfD => h.walk f hf hfD, pre, hl,
    fun e he => h.logInv e (by rw [hl]; exact List.mem_append_left base he)⟩

/-- A refutation relative to the node's own log is a refutation under the
full invariant. -/
theorem refuted_full_of_rel [EBA α σ] {T : Transitions α} {vis : Cstr α σ S C I → Prop}
    {ks : List (Skolem σ S C I)} {sem : Λ → Asg σ S C I → Prop} {D : List Λ}
    {n : Node α σ S C I Λ} (hr : Search.Refuted (rules ks sem (RelInv T vis n.log)) D n) :
    Search.Refuted (rules ks sem (FullInv T)) D n :=
  (refuted_iff (Inv := FullInv T) fun hD h => fullInv_anti hD h).mpr fun _ hG hi =>
    refuted_sound hr hG (relInv_of_fullInv hi (List.nil_append _).symm)

/-- **K3, the read.** At `K3.node`, take `pre = []`, `mid` the log of the
node, and `root = []`, so that `hpre` of `rel_step_elimNeq` holds by `rfl`.
Eliminating `x₀` through the log gives `ε`, but without `mid` it gives
`x₀`, so its `hl` fails. Moving the entry into `root` instead fails
`hroot` (`K3.logEntry_not_entailed`). -/
theorem K3.read_excluded [DecidableEq σ] :
    elim (K3.node α σ).log 1 [.var 0] ≠
      elim (([] : List (SubstEntry σ Nat Nat Nat)) ++ []) 1 [.var 0] := fun h =>
  List.cons_ne_nil _ _ (congrArg Prod.fst h).symm

end Soundness
end Z3SeqProofs.NSeq
