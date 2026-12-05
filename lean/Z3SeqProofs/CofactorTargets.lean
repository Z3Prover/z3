import Z3SeqProofs.SmartDerivative

/-
Where the cofactors of `z3CofsS` can come from, with the paths forgotten.

`areEquivalentCore_z3S_complete` (`SmartDerivative.lean`) is complete on
every finite list of states closed under `z3CofsS`. The path state of the
derivative engine decides which branches are built and which leaves
survive, so closure under `z3CofsS` depends on the configuration. This file
bounds the cofactors by a function that does not: every cofactor of `r` is a
member of `cofTargets r` (`z3CofsS_mem`), so a list closed under
`cofTargets` is closed under `z3CofsS` for every configuration
(`cofsClosed_of_cofTargets`).

`cofTargets r` is the cleaned leaves of `derivLeaves 512 r` other than `∅`.
`derivLeaves` follows `deriveRec` case by case and keeps every leaf that any
path could produce:

* `hoist_ite` (`hoistB`) applies its leaf operation to a leaf of each
  argument, in either order, since hoisting the right argument's `ite`
  swaps the arguments, and yields `∅` when `apply_ite` finds both literals
  contradicted: `pairs`;
* `mk_complement` (`hoistU`) complements a leaf, or yields `Σ*`;
* `mk_deriv_concat` (`derivConcatT`) appends the tail to a leaf;
* `mk_ite` (`mkIteP`) keeps leaves of its branches;
* `sder`, which `deriveRec` falls back to when its fuel runs out, lifts the
  operations pointwise: `sderLeaves`, `prods`.

`get_cofactors_rec` (`cofsRec`) returns cleaned leaves of the transition
term, whatever the path oracle prunes (`cofsRec_leaves`).
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Leaves of transition terms -/

/-- The leaves of a transition term, left to right. -/
def TTerm.leaves : TTerm α σ → List (RE α)
  | .leaf r => [r]
  | .ite _ t e => t.leaves ++ e.leaves

theorem TTerm.mem_leaves_leaf {r x : RE α} : x ∈ (TTerm.leaf (σ := σ) r).leaves ↔ x = r :=
  List.mem_singleton

theorem TTerm.mem_leaves_ite {c : α} {t e : TTerm α σ} {x : RE α} :
    x ∈ (TTerm.ite c t e).leaves ↔ x ∈ t.leaves ∨ x ∈ e.leaves :=
  List.mem_append

theorem liftU_leaves (f : RE α → RE α) {S : RE α → Prop} :
    ∀ T : TTerm α σ, (∀ y ∈ T.leaves, S (f y)) → ∀ x ∈ (T.liftU f).leaves, S x := by
  intro T
  induction T with
  | leaf r =>
    intro h x hx
    rw [TTerm.liftU, TTerm.mem_leaves_leaf] at hx
    rw [hx]
    exact h r (TTerm.mem_leaves_leaf.mpr rfl)
  | ite c t e iht ihe =>
    intro h x hx
    rw [TTerm.liftU, TTerm.mem_leaves_ite] at hx
    rcases hx with hx | hx
    · exact iht (fun y hy => h y (TTerm.mem_leaves_ite.mpr (Or.inl hy))) x hx
    · exact ihe (fun y hy => h y (TTerm.mem_leaves_ite.mpr (Or.inr hy))) x hx

theorem liftB_leaves (f : RE α → RE α → RE α) {S : RE α → Prop} :
    ∀ A B : TTerm α σ, (∀ a ∈ A.leaves, ∀ b ∈ B.leaves, S (f a b)) →
      ∀ x ∈ (A.liftB f B).leaves, S x := by
  intro A
  induction A with
  | leaf r =>
    intro B h x hx
    rw [TTerm.liftB] at hx
    exact liftU_leaves (S := S) (f r) B (h r (TTerm.mem_leaves_leaf.mpr rfl)) x hx
  | ite c t e iht ihe =>
    intro B h x hx
    rw [TTerm.liftB, TTerm.mem_leaves_ite] at hx
    rcases hx with hx | hx
    · exact iht B (fun a ha => h a (TTerm.mem_leaves_ite.mpr (Or.inl ha))) x hx
    · exact ihe B (fun a ha => h a (TTerm.mem_leaves_ite.mpr (Or.inr ha))) x hx

/-! ## Products of leaves -/

/-- `f a b` for every `a ∈ A` and `b ∈ B`. -/
def prods (f : RE α → RE α → RE α) (A B : List (RE α)) : List (RE α) :=
  A.flatMap fun a => B.map (f a)

theorem mem_prods {f : RE α → RE α → RE α} {A B : List (RE α)} {x : RE α} :
    x ∈ prods f A B ↔ ∃ a ∈ A, ∃ b ∈ B, f a b = x := by
  rw [prods, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- `∅`, and `f a b` and `f b a` for every `a ∈ A` and `b ∈ B`: what
`hoist_ite` can build from the leaves `A` and `B` of its arguments. -/
def pairs (f : RE α → RE α → RE α) (A B : List (RE α)) : List (RE α) :=
  .bot :: (prods f A B ++ prods f B A)

theorem mem_pairs {f : RE α → RE α → RE α} {A B : List (RE α)} {x : RE α} :
    x ∈ pairs f A B ↔ x = .bot ∨ ∃ a ∈ A, ∃ b ∈ B, f a b = x ∨ f b a = x := by
  rw [pairs, List.mem_cons, List.mem_append, mem_prods, mem_prods]
  constructor
  · rintro (h | ⟨a, ha, b, hb, h⟩ | ⟨b, hb, a, ha, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb, Or.inl h⟩
    · exact Or.inr ⟨a, ha, b, hb, Or.inr h⟩
  · rintro (h | ⟨a, ha, b, hb, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, h⟩)
    · exact Or.inr (Or.inr ⟨b, hb, a, ha, h⟩)

theorem bot_mem_pairs (f : RE α → RE α → RE α) (A B : List (RE α)) :
    (.bot : RE α) ∈ pairs f A B :=
  mem_pairs.mpr (Or.inl rfl)

theorem mem_pairs_of {f : RE α → RE α → RE α} {A B : List (RE α)} {a b : RE α} (ha : a ∈ A)
    (hb : b ∈ B) : f a b ∈ pairs f A B ∧ f b a ∈ pairs f A B :=
  ⟨mem_pairs.mpr (Or.inr ⟨a, ha, b, hb, Or.inl rfl⟩),
    mem_pairs.mpr (Or.inr ⟨a, ha, b, hb, Or.inr rfl⟩)⟩

/-! ## The leaves of `sder` -/

/-- The leaves of `sder r`. -/
def sderLeaves : RE α → List (RE α)
  | .eps => [.bot]
  | .bot => [.bot]
  | .pred _ => [.eps, .bot]
  | .union r s => prods RE.union (sderLeaves r) (sderLeaves s)
  | .inter r s => prods RE.inter (sderLeaves r) (sderLeaves s)
  | .concat r s =>
    if null r then prods RE.union ((sderLeaves r).map (RE.concat · s)) (sderLeaves s)
    else (sderLeaves r).map (RE.concat · s)
  | .star r => (sderLeaves r).map (RE.concat · (.star r))
  | .compl r => (sderLeaves r).map RE.compl
  | .xor r s => prods RE.xor (sderLeaves r) (sderLeaves s)
  | .loop r lo none => (sderLeaves r).map (RE.concat · (.loop r (lo - 1) none))
  | .loop r lo (some n) =>
    if n = 0 ∨ n < lo then [.bot]
    else (sderLeaves r).map (RE.concat · (.loop r (lo - 1) (some (n - 1))))

theorem sder_leaves : ∀ (r : RE α), ∀ x ∈ (sder (σ := σ) r).leaves, x ∈ sderLeaves r := by
  intro r
  induction r with
  | eps => exact fun _ hx => hx
  | bot => exact fun _ hx => hx
  | pred _ => exact fun _ hx => hx
  | union r s ihr ihs =>
    exact liftB_leaves (S := (· ∈ sderLeaves (.union r s))) RE.union (sder r) (sder s)
      fun a ha b hb => mem_prods.mpr ⟨a, ihr a ha, b, ihs b hb, rfl⟩
  | inter r s ihr ihs =>
    exact liftB_leaves (S := (· ∈ sderLeaves (.inter r s))) RE.inter (sder r) (sder s)
      fun a ha b hb => mem_prods.mpr ⟨a, ihr a ha, b, ihs b hb, rfl⟩
  | xor r s ihr ihs =>
    exact liftB_leaves (S := (· ∈ sderLeaves (.xor r s))) RE.xor (sder r) (sder s)
      fun a ha b hb => mem_prods.mpr ⟨a, ihr a ha, b, ihs b hb, rfl⟩
  | concat r s ihr ihs =>
    intro x hx
    have hD : ∀ y ∈ ((sder (σ := σ) r).liftU (fun dr => RE.concat dr s)).leaves,
        y ∈ (sderLeaves r).map (RE.concat · s) :=
      liftU_leaves (S := (· ∈ (sderLeaves r).map (RE.concat · s))) _ (sder r)
        fun y hy => List.mem_map.mpr ⟨y, ihr y hy, rfl⟩
    have e : sder (σ := σ) (.concat r s) =
        if null r then ((sder r).liftU (fun dr => RE.concat dr s)).liftB RE.union (sder s)
        else (sder r).liftU (fun dr => RE.concat dr s) := rfl
    rw [e] at hx
    rw [sderLeaves]
    by_cases hn : null r = true
    · rw [ite_eq_left hn] at hx ⊢
      exact liftB_leaves (S := (· ∈ prods RE.union _ _)) RE.union _ (sder s)
        (fun a ha b hb => mem_prods.mpr ⟨a, hD a ha, b, ihs b hb, rfl⟩) x hx
    · rw [ite_eq_right hn] at hx ⊢
      exact hD x hx
  | star r ih =>
    exact liftU_leaves (S := (· ∈ sderLeaves (.star r))) _ (sder r)
      fun y hy => List.mem_map.mpr ⟨y, ih y hy, rfl⟩
  | compl r ih =>
    exact liftU_leaves (S := (· ∈ sderLeaves (.compl r))) _ (sder r)
      fun y hy => List.mem_map.mpr ⟨y, ih y hy, rfl⟩
  | loop r lo hi ih =>
    cases hi with
    | none =>
      exact liftU_leaves (S := (· ∈ sderLeaves (.loop r lo none))) _ (sder r)
        fun y hy => List.mem_map.mpr ⟨y, ih y hy, rfl⟩
    | some n =>
      intro x hx
      have e : sder (σ := σ) (.loop r lo (some n)) =
          if n = 0 ∨ n < lo then .leaf .bot
          else (sder r).liftU (fun dr => RE.concat dr (.loop r (lo - 1) (some (n - 1)))) :=
        rfl
      rw [e] at hx
      rw [sderLeaves]
      by_cases hc : n = 0 ∨ n < lo
      · rw [ite_eq_left hc] at hx ⊢
        exact hx
      · rw [ite_eq_right hc] at hx ⊢
        exact liftU_leaves (S := (· ∈ (sderLeaves r).map _)) _ (sder r)
          (fun y hy => List.mem_map.mpr ⟨y, ih y hy, rfl⟩) x hx

/-! ## The leaves of `mk_ite`, `apply_ite` and `hoist_ite` -/

/-- `get_cofactors_rec` enumerates a branch under some path. -/
theorem mem_cofsBranch {cfg : DeriveCfg α} {k : Path α → List (α × RE α)} {P : Path α} {c : α}
    {b : Bool} {x : α × RE α} (hx : x ∈ cofsBranch cfg k P c b) : ∃ Q, x ∈ k Q := by
  unfold cofsBranch at hx
  split at hx
  · exact ⟨P, hx⟩
  · exact (List.not_mem_nil hx).elim
  · exact ⟨_, hx⟩

section Ite
variable [DecidableEq α]

theorem mkIteP_leaves (cfg : DeriveCfg α) (P : Path α) (c : α) (t e : TTerm α σ) :
    ∀ x ∈ (mkIteP cfg P c t e).leaves, x ∈ t.leaves ∨ x ∈ e.leaves := by
  intro x hx
  unfold mkIteP at hx
  split at hx
  · exact Or.inl hx
  split at hx
  · exact Or.inr hx
  split at hx
  · exact Or.inl hx
  · exact Or.inr hx
  · exact TTerm.mem_leaves_ite.mp hx

theorem iteOpt_leaves {cfg : DeriveCfg α} {P : Path α} {c : α} {S : RE α → Prop}
    {o1 o2 : Option (TTerm α σ)} (h1 : ∀ t, o1 = some t → ∀ x ∈ t.leaves, S x)
    (h2 : ∀ e, o2 = some e → ∀ x ∈ e.leaves, S x) {d : TTerm α σ}
    (hd : ∀ x ∈ d.leaves, S x) : ∀ x ∈ ((iteOpt cfg P c o1 o2).getD d).leaves, S x := by
  intro x hx
  cases o1 with
  | some t =>
    cases o2 with
    | some e =>
      rcases mkIteP_leaves cfg P c t e x hx with hx | hx
      · exact h1 t rfl x hx
      · exact h2 e rfl x hx
    | none => exact h1 t rfl x hx
  | none =>
    cases o2 with
    | some e => exact h2 e rfl x hx
    | none => exact hd x hx

/-- Every leaf of `apply_ite` is a leaf of a branch, under some path, or of
the default. -/
theorem applyIte_leaves {cfg : DeriveCfg α} {P : Path α} {c : α} {kt ke : Path α → TTerm α σ}
    {S : RE α → Prop} (hkt : ∀ P', ∀ x ∈ (kt P').leaves, S x)
    (hke : ∀ P', ∀ x ∈ (ke P').leaves, S x) {d : TTerm α σ} (hd : ∀ x ∈ d.leaves, S x) :
    ∀ x ∈ ((applyIte cfg P c kt ke).getD d).leaves, S x := by
  intro x hx
  unfold applyIte at hx
  split at hx
  · exact hkt P x hx
  split at hx
  · exact hke P x hx
  refine iteOpt_leaves ?_ ?_ hd x hx
  · intro t ht
    split at ht
    · cases ht
    · cases ht
      exact hkt _
  · intro e he
    split at he
    · cases he
    · cases he
      exact hke _

/-- Every leaf of `hoist_ite` is `∅` or `core a b` or `core b a` for leaves
`a` of `A` and `b` of `B`, under every path and every fuel. -/
theorem hoistB_leaves {core : RE α → RE α → RE α} {cfg : DeriveCfg α} {S : RE α → Prop}
    (hbot : S .bot) : ∀ (n : Nat) (P : Path α) (A B : TTerm α σ),
      (∀ a ∈ A.leaves, ∀ b ∈ B.leaves, S (core a b) ∧ S (core b a)) →
      ∀ x ∈ (hoistB core cfg n P A B).leaves, S x := by
  have hd : ∀ x ∈ (TTerm.leaf (σ := σ) .bot).leaves, S x := fun x hx => by
    rw [TTerm.mem_leaves_leaf.mp hx]
    exact hbot
  have hl : ∀ (c : α) (t e : TTerm α σ), ∀ a ∈ t.leaves, a ∈ (TTerm.ite c t e).leaves :=
    fun _ _ _ _ ha => TTerm.mem_leaves_ite.mpr (Or.inl ha)
  have hr : ∀ (c : α) (t e : TTerm α σ), ∀ a ∈ e.leaves, a ∈ (TTerm.ite c t e).leaves :=
    fun _ _ _ _ ha => TTerm.mem_leaves_ite.mpr (Or.inr ha)
  have hid : ∀ T : TTerm α σ, ∀ a ∈ T.leaves, a ∈ T.leaves := fun _ _ ha => ha
  intro n
  induction n with
  | zero =>
    intro P A B h
    rw [hoistB]
    exact liftB_leaves (S := S) core A B fun a ha b hb => (h a ha b hb).1
  | succ n ih =>
    intro P A B h
    -- A recursive call is covered when its arguments draw their leaves from
    -- `A` and `B`, in either order.
    have hk : ∀ A' B' : TTerm α σ,
        ((∀ a ∈ A'.leaves, a ∈ A.leaves) ∧ ∀ b ∈ B'.leaves, b ∈ B.leaves) ∨
          ((∀ a ∈ A'.leaves, a ∈ B.leaves) ∧ ∀ b ∈ B'.leaves, b ∈ A.leaves) →
        ∀ P', ∀ x ∈ (hoistB core cfg n P' A' B').leaves, S x := by
      intro A' B' hAB P'
      refine ih P' A' B' fun a ha b hb => ?_
      rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact h a (hA a ha) b (hB b hb)
      · exact (h b (hB b hb) a (hA a ha)).symm
    cases A with
    | leaf x =>
      cases B with
      | leaf y =>
        intro z hz
        rw [hoistB, TTerm.mem_leaves_leaf] at hz
        rw [hz]
        exact (h x (TTerm.mem_leaves_leaf.mpr rfl) y (TTerm.mem_leaves_leaf.mpr rfl)).1
      | ite c t e =>
        rw [hoistB]
        exact applyIte_leaves (hk t _ (Or.inr ⟨hl c t e, hid _⟩))
          (hk e _ (Or.inr ⟨hr c t e, hid _⟩)) hd
    | ite c1 t1 e1 =>
      cases B with
      | leaf y =>
        rw [hoistB]
        exact applyIte_leaves (hk t1 _ (Or.inl ⟨hl c1 t1 e1, hid _⟩))
          (hk e1 _ (Or.inl ⟨hr c1 t1 e1, hid _⟩)) hd
      | ite c2 t2 e2 =>
        rw [hoistB]
        split
        · split
          · exact applyIte_leaves (hk t2 t1 (Or.inr ⟨hl c2 t2 e2, hl c1 t1 e1⟩))
              (hk e2 e1 (Or.inr ⟨hr c2 t2 e2, hr c1 t1 e1⟩)) hd
          · exact applyIte_leaves (hk t2 _ (Or.inr ⟨hl c2 t2 e2, hid _⟩))
              (hk e2 _ (Or.inr ⟨hr c2 t2 e2, hid _⟩)) hd
        · split
          · exact applyIte_leaves (hk t1 t2 (Or.inl ⟨hl c1 t1 e1, hl c2 t2 e2⟩))
              (hk e1 e2 (Or.inl ⟨hr c1 t1 e1, hr c2 t2 e2⟩)) hd
          · exact applyIte_leaves (hk t1 _ (Or.inl ⟨hl c1 t1 e1, hid _⟩))
              (hk e1 _ (Or.inl ⟨hr c1 t1 e1, hid _⟩)) hd

/-- `hoistB_leaves` for lists that contain the leaves of the arguments. -/
theorem hoistB_mem_pairs {core : RE α → RE α → RE α} {cfg : DeriveCfg α} (n : Nat)
    (P : Path α) {A B : TTerm α σ} {LA LB : List (RE α)} (hA : ∀ a ∈ A.leaves, a ∈ LA)
    (hB : ∀ b ∈ B.leaves, b ∈ LB) :
    ∀ x ∈ (hoistB core cfg n P A B).leaves, x ∈ pairs core LA LB :=
  hoistB_leaves (S := (· ∈ pairs core LA LB)) (bot_mem_pairs core LA LB) n P A B
    fun _ ha _ hb => mem_pairs_of (hA _ ha) (hB _ hb)

/-- Every leaf of `mk_complement` on a transition term is `core a` for a
leaf `a`, or `dflt`. -/
theorem hoistU_leaves {core : RE α → RE α} {dflt : RE α} {cfg : DeriveCfg α}
    {S : RE α → Prop} (hdflt : S dflt) : ∀ (A : TTerm α σ) (P : Path α),
      (∀ a ∈ A.leaves, S (core a)) → ∀ x ∈ (hoistU core dflt cfg P A).leaves, S x := by
  intro A
  induction A with
  | leaf y =>
    intro P h x hx
    rw [hoistU, TTerm.mem_leaves_leaf] at hx
    rw [hx]
    exact h y (TTerm.mem_leaves_leaf.mpr rfl)
  | ite c t e iht ihe =>
    intro P h
    rw [hoistU]
    refine applyIte_leaves
      (fun P' => iht P' fun a ha => h a (TTerm.mem_leaves_ite.mpr (Or.inl ha)))
      (fun P' => ihe P' fun a ha => h a (TTerm.mem_leaves_ite.mpr (Or.inr ha))) ?_
    intro x hx
    rw [TTerm.mem_leaves_leaf.mp hx]
    exact hdflt

end Ite

/-! ## The leaves of the derivative -/

section Derive
variable [DecidableEq α] [TotalOrder (RE α)]

theorem derivConcatT_leaves (cfg : DeriveCfg α) (tail : RE α) {S : RE α → Prop} :
    ∀ D : TTerm α σ, (∀ d ∈ D.leaves, S (derivConcatL d tail)) →
      ∀ x ∈ (derivConcatT cfg tail D).leaves, S x := by
  intro D
  induction D with
  | leaf d =>
    intro h x hx
    rw [derivConcatT, TTerm.mem_leaves_leaf] at hx
    rw [hx]
    exact h d (TTerm.mem_leaves_leaf.mpr rfl)
  | ite c t e iht ihe =>
    intro h x hx
    rw [derivConcatT] at hx
    rcases mkIteP_leaves cfg [] c _ _ x hx with hx | hx
    · exact iht (fun d hd => h d (TTerm.mem_leaves_ite.mpr (Or.inl hd))) x hx
    · exact ihe (fun d hd => h d (TTerm.mem_leaves_ite.mpr (Or.inr hd))) x hx

/-- The leaves of `deriveOp cfg dr r` for every configuration, given lists
`lam` that contain the leaves of `dr`. -/
def derivLeavesOp (lam : RE α → List (RE α)) : RE α → List (RE α)
  | .pred _ => [.eps, .bot]
  | .concat r1 r2 =>
    if r1.asConcat.isSome ∧ appendR r1 r2 ≠ .concat r1 r2 then lam (appendR r1 r2)
    else if null r1 then pairs unionD ((lam r1).map (derivConcatL · r2)) (lam r2)
    else (lam r1).map (derivConcatL · r2)
  | .union r1 r2 => pairs unionD (lam r1) (lam r2)
  | .xor r1 r2 => pairs smartXor0 (lam r1) (lam r2)
  | .inter r1 r2 => pairs interD (lam r1) (lam r2)
  | .compl r1 => RE.fullSeq :: (lam r1).map complD
  | .star r1 => (lam r1).map (derivConcatL · (starR r1))
  | .loop r1 lo none => (lam r1).map (derivConcatL · (loopR r1 (lo - 1) none))
  | .loop r1 lo (some hi) =>
    if hi = 0 ∨ hi < lo then [.bot]
    else (lam r1).map (derivConcatL · (loopR r1 (lo - 1) (some (hi - 1))))
  | .eps => [.bot]
  | .bot => [.bot]

/-- The leaves of `deriveCore cfg dr r`, given lists `lam` that contain the
leaves of `dr`. -/
def derivLeavesCore (lam : RE α → List (RE α)) (r : RE α) : List (RE α) :=
  if r.isEmpty || r.isEpsilon then [.bot]
  else if r.isFullSeq || r.isDotPlus then [RE.fullSeq]
  else if r.isFullChar then [.eps]
  else derivLeavesOp lam r

/-- The leaves of `deriveRec cfg n r` for every configuration. -/
def derivLeaves : Nat → RE α → List (RE α)
  | 0, r => sderLeaves r
  | n + 1, r => derivLeavesCore (derivLeaves n) r

theorem deriveOp_leaves {cfg : DeriveCfg α} {dr : RE α → TTerm α σ}
    {lam : RE α → List (RE α)} (hdr : ∀ r, ∀ x ∈ (dr r).leaves, x ∈ lam r) (r : RE α) :
    ∀ x ∈ (deriveOp cfg dr r).leaves, x ∈ derivLeavesOp lam r := by
  have hcat : ∀ (tail r1 : RE α), ∀ x ∈ (derivConcatT cfg tail (dr r1)).leaves,
      x ∈ (lam r1).map (derivConcatL · tail) :=
    fun tail r1 => derivConcatT_leaves (S := (· ∈ (lam r1).map (derivConcatL · tail))) cfg
      tail (dr r1) fun d hd => List.mem_map.mpr ⟨d, hdr r1 d hd, rfl⟩
  intro x hx
  cases r with
  | pred p =>
    rw [deriveOp] at hx
    rw [derivLeavesOp]
    rcases mkIteP_leaves cfg [] p _ _ x hx with hx | hx
    · rw [TTerm.mem_leaves_leaf.mp hx]
      exact List.mem_cons_self ..
    · rw [TTerm.mem_leaves_leaf.mp hx]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | concat r1 r2 =>
    rw [deriveOp] at hx
    rw [derivLeavesOp]
    by_cases h1 : r1.asConcat.isSome ∧ appendR r1 r2 ≠ .concat r1 r2
    · rw [ite_eq_left h1] at hx ⊢
      exact hdr _ x hx
    rw [ite_eq_right h1] at hx ⊢
    by_cases h2 : null r1 = true
    · rw [ite_eq_left h2] at hx ⊢
      exact hoistB_mem_pairs _ [] (hcat r2 r1) (hdr r2) x hx
    · rw [ite_eq_right h2] at hx ⊢
      exact hcat r2 r1 x hx
  | union r1 r2 => exact hoistB_mem_pairs _ [] (hdr r1) (hdr r2) x hx
  | xor r1 r2 => exact hoistB_mem_pairs _ [] (hdr r1) (hdr r2) x hx
  | inter r1 r2 => exact hoistB_mem_pairs _ [] (hdr r1) (hdr r2) x hx
  | compl r1 =>
    exact hoistU_leaves (core := complD) (S := (· ∈ RE.fullSeq :: (lam r1).map complD))
      (List.mem_cons_self ..) (dr r1) []
      (fun a ha => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, hdr r1 a ha, rfl⟩)) x hx
  | star r1 => exact hcat (starR r1) r1 x hx
  | loop r1 lo hi =>
    cases hi with
    | none => exact hcat (loopR r1 (lo - 1) none) r1 x hx
    | some hi =>
      rw [deriveOp] at hx
      rw [derivLeavesOp]
      by_cases h : hi = 0 ∨ hi < lo
      · rw [ite_eq_left h] at hx ⊢
        exact hx
      · rw [ite_eq_right h] at hx ⊢
        exact hcat _ r1 x hx
  | eps => exact hx
  | bot => exact hx

theorem deriveCore_leaves {cfg : DeriveCfg α} {dr : RE α → TTerm α σ}
    {lam : RE α → List (RE α)} (hdr : ∀ r, ∀ x ∈ (dr r).leaves, x ∈ lam r) (r : RE α) :
    ∀ x ∈ (deriveCore cfg dr r).leaves, x ∈ derivLeavesCore lam r := by
  intro x hx
  unfold deriveCore at hx
  unfold derivLeavesCore
  by_cases h1 : (r.isEmpty || r.isEpsilon) = true
  · rw [ite_eq_left h1] at hx ⊢
    exact hx
  rw [ite_eq_right h1] at hx ⊢
  by_cases h2 : (r.isFullSeq || r.isDotPlus) = true
  · rw [ite_eq_left h2] at hx ⊢
    exact hx
  rw [ite_eq_right h2] at hx ⊢
  by_cases h3 : r.isFullChar = true
  · rw [ite_eq_left h3] at hx ⊢
    exact hx
  rw [ite_eq_right h3] at hx ⊢
  exact deriveOp_leaves hdr r x hx

theorem deriveRec_leaves (cfg : DeriveCfg α) :
    ∀ (n : Nat) (r : RE α), ∀ x ∈ (deriveRec (σ := σ) cfg n r).leaves, x ∈ derivLeaves n r := by
  intro n
  induction n with
  | zero =>
    intro r x hx
    rw [deriveRec] at hx
    rw [derivLeaves]
    exact sder_leaves r x hx
  | succ n ih =>
    intro r x hx
    rw [deriveRec] at hx
    rw [derivLeaves]
    exact deriveCore_leaves ih r x hx

/-- Every cofactor is the cleaned form of a leaf of the transition term, and
not `∅`. -/
theorem cofsRec_leaves (cfg : DeriveCfg α) :
    ∀ (T : TTerm α σ) (P : Path α), ∀ x ∈ cofsRec cfg P T,
      ∃ l ∈ T.leaves, x.2 = cleanLeaf l ∧ (cleanLeaf l).isEmpty = false := by
  intro T
  induction T with
  | leaf r =>
    intro P x hx
    rw [cofsRec] at hx
    split at hx
    · exact (List.not_mem_nil hx).elim
    · rename_i h
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨r, TTerm.mem_leaves_leaf.mpr rfl, rfl, Bool.of_not_eq_true h⟩
  | ite c t e iht ihe =>
    intro P x hx
    rw [cofsRec, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨Q, hx⟩ := mem_cofsBranch hx
      obtain ⟨l, hl, h⟩ := iht Q x hx
      exact ⟨l, TTerm.mem_leaves_ite.mpr (Or.inl hl), h⟩
    · obtain ⟨Q, hx⟩ := mem_cofsBranch hx
      obtain ⟨l, hl, h⟩ := ihe Q x hx
      exact ⟨l, TTerm.mem_leaves_ite.mpr (Or.inr hl), h⟩

/-- The targets of the cofactors of `r` under every configuration: the
cleaned leaves of `derivLeaves 512 r` other than `∅`. -/
def cofTargets (r : RE α) : List (RE α) :=
  ((derivLeaves 512 r).map cleanLeaf).filter fun s => !s.isEmpty

theorem z3CofsS_mem (cfg : DeriveCfg α) (r : RE α) :
    ∀ x ∈ z3CofsS (σ := σ) cfg r, x.2 ∈ cofTargets r := by
  intro x hx
  obtain ⟨l, hl, h2, hne⟩ := cofsRec_leaves cfg (z3Derive cfg r) [] x hx
  rw [h2]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, deriveRec_leaves cfg 512 r l hl, rfl⟩, ?_⟩
  exact (congrArg (fun b => !b) hne).trans rfl

/-- A list of states closed under `cofTargets` is closed under `z3CofsS`,
whatever the configuration. -/
theorem cofsClosed_of_cofTargets (cfg : DeriveCfg α) {C : List (RE α)}
    (hC : ∀ r ∈ C, ∀ s ∈ cofTargets r, s ∈ C) : CofsClosed (z3CofsS (σ := σ) cfg) C :=
  fun r hr x hx => hC r hr x.2 (z3CofsS_mem cfg r x hx)

end Derive

end Z3SeqProofs
