import Z3SeqProofs.NSeq.Reach

/-!
# Light-Antimirov cofactors

`derive::light_ant_derivative_cofactors` (`seq_derive.cpp`) post-processes
the Brzozowski cofactors of `derivative_cofactors`:

1. It splits every target into its *arms*, the operands of its top-level
   unions. A concatenation whose head is a union is distributed over the
   operands of the head with `mk_re_append` (`arms`).
2. It merges the arms that are the same AST into one cofactor, whose guard
   is the `or` of their guards (`addArm`, `lantPost`).

`get_cached_cofactors` caches the result per regex in
`m_ant_cofactor_cache`, so one function `lantCofs app cofs` models it for a
whole solve.

The post-processing preserves the Antimirov contract of `Reach.lean`
(`lantCofs_soundA`, `lantCofs_completeA`) for any `app` that builds the
concatenation. Hence Theorem [View] holds for the light-Antimirov views of
`seq::monadic`, `eq_approx`, `regex_witness` and `view_witness`
(`viewA_z3Lant`).

The arms of one Brzozowski target share its guard, so a character can lead
to several targets. The light-Antimirov cofactors therefore describe an NFA.
Their reach views are relations (`ReachA`), never the functions that stored
views need (the REACH paragraph of the header comment of `seq_view.h`).

`SmartDerivative.lean` leaves this mode out. `LinearForm.lean` proves its
individual rewrites (`LF_merge_sound`, `LF_split_sound`,
`LF_split_concat_sound`).
-/
namespace Z3SeqProofs.NSeq

variable {α σ : Type} [EBA α σ]

/-! ## Arms -/

theorem exMem_singleton {β : Type} {P : β → Prop} {t : β} : (∃ s ∈ [t], P s) ↔ P t := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [List.mem_singleton] at hs
    subst hs
    exact h
  · intro h
    exact ⟨t, List.mem_singleton_self t, h⟩

theorem exMem_append {β : Type} {P : β → Prop} {l₁ l₂ : List β} :
    (∃ s ∈ l₁ ++ l₂, P s) ↔ (∃ s ∈ l₁, P s) ∨ ∃ s ∈ l₂, P s := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, List.mem_append.mpr (Or.inl hs), h⟩
    · exact ⟨s, List.mem_append.mpr (Or.inr hs), h⟩

theorem exMem_map {β γ : Type} {f : β → γ} {P : γ → Prop} {l : List β} :
    (∃ s ∈ l.map f, P s) ↔ ∃ b ∈ l, P (f b) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    exact ⟨b, hb, h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨f b, List.mem_map.mpr ⟨b, hb, rfl⟩, h⟩

/-- The operands of the top-level unions of `t`, left to right: the inner
`heads` worklist of `light_ant_derivative_cofactors`. -/
def unionArms : RE α → List (RE α)
  | .union x y => unionArms x ++ unionArms y
  | t => [t]

/-- The arms of a Brzozowski target, left to right: the `pending` worklist.
- The arms of a union are those of its operands.
- A concatenation `h · y` whose head `h` is a union has the arms `app hᵢ y`,
  one for each operand `hᵢ` of `h`.
- Any other regex is its own arm.

An arm that `app` builds is not split again. -/
def arms (app : RE α → RE α → RE α) : RE α → List (RE α)
  | .union x y => arms app x ++ arms app y
  | .concat (.union a b) y => (unionArms (.union a b)).map (app · y)
  | t => [t]

/-- A regex is the union of its union operands. -/
theorem L_unionArms (t : RE α) (w : List σ) : (∃ s ∈ unionArms t, L s w) ↔ L t w := by
  induction t generalizing w with
  | union x y ihx ihy =>
    show (∃ s ∈ unionArms x ++ unionArms y, L s w) ↔ L x w ∨ L y w
    rw [exMem_append, ihx, ihy]
  | _ => exact exMem_singleton

/-- Concatenation distributes over the union operands of its head. -/
theorem L_concat_unionArms (h y : RE α) (w : List σ) :
    (∃ s ∈ unionArms h, L (.concat s y) w) ↔ L (.concat h y) w := by
  constructor
  · rintro ⟨s, hs, w₁, w₂, rfl, h₁, h₂⟩
    exact ⟨w₁, w₂, rfl, (L_unionArms h w₁).mp ⟨s, hs, h₁⟩, h₂⟩
  · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
    obtain ⟨s, hs, h₁⟩ := (L_unionArms h w₁).mpr h₁
    exact ⟨s, hs, w₁, w₂, rfl, h₁, h₂⟩

/-- `app` builds the concatenation, as `mk_re_append` does
(`appendR_correct`). -/
def AppendCorrect (app : RE α → RE α → RE α) : Prop :=
  ∀ (x y : RE α) (w : List σ), L (app x y) w ↔ L (.concat x y) w

/-- A target is the union of its arms. -/
theorem L_arms {app : RE α → RE α → RE α} (hApp : AppendCorrect (σ := σ) app) (t : RE α)
    (w : List σ) : (∃ s ∈ arms app t, L s w) ↔ L t w := by
  induction t generalizing w with
  | union x y ihx ihy =>
    show (∃ s ∈ arms app x ++ arms app y, L s w) ↔ L x w ∨ L y w
    rw [exMem_append, ihx, ihy]
  | concat h y =>
    cases h with
    | union a b =>
      show (∃ s ∈ (unionArms (.union a b)).map (app · y), L s w) ↔ _
      rw [exMem_map, ← L_concat_unionArms]
      exact ⟨fun ⟨s, hs, hl⟩ => ⟨s, hs, (hApp s y w).mp hl⟩,
        fun ⟨s, hs, hl⟩ => ⟨s, hs, (hApp s y w).mpr hl⟩⟩
    | _ => exact exMem_singleton
  | _ => exact exMem_singleton

/-! ## Merging arms -/

/-- Some cofactor of `cs` whose guard holds at `a` targets `t`. -/
def Admits (cs : List (α × RE α)) (a : σ) (t : RE α) : Prop :=
  ∃ x ∈ cs, EBA.models x.1 a = true ∧ x.2 = t

theorem not_admits_nil (a : σ) (t : RE α) : ¬ Admits ([] : List (α × RE α)) a t := by
  rintro ⟨_, hx, -⟩
  exact List.not_mem_nil hx

theorem admits_cons (x : α × RE α) (xs : List (α × RE α)) (a : σ) (t : RE α) :
    Admits (x :: xs) a t ↔ (EBA.models x.1 a = true ∧ x.2 = t) ∨ Admits xs a t := by
  constructor
  · rintro ⟨y, hy, hya, hyt⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl ⟨hya, hyt⟩
    · exact Or.inr ⟨y, hy, hya, hyt⟩
  · rintro (⟨hxa, hxt⟩ | ⟨y, hy, hya, hyt⟩)
    · exact ⟨x, List.mem_cons_self .., hxa, hxt⟩
    · exact ⟨y, List.mem_cons_of_mem _ hy, hya, hyt⟩

variable [DecidableEq α]

/-- `add`: an arm that is already a target widens the guard of its cofactor
with `or` (`m_br.mk_or`); a new arm becomes the last cofactor. Targets are
compared by AST identity, which is structural equality of hash-consed
terms. -/
def addArm (g : α) (t : RE α) : List (α × RE α) → List (α × RE α)
  | [] => [(g, t)]
  | x :: xs => if x.2 = t then (EBA.sup x.1 g, x.2) :: xs else x :: addArm g t xs

theorem admits_addArm (g : α) (t : RE α) (a : σ) (s : RE α) :
    ∀ xs : List (α × RE α),
      Admits (addArm g t xs) a s ↔ Admits xs a s ∨ (EBA.models g a = true ∧ s = t) := by
  intro xs
  induction xs with
  | nil =>
    show Admits [(g, t)] a s ↔ _
    rw [admits_cons]
    constructor
    · rintro (⟨hg, ht⟩ | h)
      · exact Or.inr ⟨hg, ht.symm⟩
      · exact absurd h (not_admits_nil a s)
    · rintro (h | ⟨hg, hs⟩)
      · exact absurd h (not_admits_nil a s)
      · exact Or.inl ⟨hg, hs.symm⟩
  | cons x xs ih =>
    rw [addArm]
    split
    · rename_i hx
      rw [admits_cons, admits_cons]
      have hm : EBA.models (EBA.sup x.1 g) a = true ↔
          EBA.models x.1 a = true ∨ EBA.models g a = true := by
        rw [EBA.models_sup, Bool.or_eq_true]
      constructor
      · rintro (⟨hga, hs⟩ | h)
        · rcases hm.mp hga with h1 | h2
          · exact Or.inl (Or.inl ⟨h1, hs⟩)
          · exact Or.inr ⟨h2, hs.symm.trans hx⟩
        · exact Or.inl (Or.inr h)
      · rintro ((⟨h1, hs⟩ | h) | ⟨h2, hs⟩)
        · exact Or.inl ⟨hm.mpr (Or.inl h1), hs⟩
        · exact Or.inr h
        · exact Or.inl ⟨hm.mpr (Or.inr h2), hx.trans hs.symm⟩
    · rw [admits_cons, admits_cons, ih]
      exact or_assoc.symm

theorem admits_foldl_addArm (g : α) (a : σ) (s : RE α) :
    ∀ (ts : List (RE α)) (acc : List (α × RE α)),
      Admits (ts.foldl (fun acc t => addArm g t acc) acc) a s ↔
        Admits acc a s ∨ (EBA.models g a = true ∧ s ∈ ts) := by
  intro ts
  induction ts with
  | nil =>
    intro acc
    constructor
    · exact Or.inl
    · rintro (h | ⟨-, hs⟩)
      · exact h
      · exact (List.not_mem_nil hs).elim
  | cons t ts ih =>
    intro acc
    rw [List.foldl_cons, ih, admits_addArm, List.mem_cons]
    constructor
    · rintro ((h | ⟨hg, hs⟩) | ⟨hg, hs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hg, Or.inl hs⟩
      · exact Or.inr ⟨hg, Or.inr hs⟩
    · rintro (h | ⟨hg, hs | hs⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hg, hs⟩)
      · exact Or.inr ⟨hg, hs⟩

/-- `light_ant_derivative_cofactors` on the Brzozowski cofactors `cs`: the
arms of every target are added in order, under the guard of the target. -/
def lantPost (app : RE α → RE α → RE α) (cs : List (α × RE α)) : List (α × RE α) :=
  cs.foldl (fun acc c => (arms app c.2).foldl (fun acc t => addArm c.1 t acc) acc) []

theorem admits_foldl_lant (app : RE α → RE α → RE α) (a : σ) (s : RE α) :
    ∀ cs acc : List (α × RE α),
      Admits (cs.foldl (fun acc c => (arms app c.2).foldl (fun acc t => addArm c.1 t acc) acc)
          acc) a s ↔
        Admits acc a s ∨ ∃ c ∈ cs, EBA.models c.1 a = true ∧ s ∈ arms app c.2 := by
  intro cs
  induction cs with
  | nil =>
    intro acc
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, hc, -⟩)
      · exact h
      · exact (List.not_mem_nil hc).elim
  | cons c cs ih =>
    intro acc
    rw [List.foldl_cons, ih, admits_foldl_addArm]
    constructor
    · rintro ((h | ⟨hg, hs⟩) | ⟨d, hd, hda, hs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_self .., hg, hs⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hda, hs⟩
    · rintro (h | ⟨d, hd, hda, hs⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl (Or.inr ⟨hda, hs⟩)
        · exact Or.inr ⟨d, hd, hda, hs⟩

/-- The post-processed cofactors admit, at a character, exactly the arms of
the targets whose guards hold there. -/
theorem admits_lantPost (app : RE α → RE α → RE α) (cs : List (α × RE α)) (a : σ)
    (s : RE α) :
    Admits (lantPost app cs) a s ↔ ∃ c ∈ cs, EBA.models c.1 a = true ∧ s ∈ arms app c.2 := by
  rw [lantPost, admits_foldl_lant]
  constructor
  · rintro (h | h)
    · exact absurd h (not_admits_nil a s)
    · exact h
  · exact Or.inr

/-- The light-Antimirov cofactors of a cofactor function. -/
def lantCofs (app : RE α → RE α → RE α) (cofs : RE α → List (α × RE α)) (r : RE α) :
    List (α × RE α) :=
  lantPost app (cofs r)

/-- The post-processing keeps the Antimirov soundness of the cofactors. -/
theorem lantCofs_soundA {app : RE α → RE α → RE α} (hApp : AppendCorrect (σ := σ) app)
    {cofs : RE α → List (α × RE α)} (hs : CofsSoundA (σ := σ) cofs) :
    CofsSoundA (σ := σ) (lantCofs app cofs) := by
  intro r x hx a ha v hv
  obtain ⟨c, hc, hca, hxs⟩ := (admits_lantPost app (cofs r) a x.2).mp ⟨x, hx, ha, rfl⟩
  exact hs r c hc a hca v ((L_arms hApp c.2 v).mp ⟨x.2, hxs, hv⟩)

/-- The post-processing keeps the Antimirov completeness of the cofactors. -/
theorem lantCofs_completeA {app : RE α → RE α → RE α} (hApp : AppendCorrect (σ := σ) app)
    {cofs : RE α → List (α × RE α)} (hc : CofsCompleteA (σ := σ) cofs) :
    CofsCompleteA (σ := σ) (lantCofs app cofs) := by
  intro r a w h
  obtain ⟨c, hcm, hca, hcl⟩ := hc r a w h
  obtain ⟨s, hs, hsl⟩ := (L_arms hApp c.2 w).mpr hcl
  obtain ⟨x, hx, hxa, hxs⟩ := (admits_lantPost app (cofs r) a s).mpr ⟨c, hcm, hca, hs⟩
  refine ⟨x, hx, hxa, ?_⟩
  rw [hxs]
  exact hsl

/-- The post-processing keeps `∅` a sink: it has no cofactors to split. -/
theorem lantCofs_botSink {app : RE α → RE α → RE α} {cofs : RE α → List (α × RE α)}
    (hbot : BotSink cofs) : BotSink (lantCofs app cofs) := by
  show lantPost app (cofs .bot) = []
  rw [show cofs .bot = [] from hbot]
  rfl

/-- The union operands are split in order, and a repeated arm widens the
guard of its first occurrence. -/
example (g₁ g₂ : α) :
    lantPost RE.concat [(g₁, .union .eps (.star .eps)), (g₂, .union (.star .eps) .bot)] =
      [(g₁, .eps), (EBA.sup g₁ g₂, .star .eps), (g₂, .bot)] :=
  rfl

/-- A concatenation is distributed over the union operands of its head. -/
example (g : α) (p : α) :
    lantPost RE.concat [(g, .concat (.union (.pred p) (.union .eps (.star .eps))) .eps)] =
      [(g, .concat (.pred p) .eps), (g, .concat .eps .eps), (g, .concat (.star .eps) .eps)] :=
  rfl

section Z3
variable [TotalOrder (RE α)]

theorem appendR_appendCorrect : AppendCorrect (σ := σ) (appendR (σ := σ) (α := α)) :=
  appendR_correct

/-- `get_cached_cofactors(light_antimirov_tm, r)`: the cofactors of
`derivative_cofactors` (`z3CofsS`), post-processed with `mk_re_append`
(`appendR`). -/
def z3LantCofs (cfg : DeriveCfg α) : RE α → List (α × RE α) :=
  lantCofs (appendR (σ := σ)) (z3CofsS (σ := σ) cfg)

theorem z3LantCofs_soundA {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    CofsSoundA (σ := σ) (z3LantCofs (σ := σ) cfg) :=
  lantCofs_soundA appendR_appendCorrect (cofsSoundA_of_sound (z3CofsS_sound hcfg))

theorem z3LantCofs_completeA {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    CofsCompleteA (σ := σ) (z3LantCofs (σ := σ) cfg) :=
  lantCofs_completeA appendR_appendCorrect (cofsCompleteA_of_complete (z3CofsS_complete hcfg))

theorem z3LantCofs_botSink (cfg : DeriveCfg α) : BotSink (z3LantCofs (σ := σ) cfg) :=
  lantCofs_botSink (z3CofsS_bot cfg)

/-- Theorem [View] for the solver's light-Antimirov views. -/
theorem viewA_z3Lant {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (q : RE α)
    (u v : List σ) : L q (u ++ v) ↔ ∃ t, ReachA (z3LantCofs (σ := σ) cfg) q u t ∧ L t v :=
  viewA (z3LantCofs_soundA hcfg) (z3LantCofs_completeA hcfg) q u v

/-- `mem_split` over the solver's light-Antimirov views, iterated: the chain
of live states. -/
theorem chain_mem_z3Lant {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) {acc : RE α → Prop}
    (hacc : ∀ s, null s = true → acc s) (us : List (List σ)) (q : RE α) (v : List σ)
    (h : L q (us.flatten ++ v)) :
    ∃ t, ViewChain (fun r u s => ReachA (z3LantCofs (σ := σ) cfg) r u s ∧
      LiveFor (z3LantCofs (σ := σ) cfg) acc r s) q us t ∧ L t v :=
  chain_memA (z3LantCofs_soundA hcfg) (z3LantCofs_completeA hcfg) hacc us q v h

end Z3

end Z3SeqProofs.NSeq
