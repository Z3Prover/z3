import Z3SeqProofs.SymbolicAutomaton
import Z3SeqProofs.CofactorTargets

/-!
# Reach views over a cofactor function

A view `View(q, t)` of the nseq solver constrains a string `u` to drive the
regex state `q` to the state `t` (the abstract of `seq_view.h`). States are
regex ASTs and targets are compared by identity, so a reach view depends on
the step function, not only on languages: stored views step with
`live_states::step`, which takes the target of the *first* cofactor whose
guard holds (`step`, `stepWord`, `ReachB`). A membership view (`t` absent)
only needs the language of the reached state.

The cofactors are `derivative_cofactors` in Brzozowski mode, cached per
regex (`get_cached_cofactors`), so one cofactor function `cofs` models them
for a whole solve. The results are stated for any `cofs` and its
hypotheses (`CofsSound`, `CofsComplete`, `GuardsFunctional`, `BotSink`,
`CofsNoBot`), which `z3CofsS` meets (`z3CofsS_contract`):

* Theorem [View] for first-match views (`viewB`);
* `mem_split` (`seq_mem_facet.cpp`): a membership or reach constraint on
  `u ++ v` splits at a state that is live for the view (`LiveFor`, the
  `mark_live` search of `seq_regex_live.cpp`), once (`live_split_mem`,
  `live_split_reach`) or along a chain of views (`chain_mem`,
  `chain_reach`), and the chains are sound (`chain_sound_mem`,
  `chain_sound_reach`); a completed search enumerates every split state
  (`split_mem_enum`, `split_reach_enum`);
* `mem_char_split` (`mem_char_split::split`,
  `mem_char_split::iterator::next`): the cofactor branches are exhaustive
  and sound, and no cofactor at all is a conflict (`char_split_*`);
* the light-Antimirov reachability `ReachA` of `seq::monadic` (`viewA`,
  `chain_memA`), which agrees with first-match reachability on functional
  guards (`reachA_iff_reachB`), and with `AutReaches` and `iterDerivative`
  on the linear form of `sder` (`reachA_LF_iff_iterDerivative`).

A stored reach target is never `∅` (`GReach.ne_bot`): split roots are not
`∅` and the search never adds an `∅` state (the `is_empty` test of
`expand_state`, `z3CofsS_noBot`).
-/
namespace Z3SeqProofs.NSeq

variable {α σ : Type} [EBA α σ]

/-! ## The first-match step -/

/-- The target of the first cofactor whose guard admits `a`, or `∅` if none
does. -/
def firstMatch (a : σ) : List (α × RE α) → RE α
  | [] => .bot
  | c :: cs => if EBA.models c.1 a then c.2 else firstMatch a cs

/-- `live_states::step` on a character: guards are tried in order and the
first one that holds gives the next state; if none holds, the next state is
`∅` (`mk_empty`). -/
def step (cofs : RE α → List (α × RE α)) (r : RE α) (a : σ) : RE α :=
  firstMatch a (cofs r)

/-- The state reached from `r` by reading `u`. -/
def stepWord (cofs : RE α → List (α × RE α)) : RE α → List σ → RE α
  | r, [] => r
  | r, a :: u => stepWord cofs (step cofs r a) u

/-- `u` satisfies the reach view `View(q, t)` under the cofactors `cofs`. -/
abbrev ReachB (cofs : RE α → List (α × RE α)) (q : RE α) (u : List σ) (t : RE α) : Prop :=
  stepWord cofs q u = t

theorem reachB_nil {cofs : RE α → List (α × RE α)} {q t : RE α} :
    ReachB cofs q ([] : List σ) t ↔ q = t :=
  Iff.rfl

theorem reachB_cons {cofs : RE α → List (α × RE α)} {q t : RE α} {a : σ} {u : List σ} :
    ReachB cofs q (a :: u) t ↔ ReachB cofs (step cofs q a) u t :=
  Iff.rfl

theorem firstMatch_cases (a : σ) :
    ∀ cs : List (α × RE α),
      (∃ c ∈ cs, EBA.models c.1 a = true ∧ firstMatch a cs = c.2) ∨
        (firstMatch a cs = .bot ∧ ∀ c ∈ cs, EBA.models c.1 a = false) := by
  intro cs
  induction cs with
  | nil => exact Or.inr ⟨rfl, fun _ hc => (List.not_mem_nil hc).elim⟩
  | cons c cs ih =>
    cases hc : EBA.models c.1 a with
    | true =>
      refine Or.inl ⟨c, List.mem_cons_self .., hc, ?_⟩
      simp only [firstMatch, hc, ite_true]
    | false =>
      rcases ih with ⟨d, hd, hda, he⟩ | ⟨he, hall⟩
      · refine Or.inl ⟨d, List.mem_cons_of_mem _ hd, hda, ?_⟩
        simp only [firstMatch, hc, Bool.false_eq_true, ite_false]
        exact he
      · refine Or.inr ⟨?_, fun d hd => ?_⟩
        · simp only [firstMatch, hc, Bool.false_eq_true, ite_false]
          exact he
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact hc
          · exact hall d hd

theorem stepWord_append (cofs : RE α → List (α × RE α)) :
    ∀ (r : RE α) (u v : List σ),
      stepWord cofs r (u ++ v) = stepWord cofs (stepWord cofs r u) v := by
  intro r u v
  induction u generalizing r with
  | nil => rfl
  | cons a u ih => exact ih (step cofs r a)

theorem reachB_append {cofs : RE α → List (α × RE α)} {q t : RE α} {u v : List σ} :
    ReachB cofs q (u ++ v) t ↔ ReachB cofs (stepWord cofs q u) v t := by
  rw [ReachB, ReachB, stepWord_append]

/-- With sound and complete cofactors, a step is a derivative. -/
theorem step_correct {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) (r : RE α) (a : σ) (v : List σ) :
    L (step cofs r a) v ↔ L r (a :: v) := by
  rcases firstMatch_cases a (cofs r) with ⟨c, hcm, hca, he⟩ | ⟨he, hall⟩
  · rw [step, he]
    exact hs r c hcm a hca v
  · rw [step, he]
    refine ⟨False.elim, fun h => ?_⟩
    obtain ⟨c, hcm, hca, -⟩ := hc r a v h
    rw [hall c hcm] at hca
    cases hca

theorem step_sound {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    {r : RE α} {a : σ} {v : List σ} (h : L (step cofs r a) v) : L r (a :: v) := by
  rcases firstMatch_cases a (cofs r) with ⟨c, hcm, hca, he⟩ | ⟨he, -⟩
  · rw [step, he] at h
    exact (hs r c hcm a hca v).mp h
  · rw [step, he] at h
    exact False.elim h

theorem stepWord_correct {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) :
    ∀ (r : RE α) (u v : List σ), L (stepWord cofs r u) v ↔ L r (u ++ v) := by
  intro r u v
  induction u generalizing r with
  | nil => exact Iff.rfl
  | cons a u ih => exact (ih (step cofs r a)).trans (step_correct hs hc r a (u ++ v))

/-- Soundness alone suffices in this direction. -/
theorem lang_of_stepWord {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs) :
    ∀ (r : RE α) (u v : List σ), L (stepWord cofs r u) v → L r (u ++ v) := by
  intro r u v
  induction u generalizing r with
  | nil => exact id
  | cons a u ih => exact fun h => step_sound hs (ih (step cofs r a) h)

/-- The first-match state and the iterated derivative have the same
language. -/
theorem stepWord_lang_iterDerivative {cofs : RE α → List (α × RE α)}
    (hs : CofsSound (σ := σ) cofs) (hc : CofsComplete (σ := σ) cofs) (r : RE α)
    (u v : List σ) : L (stepWord cofs r u) v ↔ L (iterDerivative u r) v :=
  (stepWord_correct hs hc r u v).trans (iterDerivative_correct r u v).symm

/-- Theorem [View] for first-match reach views: `u ++ v ∈ L(q)` iff `u`
drives `q` to a state other than `∅` that accepts `v`. -/
theorem viewB {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) (q : RE α) (u v : List σ) :
    L q (u ++ v) ↔ ∃ t, ReachB cofs q u t ∧ t ≠ RE.bot ∧ L t v := by
  constructor
  · intro h
    have h' := (stepWord_correct hs hc q u v).mpr h
    refine ⟨stepWord cofs q u, rfl, fun hb => ?_, h'⟩
    rw [hb] at h'
    exact h'
  · rintro ⟨t, ht, -, hLt⟩
    have e : stepWord cofs q u = t := ht
    subst e
    exact (stepWord_correct hs hc q u v).mp hLt

/-! ## The step with an undecided guard

`live_states::step` rewrites each guard at the element and gives up with
`null` on the first guard it can decide neither way. The callers then skip a
reach view, and step a membership view with `mk_derivative` instead (the
loop over the leading elements in `mem_char_split::split`, and
`mem_split::der_elem`). -/

/-- `live_states::step` with the guard evaluator `ev` at the element. -/
def stepO (ev : α → Option Bool) : List (α × RE α) → Option (RE α)
  | [] => some .bot
  | c :: cs =>
    match ev c.1 with
    | some true => some c.2
    | some false => stepO ev cs
    | none => none

/-- The guard evaluator is right at the character `a` whenever it answers. -/
def EvSoundAt (ev : α → Option Bool) (a : σ) : Prop :=
  ∀ g b, ev g = some b → EBA.models g a = b

/-- When the evaluator answers, it answers the first-match step. -/
theorem stepO_sound {ev : α → Option Bool} {a : σ} (hev : EvSoundAt ev a) :
    ∀ (cs : List (α × RE α)) (t : RE α), stepO ev cs = some t → t = firstMatch a cs := by
  intro cs
  induction cs with
  | nil =>
    intro t h
    cases h
    exact rfl
  | cons c cs ih =>
    intro t h
    rw [stepO] at h
    split at h
    · rename_i hc
      cases h
      have hm : EBA.models c.1 a = true := hev c.1 true hc
      simp only [firstMatch, hm, ite_true]
    · rename_i hc
      have hm : EBA.models c.1 a = false := hev c.1 false hc
      simp only [firstMatch, hm, Bool.false_eq_true, ite_false]
      exact ih t h
    · cases h

/-- The membership step: `live_states::step`, or the fallback `fb` (the
`mk_derivative` of the element) when a guard is undecided. -/
def stepM (ev : α → Option Bool) (cofs : RE α → List (α × RE α)) (fb : RE α → RE α)
    (r : RE α) : RE α :=
  (stepO ev (cofs r)).getD (fb r)

/-- A membership step is a derivative, whichever branch it takes. -/
theorem stepM_correct {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) {ev : α → Option Bool} {a : σ} (hev : EvSoundAt ev a)
    {fb : RE α → RE α} {r : RE α} (hfb : ∀ v, L (fb r) v ↔ L r (a :: v)) (v : List σ) :
    L (stepM ev cofs fb r) v ↔ L r (a :: v) := by
  unfold stepM
  cases h : stepO ev (cofs r) with
  | none => exact hfb v
  | some t =>
    rw [stepO_sound hev (cofs r) t h]
    exact step_correct hs hc r a v

/-! ## The cofactor graph

`expand_state` (`seq_regex_live.cpp`) adds an edge from `r` to the target
of every cofactor of `r` other than `∅`, whatever its guard, and
`mark_live` marks the states that reach an accepting one. -/

/-- The cofactors of `∅` are empty: `get_cofactors_rec` drops `∅` leaves. -/
def BotSink (cofs : RE α → List (α × RE α)) : Prop := cofs .bot = []

theorem step_bot {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) (a : σ) :
    step cofs .bot a = .bot := by
  have hb : cofs .bot = [] := hbot
  simp only [step, hb, firstMatch]

theorem stepWord_bot {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) :
    ∀ u : List σ, stepWord cofs .bot u = .bot := by
  intro u
  induction u with
  | nil => rfl
  | cons a u ih =>
    show stepWord cofs (step cofs .bot a) u = .bot
    rw [step_bot hbot a]
    exact ih

/-- An edge of the search graph. -/
def GEdge (cofs : RE α → List (α × RE α)) (r s : RE α) : Prop :=
  ∃ c ∈ cofs r, c.2 = s ∧ s ≠ .bot

/-- Reachability in the search graph. -/
inductive GReach (cofs : RE α → List (α × RE α)) : RE α → RE α → Prop
  | refl (r : RE α) : GReach cofs r r
  | cons {r s t : RE α} : GEdge cofs r s → GReach cofs s t → GReach cofs r t

theorem GReach.trans {cofs : RE α → List (α × RE α)} {r s t : RE α}
    (h1 : GReach cofs r s) (h2 : GReach cofs s t) : GReach cofs r t := by
  induction h1 with
  | refl => exact h2
  | cons he _ ih => exact .cons he (ih h2)

/-- The search never reaches `∅` from a root other than `∅`, so a stored
reach target is never `∅`. -/
theorem GReach.ne_bot {cofs : RE α → List (α × RE α)} {r s : RE α}
    (h : GReach cofs r s) (hr : r ≠ .bot) : s ≠ .bot := by
  induction h with
  | refl => exact hr
  | cons he _ ih =>
    obtain ⟨_, _, _, hne⟩ := he
    exact ih hne

/-- `s` is live for a view rooted at `q` whose accepting states are `acc`:
the search reaches it, and it reaches an accepting state. Membership views
accept the states that may be nullable (`nullable(id) != 0`), reach views
their target (`accepting` in `seq_regex_live.cpp`). -/
def LiveFor (cofs : RE α → List (α × RE α)) (acc : RE α → Prop) (q s : RE α) : Prop :=
  GReach cofs q s ∧ ∃ f, GReach cofs s f ∧ acc f

/-- `ts` holds every live state of the view: the live frontier of a search
that completed without failure. -/
def LiveComplete (cofs : RE α → List (α × RE α)) (acc : RE α → Prop) (q : RE α)
    (ts : List (RE α)) : Prop :=
  ∀ s, LiveFor cofs acc q s → s ∈ ts

theorem gedge_of_step {cofs : RE α → List (α × RE α)} {r : RE α} {a : σ}
    (h : step cofs r a ≠ .bot) : GEdge cofs r (step cofs r a) := by
  rcases firstMatch_cases a (cofs r) with ⟨c, hcm, -, he⟩ | ⟨he, -⟩
  · exact ⟨c, hcm, he.symm, h⟩
  · exact absurd he h

/-- A state reached by a prefix of a word of the language is reached by the
search. -/
theorem greach_of_lang {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs) :
    ∀ (r : RE α) (u v : List σ), L (stepWord cofs r u) v → GReach cofs r (stepWord cofs r u) := by
  intro r u v
  induction u generalizing r with
  | nil => exact fun _ => .refl r
  | cons a u ih =>
    intro h
    have hne : step cofs r a ≠ .bot := by
      intro hb
      have h' := lang_of_stepWord hs (step cofs r a) u v h
      rw [hb] at h'
      exact h'
    exact .cons (gedge_of_step hne) (ih (step cofs r a) h)

/-- A reached state other than `∅` is reached by the search. -/
theorem greach_of_stepWord {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) :
    ∀ (r : RE α) (u : List σ), stepWord cofs r u ≠ .bot → GReach cofs r (stepWord cofs r u) := by
  intro r u
  induction u generalizing r with
  | nil => exact fun _ => .refl r
  | cons a u ih =>
    intro h
    have hne : step cofs r a ≠ .bot := by
      intro hb
      apply h
      show stepWord cofs (step cofs r a) u = .bot
      rw [hb]
      exact stepWord_bot hbot u
    exact .cons (gedge_of_step hne) (ih (step cofs r a) h)

/-! ## `mem_split`

`mem_split` splits a constraint on `x · rest` at the live states of the
view: `x` drives the root to a live state `s`, and `rest` continues from
`s`. Membership views accept every nullable state, reach views their
target. -/

/-- A membership constraint on `u ++ v` splits at a live state. -/
theorem live_split_mem {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) {acc : RE α → Prop} (hacc : ∀ s, null s = true → acc s)
    {q : RE α} {u v : List σ} (h : L q (u ++ v)) :
    ∃ s, ReachB cofs q u s ∧ LiveFor cofs acc q s ∧ L s v := by
  have hsv : L (stepWord cofs q u) v := (stepWord_correct hs hc q u v).mpr h
  have hf : L (stepWord cofs (stepWord cofs q u) v) [] := by
    refine (stepWord_correct hs hc _ v []).mpr ?_
    rw [List.append_nil]
    exact hsv
  exact ⟨stepWord cofs q u, rfl,
    ⟨greach_of_lang hs q u v hsv, _, greach_of_lang hs _ v [] hf, hacc _ ((null_correct _).mpr hf)⟩,
    hsv⟩

/-- A reach constraint on `u ++ v` splits at a live state. -/
theorem live_split_reach {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) {q T : RE α}
    (hT : T ≠ .bot) {u v : List σ} (h : ReachB cofs q (u ++ v) T) :
    ∃ s, ReachB cofs q u s ∧ LiveFor cofs (· = T) q s ∧ ReachB cofs s v T := by
  have e : stepWord cofs (stepWord cofs q u) v = T := reachB_append.mp h
  have hsne : stepWord cofs q u ≠ .bot := by
    intro hb
    rw [hb, stepWord_bot hbot v] at e
    exact hT e.symm
  have hT' : stepWord cofs (stepWord cofs q u) v ≠ .bot := fun hb => hT (e.symm.trans hb)
  have hg := greach_of_stepWord hbot (stepWord cofs q u) v hT'
  rw [e] at hg
  exact ⟨stepWord cofs q u, rfl, ⟨greach_of_stepWord hbot q u hsne, T, hg, rfl⟩, e⟩

/-- A completed search enumerates the split states of a membership. -/
theorem split_mem_enum {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) {acc : RE α → Prop} (hacc : ∀ s, null s = true → acc s)
    {q : RE α} {ts : List (RE α)} (hts : LiveComplete cofs acc q ts) {u v : List σ}
    (h : L q (u ++ v)) : ∃ s ∈ ts, ReachB cofs q u s ∧ L s v := by
  obtain ⟨s, hr, hl, hsv⟩ := live_split_mem hs hc hacc h
  exact ⟨s, hts s hl, hr, hsv⟩

/-- A completed search enumerates the split states of a reach view. -/
theorem split_reach_enum {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) {q T : RE α}
    (hT : T ≠ .bot) {ts : List (RE α)} (hts : LiveComplete cofs (· = T) q ts) {u v : List σ}
    (h : ReachB cofs q (u ++ v) T) : ∃ s ∈ ts, ReachB cofs q u s ∧ ReachB cofs s v T := by
  obtain ⟨s, hr, hl, hsT⟩ := live_split_reach hbot hT h
  exact ⟨s, hts s hl, hr, hsT⟩

/-- A chain of views `q = s₀ →u₁ s₁ →u₂ ⋯ →uₙ sₙ = t` under the view relation
`R`: the successive splits of `mem_split` on `x₁ ⋯ xₙ`. -/
inductive ViewChain (R : RE α → List σ → RE α → Prop) : RE α → List (List σ) → RE α → Prop
  | nil (q : RE α) : ViewChain R q [] q
  | cons {q s t : RE α} {u : List σ} {us : List (List σ)} :
      R q u s → ViewChain R s us t → ViewChain R q (u :: us) t

omit [EBA α σ] in
theorem ViewChain.mono {R R' : RE α → List σ → RE α → Prop}
    (hR : ∀ q u s, R q u s → R' q u s) {q t : RE α} {us : List (List σ)}
    (h : ViewChain R q us t) : ViewChain R' q us t := by
  induction h with
  | nil q => exact .nil q
  | cons hr _ ih => exact .cons (hR _ _ _ hr) ih

/-- A chain of reach views is one reach view on the concatenation. -/
theorem chain_reachB_iff (cofs : RE α → List (α × RE α)) :
    ∀ (us : List (List σ)) (q t : RE α),
      ViewChain (ReachB cofs) q us t ↔ ReachB cofs q us.flatten t := by
  intro us
  induction us with
  | nil =>
    intro q t
    constructor
    · intro h
      cases h
      exact rfl
    · intro h
      have e : q = t := h
      subst e
      exact .nil _
  | cons u us ih =>
    intro q t
    rw [List.flatten_cons, reachB_append]
    constructor
    · intro h
      cases h with
      | cons hr hc =>
        have e : stepWord cofs q u = _ := hr
        subst e
        exact (ih _ t).mp hc
    · intro h
      exact .cons rfl ((ih _ t).mpr h)

/-- `mem_split` on a membership, iterated: the chain of live states. -/
theorem chain_mem {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (hc : CofsComplete (σ := σ) cofs) {acc : RE α → Prop} (hacc : ∀ s, null s = true → acc s) :
    ∀ (us : List (List σ)) (q : RE α) (v : List σ), L q (us.flatten ++ v) →
      ∃ t, ViewChain (fun r u s => ReachB cofs r u s ∧ LiveFor cofs acc r s) q us t ∧ L t v := by
  intro us
  induction us with
  | nil => exact fun q _ h => ⟨q, .nil q, h⟩
  | cons u us ih =>
    intro q v h
    rw [List.flatten_cons, List.append_assoc] at h
    obtain ⟨s, hr, hl, hsv⟩ := live_split_mem hs hc hacc h
    obtain ⟨t, hch, ht⟩ := ih s v hsv
    exact ⟨t, .cons ⟨hr, hl⟩ hch, ht⟩

/-- `mem_split` on a reach view, iterated: the chain ends at the target. -/
theorem chain_reach {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) {T : RE α}
    (hT : T ≠ .bot) :
    ∀ (us : List (List σ)) (q : RE α), ReachB cofs q us.flatten T →
      ViewChain (fun r u s => ReachB cofs r u s ∧ LiveFor cofs (· = T) r s) q us T := by
  intro us
  induction us with
  | nil =>
    intro q h
    have e : q = T := h
    subst e
    exact .nil _
  | cons u us ih =>
    intro q h
    rw [List.flatten_cons] at h
    obtain ⟨s, hr, hl, hsT⟩ := live_split_reach hbot hT h
    exact .cons ⟨hr, hl⟩ (ih s hsT)

/-- A chain of views ending in a membership is sound. -/
theorem chain_sound_mem {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    {q t : RE α} {us : List (List σ)} (h : ViewChain (ReachB cofs) q us t) {v : List σ}
    (ht : L t v) : L q (us.flatten ++ v) := by
  induction h with
  | nil => exact ht
  | cons hr _ ih =>
    rw [List.flatten_cons, List.append_assoc]
    have e : stepWord cofs _ _ = _ := hr
    subst e
    exact lang_of_stepWord hs _ _ _ (ih ht)

/-- A chain of reach views is sound, whatever the cofactors. -/
theorem chain_sound_reach {cofs : RE α → List (α × RE α)} {q t : RE α}
    {us : List (List σ)} (h : ViewChain (ReachB cofs) q us t) : ReachB cofs q us.flatten t :=
  (chain_reachB_iff cofs us q t).mp h

/-! ## `mem_char_split`

`mem_char_split` steps the state over the leading characters that are
values, then branches over the cofactors `(g, s)` of the state at the first
symbolic character `ch`: `g(ch)`, and the rest in `View(s, T)`. A state
without cofactors is a conflict. -/

/-- The guards that admit a character agree on the target. The guards of
`get_cofactors_rec` are the path predicates of a decision tree, so at most
one of them admits each character. -/
def GuardsFunctional (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r (a : σ), ∀ c ∈ cofs r, ∀ d ∈ cofs r,
    EBA.models c.1 a = true → EBA.models d.1 a = true → c.2 = d.2

theorem step_eq_of_models {cofs : RE α → List (α × RE α)}
    (hf : GuardsFunctional (σ := σ) cofs) {r : RE α} {c : α × RE α} (hcm : c ∈ cofs r)
    {a : σ} (hca : EBA.models c.1 a = true) : step cofs r a = c.2 := by
  rcases firstMatch_cases a (cofs r) with ⟨d, hdm, hda, he⟩ | ⟨-, hall⟩
  · show firstMatch a (cofs r) = c.2
    rw [he]
    exact hf r a d hdm c hcm hda hca
  · rw [hall c hcm] at hca
    cases hca

/-- The branches of a membership split cover every word. -/
theorem char_split_mem_exhaustive {cofs : RE α → List (α × RE α)}
    (hc : CofsComplete (σ := σ) cofs) {r : RE α} {a : σ} {w : List σ} (h : L r (a :: w)) :
    ∃ c ∈ cofs r, EBA.models c.1 a = true ∧ L c.2 w := by
  obtain ⟨c, hcm, hca, hcl⟩ := hc r a w h
  exact ⟨c, hcm, hca, (hcl w).mpr h⟩

/-- Each branch of a membership split is sound. -/
theorem char_split_mem_sound {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    {r : RE α} {c : α × RE α} (hcm : c ∈ cofs r) {a : σ} (hca : EBA.models c.1 a = true)
    {w : List σ} (h : L c.2 w) : L r (a :: w) :=
  (hs r c hcm a hca w).mp h

/-- A membership whose state has no cofactor is a conflict. -/
theorem char_split_mem_conflict {cofs : RE α → List (α × RE α)}
    (hc : CofsComplete (σ := σ) cofs) {r : RE α} (hnil : cofs r = []) (a : σ) (w : List σ) :
    ¬ L r (a :: w) := by
  intro h
  obtain ⟨c, hcm, -⟩ := char_split_mem_exhaustive hc h
  rw [hnil] at hcm
  exact List.not_mem_nil hcm

/-- The branches of a reach split cover every word: the first cofactor whose
guard holds has a branch. -/
theorem char_split_reach_exhaustive {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs)
    {r T : RE α} (hT : T ≠ .bot) {a : σ} {w : List σ} (h : ReachB cofs r (a :: w) T) :
    ∃ c ∈ cofs r, EBA.models c.1 a = true ∧ ReachB cofs c.2 w T := by
  have h' : stepWord cofs (firstMatch a (cofs r)) w = T := h
  rcases firstMatch_cases a (cofs r) with ⟨c, hcm, hca, he⟩ | ⟨he, -⟩
  · rw [he] at h'
    exact ⟨c, hcm, hca, h'⟩
  · rw [he, stepWord_bot hbot w] at h'
    exact absurd h'.symm hT

/-- Each branch of a reach split is sound when the guards are functional:
its cofactor is then the one `live_states::step` takes. -/
theorem char_split_reach_sound {cofs : RE α → List (α × RE α)}
    (hf : GuardsFunctional (σ := σ) cofs) {r T : RE α} {c : α × RE α} (hcm : c ∈ cofs r)
    {a : σ} (hca : EBA.models c.1 a = true) {w : List σ} (h : ReachB cofs c.2 w T) :
    ReachB cofs r (a :: w) T := by
  rw [reachB_cons, step_eq_of_models hf hcm hca]
  exact h

/-- A reach view whose state has no cofactor is a conflict. -/
theorem char_split_reach_conflict {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs)
    {r T : RE α} (hT : T ≠ .bot) (hnil : cofs r = []) (a : σ) (w : List σ) :
    ¬ ReachB cofs r (a :: w) T := by
  intro h
  obtain ⟨c, hcm, -⟩ := char_split_reach_exhaustive hbot hT h
  rw [hnil] at hcm
  exact List.not_mem_nil hcm

/-! ## Light-Antimirov reachability

`seq::monadic` explores cofactors as a nondeterministic automaton: every
cofactor whose guard admits the character is a transition. Its views are
membership views, so only the languages of the reached states matter. -/

/-- `u` drives `q` to `t` along cofactors whose guards admit its
characters. -/
inductive ReachA (cofs : RE α → List (α × RE α)) : RE α → List σ → RE α → Prop
  | nil (r : RE α) : ReachA cofs r [] r
  | cons {r t : RE α} {a : σ} {u : List σ} {c : α × RE α} :
      c ∈ cofs r → EBA.models c.1 a = true → ReachA cofs c.2 u t → ReachA cofs r (a :: u) t

/-- Every transition is sound. -/
def CofsSoundA (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r, ∀ c ∈ cofs r, ∀ a : σ, EBA.models c.1 a = true → ∀ v, L c.2 v → L r (a :: v)

/-- Every word of a residual is accepted along some transition. -/
def CofsCompleteA (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r (a : σ) (w : List σ), L r (a :: w) → ∃ c ∈ cofs r, EBA.models c.1 a = true ∧ L c.2 w

theorem cofsSoundA_of_sound {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs) :
    CofsSoundA (σ := σ) cofs :=
  fun r c hcm a hca v h => (hs r c hcm a hca v).mp h

theorem cofsCompleteA_of_complete {cofs : RE α → List (α × RE α)}
    (hc : CofsComplete (σ := σ) cofs) : CofsCompleteA (σ := σ) cofs :=
  fun _ _ _ h => char_split_mem_exhaustive hc h

theorem lang_of_reachA {cofs : RE α → List (α × RE α)} (hsA : CofsSoundA (σ := σ) cofs)
    {q t : RE α} {u : List σ} (h : ReachA cofs q u t) {v : List σ} (hv : L t v) :
    L q (u ++ v) := by
  induction h with
  | nil => exact hv
  | cons hcm hca _ ih => exact hsA _ _ hcm _ hca _ (ih hv)

theorem reachA_of_lang {cofs : RE α → List (α × RE α)} (hcA : CofsCompleteA (σ := σ) cofs) :
    ∀ (q : RE α) (u v : List σ), L q (u ++ v) → ∃ t, ReachA cofs q u t ∧ L t v := by
  intro q u v
  induction u generalizing q with
  | nil => exact fun h => ⟨q, .nil q, h⟩
  | cons a u ih =>
    intro h
    obtain ⟨c, hcm, hca, hcl⟩ := hcA q a (u ++ v) h
    obtain ⟨t, hr, ht⟩ := ih c.2 hcl
    exact ⟨t, .cons hcm hca hr, ht⟩

/-- Theorem [View] for light-Antimirov views. -/
theorem viewA {cofs : RE α → List (α × RE α)} (hsA : CofsSoundA (σ := σ) cofs)
    (hcA : CofsCompleteA (σ := σ) cofs) (q : RE α) (u v : List σ) :
    L q (u ++ v) ↔ ∃ t, ReachA cofs q u t ∧ L t v :=
  ⟨reachA_of_lang hcA q u v, fun ⟨_, hr, ht⟩ => lang_of_reachA hsA hr ht⟩

theorem ReachA.append {cofs : RE α → List (α × RE α)} {q s t : RE α} {u v : List σ}
    (h1 : ReachA cofs q u s) (h2 : ReachA cofs s v t) : ReachA cofs q (u ++ v) t := by
  induction h1 with
  | nil => exact h2
  | cons hcm hca _ ih => exact .cons hcm hca (ih h2)

theorem ReachA.split {cofs : RE α → List (α × RE α)} {t : RE α} {v : List σ} :
    ∀ (q : RE α) (u : List σ), ReachA cofs q (u ++ v) t →
      ∃ s, ReachA cofs q u s ∧ ReachA cofs s v t := by
  intro q u
  induction u generalizing q with
  | nil => exact fun h => ⟨q, .nil q, h⟩
  | cons a u ih =>
    intro h
    cases h with
    | cons hcm hca hr =>
      obtain ⟨s, h1, h2⟩ := ih _ hr
      exact ⟨s, .cons hcm hca h1, h2⟩

/-- A chain of light-Antimirov views is one view on the concatenation. -/
theorem chain_reachA_iff (cofs : RE α → List (α × RE α)) :
    ∀ (us : List (List σ)) (q t : RE α),
      ViewChain (ReachA cofs) q us t ↔ ReachA cofs q us.flatten t := by
  intro us
  induction us with
  | nil =>
    intro q t
    constructor
    · intro h
      cases h
      exact .nil _
    · intro h
      cases h
      exact .nil _
  | cons u us ih =>
    intro q t
    rw [List.flatten_cons]
    constructor
    · intro h
      cases h with
      | cons hr hc => exact hr.append ((ih _ t).mp hc)
    · intro h
      obtain ⟨s, h1, h2⟩ := ReachA.split q u h
      exact .cons h1 ((ih s t).mpr h2)

/-- No cofactor targets `∅`: `get_cofactors_rec` drops `∅` leaves. -/
def CofsNoBot (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r, ∀ c ∈ cofs r, c.2 ≠ .bot

/-- A light-Antimirov path is a path of the search graph. -/
theorem greach_of_reachA {cofs : RE α → List (α × RE α)} (hnb : CofsNoBot cofs) {q t : RE α}
    {u : List σ} (h : ReachA cofs q u t) : GReach cofs q t := by
  induction h with
  | nil r => exact .refl r
  | cons hcm _ _ ih => exact .cons ⟨_, hcm, rfl, hnb _ _ hcm⟩ ih

theorem ReachA.ne_bot {cofs : RE α → List (α × RE α)} (hnb : CofsNoBot cofs) {q t : RE α}
    {u : List σ} (h : ReachA cofs q u t) (hq : q ≠ .bot) : t ≠ .bot := by
  induction h with
  | nil => exact hq
  | cons hcm _ _ ih => exact ih (hnb _ _ hcm)

/-- A light-Antimirov path to a state that accepts a word is a path of the
search graph, whatever the targets of the cofactors: the states on it
accept words, so none of them is `∅`. -/
theorem greach_of_reachA_lang {cofs : RE α → List (α × RE α)} (hsA : CofsSoundA (σ := σ) cofs)
    {q t : RE α} {u : List σ} (h : ReachA cofs q u t) {v : List σ} (hv : L t v) :
    GReach cofs q t := by
  induction h with
  | nil r => exact .refl r
  | cons hcm _ hr ih =>
    refine .cons ⟨_, hcm, rfl, fun hb => ?_⟩ (ih hv)
    have h' := lang_of_reachA hsA hr hv
    rw [hb] at h'
    exact h'

/-- `mem_split` over light-Antimirov views: a membership on `u ++ v` splits
at a live state. -/
theorem live_split_memA {cofs : RE α → List (α × RE α)} (hsA : CofsSoundA (σ := σ) cofs)
    (hcA : CofsCompleteA (σ := σ) cofs) {acc : RE α → Prop} (hacc : ∀ s, null s = true → acc s)
    {q : RE α} {u v : List σ} (h : L q (u ++ v)) :
    ∃ s, ReachA cofs q u s ∧ LiveFor cofs acc q s ∧ L s v := by
  obtain ⟨s, hr, hsv⟩ := reachA_of_lang hcA q u v h
  have hsv' : L s (v ++ []) := by
    rw [List.append_nil]
    exact hsv
  obtain ⟨f, hf, hfn⟩ := reachA_of_lang hcA s v [] hsv'
  exact ⟨s, hr, ⟨greach_of_reachA_lang hsA hr hsv, f, greach_of_reachA_lang hsA hf hfn,
    hacc f ((null_correct f).mpr hfn)⟩, hsv⟩

/-- `mem_split` over light-Antimirov views, iterated. -/
theorem chain_memA {cofs : RE α → List (α × RE α)} (hsA : CofsSoundA (σ := σ) cofs)
    (hcA : CofsCompleteA (σ := σ) cofs) {acc : RE α → Prop} (hacc : ∀ s, null s = true → acc s) :
    ∀ (us : List (List σ)) (q : RE α) (v : List σ), L q (us.flatten ++ v) →
      ∃ t, ViewChain (fun r u s => ReachA cofs r u s ∧ LiveFor cofs acc r s) q us t ∧ L t v := by
  intro us
  induction us with
  | nil => exact fun q _ h => ⟨q, .nil q, h⟩
  | cons u us ih =>
    intro q v h
    rw [List.flatten_cons, List.append_assoc] at h
    obtain ⟨s, hr, hl, hsv⟩ := live_split_memA hsA hcA hacc h
    obtain ⟨t, hch, ht⟩ := ih s v hsv
    exact ⟨t, .cons ⟨hr, hl⟩ hch, ht⟩

/-- A first-match path to a state other than `∅` is a light-Antimirov
path. -/
theorem reachA_of_stepWord {cofs : RE α → List (α × RE α)} (hbot : BotSink cofs) :
    ∀ (q : RE α) (u : List σ), stepWord cofs q u ≠ .bot →
      ReachA cofs q u (stepWord cofs q u) := by
  intro q u
  induction u generalizing q with
  | nil => exact fun _ => .nil q
  | cons a u ih =>
    intro h
    have h' : stepWord cofs (firstMatch a (cofs q)) u ≠ .bot := h
    rcases firstMatch_cases a (cofs q) with ⟨c, hcm, hca, he⟩ | ⟨he, -⟩
    · rw [he] at h'
      have hr := ih c.2 h'
      show ReachA cofs q (a :: u) (stepWord cofs (firstMatch a (cofs q)) u)
      rw [he]
      exact .cons hcm hca hr
    · rw [he, stepWord_bot hbot u] at h'
      exact (h' rfl).elim

/-- On functional guards, a light-Antimirov path is the first-match path. -/
theorem reachB_of_reachA {cofs : RE α → List (α × RE α)} (hf : GuardsFunctional (σ := σ) cofs)
    {q t : RE α} {u : List σ} (h : ReachA cofs q u t) : ReachB cofs q u t := by
  induction h with
  | nil => exact rfl
  | cons hcm hca _ ih =>
    rw [reachB_cons, step_eq_of_models hf hcm hca]
    exact ih

/-- On functional guards, light-Antimirov and first-match reachability agree
from every state other than `∅`. -/
theorem reachA_iff_reachB {cofs : RE α → List (α × RE α)} (hf : GuardsFunctional (σ := σ) cofs)
    (hbot : BotSink cofs) (hnb : CofsNoBot cofs) {q t : RE α} (hq : q ≠ .bot) {u : List σ} :
    ReachA cofs q u t ↔ ReachB cofs q u t ∧ t ≠ .bot := by
  constructor
  · intro h
    exact ⟨reachB_of_reachA hf h, h.ne_bot hnb hq⟩
  · rintro ⟨h, ht⟩
    have e : stepWord cofs q u = t := h
    subst e
    exact reachA_of_stepWord hbot q u ht

/-- With the linear form of the symbolic derivative as cofactors,
light-Antimirov reachability is `AutReaches`. -/
theorem reachA_LF_iff_AutReaches (q : RE α) (u : List σ) (t : RE α) :
    ReachA (fun r => LF (sder (σ := σ) r)) q u t ↔ AutReaches q u t := by
  induction u generalizing q with
  | nil =>
    constructor
    · intro h
      cases h
      exact rfl
    · intro h
      have e : q = t := h
      subst e
      exact .nil _
  | cons a u ih =>
    show _ ↔ ∃ p ∈ LF (sder (σ := σ) q), EBA.models p.1 a = true ∧ AutReaches p.2 u t
    constructor
    · intro h
      cases h with
      | cons hcm hca hr => exact ⟨_, hcm, hca, (ih _).mp hr⟩
    · rintro ⟨p, hp, hpa, hr⟩
      exact .cons hp hpa ((ih _).mpr hr)

/-- … so that automaton is deterministic: it reaches exactly the iterated
derivative. -/
theorem reachA_LF_iff_iterDerivative (q : RE α) (u : List σ) (t : RE α) :
    ReachA (fun r => LF (sder (σ := σ) r)) q u t ↔ iterDerivative u q = t :=
  (reachA_LF_iff_AutReaches q u t).trans (AutReaches_iff_iterDerivative q u t)

/-! ## The cofactors of `derivative_cofactors` -/

/-- What the views need of the cofactors. -/
structure BrzContract (cofs : RE α → List (α × RE α)) : Prop where
  sound : CofsSound (σ := σ) cofs
  complete : CofsComplete (σ := σ) cofs
  functional : GuardsFunctional (σ := σ) cofs
  botSink : BotSink cofs
  noBot : CofsNoBot cofs

section Z3
variable [DecidableEq α] [TotalOrder (RE α)]

/-- A cofactor whose guard admits `a` targets the cleaned leaf that the
transition term selects at `a`. -/
theorem cofsRec_target {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    ∀ (T : TTerm α σ) (P : Path α), ∀ x ∈ cofsRec cfg P T, ∀ a : σ,
      EBA.models x.1 a = true → PathSat P a ∧ x.2 = cleanLeaf (T.eval a) := by
  intro T
  induction T with
  | leaf r =>
    intro P x hx a ha
    rw [cofsRec] at hx
    split at hx
    · exact (List.not_mem_nil hx).elim
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨(models_pathPred P a).mp ha, rfl⟩
  | ite c t e iht ihe =>
    intro P x hx a ha
    rw [cofsRec, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨hP, hc, hx⟩ := cofsBranch_sound hcfg
        (fun x a => x.2 = cleanLeaf (t.eval a)) iht P c true x hx a ha
      refine ⟨hP, ?_⟩
      rw [TTerm.eval_ite_true hc]
      exact hx
    · obtain ⟨hP, hc, hx⟩ := cofsBranch_sound hcfg
        (fun x a => x.2 = cleanLeaf (e.eval a)) ihe P c false x hx a ha
      refine ⟨hP, ?_⟩
      rw [TTerm.eval_ite_false hc]
      exact hx

theorem z3CofsS_target {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) (r : RE α) :
    ∀ x ∈ z3CofsS (σ := σ) cfg r, ∀ a : σ, EBA.models x.1 a = true →
      x.2 = cleanLeaf ((z3Derive (σ := σ) cfg r).eval a) :=
  fun x hx a ha => (cofsRec_target hcfg (z3Derive cfg r) [] x hx a ha).2

theorem z3CofsS_functional {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    GuardsFunctional (σ := σ) (z3CofsS (σ := σ) cfg) := by
  intro r a c hc d hd hca hda
  rw [z3CofsS_target hcfg r c hc a hca, z3CofsS_target hcfg r d hd a hda]

/-- `derive_core` maps `∅` to the leaf `∅`, which `get_cofactors_rec` drops. -/
theorem z3CofsS_bot (cfg : DeriveCfg α) : BotSink (z3CofsS (σ := σ) cfg) :=
  rfl

theorem z3CofsS_noBot (cfg : DeriveCfg α) : CofsNoBot (z3CofsS (σ := σ) cfg) := by
  intro r x hx hb
  obtain ⟨l, -, h2, hne⟩ := cofsRec_leaves cfg (z3Derive (σ := σ) cfg r) [] x hx
  rw [← h2, hb] at hne
  cases hne

/-- The cofactors of `derivative_cofactors` meet the contract under every
sound configuration of the derivative engine. -/
theorem z3CofsS_contract {cfg : DeriveCfg α} (hcfg : cfg.Sound (σ := σ)) :
    BrzContract (σ := σ) (z3CofsS (σ := σ) cfg) where
  sound := z3CofsS_sound hcfg
  complete := z3CofsS_complete hcfg
  functional := z3CofsS_functional hcfg
  botSink := z3CofsS_bot cfg
  noBot := z3CofsS_noBot cfg

end Z3

end Z3SeqProofs.NSeq
