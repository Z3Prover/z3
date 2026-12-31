import Z3SeqProofs.Resplit.ViewSplit

/-!
# The search of `seq::monadic` refines `Decide`

`monSearch` (`Monadic.lean`) models one oriented run of the search of
`seq::monadic` (`src/ast/seq/seq_monadic.cpp`) as the list of its events,
in the order of the depth-first search: `some g` for each solution, with
its groups `g`, and `none` for each candidate that the search abandons
undecided. This module relates the answers of the engine to `Decide` with
the view split of the engine (`monOps`, `ViewSplit.lean`).

* Answers. `monResult` is the answer of `monadic::run_search` on the
  events: the first solution, `l_false` when there is no event, and
  `l_undef` when every event is undecided (`m_any_undef`). A run that gives
  up (`m_giveup`) stops after a prefix of the events, and answers as the
  whole search does, or `l_undef` (`cutResult_cases`).
* Read-offs of solutions are sound. When the read-off of a solution
  (`monWord`) answers for every variable with words of the products of its
  views, the words satisfy the views of the groups (`monWord_groupsSat`),
  and an assignment that satisfies the views of the groups satisfies the
  memberships (`monSearch_sat`). This needs only `der_elem` and `nullable`
  to be right: the live frontier and the product tests only prune, and a
  product test that wrongly answers `l_true` only makes a sound read-off
  fail, so that `monadic::materialize_all` does not answer `l_true`.
  `Solved` closes the solutions under the reversed attempts and the
  relaxations of `monadic::decide`, and each of its models satisfies the
  memberships (`Solved.sound`). `refuted_of_unsat` gives `Refuted` for
  `l_false`.
* With an exact oracle (`OracleExact`), the search is `Decide`: its events
  are the disjuncts of the normal form of `⋀ⱼ Reduce(uⱼ, rⱼ)` that pass the
  test of `Decide`, in order, each as the groups of a solution
  (`monSearch_eq_dnf`). So a search that runs to the end answers `l_false`
  iff `Decide` does, iff no assignment satisfies the memberships
  (`monSearch_nil_iff_decide`, `monSearch_nil_iff`), and never `l_undef`
  (`monResult_ne_undef`). Its first solution is the first disjunct that
  passes the test of `Decide`, reversed (`monResult_sat_iff`), which
  `Ops.solve` reads off (`monSearch_solve`). The engine's read-off of that
  solution gives the word of `Ops.sol` to every variable that a view
  constrains (`monWord_sol`), answers for every variable
  (`monSearch_readOff`), and satisfies the memberships (`monSearch_model`).
  `monSearch_decides` sums this up. A run that the budget cuts short may
  still answer `l_undef` (`cutResult_cases`).

| Step of the engine | Lean |
| --- | --- |
| the answer of a search (`monadic::run_search`) | `monResult`, `cutResult` |
| a leaf (`monadic::leaf`) | `monAll` (`Monadic.lean`) |
| a candidate (`monadic::commit_next`, `monadic::advance_pos`) | `monW`, `tryCand` (`Monadic.lean`) |
| the read-off (`monadic::materialize_recorded`, `monadic::materialize_all`) | `monWord` |
| the test of a model (`monadic::model_accepts`, `monadic::instantiate_word`) | `accepts` |
| a reversed attempt (`monadic::decide_oriented`, `monadic::mk_rev_var`) | `Solved.rev` |
| a relaxation (`monadic::decide_split`, `monadic::record_split_solution`) | `Solved.split` |
| the policies (`monadic::decide`, `monadic::decide_policy`) | `Solved`, `Refuted` (`Monadic.lean`) |

## Modelling choices

* The search stops at its first solution, so a run that gives up
  (`m_giveup`: `monadic::out_of_budget`, or a product test that cannot
  expand its states) has seen a prefix of the events without a solution.
  `cutResult` gives the answer for any prefix.
* `monWord` reads off the views of a variable in the order in which the
  search added them, as `m_groups` and `m_solution` hold them. `pick`
  stands for `dedup_views` followed by `monadic::product_nonempty` with a
  witness word, and a read-off that does not answer `l_true` is
  `pick = none`. A variable without views takes the empty word
  ("unconstrained: any value will do"), where `Ops.sol` takes what the
  test of `⊓ []` answers; any word will do (`Ops.readOff`).
* A reversed attempt solves the reversed memberships in fresh reversed
  variables (`monadic::mk_rev_var`), and `materialize_recorded` reverses
  their words back: the model of the memberships is `V.rev` for the model
  `V` of the reversed ones (`Solved.rev`).
* `record_split_solution` stores the word of each variable as the view of
  `to_re(word)`, so that `materialize_all` reads off the model that
  `model_accepts` tested; `Solved.split` takes that model directly. It also
  clears the search stack and sets `m_any_undef`, so that a later pull of
  an iterator does not resume a search that dropped constraints. Pulls
  after the first (`monadic::enumerate` with `resume`, `monadic::iterate`)
  are not modelled.
* `model_accepts` steps with `der_elem` from the regex over the word that
  `instantiate_word` builds from the model (`evalW`), answers `l_false` at
  the state `∅` (`re().is_empty`, here `= .bot`), and asks `nullable` at
  the end. A failed step (`l_undef`) is not modelled, as `der` is a
  function.
* `group_nonempty` caches its answer by the set of distinct views, so its
  answers are a function of the views (`MonOracle.prod`).
* The refinement of `Decide` assumes an exact oracle: `der_elem` is a
  derivative, `nullable` always answers, the live search never fails and
  finds every live state, and the product test always answers, exactly.
  Such a live search exists only when every state has finitely many live
  states; for Z3's derivative this is the open closure question
  (`DersCover`, `ViewSplit.lean`). With a sound oracle only
  (`MonOracle.Sound`), `l_false` is sound (`monSearch_refutes`,
  `refuted_of_unsat`), so is a read-off of a solution that answers for
  every variable (`monSearch_sat`, `monWord_groupsSat`), and `l_undef` may
  occur.
-/
namespace Z3SeqProofs.Resplit

open Z3SeqProofs.NSeq

variable {α σ S C I : Type}

/-! ## Answers -/

/-- The answer of a search: a solution, `l_false`, or `l_undef`. -/
inductive Ans (G : Type) where
  | sat (g : G)
  | unsat
  | undef

section Answers
variable {G : Type}

/-- The answer of `monadic::run_search` on the events of a whole search:
the first solution, `l_false` when no candidate is left, or `l_undef` when
the candidates left were abandoned undecided (`m_any_undef`). -/
def monResult (es : List (Option G)) : Ans G :=
  match es.findSome? id with
  | some g => .sat g
  | none => if es.isEmpty then .unsat else .undef

/-- The answer of a run that gives up (`m_giveup`) after the events `es`:
the first solution among them, or `l_undef`. -/
def cutResult (es : List (Option G)) : Ans G :=
  match es.findSome? id with
  | some g => .sat g
  | none => .undef

theorem monResult_sat {es : List (Option G)} {g : G} (h : monResult es = .sat g) :
    some g ∈ es := by
  unfold monResult at h
  split at h
  · rename_i g' hg
    obtain ⟨a, ha, he⟩ := List.exists_of_findSome?_eq_some hg
    have e : a = some g' := he
    subst e
    cases h
    exact ha
  · split at h <;> cases h

theorem monResult_unsat {es : List (Option G)} : monResult es = .unsat ↔ es = [] := by
  constructor
  · intro h
    unfold monResult at h
    split at h
    · cases h
    · split at h
      · rename_i hE
        exact List.isEmpty_iff.mp hE
      · cases h
  · rintro rfl
    rfl

/-- A run that gives up answers as the whole search does, or `l_undef`. -/
theorem cutResult_cases (es es' : List (Option G)) :
    cutResult es = .undef ∨ cutResult es = monResult (es ++ es') := by
  unfold cutResult monResult
  rw [List.findSome?_append]
  cases es.findSome? id with
  | none => exact Or.inl rfl
  | some _ => exact Or.inr rfl

/-- A search without undecided events does not answer `l_undef`. -/
theorem monResult_ne_undef_of {es : List (Option G)} (h : ∀ e ∈ es, e ≠ none) :
    monResult es ≠ .undef := by
  unfold monResult
  split
  · intro h'
    cases h'
  · rename_i hn
    split
    · intro h'
      cases h'
    · rename_i hE
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es (fun h0 => hE (List.isEmpty_iff.mpr h0))
      exact absurd (List.findSome?_eq_none_iff.mp hn e he) (h e he)

/-- The search answers with groups `g` iff its first solution is `g`. -/
theorem monResult_eq_sat {es : List (Option G)} {g : G} :
    monResult es = .sat g ↔ es.findSome? id = some g := by
  unfold monResult
  constructor
  · intro h
    split at h
    · rename_i g' hg
      cases h
      exact hg
    · split at h <;> cases h
  · intro h
    split
    · rename_i g' hg
      rw [hg] at h
      cases h
      rfl
    · rename_i hn
      rw [hn] at h
      cases h

end Answers

/-! ## Reversed attempts -/

theorem evalW_reverse' (V : Asg σ S C I) (w : Word σ S C) :
    evalW V w.reverse = (evalW V.rev w).reverse := by
  rw [← evalW_reverse V.rev w, Asg.rev_rev]

section Rev
variable [EBA α σ]

/-- A model of a reversed attempt, reversed, is a model of the memberships. -/
theorem revAll_sat_rev {rv : RE α → Option (RE α)} (hr : RevSound (σ := σ) rv)
    {V : Asg σ S C I} :
    ∀ {ms ms' : List (Memb α σ S C)}, revAll rv ms = some ms' → MonSat V ms' →
      MonSat V.rev ms := by
  intro ms
  induction ms with
  | nil =>
    intro _ _ _ p hp
    exact (List.not_mem_nil hp).elim
  | cons p ms ih =>
    intro ms' h hs
    obtain ⟨w, R⟩ := p
    simp only [revAll] at h
    split at h
    · cases h
    · rename_i R' hR
      cases hm : revAll rv ms with
      | none =>
        rw [hm] at h
        simp at h
      | some ms'' =>
        rw [hm] at h
        have e : ms' = (w.reverse, R') :: ms'' := (Option.some.inj h).symm
        subst e
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · show L R (evalW V.rev w)
          have h1 : L R' (evalW V w.reverse) := hs (w.reverse, R') List.mem_cons_self
          rw [evalW_reverse', hr R R' hR, List.reverse_reverse] at h1
          exact h1
        · exact ih hm (fun q hq => hs q (List.mem_cons_of_mem _ hq)) q hq

/-- A regex accepts a word that each of its conjuncts accepts. -/
theorem splitConj_complete (r : RE α) (u : List σ) (h : ∀ c ∈ splitConj r, L c u) : L r u := by
  induction r with
  | inter r s ihr ihs =>
    exact ⟨ihr fun c hc => h c (List.mem_append_left _ hc),
      ihs fun c hc => h c (List.mem_append_right _ hc)⟩
  | _ => exact h _ List.mem_cons_self

end Rev

/-! ## Solutions are sound -/

section GroupsSat
variable [EBA α σ]

/-- `V` satisfies the views of the groups `g`. -/
def GroupsSat (T : Transitions α) {m : Mode} (V : Asg σ S C I) (g : MonGroups α S m) : Prop :=
  ∀ e ∈ g, e.2.Holds T (V.str e.1)

end GroupsSat

section Cand
variable [DecidableEq α] [DecidableEq S]

theorem mem_tryCand {m : Mode} {O : MonOracle α σ m} {fin : Bool} {R : RE α} {x : S}
    {cv : View α m} {g : MonGroups α S m} {u : Bool}
    {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    {e : Option (MonGroups α S m)} (h : e ∈ tryCand O fin R x cv g u k) :
    ∃ u', e ∈ k ((x, cv) :: g) u' := by
  unfold tryCand at h
  split at h
  · exact absurd h List.not_mem_nil
  · exact ⟨u, h⟩
  · exact ⟨true, h⟩

/-- No candidate leaves the state `∅`. -/
theorem tryCand_bot {m : Mode} (O : MonOracle α σ m) (fin : Bool) (x : S) (cv : View α m)
    (g : MonGroups α S m) (u : Bool)
    (k : MonGroups α S m → Bool → List (Option (MonGroups α S m))) :
    tryCand O fin .bot x cv g u k = [] := by
  simp [tryCand, groupTest]

end Cand

section SatSearch
variable [EBA α σ] [DecidableEq α] [DecidableEq S]

/-- A solution of the search from a position extends the groups `g`, and
an assignment that satisfies its views satisfies the rest of the word. -/
theorem monW_sat {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hd : DerExact O.der) (hn : NullCorrect O.nullO)
    {V : Asg σ S C I} (later : List S) {P : Prop}
    {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    (hk : ∀ g' u' g'', some g'' ∈ k g' u' → (∀ e ∈ g', e ∈ g'') ∧ (GroupsSat T V g'' → P)) :
    ∀ (w : Word σ S C) (R : RE α) (g g'' : MonGroups α S m) (u : Bool),
      some g'' ∈ monW O later k w R g u →
        (∀ e ∈ g, e ∈ g'') ∧ (GroupsSat T V g'' → L R (evalW V w) ∧ P) := by
  intro w
  induction w with
  | nil =>
    intro R g g'' u h
    simp only [monW] at h
    split at h
    · rename_i hb
      obtain ⟨h1, h2⟩ := hk g u g'' h
      exact ⟨h1, fun hs => ⟨(null_correct (σ := σ) R).mp (hn R true hb), h2 hs⟩⟩
    · exact absurd h List.not_mem_nil
    · cases List.mem_singleton.mp h
  | cons t w ih =>
    intro R g g'' u h
    rcases t with ⟨a | _⟩ | x
    · simp only [monW] at h
      split at h
      · exact absurd h List.not_mem_nil
      · obtain ⟨h1, h2⟩ := ih (O.der R a) g g'' u h
        exact ⟨h1, fun hs => ⟨(hd R a _).mp (h2 hs).1, (h2 hs).2⟩⟩
    · simp only [monW] at h
      cases List.mem_singleton.mp h
    · cases w with
      | nil =>
        simp only [monW] at h
        obtain ⟨u', h'⟩ := mem_tryCand h
        obtain ⟨h1, h2⟩ := hk _ u' g'' h'
        refine ⟨fun e he => h1 e (List.mem_cons_of_mem _ he), fun hs => ⟨?_, h2 hs⟩⟩
        have hx : (View.memb R : View α m).Holds T (V.str x) :=
          hs _ (h1 (x, .memb R) List.mem_cons_self)
        rw [evalW_singleton]
        exact (View.holds_memb T R _).mp hx
      | cons t w =>
        simp only [monW] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨s, _, h⟩ := List.mem_flatMap.mp h
          obtain ⟨u', h'⟩ := mem_tryCand h
          obtain ⟨h1, h2⟩ := ih s _ g'' u' h'
          refine ⟨fun e he => h1 e (List.mem_cons_of_mem _ he), fun hs => ⟨?_, (h2 hs).2⟩⟩
          have hx : (View.reach R s : View α m).Holds T (V.str x) :=
            hs _ (h1 (x, .reach R s) List.mem_cons_self)
          show L R (V.str x ++ evalW V (t :: w))
          exact (View.holds_memb T R _).mp
            ((View.holds_append hT (View.memb R : View α m) _ _).mpr
              ⟨s, hx, (View.holds_memb T s _).mpr (h2 hs).1⟩)
        · split at h
          · cases List.mem_singleton.mp h
          · exact absurd h List.not_mem_nil

/-- A solution of the search over the memberships extends the groups `g`,
and an assignment that satisfies its views satisfies the memberships. -/
theorem monAll_sat {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hd : DerExact O.der) (hn : NullCorrect O.nullO)
    {V : Asg σ S C I} :
    ∀ (ms : List (Memb α σ S C)) (g g'' : MonGroups α S m) (u : Bool),
      some g'' ∈ monAll O ms g u → (∀ e ∈ g, e ∈ g'') ∧ (GroupsSat T V g'' → MonSat V ms) := by
  intro ms
  induction ms with
  | nil =>
    intro g g'' u h
    cases u
    · have e : some g'' = some g := List.mem_singleton.mp h
      cases e
      exact ⟨fun _ he => he, fun _ p hp => absurd hp List.not_mem_nil⟩
    · have e : some g'' = none := List.mem_singleton.mp h
      cases e
  | cons p ms ih =>
    intro g g'' u h
    obtain ⟨w, R⟩ := p
    simp only [monAll] at h
    obtain ⟨h1, h2⟩ := monW_sat hT hd hn _ (P := MonSat V ms)
      (k := fun g' u' => monAll O ms g' u') (fun g' u' g'' h' => ih g' g'' u' h') w R g g'' u h
    refine ⟨h1, fun hs q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (h2 hs).1
    · exact (h2 hs).2 q hq

/-- An assignment that satisfies the views of a solution of the search
satisfies the memberships. -/
theorem monSearch_sat {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hd : DerExact O.der) (hn : NullCorrect O.nullO)
    {ms : List (Memb α σ S C)} {g : MonGroups α S m} (h : some g ∈ monSearch O ms)
    {V : Asg σ S C I} (hV : GroupsSat T V g) : MonSat V ms := by
  unfold monSearch at h
  split at h
  · cases List.mem_singleton.mp h
  · exact (monAll_sat hT hd hn ms [] g false h).2 hV

end SatSearch

/-! ## The read-off -/

section ReadOff
variable [DecidableEq S]

/-- The word of `x` that `monadic::materialize_recorded` reads off the
groups `g`: the empty word when no view constrains `x`, and otherwise the
word that `pick` finds in the product of its views, in the order in which
the search added them, or `none` when it finds none. -/
def monWord {m : Mode} (pick : List (View α m) → Option (List σ)) (g : MonGroups α S m)
    (x : S) : Option (List σ) :=
  if (viewsOf x g).isEmpty then some [] else pick (viewsOf x g).reverse

end ReadOff

section ReadOffSat
variable [EBA α σ] [DecidableEq S]

/-- When `pick` answers with words of the products, and answers for every
variable, the words it reads off satisfy the views of the groups. -/
theorem monWord_groupsSat {T : Transitions α} {m : Mode}
    {pick : List (View α m) → Option (List σ)}
    (hp : ∀ vs w, pick vs = some w → ∀ v ∈ vs, v.Holds T w) {g : MonGroups α S m}
    (h : ∀ x, (monWord pick g x).isSome) (V₀ : Asg σ S C I) :
    GroupsSat T { V₀ with str := fun x => (monWord pick g x).getD [] } g := by
  intro e he
  have hv : e.2 ∈ viewsOf e.1 g := mem_viewsOf.mpr he
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h e.1)
  have hm := hw
  unfold monWord at hm
  rw [ite_eq_right (fun hE => List.ne_nil_of_mem hv (List.isEmpty_iff.mp hE))] at hm
  show e.2.Holds T ((monWord pick g e.1).getD [])
  rw [hw]
  exact hp _ w hm e.2 (List.mem_reverse.mpr hv)

end ReadOffSat

/-! ## The test of a model -/

section Accepts
variable [DecidableEq α]

/-- `monadic::model_accepts` on a word: the steps of `der_elem` from the
regex, `l_false` at the state `∅`, and `nullable` at the end. -/
def accepts {m : Mode} (O : MonOracle α σ m) : RE α → List σ → Option Bool
  | r, [] => O.nullO r
  | r, a :: u => if r = .bot then some false else accepts O (O.der r a) u

end Accepts

section AcceptsSound
variable [EBA α σ] [DecidableEq α]

theorem accepts_sound {m : Mode} {O : MonOracle α σ m} (hd : DerExact O.der)
    (hn : NullCorrect O.nullO) : ∀ (u : List σ) (r : RE α), accepts O r u = some true → L r u
  | [], r, h => (null_correct (σ := σ) r).mp (hn r true h)
  | a :: u, r, h => by
    simp only [accepts] at h
    split at h
    · cases h
    · exact (hd r a u).mp (accepts_sound hd hn u (O.der r a) h)

end AcceptsSound

/-! ## The answers of `monadic::decide` -/

section Decide
variable [EBA α σ] [DecidableEq α] [DecidableEq S]

/-- How `monadic::decide` answers `l_true` with the model `V` for the
memberships. -/
inductive Solved (T : Transitions α) : List (Memb α σ S C) → Asg σ S C I → Prop
  /-- A search (`monadic::run_search`) finds the groups `g`, and `V`
  satisfies their views (`monadic::materialize_all`). -/
  | run {m : Mode} (O : MonOracle α σ m) (hd : DerExact O.der) (hn : NullCorrect O.nullO)
      {ms : List (Memb α σ S C)} {g : MonGroups α S m} {V : Asg σ S C I}
      (h : some g ∈ monSearch O ms) (hV : GroupsSat T V g) : Solved T ms V
  /-- `V` solves a reversed attempt (`monadic::decide_oriented`), and `V`
  reversed the memberships. -/
  | rev (rv : RE α → Option (RE α)) (hr : RevSound (σ := σ) rv)
      {ms ms' : List (Memb α σ S C)} {V : Asg σ S C I}
      (h : revAll rv ms = some ms') (hs : Solved T ms' V) : Solved T ms V.rev
  /-- `V` solves a relaxation (`monadic::decide_split`), and each conjunct
  of each membership is in the relaxation or accepts the word of the
  membership under `V` (`monadic::model_accepts`). -/
  | split {m : Mode} (O : MonOracle α σ m) (hd : DerExact O.der) (hn : NullCorrect O.nullO)
      {ms ms' : List (Memb α σ S C)} {V : Asg σ S C I} (hs : Solved T ms' V)
      (hc : ∀ p ∈ ms, ∀ c ∈ splitConj p.2,
        (p.1, c) ∈ ms' ∨ accepts O c (evalW V p.1) = some true) :
      Solved T ms V

/-- The models of `monadic::decide` satisfy the memberships. -/
theorem Solved.sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {ms : List (Memb α σ S C)} {V : Asg σ S C I} (h : Solved T ms V) : MonSat V ms := by
  induction h with
  | run _ hd hn h hV => exact monSearch_sat hT hd hn h hV
  | rev _ hr h _ ih => exact revAll_sat_rev hr h ih
  | split _ hd hn _ hc ih =>
    intro p hp
    refine splitConj_complete p.2 _ fun c hc' => ?_
    rcases hc p hp c hc' with hk | ha
    · exact ih _ hk
    · exact accepts_sound hd hn _ c ha

/-- A search that answers `l_true` solves the memberships with any
assignment that satisfies the views of its solution. -/
theorem solved_of_sat {T : Transitions α} {m : Mode} {O : MonOracle α σ m}
    (hd : DerExact O.der) (hn : NullCorrect O.nullO) {ms : List (Memb α σ S C)}
    {g : MonGroups α S m} (h : monResult (monSearch O ms) = .sat g) {V : Asg σ S C I}
    (hV : GroupsSat T V g) : Solved T ms V :=
  .run O hd hn (monResult_sat h) hV

/-- A search of an attempt that answers `l_false`, with a sound oracle,
refutes the memberships. -/
theorem refuted_of_unsat {T : Transitions α} {m : Mode} {O : MonOracle α σ m}
    (hO : O.Sound T) {ms ms'' : List (Memb α σ S C)} (ha : Attempt ms ms'')
    (h : monResult (monSearch O ms'') = .unsat) : Refuted T ms :=
  ⟨m, O, ms'', hO, ha, monResult_unsat.mp h⟩

end Decide

/-! ## The search with an exact oracle -/

section ExactDefs
variable [EBA α σ]

/-- An exact oracle: `der_elem` is the derivative, `nullable` always
answers and is right, the live search never gives up and finds every live
state, and the product test always answers and is right. The live search
can be exact only when every state has finitely many live states. -/
structure OracleExact (T : Transitions α) {m : Mode} (O : MonOracle α σ m) : Prop where
  der : DerExact O.der
  nullEq : ∀ r, O.nullO r = some (null r)
  liveOk : ∀ r, (O.live r).2 = false
  live : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1
  prod : ∀ vs, ∃ b, O.prod vs = some b ∧ (b = true ↔ ∃ w : List σ, ∀ v ∈ vs, v.Holds T w)

end ExactDefs

section Events
variable [EBA α σ] [DecidableEq S]

/-- The event of a disjunct `c` of the normal form: a solution whose groups
are `c` reversed when `c` passes the test of `Decide`, and no event
otherwise. A disjunct lists its constraints in the order of the positions,
the groups list the latest candidate first. -/
def dnfEvent (T : Transitions α) {m : Mode} (O : MonOracle α σ m)
    (wit : List (View α m) → Option (List σ)) (c : Conj S (View α m)) :
    Option (Option (MonGroups α S m)) :=
  if (monOps T O wit).conjOK c = true then some (some c.reverse) else none

/-- The invariant of the search: the views of each variable that does not
occur later have a word in common. -/
def GroupsOK (T : Transitions α) {m : Mode} (g : MonGroups α S m) (later : List S) : Prop :=
  ∀ y, y ∉ later → ∃ w : List σ, ∀ v ∈ viewsOf y g, v.Holds T w

end Events

/-! ### Normal forms -/

section DNF
variable {β : Type}

theorem prodDNF_unit (B : List (List β)) : prodDNF [[]] B = B := by
  simp [prodDNF]

theorem prodDNF_single (e : β) (B : List (List β)) : prodDNF [[e]] B = B.map (e :: ·) := by
  simp [prodDNF]

theorem prodDNF_flatMap {γ : Type} (l : List γ) (f : γ → List (List β)) (B : List (List β)) :
    prodDNF (l.flatMap f) B = l.flatMap fun q => prodDNF (f q) B := by
  unfold prodDNF
  rw [List.flatMap_assoc]

theorem prodDNF_map_cons (e : β) (A B : List (List β)) :
    prodDNF (A.map (e :: ·)) B = (prodDNF A B).map (e :: ·) := by
  simp [prodDNF, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem dnf_any {X D : Type} (fs : List (Form X D)) :
    (Form.any fs).dnf = fs.flatMap Form.dnf := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    show f.dnf ++ (Form.any fs).dnf = _
    rw [ih, List.flatMap_cons]

end DNF

/-! ### Words without character variables -/

theorem wordTerm_cons {tk : Tok σ S C} {w : Word σ S C} {t : Term σ S}
    (h : wordTerm (tk :: w) = some t) : ∃ s v, t = s :: v := by
  rcases tk with ⟨a | _⟩ | x
  · obtain ⟨t', _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, _, rfl⟩
  · simp [wordTerm] at h
  · obtain ⟨t', _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, _, rfl⟩

theorem wordTerm_noCVar : ∀ (w : Word σ S C) (t : Term σ S), wordTerm w = some t →
    w.any Tok.isCVar = false
  | [], _, _ => rfl
  | .ch (.lit _) :: w, _, h => by
    obtain ⟨t', ht', _⟩ := Option.map_eq_some_iff.mp h
    exact wordTerm_noCVar w t' ht'
  | .ch (.cvar _) :: _, _, h => by simp [wordTerm] at h
  | .var _ :: w, _, h => by
    obtain ⟨t', ht', _⟩ := Option.map_eq_some_iff.mp h
    exact wordTerm_noCVar w t' ht'

/-- Memberships with terms do not give up (`monadic::can_decide_term`). -/
theorem membTerms_noCVar : ∀ (ms : List (Memb α σ S C)) (Φ : List (Term σ S × RE α)),
    membTerms ms = some Φ → ms.any (fun p => p.1.any Tok.isCVar) = false
  | [], _, _ => rfl
  | p :: ms, _, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Φ', hΦ', _⟩ := Option.map_eq_some_iff.mp h
    show (p.1.any Tok.isCVar || ms.any (fun p => p.1.any Tok.isCVar)) = false
    exact Bool.or_eq_false_iff.mpr ⟨wordTerm_noCVar p.1 t ht, membTerms_noCVar ms Φ' hΦ'⟩

/-! ### The normal form of the view split -/

section ExactE
variable [EBA α σ] {T : Transitions α} {m : Mode} {O : MonOracle α σ m}
  {wit : List (View α m) → Option (List σ)}

theorem OracleExact.null (hE : OracleExact T O) : NullCorrect O.nullO :=
  fun q _ h => Option.some.inj ((hE.nullEq q).symm.trans h)

/-- The normal form of `Reduce(x·s·v, R)`: for each live state `q` of `R`,
in the order of the live frontier, `x ∈ View(R, q)` before each disjunct of
`Reduce(s·v, q)`. -/
theorem dnf_reduce_var_cons (x : S) (s : Sym σ S) (v : Term σ S) (R : RE α) :
    ((monOps T O wit).reduce (.var x :: s :: v) R).dnf =
      (O.live R).1.flatMap fun q =>
        ((monOps T O wit).reduce (s :: v) q).dnf.map ((x, (View.reach R q : View α m)) :: ·) := by
  show (Form.any (((O.live R).1.map fun q => ((View.reach R q : View α m), q)).map fun p =>
      Form.and (Form.prim x p.1) ((monOps T O wit).reduce (s :: v) p.2))).dnf = _
  rw [dnf_any, List.map_map, List.flatMap_map]
  congr 1
  funext q
  show prodDNF [[(x, (View.reach R q : View α m))]] _ = _
  exact prodDNF_single _ _

/-- No disjunct of `Reduce(t, ∅)` is satisfiable. -/
theorem reduce_bot_unsat (hT : T.Contract (σ := σ)) (hE : OracleExact T O)
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit) (t : Term σ S) :
    ∀ d ∈ ((monOps T O wit).reduce t .bot).dnf,
      ¬ ∃ θ : S → List σ, ∀ l ∈ d, l.2.Holds T (θ l.1) := by
  rintro d hd ⟨θ, hθ⟩
  exact (Ops.reduce_correct (monOps_correct hT hE.der hE.live hw) θ t .bot).mpr
    ((Form.holds_iff_dnf _).mpr ⟨d, hd, hθ⟩)

end ExactE

/-! ### The events of the disjuncts -/

section ExactES
variable [EBA α σ] [DecidableEq S] {T : Transitions α} {m : Mode} {O : MonOracle α σ m}
  {wit : List (View α m) → Option (List σ)}

theorem viewsOf_cons_ne {y x : S} (h : y ≠ x) {cv : View α m} {g : MonGroups α S m} :
    viewsOf y ((x, cv) :: g) = viewsOf y g := by
  simp [viewsOf, Ne.symm h]

theorem group_reverse (g : MonGroups α S m) (x : S) :
    Conj.group g.reverse x = (viewsOf x g).reverse :=
  List.filterMap_reverse

theorem filterMap_dnfEvent_cons (e : S × View α m) (g : MonGroups α S m)
    (l : List (Conj S (View α m))) :
    (l.map (e :: ·)).filterMap (fun c => dnfEvent T O wit (g.reverse ++ c)) =
      l.filterMap fun c => dnfEvent T O wit ((e :: g).reverse ++ c) := by
  rw [List.filterMap_map]
  congr 1
  funext c
  simp only [Function.comp_apply, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem dnfEvent_eq_none_iff {c : Conj S (View α m)} :
    dnfEvent T O wit c = none ↔ ¬ (monOps T O wit).conjOK c = true := by
  unfold dnfEvent
  by_cases h : (monOps T O wit).conjOK c = true
  · rw [ite_eq_left h]
    exact ⟨fun e => absurd e (Option.some_ne_none _), fun h' => absurd h h'⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem dnfEvent_eq_some {c : Conj S (View α m)} {e : Option (MonGroups α S m)}
    (h : dnfEvent T O wit c = some e) : e = some c.reverse := by
  unfold dnfEvent at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- A disjunct that extends groups in which the views of a variable have no
word in common fails the test of `Decide`. -/
theorem dnfEvent_none_of_group
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit) {x : S}
    {g : MonGroups α S m} (h : ¬ ∃ w : List σ, ∀ v ∈ viewsOf x g, v.Holds T w)
    (c : Conj S (View α m)) : dnfEvent T O wit (g.reverse ++ c) = none := by
  refine dnfEvent_eq_none_iff.mpr fun hok => h ?_
  by_cases he : viewsOf x g = []
  · rw [he]
    exact ⟨[], fun _ hv => absurd hv List.not_mem_nil⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ he
    have hmem : (x, v) ∈ g.reverse ++ c :=
      List.mem_append_left _ (List.mem_reverse.mpr (mem_viewsOf.mp hv))
    obtain ⟨w, hw'⟩ :=
      (Ops.nonempty_iff (O := monOps T O wit) hw).mp (List.all_eq_true.mp hok _ hmem)
    exact ⟨w, fun v' hv' => hw' v' (Conj.mem_group.mpr
      (List.mem_append_left _ (List.mem_reverse.mpr (mem_viewsOf.mp hv'))))⟩

/-- When no disjunct of `D` is satisfiable, no disjunct of `D ∧ Rest` has an
event. -/
theorem filterMap_dnfEvent_unsat
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    {D Rest : List (Conj S (View α m))}
    (hA : ∀ d ∈ D, ¬ ∃ θ : S → List σ, ∀ l ∈ d, l.2.Holds T (θ l.1)) (g : MonGroups α S m) :
    (prodDNF D Rest).filterMap (fun c => dnfEvent T O wit (g.reverse ++ c)) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
  refine dnfEvent_eq_none_iff.mpr fun hok => hA d hd ?_
  obtain ⟨θ, hθ⟩ := (Ops.conjOK_iff (O := monOps T O wit) hw).mp hok
  exact ⟨θ, fun l hl => hθ l (List.mem_append_right _ (List.mem_append_left _ hl))⟩

/-- Groups that satisfy the invariant with no later occurrences pass the test
of `Decide`, reversed. -/
theorem conjOK_of_groupsOK
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    {g : MonGroups α S m} (h : GroupsOK (σ := σ) T g []) :
    (monOps T O wit).conjOK g.reverse = true :=
  List.all_eq_true.mpr fun l _ => (Ops.nonempty_iff (O := monOps T O wit) hw).mpr (by
    obtain ⟨w, hw'⟩ := h l.1 List.not_mem_nil
    exact ⟨w, fun v hv => hw' v (by
      rw [group_reverse] at hv
      exact List.mem_reverse.mp hv)⟩)

/-- The first solution among the events of the disjuncts is the first
disjunct that passes the test of `Decide`, reversed. -/
theorem findSome?_filterMap_dnfEvent (D : List (Conj S (View α m))) :
    (D.filterMap (dnfEvent T O wit)).findSome? id =
      (D.find? (monOps T O wit).conjOK).map List.reverse := by
  induction D with
  | nil => rfl
  | cons c D ih =>
    by_cases h : (monOps T O wit).conjOK c = true
    · have hc : dnfEvent T O wit c = some (some c.reverse) := by
        unfold dnfEvent
        rw [ite_eq_left h]
      rw [List.filterMap_cons_some hc, List.find?_cons_of_pos h]
      rfl
    · rw [List.filterMap_cons_none (dnfEvent_eq_none_iff.mpr h), List.find?_cons_of_neg h]
      exact ih

/-- The read-off of the groups of a disjunct that passes the test of
`Decide` gives each variable that a view constrains the word that
`Ops.sol` reads off the disjunct. -/
theorem monWord_sol {g : MonGroups α S m} (hok : (monOps T O wit).conjOK g.reverse = true)
    {x : S} (hx : viewsOf x g ≠ []) :
    monWord wit g x = some ((monOps T O wit).sol g.reverse x) := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hx
  have hne : (wit (Conj.group g.reverse x)).isSome = true :=
    List.all_eq_true.mp hok (x, v) (List.mem_reverse.mpr (mem_viewsOf.mp hv))
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hne
  unfold monWord
  rw [ite_eq_right (fun he => hx (List.isEmpty_iff.mp he)), ← group_reverse, hw']
  show some w = some ((wit (Conj.group g.reverse x)).getD [])
  rw [hw', Option.getD_some]

end ExactES

/-! ### The search is the normal form -/

section ExactSearch
variable [EBA α σ] [DecidableEq α] [DecidableEq S] {T : Transitions α} {m : Mode}
  {O : MonOracle α σ m} {wit : List (View α m) → Option (List σ)}

/-- A candidate with an exact product test: the test drops a disjunct only
when the views of `x` in it have no word in common. -/
theorem tryCand_exact
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {R : RE α} {x : S} {cv : View α m} {g : MonGroups α S m}
    {later : List S} {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    {Rest : List (Conj S (View α m))} (hR : R ≠ .bot)
    (hg : GroupsOK (σ := σ) T g (x :: later))
    (hk : GroupsOK (σ := σ) T ((x, cv) :: g) later →
      k ((x, cv) :: g) false =
        Rest.filterMap fun c => dnfEvent T O wit (((x, cv) :: g).reverse ++ c)) :
    tryCand O (!decide (x ∈ later)) R x cv g false k =
      Rest.filterMap fun c => dnfEvent T O wit (((x, cv) :: g).reverse ++ c) := by
  have hother : ∀ y, y ≠ x → y ∉ later →
      ∃ w : List σ, ∀ v ∈ viewsOf y ((x, cv) :: g), v.Holds T w := by
    intro y hy hl
    rw [viewsOf_cons_ne hy]
    exact hg y fun hm => (List.mem_cons.mp hm).elim hy hl
  obtain ⟨b, hb, hiff⟩ := hE.prod (viewsOf x ((x, cv) :: g))
  unfold tryCand groupTest
  rw [ite_eq_right hR]
  by_cases ht : (!decide (x ∈ later) || decide (1 < (viewsOf x ((x, cv) :: g)).length)) = true
  · rw [ite_eq_left ht, hb]
    cases b
    · show [] = _
      symm
      exact List.filterMap_eq_nil_iff.mpr fun c _ =>
        dnfEvent_none_of_group hw (fun hex => Bool.false_ne_true (hiff.mpr hex)) c
    · show k ((x, cv) :: g) false = _
      refine hk fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx
        exact hiff.mp rfl
      · exact hother y hyx hy
  · rw [ite_eq_right ht]
    show k ((x, cv) :: g) false = _
    refine hk fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx
      exact (ht (by simp [hy])).elim
    · exact hother y hyx hy

/-- The search from a position of a word, with groups `g` that satisfy the
invariant: its events are those of the disjuncts of `Reduce(t, R) ∧ Rest`,
in order, for the term `t` of the rest of the word, when the search with
the later memberships has the events of the disjuncts of `Rest`. -/
theorem monW_exact (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {later : List S}
    {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    {Rest : List (Conj S (View α m))}
    (hk : ∀ g', GroupsOK (σ := σ) T g' later →
      k g' false = Rest.filterMap fun c => dnfEvent T O wit (g'.reverse ++ c)) :
    ∀ (w : Word σ S C) (t : Term σ S) (R : RE α) (g : MonGroups α S m),
      wordTerm w = some t → GroupsOK (σ := σ) T g (wordVars w ++ later) →
        monW O later k w R g false =
          (prodDNF ((monOps T O wit).reduce t R).dnf Rest).filterMap
            fun c => dnfEvent T O wit (g.reverse ++ c) := by
  intro w
  induction w with
  | nil =>
    intro t R g ht hg
    cases Option.some.inj ht
    have e : (monOps T O wit).reduce ([] : Term σ S) R = Form.ofBool (null R) := rfl
    simp only [monW]
    rw [hE.nullEq R, e]
    cases null R
    · rfl
    · show k g false = (prodDNF [[]] Rest).filterMap _
      rw [prodDNF_unit]
      exact hk g hg
  | cons tk w ih =>
    intro t R g ht hg
    rcases tk with ⟨a | _⟩ | x
    · obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
      simp only [monW]
      by_cases hb : O.der R a = .bot
      · rw [ite_eq_left hb]
        show [] = (prodDNF ((monOps T O wit).reduce t' (O.der R a)).dnf Rest).filterMap _
        rw [hb]
        exact (filterMap_dnfEvent_unsat hw (reduce_bot_unsat hT hE hw t') g).symm
      · rw [ite_eq_right hb]
        exact ih t' (O.der R a) g ht' hg
    · simp [wordTerm] at ht
    · cases w with
      | nil =>
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
        cases Option.some.inj ht'
        simp only [monW]
        by_cases hR : R = .bot
        · subst hR
          rw [tryCand_bot]
          exact (filterMap_dnfEvent_unsat hw (reduce_bot_unsat hT hE hw _) g).symm
        · show _ = (prodDNF [[(x, (View.memb R : View α m))]] Rest).filterMap _
          rw [prodDNF_single, filterMap_dnfEvent_cons]
          exact tryCand_exact hw hE hR hg (hk _)
      | cons tk' w' =>
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
        obtain ⟨s, v, rfl⟩ := wordTerm_cons ht'
        simp only [monW]
        rw [hE.liveOk R, ite_eq_right Bool.false_ne_true, List.append_nil]
        by_cases hR : R = .bot
        · subst hR
          rw [filterMap_dnfEvent_unsat hw (reduce_bot_unsat hT hE hw _) g]
          exact List.flatMap_eq_nil_iff.mpr fun q _ => tryCand_bot _ _ _ _ _ _ _
        · rw [dnf_reduce_var_cons, prodDNF_flatMap, List.filterMap_flatMap]
          congr 1
          funext q
          rw [prodDNF_map_cons, filterMap_dnfEvent_cons]
          exact tryCand_exact hw hE hR hg fun hg' => ih _ q _ ht' hg'

/-- The search over the memberships from groups `g` that satisfy the
invariant: its events are those of the disjuncts of `⋀ⱼ Reduce(uⱼ, rⱼ)`,
in order. -/
theorem monAll_exact (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) :
    ∀ (ms : List (Memb α σ S C)) (Φ : List (Term σ S × RE α)) (g : MonGroups α S m),
      membTerms ms = some Φ → GroupsOK (σ := σ) T g (ms.flatMap fun p => wordVars p.1) →
        monAll O ms g false =
          ((monOps T O wit).reduceAll Φ).dnf.filterMap
            fun c => dnfEvent T O wit (g.reverse ++ c) := by
  intro ms
  induction ms with
  | nil =>
    intro Φ g hΦ hg
    cases Option.some.inj hΦ
    have hok := conjOK_of_groupsOK (O := O) hw hg
    have e : dnfEvent T O wit (g.reverse ++ []) = some (some g) := by
      rw [List.append_nil]
      unfold dnfEvent
      rw [ite_eq_left hok, List.reverse_reverse]
    show [some g] = [[]].filterMap fun c => dnfEvent T O wit (g.reverse ++ c)
    rw [List.filterMap_cons_some (f := fun c => dnfEvent T O wit (g.reverse ++ c)) e,
      List.filterMap_nil]
  | cons p ms ih =>
    intro Φ g hΦ hg
    obtain ⟨t, ht, hΦ⟩ := Option.bind_eq_some_iff.mp hΦ
    obtain ⟨Φ', hΦ', rfl⟩ := Option.map_eq_some_iff.mp hΦ
    obtain ⟨w, R⟩ := p
    show monW O (ms.flatMap fun p => wordVars p.1) (fun g' u' => monAll O ms g' u') w R g false =
      (prodDNF ((monOps T O wit).reduce t R).dnf ((monOps T O wit).reduceAll Φ').dnf).filterMap _
    exact monW_exact hT hw hE (fun g' hg' => ih Φ' g' hΦ' hg') w t R g ht hg

/-- With an exact oracle, the events of the search are the disjuncts of the
normal form of `⋀ⱼ Reduce(uⱼ, rⱼ)` that pass the test of `Decide`, in
order, each as the groups of a solution. -/
theorem monSearch_eq_dnf (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) :
    monSearch O ms = ((monOps T O wit).reduceAll Φ).dnf.filterMap (dnfEvent T O wit) := by
  unfold monSearch
  rw [membTerms_noCVar ms Φ hΦ, ite_eq_right Bool.false_ne_true]
  exact monAll_exact hT hw hE ms Φ [] hΦ fun _ _ => ⟨[], fun _ hv => absurd hv List.not_mem_nil⟩

/-- A search that runs to the end answers `l_false` iff `Decide` does. -/
theorem monSearch_nil_iff_decide (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) :
    monSearch O ms = [] ↔ (monOps T O wit).decide Φ = false := by
  rw [monSearch_eq_dnf hT hw hE hΦ, List.filterMap_eq_nil_iff]
  unfold Ops.decide
  rw [List.any_eq_false]
  exact forall₂_congr fun _ _ => dnfEvent_eq_none_iff

/-- A search that runs to the end answers `l_false` iff no assignment
satisfies the memberships. -/
theorem monSearch_nil_iff (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) (V₀ : Asg σ S C I) :
    monSearch O ms = [] ↔ ∀ V : Asg σ S C I, ¬ MonSat V ms := by
  rw [monSearch_nil_iff_decide hT hw hE hΦ]
  constructor
  · intro h V
    exact monOps_refutes hT hE.der hE.live hw hΦ h V
  · intro h
    cases hd : (monOps T O wit).decide Φ with
    | false => rfl
    | true =>
      obtain ⟨θ, hθ⟩ := (monOps_decide hT hE.der hE.live hw).mp hd
      exact absurd ((monSat_iff { V₀ with str := θ } ms Φ hΦ).mpr hθ) (h _)

/-- A search that runs to the end never answers `l_undef`. -/
theorem monResult_ne_undef (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) : monResult (monSearch O ms) ≠ .undef := by
  rw [monSearch_eq_dnf hT hw hE hΦ]
  refine monResult_ne_undef_of fun e he => ?_
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp he
  rw [dnfEvent_eq_some hc]
  exact Option.some_ne_none _

/-- The first solution of the search is the first disjunct that passes the
test of `Decide`, reversed. -/
theorem monResult_sat_iff (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) {g : MonGroups α S m} :
    monResult (monSearch O ms) = .sat g ↔
      ((monOps T O wit).reduceAll Φ).dnf.find? (monOps T O wit).conjOK = some g.reverse := by
  rw [monSearch_eq_dnf hT hw hE hΦ, monResult_eq_sat, findSome?_filterMap_dnfEvent,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [List.reverse_reverse]
    exact hc
  · intro h
    exact ⟨g.reverse, h, List.reverse_reverse g⟩

/-- `Ops.solve` reads off the first solution of the search, reversed. -/
theorem monSearch_solve (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) {g : MonGroups α S m}
    (h : monResult (monSearch O ms) = .sat g) :
    (monOps T O wit).solve Φ = some ((monOps T O wit).sol g.reverse) := by
  unfold Ops.solve
  rw [(monResult_sat_iff hT hw hE hΦ).mp h, Option.map_some]

/-- The read-off of the first solution of the search answers for every
variable. -/
theorem monSearch_readOff (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) {g : MonGroups α S m}
    (h : monResult (monSearch O ms) = .sat g) (x : S) : (monWord wit g x).isSome := by
  have hok := List.find?_some ((monResult_sat_iff hT hw hE hΦ).mp h)
  by_cases hx : viewsOf x g = []
  · unfold monWord
    rw [ite_eq_left (List.isEmpty_iff.mpr hx), Option.isSome_some]
  · rw [monWord_sol hok hx, Option.isSome_some]

/-- The words of the read-off of the first solution of the search satisfy
the memberships. -/
theorem monSearch_model (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) {g : MonGroups α S m}
    (h : monResult (monSearch O ms) = .sat g) (V₀ : Asg σ S C I) :
    MonSat { V₀ with str := fun x => (monWord wit g x).getD [] } ms :=
  monSearch_sat hT hE.der hE.null (monResult_sat h)
    (monWord_groupsSat hw.sound (monSearch_readOff hT hw hE hΦ h) V₀)

/-- With an exact oracle, a search that runs to the end decides the
memberships as `Decide` does: it never answers `l_undef`; it answers
`l_false` iff `Decide` does, iff no assignment satisfies the memberships;
and its first solution is the first disjunct that passes the test of
`Decide`, reversed, which `Ops.solve` reads off, and the engine's read-off
of it answers for every variable and satisfies the memberships. -/
theorem monSearch_decides (hT : T.Contract (σ := σ))
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    (hE : OracleExact T O) {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)}
    (hΦ : membTerms ms = some Φ) (V₀ : Asg σ S C I) :
    monResult (monSearch O ms) ≠ .undef ∧
      (monResult (monSearch O ms) = .unsat ↔ (monOps T O wit).decide Φ = false) ∧
      (monResult (monSearch O ms) = .unsat ↔ ∀ V : Asg σ S C I, ¬ MonSat V ms) ∧
      ∀ g, monResult (monSearch O ms) = .sat g →
        ((monOps T O wit).reduceAll Φ).dnf.find? (monOps T O wit).conjOK = some g.reverse ∧
          (monOps T O wit).solve Φ = some ((monOps T O wit).sol g.reverse) ∧
          (∀ x, (monWord wit g x).isSome) ∧
          MonSat { V₀ with str := fun x => (monWord wit g x).getD [] } ms :=
  ⟨monResult_ne_undef hT hw hE hΦ,
    monResult_unsat.trans (monSearch_nil_iff_decide hT hw hE hΦ),
    monResult_unsat.trans (monSearch_nil_iff hT hw hE hΦ V₀),
    fun _ h => ⟨(monResult_sat_iff hT hw hE hΦ).mp h, monSearch_solve hT hw hE hΦ h,
      monSearch_readOff hT hw hE hΦ h, monSearch_model hT hw hE hΦ h V₀⟩⟩

end ExactSearch

end Z3SeqProofs.Resplit
