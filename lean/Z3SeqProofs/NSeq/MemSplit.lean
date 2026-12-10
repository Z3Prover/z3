import Z3SeqProofs.NSeq.ViewProduct

/-!
# Splitting a membership on its variables

`mem_monadic_split` (`seq_mem_facet.cpp:1603-1670`) splits a membership
`w ∈ v`, whose word `w` mixes character literals and variables, into one
membership per variable. `mem_split` (1372-1601) searches its branches. It
steps the view across the literals, and gives each variable `x` a reach view
`View(R, t)`, one candidate for each state `t` that is live for the view in
its current state `R`, and goes on from `t`. A variable that ends the word
takes the view itself, in its current state. A branch is complete when the
word ends in an accepting state.

`mem_char_split` (1309-1370) takes a membership whose word has a character
variable after a prefix of literals. It steps the view across the prefix and
branches on the cofactors of the state it reaches: each branch assumes the
guard of a cofactor of the character and continues from the cofactor's
target.

This module proves both rules sound for the walk of `Constraint.lean`.

* `enumFrom` is the search of `mem_split`, as the list of its events in
  order: `some b` for each branch that it yields, `none` for each candidate
  that it abandons undecided (`m_any_undef`). `memSplit` adds the
  `can_decide` test. A yielded branch implies the membership
  (`memSplit_sound`, the sat direction), and when the membership holds,
  some event is `none` or a branch that holds (`memSplit_exhaustive`).
* `Run` relates the events to what the driver sees: the branches that its
  pulls return and the answer of `gave_up()`. A run either completes, or is
  cut by the budget, a cancellation or a new `iterate`, and then gives up.
  A run that does not give up returns a branch that holds whenever the
  membership holds (`run_exhaustive`). A run that gives up says nothing
  about the branches it did not return (`run_cut`), so its end is not a
  refutation: the driver must check `gave_up()` after every pull.
* `WalkInv.memSplit` and `WalkInv.memSplit_conflict` are the rule:
  entering a branch of a run that did not give up keeps the walk invariant,
  and a run that returns no branch and does not give up refutes the
  dependency of the membership.
* `derElem` is `der_elem`, and `derElem_sound` discharges its contract
  `DerSound`. `derWord` steps a view over literals.
* `View.not_holds_of_dead` and `WalkInv.dead_conflict` are the `is_dead`
  conflict of the simplification of the mem facet
  (`seq_mem_facet.cpp:847-851`).
* `charSplit`, `WalkInv.charSplit` and `WalkInv.charSplit_conflict` are
  `mem_char_split`.

What the proofs assume of the C++ (the fields of `SplitOracle.Sound`):

* `DerSound`: when `der_elem` answers, its answer is a step of the view.
  `derElem_sound` reduces it to the guard evaluation and `mk_derivative`.
  `mem_char_split` steps its prefix the same way, with `mk_derivative`
  not rewritten.
* `NullCorrect`: `nullable` is right when it answers.
* `LiveSound`: a live search (`seq_regex_live.cpp`) that stops without
  failing has found every live state. Its frontier only grows and its
  completion and failure are sticky, so within a search it answers the same
  for a view whenever it is asked.
* The target of the view is not `∅`, as in `ViewProduct.lean`.

Modelling choices:

* The budget is not modelled. It only decides where a run is cut, and the
  theorems hold for every cut, whether the pulls of a run share one budget
  or each pull has its own.
* The caches of `der_elem` are keyed by the state and the character, and
  hold the answers of the uncached calls.
* Every token other than a unit is a variable, as in `advance_pos`.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## Branches and the oracle -/

/-- A branch of `mem_split` (`mem_split::branch`): a view for each variable
of the word, in order. -/
abbrev SplitBranch (α S : Type) := List (S × View α .brz)

/-- What `mem_split` asks of the solver.

* `der t r a` is `der_elem` (`seq_mem_facet.cpp:1388-1409`): the state
  after the character `a` from the state `r` of a view with target `t`, or
  `none` when it is undecided.
* `nullO r` is `nullable` (1411-1421), with `none` for `l_undef`.
* `live v` is the live frontier of the view `v` when `reachable_live`
  stops, and whether the live search failed. -/
structure SplitOracle (α σ : Type) where
  der : Option (RE α) → RE α → σ → Option (RE α)
  nullO : RE α → Option Bool
  live : View α .brz → List (RE α) × Bool

/-- `nullable` is right when it answers. -/
def NullCorrect (nullO : RE α → Option Bool) : Prop :=
  ∀ q b, nullO q = some b → null q = b

/-- A live search that stops without failing has found every live state of
the view. -/
def LiveSound (T : Transitions α) (live : View α .brz → List (RE α) × Bool) : Prop :=
  ∀ v, (live v).2 = false → LiveComplete (T.cofs .brz) (accOf v.target) v.root (live v).1

section Specs
variable [EBA α σ]

/-- A branch holds: each of its variables satisfies its view. -/
def SplitBranch.Holds (T : Transitions α) (V : Asg σ S C I) (b : SplitBranch α S) : Prop :=
  ∀ e ∈ b, e.2.Holds T (V.str e.1)

/-- When `der_elem` answers, its answer is a step of the view: the view
holds of `a :: u` iff the view in the new state holds of `u`. -/
def DerSound (T : Transitions α) (der : Option (RE α) → RE α → σ → Option (RE α)) : Prop :=
  ∀ (v : View α .brz) (a : σ) (d : RE α), der v.target v.root a = some d →
    ∀ u : List σ, v.Holds T (a :: u) ↔ (v.withRoot d).Holds T u

/-- The contract of the oracle. -/
structure SplitOracle.Sound (T : Transitions α) (O : SplitOracle α σ) : Prop where
  der : DerSound T O.der
  null : NullCorrect O.nullO
  live : LiveSound T O.live

end Specs

/-! ## The search of `mem_split` -/

section Enum
variable [DecidableEq α]

/-- `final_accepts` (`seq_mem_facet.cpp:1423-1427`): a reach view accepts
in its target, a membership view asks `nullable`. -/
def finalO (nullO : RE α → Option Bool) : View α .brz → Option Bool
  | .memb q => nullO q
  | .reach q t => some (decide (q = t))

/-- A token that `can_decide` rejects: a unit of a character that is not a
value. -/
def Tok.isCVar : Tok σ S C → Bool
  | .ch (.cvar _) => true
  | _ => false

/-- The events of the search of `mem_split` from a position with view `v`,
in order: `some b` for each branch that it yields, `none` for each
candidate that it abandons undecided.

* At the end of the word, `final_accepts` decides (`advance_pos`).
* A literal steps the view with `der_elem`; a step to `∅` ends the
  candidate, an undecided step abandons it.
* A character variable is undecided; `can_decide` rejects such words
  first.
* A variable in state `∅` has no candidates (`commit_next`). The last
  variable takes the view itself. Any other variable takes, for each state
  `s` of the live frontier in order, the reach view `View(R, s)`, and the
  search continues from `s`. A failed live search ends with an undecided
  event. -/
def enumFrom (O : SplitOracle α σ) : Word σ S C → View α .brz → List (Option (SplitBranch α S))
  | [], v =>
    match finalO O.nullO v with
    | some true => [some []]
    | some false => []
    | none => [none]
  | .ch (.lit a) :: w, v =>
    match O.der v.target v.root a with
    | none => [none]
    | some d => if d = .bot then [] else enumFrom O w (v.withRoot d)
  | .ch (.cvar _) :: _, _ => [none]
  | [.var x], v => if v.root = .bot then [] else [some [(x, v)]]
  | .var x :: t :: w, v =>
    if v.root = .bot then []
    else
      (O.live v).1.flatMap (fun s =>
          (enumFrom O (t :: w) (v.withRoot s)).map
            (Option.map ((x, View.reach v.root s) :: ·))) ++
        (if (O.live v).2 then [none] else [])

/-- `mem_split::iterate` (`seq_mem_facet.cpp:1551-1577`): a word with a
character variable gives up at once (`can_decide`). -/
def memSplit (O : SplitOracle α σ) (w : Word σ S C) (v : View α .brz) :
    List (Option (SplitBranch α S)) :=
  if w.any Tok.isCVar then [none] else enumFrom O w v

theorem finalO_true {nullO : RE α → Option Bool} (hn : NullCorrect nullO) {v : View α .brz}
    (h : finalO nullO v = some true) : v.AcceptsNil := by
  cases v with
  | memb q => exact hn q true h
  | reach q t => exact (of_decide_eq_true (Option.some.inj h) : q = t)

theorem finalO_false {nullO : RE α → Option Bool} (hn : NullCorrect nullO) {v : View α .brz}
    (h : finalO nullO v = some false) : ¬ v.AcceptsNil := by
  cases v with
  | memb q =>
    intro ha
    have h1 : null q = true := ha
    rw [hn q false h] at h1
    cases h1
  | reach q t => exact (of_decide_eq_false (Option.some.inj h) : ¬ q = t)

end Enum

/-! ## The branches are sound and exhaustive -/

section Search
variable [EBA α σ] [DecidableEq α]

/-- A branch that the search yields implies the membership (the sat
direction): if its variables satisfy their views, the word satisfies the
view. -/
theorem enumFrom_sound {T : Transitions α} (hT : T.Contract (σ := σ)) {O : SplitOracle α σ}
    (hd : DerSound T O.der) (hn : NullCorrect O.nullO) {V : Asg σ S C I} :
    ∀ (w : Word σ S C) (v : View α .brz) (b : SplitBranch α S),
      some b ∈ enumFrom O w v → SplitBranch.Holds T V b → v.Holds T (evalW V w) := by
  intro w
  induction w with
  | nil =>
    intro v b hb _
    simp only [enumFrom] at hb
    split at hb
    · rename_i hf
      exact (View.holds_nil T v).mpr (finalO_true hn hf)
    · exact (List.not_mem_nil hb).elim
    · cases List.mem_singleton.mp hb
  | cons t w ih =>
    intro v b hb hB
    rcases t with ⟨a | c⟩ | x
    · simp only [enumFrom] at hb
      split at hb
      · cases List.mem_singleton.mp hb
      · rename_i d hd'
        split at hb
        · exact (List.not_mem_nil hb).elim
        · exact (hd v a d hd' (evalW V w)).mpr (ih (v.withRoot d) b hb hB)
    · simp only [enumFrom] at hb
      cases List.mem_singleton.mp hb
    · cases w with
      | nil =>
        simp only [enumFrom] at hb
        split at hb
        · exact (List.not_mem_nil hb).elim
        · obtain rfl := Option.some.inj (List.mem_singleton.mp hb)
          rw [evalW_singleton]
          exact hB (x, v) (List.mem_singleton_self _)
      | cons t w =>
        simp only [enumFrom] at hb
        split at hb
        · exact (List.not_mem_nil hb).elim
        · rcases List.mem_append.mp hb with hb | hb
          · obtain ⟨s, -, hb⟩ := List.mem_flatMap.mp hb
            obtain ⟨e, he, hbe⟩ := List.mem_map.mp hb
            cases e with
            | none => cases hbe
            | some b' =>
              have hbe' : some ((x, View.reach v.root s) :: b') = some b := hbe
              obtain rfl := Option.some.inj hbe'
              have hx : (View.reach v.root s : View α .brz).Holds T (V.str x) :=
                hB _ (List.mem_cons_self ..)
              have hw := ih (v.withRoot s) b' he fun e he => hB e (List.mem_cons_of_mem _ he)
              exact (View.holds_append hT v (V.str x) (evalW V (t :: w))).mpr ⟨s, hx, hw⟩
          · split at hb
            · cases List.mem_singleton.mp hb
            · exact (List.not_mem_nil hb).elim

theorem memSplit_sound {T : Transitions α} (hT : T.Contract (σ := σ)) {O : SplitOracle α σ}
    (hd : DerSound T O.der) (hn : NullCorrect O.nullO) {V : Asg σ S C I} {w : Word σ S C}
    {v : View α .brz} {b : SplitBranch α S} (hb : some b ∈ memSplit O w v)
    (hB : SplitBranch.Holds T V b) : v.Holds T (evalW V w) := by
  unfold memSplit at hb
  split at hb
  · cases List.mem_singleton.mp hb
  · exact enumFrom_sound hT hd hn w v b hb hB

/-- When the membership holds, the search abandons some candidate
undecided, or yields a branch that holds. -/
theorem enumFrom_exhaustive {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : SplitOracle α σ} (hO : O.Sound T) {V : Asg σ S C I} :
    ∀ (w : Word σ S C) (v : View α .brz), v.target ≠ some .bot → v.Holds T (evalW V w) →
      none ∈ enumFrom O w v ∨ ∃ b, some b ∈ enumFrom O w v ∧ SplitBranch.Holds T V b := by
  intro w
  induction w with
  | nil =>
    intro v _ h
    have ha : v.AcceptsNil := (View.holds_nil T v).mp h
    cases hf : finalO O.nullO v with
    | none =>
      left
      simp only [enumFrom, hf]
      exact List.mem_singleton_self _
    | some r =>
      cases r with
      | false => exact (finalO_false hO.null hf ha).elim
      | true =>
        right
        refine ⟨[], ?_, fun _ he => (List.not_mem_nil he).elim⟩
        simp only [enumFrom, hf]
        exact List.mem_singleton_self _
  | cons t w ih =>
    intro v ht h
    rcases t with ⟨a | c⟩ | x
    · cases hd : O.der v.target v.root a with
      | none =>
        left
        simp only [enumFrom, hd]
        exact List.mem_singleton_self _
      | some d =>
        have h' : (v.withRoot d).Holds T (evalW V w) := (hO.der v a d hd (evalW V w)).mp h
        have ht' : (v.withRoot d).target ≠ some .bot := by
          rw [View.target_withRoot]
          exact ht
        by_cases hb : d = .bot
        · refine (View.not_holds_bot hT (v.withRoot d) ht' ?_ _ h').elim
          rw [View.root_withRoot]
          exact hb
        · simp only [enumFrom, hd, ite_eq_right hb]
          exact ih (v.withRoot d) ht' h'
    · left
      simp only [enumFrom]
      exact List.mem_singleton_self _
    · have hroot : v.root ≠ .bot := fun hb => View.not_holds_bot hT v ht hb _ h
      cases w with
      | nil =>
        right
        refine ⟨[(x, v)], ?_, fun e he => ?_⟩
        · simp only [enumFrom, ite_eq_right hroot]
          exact List.mem_singleton_self _
        · obtain rfl := List.mem_singleton.mp he
          rw [evalW_singleton] at h
          exact h
      | cons t w =>
        obtain ⟨s, hx, hl, hs⟩ := View.live_split hT v ht (u := V.str x) (w := evalW V (t :: w)) h
        have ht' : (v.withRoot s).target ≠ some .bot := by
          rw [View.target_withRoot]
          exact ht
        simp only [enumFrom, ite_eq_right hroot]
        cases hf : (O.live v).2 with
        | true =>
          left
          refine List.mem_append_right _ ?_
          rw [ite_eq_left rfl]
          exact List.mem_singleton_self _
        | false =>
          have hsm : s ∈ (O.live v).1 := hO.live v hf s hl
          rcases ih (v.withRoot s) ht' hs with hn | ⟨b', hb', hB'⟩
          · exact Or.inl (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨s, hsm, List.mem_map.mpr ⟨none, hn, rfl⟩⟩))
          · refine Or.inr ⟨(x, View.reach v.root s) :: b', List.mem_append_left _
              (List.mem_flatMap.mpr ⟨s, hsm, List.mem_map.mpr ⟨some b', hb', rfl⟩⟩), ?_⟩
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hx
            · exact hB' e he

theorem memSplit_exhaustive {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : SplitOracle α σ} (hO : O.Sound T) {V : Asg σ S C I} {w : Word σ S C}
    {v : View α .brz} (ht : v.target ≠ some .bot) (h : v.Holds T (evalW V w)) :
    none ∈ memSplit O w v ∨ ∃ b, some b ∈ memSplit O w v ∧ SplitBranch.Holds T V b := by
  unfold memSplit
  split
  · exact Or.inl (List.mem_singleton_self _)
  · exact enumFrom_exhaustive hT hO w v ht h

end Search

/-! ## Runs of the driver

`mem_split::iterator::next` (1579-1601) returns the branches one pull at a
time, and `gave_up()` (`seq_mem_facet.h:467-480`) tells whether the search
was complete. A search runs to its end and gives up iff it abandoned a
candidate (`m_any_undef`), or it is cut, and then gives up: by the budget
(`m_giveup`), by a cancellation (`m.inc()`), or by a new `iterate` on the
shared engine (`m_gen`). A cut keeps the branches it has yielded so far. -/

section Run
variable {β : Type}

/-- The pulls of a run over the events `es` return the branches `bs`, and
`gave_up()` answers `gaveUp`. -/
def Run (es : List (Option β)) (bs : List β) (gaveUp : Bool) : Prop :=
  (bs = es.filterMap id ∧ gaveUp = es.any Option.isNone) ∨
    ∃ pre rest, es = pre ++ rest ∧ bs = pre.filterMap id ∧ gaveUp = true

/-- A run to the end. -/
theorem run_complete (es : List (Option β)) : Run es (es.filterMap id) (es.any Option.isNone) :=
  Or.inl ⟨rfl, rfl⟩

/-- A run cut after the events `pre`. -/
theorem run_cut (pre rest : List (Option β)) : Run (pre ++ rest) (pre.filterMap id) true :=
  Or.inr ⟨pre, rest, rfl, rfl, rfl⟩

/-- A run that gives up may return no branch at all, whatever the
events. -/
theorem run_cut_nil (es : List (Option β)) : Run es [] true :=
  run_cut [] es

/-- A run returns only branches that the search yields. -/
theorem run_sound {es : List (Option β)} {bs : List β} {g : Bool} (h : Run es bs g) {b : β}
    (hb : b ∈ bs) : some b ∈ es := by
  have key : ∀ l : List (Option β), b ∈ l.filterMap id → some b ∈ l := by
    intro l hl
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hl
    have e : a = some b := he
    rw [← e]
    exact ha
  rcases h with ⟨rfl, -⟩ | ⟨pre, rest, rfl, rfl, -⟩
  · exact key es hb
  · exact List.mem_append_left _ (key pre hb)

/-- A run that does not give up returns a branch with the property `P`
whenever the search abandons a candidate or yields a branch with `P`. -/
theorem run_exhaustive {es : List (Option β)} {bs : List β} (h : Run es bs false)
    {P : β → Prop} (hex : none ∈ es ∨ ∃ b, some b ∈ es ∧ P b) : ∃ b ∈ bs, P b := by
  rcases h with ⟨rfl, hg⟩ | ⟨_, _, _, _, hg⟩
  · rcases hex with hn | ⟨b, hb, hP⟩
    · have hany : es.any Option.isNone = true := List.any_eq_true.mpr ⟨none, hn, rfl⟩
      rw [← hg] at hany
      cases hany
    · exact ⟨b, List.mem_filterMap.mpr ⟨some b, hb, rfl⟩, hP⟩
  · cases hg

end Run

/-! ## The rule `mem_monadic_split` -/

/-- The facts of a branch (`mem_monadic_split::iterator::next`,
1629-1643): a membership `x ∈ view` for each variable. The iterator also
removes the membership it split. -/
def SplitBranch.toBranch (b : SplitBranch α S) : Branch α σ S C I :=
  ⟨none, b.map fun e => .mem [.var e.1] e.2⟩

section Walk
variable [EBA α σ] [DecidableEq α]

omit [DecidableEq α] in
theorem SplitBranch.toBranch_holds {T : Transitions α} {V : Asg σ S C I} {b : SplitBranch α S}
    (h : SplitBranch.Holds T V b) :
    (SplitBranch.toBranch (σ := σ) (C := C) (I := I) b).Holds T V := by
  refine ⟨trivial, fun c hc => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  show e.2.Holds T (evalW V [.var e.1])
  rw [evalW_singleton]
  exact h e he

/-- Every branch that a run returns, even a run that gives up, implies the
membership. -/
theorem memSplit_run_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : SplitOracle α σ} (hO : O.Sound T) {V : Asg σ S C I} {w : Word σ S C}
    {v : View α .brz} {bs : List (SplitBranch α S)} {g : Bool} (hrun : Run (memSplit O w v) bs g)
    {b : SplitBranch α S} (hb : b ∈ bs) (hB : SplitBranch.Holds T V b) :
    v.Holds T (evalW V w) :=
  memSplit_sound hT hO.der hO.null (run_sound hrun hb) hB

/-- A run that does not give up and returns no branch refutes the
dependency of the membership (`mem_monadic_split::split`, 1656-1663). -/
theorem WalkInv.memSplit_conflict {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : SplitOracle α σ} (hO : O.Sound T) {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {v : View α .brz}
    {d : List Λ} (hf : (⟨.mem w v, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D)
    (ht : v.target ≠ some .bot) (hrun : Run (memSplit O w v) [] false) : False := by
  obtain ⟨b, hb, -⟩ := run_exhaustive hrun (memSplit_exhaustive hT hO ht (h _ hf hdD))
  exact List.not_mem_nil hb

variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `mem_monadic_split` keeps the walk invariant: a run that does not give
up returns a branch whose memberships hold whenever the split one does. The
walk may enter it with the dependency of the membership, after dropping any
facts, such as the split membership. -/
theorem WalkInv.memSplit {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : SplitOracle α σ} (hO : O.Sound T) {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {v : View α .brz}
    {d : List Λ} (hf : (⟨.mem w v, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D)
    (ht : v.target ≠ some .bot) {bs : List (SplitBranch α S)}
    (hrun : Run (memSplit O w v) bs false) :
    ∃ b ∈ bs, ∀ fs', fs' ⊆ fs →
      WalkInv T V D ((SplitBranch.toBranch (σ := σ) (C := C) (I := I) b).apply d fs') := by
  obtain ⟨b, hb, hB⟩ := run_exhaustive hrun (memSplit_exhaustive hT hO ht (h _ hf hdD))
  exact ⟨b, hb, fun _ hsub => walkInv_apply (h.mono hsub) fun _ => SplitBranch.toBranch_holds hB⟩

end Walk

/-! ## Stepping a view over characters -/

/-- `der_elem` (`seq_mem_facet.cpp:1388-1409`) on the character `a`:
`live_states::step`, with the guard evaluator `ev a`. When a guard is
undecided, a membership view falls back to the derivative `fb a r`
(`mk_derivative`), and a reach view has no step. -/
def derElem (ev : σ → α → Option Bool) (cofs : RE α → List (α × RE α))
    (fb : σ → RE α → RE α) (t : Option (RE α)) (r : RE α) (a : σ) : Option (RE α) :=
  match stepO (ev a) (cofs r) with
  | some d => some d
  | none =>
    match t with
    | some _ => none
    | none => some (fb a r)

/-- The view after the characters `pre`, stepped with `der`, or `none` if a
step is undecided (`mem_char_split::split`, 1348-1355, which then skips the
membership). -/
def derWord (der : Option (RE α) → RE α → σ → Option (RE α)) :
    View α .brz → List σ → Option (View α .brz)
  | v, [] => some v
  | v, a :: u =>
    match der v.target v.root a with
    | some d => derWord der (v.withRoot d) u
    | none => none

section Step
variable [EBA α σ]

/-- `der_elem` meets its contract when the guard evaluator is right where it
answers and the fallback is a derivative. -/
theorem derElem_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {ev : σ → α → Option Bool} (hev : ∀ a, EvSoundAt (ev a) a) {fb : σ → RE α → RE α}
    (hfb : ∀ a r u, L (fb a r) u ↔ L r (a :: u)) : DerSound T (derElem ev T.brz fb) := by
  intro v a d h u
  cases hs : stepO (ev a) (T.brz v.root) with
  | some d' =>
    simp only [derElem, hs] at h
    cases h
    have e : step T.brz v.root a = d := (stepO_sound (hev a) _ _ hs).symm
    rw [View.holds_step hT v a u, e]
  | none =>
    simp only [derElem, hs] at h
    cases v with
    | memb q =>
      simp only [View.target, View.root] at h
      cases h
      show (View.memb q : View α .brz).Holds T (a :: u) ↔
        (View.memb (fb a q) : View α .brz).Holds T u
      rw [View.holds_memb, View.holds_memb]
      exact (hfb a q u).symm
    | reach q t => simp [View.target] at h

/-- Stepping over characters keeps the target and moves the view along
them. -/
theorem derWord_sound {T : Transitions α} {der : Option (RE α) → RE α → σ → Option (RE α)}
    (hd : DerSound T der) :
    ∀ (pre : List σ) (v v' : View α .brz), derWord der v pre = some v' →
      v'.target = v.target ∧ ∀ u, v.Holds T (pre ++ u) ↔ v'.Holds T u := by
  intro pre
  induction pre with
  | nil =>
    intro v v' h
    simp only [derWord] at h
    cases h
    exact ⟨rfl, fun _ => Iff.rfl⟩
  | cons a pre ih =>
    intro v v' h
    simp only [derWord] at h
    split at h
    · rename_i d hdd
      obtain ⟨ht, hiff⟩ := ih _ _ h
      exact ⟨ht.trans (View.target_withRoot v d),
        fun u => (hd v a d hdd (pre ++ u)).trans (hiff u)⟩
    · cases h

end Step

/-! ## Dead views -/

/-- A live search that stops with an empty frontier and without failing
finds the view dead. -/
theorem LiveSound.dead {T : Transitions α} {live : View α .brz → List (RE α) × Bool}
    (hl : LiveSound T live) {v : View α .brz} (h : live v = ([], false)) :
    LiveComplete (T.cofs .brz) (accOf v.target) v.root [] := by
  have hc := hl v (by rw [h])
  rw [h] at hc
  exact hc

section Dead
variable [EBA α σ]

/-- A view whose live search completes with no live state holds of no word
(`live.is_dead()`, `seq_regex_live.cpp:283-285`). -/
theorem View.not_holds_of_dead {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    (v : View α m) (ht : v.target ≠ some .bot)
    (hd : LiveComplete (T.cofs m) (accOf v.target) v.root []) (u : List σ) :
    ¬ v.Holds T u := by
  intro h
  obtain ⟨s, -, hl, -⟩ := View.live_split hT v ht (u := []) (w := u) h
  exact List.not_mem_nil (hd s hl)

/-- The `is_dead` conflict of the simplification of the mem facet
(`seq_mem_facet.cpp:847-851`): a membership whose view is dead refutes its
dependency. The view is dead if its live search completes with no live
state (`live.is_dead()`), or if its state is `∅` (`seq::is_dead`,
`seq_view.cpp:37-39`). -/
theorem WalkInv.dead_conflict {T : Transitions α} (hT : T.Contract (σ := σ))
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {w : Word σ S C} {v : View α .brz} {d : List Λ}
    (hf : (⟨.mem w v, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D) (ht : v.target ≠ some .bot)
    (hdead : LiveComplete (T.cofs .brz) (accOf v.target) v.root [] ∨ v.root = .bot) :
    False := by
  have hm : v.Holds T (evalW V w) := h _ hf hdD
  rcases hdead with hd | hr
  · exact View.not_holds_of_dead hT v ht hd _ hm
  · exact View.not_holds_bot hT v ht hr _ hm

end Dead

/-! ## The rule `mem_char_split` -/

section CharSplit
variable [EBA α σ]

/-- The branches of `mem_char_split` (`mem_char_split::iterator::next`,
1311-1332) on a membership `pre · ch · rest ∈ v`, whose view is `v'` after
the literals `pre`: one for each Brzozowski cofactor `(g, s)` of the state
of `v'`, in order. A branch assumes that `g` admits `ch`, and replaces the
membership by `rest ∈ v'` in state `s`. -/
def charSplit (T : Transitions α) (ch : CharTerm σ C) (rest : Word σ S C) (v' : View α .brz) :
    List (Branch α σ S C I) :=
  (T.brz v'.root).map fun c =>
    ⟨none, [.ari fun V => EBA.models c.1 (ch.eval V) = true, .mem rest (v'.withRoot c.2)]⟩

/-- `mem_char_split` is exhaustive: when the membership holds, so does one
of its branches. -/
theorem charSplit_exhaustive {T : Transitions α} (hT : T.Contract (σ := σ))
    {der : Option (RE α) → RE α → σ → Option (RE α)} (hd : DerSound T der) {V : Asg σ S C I}
    {pre : List σ} {ch : CharTerm σ C} {rest : Word σ S C} {v v' : View α .brz}
    (hw : derWord der v pre = some v') (ht : v.target ≠ some .bot)
    (h : v.Holds T (evalW V (ofLit pre ++ Tok.ch ch :: rest))) :
    ∃ b ∈ charSplit T ch rest v', b.Holds T V := by
  rw [evalW_append, evalW_ofLit] at h
  obtain ⟨ht', hiff⟩ := derWord_sound hd pre v v' hw
  have hm : v'.Holds T (ch.eval V :: evalW V rest) := (hiff _).mp h
  have ht'' : v'.target ≠ some .bot := by
    rw [ht']
    exact ht
  obtain ⟨c, hc, hmod, -, hrest⟩ := View.holds_cons hT v' ht'' hm
  refine ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, trivial, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hmod
  · rcases List.mem_singleton.mp hx with rfl
    exact hrest

/-- A state without cofactors refutes the dependency of the membership
(`mem_char_split::split`, 1356-1360). -/
theorem WalkInv.charSplit_conflict {T : Transitions α} (hT : T.Contract (σ := σ))
    {der : Option (RE α) → RE α → σ → Option (RE α)} (hd : DerSound T der) {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {pre : List σ}
    {ch : CharTerm σ C} {rest : Word σ S C} {v v' : View α .brz} {d : List Λ}
    (hf : (⟨.mem (ofLit pre ++ Tok.ch ch :: rest) v, d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (ht : v.target ≠ some .bot) (hw : derWord der v pre = some v')
    (hnil : T.brz v'.root = []) : False := by
  obtain ⟨b, hb, -⟩ := charSplit_exhaustive hT hd hw ht (h _ hf hdD)
  rw [charSplit, hnil] at hb
  exact List.not_mem_nil hb

variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `mem_char_split` keeps the walk invariant: some branch keeps it, entered
with the dependency of the membership after dropping any facts, such as the
split membership. -/
theorem WalkInv.charSplit {T : Transitions α} (hT : T.Contract (σ := σ))
    {der : Option (RE α) → RE α → σ → Option (RE α)} (hd : DerSound T der) {V : Asg σ S C I}
    {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {pre : List σ}
    {ch : CharTerm σ C} {rest : Word σ S C} {v v' : View α .brz} {d : List Λ}
    (hf : (⟨.mem (ofLit pre ++ Tok.ch ch :: rest) v, d⟩ : DFact α σ S C I Λ) ∈ fs)
    (hdD : d ⊆ D) (ht : v.target ≠ some .bot) (hw : derWord der v pre = some v') :
    ∃ b ∈ charSplit (I := I) T ch rest v', ∀ fs', fs' ⊆ fs →
      WalkInv T V D (b.apply d fs') := by
  obtain ⟨b, hb, hB⟩ := charSplit_exhaustive hT hd hw ht (h _ hf hdD)
  exact ⟨b, hb, fun _ hsub => walkInv_apply (h.mono hsub) fun _ => hB⟩

end CharSplit

/-! ## Examples -/

section Examples

/-- A toy oracle: a step keeps the state, `nullable` holds of `ε` only, and
every live search finds `ε`, then `p₁`, and completes. -/
private def O₁ : SplitOracle Nat Nat :=
  ⟨fun _ r _ => some r, fun r => some (decide (r = .eps)), fun _ => ([.eps, .pred 1], false)⟩

/-- A word of literals yields the empty branch iff it ends in an accepting
state. -/
example : enumFrom (S := Nat) (C := Nat) O₁ (ofLit [1, 2]) (.memb .eps) = [some []] := rfl

example : enumFrom (S := Nat) (C := Nat) O₁ (ofLit [1, 2]) (.memb (.pred 1)) = [] := rfl

/-- On `x₀ · x₁`, `x₀` takes a reach view to each live state in turn, and
`x₁`, which ends the word, the view in that state. -/
example : enumFrom (S := Nat) (C := Nat) O₁ [.var 0, .var 1] (.memb .eps) =
    [some [(0, .reach .eps .eps), (1, .memb .eps)],
      some [(0, .reach .eps (.pred 1)), (1, .memb (.pred 1))]] := rfl

/-- A failed live search ends with an undecided event. -/
example : enumFrom (S := Nat) (C := Nat) { O₁ with live := fun _ => ([.eps], true) }
    [.var 0, .var 1] (.memb .eps) = [some [(0, .reach .eps .eps), (1, .memb .eps)], none] :=
  rfl

/-- A step to `∅` ends a candidate. With no candidate left, the search
refutes the membership. -/
example : enumFrom (S := Nat) (C := Nat) { O₁ with der := fun _ _ _ => some .bot }
    [.var 0, .ch (.lit 5)] (.memb .eps) = [] := rfl

/-- A character variable gives up at once. -/
example : memSplit (S := Nat) (C := Nat) O₁ [.ch (.cvar 0), .var 1] (.memb .eps) = [none] :=
  rfl

/-- With an undecided guard, a membership view falls back to the derivative,
and a reach view has no step. -/
example : derElem (σ := Nat) (fun _ _ => none) (fun _ => [((0 : Nat), RE.eps)])
    (fun _ _ => .bot) none .eps 3 = some .bot := rfl

example : derElem (σ := Nat) (fun _ _ => none) (fun _ => [((0 : Nat), RE.eps)])
    (fun _ _ => .bot) (some .eps) .eps 3 = none := rfl

/-- The budget may cut a search after the branch `0`, before the branch
`1`. If only `1` holds, every branch that the pulls return is refuted, and
only `gave_up()` keeps the driver from a wrong refutation. -/
example : Run [some 0, some 1] [0] true := run_cut [some 0] [some 1]

/-- A run that does not give up returns every branch. -/
example : ¬ Run [some 0, some 1] [0] false := by
  rintro (⟨h, -⟩ | ⟨_, _, _, _, h⟩)
  · simp at h
  · cases h

end Examples

end Z3SeqProofs.NSeq
