import Z3SeqProofs.Resplit.Decide
import Z3SeqProofs.View
import Z3SeqProofs.NSeq.Monadic

/-!
# View splits

The view split `σ̌(r) = {(r/s, s) | s ∈ δ*(r)}` instantiates the split
function `τ` of `Decide.lean` in two ways.

* Over a derivative (`viewOps`). A right side is a regex or a view `r/s`
  (`RV`), and the view holds of `u` iff `δᵤ(r) = s` and `s ≠ ∅`
  (`RV.Holds`; for the plain derivative this is `ViewPred` of `View.lean`,
  by `RV.holds_view_derivative`). The derivative is a parameter `δ` with
  `DerExact δ`, and `ders r` is a list of derivatives of `r`. `DersCover`
  asks that it hold each derivative `δᵤ(r)` from which some word is
  accepted; the dead ones may be left out, as `L(s) = ∅` in their pairs.
  Theorem [View] then holds for the list (`splitV_correct`).
* As `seq::monadic` runs it (`monOps`). A right side is a view of the
  engine (`View α m`, `Constraint.lean`), the derivative is `der_elem`, the
  primitive constraint `x ∈ R` is the membership view of `R`, and the split
  of `R` pairs the reach view `View(R, s)` with `s`, for each live state
  `s` of `R`. The split law follows from `View.live_split` and
  `View.holds_append` when the live search finds every live state
  (`LiveComplete`; `monOps_split`). `monOps_correct_of_sound` takes the
  laws from the contract of the engine's oracle (`MonOracle.Sound`).

With an exact test of `⊓ ds`, Theorem [Decision procedure] holds for both
(`viewOps_decide`, `viewOps_decideB`, `monOps_decide`). For the memberships
that the engine takes (`Memb`), `monOps_refutes` and `monOps_solves` state
it against `MonSat`.

## `seq::monadic` and `Decide`

`monW` (`Monadic.lean`) models the search of `seq::monadic`
(`src/ast/seq/seq_monadic.cpp`). Its steps are those of `Reduce` with
`monOps` (step: where the C++ takes it):

* `Reduce(ε, R) = nullable(R)`: `monadic::nullable`, at the end of a word
  (`monadic::advance_pos`).
* `Reduce(a·v, R) = Reduce(v, δₐ(R))`: `monadic::der_elem`.
* `Reduce(x, R) = (x ∈ R)`: the membership view of `R`, for a variable that
  ends the word (`monadic::commit_next`).
* `Reduce(x·v, R)`: the reach view `View(R, s)`, for each live state `s` of
  `R` in turn (`monadic::commit_next`; `monadic::push_frame`).
* The test of a disjunct: `monadic::group_nonempty`.
* The read-off: `monadic::materialize_recorded`, `monadic::materialize_all`.

The engine differs from `Decide` in these ways, which `MonSearch.lean`
accounts for in its refinement of `Decide` by `monSearch`:

* It enumerates the disjuncts depth-first (`monadic::run_search`), not as a
  normal form, and it tests a group as soon as the group is complete or
  holds two views, which prunes every disjunct that extends a refuted one.
* A literal step to `∅` ends the candidate at once. In `Reduce`, the
  disjuncts below such a step are unsatisfiable.
* Its answers have three values, and an undecided disjunct does not stop
  the search: a refuted test or literal step still refutes its disjunct,
  and a later disjunct whose tests all hold still answers `sat`. Undecided
  or unexplored disjuncts only turn the final refutation into `l_undef`
  (`m_any_undef`; `monadic::leaf`). Running out of budget or resources, or
  a product test that cannot expand its states, gives up the whole run
  (`m_giveup`; `monadic::out_of_budget`, `monadic::group_nonempty`).
* `monW` models one oriented search (`monadic::decide_oriented`), not the
  two optional policies of `monadic::decide`. Under `orientation::retry`,
  `monadic::decide_policy` reads the memberships backwards when the forward
  search ran out of work (a budget or state-expansion bail), unless a
  reversed attempt with the full budget has failed since the last `check`
  or `solve` (`m_retry_disabled`). With `split_rounds > 0`, a cheap first
  attempt that ran out of work leads to `monadic::decide_split`, which
  decides relaxations that keep only some conjuncts of top-level
  intersections: refuting a relaxation refutes the original, and a model of
  it that every dropped conjunct accepts is a model of the original. The
  class defaults are forward reading and no rounds (`monadic::config`,
  `seq_monadic.h`); nseq's `mem_leaf_split`, enabled by default
  (`smt.seq.monadic_leaf`), sets retry and 10 rounds in its constructor
  (`mem_leaf_split::mem_leaf_split`, `seq_mem_facet.h`).
* The read-off gives the empty word to a variable that no view constrains;
  `Ops.sol` gives it what the test of `⊓ []` answers. Any word will do
  (`Ops.readOff`).
* A word with a character variable gives up (`monadic::can_decide_term`),
  and `wordTerm` is `none` for it.

## Modelling choices

* `DersCover` stands for the finiteness of `δ*(r)` modulo ACI; a list that
  holds `r` and is closed under `δ` covers (`DersCover.of_closure`). The
  plain derivative of `Derivatives.lean` does not normalize, so a regex
  such as `a*` has infinitely many live derivatives, and no list covers
  them; the instance needs a normalizing derivative, as Z3's is. That the
  closure of Z3's derivative is finite is still open (`CofactorTargets.lean`
  reduces it to a question about leaves).
* The test of `⊓ ds` is a parameter, as in `Decide.lean`. The contract of
  the engine's `group_nonempty` covers only its refutations
  (`ProductSound`), so the test with a witness is a separate parameter.
* `monOps` tests nullability with `null`. The engine's `nullable` agrees
  with it whenever it answers (`NullCorrect`).
-/
namespace Z3SeqProofs.Resplit

open Z3SeqProofs.NSeq

variable {α σ X : Type}

/-! ## The view split over a derivative -/

/-- The iterated derivative `δᵤ(r)`, for a derivative `δ`. -/
def iterDer (δ : RE α → σ → RE α) : List σ → RE α → RE α
  | [], r => r
  | a :: u, r => iterDer δ u (δ r a)

/-- The derivatives of `r` stay in a list that holds `r` and is closed
under `δ`. -/
theorem iterDer_mem {δ : RE α → σ → RE α} {C : List (RE α)} (hC : ∀ q ∈ C, ∀ a, δ q a ∈ C) :
    ∀ (u : List σ) (r : RE α), r ∈ C → iterDer δ u r ∈ C
  | [], _, hr => hr
  | a :: u, r, hr => iterDer_mem hC u (δ r a) (hC r hr a)

/-- A right side of a primitive constraint: a regex, or a view `r/s`. -/
inductive RV (α : Type) where
  | re (r : RE α)
  | view (r s : RE α)

/-- The view split `σ̌(r)`, over a list `ders r` of derivatives of `r`. -/
def splitV (ders : RE α → List (RE α)) (r : RE α) : List (RV α × RE α) :=
  (ders r).map fun s => (.view r s, s)

section Deriv
variable [EBA α σ]

theorem iterDer_correct {δ : RE α → σ → RE α} (hd : DerExact δ) (u : List σ) (r : RE α)
    (v : List σ) : L (iterDer δ u r) v ↔ L r (u ++ v) := by
  induction u generalizing r with
  | nil => exact Iff.rfl
  | cons a u ih =>
    show L (iterDer δ u (δ r a)) v ↔ L r (a :: (u ++ v))
    rw [ih, hd r a]

theorem iterDer_derivative (u : List σ) (r : RE α) :
    iterDer (fun q c => derivative c q) u r = iterDerivative u r := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih => exact ih (derivative a r)

/-- `w ∈ L(d)`: a view `r/s` holds of `w` iff `δ_w(r) = s` and `s ≠ ∅`. -/
def RV.Holds (δ : RE α → σ → RE α) : RV α → List σ → Prop
  | .re r, w => L r w
  | .view r s, w => iterDer δ w r = s ∧ s ≠ .bot

/-- With the plain derivative, a view is `ViewPred`. -/
theorem RV.holds_view_derivative (r s : RE α) (w : List σ) :
    (RV.view r s).Holds (fun q c => derivative c q) w ↔ ViewPred r s w := by
  show iterDer (fun q c => derivative c q) w r = s ∧ s ≠ .bot ↔
    iterDerivative w r = s ∧ s ≠ .bot
  rw [iterDer_derivative]

/-- `ders r` holds each derivative of `r` from which some word is
accepted. -/
def DersCover (δ : RE α → σ → RE α) (ders : RE α → List (RE α)) : Prop :=
  ∀ r (u v : List σ), L (iterDer δ u r) v → iterDer δ u r ∈ ders r

/-- A list of derivatives covers when it holds `r` and is closed under
`δ`. -/
theorem DersCover.of_closure {δ : RE α → σ → RE α} {ders : RE α → List (RE α)}
    (hr : ∀ r, r ∈ ders r) (hC : ∀ r, ∀ q ∈ ders r, ∀ a, δ q a ∈ ders r) :
    DersCover δ ders :=
  fun r u _ _ => iterDer_mem (hC r) u r (hr r)

/-- Theorem [View], for a list of derivatives that covers. -/
theorem splitV_correct {δ : RE α → σ → RE α} {ders : RE α → List (RE α)} (hd : DerExact δ)
    (hc : DersCover δ ders) (r : RE α) (u v : List σ) :
    L r (u ++ v) ↔ ∃ p ∈ splitV ders r, p.1.Holds δ u ∧ L p.2 v := by
  constructor
  · intro h
    have h' : L (iterDer δ u r) v := (iterDer_correct hd u r v).mpr h
    refine ⟨(.view r (iterDer δ u r), iterDer δ u r),
      List.mem_map.mpr ⟨_, hc r u v h', rfl⟩, ⟨rfl, fun hb => ?_⟩, h'⟩
    rw [hb] at h'
    exact h'
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨he, _⟩ := h1
    rw [← iterDer_correct hd, he]
    exact h2

/-- The operations of `Decide` with the view split over `δ`. -/
def viewOps (δ : RE α → σ → RE α) (ders : RE α → List (RE α))
    (wit : List (RV α) → Option (List σ)) : Ops σ (RE α) (RV α) where
  Lr := L
  Ld := RV.Holds δ
  der a r := δ r a
  null := null
  compl := RE.compl
  split := splitV ders
  ofR := RV.re
  witness := wit

theorem viewOps_correct {δ : RE α → σ → RE α} {ders : RE α → List (RE α)}
    {wit : List (RV α) → Option (List σ)} (hd : DerExact δ) (hc : DersCover δ ders)
    (hw : WitnessExact (RV.Holds δ) wit) : (viewOps δ ders wit).Correct :=
  ⟨fun a r v => hd r a v, fun r => null_correct r, splitV_correct hd hc, fun _ _ => Iff.rfl, hw⟩

theorem viewOps_complCorrect (δ : RE α → σ → RE α) (ders : RE α → List (RE α))
    (wit : List (RV α) → Option (List σ)) : (viewOps δ ders wit).ComplCorrect :=
  fun _ _ => Iff.rfl

/-- Theorem [Decision procedure] with the view split over `δ`. -/
theorem viewOps_decide [DecidableEq X] {δ : RE α → σ → RE α} {ders : RE α → List (RE α)}
    {wit : List (RV α) → Option (List σ)} (hd : DerExact δ) (hc : DersCover δ ders)
    (hw : WitnessExact (RV.Holds δ) wit) {Φ : List (Term σ X × RE α)} :
    (viewOps δ ders wit).decide Φ = true ↔ ∃ θ : X → List σ, ∀ p ∈ Φ, L p.2 (Term.eval θ p.1) :=
  Ops.decide_correct (viewOps_correct hd hc hw)

/-- Theorem [Decision procedure] with the view split over `δ`, for Boolean
combinations. -/
theorem viewOps_decideB [DecidableEq X] {δ : RE α → σ → RE α} {ders : RE α → List (RE α)}
    {wit : List (RV α) → Option (List σ)} (hd : DerExact δ) (hc : DersCover δ ders)
    (hw : WitnessExact (RV.Holds δ) wit) {f : MForm σ X (RE α)} :
    (viewOps δ ders wit).decideB f = true ↔ ∃ θ : X → List σ, f.Holds L θ :=
  Ops.decideB_correct (viewOps_correct hd hc hw) (viewOps_complCorrect δ ders wit)

end Deriv

/-! ## The view split of the engine -/

section Engine
variable [EBA α σ] {m : Mode}

/-- The operations of `Decide` as `seq::monadic` runs them: `der` is
`der_elem`, `x ∈ R` is the membership view of `R`, and the split of `R`
pairs the reach view `View(R, s)` with `s`, for each state `s` of the live
frontier of `R`. -/
def monOps (T : Transitions α) (O : MonOracle α σ m)
    (wit : List (View α m) → Option (List σ)) : Ops σ (RE α) (View α m) where
  Lr := L
  Ld v w := v.Holds T w
  der a r := O.der r a
  null := null
  compl := RE.compl
  split r := (O.live r).1.map fun s => (View.reach r s, s)
  ofR := View.memb
  witness := wit

/-- The split law of the engine: `mem_split` with the live frontier. -/
theorem monOps_split {T : Transitions α} (hT : T.Contract (σ := σ)) {O : MonOracle α σ m}
    (hl : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1) (r : RE α) (u v : List σ) :
    L r (u ++ v) ↔
      ∃ p ∈ (O.live r).1.map (fun s => ((View.reach r s : View α m), s)),
        p.1.Holds T u ∧ L p.2 v := by
  constructor
  · intro h
    obtain ⟨s, hu, hlive, hv⟩ := View.live_split hT (View.memb r : View α m)
      (by simp [View.target]) ((View.holds_memb T r _).mpr h)
    exact ⟨(View.reach r s, s), List.mem_map.mpr ⟨s, hl r s hlive, rfl⟩, hu,
      (View.holds_memb T s v).mp hv⟩
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
    exact (View.holds_memb T r _).mp
      ((View.holds_append hT (View.memb r) u v).mpr ⟨s, h1, (View.holds_memb T s v).mpr h2⟩)

theorem monOps_correct {T : Transitions α} (hT : T.Contract (σ := σ)) {O : MonOracle α σ m}
    {wit : List (View α m) → Option (List σ)} (hd : DerExact O.der)
    (hl : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1)
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit) :
    (monOps T O wit).Correct :=
  ⟨fun a r v => hd r a v, fun r => null_correct r, monOps_split hT hl,
    fun r w => View.holds_memb (m := m) T r w, hw⟩

/-- The laws from the contract of the engine's oracle, when no live search
fails. -/
theorem monOps_correct_of_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : MonOracle α σ m} (hO : O.Sound T) (hf : ∀ r, (O.live r).2 = false)
    {wit : List (View α m) → Option (List σ)}
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit) :
    (monOps T O wit).Correct :=
  monOps_correct hT hO.der (fun r => hO.live r (hf r)) hw

/-- Theorem [Decision procedure] with the view split of the engine. -/
theorem monOps_decide [DecidableEq X] {T : Transitions α} (hT : T.Contract (σ := σ))
    {O : MonOracle α σ m} {wit : List (View α m) → Option (List σ)} (hd : DerExact O.der)
    (hl : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1)
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    {Φ : List (Term σ X × RE α)} :
    (monOps T O wit).decide Φ = true ↔ ∃ θ : X → List σ, ∀ p ∈ Φ, L p.2 (Term.eval θ p.1) :=
  Ops.decide_correct (monOps_correct hT hd hl hw)

end Engine

/-! ## The memberships of the engine -/

section Bridge
variable {S C I : Type}

/-- A word of the engine as a term, or `none` when it has a character
variable. -/
def wordTerm : Word σ S C → Option (Term σ S)
  | [] => some []
  | .ch (.lit a) :: w => (wordTerm w).map (Sym.ch a :: ·)
  | .ch (.cvar _) :: _ => none
  | .var x :: w => (wordTerm w).map (Sym.var x :: ·)

theorem eval_wordTerm (V : Asg σ S C I) :
    ∀ (w : Word σ S C) (t : Term σ S), wordTerm w = some t → Term.eval V.str t = evalW V w
  | [], t, h => by
    cases Option.some.inj h
    rfl
  | .ch (.lit a) :: w, t, h => by
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
    show a :: Term.eval V.str t' = a :: evalW V w
    rw [eval_wordTerm V w t' ht']
  | .ch (.cvar _) :: _, _, h => by simp [wordTerm] at h
  | .var x :: w, t, h => by
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
    show V.str x ++ Term.eval V.str t' = V.str x ++ evalW V w
    rw [eval_wordTerm V w t' ht']

/-- The memberships of the engine as `Φ`, or `none` when a word has a
character variable. -/
def membTerms : List (Memb α σ S C) → Option (List (Term σ S × RE α))
  | [] => some []
  | p :: ms => (wordTerm p.1).bind fun t => (membTerms ms).map fun Φ => (t, p.2) :: Φ

theorem monSat_iff [EBA α σ] (V : Asg σ S C I) :
    ∀ (ms : List (Memb α σ S C)) (Φ : List (Term σ S × RE α)), membTerms ms = some Φ →
      (MonSat V ms ↔ ∀ p ∈ Φ, L p.2 (Term.eval V.str p.1))
  | [], Φ, h => by
    cases Option.some.inj h
    exact ⟨fun _ _ hp => absurd hp List.not_mem_nil, fun _ _ hp => absurd hp List.not_mem_nil⟩
  | p :: ms, Φ, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Φ', hΦ', rfl⟩ := Option.map_eq_some_iff.mp h
    unfold MonSat
    rw [List.forall_mem_cons, List.forall_mem_cons, eval_wordTerm V p.1 t ht]
    exact and_congr_right fun _ => monSat_iff V ms Φ' hΦ'

section Engine
variable [EBA α σ] [DecidableEq S] {m : Mode}

/-- A refutation by `Decide` refutes the memberships of the engine. -/
theorem monOps_refutes {T : Transitions α} (hT : T.Contract (σ := σ)) {O : MonOracle α σ m}
    {wit : List (View α m) → Option (List σ)} (hd : DerExact O.der)
    (hl : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1)
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)} (hΦ : membTerms ms = some Φ)
    (h : (monOps T O wit).decide Φ = false) (V : Asg σ S C I) : ¬ MonSat V ms := by
  intro hs
  have ht : (monOps T O wit).decide Φ = true :=
    (monOps_decide hT hd hl hw).mpr ⟨V.str, (monSat_iff V ms Φ hΦ).mp hs⟩
  rw [h] at ht
  exact Bool.noConfusion ht

/-- The solution that `Decide` reads off solves the memberships of the
engine. -/
theorem monOps_solves {T : Transitions α} (hT : T.Contract (σ := σ)) {O : MonOracle α σ m}
    {wit : List (View α m) → Option (List σ)} (hd : DerExact O.der)
    (hl : ∀ r, LiveComplete (T.cofs m) (accOf none) r (O.live r).1)
    (hw : WitnessExact (fun (v : View α m) (w : List σ) => v.Holds T w) wit)
    {ms : List (Memb α σ S C)} {Φ : List (Term σ S × RE α)} (hΦ : membTerms ms = some Φ)
    {θ : S → List σ} (h : (monOps T O wit).solve Φ = some θ) (V : Asg σ S C I) :
    MonSat { V with str := θ } ms :=
  (monSat_iff { V with str := θ } ms Φ hΦ).mpr (Ops.solve_sound (monOps_correct hT hd hl hw) h)

end Engine

end Bridge

end Z3SeqProofs.Resplit
