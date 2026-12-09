import Z3SeqProofs.NSeq.MemSplit
import Z3SeqProofs.Reverse

/-!
# The monadic engine and `mem_leaf_split`

`seq::monadic` (`src/ast/seq/seq_monadic.cpp`) decides a conjunction of
memberships `w₁ ∈ R₁, …, wₙ ∈ Rₙ` whose words share variables. The rule
`mem_leaf_split` (`seq_mem_facet.cpp:1674-1933`) feeds it memberships of a
node, and turns its refutations into conflicts.

## The search

`run_search` (`seq_monadic.cpp:500-535`) walks the memberships in order, and
each word from left to right, in a state of its regex (`monW`, `monAll`):

* A literal steps the state (`der_elem`, 52-67). A step to `∅` ends the
  candidate.
* At the end of a word, `nullable` (69-71) decides.
* The last variable of a word takes the membership view of the state. Any
  other variable takes, for each live state `s` of the state `R` in turn,
  the reach view `View(R, s)`, and the word goes on from `s` (`advance_pos`,
  392-421; `push_frame`, 423-435). A failed live search leaves the run
  undecided.
* Each candidate joins the group of its variable (`commit_next`, 437-498),
  whose views must have a common word. `group_nonempty` (249-284) tests the
  group when it has more than one view, or when the variable occurs in no
  later position (`finalize`). An empty group ends the candidate. An
  undecided test lets it pass, but a run that then reaches the end is
  undecided (`m_undef_vars`; `leaf`, 286-309).

`monSearch_refutes`: when every candidate ends, no assignment satisfies the
memberships.

## Attempts and cores

`check` (1040-1050) decides by attempts (`decide`, 840-869): the memberships
as given, or relaxed to conjuncts of their regexes (`split_conjuncts`,
581-588; `decide_split`, 675-814), each in either orientation
(`decide_oriented`, 537-571). A reversed attempt reverses each regex
(`reverse_regex`, 149-157) and each word, with a fresh variable for the
reverse of each variable (`mk_rev_var`, 159-165). `refuted_sound`: a
refutation of any attempt refutes the memberships. `minimize_core`
(1011-1038) then drops each membership whose removal keeps a refutation.
`CoreRun.spec`: the core is refuted.

## The rule

`mem_leaf_split::ask_core` (`seq_mem_facet.cpp:1692-1826`) feeds the plain
memberships, in some order and possibly after consuming their prefixes of
literals (`normalize_prefix`), and caches its results by the fed
memberships. A refutation is a conflict on the dependencies of the core, or
of every fed membership when it comes from the cache
(`WalkInv.leaf_conflict`). This covers both the root ask (`root_refute`,
1841-1855) and the ask of a settled leaf. A solution splits the node: the
first child pins each variable to its witness, and the second declines
(`mem_leaf_split::iterator::next`, 1828-1839) and is the node unchanged. The
split `mem-length-bounds` has the same two children. `WalkInv.decline`: the
second child keeps the walk invariant, whatever the first one adds.

## The contract of the oracle

`MonOracle.Sound`:

* `der_elem` is a derivative (`DerExact`): `mk_derivative` and the rewriter
  keep the language.
* `nullable` is right when it answers (`NullCorrect`).
* A live search that does not fail finds every live state (`LiveComplete`).
  `advance_pos` pulls the live states lazily, one for each backtrack; every
  candidate ends only after all of them are pulled, so the model takes the
  whole frontier at once.
* `group_nonempty` refutes a group only with an emptiness certificate
  (`ProductSound`). It tests the distinct views of the group, and caches its
  answers by the set of distinct views; `ProductSound.of_sub` lifts the
  contract of `product_nonempty` (88) to such answers.
* `reverse_regex` reverses the language when it answers (`RevSound`).

No group holds a view with target `∅`, as `product_refutes` needs: a reach
view `View(R, s)` comes from a live state `s` of a state `R ≠ ∅`
(`GReach.ne_bot`).

## Modelling choices

* The model is generic in the mode of the states (`m_config.m_mode`).
* The budget, `m_giveup`, the order of the attempts (`decide_policy`,
  816-838) and the lookahead probes of `decide_split` are not modelled. They
  decide which attempts run and where a run stops; any attempt in which
  every candidate ends is a refutation.
* Each attempt resets the caches (`reset_search`, 130-147), so each attempt
  has its own oracle.
* A word is a list of tokens (`parse_term`, 92). A character variable gives
  up (`can_decide_term`, 980), and `ask_core` does not feed such words.
* The fresh reversed variables are the variables of the reversed assignment
  `Asg.rev`.
* The leaf cache is keyed by the memberships, which its pairs of hash-consed
  terms and regexes denote.
* Solutions and witnesses (`materialize_all`, 371) are not modelled: the
  split of a solution is sound through its second child.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## The engine and its oracle -/

/-- A membership `w ∈ R` that the engine decides (`monadic::add`,
`seq_monadic.cpp:944`). -/
abbrev Memb (α σ S C : Type) := Word σ S C × RE α

/-- The groups of a run (`m_groups`): the view of each candidate with its
variable, the latest first. -/
abbrev MonGroups (α S : Type) (m : Mode) := List (S × View α m)

/-- What the engine asks of the solver, in the mode `m`:

* `der r a` is `der_elem` (`seq_monadic.cpp:52-67`): the state after the
  character `a` from the state `r`.
* `nullO r` is `nullable` (69-71), with `none` for `l_undef`.
* `live r` is the live frontier of the state `r`, in the order in which
  `advance_pos` (392-421) pulls it, and whether the live search failed.
* `prod vs` is `group_nonempty` (249-284) on a group with the views `vs`:
  `some false` when their product is empty, `none` for `l_undef`. -/
structure MonOracle (α σ : Type) (m : Mode) where
  der : RE α → σ → RE α
  nullO : RE α → Option Bool
  live : RE α → List (RE α) × Bool
  prod : List (View α m) → Option Bool

section Specs
variable [EBA α σ]

/-- A step function is the derivative: `mk_derivative` and the rewriter
keep the language. -/
def DerExact (der : RE α → σ → RE α) : Prop :=
  ∀ r a (u : List σ), L (der r a) u ↔ L r (a :: u)

theorem derExact_derivative : DerExact (fun (r : RE α) (a : σ) => derivative a r) :=
  fun r a u => derivative_correct r a u

/-- The contract of the oracle of the engine. -/
structure MonOracle.Sound (T : Transitions α) {m : Mode} (O : MonOracle α σ m) : Prop where
  der : DerExact O.der
  null : NullCorrect O.nullO
  live : ∀ r, (O.live r).2 = false → LiveComplete (T.cofs m) (accOf none) r (O.live r).1
  prod : ProductSound (σ := σ) T m O.prod

/-- `group_nonempty` (`seq_monadic.cpp:249-284`) tests the distinct views of
a group with `product_nonempty`, and caches its answer by the set of
distinct views. An oracle that refutes a group only when another one
refutes some of its views is sound. -/
theorem ProductSound.of_sub {T : Transitions α} {m : Mode}
    {p p' : List (View α m) → Option Bool} (hp : ProductSound (σ := σ) T m p)
    (h : ∀ vs, p' vs = some false → ∃ vs', p vs' = some false ∧ ∀ v ∈ vs', v ∈ vs) :
    ProductSound (σ := σ) T m p' := by
  intro vs hf
  obtain ⟨vs', hf', hsub⟩ := h vs hf
  obtain ⟨Inv, hc, ws, hi, hws⟩ := hp vs' hf'
  exact ⟨Inv, hc, ws, hi, fun w hw => hsub w (hws w hw)⟩

/-- `reverse_regex` (`seq_monadic.cpp:149-157`) reverses the language when
it answers. -/
def RevSound (rv : RE α → Option (RE α)) : Prop :=
  ∀ r r', rv r = some r' → ∀ u : List σ, L r' u ↔ L r u.reverse

theorem revSound_reverse : RevSound (σ := σ) (fun r : RE α => some r.reverse) := by
  intro r r' h u
  obtain rfl : r.reverse = r' := Option.some.inj h
  exact L_reverse r u

end Specs

section Groups
variable [DecidableEq S]

/-- The views of the group of `x`. -/
def viewsOf {m : Mode} (x : S) (g : MonGroups α S m) : List (View α m) :=
  g.filterMap fun e => if e.1 = x then some e.2 else none

theorem mem_viewsOf {m : Mode} {x : S} {g : MonGroups α S m} {v : View α m} :
    v ∈ viewsOf x g ↔ (x, v) ∈ g := by
  unfold viewsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, v'⟩, he, hev⟩
    by_cases hy : y = x
    · subst hy
      simp at hev
      subst hev
      exact he
    · simp [hy] at hev
  · intro h
    exact ⟨(x, v), h, by simp⟩

end Groups

/-- The variable of a token. -/
def Tok.varOf : Tok σ S C → Option S
  | .var x => some x
  | .ch _ => none

/-- The variables of a word, in order. -/
def wordVars (w : Word σ S C) : List S :=
  w.filterMap Tok.varOf

/-! ## The search -/

section Search
variable [DecidableEq α] [DecidableEq S]

/-- The test of `commit_next` (`seq_monadic.cpp:437-498`) on a candidate
from the state `R`, whose group has the views `vs`: the state `∅` has no
candidates, and `group_nonempty` tests the group when it is final (`fin`)
or has more than one view. -/
def groupTest {m : Mode} (O : MonOracle α σ m) (fin : Bool) (R : RE α)
    (vs : List (View α m)) : Option Bool :=
  if R = .bot then some false
  else if (fin || decide (1 < vs.length)) then O.prod vs
  else some true

/-- The candidate `x ∈ cv` from the state `R` joins the group of `x`, and
the search goes on with `k`. An empty group ends the candidate, and an
undecided test marks the run undecided. -/
def tryCand {m : Mode} (O : MonOracle α σ m) (fin : Bool) (R : RE α) (x : S)
    (cv : View α m) (g : MonGroups α S m) (u : Bool)
    (k : MonGroups α S m → Bool → List (Option (MonGroups α S m))) :
    List (Option (MonGroups α S m)) :=
  match groupTest O fin R (viewsOf x ((x, cv) :: g)) with
  | some false => []
  | some true => k ((x, cv) :: g) u
  | none => k ((x, cv) :: g) true

/-- The events of the search from a position in a word, in the state `R`,
with the groups `g` and the flag `u` of an undecided test, in order:
`some g` for each solution, `none` for each candidate that the search
abandons undecided. `later` are the variables of the later memberships, and
`k` goes on with them at the end of the word. -/
def monW {m : Mode} (O : MonOracle α σ m) (later : List S)
    (k : MonGroups α S m → Bool → List (Option (MonGroups α S m))) :
    Word σ S C → RE α → MonGroups α S m → Bool → List (Option (MonGroups α S m))
  | [], R, g, u =>
    match O.nullO R with
    | some true => k g u
    | some false => []
    | none => [none]
  | .ch (.lit a) :: w, R, g, u =>
    if O.der R a = .bot then [] else monW O later k w (O.der R a) g u
  | .ch (.cvar _) :: _, _, _, _ => [none]
  | [.var x], R, g, u => tryCand O (!decide (x ∈ later)) R x (.memb R) g u k
  | .var x :: t :: w, R, g, u =>
    (O.live R).1.flatMap (fun s =>
        tryCand O (!decide (x ∈ wordVars (t :: w) ++ later)) R x (.reach R s) g u
          (fun g' u' => monW O later k (t :: w) s g' u')) ++
      (if (O.live R).2 then [none] else [])

/-- The events of the search over the memberships, from the groups `g` and
the flag `u`. At the end, `leaf` (`seq_monadic.cpp:286-309`) finds a
solution, or is undecided after an undecided test. -/
def monAll {m : Mode} (O : MonOracle α σ m) :
    List (Memb α σ S C) → MonGroups α S m → Bool → List (Option (MonGroups α S m))
  | [], g, u => [if u then none else some g]
  | (w, R) :: ms, g, u =>
    monW O (ms.flatMap fun p => wordVars p.1) (fun g' u' => monAll O ms g' u') w R g u

/-- The search of an attempt (`run_search`, `seq_monadic.cpp:500-535`). A
word with a character variable gives up (`can_decide_term`, 980). -/
def monSearch {m : Mode} (O : MonOracle α σ m) (ms : List (Memb α σ S C)) :
    List (Option (MonGroups α S m)) :=
  if ms.any (fun p => p.1.any Tok.isCVar) then [none] else monAll O ms [] false

end Search

section Holds
variable [EBA α σ]

/-- The assignment `V` satisfies the memberships. -/
def MonSat (V : Asg σ S C I) (ms : List (Memb α σ S C)) : Prop :=
  ∀ p ∈ ms, L p.2 (evalW V p.1)

theorem MonSat.mono {V : Asg σ S C I} {ms ms' : List (Memb α σ S C)} (h : MonSat V ms)
    (hs : ∀ p ∈ ms', p ∈ ms) : MonSat V ms' :=
  fun p hp => h p (hs p hp)

/-- The groups hold: each variable satisfies the views of its candidates,
none of which has the target `∅`. -/
def MonGroups.Holds (T : Transitions α) {m : Mode} (V : Asg σ S C I) (g : MonGroups α S m) :
    Prop :=
  ∀ e ∈ g, e.2.target ≠ some .bot ∧ e.2.Holds T (V.str e.1)

/-- Some event is undecided, or a solution whose groups hold. -/
def Covers (T : Transitions α) {m : Mode} (V : Asg σ S C I)
    (es : List (Option (MonGroups α S m))) : Prop :=
  none ∈ es ∨ ∃ g, some g ∈ es ∧ MonGroups.Holds T V g

theorem Covers.append_left {T : Transitions α} {m : Mode} {V : Asg σ S C I}
    {es : List (Option (MonGroups α S m))} (h : Covers T V es)
    (es' : List (Option (MonGroups α S m))) : Covers T V (es ++ es') := by
  rcases h with hn | ⟨g, hg, hh⟩
  · exact Or.inl (List.mem_append_left es' hn)
  · exact Or.inr ⟨g, List.mem_append_left es' hg, hh⟩

theorem Covers.append_right {T : Transitions α} {m : Mode} {V : Asg σ S C I}
    (es : List (Option (MonGroups α S m))) {es' : List (Option (MonGroups α S m))}
    (h : Covers T V es') : Covers T V (es ++ es') := by
  rcases h with hn | ⟨g, hg, hh⟩
  · exact Or.inl (List.mem_append_right es hn)
  · exact Or.inr ⟨g, List.mem_append_right es hg, hh⟩

theorem Covers.flatMap {T : Transitions α} {m : Mode} {V : Asg σ S C I} {β : Type}
    {f : β → List (Option (MonGroups α S m))} {l : List β} {b : β} (hb : b ∈ l)
    (h : Covers T V (f b)) : Covers T V (l.flatMap f) := by
  rcases h with hn | ⟨g, hg, hh⟩
  · exact Or.inl (List.mem_flatMap.mpr ⟨b, hb, hn⟩)
  · exact Or.inr ⟨g, List.mem_flatMap.mpr ⟨b, hb, hg⟩, hh⟩

end Holds

/-! ## Soundness of the search -/

section Sound
variable [EBA α σ] [DecidableEq α] [DecidableEq S]

/-- The test does not refute a group of views with a common word. -/
theorem groupTest_ne_false {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hp : ProductSound (σ := σ) T m O.prod) {fin : Bool} {R : RE α}
    {vs : List (View α m)} (hR : R ≠ .bot) (ht : ∀ v ∈ vs, v.target ≠ some .bot)
    {u : List σ} (hh : ∀ v ∈ vs, v.Holds T u) : groupTest O fin R vs ≠ some false := by
  intro hf
  unfold groupTest at hf
  rw [ite_eq_right hR] at hf
  split at hf
  · exact product_refutes hT hp hf ht u hh
  · cases hf

/-- A candidate that holds passes the test. -/
theorem tryCand_covers {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hp : ProductSound (σ := σ) T m O.prod) {V : Asg σ S C I}
    {fin : Bool} {R : RE α} {x : S} {cv : View α m} {g : MonGroups α S m} {u : Bool}
    {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    (hroot : cv.root = R) (ht : cv.target ≠ some .bot) (hcv : cv.Holds T (V.str x))
    (hg : MonGroups.Holds T V g)
    (hk : ∀ g' u', MonGroups.Holds T V g' → Covers T V (k g' u')) :
    Covers T V (tryCand O fin R x cv g u k) := by
  have hR : R ≠ .bot := fun hb => View.not_holds_bot hT cv ht (hroot.trans hb) _ hcv
  have hg' : MonGroups.Holds T V ((x, cv) :: g) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ht, hcv⟩
    · exact hg e he
  have hne : groupTest O fin R (viewsOf x ((x, cv) :: g)) ≠ some false :=
    groupTest_ne_false hT hp hR (fun v hv => (hg' (x, v) (mem_viewsOf.mp hv)).1)
      (u := V.str x) (fun v hv => (hg' (x, v) (mem_viewsOf.mp hv)).2)
  unfold tryCand
  cases hgt : groupTest O fin R (viewsOf x ((x, cv) :: g)) with
  | none => exact hk _ _ hg'
  | some b =>
    cases b with
    | false => exact absurd hgt hne
    | true => exact hk _ _ hg'

/-- The search from a position covers every assignment that satisfies the
rest of the word and whose groups hold. -/
theorem monW_covers {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hO : O.Sound T) {V : Asg σ S C I} (later : List S)
    {k : MonGroups α S m → Bool → List (Option (MonGroups α S m))}
    (hk : ∀ g' u', MonGroups.Holds T V g' → Covers T V (k g' u')) :
    ∀ (w : Word σ S C) (R : RE α) (g : MonGroups α S m) (u : Bool), MonGroups.Holds T V g →
      L R (evalW V w) → Covers T V (monW O later k w R g u) := by
  intro w
  induction w with
  | nil =>
    intro R g u hg h
    cases hn : O.nullO R with
    | none =>
      refine Or.inl ?_
      simp only [monW, hn]
      exact List.mem_singleton_self _
    | some b =>
      have hb : b = true := by
        rw [← hO.null R b hn]
        exact (null_correct (σ := σ) R).mpr h
      subst hb
      simp only [monW, hn]
      exact hk g u hg
  | cons t w ih =>
    intro R g u hg h
    rcases t with ⟨a | _⟩ | x
    · have h' : L (O.der R a) (evalW V w) := (hO.der R a (evalW V w)).mpr h
      by_cases hb : O.der R a = .bot
      · rw [hb] at h'
        exact False.elim h'
      · simp only [monW, ite_eq_right hb]
        exact ih _ g u hg h'
    · refine Or.inl ?_
      simp only [monW]
      exact List.mem_singleton_self _
    · cases w with
      | nil =>
        simp only [monW]
        refine tryCand_covers hT hO.prod rfl (by simp [View.target]) ?_ hg hk
        rw [evalW_singleton] at h
        exact (View.holds_memb T R _).mpr h
      | cons t w =>
        have hR : R ≠ .bot := by
          intro hb
          rw [hb] at h
          exact False.elim h
        have h1 : (View.memb R : View α m).Holds T (V.str x ++ evalW V (t :: w)) :=
          (View.holds_memb T R _).mpr h
        obtain ⟨s, hx, hl, hs⟩ :=
          View.live_split hT (.memb R : View α m) (by simp [View.target]) h1
        have hsb : s ≠ .bot := GReach.ne_bot hl.1 hR
        simp only [monW]
        cases hf : (O.live R).2 with
        | true =>
          exact Covers.append_right _
            (Or.inl (by rw [ite_eq_left rfl]; exact List.mem_singleton_self _))
        | false =>
          have hsm : s ∈ (O.live R).1 := hO.live R hf s hl
          refine Covers.append_left (Covers.flatMap hsm ?_) _
          exact tryCand_covers hT hO.prod rfl (fun he => hsb (Option.some.inj he)) hx hg
            (fun g' u' hg' => ih s g' u' hg' ((View.holds_memb T s _).mp hs))

/-- The search over the memberships covers every assignment that satisfies
them and whose groups hold. -/
theorem monAll_covers {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hO : O.Sound T) {V : Asg σ S C I} :
    ∀ (ms : List (Memb α σ S C)) (g : MonGroups α S m) (u : Bool), MonGroups.Holds T V g →
      MonSat V ms → Covers T V (monAll O ms g u) := by
  intro ms
  induction ms with
  | nil =>
    intro g u hg _
    cases u
    · exact Or.inr ⟨g, List.mem_singleton_self _, hg⟩
    · exact Or.inl (List.mem_singleton_self _)
  | cons p ms ih =>
    intro g u hg h
    obtain ⟨w, R⟩ := p
    simp only [monAll]
    exact monW_covers hT hO _
      (fun g' u' hg' => ih g' u' hg' (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      w R g u hg (h (w, R) (List.mem_cons_self ..))

/-- A search in which every candidate ends refutes the memberships
(`run_search` returns `l_false`). -/
theorem monSearch_refutes {T : Transitions α} (hT : T.Contract (σ := σ)) {m : Mode}
    {O : MonOracle α σ m} (hO : O.Sound T) {ms : List (Memb α σ S C)}
    (h : monSearch O ms = []) (V : Asg σ S C I) : ¬ MonSat V ms := by
  intro hs
  unfold monSearch at h
  split at h
  · cases h
  · rcases monAll_covers hT hO ms [] false (fun _ he => (List.not_mem_nil he).elim) hs with
      hn | ⟨g, hg, -⟩
    · rw [h] at hn
      exact List.not_mem_nil hn
    · rw [h] at hg
      exact List.not_mem_nil hg

end Sound

/-! ## Attempts -/

/-- A reversed attempt (`decide_oriented`, `seq_monadic.cpp:537-571`): each
regex reversed by `rv` (`reverse_regex`, 149-157) and each word reversed,
or `none` when a reversal fails. The fresh reversed variables
(`mk_rev_var`, 159-165) are those of the reversed assignment `Asg.rev`. -/
def revAll (rv : RE α → Option (RE α)) : List (Memb α σ S C) → Option (List (Memb α σ S C))
  | [] => some []
  | (w, R) :: ms =>
    match rv R with
    | none => none
    | some R' => (revAll rv ms).map ((w.reverse, R') :: ·)

/-- The conjuncts of a regex (`split_conjuncts`, `seq_monadic.cpp:581-588`). -/
def splitConj : RE α → List (RE α)
  | .inter r s => splitConj r ++ splitConj s
  | r => [r]

/-- The memberships `ms'` relax `ms`: each of them is a conjunct of the
regex of one of `ms`, on its word (`decide_split`,
`seq_monadic.cpp:675-814`). -/
def Relax (ms ms' : List (Memb α σ S C)) : Prop :=
  ∀ p ∈ ms', ∃ q ∈ ms, p.1 = q.1 ∧ p.2 ∈ splitConj q.2

section Attempt
variable [EBA α σ]

theorem splitConj_sound (r : RE α) : ∀ c ∈ splitConj r, ∀ u : List σ, L r u → L c u := by
  induction r with
  | inter r s ihr ihs =>
    intro c hc u h
    simp only [splitConj, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ihr c hc u (And.left h)
    · exact ihs c hc u (And.right h)
  | _ =>
    intro c hc u h
    obtain rfl := List.mem_singleton.mp hc
    exact h

theorem relax_sat {V : Asg σ S C I} {ms ms' : List (Memb α σ S C)} (hr : Relax ms ms')
    (h : MonSat V ms) : MonSat V ms' := by
  intro p hp
  obtain ⟨q, hq, h1, h2⟩ := hr p hp
  rw [h1]
  exact splitConj_sound q.2 p.2 h2 _ (h q hq)

/-- The reversed assignment satisfies a reversed attempt. -/
theorem revAll_sat {rv : RE α → Option (RE α)} (hr : RevSound (σ := σ) rv)
    {V : Asg σ S C I} :
    ∀ {ms ms' : List (Memb α σ S C)}, revAll rv ms = some ms' → MonSat V ms →
      MonSat V.rev ms' := by
  intro ms
  induction ms with
  | nil =>
    intro ms' h _
    have e : some [] = some ms' := h
    cases e
    intro p hp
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
        · show L R' (evalW V.rev w.reverse)
          rw [evalW_reverse]
          refine (hr R R' hR _).mpr ?_
          rw [List.reverse_reverse]
          exact hs (w, R) (List.mem_cons_self ..)
        · exact ih hm (fun q hq => hs q (List.mem_cons_of_mem _ hq)) q hq

/-- An orientation of the memberships: as given, or reversed. -/
def Oriented (ms ms'' : List (Memb α σ S C)) : Prop :=
  ms'' = ms ∨ ∃ rv : RE α → Option (RE α), RevSound (σ := σ) rv ∧ revAll rv ms = some ms''

/-- An attempt of `decide` (`seq_monadic.cpp:840-869`) on the memberships:
as given or relaxed, in either orientation. -/
def Attempt (ms ms'' : List (Memb α σ S C)) : Prop :=
  ∃ ms', (ms' = ms ∨ Relax ms ms') ∧ Oriented ms' ms''

/-- An assignment that satisfies the memberships gives one that satisfies
the attempt. -/
theorem Attempt.sat {ms ms'' : List (Memb α σ S C)} (h : Attempt ms ms'')
    {V : Asg σ S C I} (hs : MonSat V ms) : ∃ V' : Asg σ S C I, MonSat V' ms'' := by
  obtain ⟨ms', hr, ho⟩ := h
  have hs' : MonSat V ms' := by
    rcases hr with rfl | hr
    · exact hs
    · exact relax_sat hr hs
  rcases ho with rfl | ⟨rv, hrv, he⟩
  · exact ⟨V, hs'⟩
  · exact ⟨V.rev, revAll_sat hrv he hs'⟩

end Attempt

section Refute
variable [EBA α σ] [DecidableEq α] [DecidableEq S]

/-- The memberships are refuted (`check`, `seq_monadic.cpp:1040-1050`):
some attempt on them, with an oracle that meets its contract, ends every
candidate. -/
def Refuted (T : Transitions α) (ms : List (Memb α σ S C)) : Prop :=
  ∃ (m : Mode) (O : MonOracle α σ m) (ms'' : List (Memb α σ S C)),
    O.Sound T ∧ Attempt ms ms'' ∧ monSearch O ms'' = []

/-- A refutation is sound: no assignment satisfies the memberships. -/
theorem refuted_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {ms : List (Memb α σ S C)} (h : Refuted T ms) (V : Asg σ S C I) : ¬ MonSat V ms := by
  intro hs
  obtain ⟨m, O, ms'', hO, ha, he⟩ := h
  obtain ⟨V', hs''⟩ := ha.sat hs
  exact monSearch_refutes hT hO he V' hs''

end Refute

/-! ## Cores -/

section Core
variable {ι : Type}

/-- A run of `minimize_core` (`seq_monadic.cpp:1011-1038`) that keeps
`core`: from the kept items `kept`, each item of `rest` in turn is dropped
when the others still have the property `P`, or kept. -/
inductive CoreRun (P : List ι → Prop) : List ι → List ι → List ι → Prop
  | done (kept : List ι) : CoreRun P kept [] kept
  | drop {kept rest core : List ι} (i : ι) (hp : P (kept ++ rest))
      (h : CoreRun P kept rest core) : CoreRun P kept (i :: rest) core
  | keep {kept rest core : List ι} (i : ι) (h : CoreRun P (kept ++ [i]) rest core) :
      CoreRun P kept (i :: rest) core

/-- The core keeps the property. -/
theorem CoreRun.spec {P : List ι → Prop} {kept rest core : List ι}
    (h : CoreRun P kept rest core) : P (kept ++ rest) → P core := by
  induction h with
  | done _ =>
    intro hp
    rwa [List.append_nil] at hp
  | drop _ hp' _ ih =>
    intro _
    exact ih hp'
  | keep _ _ ih =>
    intro hp
    apply ih
    rwa [List.append_assoc, List.singleton_append]

theorem CoreRun.subset {P : List ι → Prop} {kept rest core : List ι}
    (h : CoreRun P kept rest core) : ∀ x ∈ core, x ∈ kept ++ rest := by
  induction h with
  | done _ =>
    intro x hx
    exact List.mem_append_left _ hx
  | drop _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp (ih x hx) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  | keep _ _ ih =>
    intro x hx
    have h := ih x hx
    rwa [List.append_assoc, List.singleton_append] at h

/-- `minimizeCore` with a sound emptiness test is a run. -/
theorem coreRun_minimizeCore {empty : List ι → Bool} {P : List ι → Prop}
    (hP : ∀ s, empty s = true → P s) :
    ∀ kept rest : List ι, CoreRun P kept rest (minimizeCore empty kept rest) := by
  intro kept rest
  induction rest generalizing kept with
  | nil => exact .done kept
  | cons i rest ih =>
    simp only [minimizeCore]
    split
    · rename_i he
      exact .drop i (hP _ he) (ih kept)
    · exact .keep i (ih (kept ++ [i]))

theorem coreRun_keepAll {P : List ι → Prop} :
    ∀ kept rest : List ι, CoreRun P kept rest (kept ++ rest) := by
  intro kept rest
  induction rest generalizing kept with
  | nil =>
    rw [List.append_nil]
    exact .done kept
  | cons i rest ih =>
    have h := CoreRun.keep (P := P) i (ih (kept ++ [i]))
    rwa [List.append_assoc, List.singleton_append] at h

/-- Without `minimize_core`, the core is every item. -/
theorem coreRun_all {P : List ι → Prop} (l : List ι) : CoreRun P [] l l :=
  coreRun_keepAll [] l

end Core

/-! ## The rule `mem_leaf_split` -/

/-- `Fed der w R p`: the membership `p` is `w ∈ R` after consuming a prefix
of literals of `w` with the step `der` (`normalize_prefix`,
`seq_mem_facet.cpp:1710-1721`). -/
inductive Fed (der : RE α → σ → RE α) : Word σ S C → RE α → Memb α σ S C → Prop
  | refl (w : Word σ S C) (R : RE α) : Fed der w R (w, R)
  | lit {w : Word σ S C} {R : RE α} {p : Memb α σ S C} (a : σ) :
      Fed der w (der R a) p → Fed der (.ch (.lit a) :: w) R p

/-- `normalize_prefix`: consume the whole prefix of literals. -/
def normPrefix (der : RE α → σ → RE α) : Word σ S C → RE α → Memb α σ S C
  | .ch (.lit a) :: w, R => normPrefix der w (der R a)
  | w, R => (w, R)

theorem fed_normPrefix (der : RE α → σ → RE α) :
    ∀ (w : Word σ S C) (R : RE α), Fed der w R (normPrefix der w R)
  | [], _ => .refl _ _
  | .ch (.lit a) :: w, R => .lit a (fed_normPrefix der w (der R a))
  | .ch (.cvar _) :: _, _ => .refl _ _
  | .var _ :: _, _ => .refl _ _

section Fed
variable [EBA α σ]

/-- A fed membership holds when the membership it comes from holds. -/
theorem Fed.sound {der : RE α → σ → RE α} (hd : DerExact der) {V : Asg σ S C I}
    {w : Word σ S C} {R : RE α} {p : Memb α σ S C} (hf : Fed der w R p) :
    L R (evalW V w) → L p.2 (evalW V p.1) := by
  induction hf with
  | refl => exact fun h => h
  | @lit w R p a _ ih => exact fun h => ih ((hd R a (evalW V w)).mpr h)

end Fed

section Leaf
variable [EBA α σ] [DecidableEq α] [DecidableEq S]

/-- The leaf cache (`seq_mem_facet.h:675-723`) answers `l_false` only for
memberships with a refuted sub-list. -/
def LeafCacheSound (T : Transitions α) (cache : List (Memb α σ S C) → Option Bool) : Prop :=
  ∀ key, cache key = some false → ∃ ms, Refuted T ms ∧ ∀ p ∈ ms, p ∈ key

/-- How `ask_core` (`seq_mem_facet.cpp:1692-1826`) refutes the fed
memberships, each with its dependency, and keeps those of `core`: the
engine refutes them and `minimize_core` keeps `core`, or the cache holds a
refutation and `core` is every fed membership. -/
def LeafRefutes (T : Transitions α) (cache : List (Memb α σ S C) → Option Bool)
    (fed core : List (Memb α σ S C × List Λ)) : Prop :=
  (Refuted T (fed.map Prod.fst) ∧ CoreRun (fun s => Refuted T (s.map Prod.fst)) [] fed core) ∨
    ((∃ key, cache key = some false ∧ ∀ p ∈ key, p ∈ fed.map Prod.fst) ∧ core = fed)

/-- The core of a refutation is fed, and no assignment satisfies it. -/
theorem leafRefutes_sound {T : Transitions α} (hT : T.Contract (σ := σ))
    {cache : List (Memb α σ S C) → Option Bool} (hc : LeafCacheSound T cache)
    {fed core : List (Memb α σ S C × List Λ)} (h : LeafRefutes T cache fed core) :
    (∀ p ∈ core, p ∈ fed) ∧ ∀ V : Asg σ S C I, ¬ MonSat V (core.map Prod.fst) := by
  rcases h with ⟨hr, hcr⟩ | ⟨⟨key, hk, hsub⟩, rfl⟩
  · exact ⟨fun p hp => hcr.subset p hp, fun V => refuted_sound hT (hcr.spec hr) V⟩
  · refine ⟨fun p hp => hp, fun V hs => ?_⟩
    obtain ⟨ms, hms, hms'⟩ := hc key hk
    exact refuted_sound hT hms V (hs.mono fun p hp => hsub p (hms' p hp))

/-- The conflict of `mem_leaf_split` (`split`, `seq_mem_facet.cpp:1857-1933`,
and `root_refute`, 1841-1855) refutes the dependencies of the core: each
fed membership comes from a plain membership of the node with its
dependency. -/
theorem WalkInv.leaf_conflict {T : Transitions α} (hT : T.Contract (σ := σ))
    {V : Asg σ S C I} {D : List Λ} {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs)
    {der : RE α → σ → RE α} (hd : DerExact der)
    {cache : List (Memb α σ S C) → Option Bool} (hc : LeafCacheSound T cache)
    {fed core : List (Memb α σ S C × List Λ)}
    (hfed : ∀ p ∈ fed, ∃ (w : Word σ S C) (R : RE α),
      (⟨.mem w (.memb R), p.2⟩ : DFact α σ S C I Λ) ∈ fs ∧ Fed der w R p.1)
    (hr : LeafRefutes T cache fed core) (hD : ∀ p ∈ core, p.2 ⊆ D) : False := by
  obtain ⟨hsub, hns⟩ := leafRefutes_sound (I := I) hT hc hr
  apply hns V
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨w, R, hf, hfd⟩ := hfed p (hsub p hp)
  have hm : (View.memb R : View α .brz).Holds T (evalW V w) := h _ hf (hD p hp)
  exact Fed.sound hd hfd ((View.holds_memb T R _).mp hm)

end Leaf

section Cache
variable [DecidableEq α] [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `cache_insert`: record the answer `b` for the memberships `key`. -/
def cacheInsert (cache : List (Memb α σ S C) → Option Bool) (key : List (Memb α σ S C))
    (b : Option Bool) : List (Memb α σ S C) → Option Bool :=
  fun k => if k = key then b else cache k

variable [EBA α σ]

/-- `ask_core` inserts `l_false` only after it refutes the fed memberships,
whose sorted pairs are the key, so the cache stays sound. -/
theorem leafCacheSound_insert {T : Transitions α} {cache : List (Memb α σ S C) → Option Bool}
    (hc : LeafCacheSound T cache) {key : List (Memb α σ S C)} {b : Option Bool}
    (hb : b = some false → ∃ ms, Refuted T ms ∧ ∀ p ∈ ms, p ∈ key) :
    LeafCacheSound T (cacheInsert cache key b) := by
  intro k hk
  simp only [cacheInsert] at hk
  split at hk
  · rename_i he
    subst he
    exact hb hk
  · exact hc k hk

end Cache

section Decline
variable [EBA α σ] [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- The splits `mem-leaf` and `mem-length-bounds` of `mem_leaf_split`
(`seq_mem_facet.cpp:1857-1933`) keep the walk invariant: the first child
adds facts, the second declines (`iterator::next`, 1828-1839) and is the
node unchanged. -/
theorem WalkInv.decline {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) (d : List Λ)
    (adds : List (Cstr α σ S C I)) :
    ∃ b ∈ [(⟨none, adds⟩ : Branch α σ S C I), ⟨none, []⟩], WalkInv T V D (b.apply d fs) :=
  ⟨⟨none, []⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩

end Decline

/-! ## Examples -/

section Examples

/-- A toy oracle: a step keeps the state, `nullable` holds of `ε` only, the
live frontier of every state is `ε`, and a product is empty iff it has more
than one view. -/
private def M₁ : MonOracle Nat Nat .lant :=
  ⟨fun r _ => r, fun r => some (decide (r = .eps)), fun _ => ([.eps], false),
    fun vs => some (decide (vs.length ≤ 1))⟩

/-- One membership yields its group. -/
example : monSearch (S := Nat) (C := Nat) M₁ [([.var 0], .eps)] = [some [(0, .memb .eps)]] :=
  rfl

/-- Two memberships of `x₀` meet in its group, which the test refutes: the
search refutes the memberships. -/
example : monSearch (S := Nat) (C := Nat) M₁ [([.var 0], .eps), ([.var 0], .pred 1)] = [] :=
  rfl

/-- An undecided test lets the candidate pass, and the run ends undecided. -/
example : monSearch (S := Nat) (C := Nat)
    ({ M₁ with prod := fun _ => none } : MonOracle Nat Nat .lant)
    [([.var 0], .eps), ([.var 0], .pred 1)] = [none] := rfl

/-- On `x₀ · x₁`, `x₀` takes a reach view to each live state, and `x₁` the
membership view of that state. A failed live search adds an undecided
event. -/
example : monSearch (S := Nat) (C := Nat) { M₁ with live := fun _ => ([.eps], true) }
    [([.var 0, .var 1], .eps)] = [some [(1, .memb .eps), (0, .reach .eps .eps)], none] := rfl

/-- A step to `∅` ends the candidate. -/
example : monSearch (S := Nat) (C := Nat) { M₁ with der := fun _ _ => .bot }
    [([.var 0, .ch (.lit 5)], .eps)] = [] := rfl

/-- A character variable gives up. -/
example : monSearch (S := Nat) (C := Nat) M₁ [([.ch (.cvar 0), .var 1], .eps)] = [none] :=
  rfl

/-- `split_conjuncts` flattens intersections. -/
example : splitConj (.inter (.inter (.pred 1) .eps) (.pred (2 : Nat))) =
    [.pred 1, .eps, .pred 2] := rfl

/-- A reversed attempt reverses the words and the regexes. -/
example : revAll (σ := Nat) (S := Nat) (C := Nat) (fun r : RE Nat => some r.reverse)
    [([.var 0, .ch (.lit 1)], .concat (.pred 1) .eps)] =
    some [([.ch (.lit 1), .var 0], .concat .eps (.pred 1))] := rfl

example : revAll (σ := Nat) (S := Nat) (C := Nat) (fun _ : RE Nat => none)
    [([.var 0], .eps)] = none := rfl

/-- `minimize_core` on `[1, 2, 3]`, where a list is refuted iff it holds `2`,
keeps `[2]`. -/
example : CoreRun (fun s : List Nat => 2 ∈ s) [] [1, 2, 3] [2] :=
  .drop 1 (by decide : 2 ∈ [2, 3]) (.keep 2 (.drop 3 (by decide : 2 ∈ [2]) (.done _)))

/-- `normalize_prefix` consumes the prefix of literals. -/
example : normPrefix (S := Nat) (C := Nat) (fun r (_ : Nat) => RE.concat r r)
    [.ch (.lit 1), .var 0] (RE.eps : RE Nat) = ([.var 0], .concat .eps .eps) := rfl

end Examples

end Z3SeqProofs.NSeq
