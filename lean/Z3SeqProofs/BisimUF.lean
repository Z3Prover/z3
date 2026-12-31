import Z3SeqProofs.BisimDecide
import Z3SeqProofs.UnionFind

/-
The union-find bisimulation of `regex_bisim::are_equivalent_core`
(`src/ast/rewriter/seq_regex_bisim.cpp`), modeled step by step on top of
the functional union-find of `UnionFind.lean`, including its tracking of
guards that it cannot decide:

* `cofs` is `brz_derivative_cofactors`: the guarded leaves `(g, ℓ)` of
  the symbolic derivative of a state.
* `ev` is the guard evaluation of pass 1, `m.is_true(g) ? l_true :
  predicate_algebra::eval(g)`, with `some true`, `some false` and `none`
  for `l_true`, `l_false` and `l_undef`.
* `mergeLeaf` is `merge_leaf`: an xor-leaf `a ⊕ b` contributes the pair
  `(a, b)` and any other leaf `ℓ` the pair `(∅, ℓ)`; if the two sides are
  already similar nothing happens (`return false`), otherwise their
  classes are merged.
* `keptLeaves` is what pass 1 of the main loop keeps: the leaves that
  are not syntactically empty and whose guard `ev` does not refute
  (`cofLive`), and that are neither nullable nor flagged by
  `classical_distinguishing` (`leafDist`). A kept leaf is certain if its
  state is and `ev` proves its guard satisfiable (`guardSure`).
* `pushLeaves` is pass 2: every kept leaf whose pair caused a merge is
  pushed onto the worklist with its flag (`push_work`, LIFO).
* `bisimLoop` is the `while` loop. `fuel` plays the role of
  `m_step_bound`, `unc` of `m_uncertain` and the flags on the worklist
  of `m_certain`; `none` is `l_undef`. A nullable or distinguishing live
  leaf yields `some false` on a certain path. On an uncertain one it is
  neither merged nor explored and only sets `unc`, which rules out
  `some true`. Once `unc` is set, uncertain states are skipped, and the
  loop gives up when no certain state is left (`m_num_certain == 0`,
  which Z3 checks before the step bound; both exits are `l_undef`). Z3
  returns `l_false` at the first certain distinguishing leaf while it
  filters; testing for one before filtering, as here, gives the same
  verdict.
* `bisimEmpty` is everything after `r0` is built. It decides emptiness of
  an arbitrary `r0` (`some true`: `r0` is empty).
* `areEquivalentCore` is `are_equivalent_core`: `p ≡ q` iff `smartXor p q`
  (`mk_re_xor_simplified`) is empty.

Guards can mention free constants, e.g. `select` on an uninterpreted
array in `re.of.pred A`, so `eval` may fail to decide a guard, and a path
can carry a guard that is unsatisfiable without `eval` refuting it (a
phantom leaf). The verdicts hold in every interpretation of the free
constants. An interpretation is an `EBA` instance in which only `models`
varies; the computation never consults `models`, so the same run is
checked against each. Z3's `eval` and `classical_distinguishing` satisfy
`EvSat`, `EvUnsat` and `CdSound` in every interpretation, hence:

* `some true` needs only `CofsComplete` and `EvUnsat`. It is reached only
  if no leaf was dropped as distinguishing, and then every leaf whose
  guard `ev` does not refute is checked and merged, so the explored edges
  over-approximate the transitions of every interpretation into non-empty
  residuals.
* `some false` needs `CofsSound`, `EvSat` and `CdSound`. The deciding
  leaf is reached along a certain path, whose guards are all satisfiable,
  so it denotes a residual of `r0`.

A state is pushed only on its first merge, so a state first reached along
an uncertain path is never re-explored as certain. This loses
completeness, never soundness.

Not modeled: `is_supported` and an undecided `nullability` (`l_undef`),
which cannot arise on the closed `RE` type, where `null` is total. The
pruning and leaf simplifications of `brz_derivative_cofactors` are
modeled not by `z3Cofs` but by `z3CofsS` (`SmartDerivative.lean`).

Unlike `decideEquiv` (`BisimDecide.lean`), which explores every
cofactor-reachable state of `p ⊕ q` with a visited list, a state is
explored here only if its pair caused a merge, so the number of loop
iterations is bounded by the number of successful merges.

The same bound gives completeness relative to a finite closure
(`section Completeness`). Let `C` be a list of states that contains `r0`
and is closed under `cofs` (`CofsClosed`, decidable for a concrete `C`),
and let `ev` decide the guard of every cofactor of a state in `C`
(`EvDecides`; on a guard it cannot decide, the run may give up by
design). Then every path stays certain, and every merge joins two
classes that meet the list `E` of the pair sides of the states in `C`,
so fuel `E.length`, i.e. `2 * C.length` for `E = pairSides C`, suffices
for a verdict (`bisimEmpty_ne_none`), which the soundness theorems make
exact (`areEquivalentCore_eq_true_iff`, `areEquivalentCore_eq_false_iff`).
For Z3's derivative engine it remains to show that such a `C` exists,
i.e. that the cofactor closure of `smartXor p q` under `z3CofsS` is
finite.

Since a non-xor leaf `ℓ` is recorded as the pair `(∅, ℓ)`, the union-find
doubles as an emptiness cache: the class of `∅` is the set of states
assumed empty. Equivalence and emptiness are one procedure. The cofactor
function, the guard evaluation and `classical_distinguishing` are
abstract interfaces (`CofsSound`/`CofsComplete`, `EvSat`/`EvUnsat`,
`CdSound`), so any language-preserving rewriting of the leaves is
admitted. `z3Cofs` instantiates the cofactor function with the linear
form of `sder`, its leaves post-processed by `mk_xor0` (`smartXor0`),
whose `a ⊕ ∅ ↦ a` turns an xor-leaf into a plain leaf, i.e. an
equivalence query into an emptiness query. `z3CofsS`
(`SmartDerivative.lean`) instantiates it with a model of Z3's derivative
engine and of `get_cofactors_rec`.

Merges are speculative: `merge_leaf` merges a pair before anything is
known about it, so `~_U` is not language equivalence while the loop runs.
The invariant `Inv` instead tracks a ghost list `M` of the merged leaves:
`~_U` is contained in the equivalence closure of their pairs (`joined`),
every merged leaf is still on the worklist or has the pairs of all its
live cofactors merged (`pending`), and no merged leaf is nullable
(`nonnull`). Once the worklist is empty, the pairs of `M` form a
bisimulation up to equivalence, so every merged leaf is empty
(`Inv.empty_of_done`), `~_U` implies language equivalence
(`Inv.similar_lang`), and the final union-find state is `ClassSound`
(`Inv.classSound`). A `some false` verdict is justified separately: every
certain worklist state is reachable from `r0`, so a certain nullable or
distinguishing leaf yields a word in `L r0`.
-/
namespace Z3SeqProofs

section Pairs

variable {α : Type}

/-- The pair `merge_leaf` unions: an xor-leaf `a ⊕ b` claims `a ≡ b`, any
other leaf `ℓ` claims `ℓ ≡ ∅`. -/
def pairOf : RE α → RE α × RE α
  | .xor a b => (a, b)
  | l => (.bot, l)

/-- The equivalence closure of the pairs of the leaves in `M`. -/
inductive Joined (M : List (RE α)) : RE α → RE α → Prop
  | pair {r : RE α} : r ∈ M → Joined M (pairOf r).1 (pairOf r).2
  | refl (x : RE α) : Joined M x x
  | symm {x y : RE α} : Joined M x y → Joined M y x
  | trans {x y z : RE α} : Joined M x y → Joined M y z → Joined M x z

theorem Joined.mono {M M' : List (RE α)} (hM : ∀ r ∈ M, r ∈ M') {x y : RE α}
    (h : Joined M x y) : Joined M' x y := by
  induction h with
  | pair hr => exact .pair (hM _ hr)
  | refl x => exact .refl x
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

end Pairs

section Semantics

variable {α σ : Type} [EBA α σ]

private theorem self_iff_false_iff_not (P : Prop) : P ↔ (False ↔ ¬ P) :=
  ⟨fun hp => ⟨fun hf => hf.elim, fun hnp => hnp hp⟩,
   fun h => Classical.byContradiction fun hnp => h.mpr hnp⟩

/-- A leaf accepts `w` exactly when the two sides of its pair disagree
on `w`. -/
theorem pairOf_correct (l : RE α) (w : List σ) :
    L l w ↔ (L (pairOf l).1 w ↔ ¬ L (pairOf l).2 w) := by
  cases l <;> first | exact Iff.rfl | exact self_iff_false_iff_not _

/-- At every character its guard admits, a cofactor denotes the residual
of its state. -/
def CofsSound (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r, ∀ c ∈ cofs r, ∀ a : σ, EBA.models c.1 a = true → ∀ v, L c.2 v ↔ L r (a :: v)

/-- Every non-empty residual of a state is denoted by a cofactor whose
guard admits the character. A cofactor whose leaf is empty may be
omitted, as `get_cofactors_rec` omits syntactically empty leaves. -/
def CofsComplete (cofs : RE α → List (α × RE α)) : Prop :=
  ∀ r (a : σ) (w : List σ), L r (a :: w) →
    ∃ c ∈ cofs r, EBA.models c.1 a = true ∧ ∀ v, L c.2 v ↔ L r (a :: v)

/-- `ev` answers `l_true` only on satisfiable guards. -/
def EvSat (ev : α → Option Bool) : Prop :=
  ∀ g, ev g = some true → ∃ a : σ, EBA.models g a = true

/-- `ev` answers `l_false` only on unsatisfiable guards. -/
def EvUnsat (ev : α → Option Bool) : Prop :=
  ∀ g, ev g = some false → ∀ a : σ, EBA.models g a = false

/-- `classical_distinguishing` only fires on non-empty leaves. -/
def CdSound (cd : RE α → Bool) : Prop :=
  ∀ l, cd l = true → ∃ w : List σ, L l w

/-- If no leaf of `M` accepts `w`, everything `Joined M` relates agrees
on `w`. -/
theorem Joined.lang {M : List (RE α)} {w : List σ} (hM : ∀ r ∈ M, ¬ L r w) {x y : RE α}
    (h : Joined M x y) : L x w ↔ L y w := by
  induction h with
  | @pair r hr => exact iff_of_not_iff_not fun h' => hM r hr ((pairOf_correct r w).mpr h')
  | refl x => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Reachability extends across any residual step. -/
theorem ReachableFrom.residual {r0 r l : RE α} (hr : ReachableFrom (σ := σ) r0 r) {c : σ}
    (hl : ∀ v, L l v ↔ L r (c :: v)) : ReachableFrom (σ := σ) r0 l := by
  obtain ⟨u, hu⟩ := hr
  refine ⟨u ++ [c], fun v => ?_⟩
  have happ : u ++ [c] ++ v = u ++ c :: v := by simp
  rw [hl v, hu (c :: v), happ]

end Semantics

section Algorithm

variable {α : Type}

/-- A cofactor that pass 1 does not discard: its leaf is not
syntactically empty, and `ev` does not refute its guard. -/
def cofLive (ev : α → Option Bool) (c : α × RE α) : Bool :=
  !c.2.isEmpty && !decide (ev c.1 = some false)

/-- `ev` proves the guard satisfiable, so the path stays certain. -/
def guardSure (ev : α → Option Bool) (g : α) : Bool :=
  decide (ev g = some true)

/-- A distinguishing leaf: nullable, or flagged by
`classical_distinguishing`. -/
def leafDist (cd : RE α → Bool) (l : RE α) : Bool :=
  null l || cd l

/-- The leaves pass 1 keeps for pass 2, each certain if its state is
(`rc`) and `ev` proves its guard satisfiable. -/
def keptLeaves (ev : α → Option Bool) (cd : RE α → Bool) (rc : Bool)
    (cs : List (α × RE α)) : List (RE α × Bool) :=
  (cs.filter fun c => cofLive ev c && !leafDist cd c.2).map
    fun c => (c.2, rc && guardSure ev c.1)

variable [DecidableEq α] [TotalOrder α]

/-- `merge_leaf`: `none` if the leaf's pair is already similar (the C++
`return false`), otherwise the state with the pair merged. -/
def mergeLeaf (U : UF (RE α)) (l : RE α) : Option (UF (RE α)) :=
  if Similar U (pairOf l).1 (pairOf l).2 then none
  else some (Merge U (pairOf l).1 (pairOf l).2)

/-- Pass 2 of the main loop: `merge_leaf` each kept leaf in order,
pushing those whose pair caused a merge together with their flag. -/
def pushLeaves : UF (RE α) → List (RE α × Bool) → List (RE α × Bool) →
    UF (RE α) × List (RE α × Bool)
  | U, S, [] => (U, S)
  | U, S, e :: es =>
    match mergeLeaf U e.1 with
    | none => pushLeaves U S es
    | some U' => pushLeaves U' (e :: S) es

/-- The main `while` loop over the worklist of states and their certainty
flags. -/
def bisimLoop (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) (cd : RE α → Bool) :
    Nat → Bool → UF (RE α) → List (RE α × Bool) → Option Bool
  | _, unc, _, [] => if unc then none else some true
  | 0, _, _, _ :: _ => none
  | n + 1, unc, U, (r, rc) :: S =>
    if unc && !(rc || S.any Prod.snd) then none
    else if unc && !rc then bisimLoop cofs ev cd n unc U S
    else if (cofs r).any (fun c => cofLive ev c && rc && guardSure ev c.1 && leafDist cd c.2) then
      some false
    else
      bisimLoop cofs ev cd n (unc || (cofs r).any fun c => cofLive ev c && leafDist cd c.2)
        (pushLeaves U S (keptLeaves ev cd rc (cofs r))).1
        (pushLeaves U S (keptLeaves ev cd rc (cofs r))).2

/-- `are_equivalent_core` after `r0` is built: `some true` means `r0` is
empty, `some false` that it is not. `r0` is reached along the empty
path, which is certain. -/
def bisimEmpty (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) (cd : RE α → Bool)
    (fuel : Nat) (r0 : RE α) : Option Bool :=
  if r0.isEmpty then some true
  else if null r0 then some false
  else if cd r0 then some false
  else match mergeLeaf UF.init r0 with
    | none => some true
    | some U => bisimLoop cofs ev cd fuel false U [(r0, true)]

-- `smartXor` needs the alphabet: `isFullSeq` compares guards with `EBA.top`.
variable {σ : Type} [EBA α σ]

/-- `are_equivalent_core`: `p ≡ q` iff `p ⊕ q` is empty. -/
def areEquivalentCore (cofs : RE α → List (α × RE α)) (ev : α → Option Bool)
    (cd : RE α → Bool) (fuel : Nat) (p q : RE α) : Option Bool :=
  if p = q then some true else bisimEmpty cofs ev cd fuel (smartXor p q)

end Algorithm

section Invariant

variable {α : Type}

/-- The pairs of all live cofactors of `r` are merged: `r` has been
processed. -/
def Settled (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) (U : UF (RE α))
    (r : RE α) : Prop :=
  ∀ c ∈ cofs r, cofLive ev c = true → Similar U (pairOf c.2).1 (pairOf c.2).2

/-- The loop invariant, over the worklist `S` and the ghost list `M` of
every leaf merged so far. The certainty flags play no role in it. -/
structure Inv (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) (U : UF (RE α))
    (S : List (RE α × Bool)) (M : List (RE α)) : Prop where
  wf : UF.WF U
  /-- Every similarity was produced by merges of pairs of `M`. -/
  joined : ∀ x y, Similar U x y → Joined M x y
  /-- Every merged leaf is on the worklist or already processed. -/
  pending : ∀ r ∈ M, (∃ b, (r, b) ∈ S) ∨ Settled cofs ev U r
  /-- Pass 1 has checked every merged leaf. -/
  nonnull : ∀ r ∈ M, null r = false

theorem Inv.init (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) :
    Inv cofs ev (UF.init : UF (RE α)) [] [] :=
  ⟨UF.init_wf,
   fun x y h => by
     have hxy := (Similar.init_iff x y).mp h
     subst hxy
     exact .refl _,
   fun _ h => absurd h List.not_mem_nil,
   fun _ h => absurd h List.not_mem_nil⟩

theorem Inv.stack_mono {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {U : UF (RE α)} {S S' : List (RE α × Bool)} {M : List (RE α)}
    (h : Inv cofs ev U S M) (hS : ∀ z ∈ S, z ∈ S') : Inv cofs ev U S' M :=
  ⟨h.wf, h.joined, fun r hr => (h.pending r hr).imp_left (Exists.imp fun _ hb => hS _ hb),
   h.nonnull⟩

/-- Popping a state once all its pairs are merged. -/
theorem Inv.pop {cofs : RE α → List (α × RE α)} {ev : α → Option Bool} {U : UF (RE α)}
    {r : RE α} {rc : Bool} {S : List (RE α × Bool)} {M : List (RE α)}
    (h : Inv cofs ev U ((r, rc) :: S) M) (hr : Settled cofs ev U r) : Inv cofs ev U S M := by
  refine ⟨h.wf, h.joined, fun z hz => ?_, h.nonnull⟩
  rcases h.pending z hz with ⟨b, hS⟩ | hset
  · rcases List.mem_cons.mp hS with heq | hS
    · cases heq
      exact Or.inr hr
    · exact Or.inl ⟨b, hS⟩
  · exact Or.inr hset

end Invariant

section Preservation

variable {α : Type} [DecidableEq α] [TotalOrder α]

theorem mergeLeaf_eq_none {U : UF (RE α)} {l : RE α} :
    mergeLeaf U l = none ↔ Similar U (pairOf l).1 (pairOf l).2 := by
  unfold mergeLeaf
  by_cases h : Similar U (pairOf l).1 (pairOf l).2
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨nofun, fun h' => (h h').elim⟩

theorem mergeLeaf_eq_some {U U' : UF (RE α)} {l : RE α} (h : mergeLeaf U l = some U') :
    ¬ Similar U (pairOf l).1 (pairOf l).2 ∧ U' = Merge U (pairOf l).1 (pairOf l).2 := by
  unfold mergeLeaf at h
  by_cases hs : Similar U (pairOf l).1 (pairOf l).2
  · rw [ite_eq_left hs] at h
    cases h
  · rw [ite_eq_right hs] at h
    exact ⟨hs, (Option.some.inj h).symm⟩

theorem Settled.merge {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {U : UF (RE α)} {r : RE α} (h : Settled cofs ev U r) (x y : RE α) :
    Settled cofs ev (Merge U x y) r :=
  fun c hc hlive => Merge.preserves_similar U x y _ _ (h c hc hlive)

/-- A successful `merge_leaf` (the `push_work` branch of pass 2). -/
theorem Inv.merge {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {U U' : UF (RE α)} {S : List (RE α × Bool)} {M : List (RE α)} {l : RE α}
    (h : Inv cofs ev U S M) (b : Bool) (hl : null l = false)
    (hm : mergeLeaf U l = some U') : Inv cofs ev U' ((l, b) :: S) (l :: M) := by
  obtain ⟨_, rfl⟩ := mergeLeaf_eq_some hm
  have hsub : ∀ r ∈ M, r ∈ l :: M := fun r hr => List.mem_cons_of_mem l hr
  -- Everything in either merged class is joined to the first side.
  have hto : ∀ t, Similar U t (pairOf l).1 ∨ Similar U t (pairOf l).2 →
      Joined (l :: M) t (pairOf l).1 := by
    intro t ht
    rcases ht with ht | ht
    · exact (h.joined _ _ ht).mono hsub
    · exact .trans ((h.joined _ _ ht).mono hsub) (.symm (.pair List.mem_cons_self))
  refine ⟨Merge.wf h.wf _ _, fun z w hzw => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases (Merge.similar_iff h.wf (pairOf l).1 (pairOf l).2 z w).mp hzw with hzw | ⟨hz, hw⟩
    · exact (h.joined _ _ hzw).mono hsub
    · exact .trans (hto z hz) (.symm (hto w hw))
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl ⟨b, List.mem_cons_self⟩
    · rcases h.pending r hr with ⟨b', hS⟩ | hset
      · exact Or.inl ⟨b', List.mem_cons_of_mem _ hS⟩
      · exact Or.inr (hset.merge _ _)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl
    · exact h.nonnull r hr

theorem pushLeaves_similar_mono (es : List (RE α × Bool)) :
    ∀ {U : UF (RE α)} {S : List (RE α × Bool)} {x y : RE α},
      Similar U x y → Similar (pushLeaves U S es).1 x y := by
  induction es with
  | nil =>
    intro U S x y h
    simp only [pushLeaves]
    exact h
  | cons e es ih =>
    intro U S x y h
    cases hm : mergeLeaf U e.1 with
    | none =>
      simp only [pushLeaves, hm]
      exact ih h
    | some U' =>
      simp only [pushLeaves, hm]
      obtain ⟨_, rfl⟩ := mergeLeaf_eq_some hm
      exact ih (Merge.preserves_similar U _ _ x y h)

theorem pushLeaves_stack (es : List (RE α × Bool)) :
    ∀ {U : UF (RE α)} {S : List (RE α × Bool)} {z : RE α × Bool},
      z ∈ (pushLeaves U S es).2 → z ∈ S ∨ z ∈ es := by
  induction es with
  | nil =>
    intro U S z hz
    simp only [pushLeaves] at hz
    exact Or.inl hz
  | cons e es ih =>
    intro U S z hz
    cases hm : mergeLeaf U e.1 with
    | none =>
      simp only [pushLeaves, hm] at hz
      rcases ih hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem e h)
    | some U' =>
      simp only [pushLeaves, hm] at hz
      rcases ih hz with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem e h)

/-- Pass 2 preserves the invariant, with the popped state `cur` still
counted as pending, and merges the pair of every leaf in `es`. -/
theorem pushLeaves_inv {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    (cur : RE α × Bool) (es : List (RE α × Bool)) :
    ∀ {U : UF (RE α)} {S : List (RE α × Bool)} {M : List (RE α)},
      Inv cofs ev U (cur :: S) M → (∀ e ∈ es, null e.1 = false) →
      ∃ M', (∀ z ∈ M, z ∈ M') ∧
        Inv cofs ev (pushLeaves U S es).1 (cur :: (pushLeaves U S es).2) M' ∧
        ∀ e ∈ es, Similar (pushLeaves U S es).1 (pairOf e.1).1 (pairOf e.1).2 := by
  induction es with
  | nil =>
    intro U S M h _
    refine ⟨M, fun z hz => hz, ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [pushLeaves]
    exact h
  | cons e es ih =>
    intro U S M h hnn
    have hl : null e.1 = false := hnn e List.mem_cons_self
    have hnn' : ∀ e' ∈ es, null e'.1 = false :=
      fun e' he' => hnn e' (List.mem_cons_of_mem e he')
    cases hm : mergeLeaf U e.1 with
    | none =>
      have hsim : Similar U (pairOf e.1).1 (pairOf e.1).2 := mergeLeaf_eq_none.mp hm
      obtain ⟨M', hMM', hI, hset⟩ := ih h hnn'
      refine ⟨M', hMM', ?_, ?_⟩
      · simp only [pushLeaves, hm]
        exact hI
      · intro e' he'
        simp only [pushLeaves, hm]
        rcases List.mem_cons.mp he' with rfl | he'
        · exact pushLeaves_similar_mono es hsim
        · exact hset e' he'
    | some U' =>
      have hI0 : Inv cofs ev U' (e :: cur :: S) (e.1 :: M) := Inv.merge h e.2 hl hm
      have hI1 : Inv cofs ev U' (cur :: e :: S) (e.1 :: M) := hI0.stack_mono fun z hz => by
        simp only [List.mem_cons] at hz ⊢
        rcases hz with hz | hz | hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inl hz
        · exact Or.inr (Or.inr hz)
      have hsim : Similar U' (pairOf e.1).1 (pairOf e.1).2 := by
        obtain ⟨_, rfl⟩ := mergeLeaf_eq_some hm
        exact Merge.similar U _ _
      obtain ⟨M', hMM', hI, hset⟩ := ih hI1 hnn'
      refine ⟨M', fun z hz => hMM' z (List.mem_cons_of_mem e.1 hz), ?_, ?_⟩
      · simp only [pushLeaves, hm]
        exact hI
      · intro e' he'
        simp only [pushLeaves, hm]
        rcases List.mem_cons.mp he' with rfl | he'
        · exact pushLeaves_similar_mono es hsim
        · exact hset e' he'

end Preservation

section Certainty

variable {α σ : Type} [EBA α σ]

/-- A cofactor whose guard `ev` proves satisfiable leads from a state
reachable from `r0` to a state reachable from `r0`. -/
theorem ReachableFrom.cofactor {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    (hsound : CofsSound (σ := σ) cofs) (hsat : EvSat (σ := σ) ev) {r0 r : RE α}
    (hr : ReachableFrom (σ := σ) r0 r) {c : α × RE α} (hc : c ∈ cofs r)
    (hg : guardSure ev c.1 = true) : ReachableFrom (σ := σ) r0 c.2 := by
  obtain ⟨a, ha⟩ := hsat c.1 (of_decide_eq_true hg)
  exact hr.residual (hsound r c hc a ha)

/-- A cofactor whose guard admits a character and whose leaf accepts a
word is live. -/
theorem cofLive_of_lang {ev : α → Option Bool} (hev : EvUnsat (σ := σ) ev)
    {c : α × RE α} {a : σ} (ha : EBA.models c.1 a = true) {w : List σ} (hw : L c.2 w) :
    cofLive ev c = true := by
  unfold cofLive
  cases he : c.2.isEmpty with
  | true =>
    rw [RE.isEmpty_true_iff.mp he] at hw
    exact (hw : False).elim
  | false =>
    cases hf : decide (ev c.1 = some false) with
    | false => rfl
    | true =>
      rw [hev c.1 (of_decide_eq_true hf) a] at ha
      exact absurd ha (by decide)

theorem keptLeaves_nonnull {ev : α → Option Bool} {cd : RE α → Bool} {rc : Bool}
    {cs : List (α × RE α)} : ∀ e ∈ keptLeaves ev cd rc cs, null e.1 = false := by
  intro e he
  simp only [keptLeaves, List.mem_map, List.mem_filter] at he
  obtain ⟨c, ⟨_, hk⟩, rfl⟩ := he
  show null c.2 = false
  cases hn : null c.2
  · rfl
  · simp [leafDist, hn] at hk

theorem mem_keptLeaves {ev : α → Option Bool} {cd : RE α → Bool} {rc : Bool}
    {cs : List (α × RE α)} {c : α × RE α} (hc : c ∈ cs) (hlive : cofLive ev c = true)
    (hd : leafDist cd c.2 = false) : (c.2, rc && guardSure ev c.1) ∈ keptLeaves ev cd rc cs :=
  List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hlive, hd]⟩, rfl⟩

/-- A certain kept leaf comes from a certain state along a guard that `ev`
proves satisfiable. -/
theorem keptLeaves_sure {ev : α → Option Bool} {cd : RE α → Bool} {rc : Bool}
    {cs : List (α × RE α)} {e : RE α × Bool} (he : e ∈ keptLeaves ev cd rc cs)
    (he2 : e.2 = true) : ∃ c ∈ cs, c.2 = e.1 ∧ rc = true ∧ guardSure ev c.1 = true := by
  simp only [keptLeaves, List.mem_map, List.mem_filter] at he
  obtain ⟨c, ⟨hc, _⟩, rfl⟩ := he
  simp only [Bool.and_eq_true] at he2
  exact ⟨c, hc, rfl, he2.1, he2.2⟩

end Certainty

section Termination

variable {α σ : Type} [EBA α σ]

/-- With the worklist empty, the pairs of `M` form a bisimulation up to
equivalence, so every merged leaf -- in particular every state assumed
empty -- is empty. -/
theorem Inv.empty_of_done {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    {U : UF (RE α)} {M : List (RE α)}
    (h : Inv cofs ev U [] M) : ∀ (w : List σ), ∀ r ∈ M, ¬ L r w := by
  intro w
  induction w with
  | nil =>
    intro r hr hL
    have hn := (null_correct r).mpr hL
    rw [h.nonnull r hr] at hn
    exact absurd hn (by decide)
  | cons a w ih =>
    intro r hr hL
    obtain ⟨c, hc, ha, hcr⟩ := hcomplete r a w hL
    have hcw : L c.2 w := (hcr w).mpr hL
    have hset : Settled cofs ev U r :=
      (h.pending r hr).resolve_left fun ⟨_, hb⟩ => List.not_mem_nil hb
    have hj : Joined M (pairOf c.2).1 (pairOf c.2).2 :=
      h.joined _ _ (hset c hc (cofLive_of_lang hev ha hcw))
    exact not_iff_of_iff_not ((pairOf_correct c.2 w).mp hcw) (hj.lang ih)

/-- With the worklist empty, similar states are language-equivalent. -/
theorem Inv.similar_lang {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    {U : UF (RE α)} {M : List (RE α)}
    (h : Inv cofs ev U [] M) {x y : RE α} (hxy : Similar U x y) (w : List σ) :
    L x w ↔ L y w :=
  (h.joined x y hxy).lang (h.empty_of_done hcomplete hev w)

/-- With the worklist empty, the union-find state is `ClassSound`. -/
theorem Inv.classSound [DecidableEq α] {cofs : RE α → List (α × RE α)}
    {ev : α → Option Bool}
    (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    {U : UF (RE α)} {M : List (RE α)}
    (h : Inv cofs ev U [] M) : ClassSound (σ := σ) U :=
  ClassSound.of_similar h.wf fun _ _ hxy w => h.similar_lang hcomplete hev hxy w

end Termination

section Correctness

variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

/-- Once a leaf has been dropped as distinguishing, `some true` is out of
reach. -/
theorem bisimLoop_unc_ne_true (cofs : RE α → List (α × RE α)) (ev : α → Option Bool)
    (cd : RE α → Bool) (n : Nat) :
    ∀ (U : UF (RE α)) (S : List (RE α × Bool)), bisimLoop cofs ev cd n true U S ≠ some true := by
  induction n with
  | zero =>
    intro U S h
    rcases S with _ | ⟨⟨r, rc⟩, S⟩ <;> simp [bisimLoop] at h
  | succ n ih =>
    intro U S h
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · simp [bisimLoop] at h
    · simp only [bisimLoop, Bool.true_and, Bool.true_or] at h
      split at h
      · simp at h
      · split at h
        · exact ih U S h
        · split at h
          · simp at h
          · exact ih _ _ h

theorem bisimLoop_true {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    (n : Nat) :
    ∀ {U : UF (RE α)} {S : List (RE α × Bool)} {M : List (RE α)}, Inv cofs ev U S M →
      bisimLoop cofs ev cd n false U S = some true → ∀ (w : List σ), ∀ r ∈ M, ¬ L r w := by
  induction n with
  | zero =>
    intro U S M h hrun
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · exact h.empty_of_done hcomplete hev
    · simp [bisimLoop] at hrun
  | succ n ih =>
    intro U S M h hrun
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · exact h.empty_of_done hcomplete hev
    · simp only [bisimLoop, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        at hrun
      split at hrun
      · simp at hrun
      · -- No live leaf is distinguishing, since that would rule out `some true`.
        have hnd : (cofs r).any (fun c => cofLive ev c && leafDist cd c.2) = false := by
          cases hd : (cofs r).any (fun c => cofLive ev c && leafDist cd c.2)
          · rfl
          · rw [hd] at hrun
            exact (bisimLoop_unc_ne_true cofs ev cd n _ _ hrun).elim
        rw [hnd] at hrun
        obtain ⟨M', hMM', hI, hsim⟩ :=
          pushLeaves_inv (r, rc) (keptLeaves ev cd rc (cofs r)) h keptLeaves_nonnull
        have hset : Settled cofs ev (pushLeaves U S (keptLeaves ev cd rc (cofs r))).1 r := by
          intro c hc hlive
          have hd : leafDist cd c.2 = false := by
            cases hd : leafDist cd c.2
            · rfl
            · have hany : (cofs r).any (fun c => cofLive ev c && leafDist cd c.2) = true :=
                List.any_eq_true.mpr ⟨c, hc, by simp [hlive, hd]⟩
              rw [hnd] at hany
              exact absurd hany (by decide)
          exact hsim _ (mem_keptLeaves hc hlive hd)
        intro w z hz
        exact ih (hI.pop hset) hrun w z (hMM' z hz)

theorem bisimLoop_false {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hcd : CdSound (σ := σ) cd) (r0 : RE α) (n : Nat) :
    ∀ {unc : Bool} {U : UF (RE α)} {S : List (RE α × Bool)},
      (∀ e ∈ S, e.2 = true → ReachableFrom (σ := σ) r0 e.1) →
      bisimLoop cofs ev cd n unc U S = some false → ∃ u : List σ, L r0 u := by
  induction n with
  | zero =>
    intro unc U S _ hrun
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · cases unc <;> simp [bisimLoop] at hrun
    · simp [bisimLoop] at hrun
  | succ n ih =>
    intro unc U S hreach hrun
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · cases unc <;> simp [bisimLoop] at hrun
    · have htail : ∀ e ∈ S, e.2 = true → ReachableFrom (σ := σ) r0 e.1 :=
        fun e he => hreach e (List.mem_cons_of_mem _ he)
      simp only [bisimLoop] at hrun
      split at hrun
      · simp at hrun
      · split at hrun
        · exact ih htail hrun
        · split at hrun
          · rename_i hany
            obtain ⟨c, hc, hcb⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true] at hcb
            obtain ⟨⟨⟨_, hrc⟩, hg⟩, hdist⟩ := hcb
            have hr : ReachableFrom (σ := σ) r0 r := hreach (r, rc) List.mem_cons_self hrc
            obtain ⟨u, hu⟩ := ReachableFrom.cofactor hsound hsat hr hc hg
            cases hn : null c.2
            · have hcl : cd c.2 = true := by simpa [leafDist, hn] using hdist
              obtain ⟨v, hv⟩ := hcd c.2 hcl
              exact ⟨u ++ v, (hu v).mp hv⟩
            · exact ⟨u ++ [], (hu []).mp ((null_correct c.2).mp hn)⟩
          · refine ih ?_ hrun
            intro e he he2
            rcases pushLeaves_stack (keptLeaves ev cd rc (cofs r)) he with he | he
            · exact htail e he he2
            · obtain ⟨c, hc, hce, hrc, hg⟩ := keptLeaves_sure he he2
              rw [← hce]
              exact ReachableFrom.cofactor hsound hsat (hreach (r, rc) List.mem_cons_self hrc)
                hc hg

/-- `some true` from the emptiness check means `r0` is empty. -/
theorem bisimEmpty_true {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    (fuel : Nat) (r0 : RE α) (h : bisimEmpty cofs ev cd fuel r0 = some true) :
    ∀ w : List σ, ¬ L r0 w := by
  intro w hw
  unfold bisimEmpty at h
  by_cases he : r0.isEmpty = true
  · rw [RE.isEmpty_true_iff] at he
    subst he
    exact hw
  · rw [ite_eq_right he] at h
    by_cases hn : null r0 = true
    · rw [ite_eq_left hn] at h
      simp at h
    · rw [ite_eq_right hn] at h
      by_cases hc : cd r0 = true
      · rw [ite_eq_left hc] at h
        simp at h
      · rw [ite_eq_right hc] at h
        have hnn : null r0 = false := by simpa using hn
        cases hm : mergeLeaf UF.init r0 with
        | none =>
          -- `r0` is `a ⊕ a`.
          have heq : (pairOf r0).1 = (pairOf r0).2 :=
            (Similar.init_iff _ _).mp (mergeLeaf_eq_none.mp hm)
          have hp := (pairOf_correct r0 w).mp hw
          rw [heq] at hp
          exact iff_not_self hp
        | some U =>
          simp only [hm] at h
          exact bisimLoop_true hcomplete hev fuel ((Inv.init cofs ev).merge true hnn hm) h w r0
            List.mem_cons_self hw

/-- `some false` from the emptiness check means `r0` is non-empty. -/
theorem bisimEmpty_false {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hcd : CdSound (σ := σ) cd) (fuel : Nat) (r0 : RE α)
    (h : bisimEmpty cofs ev cd fuel r0 = some false) : ∃ w : List σ, L r0 w := by
  unfold bisimEmpty at h
  by_cases he : r0.isEmpty = true
  · rw [ite_eq_left he] at h
    simp at h
  · rw [ite_eq_right he] at h
    by_cases hn : null r0 = true
    · exact ⟨[], (null_correct r0).mp hn⟩
    · rw [ite_eq_right hn] at h
      by_cases hc : cd r0 = true
      · exact hcd r0 hc
      · rw [ite_eq_right hc] at h
        cases hm : mergeLeaf UF.init r0 with
        | none => simp [hm] at h
        | some U =>
          simp only [hm] at h
          refine bisimLoop_false hsound hsat hcd r0 fuel ?_ h
          intro e hmem _
          rw [List.mem_singleton] at hmem
          subst hmem
          exact reachableFrom_refl _

/-- Soundness of the `l_true` verdict of `are_equivalent_core`. -/
theorem areEquivalentCore_true {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hcomplete : CofsComplete (σ := σ) cofs) (hev : EvUnsat (σ := σ) ev)
    (fuel : Nat) (p q : RE α) (h : areEquivalentCore cofs ev cd fuel p q = some true) :
    ∀ w : List σ, L p w ↔ L q w := by
  intro w
  unfold areEquivalentCore at h
  by_cases hpq : p = q
  · rw [hpq]
  · rw [ite_eq_right hpq] at h
    have h1 := bisimEmpty_true hcomplete hev fuel _ h w
    rw [smartXor_correct] at h1
    exact iff_of_not_iff_not h1

/-- Soundness of the `l_false` verdict of `are_equivalent_core`. -/
theorem areEquivalentCore_false {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hcd : CdSound (σ := σ) cd) (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore cofs ev cd fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) := by
  unfold areEquivalentCore at h
  by_cases hpq : p = q
  · rw [ite_eq_left hpq] at h
    simp at h
  · rw [ite_eq_right hpq] at h
    obtain ⟨w, hw⟩ := bisimEmpty_false hsound hsat hcd fuel _ h
    rw [smartXor_correct] at hw
    exact ⟨w, not_iff_of_iff_not hw⟩

end Correctness

section Completeness

variable {α : Type}

/-- `C` is closed under cofactors: every leaf of a state in `C` is in `C`. -/
def CofsClosed (cofs : RE α → List (α × RE α)) (C : List (RE α)) : Prop :=
  ∀ r ∈ C, ∀ c ∈ cofs r, c.2 ∈ C

instance [DecidableEq α] (cofs : RE α → List (α × RE α)) (C : List (RE α)) :
    Decidable (CofsClosed cofs C) :=
  inferInstanceAs (Decidable (∀ r ∈ C, ∀ c ∈ cofs r, c.2 ∈ C))

/-- `ev` decides the guard of every cofactor of a state in `C`. A guard it leaves undecided
makes its path uncertain, and on an uncertain path the run may give up by design. -/
def EvDecides (cofs : RE α → List (α × RE α)) (ev : α → Option Bool) (C : List (RE α)) :
    Prop :=
  ∀ r ∈ C, ∀ c ∈ cofs r, ev c.1 ≠ none

/-- The two sides of the pair of each leaf in `C`. -/
def pairSides : List (RE α) → List (RE α)
  | [] => []
  | l :: C => (pairOf l).1 :: (pairOf l).2 :: pairSides C

theorem pairSides_length : ∀ C : List (RE α), (pairSides C).length = 2 * C.length
  | [] => rfl
  | _ :: C => by
    simp only [pairSides, List.length_cons, pairSides_length C]
    omega

theorem mem_pairSides {C : List (RE α)} {l : RE α} (hl : l ∈ C) :
    (pairOf l).1 ∈ pairSides C ∧ (pairOf l).2 ∈ pairSides C := by
  induction C with
  | nil => exact absurd hl List.not_mem_nil
  | cons l' C ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hl
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

variable [DecidableEq α] [TotalOrder α]

/-- Pass 2 pushes a leaf only when its pair merges two classes. If the sides of all these
pairs are in `E`, each push therefore adds to `nonLeaders _ E`. -/
theorem pushLeaves_count {E : List (RE α)} (es : List (RE α × Bool)) :
    ∀ (U : UF (RE α)) (S : List (RE α × Bool)),
      (∀ e ∈ es, (pairOf e.1).1 ∈ E ∧ (pairOf e.1).2 ∈ E) →
      (pushLeaves U S es).2.length + nonLeaders U E ≤
        S.length + nonLeaders (pushLeaves U S es).1 E := by
  induction es with
  | nil =>
    intro U S _
    simp only [pushLeaves]
    omega
  | cons e es ih =>
    intro U S hes
    have hes' : ∀ e' ∈ es, (pairOf e'.1).1 ∈ E ∧ (pairOf e'.1).2 ∈ E :=
      fun e' he' => hes e' (List.mem_cons_of_mem e he')
    cases hm : mergeLeaf U e.1 with
    | none =>
      simp only [pushLeaves, hm]
      exact ih U S hes'
    | some U' =>
      simp only [pushLeaves, hm]
      obtain ⟨hn, rfl⟩ := mergeLeaf_eq_some hm
      have hlt := nonLeaders_merge (hes e List.mem_cons_self).1 (hes e List.mem_cons_self).2 hn
      have := ih (Merge U (pairOf e.1).1 (pairOf e.1).2) (e :: S) hes'
      simp only [List.length_cons] at this ⊢
      omega

/-- The fuel bound of the loop. On a worklist of certain states in a cofactor-closed `C`, on
whose guards `ev` is decisive, every path stays certain, so `unc` stays unset and the loop
gives up only when it runs out of fuel. Each iteration pops a state and pushes one state per
merge, of two classes that meet `E`. Every such merge adds to `nonLeaders _ E`, which is at
most `E.length`, so fuel for the worklist plus `E.length - nonLeaders U E` suffices. -/
theorem bisimLoop_ne_none {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} {C E : List (RE α)} (hC : CofsClosed cofs C)
    (hdec : EvDecides cofs ev C) (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E)
    (n : Nat) :
    ∀ (U : UF (RE α)) (S : List (RE α × Bool)), (∀ e ∈ S, e.1 ∈ C ∧ e.2 = true) →
      S.length + E.length ≤ n + nonLeaders U E → bisimLoop cofs ev cd n false U S ≠ none := by
  induction n with
  | zero =>
    intro U S _ hlen
    have := nonLeaders_le U E
    rcases S with _ | ⟨e, S⟩
    · simp [bisimLoop]
    · simp only [List.length_cons] at hlen
      omega
  | succ n ih =>
    intro U S hS hlen
    rcases S with _ | ⟨⟨r, rc⟩, S⟩
    · simp [bisimLoop]
    · obtain ⟨hr, hrc⟩ := hS (r, rc) List.mem_cons_self
      simp only at hr hrc
      subst hrc
      -- `ev` decides the guard of a live cofactor without refuting it, so it proves it.
      have hsure : ∀ c ∈ cofs r, cofLive ev c = true → guardSure ev c.1 = true := by
        intro c hc hlive
        have hne := hdec r hr c hc
        simp only [cofLive, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          at hlive
        cases hev : ev c.1 with
        | none => exact absurd hev hne
        | some b =>
          cases b
          · exact absurd hev hlive.2
          · simp [guardSure, hev]
      simp only [bisimLoop, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true]
      split
      · simp
      · rename_i hnone
        have hnd : (cofs r).any (fun c => cofLive ev c && leafDist cd c.2) = false := by
          cases hd : (cofs r).any (fun c => cofLive ev c && leafDist cd c.2)
          · rfl
          · obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp hd
            simp only [Bool.and_eq_true] at hcd
            exact absurd (List.any_eq_true.mpr ⟨c, hc, by simp [hcd.1, hcd.2, hsure c hc hcd.1]⟩)
              hnone
        rw [hnd]
        have hes : ∀ e ∈ keptLeaves ev cd true (cofs r),
            (pairOf e.1).1 ∈ E ∧ (pairOf e.1).2 ∈ E := by
          intro e he
          simp only [keptLeaves, List.mem_map, List.mem_filter] at he
          obtain ⟨c, ⟨hc, _⟩, rfl⟩ := he
          exact hE c.2 (hC r hr c hc)
        refine ih _ _ ?_ ?_
        · intro e he
          rcases pushLeaves_stack _ he with he | he
          · exact hS e (List.mem_cons_of_mem _ he)
          · simp only [keptLeaves, List.mem_map, List.mem_filter, Bool.and_eq_true] at he
            obtain ⟨c, ⟨hc, hlive, _⟩, rfl⟩ := he
            exact ⟨hC r hr c hc, by simp [hsure c hc hlive]⟩
        · have := pushLeaves_count _ U S hes
          simp only [List.length_cons] at hlen
          omega

/-- Termination of the emptiness check: if `r0` lies in a cofactor-closed list `C`, on whose
guards `ev` is decisive, a run with fuel at least the number of pair sides `E` answers. The
initial merge already joins two classes that meet `E`. With `E = pairSides C`, fuel
`2 * C.length` suffices. -/
theorem bisimEmpty_ne_none {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} {C E : List (RE α)} (hC : CofsClosed cofs C)
    (hdec : EvDecides cofs ev C) (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E)
    {r0 : RE α} (hr0 : r0 ∈ C) {fuel : Nat} (hfuel : E.length ≤ fuel) :
    bisimEmpty cofs ev cd fuel r0 ≠ none := by
  unfold bisimEmpty
  split
  · simp
  split
  · simp
  split
  · simp
  cases hm : mergeLeaf UF.init r0 with
  | none => simp
  | some U =>
    simp only
    obtain ⟨hn, rfl⟩ := mergeLeaf_eq_some hm
    have hlt := nonLeaders_merge (hE r0 hr0).1 (hE r0 hr0).2 hn
    refine bisimLoop_ne_none hC hdec hE fuel _ _ ?_ ?_
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact ⟨hr0, rfl⟩
    · simp only [List.length_singleton]
      omega

variable {σ : Type} [EBA α σ]

/-- Termination of `are_equivalent_core`, for a cofactor-closed `C` containing `p ⊕ q`. -/
theorem areEquivalentCore_ne_none {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} {C E : List (RE α)} (hC : CofsClosed cofs C)
    (hdec : EvDecides cofs ev C) (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E)
    {p q : RE α} (hr0 : smartXor p q ∈ C) {fuel : Nat} (hfuel : E.length ≤ fuel) :
    areEquivalentCore cofs ev cd fuel p q ≠ none := by
  unfold areEquivalentCore
  split
  · simp
  · exact bisimEmpty_ne_none hC hdec hE hr0 hfuel

/-- Completeness of the emptiness check: under the hypotheses of the soundness theorems, a
run that terminates by `bisimEmpty_ne_none` answers `some true` exactly on an empty `r0`. -/
theorem bisimEmpty_eq_true_iff {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs)
    (hcomplete : CofsComplete (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hev : EvUnsat (σ := σ) ev) (hcd : CdSound (σ := σ) cd) {C E : List (RE α)}
    (hC : CofsClosed cofs C) (hdec : EvDecides cofs ev C)
    (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E) {r0 : RE α} (hr0 : r0 ∈ C)
    {fuel : Nat} (hfuel : E.length ≤ fuel) :
    bisimEmpty cofs ev cd fuel r0 = some true ↔ ∀ w : List σ, ¬ L r0 w := by
  refine ⟨bisimEmpty_true hcomplete hev fuel r0, fun hempty => ?_⟩
  cases h : bisimEmpty cofs ev cd fuel r0 with
  | none => exact absurd h (bisimEmpty_ne_none hC hdec hE hr0 hfuel)
  | some b =>
    cases b
    · obtain ⟨w, hw⟩ := bisimEmpty_false hsound hsat hcd fuel r0 h
      exact absurd hw (hempty w)
    · rfl

/-- Completeness of the emptiness check: such a run answers `some false` exactly on a
non-empty `r0`. -/
theorem bisimEmpty_eq_false_iff {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs)
    (hcomplete : CofsComplete (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hev : EvUnsat (σ := σ) ev) (hcd : CdSound (σ := σ) cd) {C E : List (RE α)}
    (hC : CofsClosed cofs C) (hdec : EvDecides cofs ev C)
    (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E) {r0 : RE α} (hr0 : r0 ∈ C)
    {fuel : Nat} (hfuel : E.length ≤ fuel) :
    bisimEmpty cofs ev cd fuel r0 = some false ↔ ∃ w : List σ, L r0 w := by
  refine ⟨bisimEmpty_false hsound hsat hcd fuel r0, fun ⟨w, hw⟩ => ?_⟩
  cases h : bisimEmpty cofs ev cd fuel r0 with
  | none => exact absurd h (bisimEmpty_ne_none hC hdec hE hr0 hfuel)
  | some b =>
    cases b
    · rfl
    · exact absurd hw (bisimEmpty_true hcomplete hev fuel r0 h w)

/-- Completeness of `are_equivalent_core`: a run that terminates by
`areEquivalentCore_ne_none` answers `some true` exactly when `p ≡ q`. -/
theorem areEquivalentCore_eq_true_iff {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs)
    (hcomplete : CofsComplete (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hev : EvUnsat (σ := σ) ev) (hcd : CdSound (σ := σ) cd) {C E : List (RE α)}
    (hC : CofsClosed cofs C) (hdec : EvDecides cofs ev C)
    (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E) {p q : RE α}
    (hr0 : smartXor p q ∈ C) {fuel : Nat} (hfuel : E.length ≤ fuel) :
    areEquivalentCore cofs ev cd fuel p q = some true ↔ ∀ w : List σ, L p w ↔ L q w := by
  refine ⟨areEquivalentCore_true hcomplete hev fuel p q, fun heq => ?_⟩
  cases h : areEquivalentCore cofs ev cd fuel p q with
  | none => exact absurd h (areEquivalentCore_ne_none hC hdec hE hr0 hfuel)
  | some b =>
    cases b
    · obtain ⟨w, hw⟩ := areEquivalentCore_false hsound hsat hcd fuel p q h
      exact absurd (heq w) hw
    · rfl

/-- Completeness of `are_equivalent_core`: such a run answers `some false` exactly when
`p ≢ q`. -/
theorem areEquivalentCore_eq_false_iff {cofs : RE α → List (α × RE α)} {ev : α → Option Bool}
    {cd : RE α → Bool} (hsound : CofsSound (σ := σ) cofs)
    (hcomplete : CofsComplete (σ := σ) cofs) (hsat : EvSat (σ := σ) ev)
    (hev : EvUnsat (σ := σ) ev) (hcd : CdSound (σ := σ) cd) {C E : List (RE α)}
    (hC : CofsClosed cofs C) (hdec : EvDecides cofs ev C)
    (hE : ∀ l ∈ C, (pairOf l).1 ∈ E ∧ (pairOf l).2 ∈ E) {p q : RE α}
    (hr0 : smartXor p q ∈ C) {fuel : Nat} (hfuel : E.length ≤ fuel) :
    areEquivalentCore cofs ev cd fuel p q = some false ↔ ∃ w : List σ, ¬ (L p w ↔ L q w) := by
  refine ⟨areEquivalentCore_false hsound hsat hcd fuel p q, fun ⟨w, hw⟩ => ?_⟩
  cases h : areEquivalentCore cofs ev cd fuel p q with
  | none => exact absurd h (areEquivalentCore_ne_none hC hdec hE hr0 hfuel)
  | some b =>
    cases b
    · rfl
    · exact absurd (areEquivalentCore_true hcomplete hev fuel p q h w) hw

end Completeness

section Instances

variable {α σ : Type}

/-- The guard evaluation of a witness function: `l_true` when `wit`
exhibits a character, `l_false` otherwise. It decides every guard. -/
def evOfWit (wit : α → Option σ) (g : α) : Option Bool :=
  some (wit g).isSome

theorem evOfWit_decides (wit : α → Option σ) (cofs : RE α → List (α × RE α))
    (C : List (RE α)) : EvDecides cofs (evOfWit wit) C :=
  fun _ _ _ _ => Option.some_ne_none _

variable [EBA α σ]

theorem evOfWit_sat (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true) :
    EvSat (σ := σ) (evOfWit wit) := by
  intro g hg
  cases hw : wit g with
  | none => simp [evOfWit, hw] at hg
  | some a => exact ⟨a, wit_sound g a hw⟩

theorem evOfWit_unsat (wit : α → Option σ)
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false) :
    EvUnsat (σ := σ) (evOfWit wit) := by
  intro g hg a
  cases hw : wit g with
  | none => exact wit_complete g hw a
  | some _ => simp [evOfWit, hw] at hg

/-- The cofactors of `r`: the linear form of its symbolic derivative
`sder r`. -/
def lfCofs (r : RE α) : List (α × RE α) := LF (sder (σ := σ) r)

theorem lfCofs_sound : CofsSound (σ := σ) (lfCofs (σ := σ) : RE α → List (α × RE α)) := by
  intro r c hc a ha v
  have heq : c.2 = (sder (σ := σ) r).eval a :=
    (LF_correct_general (sder (σ := σ) r) a (fun x => c.2 = x)).mp ⟨c, hc, ha, rfl⟩
  rw [heq, sder_correct]
  exact derivative_correct r a v

theorem lfCofs_complete :
    CofsComplete (σ := σ) (lfCofs (σ := σ) : RE α → List (α × RE α)) := by
  intro r a _ _
  have h : ∃ c ∈ LF (sder (σ := σ) r), EBA.models c.1 a = true ∧
      c.2 = (sder (σ := σ) r).eval a :=
    (LF_correct_general (sder (σ := σ) r) a (fun x => x = (sder (σ := σ) r).eval a)).mpr rfl
  obtain ⟨c, hc, ha, heq⟩ := h
  refine ⟨c, hc, ha, fun v => ?_⟩
  rw [heq, sder_correct]
  exact derivative_correct r a v

theorem CofsSound.map {cofs : RE α → List (α × RE α)} (hs : CofsSound (σ := σ) cofs)
    (f : RE α → RE α) (hf : ∀ l (w : List σ), L (f l) w ↔ L l w) :
    CofsSound (σ := σ) (fun r => (cofs r).map fun c => (c.1, f c.2)) := by
  intro r c hc a ha v
  simp only [List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact (hf c'.2 v).trans (hs r c' hc' a ha v)

theorem CofsComplete.map {cofs : RE α → List (α × RE α)}
    (hc : CofsComplete (σ := σ) cofs) (f : RE α → RE α)
    (hf : ∀ l (w : List σ), L (f l) w ↔ L l w) :
    CofsComplete (σ := σ) (fun r => (cofs r).map fun c => (c.1, f c.2)) := by
  intro r a w hw
  obtain ⟨c, hcm, ha, hcr⟩ := hc r a w hw
  exact ⟨(c.1, f c.2), List.mem_map.mpr ⟨c, hcm, rfl⟩, ha, fun v => (hf c.2 v).trans (hcr v)⟩

/-- `mk_re_xor0`: the cheap xor simplification applied to derivative
leaves (`mk_xor0`), as opposed to the full `mk_re_xor` (`smartXor`). -/
def smartXor0 [DecidableEq α] (a b : RE α) : RE α :=
  if a = b then .bot
  else if a.isEmpty then b
  else if b.isEmpty then a
  else .xor a b

theorem smartXor0_correct [DecidableEq α] (a b : RE α) (w : List σ) :
    L (smartXor0 a b) w ↔ L (.xor a b) w := by
  unfold smartXor0
  by_cases hab : a = b
  · rw [ite_eq_left hab, hab]
    show False ↔ (L b w ↔ ¬ L b w)
    exact ⟨False.elim, iff_not_self⟩
  · rw [ite_eq_right hab]
    by_cases ha : a.isEmpty = true
    · rw [ite_eq_left ha, RE.isEmpty_true_iff.mp ha]
      show L b w ↔ (False ↔ ¬ L b w)
      exact self_iff_false_iff_not _
    · rw [ite_eq_right ha]
      by_cases hb : b.isEmpty = true
      · rw [ite_eq_left hb, RE.isEmpty_true_iff.mp hb]
        show L a w ↔ (L a w ↔ ¬ False)
        exact ⟨fun h => ⟨fun _ => id, fun _ => h⟩, fun h => h.mpr id⟩
      · rw [ite_eq_right hb]

/-- `mk_xor0` on an xor leaf, the identity on any other leaf. -/
def xorLeaf0 [DecidableEq α] : RE α → RE α
  | .xor a b => smartXor0 a b
  | l => l

theorem xorLeaf0_correct [DecidableEq α] (l : RE α) (w : List σ) :
    L (xorLeaf0 l) w ↔ L l w := by
  cases l <;> first | exact smartXor0_correct _ _ w | exact Iff.rfl

/-- Z3's cofactor function, as far as xor is concerned: the cofactors of
`sder r`, each leaf simplified by `mk_xor0` (`seq::derive::mk_xor_core`).
This is where an xor-leaf `a ⊕ ∅` becomes the plain leaf `a`, whose pair
`(∅, a)` is an emptiness query.

`get_cofactors_rec` already drops the cofactors whose path condition it
refutes on its own (stage-1 pruning) and those whose leaf is
syntactically empty. Neither is modeled here, but both are admitted:
dropping cofactors whose guard is unsatisfiable in every interpretation,
or whose leaf is empty, preserves `CofsSound` and `CofsComplete`.
Evaluating every remaining guard is pass 1 of `bisimLoop` (`cofLive`),
which also skips syntactically empty leaves.

Z3's derivative engine also builds every leaf with its other simplifying
constructors (`mk_union`, `mk_inter`, `mk_complement`, `mk_re_append`),
whereas `sder` uses the raw ones. Those simplifications preserve the
language, so `CofsSound.map`/`CofsComplete.map` admit them, but they are
not modeled here; `z3CofsS` (`SmartDerivative.lean`) models them,
together with the pruning above. They are what keeps the set of
reachable leaves finite: without them, already `0*0 ≡ 00*` has
infinitely many reachable leaves, and `areEquivalentCore` runs out of
fuel on it. -/
def z3Cofs [DecidableEq α] (r : RE α) : List (α × RE α) :=
  (lfCofs (σ := σ) r).map fun c => (c.1, xorLeaf0 c.2)

theorem z3Cofs_sound [DecidableEq α] :
    CofsSound (σ := σ) (z3Cofs (σ := σ) : RE α → List (α × RE α)) :=
  lfCofs_sound.map xorLeaf0 xorLeaf0_correct

theorem z3Cofs_complete [DecidableEq α] :
    CofsComplete (σ := σ) (z3Cofs (σ := σ) : RE α → List (α × RE α)) :=
  lfCofs_complete.map xorLeaf0 xorLeaf0_correct

/-- A `classical_distinguishing` that never fires is trivially sound. -/
theorem cdSound_never : CdSound (σ := σ) (fun _ : RE α => false) :=
  fun _ h => by simp at h

end Instances

section Z3

variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

/-- With Z3's cofactor function and a guard evaluation that refutes only
unsatisfiable guards, `l_true` from `are_equivalent_core` means `p` and
`q` are equivalent. -/
theorem areEquivalentCore_z3_true {ev : α → Option Bool} (hev : EvUnsat (σ := σ) ev)
    {cd : RE α → Bool} (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore (z3Cofs (σ := σ)) ev cd fuel p q = some true) :
    ∀ w : List σ, L p w ↔ L q w :=
  areEquivalentCore_true z3Cofs_complete hev fuel p q h

/-- With Z3's cofactor function, a guard evaluation that proves only
satisfiable guards satisfiable, and a sound `classical_distinguishing`,
`l_false` from `are_equivalent_core` means `p` and `q` differ on some
word. -/
theorem areEquivalentCore_z3_false {ev : α → Option Bool} (hsat : EvSat (σ := σ) ev)
    {cd : RE α → Bool} (hcd : CdSound (σ := σ) cd) (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore (z3Cofs (σ := σ)) ev cd fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) :=
  areEquivalentCore_false z3Cofs_sound hsat hcd fuel p q h

end Z3

end Z3SeqProofs
