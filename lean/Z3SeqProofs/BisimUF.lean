import Z3SeqProofs.BisimDecide
import Z3SeqProofs.UnionFind

/-
The union-find bisimulation of `regex_bisim::are_equivalent_core`
(`src/ast/rewriter/seq_regex_bisim.cpp`), modeled step by step on top of
the functional union-find of `UnionFind.lean`:

* `mergeLeaf` is `merge_leaf`: an xor-leaf `a ⊕ b` contributes the pair
  `(a, b)` and any other leaf `ℓ` the pair `(∅, ℓ)`; if the two sides are
  already similar nothing happens (`return false`), otherwise their
  classes are merged.
* `pushLeaves` is pass 2 of the main loop: every leaf whose pair caused a
  merge is pushed onto the worklist (`m_stack.push_back`, LIFO).
* `bisimLoop` is the `while` loop: pop a state, answer `some false` if
  one of its leaves is nullable or flagged by `classical_distinguishing`
  (pass 1), otherwise run pass 2. The leaves are those that survive the
  guard evaluation of pass 1 (see `z3Leaves`). `fuel` plays the role of
  `m_step_bound`, and `none` is `l_undef`.
* `bisimEmpty` is everything after `r0` is built. It decides emptiness of
  an arbitrary `r0` (`some true`: `r0` is empty).
* `areEquivalentCore` is `are_equivalent_core`: `p ≡ q` iff `smartXor p q`
  (`mk_re_xor_simplified`) is empty.

The other `l_undef` exits have no counterpart. `is_supported` cannot fail
and `nullability` is always decided on the closed `RE` type, on which
`null` is total. Nor do the exits of certainty tracking arise: Z3 marks a
path uncertain where `predicate_algebra::eval` cannot decide a guard
(`l_undef`), and a nullable or distinguishing leaf on an uncertain path
yields `l_undef` instead of `l_false`. `z3Leaves` decides every guard
with `wit`, so every path is certain.

Unlike `decideEquiv` (`BisimDecide.lean`), which explores every
cofactor-reachable state of `p ⊕ q` with a visited list, a state is
explored here only if its pair caused a merge, so the number of loop
iterations is bounded by the number of successful merges.

Since a non-xor leaf `ℓ` is recorded as the pair `(∅, ℓ)`, the union-find
doubles as an emptiness cache: the class of `∅` is the set of states
assumed empty. Equivalence and emptiness are one procedure. The leaf
function and `classical_distinguishing` are abstract interfaces
(`LeavesSound`/`LeavesComplete`, `CdSound`), so any language-preserving
rewriting of the leaves is admitted. `z3Leaves` instantiates them with the
cofactor leaves whose guard `wit` witnesses, post-processed by `mk_xor0`
(`smartXor0`), whose `a ⊕ ∅ ↦ a` turns an xor-leaf into a plain leaf,
i.e. an equivalence query into an emptiness query. Z3's other leaf
simplifications are not modeled (see `z3Leaves`).

Merges are speculative: `merge_leaf` merges a pair before anything is
known about it, so `~_U` is not language equivalence while the loop runs.
The invariant `Inv` instead tracks a ghost list `M` of the merged leaves:
`~_U` is contained in the equivalence closure of their pairs (`joined`),
every merged leaf is still on the worklist or has all its own pairs
merged (`pending`), and no merged leaf is nullable (`nonnull`). Once the
worklist is empty, the pairs of `M` form a bisimulation up to equivalence,
so every merged leaf is empty (`Inv.empty_of_done`), `~_U` implies
language equivalence (`Inv.similar_lang`), and the final union-find state
is `ClassSound` (`Inv.classSound`). A `some false` verdict is justified
separately: every worklist state is reachable from `r0`, so a nullable or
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

/-- Every leaf denotes a residual of its state. -/
def LeavesSound (leaves : RE α → List (RE α)) : Prop :=
  ∀ r, ∀ l ∈ leaves r, ∃ c : σ, ∀ v, L l v ↔ L r (c :: v)

/-- Every residual of a state is denoted by one of its leaves. -/
def LeavesComplete (leaves : RE α → List (RE α)) : Prop :=
  ∀ r (c : σ), ∃ l ∈ leaves r, ∀ v, L l v ↔ L r (c :: v)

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

variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

/-- `merge_leaf`: `none` if the leaf's pair is already similar (the C++
`return false`), otherwise the state with the pair merged. -/
def mergeLeaf (U : UF (RE α)) (l : RE α) : Option (UF (RE α)) :=
  if Similar U (pairOf l).1 (pairOf l).2 then none
  else some (Merge U (pairOf l).1 (pairOf l).2)

/-- Pass 2 of the main loop: `merge_leaf` each leaf in order, pushing
those whose pair caused a merge. -/
def pushLeaves : UF (RE α) → List (RE α) → List (RE α) → UF (RE α) × List (RE α)
  | U, S, [] => (U, S)
  | U, S, l :: ls =>
    match mergeLeaf U l with
    | none => pushLeaves U S ls
    | some U' => pushLeaves U' (l :: S) ls

/-- The main `while` loop over the worklist. -/
def bisimLoop (leaves : RE α → List (RE α)) (cd : RE α → Bool) :
    Nat → UF (RE α) → List (RE α) → Option Bool
  | _, _, [] => some true
  | 0, _, _ :: _ => none
  | n + 1, U, r :: S =>
    if (leaves r).any (fun l => null l || cd l) then some false
    else bisimLoop leaves cd n (pushLeaves U S (leaves r)).1 (pushLeaves U S (leaves r)).2

/-- `are_equivalent_core` after `r0` is built: `some true` means `r0` is
empty, `some false` that it is not. -/
def bisimEmpty (leaves : RE α → List (RE α)) (cd : RE α → Bool) (fuel : Nat) (r0 : RE α) :
    Option Bool :=
  if r0.isEmpty then some true
  else if null r0 then some false
  else if cd r0 then some false
  else match mergeLeaf UF.init r0 with
    | none => some true
    | some U => bisimLoop leaves cd fuel U [r0]

/-- `are_equivalent_core`: `p ≡ q` iff `p ⊕ q` is empty. -/
def areEquivalentCore (leaves : RE α → List (RE α)) (cd : RE α → Bool) (fuel : Nat)
    (p q : RE α) : Option Bool :=
  if p = q then some true else bisimEmpty leaves cd fuel (smartXor p q)

end Algorithm

section Invariant

variable {α : Type}

/-- All pairs of `r`'s leaves are merged: `r` has been processed. -/
def Settled (leaves : RE α → List (RE α)) (U : UF (RE α)) (r : RE α) : Prop :=
  ∀ l ∈ leaves r, Similar U (pairOf l).1 (pairOf l).2

/-- The loop invariant, over the worklist `S` and the ghost list `M` of
every leaf merged so far. -/
structure Inv (leaves : RE α → List (RE α)) (U : UF (RE α)) (S M : List (RE α)) : Prop where
  wf : UF.WF U
  /-- Every similarity was produced by merges of pairs of `M`. -/
  joined : ∀ x y, Similar U x y → Joined M x y
  /-- Every merged leaf is on the worklist or already processed. -/
  pending : ∀ r ∈ M, r ∈ S ∨ Settled leaves U r
  /-- Pass 1 has checked every merged leaf. -/
  nonnull : ∀ r ∈ M, null r = false

theorem Inv.init (leaves : RE α → List (RE α)) :
    Inv leaves (UF.init : UF (RE α)) [] [] :=
  ⟨UF.init_wf,
   fun x y h => by
     have hxy := (Similar.init_iff x y).mp h
     subst hxy
     exact .refl _,
   fun _ h => absurd h List.not_mem_nil,
   fun _ h => absurd h List.not_mem_nil⟩

theorem Inv.stack_mono {leaves : RE α → List (RE α)} {U : UF (RE α)} {S S' M : List (RE α)}
    (h : Inv leaves U S M) (hS : ∀ z ∈ S, z ∈ S') : Inv leaves U S' M :=
  ⟨h.wf, h.joined, fun r hr => (h.pending r hr).imp_left (hS r), h.nonnull⟩

/-- Popping a state once all its pairs are merged. -/
theorem Inv.pop {leaves : RE α → List (RE α)} {U : UF (RE α)} {r : RE α} {S M : List (RE α)}
    (h : Inv leaves U (r :: S) M) (hr : Settled leaves U r) : Inv leaves U S M := by
  refine ⟨h.wf, h.joined, fun z hz => ?_, h.nonnull⟩
  rcases h.pending z hz with hS | hset
  · rcases List.mem_cons.mp hS with rfl | hS
    · exact Or.inr hr
    · exact Or.inl hS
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

theorem Settled.merge {leaves : RE α → List (RE α)} {U : UF (RE α)} {r : RE α}
    (h : Settled leaves U r) (x y : RE α) : Settled leaves (Merge U x y) r :=
  fun l hl => Merge.preserves_similar U x y _ _ (h l hl)

/-- A successful `merge_leaf` (the `push_back` branch of pass 2). -/
theorem Inv.merge {leaves : RE α → List (RE α)} {U U' : UF (RE α)} {S M : List (RE α)}
    {l : RE α} (h : Inv leaves U S M) (hl : null l = false) (hm : mergeLeaf U l = some U') :
    Inv leaves U' (l :: S) (l :: M) := by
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
    · exact Or.inl List.mem_cons_self
    · rcases h.pending r hr with hS | hset
      · exact Or.inl (List.mem_cons_of_mem _ hS)
      · exact Or.inr (hset.merge _ _)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl
    · exact h.nonnull r hr

theorem pushLeaves_similar_mono (ls : List (RE α)) :
    ∀ {U : UF (RE α)} {S : List (RE α)} {x y : RE α},
      Similar U x y → Similar (pushLeaves U S ls).1 x y := by
  induction ls with
  | nil =>
    intro U S x y h
    simp only [pushLeaves]
    exact h
  | cons l ls ih =>
    intro U S x y h
    cases hm : mergeLeaf U l with
    | none =>
      simp only [pushLeaves, hm]
      exact ih h
    | some U' =>
      simp only [pushLeaves, hm]
      obtain ⟨_, rfl⟩ := mergeLeaf_eq_some hm
      exact ih (Merge.preserves_similar U _ _ x y h)

theorem pushLeaves_stack (ls : List (RE α)) :
    ∀ {U : UF (RE α)} {S : List (RE α)} {z : RE α},
      z ∈ (pushLeaves U S ls).2 → z ∈ S ∨ z ∈ ls := by
  induction ls with
  | nil =>
    intro U S z hz
    simp only [pushLeaves] at hz
    exact Or.inl hz
  | cons l ls ih =>
    intro U S z hz
    cases hm : mergeLeaf U l with
    | none =>
      simp only [pushLeaves, hm] at hz
      rcases ih hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem l h)
    | some U' =>
      simp only [pushLeaves, hm] at hz
      rcases ih hz with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem l h)

/-- Pass 2 preserves the invariant, with the popped state `r` still
counted as pending, and merges the pair of every leaf in `ls`. -/
theorem pushLeaves_inv {leaves : RE α → List (RE α)} (r : RE α) (ls : List (RE α)) :
    ∀ {U : UF (RE α)} {S M : List (RE α)}, Inv leaves U (r :: S) M →
      (∀ l ∈ ls, null l = false) →
      ∃ M', (∀ z ∈ M, z ∈ M') ∧
        Inv leaves (pushLeaves U S ls).1 (r :: (pushLeaves U S ls).2) M' ∧
        ∀ l ∈ ls, Similar (pushLeaves U S ls).1 (pairOf l).1 (pairOf l).2 := by
  induction ls with
  | nil =>
    intro U S M h _
    refine ⟨M, fun z hz => hz, ?_, fun l hl => absurd hl List.not_mem_nil⟩
    simp only [pushLeaves]
    exact h
  | cons l ls ih =>
    intro U S M h hnn
    have hl : null l = false := hnn l List.mem_cons_self
    have hnn' : ∀ l' ∈ ls, null l' = false := fun l' hl' => hnn l' (List.mem_cons_of_mem l hl')
    cases hm : mergeLeaf U l with
    | none =>
      have hsim : Similar U (pairOf l).1 (pairOf l).2 := mergeLeaf_eq_none.mp hm
      obtain ⟨M', hMM', hI, hset⟩ := ih h hnn'
      refine ⟨M', hMM', ?_, ?_⟩
      · simp only [pushLeaves, hm]
        exact hI
      · intro l' hl'
        simp only [pushLeaves, hm]
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact pushLeaves_similar_mono ls hsim
        · exact hset l' hl'
    | some U' =>
      have hI0 : Inv leaves U' (l :: r :: S) (l :: M) := Inv.merge h hl hm
      have hI1 : Inv leaves U' (r :: l :: S) (l :: M) := hI0.stack_mono fun z hz => by
        simp only [List.mem_cons] at hz ⊢
        rcases hz with hz | hz | hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inl hz
        · exact Or.inr (Or.inr hz)
      have hsim : Similar U' (pairOf l).1 (pairOf l).2 := by
        obtain ⟨_, rfl⟩ := mergeLeaf_eq_some hm
        exact Merge.similar U _ _
      obtain ⟨M', hMM', hI, hset⟩ := ih hI1 hnn'
      refine ⟨M', fun z hz => hMM' z (List.mem_cons_of_mem l hz), ?_, ?_⟩
      · simp only [pushLeaves, hm]
        exact hI
      · intro l' hl'
        simp only [pushLeaves, hm]
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact pushLeaves_similar_mono ls hsim
        · exact hset l' hl'

end Preservation

section Termination

variable {α σ : Type} [EBA α σ]

/-- With the worklist empty, the pairs of `M` form a bisimulation up to
equivalence, so every merged leaf -- in particular every state assumed
empty -- is empty. -/
theorem Inv.empty_of_done {leaves : RE α → List (RE α)}
    (hcomplete : LeavesComplete (σ := σ) leaves) {U : UF (RE α)} {M : List (RE α)}
    (h : Inv leaves U [] M) : ∀ (w : List σ), ∀ r ∈ M, ¬ L r w := by
  intro w
  induction w with
  | nil =>
    intro r hr hL
    have hn := (null_correct r).mpr hL
    rw [h.nonnull r hr] at hn
    exact absurd hn (by decide)
  | cons c w ih =>
    intro r hr hL
    obtain ⟨l, hl, hlr⟩ := hcomplete r c
    have hset : Settled leaves U r := (h.pending r hr).resolve_left List.not_mem_nil
    have hj : Joined M (pairOf l).1 (pairOf l).2 := h.joined _ _ (hset l hl)
    exact not_iff_of_iff_not ((pairOf_correct l w).mp ((hlr w).mpr hL)) (hj.lang ih)

/-- With the worklist empty, similar states are language-equivalent. -/
theorem Inv.similar_lang {leaves : RE α → List (RE α)}
    (hcomplete : LeavesComplete (σ := σ) leaves) {U : UF (RE α)} {M : List (RE α)}
    (h : Inv leaves U [] M) {x y : RE α} (hxy : Similar U x y) (w : List σ) :
    L x w ↔ L y w :=
  (h.joined x y hxy).lang (h.empty_of_done hcomplete w)

/-- With the worklist empty, the union-find state is `ClassSound`. -/
theorem Inv.classSound [DecidableEq α] {leaves : RE α → List (RE α)}
    (hcomplete : LeavesComplete (σ := σ) leaves) {U : UF (RE α)} {M : List (RE α)}
    (h : Inv leaves U [] M) : ClassSound (σ := σ) U :=
  ClassSound.of_similar h.wf fun _ _ hxy w => h.similar_lang hcomplete hxy w

end Termination

section Correctness

variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

theorem bisimLoop_true {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hcomplete : LeavesComplete (σ := σ) leaves) (n : Nat) :
    ∀ {U : UF (RE α)} {S M : List (RE α)}, Inv leaves U S M →
      bisimLoop leaves cd n U S = some true → ∀ (w : List σ), ∀ r ∈ M, ¬ L r w := by
  induction n with
  | zero =>
    intro U S M h hrun
    cases S with
    | nil => exact h.empty_of_done hcomplete
    | cons r S => simp [bisimLoop] at hrun
  | succ n ih =>
    intro U S M h hrun
    cases S with
    | nil => exact h.empty_of_done hcomplete
    | cons r S =>
      simp only [bisimLoop] at hrun
      by_cases hany : (leaves r).any (fun l => null l || cd l) = true
      · rw [ite_eq_left hany] at hrun
        simp at hrun
      · rw [ite_eq_right hany] at hrun
        have hnn : ∀ l ∈ leaves r, null l = false := by
          intro l hl
          cases hn : null l
          · rfl
          · exact (hany (List.any_eq_true.mpr ⟨l, hl, by simp [hn]⟩)).elim
        obtain ⟨M', hMM', hI, hset⟩ := pushLeaves_inv r (leaves r) h hnn
        intro w z hz
        exact ih (hI.pop hset) hrun w z (hMM' z hz)

theorem bisimLoop_false {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hsound : LeavesSound (σ := σ) leaves) (hcd : CdSound (σ := σ) cd) (r0 : RE α) (n : Nat) :
    ∀ {U : UF (RE α)} {S : List (RE α)}, (∀ r ∈ S, ReachableFrom (σ := σ) r0 r) →
      bisimLoop leaves cd n U S = some false → ∃ u : List σ, L r0 u := by
  induction n with
  | zero =>
    intro U S _ hrun
    cases S with
    | nil => simp [bisimLoop] at hrun
    | cons r S => simp [bisimLoop] at hrun
  | succ n ih =>
    intro U S hreach hrun
    cases S with
    | nil => simp [bisimLoop] at hrun
    | cons r S =>
      simp only [bisimLoop] at hrun
      by_cases hany : (leaves r).any (fun l => null l || cd l) = true
      · obtain ⟨l, hl, hlb⟩ := List.any_eq_true.mp hany
        obtain ⟨c, hc⟩ := hsound r l hl
        obtain ⟨u, hu⟩ := (hreach r List.mem_cons_self).residual hc
        cases hn : null l
        · have hcl : cd l = true := by simpa [hn] using hlb
          obtain ⟨v, hv⟩ := hcd l hcl
          exact ⟨u ++ v, (hu v).mp hv⟩
        · exact ⟨u ++ [], (hu []).mp ((null_correct l).mp hn)⟩
      · rw [ite_eq_right hany] at hrun
        refine ih ?_ hrun
        intro z hz
        rcases pushLeaves_stack (leaves r) hz with hz | hz
        · exact hreach z (List.mem_cons_of_mem r hz)
        · obtain ⟨c, hc⟩ := hsound r z hz
          exact (hreach r List.mem_cons_self).residual hc

/-- `some true` from the emptiness check means `r0` is empty. -/
theorem bisimEmpty_true {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hcomplete : LeavesComplete (σ := σ) leaves) (fuel : Nat) (r0 : RE α)
    (h : bisimEmpty leaves cd fuel r0 = some true) : ∀ w : List σ, ¬ L r0 w := by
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
          exact bisimLoop_true hcomplete fuel (Inv.merge (Inv.init leaves) hnn hm) h w r0
            List.mem_cons_self hw

/-- `some false` from the emptiness check means `r0` is non-empty. -/
theorem bisimEmpty_false {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hsound : LeavesSound (σ := σ) leaves) (hcd : CdSound (σ := σ) cd) (fuel : Nat)
    (r0 : RE α) (h : bisimEmpty leaves cd fuel r0 = some false) : ∃ w : List σ, L r0 w := by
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
          refine bisimLoop_false hsound hcd r0 fuel ?_ h
          intro r hr
          rw [List.mem_singleton] at hr
          subst hr
          exact reachableFrom_refl _

/-- Soundness of the `l_true` verdict of `are_equivalent_core`. -/
theorem areEquivalentCore_true {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hcomplete : LeavesComplete (σ := σ) leaves) (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore leaves cd fuel p q = some true) : ∀ w : List σ, L p w ↔ L q w := by
  intro w
  unfold areEquivalentCore at h
  by_cases hpq : p = q
  · rw [hpq]
  · rw [ite_eq_right hpq] at h
    have h1 := bisimEmpty_true hcomplete fuel _ h w
    rw [smartXor_correct] at h1
    exact iff_of_not_iff_not h1

/-- Soundness of the `l_false` verdict of `are_equivalent_core`. -/
theorem areEquivalentCore_false {leaves : RE α → List (RE α)} {cd : RE α → Bool}
    (hsound : LeavesSound (σ := σ) leaves) (hcd : CdSound (σ := σ) cd) (fuel : Nat)
    (p q : RE α) (h : areEquivalentCore leaves cd fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) := by
  unfold areEquivalentCore at h
  by_cases hpq : p = q
  · rw [ite_eq_left hpq] at h
    simp at h
  · rw [ite_eq_right hpq] at h
    obtain ⟨w, hw⟩ := bisimEmpty_false hsound hcd fuel _ h
    rw [smartXor_correct] at hw
    exact ⟨w, not_iff_of_iff_not hw⟩

end Correctness

section Instances

variable {α σ : Type} [EBA α σ]

/-- The cofactor leaves of the symbolic derivative `sder r` whose guard
`wit` witnesses, without their guards: the leaves of
`brz_derivative_cofactors` that pass 1 of `are_equivalent_core` keeps
after evaluating their guards, up to the simplifications noted at
`z3Leaves`. -/
def witnessedLeafList (wit : α → Option σ) (r : RE α) : List (RE α) :=
  (witnessedLeaves wit r).map Prod.snd

theorem witnessedLeafList_sound (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true) :
    LeavesSound (σ := σ) (witnessedLeafList wit) := by
  intro r l hl
  simp only [witnessedLeafList, List.mem_map] at hl
  obtain ⟨⟨a, l'⟩, hmem, hl'⟩ := hl
  have hll : l' = l := hl'
  refine ⟨a, fun v => ?_⟩
  rw [← hll, witnessedLeaves_eq_eval wit wit_sound r a l' hmem, sder_correct]
  exact derivative_correct r a v

theorem witnessedLeafList_complete (wit : α → Option σ)
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false) :
    LeavesComplete (σ := σ) (witnessedLeafList wit) := by
  intro r c
  refine ⟨(sder (σ := σ) r).eval c, eval_mem_witnessedLeaves_snd wit wit_complete r c,
    fun v => ?_⟩
  rw [sder_correct]
  exact derivative_correct r c v

theorem LeavesSound.map {leaves : RE α → List (RE α)} (hs : LeavesSound (σ := σ) leaves)
    (f : RE α → RE α) (hf : ∀ l (w : List σ), L (f l) w ↔ L l w) :
    LeavesSound (σ := σ) (fun r => (leaves r).map f) := by
  intro r l hl
  simp only [List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  obtain ⟨c, hc⟩ := hs r l' hl'
  exact ⟨c, fun v => (hf l' v).trans (hc v)⟩

theorem LeavesComplete.map {leaves : RE α → List (RE α)}
    (hc : LeavesComplete (σ := σ) leaves) (f : RE α → RE α)
    (hf : ∀ l (w : List σ), L (f l) w ↔ L l w) :
    LeavesComplete (σ := σ) (fun r => (leaves r).map f) := by
  intro r c
  obtain ⟨l, hl, hlr⟩ := hc r c
  exact ⟨f l, List.mem_map_of_mem hl, fun v => (hf l v).trans (hlr v)⟩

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

/-- Z3's leaf function, as far as guards and xor are concerned: the
cofactor leaves whose guard `wit` witnesses, each simplified by `mk_xor0`
(`seq::derive::mk_xor_core`). This is where an xor-leaf `a ⊕ ∅` becomes
the plain leaf `a`, whose pair `(∅, a)` is an emptiness query.

Z3 drops a leaf when `get_cofactors_rec` prunes its path or, in pass 1 of
`are_equivalent_core`, `predicate_algebra::eval` refutes its guard. If
`eval` decides every guard, Z3 thus keeps exactly the leaves with a
satisfiable guard, which are the leaves kept here when `wit` is sound and
complete. A guard that `eval` cannot decide (`l_undef`) puts its leaf on
an uncertain path, where a nullable or distinguishing leaf yields
`l_undef` instead of `l_false`; that is not modeled (see "Uncertain
guards" in `RangePredicate.lean`). Z3 also skips syntactically empty
leaves before evaluating their guards. Keeping them changes nothing: `∅`
is not nullable, a sound `classical_distinguishing` does not flag it, and
its pair `(∅, ∅)` never causes a merge.

Z3's derivative engine also builds every leaf with its other simplifying
constructors (`mk_union`, `mk_inter`, `mk_complement`, `mk_re_append`),
whereas `sder` uses the raw ones. Those simplifications preserve the
language, so `LeavesSound.map`/`LeavesComplete.map` admit them, but they
are not modeled here. They are what keeps the set of reachable leaves
finite: without them, already `0*0 ≡ 00*` has infinitely many reachable
leaves, and `areEquivalentCore` runs out of fuel on it. -/
def z3Leaves [DecidableEq α] (wit : α → Option σ) (r : RE α) : List (RE α) :=
  (witnessedLeafList wit r).map xorLeaf0

theorem z3Leaves_sound [DecidableEq α] (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true) :
    LeavesSound (σ := σ) (z3Leaves wit) :=
  (witnessedLeafList_sound wit wit_sound).map xorLeaf0 xorLeaf0_correct

theorem z3Leaves_complete [DecidableEq α] (wit : α → Option σ)
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false) :
    LeavesComplete (σ := σ) (z3Leaves wit) :=
  (witnessedLeafList_complete wit wit_complete).map xorLeaf0 xorLeaf0_correct

/-- A `classical_distinguishing` that never fires is trivially sound. -/
theorem cdSound_never : CdSound (σ := σ) (fun _ : RE α => false) :=
  fun _ h => by simp at h

end Instances

section Z3

variable {α σ : Type} [EBA α σ] [DecidableEq α] [TotalOrder α]

/-- With Z3's leaf function, `l_true` from `are_equivalent_core` means
`p` and `q` are equivalent. -/
theorem areEquivalentCore_z3_true (wit : α → Option σ)
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false)
    {cd : RE α → Bool} (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore (z3Leaves wit) cd fuel p q = some true) :
    ∀ w : List σ, L p w ↔ L q w :=
  areEquivalentCore_true (z3Leaves_complete wit wit_complete) fuel p q h

/-- With Z3's leaf function and a sound `classical_distinguishing`,
`l_false` from `are_equivalent_core` means `p` and `q` differ on some
word. -/
theorem areEquivalentCore_z3_false (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true)
    {cd : RE α → Bool} (hcd : CdSound (σ := σ) cd) (fuel : Nat) (p q : RE α)
    (h : areEquivalentCore (z3Leaves wit) cd fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) :=
  areEquivalentCore_false (z3Leaves_sound wit wit_sound) hcd fuel p q h

end Z3

end Z3SeqProofs
