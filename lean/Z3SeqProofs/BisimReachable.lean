import Z3SeqProofs.LinearForm

/-
Formalizes what it means for a transition term's Linear Form to be
*clean*: every listed `(guard, leaf)` branch has a satisfiable guard.
Z3 obtains a clean list in two stages. `get_cofactors_rec`
(`seq_derive.cpp`) prunes the branches its path state refutes
(`push`/`pop`, interval and atom reasoning over `m_path`/`m_intervals`),
and `PathPruning.lean` models the soundness of that pruning abstractly.
The pruning is incomplete, so the consumers of the cofactors
(`regex_bisim::are_equivalent_core`, `seq_regex::get_derivative_targets`)
evaluate every remaining guard with `predicate_algebra::eval` and drop
the leaves it refutes. The oracle `wit` models that evaluation (at Z3's
character guards it is `RangePred.wit`). It has to be a full decision
(sound and complete) that extracts a witness, because an explicit
distinguishing word has to be built, not just branches discarded safely.
Guards that `eval` cannot decide (`l_undef`) are not modeled here;
`BisimUF.lean` models how `are_equivalent_core` tracks them.

This is the piece `BisimCheck.lean`'s `emptyCheck` (built on the raw,
possibly-unclean `LF`) cannot support: a branch with an unsatisfiable
guard can still list a nullable leaf (e.g. `sder` of `union (pred p)
(pred p)` has a path testing `p` both ways, with guard `p ⊓ ¬p = ⊥` and
leaf `union eps bot`, which is nullable) — that leaf is a phantom,
never actually reached by any concrete character, yet `emptyCheck`
would still explore it. Given a clean LF (every guard satisfiable,
witnessed concretely), no such phantoms exist, and reachability-via-a-
word can be tracked faithfully through the whole exploration.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- The witnessed/clean cofactor leaves of `r`'s symbolic derivative:
`LF (sder r)` filtered down to branches `wit` can actually witness,
paired with that witness character. Finite, like `LF` itself, and
(given `wit` is sound and complete) exactly the "reachable in one
step" leaves: no phantom branches, and nothing satisfiable is lost. -/
def witnessedLeaves (wit : α → Option σ) (r : RE α) : List (σ × RE α) :=
  (LF (sder (σ := σ) r)).filterMap (fun p => (wit p.1).map (fun a => (a, p.2)))

/-- Soundness bridge: every pair `witnessedLeaves` produces really is a
genuine `(witness, derivative-at-that-witness)` pair, given a sound
oracle (`wit c = some a → a` actually satisfies `c`). Proved by
instantiating `LF_correct_general` with the self-referential predicate
"equals this leaf", which pins the leaf down to `r`'s actual derivative
at the witness character. -/
theorem witnessedLeaves_eq_eval (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true)
    (r : RE α) (a : σ) (l : RE α) (h : (a, l) ∈ witnessedLeaves wit r) :
    l = (sder (σ := σ) r).eval a := by
  simp only [witnessedLeaves, List.mem_filterMap] at h
  obtain ⟨p, hp, hmap⟩ := h
  cases hw : wit p.1 with
  | none => rw [hw] at hmap; simp at hmap
  | some a' =>
      rw [hw] at hmap
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨ha, hl⟩ := hmap
      rw [ha] at hw
      have hma : EBA.models p.1 a = true := wit_sound p.1 a hw
      rw [← hl]
      exact (LF_correct_general (sder (σ := σ) r) a (fun x => p.2 = x)).mp ⟨p, hp, hma, rfl⟩

/-- Completeness bridge: every actual derivative `r.eval a` shows up as
*some* leaf of `witnessedLeaves` (paired with *some* witness character,
not necessarily `a` itself — the oracle need not reproduce the same
witness, only *a* valid one), given a complete oracle (`wit c = none →
c` is genuinely unsatisfiable). Nothing reachable is ever pruned away. -/
theorem eval_mem_witnessedLeaves_snd (wit : α → Option σ)
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false)
    (r : RE α) (a : σ) :
    (sder (σ := σ) r).eval a ∈ (witnessedLeaves wit r).map Prod.snd := by
  have h : ∃ p ∈ LF (sder (σ := σ) r), EBA.models p.1 a = true ∧ p.2 = (sder (σ := σ) r).eval a :=
    (LF_correct_general (sder (σ := σ) r) a (fun x => x = (sder (σ := σ) r).eval a)).mpr rfl
  obtain ⟨p, hp, hma, hl⟩ := h
  cases hw : wit p.1 with
  | none => exact absurd (wit_complete p.1 hw a) (by simp [hma])
  | some a' =>
      have hmem : (a', p.2) ∈ witnessedLeaves wit r := by
        simp only [witnessedLeaves, List.mem_filterMap]
        exact ⟨p, hp, by rw [hw]; rfl⟩
      rw [← hl]
      exact List.mem_map_of_mem hmem

/-- `S` is closed under taking derivatives at *every* character — the
semantic closure condition, phrased directly over the (total,
computable) `.eval` function rather than through any branch list. Immune
to the phantom-branch issue `ClosedUnderLF` can have on an unclean `LF`. -/
def ClosedUnderEval (S : List (RE α)) : Prop :=
  ∀ r ∈ S, ∀ a : σ, (sder (σ := σ) r).eval a ∈ S

/-- The eval-based analog of `closed_all_nonnullable_empty`: same
statement and proof shape, but needs no `LF`/satisfiability reasoning
at all, since `ClosedUnderEval` is already phrased over `.eval`
directly. -/
theorem closed_all_nonnullable_empty_eval {S : List (RE α)}
    (hclosed : ClosedUnderEval (σ := σ) S) (hnn : ∀ r ∈ S, null r = false) :
    ∀ (w : List σ) (r : RE α), r ∈ S → ¬ L r w := by
  intro w
  induction w with
  | nil =>
      intro r hr hL
      have hnull := (null_correct r).mpr hL
      rw [hnn r hr] at hnull
      exact absurd hnull (by decide)
  | cons a w ih =>
      intro r hr hL
      have heq : L ((sder (σ := σ) r).eval a) w ↔ L r (a :: w) := by
        rw [sder_correct]; exact derivative_correct r a w
      exact ih _ (hclosed r hr a) (heq.mpr hL)

/-- `r` is reachable from `r0` via some word `u`: `r` denotes exactly
`r0`'s `u`-residual language. The semantic witness needed to turn an
`emptyCheckW`-style nullable hit into an explicit distinguishing word
for the original pair being compared. -/
def ReachableFrom (r0 r : RE α) : Prop := ∃ u : List σ, ∀ v, L r v ↔ L r0 (u ++ v)

theorem reachableFrom_refl (r0 : RE α) : ReachableFrom (σ := σ) r0 r0 :=
  ⟨[], fun v => by simp⟩

/-- Reachability extends across a single witnessed cofactor step: if
`r` is reachable via `u` and `l` is one of `r`'s witnessed leaves (with
witness character `a`), then `l` is reachable via `u ++ [a]`. -/
theorem reachableFrom_step (wit : α → Option σ)
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true)
    {r0 r l : RE α} (hr : ReachableFrom (σ := σ) r0 r) (a : σ)
    (hmem : (a, l) ∈ witnessedLeaves wit r) :
    ReachableFrom (σ := σ) r0 l := by
  obtain ⟨u, hu⟩ := hr
  have hl : l = (sder (σ := σ) r).eval a := witnessedLeaves_eq_eval wit wit_sound r a l hmem
  refine ⟨u ++ [a], fun v => ?_⟩
  have heq : L ((sder (σ := σ) r).eval a) v ↔ L r (a :: v) := by
    rw [sder_correct]; exact derivative_correct r a v
  rw [hl, heq, hu (a :: v)]
  congr 2
  simp [List.append_assoc]

end Z3SeqProofs
