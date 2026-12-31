import Z3SeqProofs.LinearForm

/-
Soundness of `hoist_ite`/`get_cofactors_rec`'s path-aware pruning
(`push`/`pop`/`eval_path_cond`, `m_path`/`m_intervals` in
`seq_derive.h`/`.cpp`): whenever the accumulated path condition for a
branch is infeasible (no character can ever reach it), that branch's
whole subtree can be skipped — its leaves would never contribute
anything reachable to the result anyway.

`push`/`pop` decide infeasibility via a specific, efficient mechanism
(tracking a conjunction of signed Boolean atoms plus a refined set of
feasible character intervals, `m_path`/`m_intervals`). That decision
procedure itself — matching arbitrary Boolean atoms against known
equalities/disequalities, and intersecting character-range intervals —
is a substantial separate piece of machinery, essentially a small SMT
theory solver in its own right, and is not modeled here. What *is*
modeled is the thing that actually needs proving about it: *given* any
sound infeasibility oracle (one that never misreports a satisfiable
condition as infeasible), pruning subtrees it flags as infeasible
preserves the linear form's ∃-characterization exactly — i.e. the
`push`/`pop` machinery's specific implementation is a performance detail
that this correctness argument is agnostic to.

The pruning is incomplete: it refutes only what its path state can, so
the consumers of `brz_derivative_cofactors` evaluate the remaining guards
themselves. `BisimReachable.lean` models that evaluation as the oracle
`wit`.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- If a path condition `β` is unsatisfiable (models no character at
all), its whole `LFaux β f` subtree contributes nothing reachable, for
any `f` whatsoever — justifying `push` returning `l_false` and the
caller skipping the recursive call into that branch entirely, rather
than merely filtering its (nonexistent) contribution out afterwards. -/
theorem LFaux_prune_infeasible {β : α} (hinfeasible : ∀ a, EBA.models β a = false)
    (f : TTerm α σ) (a : σ) (v : List σ) :
    ¬ ∃ p ∈ LFaux β f, EBA.models p.1 a = true ∧ L p.2 v := by
  rw [LFaux_correct]
  simp [hinfeasible a]

/-- A pruned linear form: like `LFaux`, but skips (omits, rather than
merely computing and later discarding) any subtree whose accumulated
path condition `sat` flags as infeasible — matching
`get_cofactors_rec`'s `push`-driven pruning structurally, for an
arbitrary sound satisfiability oracle `sat` (see the file docstring for
why the specific `push`/`pop` oracle itself is not modeled). -/
def LFauxPruned (sat : α → Bool) (β : α) : TTerm α σ → List (α × RE α)
  | .leaf r    => if sat β then [(β, r)] else []
  | .ite c t e =>
      (if sat (EBA.inf β c) then LFauxPruned sat (EBA.inf β c) t else []) ++
      (if sat (EBA.inf β (EBA.compl c)) then LFauxPruned sat (EBA.inf β (EBA.compl c)) e else [])

/-- `LFauxPruned` denotes the same ∃-characterization as the unpruned
`LFaux`, for any `sat` that is *sound* (never flags a satisfiable
condition as infeasible — it may under-prune, but must never over-prune).
This is the soundness property `push`/`pop`'s specific Boolean-atom and
interval-based implementation is required to satisfy; this theorem
shows that requirement is *sufficient* to justify the whole pruning
scheme, independent of how the oracle itself is implemented. -/
theorem LFauxPruned_correct (sat : α → Bool)
    (sat_sound : ∀ β, sat β = false → ∀ a, EBA.models β a = false)
    (f : TTerm α σ) (β : α) (a : σ) (v : List σ) :
    (∃ p ∈ LFauxPruned sat β f, EBA.models p.1 a = true ∧ L p.2 v) ↔
    (∃ p ∈ LFaux β f, EBA.models p.1 a = true ∧ L p.2 v) := by
  induction f generalizing β with
  | leaf r =>
      by_cases hs : sat β = true
      · simp only [LFauxPruned, LFaux, hs, ite_true]
      · simp only [LFauxPruned, hs]
        constructor
        · rintro ⟨p, hp, _⟩; simp at hp
        · intro h
          exact absurd h (LFaux_prune_infeasible (sat_sound _ (by simpa using hs)) (.leaf r) a v)
  | ite c t e iht ihe =>
      simp only [LFauxPruned, LFaux, exists_mem_append]
      constructor
      · rintro (h | h)
        · by_cases hc : sat (EBA.inf β c) = true
          · simp only [hc, ite_true] at h
            exact Or.inl ((iht (EBA.inf β c)).mp h)
          · simp only [hc] at h
            simp at h
        · by_cases hc' : sat (EBA.inf β (EBA.compl c)) = true
          · simp only [hc', ite_true] at h
            exact Or.inr ((ihe (EBA.inf β (EBA.compl c))).mp h)
          · simp only [hc'] at h
            simp at h
      · rintro (h | h)
        · by_cases hc : sat (EBA.inf β c) = true
          · simp only [hc, ite_true]
            exact Or.inl ((iht (EBA.inf β c)).mpr h)
          · exfalso
            exact LFaux_prune_infeasible (sat_sound _ (by simpa using hc)) t a v h
        · by_cases hc' : sat (EBA.inf β (EBA.compl c)) = true
          · simp only [hc', ite_true]
            exact Or.inr ((ihe (EBA.inf β (EBA.compl c))).mpr h)
          · exfalso
            exact LFaux_prune_infeasible (sat_sound _ (by simpa using hc')) e a v h

/-- Top-level pruned linear form (`β = ⊤` specialization), and its
correctness against the unpruned `LF`/`LF_correct` — the pruned-cofactor
analog of `derivative_cofactors_correct`. -/
def LFPruned (sat : α → Bool) (f : TTerm α σ) : List (α × RE α) := LFauxPruned sat EBA.top f

theorem LFPruned_correct (sat : α → Bool)
    (sat_sound : ∀ β, sat β = false → ∀ a, EBA.models β a = false)
    (f : TTerm α σ) (a : σ) (v : List σ) :
    (∃ p ∈ LFPruned sat f, EBA.models p.1 a = true ∧ L p.2 v) ↔ L (f.eval a) v :=
  (LFauxPruned_correct sat sat_sound f EBA.top a v).trans (LF_correct f a v)

end Z3SeqProofs
