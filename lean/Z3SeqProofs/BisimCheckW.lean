import Z3SeqProofs.BisimReachable

/-
The clean-LF counterpart of `BisimCheck.lean`: the same fuel-indexed
worklist algorithm, but exploring `witnessedLeaves` (a clean/pruned
cofactor list, given a sound+complete satisfiability oracle `wit`)
instead of the raw `LF`. This buys both directions of correctness:

- `emptyCheckW_true`: mirrors `emptyCheck_true` exactly, concluding
  `ClosedUnderEval` instead of `ClosedUnderLF` (via the completeness
  bridge `eval_mem_witnessedLeaves_snd`) — this direction *could* have
  used the raw `LF` just as well (`BisimCheck.lean` already shows that),
  but stating it uniformly over `witnessedLeaves` lets a single
  algorithm support both directions together, which is what `BisimDecide
  .lean`'s final `decideEquiv` wrapper needs.
- `emptyCheckW_false`: genuinely new — needs `wit`'s *soundness* to
  thread a `ReachableFrom r0 _` invariant through the exploration (via
  `reachableFrom_step`), turning a found nullable state directly into
  an explicit word in `r0`'s language.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- `visited` is pending-closed relative to `todo`, via the clean/
witnessed cofactor leaves (the `witnessedLeaves`-based analog of
`Pending`). -/
def PendingW (wit : α → Option σ) (visited todo : List (RE α)) : Prop :=
  ∀ r ∈ visited, ∀ l ∈ (witnessedLeaves wit (σ := σ) r).map Prod.snd, l ∈ visited ∨ l ∈ todo

/-- Same shape as `emptyCheck`, but exploring `witnessedLeaves` instead
of the raw `LF`. -/
def emptyCheckW (wit : α → Option σ) [DecidableEq α] :
    Nat → List (RE α) → List (RE α) → Option Bool
  | 0,     _,       _      => none
  | _ + 1, _,       []     => some true
  | n + 1, visited, r :: rest =>
      if null r then some false
      else
        let visited' := r :: visited
        let leaves := (witnessedLeaves wit (σ := σ) r).map Prod.snd
        let newLeaves := leaves.filter (fun l => !visited'.contains l && !rest.contains l)
        emptyCheckW wit n visited' (rest ++ newLeaves)

/-- The true-case theorem, carried over from `emptyCheck_true` almost
verbatim (`witnessedLeaves` in place of `LF`), but concluding the
*semantic* `ClosedUnderEval` instead of `ClosedUnderLF` — the step that
actually needs `wit`'s completeness, via `eval_mem_witnessedLeaves_snd`. -/
theorem emptyCheckW_true (wit : α → Option σ) [DecidableEq α]
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false) :
    ∀ (n : Nat) (visited todo : List (RE α)),
      PendingW (σ := σ) wit visited todo → (∀ r ∈ visited, null r = false) →
      emptyCheckW wit n visited todo = some true →
      ∃ W : List (RE α), visited ⊆ W ∧ todo ⊆ W ∧
        ClosedUnderEval (σ := σ) W ∧ ∀ r ∈ W, null r = false := by
  intro n
  induction n with
  | zero => intro visited todo _ _ h; simp [emptyCheckW] at h
  | succ n ih =>
      intro visited todo hpending hnn h
      match todo with
      | [] =>
          refine ⟨visited, fun x hx => hx, List.nil_subset _, ?_, hnn⟩
          intro r hr a
          rcases hpending r hr _ (eval_mem_witnessedLeaves_snd wit wit_complete r a) with h' | h'
          · exact h'
          · simp at h'
      | r :: rest =>
          simp only [emptyCheckW] at h
          by_cases hrn : null r = true
          · simp only [hrn, ite_true] at h
            exact absurd h (by decide)
          · simp only [hrn, ite_false, Bool.false_eq_true] at h
            let visited' := r :: visited
            let leaves := (witnessedLeaves wit (σ := σ) r).map Prod.snd
            let newLeaves := leaves.filter (fun l => !visited'.contains l && !rest.contains l)
            have hvisited' : visited' = r :: visited := rfl
            have hleaves : leaves = (witnessedLeaves wit (σ := σ) r).map Prod.snd := rfl
            have hnewLeaves : newLeaves =
                leaves.filter (fun l => !visited'.contains l && !rest.contains l) := rfl
            have hrn' : null r = false := by
              rcases Bool.eq_false_or_eq_true (null r) with h' | h'
              · exact absurd h' hrn
              · exact h'
            have hpending' : PendingW (σ := σ) wit visited' (rest ++ newLeaves) := by
              intro r' hr' l hl
              rw [hvisited', List.mem_cons] at hr'
              rcases hr' with hr' | hr'
              · subst hr'
                by_cases hin : l ∈ newLeaves
                · exact Or.inr (List.mem_append_right rest hin)
                · have hl' : l ∈ visited' ∨ l ∈ rest := by
                    by_cases h1 : l ∈ visited'
                    · exact Or.inl h1
                    by_cases h2 : l ∈ rest
                    · exact Or.inr h2
                    exfalso
                    apply hin
                    simp only [hnewLeaves, List.mem_filter, hleaves]
                    exact ⟨hl, by simp [h1, h2]⟩
                  rcases hl' with hl' | hl'
                  · exact Or.inl hl'
                  · exact Or.inr (List.mem_append_left newLeaves hl')
              · rcases hpending r' hr' l hl with h' | h'
                · exact Or.inl (List.mem_cons_of_mem r h')
                · rw [List.mem_cons] at h'
                  rcases h' with h' | h'
                  · subst h'; exact Or.inl List.mem_cons_self
                  · exact Or.inr (List.mem_append_left newLeaves h')
            have hnn' : ∀ r' ∈ visited', null r' = false := by
              intro r' hr'
              rw [hvisited', List.mem_cons] at hr'
              rcases hr' with hr' | hr'
              · subst hr'; exact hrn'
              · exact hnn r' hr'
            obtain ⟨W, hW1, hW2, hW3, hW4⟩ := ih visited' (rest ++ newLeaves) hpending' hnn' h
            refine ⟨W, ?_, ?_, hW3, hW4⟩
            · exact fun x hx => hW1 (List.mem_cons_of_mem r hx)
            · intro x hx
              rw [List.mem_cons] at hx
              rcases hx with hx | hx
              · subst hx; exact hW1 List.mem_cons_self
              · exact hW2 (List.mem_append_left newLeaves hx)

/-- The false-case theorem: if every state ever in play is reachable
from a common `r0` and `emptyCheckW` reports `some false`, `r0`'s
language is non-empty (witnessed by an explicit word). Needs only
`wit`'s *soundness* (every witness it does produce is valid) — unlike
the true case, it needs no completeness at all, since it only ever
follows branches the algorithm itself actually explores. -/
theorem emptyCheckW_false (wit : α → Option σ) [DecidableEq α]
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true) (r0 : RE α) :
    ∀ (n : Nat) (visited todo : List (RE α)),
      (∀ r ∈ visited, ReachableFrom (σ := σ) r0 r) →
      (∀ r ∈ todo, ReachableFrom (σ := σ) r0 r) →
      emptyCheckW wit n visited todo = some false →
      ∃ u : List σ, L r0 u := by
  intro n
  induction n with
  | zero => intro visited todo _ _ h; simp [emptyCheckW] at h
  | succ n ih =>
      intro visited todo _hvr htodo h
      match todo with
      | [] => simp [emptyCheckW] at h
      | r :: rest =>
          simp only [emptyCheckW] at h
          by_cases hrn : null r = true
          · obtain ⟨u, hu⟩ := htodo r List.mem_cons_self
            refine ⟨u, ?_⟩
            have hL : L r [] := (null_correct r).mp hrn
            have h2 := (hu []).mp hL
            simpa using h2
          · simp only [hrn, ite_false, Bool.false_eq_true] at h
            let visited' := r :: visited
            let leaves := (witnessedLeaves wit (σ := σ) r).map Prod.snd
            let newLeaves := leaves.filter (fun l => !visited'.contains l && !rest.contains l)
            have hr0 : ReachableFrom (σ := σ) r0 r := htodo r List.mem_cons_self
            have hvr' : ∀ r' ∈ visited', ReachableFrom (σ := σ) r0 r' := by
              intro r' hr'
              rw [show visited' = r :: visited from rfl, List.mem_cons] at hr'
              rcases hr' with hr' | hr'
              · subst hr'; exact hr0
              · exact _hvr r' hr'
            have htodo' : ∀ r' ∈ rest ++ newLeaves, ReachableFrom (σ := σ) r0 r' := by
              intro r' hr'
              rcases List.mem_append.mp hr' with hr' | hr'
              · exact htodo r' (List.mem_cons_of_mem r hr')
              · have hr'' : r' ∈ leaves := (List.mem_filter.mp hr').1
                obtain ⟨⟨a, l⟩, hp, hpeq⟩ := List.mem_map.mp hr''
                simp only at hpeq
                subst hpeq
                exact reachableFrom_step wit wit_sound hr0 a hp
            exact ih visited' (rest ++ newLeaves) hvr' htodo' h

end Z3SeqProofs
