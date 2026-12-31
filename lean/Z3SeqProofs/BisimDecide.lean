import Z3SeqProofs.BisimCheckW
import Z3SeqProofs.SmartXor

/-
Final wrapper: a verified decision procedure for regex equivalence,
built on `emptyCheckW` seeded with `smartXor p q` — mirroring
`regex_bisim::are_equivalent_core`'s overall shape (build `r0 = p xor
q`, bisimulate on `r0`'s cofactor-reachable states, `l_true` iff they
all denote `∅`, `l_false` iff some reachable state is nullable).
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

-- Two propositions of the shape `A ↔ ¬B` / `A ↔ B` are related by
-- straightforward propositional logic; named so the two correctness
-- theorems below read directly in terms of `L p w ↔ L q w`.
theorem iff_of_not_iff_not {A B : Prop} (h : ¬ (A ↔ ¬ B)) : A ↔ B := by
  by_cases ha : A <;> by_cases hb : B <;> simp_all

theorem not_iff_of_iff_not {A B : Prop} (h : A ↔ ¬ B) : ¬ (A ↔ B) := by
  intro hab
  by_cases hb : B <;> simp_all

/-- Verified equivalence check for `RE α`, mirroring
`regex_bisim::are_equivalent_core`: explores cofactors of `p xor q`
(via the clean/witnessed leaves, given a satisfiability oracle `wit`)
up to `fuel` steps. `none` on exhausting `fuel` (mirrors `l_undef`);
`some true`/`some false` are both backed by the correctness theorems
below. -/
def decideEquiv (wit : α → Option σ) [DecidableEq α] (fuel : Nat) (p q : RE α) :
    Option Bool :=
  emptyCheckW wit fuel [] [smartXor p q]

/-- Soundness of the `some true` (equivalent) verdict. Needs only
`wit`'s completeness (nothing reachable is ever pruned away), matching
`emptyCheckW_true`. -/
theorem decideEquiv_true (wit : α → Option σ) [DecidableEq α]
    (wit_complete : ∀ c, wit c = none → ∀ a, EBA.models c a = false)
    (fuel : Nat) (p q : RE α) (h : decideEquiv wit fuel p q = some true) :
    ∀ w : List σ, L p w ↔ L q w := by
  obtain ⟨W, _, hW2, hW3, hW4⟩ :=
    emptyCheckW_true wit wit_complete fuel [] [smartXor p q]
      (fun r hr => absurd hr List.not_mem_nil) (fun r hr => absurd hr List.not_mem_nil) h
  have hmem : smartXor p q ∈ W := hW2 (List.mem_cons_self ..)
  have hempty := closed_all_nonnullable_empty_eval hW3 hW4
  intro w
  have h1 : ¬ L (smartXor p q) w := hempty w (smartXor p q) hmem
  rw [smartXor_correct] at h1
  exact iff_of_not_iff_not h1

/-- Soundness of the `some false` (distinguishable) verdict. Needs only
`wit`'s soundness (every witness it produces is valid), matching
`emptyCheckW_false`. -/
theorem decideEquiv_false (wit : α → Option σ) [DecidableEq α]
    (wit_sound : ∀ c a, wit c = some a → EBA.models c a = true)
    (fuel : Nat) (p q : RE α) (h : decideEquiv wit fuel p q = some false) :
    ∃ w : List σ, ¬ (L p w ↔ L q w) := by
  obtain ⟨u, hu⟩ :=
    emptyCheckW_false wit wit_sound (smartXor p q) fuel [] [smartXor p q]
      (fun r hr => absurd hr List.not_mem_nil)
      (fun r hr => by
        have hr' : r = smartXor p q := by simpa using hr
        subst hr'; exact reachableFrom_refl (smartXor p q))
      h
  rw [smartXor_correct] at hu
  exact ⟨u, not_iff_of_iff_not hu⟩

end Z3SeqProofs
