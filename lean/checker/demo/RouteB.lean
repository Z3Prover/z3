import Z3Checker.Proof
import Z3Checker.Parse
open Z3Checker

/-- `ex.cert` (next to this file) is accepted, with no obligations. -/
theorem accepted : (match parse (include_str "ex.cert") with
    | .ok c => (check c).empty && (check c).obligations.isEmpty
    | .error _ => false) = true := by native_decide

/-- The assertions in `ex.cert` are unsatisfiable. -/
theorem unsat : ∃ c, parse (include_str "ex.cert") = .ok c ∧
    ¬ ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true := by
  have h := accepted
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
    exact ⟨c, hc, check_unsat c h.1 h.2⟩
  · simp at h

#print axioms unsat
