/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The equality-chain step (`e`) on the certificates in `chain/`: the `ok_*` ones are accepted
and the `bad_*` ones, each an `ok_*` certificate with its `e` step or one node changed into a
satisfiable problem, are not. Every expectation is a theorem, so a regression fails to compile.
Run as `RouteB.lean` is run (lean/Z3Checker/README.md, "Use").
-/
import Z3Checker.Proof
import Z3Checker.Parse
open Z3Checker

/-- The certificate is accepted: the empty clause, no failed step, no obligation. -/
def accepts (text : String) : Bool :=
  match parse text with
  | .ok c => let r := check c; r.empty && r.failed == 0 && r.obligations.isEmpty
  | .error _ => false

/-- The certificate parses and the empty clause is not derived. -/
def rejects (text : String) : Bool :=
  match parse text with
  | .ok c =>
    let (inf, tab) := infos c.nodes
    let idx := conjunctIndex c inf tab
    let badChain := c.steps.toList.any fun s =>
      match s with
      | .chain _ _ => !(stepOk idx c inf tab #[] s)
      | _ => false
    badChain && !(check c).empty
  | .error _ => false

/-- x = y, y = z and w = z (the other way round) give x = w. -/
theorem three_links : accepts (include_str "chain/ok_three_links.cert") = true := by native_decide

/-- x = y + 1 and y = z - 1 give x = z, through the link y + 1 to z, which no equality node
states: the key of y + 1 = z is the key of the premise y = z - 1. -/
theorem linear_link : accepts (include_str "chain/ok_linear_link.cert") = true := by native_decide

/-- f(a) = b and b = c give f(a) = c, over an uninterpreted sort. -/
theorem sort_terms : accepts (include_str "chain/ok_sort_terms.cert") = true := by native_decide

/-- B = store(A, x, 1) and select(B, x) /= 1: the read-over-write step, a congruence, and the
chain select(B, x) = select(store(A, x, 1), x) = 1 in place of a split into two Farkas sums. -/
theorem store_read : accepts (include_str "chain/ok_store_read.cert") = true := by native_decide

/-- `three_links` without y = z in the step: no path from x to w. -/
theorem gap : rejects (include_str "chain/bad_gap.cert") = true := by native_decide

/-- `three_links` with y = z positive in the step's clause: it is no premise, so no link. -/
theorem link_not_premise : rejects (include_str "chain/bad_link_not_premise.cert") = true := by
  native_decide

/-- x = y and w = z do not give x = z. -/
theorem wrong_end : rejects (include_str "chain/bad_wrong_end.cert") = true := by native_decide

/-- `three_links` with x /= y (distinct) in place of x = y: a disequality is no link. -/
theorem diseq_link : rejects (include_str "chain/bad_diseq_link.cert") = true := by native_decide

/-- x = y + 1 and y = z + 1 do not give x = z. -/
theorem linear_offset : rejects (include_str "chain/bad_linear_offset.cert") = true := by
  native_decide

/-- `store_read` with the step's equality negated: no positive equality to conclude. -/
theorem no_conclusion : rejects (include_str "chain/bad_no_conclusion.cert") = true := by
  native_decide

/-- The assertions of `ok_store_read.cert` are unsatisfiable, by the checker's theorem. -/
theorem store_read_unsat : ∃ c, parse (include_str "chain/ok_store_read.cert") = .ok c ∧
    ¬ ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true := by
  have h := store_read
  unfold accepts at h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
    exact ⟨c, hc, check_unsat c h.1.1 h.2⟩
  · simp at h

#print axioms store_read_unsat
