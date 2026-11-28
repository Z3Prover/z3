import Z3SeqProofs.LinearForm

/-
N-ary union flattening: models the list-processing core of
`seq_derive.cpp`'s `mk_union_core`/`add_union_elem` — the derivative
engine's richer, n-ary version of Tier 1's binary `smartUnion`
(`SmartUnion.lean`), which flattens nested unions into a single set
before re-simplifying, rather than only ever looking at its two direct
operands.

Out of scope, and why: `add_union_elem`'s *semantic subsumption* check
(`is_subset(e, s)`, dropping `e` whenever `L(e) ⊆ L(s)`) needs a sound
decision procedure for regex-language containment that nothing in this
development defines (`is_subset` itself is a substantial separate
piece of `seq_rewriter`/`seq_derive`, well beyond a single smart
constructor); the *same-condition ITE merge*
(`ite(c,t1,e1) ∪ ite(c,t2,e2) → ite(c, t1∪t2, e1∪e2)`) has no `RE`
analog (no `ite` node); and *prefix factoring* is explicitly **not**
done even by the real `add_union_elem` (see its own comment), so there
is nothing to model there either.

What *is* modeled is the part that is both expressible and new here
compared to Tier 1: flattening arbitrarily-nested unions into a list
(`flattenUnion`) and removing exact duplicates from such a list
(`dedupUnion`, the one piece of `add_union_elem`'s reduction that *is*
fully decidable without `is_subset` — its `s == e` early-return). The
identity/idempotence/absorption cases `mk_union_core` also checks
before ever reaching this flattening loop are already covered by
`smartUnion`.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- Rebuilds a single regex from a list of disjuncts, mirroring
`mk_union_core`'s final left fold over `set`. -/
def unionList : List (RE α) → RE α
  | []      => .bot
  | r :: rs => .union r (unionList rs)

theorem unionList_correct (rs : List (RE α)) (w : List σ) :
    L (unionList rs) w ↔ ∃ r ∈ rs, L r w := by
  induction rs with
  | nil => simp [unionList, L]
  | cons r rs ih => simp [unionList, L, ih]

/-- Flattens arbitrarily-nested unions into a list of (non-union)
disjuncts, mirroring `mk_union_core`'s `todo`-worklist loop (minus the
`is_empty`/`is_full_seq` short-circuits, which are already handled by
`smartUnion` before this would ever run). -/
def flattenUnion : RE α → List (RE α)
  | .union p s => flattenUnion p ++ flattenUnion s
  | r          => [r]

theorem flattenUnion_correct (r : RE α) (w : List σ) :
    (∃ r' ∈ flattenUnion r, L r' w) ↔ L r w := by
  induction r with
  | union p s ihp ihs =>
      simp only [flattenUnion]
      rw [exists_mem_append]
      simp only [L, ihp, ihs]
  | _ => simp [flattenUnion, L]

/-- Removes exact duplicates from a list of regexes, mirroring
`add_union_elem`'s `s == e` early-return (the one fully decidable piece
of its reduction loop; see the file docstring for what else it does
that is out of scope here). -/
def dedupUnion [DecidableEq α] : List (RE α) → List (RE α)
  | []      => []
  | r :: rs => if r ∈ dedupUnion rs then dedupUnion rs else r :: dedupUnion rs

theorem mem_dedupUnion [DecidableEq α] (rs : List (RE α)) (x : RE α) :
    x ∈ dedupUnion rs ↔ x ∈ rs := by
  induction rs generalizing x with
  | nil => simp [dedupUnion]
  | cons r rs ih =>
      simp only [dedupUnion]
      by_cases h : r ∈ dedupUnion rs
      · simp only [h, ite_true, List.mem_cons]
        rw [ih x]
        rw [ih r] at h
        constructor
        · intro hx; exact Or.inr hx
        · rintro (rfl | hx)
          · exact h
          · exact hx
      · simp only [h, ite_false, List.mem_cons, ih]

theorem dedupUnion_correct [DecidableEq α] (rs : List (RE α)) (w : List σ) :
    (∃ r ∈ dedupUnion rs, L r w) ↔ (∃ r ∈ rs, L r w) := by
  constructor
  · rintro ⟨r, hr, hl⟩; exact ⟨r, (mem_dedupUnion rs r).mp hr, hl⟩
  · rintro ⟨r, hr, hl⟩; exact ⟨r, (mem_dedupUnion rs r).mpr hr, hl⟩

/-- Models the flatten-then-dedup core of `mk_union_core`: flattens both
operands into a single list of disjuncts, removes exact duplicates, and
rebuilds the union. (`mk_union_core`'s identity/idempotence/absorption
pre-checks are `smartUnion`'s job, not repeated here.) -/
def nAryUnion [DecidableEq α] (a b : RE α) : RE α :=
  unionList (dedupUnion (flattenUnion a ++ flattenUnion b))

theorem nAryUnion_correct [DecidableEq α] (a b : RE α) (w : List σ) :
    L (nAryUnion a b) w ↔ L (.union a b : RE α) w := by
  unfold nAryUnion
  rw [unionList_correct, dedupUnion_correct, exists_mem_append, flattenUnion_correct,
    flattenUnion_correct]
  simp only [L]

end Z3SeqProofs
