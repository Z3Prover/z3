import Z3SeqProofs.LinearForm

/-
Core mathematical content behind bisimulation/emptiness-checking via a
union-find-style worklist (`seq_regex_bisim.cpp`'s `regex_bisim`): if a
collection of regexes is *closed* under taking derivative-cofactor
targets and *every member is non-nullable*, every member denotes the
empty language.

This is deliberately algorithm-independent — it says nothing about how
such a closed, all-non-nullable collection might be discovered (that is
`BisimCheck.lean`'s job, via a fuel-indexed worklist exploration). It is
the single piece of genuine mathematical content the whole bisimulation
argument rests on; everything else is bookkeeping.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- `S` is closed under derivative-cofactor targets: every reachable
leaf of any member's symbolic derivative is itself a member. Mirrors
the worklist invariant `regex_bisim` maintains via its union-find
(`merge_leaf`): once every reachable state has been visited, no further
exploration is needed. -/
def ClosedUnderLF (S : List (RE α)) : Prop :=
  ∀ r ∈ S, ∀ l ∈ (LF (sder (σ := σ) r)).map Prod.snd, l ∈ S

/-- If `S` is closed under derivative-cofactor targets and every member
is non-nullable, every member denotes the empty language. The
coinductive content of bisimulation-based emptiness checking, reduced
to a plain induction on the word: a word of length 0 is excluded by
non-nullability directly; a word `a :: w` reaching `r ∈ S` would, via
`derivative_cofactors_correct`, exhibit some cofactor target `l` (also
in `S`, by closure) accepting the shorter `w`, contradicting the
induction hypothesis. -/
theorem closed_all_nonnullable_empty {S : List (RE α)}
    (hclosed : ClosedUnderLF (σ := σ) S) (hnn : ∀ r ∈ S, null r = false) :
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
      rw [← derivative_cofactors_correct r a w] at hL
      obtain ⟨p, hp, _, hL2⟩ := hL
      exact ih p.2 (hclosed r hr p.2 (List.mem_map_of_mem hp)) hL2

end Z3SeqProofs
