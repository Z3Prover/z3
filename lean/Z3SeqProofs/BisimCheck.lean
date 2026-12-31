import Z3SeqProofs.BisimClosure

/-
Fuel-indexed bisimulation/emptiness-check algorithm: mirrors
`seq_regex_bisim.cpp`'s `regex_bisim::are_equivalent_core` worklist loop
(minus its union-find — a plain `List`-based visited set suffices here,
since `smartXor`'s own AC/complement normalization already collapses
most syntactically-distinct-but-identical states; see `BisimDecide.lean`
for where this is wired to `smartXor` and exercised end to end).

`emptyCheck n visited todo` explores `todo`, accumulating already-seen
states into `visited` to avoid re-exploring them (breaking cycles —
this *is* the coinductive step of bisimulation checking), and returns:
- `none` if the fuel `n` runs out first (mirrors `l_undef` on exceeding
  `regex_bisim`'s step bound);
- `some false` as soon as some reached state is nullable (a
  distinguishing prefix exists);
- `some true` if `todo` drains with no nullable state ever found (every
  state reachable from the original `todo` denotes the empty language).

Termination is guaranteed by construction (`n` strictly decreases), with
no finiteness assumption needed for `emptyCheck` to be well-defined —
that is needed only to guarantee *enough* fuel exists so the answer is
never `none`, a separate, harder concern (see `BisimClosure.lean`'s
docstring) not addressed here.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- `visited` is *pending*-closed relative to `todo`: every already-seen
state's cofactor targets are themselves either already seen or still
queued. Maintained as the loop invariant throughout `emptyCheck`'s
exploration (the analog of `regex_bisim`'s union-find always having
every merged leaf also pushed onto the worklist). -/
def Pending (visited todo : List (RE α)) : Prop :=
  ∀ r ∈ visited, ∀ l ∈ (LF (sder (σ := σ) r)).map Prod.snd, l ∈ visited ∨ l ∈ todo

def emptyCheck [DecidableEq α] : Nat → List (RE α) → List (RE α) → Option Bool
  | 0,     _,       _      => none
  | _ + 1, _,       []     => some true
  | n + 1, visited, r :: rest =>
      if null r then some false
      else
        let visited' := r :: visited
        let leaves := (LF (sder r)).map Prod.snd
        let newLeaves := leaves.filter (fun l => !visited'.contains l && !rest.contains l)
        emptyCheck n visited' (rest ++ newLeaves)

/-- If `emptyCheck` returns `some true`, every state in the original
`visited`/`todo` lists (and everything reachable from them) denotes the
empty language — specifically, there is a closed, all-non-nullable
superset `W` witnessing this via `closed_all_nonnullable_empty`. -/
theorem emptyCheck_true [DecidableEq α] :
    ∀ (n : Nat) (visited todo : List (RE α)),
      Pending (σ := σ) visited todo → (∀ r ∈ visited, null r = false) →
      emptyCheck n visited todo = some true →
      ∃ W : List (RE α), visited ⊆ W ∧ todo ⊆ W ∧
        ClosedUnderLF (σ := σ) W ∧ ∀ r ∈ W, null r = false := by
  intro n
  induction n with
  | zero => intro visited todo _ _ h; simp [emptyCheck] at h
  | succ n ih =>
      intro visited todo hpending hnn h
      match todo with
      | [] =>
          refine ⟨visited, fun x hx => hx, List.nil_subset _, ?_, hnn⟩
          intro r hr l hl
          rcases hpending r hr l hl with h' | h'
          · exact h'
          · simp at h'
      | r :: rest =>
          simp only [emptyCheck] at h
          by_cases hrn : null r = true
          · simp only [hrn, ite_true] at h
            exact absurd h (by decide)
          · simp only [hrn, ite_false, Bool.false_eq_true] at h
            let visited' := r :: visited
            let leaves := (LF (sder (σ := σ) r)).map Prod.snd
            let newLeaves := leaves.filter (fun l => !visited'.contains l && !rest.contains l)
            have hvisited' : visited' = r :: visited := rfl
            have hleaves : leaves = (LF (sder (σ := σ) r)).map Prod.snd := rfl
            have hnewLeaves : newLeaves =
                leaves.filter (fun l => !visited'.contains l && !rest.contains l) := rfl
            have hrn' : null r = false := by
              rcases Bool.eq_false_or_eq_true (null r) with h' | h'
              · exact absurd h' hrn
              · exact h'
            have hpending' : Pending (σ := σ) visited' (rest ++ newLeaves) := by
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

end Z3SeqProofs
