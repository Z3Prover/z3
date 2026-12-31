import Z3SeqProofs.StrFuns

/-
`str.replace_all w "a" v` with a one-letter needle `a` is the monoid morphism
`replaceAllChar` of `StrFuns.lean`: it maps `a` to `v` and fixes the other
letters. `regular_compiler::replacement_equality`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) compares two chains of
such morphisms over one source, and this file gives what it needs:

* `chainApply reps w` applies a chain to `w`.
  `regular_compiler::replacement_chain` collects the chain from the outside
  in, so the head of `reps` is applied last.
* `characterImage c reps` is `regular_compiler::character_image`, which
  computes the image of one letter from the inside out (`characterImage_eq`).
* A chain is a morphism again (`chainApply_eq_flatMap`), and it fixes the
  letters that are not among its needles (`chainApply_fixed`).
* L7, block alignment (`flatMap_eq_iff`): when two morphisms give each letter
  of `w` images of the same length, they agree on `w` exactly when they agree
  on each letter of `w`. `chainApply_eq_iff` states it for two chains, which
  can only differ on their needles.
-/
namespace Z3SeqProofs.Str

variable {σ : Type}

/-- L7, block alignment: images of equal lengths cut both sides into the same
blocks. -/
theorem flatMap_eq_iff {α : Type} {f g : α → List σ} {w : List α}
    (h : ∀ c ∈ w, (f c).length = (g c).length) :
    w.flatMap f = w.flatMap g ↔ ∀ c ∈ w, f c = g c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hw : ∀ c ∈ w, (f c).length = (g c).length :=
      fun c hc => h c (List.mem_cons_of_mem a hc)
    simp only [List.flatMap_cons, List.forall_mem_cons]
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := List.append_inj he (h a List.mem_cons_self)
      exact ⟨h1, (ih hw).mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, (ih hw).mpr h2]

section Chain

variable [DecidableEq σ]

/-- `replace_all(… replace_all(w, a₂, v₂) …, a₁, v₁)` for the chain
`[(a₁, v₁), (a₂, v₂), …]`, which lists the pairs from the outside in. -/
def chainApply : List (σ × List σ) → List σ → List σ
  | [], w => w
  | p :: reps, w => replaceAllChar (chainApply reps w) p.1 p.2

/-- `regular_compiler::character_image`: the image of `c`, with the pairs of
the chain applied from the last, the innermost, to the first. -/
def characterImage (c : σ) (reps : List (σ × List σ)) : List σ :=
  reps.reverse.foldl (fun img p => replaceAllChar img p.1 p.2) [c]

theorem characterImage_eq (c : σ) (reps : List (σ × List σ)) :
    characterImage c reps = chainApply reps [c] := by
  rw [characterImage, List.foldl_reverse]
  induction reps with
  | nil => rfl
  | cons p reps ih => simp only [List.foldr_cons, ih, chainApply]

/-- A chain of morphisms is a morphism. -/
theorem chainApply_eq_flatMap (reps : List (σ × List σ)) (w : List σ) :
    chainApply reps w = w.flatMap fun c => chainApply reps [c] := by
  induction reps with
  | nil => simp [chainApply]
  | cons p reps ih =>
    simp only [chainApply, replaceAllChar]
    rw [ih, List.flatMap_assoc]

/-- A chain fixes the letters that are not among its needles. -/
theorem chainApply_fixed {c : σ} :
    ∀ {reps : List (σ × List σ)}, c ∉ reps.map Prod.fst → chainApply reps [c] = [c]
  | [], _ => rfl
  | p :: reps, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [chainApply, chainApply_fixed h.2, replaceAllChar, h.1]

/-- L7 for two chains: when `alph` holds the needles of both and each of its
letters has images of the same length, the chains agree on `w` exactly when
they agree on each letter of `w` in `alph`. -/
theorem chainApply_eq_iff {left right : List (σ × List σ)} {alph : List σ}
    (hl : ∀ c ∈ left.map Prod.fst, c ∈ alph) (hr : ∀ c ∈ right.map Prod.fst, c ∈ alph)
    (hlen : ∀ c ∈ alph, (chainApply left [c]).length = (chainApply right [c]).length)
    (w : List σ) :
    chainApply left w = chainApply right w ↔
      ∀ c ∈ w, c ∈ alph → chainApply left [c] = chainApply right [c] := by
  have fixed : ∀ c, c ∉ alph → chainApply left [c] = chainApply right [c] := fun c hc => by
    rw [chainApply_fixed fun h => hc (hl c h), chainApply_fixed fun h => hc (hr c h)]
  rw [chainApply_eq_flatMap left, chainApply_eq_flatMap right, flatMap_eq_iff]
  · constructor
    · intro h c hc _
      exact h c hc
    · intro h c hc
      by_cases ha : c ∈ alph
      · exact h c hc ha
      · exact fixed c ha
  · intro c _
    by_cases ha : c ∈ alph
    · exact hlen c ha
    · rw [fixed c ha]

end Chain

end Z3SeqProofs.Str
