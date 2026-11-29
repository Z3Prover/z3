import Z3SeqProofs.CanonicalUnion

/-
A shallow, functional union-find: `U : β → List β` maps each element
directly to the (canonical, sorted) list representing its current
class -- `Find` is just function application, and `x ~_U y` ("U-
similarity", matching the paper's notation) is literally `U x = U y`.

This buys two things for free, compared to a pointer/rank-based
union-find: `~_U` is automatically an equivalence relation for *any*
`U` (it is the kernel of a function, which is always an equivalence
relation -- no invariant on `U` is needed for that part at all), and
"merge the classes of `x` and `y`" is just "remap everything currently
similar to `x` or `y` to their combined canonical union"
(`canonicalUnion a b`/`sortedOfList`, `CanonicalUnion.lean`).
-/
namespace Z3SeqProofs

/-- A union-find state over `β`: `U x` is `x`'s current class, as a
canonical (sorted, duplicate-free) list. -/
abbrev UF (β : Type) := β → List β

variable {β : Type} [TotalOrder β] [DecidableEq β]

/-- `x ~_U y`: `x` and `y` map to the same class list. -/
def Similar (U : UF β) (x y : β) : Prop := U x = U y

omit [TotalOrder β] [DecidableEq β] in
theorem Similar.refl (U : UF β) (x : β) : Similar U x x := rfl
omit [TotalOrder β] [DecidableEq β] in
theorem Similar.symm {U : UF β} {x y : β} (h : Similar U x y) : Similar U y x := Eq.symm h
omit [TotalOrder β] [DecidableEq β] in
theorem Similar.trans {U : UF β} {x y z : β} (h1 : Similar U x y) (h2 : Similar U y z) :
    Similar U x z := Eq.trans h1 h2

/-- Merges the classes of `x` and `y`: every element currently similar
to either one is remapped to their combined canonical class list;
everything else is untouched. -/
def Merge (U : UF β) (x y : β) : UF β :=
  fun z => if U z = U x ∨ U z = U y then sortedOfList (U x ++ U y) else U z

theorem Merge.similar (U : UF β) (x y : β) : Similar (Merge U x y) x y := by
  show (if U x = U x ∨ U x = U y then sortedOfList (U x ++ U y) else U x) =
    (if U y = U x ∨ U y = U y then sortedOfList (U x ++ U y) else U y)
  simp

theorem Merge.preserves_similar (U : UF β) (x y z1 z2 : β) (h : Similar U z1 z2) :
    Similar (Merge U x y) z1 z2 := by
  show (if U z1 = U x ∨ U z1 = U y then sortedOfList (U x ++ U y) else U z1) =
    (if U z2 = U x ∨ U z2 = U y then sortedOfList (U x ++ U y) else U z2)
  unfold Similar at h
  rw [h]

variable {α σ : Type} [EBA α σ] [TotalOrder α]

/-- The soundness invariant a union-find state must maintain for `~_U`
to mean anything semantically: every element's class-list denotes
exactly its own language. Mirrors the artifact's `InvariantNullAgree`/
bisimulation-soundness shape, but phrased directly over `L` rather than
`null`, since here a "class" is the union-of-the-class itself (an
actual list of regexes), not an opaque union-find node. -/
def ClassSound [DecidableEq α] (U : UF (RE α)) : Prop :=
  ∀ (z : RE α) (w : List σ), (∃ r ∈ U z, L r w) ↔ L z w

/-- Merging preserves `ClassSound`, *provided* the merge is justified:
`x` and `y` must already be known to be language-equivalent (exactly
matching how the bisimulation algorithm only ever merges two states
across a non-nullable XOR-leaf, i.e. after already establishing their
equivalence). This is the soundness payoff of the whole union-find
layer: `x ~_U y` after enough justified merges implies `L x = L y`. -/
theorem Merge.preserves_sound [DecidableEq α] (U : UF (RE α))
    (hU : ClassSound (σ := σ) U) (x y : RE α) (hxy : ∀ w, L x w ↔ L y w) :
    ClassSound (σ := σ) (Merge U x y) := by
  intro z w
  have hcombined : L x w ↔ (∃ r ∈ (U x ++ U y), L r w) := by
    rw [exists_mem_append]
    constructor
    · intro h
      exact Or.inl ((hU x w).mpr h)
    · rintro (h | h)
      · exact (hU x w).mp h
      · exact (hxy w).mpr ((hU y w).mp h)
  show (∃ r ∈ (if U z = U x ∨ U z = U y then sortedOfList (U x ++ U y) else U z), L r w) ↔
    L z w
  by_cases hc : U z = U x ∨ U z = U y
  · simp only [hc, ite_true]
    rw [sortedOfList_correct, ← hcombined]
    rcases hc with hc | hc
    · rw [← hU x w, ← hc]
      exact hU z w
    · rw [hxy w, ← hU y w, ← hc]
      exact hU z w
  · simp only [hc, ite_false]
    exact hU z w

end Z3SeqProofs
