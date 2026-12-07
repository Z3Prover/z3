import Z3SeqProofs.CanonicalUnion

/-
A shallow, functional union-find: `U.find : β → List β` maps each
element directly to the (canonical, sorted) list representing its
current class -- `Find` is just function application (written `U x`,
via a coercion), and `x ~_U y` ("U-similarity") is literally
`U x = U y`.

This buys two things for free, compared to a pointer/rank-based
union-find: `~_U` is automatically an equivalence relation for *any*
`U` (it is the kernel of a function, which is always an equivalence
relation -- no invariant on `U` is needed for that part at all), and
"merge the classes of `x` and `y`" is just "remap everything currently
similar to `x` or `y` to their combined canonical union"
(`canonicalUnion a b`/`sortedOfList`, `CanonicalUnion.lean`).

The one structural invariant that *is* needed, `UF.WF` (every element
belongs to its own class, and every member of a class is mapped to that
same class), holds initially (`UF.init_wf`) and is preserved by `Merge`
(`Merge.wf`). Under it, `Merge.similar_iff` is the usual union-find
specification of a merge: the old relation, plus the two merged classes
glued together. `BisimUF.lean` uses this layer as the union-find of
`regex_bisim::merge_leaf`.

`nonLeaders U E` is `E.length` minus the number of classes that the list
`E` meets. Every merge of two classes that meet `E` increases it, and it
never exceeds `E.length`, so `E.length - nonLeaders U E` bounds how many
such merges are left; `BisimUF.lean` uses this to bound the iterations of
the bisimulation.
-/
namespace Z3SeqProofs

/-- A union-find state over `β`: `U.find x` (written `U x`) is `x`'s
current class, as a canonical (sorted, duplicate-free) list.

`UF` is a one-field structure rather than the function type itself so
that `Merge` stays efficiently executable: Lean's compiler eta-expands a
definition whose result is a function, so a function-valued `Merge` would
recompute the two merged classes on every lookup, and the cost of a
lookup would grow exponentially with the number of merges before it. -/
structure UF (β : Type) where
  find : β → List β

instance {β : Type} : CoeFun (UF β) (fun _ => β → List β) := ⟨UF.find⟩

section Basic

variable {β : Type}

/-- The initial state (`regex_bisim::reset`): every element is alone in
its own singleton class. -/
def UF.init : UF β := ⟨fun x => [x]⟩

/-- Well-formedness: every element belongs to its own class, and every
member of a class is mapped to that very class. -/
def UF.WF (U : UF β) : Prop :=
  (∀ z, z ∈ U z) ∧ ∀ z w, z ∈ U w → U z = U w

/-- `x ~_U y`: `x` and `y` map to the same class list. -/
def Similar (U : UF β) (x y : β) : Prop := U x = U y

theorem Similar.refl (U : UF β) (x : β) : Similar U x x := rfl
theorem Similar.symm {U : UF β} {x y : β} (h : Similar U x y) : Similar U y x := Eq.symm h
theorem Similar.trans {U : UF β} {x y z : β} (h1 : Similar U x y) (h2 : Similar U y z) :
    Similar U x z := Eq.trans h1 h2

/-- The `find x == find y` test, decided by comparing the class lists. -/
instance [DecidableEq β] (U : UF β) (x y : β) : Decidable (Similar U x y) :=
  inferInstanceAs (Decidable (U x = U y))

theorem UF.init_wf : UF.WF (UF.init : UF β) :=
  ⟨fun z => List.mem_singleton_self z, fun z w h => by
    have hzw : z = w := List.mem_singleton.mp h
    rw [hzw]⟩

theorem Similar.init_iff (x y : β) : Similar (UF.init : UF β) x y ↔ x = y := by
  show [x] = [y] ↔ x = y
  simp

end Basic

section Merge

variable {β : Type} [TotalOrder β] [DecidableEq β]

/-- Merges the classes of `x` and `y`: every element currently similar
to either one is remapped to their combined canonical class list;
everything else is untouched. The two old classes and the merged one are
computed once, when `Merge` is applied, and shared by all later lookups
(see `UF`). -/
def Merge (U : UF β) (x y : β) : UF β :=
  let ux := U x
  let uy := U y
  let merged := sortedOfList (ux ++ uy)
  ⟨fun z => let uz := U z; if uz = ux ∨ uz = uy then merged else uz⟩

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

theorem Merge.wf {U : UF β} (hU : UF.WF U) (x y : β) : UF.WF (Merge U x y) := by
  constructor
  · intro z
    show z ∈ (if U z = U x ∨ U z = U y then sortedOfList (U x ++ U y) else U z)
    by_cases hc : U z = U x ∨ U z = U y
    · rw [ite_eq_left hc, mem_sortedOfList]
      rcases hc with hc | hc
      · exact List.mem_append_left _ (by rw [← hc]; exact hU.1 z)
      · exact List.mem_append_right _ (by rw [← hc]; exact hU.1 z)
    · rw [ite_eq_right hc]
      exact hU.1 z
  · intro z w hzw
    change z ∈ (if U w = U x ∨ U w = U y then sortedOfList (U x ++ U y) else U w) at hzw
    show (if U z = U x ∨ U z = U y then sortedOfList (U x ++ U y) else U z) =
      (if U w = U x ∨ U w = U y then sortedOfList (U x ++ U y) else U w)
    by_cases hw : U w = U x ∨ U w = U y
    · rw [ite_eq_left hw, mem_sortedOfList, List.mem_append] at hzw
      have hz : U z = U x ∨ U z = U y := hzw.imp (hU.2 z x) (hU.2 z y)
      rw [ite_eq_left hz, ite_eq_left hw]
    · rw [ite_eq_right hw] at hzw
      rw [hU.2 z w hzw]

/-- After a merge, `~` is the old relation plus the two merged classes
glued together -- the standard union-find specification of `merge`. -/
theorem Merge.similar_iff {U : UF β} (hU : UF.WF U) (x y z w : β) :
    Similar (Merge U x y) z w ↔
      Similar U z w ∨ ((Similar U z x ∨ Similar U z y) ∧ (Similar U w x ∨ Similar U w y)) := by
  show (if U z = U x ∨ U z = U y then sortedOfList (U x ++ U y) else U z) =
      (if U w = U x ∨ U w = U y then sortedOfList (U x ++ U y) else U w) ↔
    U z = U w ∨ ((U z = U x ∨ U z = U y) ∧ (U w = U x ∨ U w = U y))
  -- `x` lies in the merged class, so no unmerged class can equal it.
  have hx : x ∈ sortedOfList (U x ++ U y) := by
    rw [mem_sortedOfList]; exact List.mem_append_left _ (hU.1 x)
  by_cases hz : U z = U x ∨ U z = U y <;> by_cases hw : U w = U x ∨ U w = U y
  · rw [ite_eq_left hz, ite_eq_left hw]
    exact ⟨fun _ => Or.inr ⟨hz, hw⟩, fun _ => rfl⟩
  · rw [ite_eq_left hz, ite_eq_right hw]
    constructor
    · intro h
      rw [h] at hx
      exact (hw (Or.inl (hU.2 x w hx).symm)).elim
    · rintro (h | ⟨_, h⟩)
      · exact (hw (by rw [← h]; exact hz)).elim
      · exact (hw h).elim
  · rw [ite_eq_right hz, ite_eq_left hw]
    constructor
    · intro h
      rw [← h] at hx
      exact (hz (Or.inl (hU.2 x z hx).symm)).elim
    · rintro (h | ⟨h, _⟩)
      · exact (hz (by rw [h]; exact hw)).elim
      · exact (hz h).elim
  · rw [ite_eq_right hz, ite_eq_right hw]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact (hz h).elim

end Merge

section Count

variable {β : Type} [DecidableEq β]

/-- The number of elements of `E` that are `U`-similar to a later element of `E`. Of the
members of a class in `E`, only the last one is not counted, so this is `E.length` minus the
number of classes that `E` meets, and a merge of two of them increases it (`nonLeaders_merge`).
Its distance to `E.length` bounds the merges the bisimulation can still make (`BisimUF.lean`). -/
def nonLeaders (U : UF β) : List β → Nat
  | [] => 0
  | x :: xs => (if xs.any (fun y => decide (Similar U x y)) then 1 else 0) + nonLeaders U xs

theorem nonLeaders_le (U : UF β) : ∀ E : List β, nonLeaders U E ≤ E.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have := nonLeaders_le U xs
    simp only [nonLeaders, List.length_cons]
    split <;> omega

theorem nonLeaders_mono {U U' : UF β} (h : ∀ x y, Similar U x y → Similar U' x y) :
    ∀ E : List β, nonLeaders U E ≤ nonLeaders U' E
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := nonLeaders_mono h xs
    have hany : xs.any (fun y => decide (Similar U x y)) = true →
        xs.any (fun y => decide (Similar U' x y)) = true := by
      intro hx
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hx
      exact List.any_eq_true.mpr ⟨y, hy, decide_eq_true (h x y (of_decide_eq_true hxy))⟩
    simp only [nonLeaders]
    cases h1 : xs.any (fun y => decide (Similar U x y))
    · cases xs.any (fun y => decide (Similar U' x y)) <;> simp <;> omega
    · rw [hany h1]
      simp only [ite_true]
      omega

/-- Making two dissimilar members of `E` similar, while keeping every similarity, adds to
`nonLeaders _ E`. -/
theorem nonLeaders_lt {U U' : UF β} (h : ∀ x y, Similar U x y → Similar U' x y) :
    ∀ (E : List β) {x y : β}, x ∈ E → y ∈ E → ¬ Similar U x y → Similar U' x y →
      nonLeaders U E < nonLeaders U' E := by
  intro E
  induction E with
  | nil => intro x y hx; exact absurd hx List.not_mem_nil
  | cons z zs ih =>
    intro x y hx hy hn hs
    have hmono := nonLeaders_mono h zs
    have hany : zs.any (fun w => decide (Similar U z w)) = true →
        zs.any (fun w => decide (Similar U' z w)) = true := by
      intro hz
      obtain ⟨w, hw, hzw⟩ := List.any_eq_true.mp hz
      exact List.any_eq_true.mpr ⟨w, hw, decide_eq_true (h z w (of_decide_eq_true hzw))⟩
    -- The head `z` is one of the two: it is counted under `U'`, and if it already was under
    -- `U`, the later element it was similar to is one of two newly similar elements of `zs`.
    have key : ∀ w0 ∈ zs, ¬ Similar U z w0 → Similar U' z w0 →
        nonLeaders U (z :: zs) < nonLeaders U' (z :: zs) := by
      intro w0 hw0 hn0 hs0
      have h' : zs.any (fun w => decide (Similar U' z w)) = true :=
        List.any_eq_true.mpr ⟨w0, hw0, decide_eq_true hs0⟩
      simp only [nonLeaders, h', ite_true]
      cases hz : zs.any (fun w => decide (Similar U z w))
      · simp only [Bool.false_eq_true, ite_false]
        omega
      · obtain ⟨w, hw, hzw⟩ := List.any_eq_true.mp hz
        have hzw : Similar U z w := of_decide_eq_true hzw
        have := ih hw hw0 (fun hww0 => hn0 (hzw.trans hww0)) ((h z w hzw).symm.trans hs0)
        simp only [ite_true]
        omega
    by_cases hxs : x ∈ zs
    · by_cases hys : y ∈ zs
      · have := ih hxs hys hn hs
        simp only [nonLeaders]
        cases h1 : zs.any (fun w => decide (Similar U z w))
        · cases zs.any (fun w => decide (Similar U' z w)) <;> simp <;> omega
        · rw [hany h1]
          simp only [ite_true]
          omega
      · have hyz : y = z := (List.mem_cons.mp hy).resolve_right hys
        subst hyz
        exact key x hxs (fun h' => hn h'.symm) hs.symm
    · have hxz : x = z := (List.mem_cons.mp hx).resolve_right hxs
      subst hxz
      have hys : y ∈ zs := (List.mem_cons.mp hy).resolve_left fun hyx => hn (by
        rw [hyx]
        exact Similar.refl U _)
      exact key y hys hn hs

/-- A merge of two classes that both meet `E` adds to `nonLeaders _ E`. -/
theorem nonLeaders_merge [TotalOrder β] {U : UF β} {x y : β} {E : List β} (hx : x ∈ E)
    (hy : y ∈ E) (hn : ¬ Similar U x y) : nonLeaders U E < nonLeaders (Merge U x y) E :=
  nonLeaders_lt (Merge.preserves_similar U x y) E hx hy hn (Merge.similar U x y)

end Count

section Semantics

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
`x` and `y` must already be known to be language-equivalent. Note that
this is *not* how the bisimulation (`BisimUF.lean`) merges: there,
`merge_leaf` merges a pair speculatively, before anything is known about
it, so `ClassSound` fails in the intermediate states. It only holds once
the worklist is exhausted, and is recovered there all at once via
`ClassSound.of_similar` (`Inv.classSound`). -/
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

omit [TotalOrder α] in
/-- A well-formed state whose similarity relation only relates
language-equivalent elements is `ClassSound`. -/
theorem ClassSound.of_similar [DecidableEq α] {U : UF (RE α)} (hU : UF.WF U)
    (h : ∀ x y, Similar U x y → ∀ w : List σ, L x w ↔ L y w) : ClassSound (σ := σ) U := by
  intro z w
  constructor
  · rintro ⟨r, hr, hL⟩
    exact (h r z (hU.2 r z hr) w).mp hL
  · intro hz
    exact ⟨z, hU.1 z, hz⟩

end Semantics

end Z3SeqProofs
