import Z3SeqProofs.NormalForm

/-
Finiteness of the cofactor closure, part 3: the frames invariant and its
finiteness.

The cofactor targets of a regex `r0` are unions of atoms, and every atom is a
right-nested concatenation. Its `spine` (the concatenated elements, with `Σ⁺`
atomic as in `RE.asConcat`) splits into *frames* of strictly increasing height
(`RE.height`: atoms `0`, a concatenation the larger height of its operands, every
other operator one more than its operands), which is how the derivative of a
concatenation leaves it: the derivative of the first element of a frame, followed
by the rest of the frame and by the frames above it.

* A frame at height `h` is read off the spine of a sub-term `g` of `r0` with
  `g.height ≤ h` (`Unr`): a subsequence of `spine g` in which `Σ*` may become `Σ⁺`
  (`appendR` merges `Σ·Σ*`) and a star `a*` may unroll to `spine a ++ [a*]`. With `u`
  unrolls the frame occupies the heights `h, …, h + u`: the unroll comes from
  `appendR`'s swap `a*·a ↦ a·a*`, which consumes an outer frame of a larger height.
* A frame may begin with a *head* `d`, the derivative of a union element of the
  chain: a union whose atoms are constants (`fcList`: `∅`, `ε`, `Σ*`, `Σ⁺` and the
  predicates of `Q`) or are covered by frames below `h` (`HeadOK`).
* An atom is good below `lim` if it is a constant or its spine is covered by frames
  with heights in `[0, lim)` (`GoodA`, `Fr`), and a state is good if it is in normal
  form (`RE.NF`) and every atom of its union is good below `r0.height + 1` (`Good`).

The good states are finitely many (`finS_good`), with no assumption on `Q` beyond
being a list and none on the depth of the states. By induction on `lim`, the heads
below `lim` are rebuilt (`rebuildU`) from duplicate-free union chains
(`SSC_chainU_nodup`) over constants and atoms good below `lim - 1`, and a spine
covered by frames below `lim` has at most `lim * (r0.size + 1)` elements
(`Fr.length_le`), each a sub-term of `r0`, `Σ⁺`, or such a head (`Fr.mem`); so the
atoms good below `lim` are rebuilt (`rebuildC`) from finitely many lists. Each
height adds a powerset (the heads), so the bound is a tower: only finiteness
matters. The start state is good (`good_self`); that the good states are closed
under the cofactor targets is the next step.
-/
namespace Z3SeqProofs

/-! ## Finite sets as lists -/

/-- `S` is finite: some list contains every element of `S`. -/
def FinS {β : Type} (S : β → Prop) : Prop := ∃ M : List β, ∀ x, S x → x ∈ M

namespace FinS

variable {β γ : Type}

theorem ofList (M : List β) : FinS (· ∈ M) := ⟨M, fun _ h => h⟩

theorem mono {S T : β → Prop} (hT : FinS T) (h : ∀ x, S x → T x) : FinS S := by
  obtain ⟨M, hM⟩ := hT
  exact ⟨M, fun x hx => hM x (h x hx)⟩

theorem union {S T : β → Prop} (hS : FinS S) (hT : FinS T) : FinS (fun x => S x ∨ T x) := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨N, hN⟩ := hT
  refine ⟨M ++ N, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact List.mem_append_left N (hM x hx)
  · exact List.mem_append_right M (hN x hx)

/-- Every element of `T` is the image of an element of a finite `S`. -/
theorem image {S : β → Prop} {T : γ → Prop} (f : β → γ) (hS : FinS S)
    (h : ∀ y, T y → ∃ x, S x ∧ f x = y) : FinS T := by
  obtain ⟨M, hM⟩ := hS
  refine ⟨M.map f, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h y hy
  exact List.mem_map_of_mem (hM x hx)

/-- All lists of length at most `n` over `M`. -/
def listsUpTo (M : List β) : Nat → List (List β)
  | 0 => [[]]
  | n + 1 => [] :: M.flatMap fun x => (listsUpTo M n).map (x :: ·)

theorem mem_listsUpTo (M : List β) (n : Nat) :
    ∀ l : List β, l.length ≤ n → (∀ x ∈ l, x ∈ M) → l ∈ listsUpTo M n := by
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => exact List.mem_singleton_self _
    | cons _ _ => exact absurd hl (by simp)
  | succ n ih =>
    intro l hl hM
    cases l with
    | nil => exact List.mem_cons_self
    | cons x l =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hM x List.mem_cons_self, ?_⟩)
      exact List.mem_map_of_mem
        (ih l (Nat.le_of_succ_le_succ hl) fun y hy => hM y (List.mem_cons_of_mem _ hy))

/-- The lists of bounded length over a finite set are finitely many. -/
theorem lists {S : β → Prop} (hS : FinS S) (n : Nat) :
    FinS (fun l : List β => l.length ≤ n ∧ ∀ x ∈ l, S x) := by
  obtain ⟨M, hM⟩ := hS
  exact ⟨listsUpTo M n, fun l hl => mem_listsUpTo M n l hl.1 fun x hx => hM x (hl.2 x hx)⟩

/-- The duplicate-free lists over a finite set are finitely many. -/
theorem nodupLists {S : β → Prop} (hS : FinS S) :
    FinS (fun l : List β => l.Nodup ∧ ∀ x ∈ l, S x) := by
  obtain ⟨M, hM⟩ := hS
  refine ⟨listsUpTo M M.length, fun l hl => ?_⟩
  have hsub : l ⊆ M := by
    intro x hx
    exact hM x (hl.2 x hx)
  exact mem_listsUpTo M M.length l (hl.1.length_le_of_subset hsub) fun x hx => hsub hx

end FinS

variable {α σ : Type} [EBA α σ]

/-! ## Sub-terms, size and height -/

/-- The sub-terms of a regex, itself first. -/
def RE.subterms : RE α → List (RE α)
  | .eps => [.eps]
  | .bot => [.bot]
  | .pred p => [.pred p]
  | .union a b => .union a b :: (a.subterms ++ b.subterms)
  | .inter a b => .inter a b :: (a.subterms ++ b.subterms)
  | .concat a b => .concat a b :: (a.subterms ++ b.subterms)
  | .star a => .star a :: a.subterms
  | .compl a => .compl a :: a.subterms
  | .xor a b => .xor a b :: (a.subterms ++ b.subterms)
  | .loop a lo hi => .loop a lo hi :: a.subterms

theorem RE.mem_subterms_self (r : RE α) : r ∈ r.subterms := by
  cases r <;> exact List.mem_cons_self

theorem RE.subterms_trans {r s t : RE α} (hs : s ∈ r.subterms) (ht : t ∈ s.subterms) :
    t ∈ r.subterms := by
  induction r with
  | eps | bot | pred _ =>
    simp only [RE.subterms, List.mem_singleton] at hs
    subst hs
    exact ht
  | union a b iha ihb | inter a b iha ihb | concat a b iha ihb | xor a b iha ihb =>
    simp only [RE.subterms, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl | hs | hs
    · simpa only [RE.subterms, List.mem_cons, List.mem_append] using ht
    · exact .inr (.inl (iha hs))
    · exact .inr (.inr (ihb hs))
  | star a ih | compl a ih | loop a _ _ ih =>
    simp only [RE.subterms, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · simpa only [RE.subterms, List.mem_cons] using ht
    · exact .inr (ih hs)

theorem RE.mem_subterms_star {a : RE α} : a ∈ (RE.star a).subterms :=
  List.mem_cons_of_mem _ (RE.mem_subterms_self a)

theorem RE.size_le_of_mem_subterms {r s : RE α} (hs : s ∈ r.subterms) : s.size ≤ r.size := by
  induction r with
  | eps | bot | pred _ =>
    simp only [RE.subterms, List.mem_singleton] at hs
    subst hs
    exact Nat.le_refl _
  | union a b iha ihb | inter a b iha ihb | concat a b iha ihb | xor a b iha ihb =>
    simp only [RE.subterms, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact Nat.le_refl _
    · have := iha hs
      simp only [RE.size]
      omega
    · have := ihb hs
      simp only [RE.size]
      omega
  | star a ih | compl a ih | loop a _ _ ih =>
    simp only [RE.subterms, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact Nat.le_refl _
    · have := ih hs
      simp only [RE.size]
      omega

/-- The height of the frames: atoms `0`, a concatenation the larger height of its operands,
every other operator one more than its operands. -/
def RE.height : RE α → Nat
  | .eps | .bot | .pred _ => 0
  | .union a b | .inter a b | .xor a b => max a.height b.height + 1
  | .concat a b => max a.height b.height
  | .star a | .compl a | .loop a _ _ => a.height + 1

theorem RE.height_le_of_mem_subterms {r s : RE α} (hs : s ∈ r.subterms) :
    s.height ≤ r.height := by
  induction r with
  | eps | bot | pred _ =>
    simp only [RE.subterms, List.mem_singleton] at hs
    subst hs
    exact Nat.le_refl _
  | union a b iha ihb | inter a b iha ihb | concat a b iha ihb | xor a b iha ihb =>
    simp only [RE.subterms, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact Nat.le_refl _
    · have := iha hs
      simp only [RE.height]
      omega
    · have := ihb hs
      simp only [RE.height]
      omega
  | star a ih | compl a ih | loop a _ _ ih =>
    simp only [RE.subterms, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact Nat.le_refl _
    · have := ih hs
      simp only [RE.height]
      omega

/-- The union atoms are sub-terms. -/
theorem flatU_subterms {r x : RE α} (hx : x ∈ flatU r) : x ∈ r.subterms := by
  induction r with
  | union a b iha ihb =>
    simp only [flatU, List.mem_append] at hx
    simp only [RE.subterms, List.mem_cons, List.mem_append]
    rcases hx with hx | hx
    · exact .inr (.inl (iha hx))
    · exact .inr (.inr (ihb hx))
  | _ =>
    simp only [flatU, List.mem_singleton] at hx
    subst hx
    exact RE.mem_subterms_self _

/-! ## Rebuilding chains -/

/-- Rebuilds a right-nested concatenation from its elements (inverse of `spine`). -/
def rebuildC : List (RE α) → RE α
  | [] => .eps
  | [x] => x
  | x :: y :: l => .concat x (rebuildC (y :: l))

/-- Rebuilds a right-nested union chain from its operands (inverse of `chainU`). -/
def rebuildU : List (RE α) → RE α
  | [] => .bot
  | [x] => x
  | x :: y :: l => .union x (rebuildU (y :: l))

theorem chainU_ne_nil (r : RE α) : chainU r ≠ [] := by
  cases r <;> simp [chainU]

theorem rebuildU_chainU (r : RE α) : rebuildU (chainU r) = r := by
  induction r with
  | union x y _ ihy =>
    obtain ⟨z, l, hzl⟩ := List.exists_cons_of_ne_nil (chainU_ne_nil y)
    rw [chainU, hzl, rebuildU, ← hzl, ihy]
  | _ => rfl

/-- The constants of the frames invariant: `∅`, `ε`, `Σ*`, `Σ⁺` and the predicates of `Q`. -/
def fcList (Q : List α) : List (RE α) :=
  .bot :: .eps :: RE.fullSeq :: RE.dotPlus :: Q.map .pred

section Frames
variable [DecidableEq α]

/-! ## Spines -/

/-- The elements of a right-nested concatenation, with `Σ⁺ = Σ·Σ*` atomic (as in
`RE.asConcat`). -/
def spine : RE α → List (RE α)
  | .concat a b => if a.isFullChar && b.isFullSeq then [.concat a b] else a :: spine b
  | .eps => [.eps]
  | .bot => [.bot]
  | .pred p => [.pred p]
  | .union a b => [.union a b]
  | .inter a b => [.inter a b]
  | .star a => [.star a]
  | .compl a => [.compl a]
  | .xor a b => [.xor a b]
  | .loop a lo hi => [.loop a lo hi]

theorem spine_ne_nil (r : RE α) : spine r ≠ [] := by
  cases r with
  | concat a b =>
    rw [spine]
    split <;> exact List.cons_ne_nil _ _
  | _ => exact List.cons_ne_nil _ _

theorem rebuildC_spine (r : RE α) : rebuildC (spine r) = r := by
  induction r with
  | concat a b _ ihb =>
    rw [spine]
    split
    · rfl
    · obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil (spine_ne_nil b)
      rw [hyl, rebuildC, ← hyl, ihb]
  | _ => rfl

theorem spine_subterms {r x : RE α} (hx : x ∈ spine r) : x ∈ r.subterms := by
  induction r with
  | concat a b _ ihb =>
    rw [spine] at hx
    simp only [RE.subterms, List.mem_cons, List.mem_append]
    split at hx
    · exact .inl (List.mem_singleton.mp hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inl (RE.mem_subterms_self _))
      · exact .inr (.inr (ihb hx))
  | _ =>
    simp only [spine, List.mem_singleton] at hx
    subst hx
    exact RE.mem_subterms_self _

theorem length_spine_le (r : RE α) : (spine r).length ≤ r.size := by
  induction r with
  | concat a b _ ihb =>
    rw [spine]
    split
    · exact RE.size_pos _
    · simp only [List.length_cons, RE.size]
      omega
  | _ => exact RE.size_pos _

/-- The spine of the body of a star sub-term consists of sub-terms. -/
theorem star_spine_subterms {r0 a y : RE α} (ha : RE.star a ∈ r0.subterms)
    (hy : y ∈ spine a) : y ∈ r0.subterms :=
  RE.subterms_trans (RE.subterms_trans ha RE.mem_subterms_star) (spine_subterms hy)

/-! ## Frames -/

/-- `Unr u G c`: `G` is read off the chain `c` with at most `u` star unrolls: a subsequence
of `c` in which `Σ*` may become `Σ⁺` and a star `a*` may unroll to `spine a ++ [a*]`. -/
inductive Unr : Nat → List (RE α) → List (RE α) → Prop
  | nil (u : Nat) (c : List (RE α)) : Unr u [] c
  | skip {u : Nat} {G c : List (RE α)} (x : RE α) : Unr u G c → Unr u G (x :: c)
  | take {u : Nat} {G c : List (RE α)} (x : RE α) : Unr u G c → Unr u (x :: G) (x :: c)
  | plus {u : Nat} {G c : List (RE α)} :
      Unr u G c → Unr u (RE.dotPlus :: G) (RE.fullSeq :: c)
  | unroll {u : Nat} {G c : List (RE α)} (a : RE α) :
      Unr u G (spine a ++ .star a :: c) → Unr (u + 1) G (.star a :: c)

theorem Unr.refl (u : Nat) : ∀ c : List (RE α), Unr u c c
  | [] => .nil u []
  | x :: c => .take x (Unr.refl u c)

/-- The elements read off a chain whose elements have `P` have `P` or are `Σ⁺`, if the
spine of the body of every star with `P` has `P`. -/
theorem Unr.mem {P : RE α → Prop} (hstar : ∀ a, P (.star a) → ∀ y ∈ spine a, P y)
    {u : Nat} {G c : List (RE α)} (h : Unr u G c) (hc : ∀ x ∈ c, P x) :
    ∀ x ∈ G, P x ∨ x = RE.dotPlus := by
  induction h with
  | nil => intro _ hx; cases hx
  | skip _ _ ih => exact ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
  | take _ _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl (hc _ List.mem_cons_self)
    · exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) y hy
  | plus _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr rfl
    · exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) y hy
  | unroll a _ ih =>
    refine ih fun y hy => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact hstar a (hc _ List.mem_cons_self) y hy
    · exact hc y hy

/-- Each unroll adds at most `S` elements, the length of the spine of a star body. -/
theorem Unr.length_le {P : RE α → Prop} {S : Nat}
    (hstar : ∀ a, P (.star a) → (∀ y ∈ spine a, P y) ∧ (spine a).length ≤ S)
    {u : Nat} {G c : List (RE α)} (h : Unr u G c) (hc : ∀ x ∈ c, P x) :
    G.length ≤ c.length + u * S := by
  induction h with
  | nil => exact Nat.zero_le _
  | skip _ _ ih =>
    have := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons]
    omega
  | take _ _ ih =>
    have := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons]
    omega
  | plus _ ih =>
    have := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons]
    omega
  | unroll a _ ih =>
    obtain ⟨hs, hl⟩ := hstar a (hc _ List.mem_cons_self)
    have := ih fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact hs y hy
      · exact hc y hy
    simp only [List.length_append, List.length_cons] at this ⊢
    rw [Nat.add_one_mul]
    omega

/-- `Fr r0 Q lo lim F`: `F` splits into frames at strictly increasing heights in
`[lo, lim)`. A frame at height `h` with `u` unrolls is read off the spine of a sub-term `g`
of `r0` with `g.height ≤ h` (`Unr`) and occupies the heights `h, …, h + u`; it may begin with
a head `d` whose union atoms are constants or split into frames below `h`. -/
inductive Fr (r0 : RE α) (Q : List α) : Nat → Nat → List (RE α) → Prop
  | nil (lo lim : Nat) : Fr r0 Q lo lim []
  | frame {lo lim h u : Nat} {g : RE α} {G F : List (RE α)} :
      lo ≤ h → h + u < lim → g ∈ r0.subterms → g.height ≤ h → Unr u G (spine g) →
      Fr r0 Q (h + u + 1) lim F → Fr r0 Q lo lim (G ++ F)
  | head {lo lim h u : Nat} {g d : RE α} {G F : List (RE α)} :
      lo ≤ h → h + u < lim → g ∈ r0.subterms → g.height ≤ h → Unr u G (spine g) →
      Fr r0 Q (h + u + 1) lim F →
      (∀ z ∈ flatU d, z ∉ fcList Q → Fr r0 Q 0 h (spine z)) →
      Fr r0 Q lo lim (d :: (G ++ F))

/-- A head below `h`: every union atom is a constant or splits into frames below `h`. -/
def HeadOK (r0 : RE α) (Q : List α) (h : Nat) (d : RE α) : Prop :=
  ∀ z ∈ flatU d, z ∉ fcList Q → Fr r0 Q 0 h (spine z)

/-- An atom good below `lim`: a constant, or its spine splits into frames below `lim`. -/
def GoodA (r0 : RE α) (Q : List α) (lim : Nat) (a : RE α) : Prop :=
  a ∈ fcList Q ∨ Fr r0 Q 0 lim (spine a)

theorem Fr.mono {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : Fr r0 Q lo lim F) {lim' : Nat} (hl : lim ≤ lim') : Fr r0 Q lo lim' F := by
  induction hF with
  | nil => exact .nil _ _
  | frame hlo hlt hg hgh hU _ ih => exact .frame hlo (by omega) hg hgh hU (ih hl)
  | head hlo hlt hg hgh hU _ hd ih _ => exact .head hlo (by omega) hg hgh hU (ih hl) hd

theorem HeadOK.mono {r0 : RE α} {Q : List α} {h h' : Nat} {d : RE α}
    (hd : HeadOK r0 Q h d) (hh : h ≤ h') : HeadOK r0 Q h' d :=
  fun z hz hc => (hd z hz hc).mono hh

theorem GoodA.mono {r0 : RE α} {Q : List α} {lim lim' : Nat} {a : RE α}
    (ha : GoodA r0 Q lim a) (hl : lim ≤ lim') : GoodA r0 Q lim' a :=
  ha.imp_right fun hF => hF.mono hl

/-- No frame fits below `lo`. -/
theorem Fr.eq_nil {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : Fr r0 Q lo lim F) (hl : lim ≤ lo) : F = [] := by
  cases hF with
  | nil => rfl
  | frame hlo hlt _ _ _ _ =>
    exfalso
    omega
  | head hlo hlt _ _ _ _ _ =>
    exfalso
    omega

/-- The elements of a split are sub-terms of `r0`, `Σ⁺`, or heads below `lim`. -/
theorem Fr.mem {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : Fr r0 Q lo lim F) :
    ∀ x ∈ F, x ∈ r0.subterms ∨ x = RE.dotPlus ∨ ∃ h, h < lim ∧ HeadOK r0 Q h x := by
  have hstar : ∀ a, RE.star a ∈ r0.subterms → ∀ y ∈ spine a, y ∈ r0.subterms :=
    fun _ ha _ hy => star_spine_subterms ha hy
  induction hF with
  | nil => intro _ hx; cases hx
  | frame _ _ hg _ hU _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hU.mem hstar (fun y hy => RE.subterms_trans hg (spine_subterms hy)) x hx).imp_right
        .inl
    · exact ih x hx
  | head _ hlt hg _ hU _ hd ih _ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (.inr ⟨_, by omega, hd⟩)
    · rcases List.mem_append.mp hx with hx | hx
      · exact (hU.mem hstar (fun y hy => RE.subterms_trans hg (spine_subterms hy)) x
          hx).imp_right .inl
      · exact ih x hx

/-- A split below `lim` has at most `lim - lo` frames of at most `r0.size + 1` elements per
occupied height. -/
theorem Fr.length_le {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : Fr r0 Q lo lim F) : F.length ≤ (lim - lo) * (r0.size + 1) := by
  have hstar : ∀ a, RE.star a ∈ r0.subterms →
      (∀ y ∈ spine a, y ∈ r0.subterms) ∧ (spine a).length ≤ r0.size := fun a ha =>
    ⟨fun _ hy => star_spine_subterms ha hy, Nat.le_trans (length_spine_le a)
      (RE.size_le_of_mem_subterms (RE.subterms_trans ha RE.mem_subterms_star))⟩
  have hframe : ∀ {g : RE α} {u : Nat} {G : List (RE α)}, g ∈ r0.subterms →
      Unr u G (spine g) → G.length ≤ r0.size + u * r0.size := by
    intro g u G hg hU
    have h1 := hU.length_le hstar fun y hy => RE.subterms_trans hg (spine_subterms hy)
    have h2 := Nat.le_trans (length_spine_le g) (RE.size_le_of_mem_subterms hg)
    omega
  induction hF with
  | nil => exact Nat.zero_le _
  | @frame lo lim h u _ _ _ hlo hlt hg _ hU _ ih =>
    have hG := hframe hg hU
    have e : lim - lo = (lim - (h + u + 1)) + (u + 1) + (h - lo) := by omega
    rw [List.length_append, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega
  | @head lo lim h u _ _ _ _ hlo hlt hg _ hU _ _ ih _ =>
    have hG := hframe hg hU
    have e : lim - lo = (lim - (h + u + 1)) + (u + 1) + (h - lo) := by omega
    rw [List.length_cons, List.length_append, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

end Frames

/-! ## Finiteness -/

section Fin
variable [DecidableEq α] [TotalOrder (RE α)]

theorem SSC_spine {r : RE α} (hr : r.SSC) {x : RE α} (hx : x ∈ spine r) : x.SSC := by
  induction r with
  | concat a b _ ihb =>
    rw [spine] at hx
    split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hr
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hr.1
      · exact ihb hr.2 hx
  | _ =>
    simp only [spine, List.mem_singleton] at hx
    subst hx
    exact hr

/-- The good states: in normal form, with every union atom good below `r0.height + 1`. -/
def Good (r0 : RE α) (Q : List α) (x : RE α) : Prop :=
  x.NF ∧ ∀ a ∈ flatU x, GoodA r0 Q (r0.height + 1) a

/-- The atoms with sorted chains that are good below `lim` are finitely many. -/
theorem finS_goodA (r0 : RE α) (Q : List α) (lim : Nat) :
    FinS (fun a : RE α => a.SSC ∧ GoodA r0 Q lim a) := by
  induction lim with
  | zero =>
    refine (FinS.ofList (fcList Q)).mono fun a ha => ?_
    rcases ha.2 with hc | hF
    · exact hc
    · exact absurd (hF.eq_nil (Nat.le_refl 0)) (spine_ne_nil a)
  | succ n ih =>
    have hH : FinS (fun d : RE α => d.SSC ∧ HeadOK r0 Q n d) := by
      refine FinS.image rebuildU (FinS.union (FinS.ofList (fcList Q)) ih).nodupLists ?_
      intro d hd
      refine ⟨flatU d, ⟨?_, fun z hz => ?_⟩, ?_⟩
      · rw [SSC_flatU hd.1]
        exact SSC_chainU_nodup hd.1
      · by_cases hc : z ∈ fcList Q
        · exact .inl hc
        · exact .inr ⟨flatU_P nodeClosed_SSC d hd.1 z hz, Or.inr (hd.2 z hz hc)⟩
      · rw [SSC_flatU hd.1]
        exact rebuildU_chainU d
    have hL := FinS.image rebuildC
      (FinS.lists (FinS.union (FinS.ofList (r0.subterms ++ [RE.dotPlus])) hH)
        ((n + 1) * (r0.size + 1)))
      (T := fun a : RE α => (spine a).length ≤ (n + 1) * (r0.size + 1) ∧
        ∀ x ∈ spine a, x ∈ r0.subterms ++ [RE.dotPlus] ∨ (x.SSC ∧ HeadOK r0 Q n x))
      fun a ha => ⟨spine a, ha, rebuildC_spine a⟩
    refine (FinS.union (FinS.ofList (fcList Q)) hL).mono fun a ha => ?_
    rcases ha.2 with hc | hF
    · exact .inl hc
    · refine .inr ⟨?_, fun x hx => ?_⟩
      · have := hF.length_le
        rwa [Nat.sub_zero] at this
      · rcases hF.mem x hx with hs | hp | ⟨h, hh, hok⟩
        · exact .inl (List.mem_append_left _ hs)
        · exact .inl (List.mem_append_right _ (List.mem_singleton.mpr hp))
        · exact .inr ⟨SSC_spine ha.1 hx, hok.mono (Nat.le_of_lt_succ hh)⟩

/-- The good states are finitely many. -/
theorem finS_good (r0 : RE α) (Q : List α) : FinS (Good r0 Q) := by
  refine FinS.image rebuildU (finS_goodA r0 Q (r0.height + 1)).nodupLists fun x hx => ?_
  have hs := hx.1.2
  refine ⟨flatU x, ⟨?_, fun a ha => ⟨flatU_P nodeClosed_SSC x hs a ha, hx.2 a ha⟩⟩, ?_⟩
  · rw [SSC_flatU hs]
    exact SSC_chainU_nodup hs
  · rw [SSC_flatU hs]
    exact rebuildU_chainU x

/-- A regex in normal form is good for itself: each union atom is one frame, read off its
own spine at its own height. -/
theorem good_self {r0 : RE α} (Q : List α) (h0 : r0.NF) : Good r0 Q r0 := by
  refine ⟨h0, fun a ha => Or.inr ?_⟩
  have hsub := flatU_subterms ha
  have hlt : a.height + 0 < r0.height + 1 := by
    have := RE.height_le_of_mem_subterms hsub
    omega
  have hF := Fr.frame (Q := Q) (lo := 0) (Nat.zero_le a.height) hlt hsub (Nat.le_refl _)
    (Unr.refl 0 (spine a)) (Fr.nil _ _)
  rwa [List.append_nil] at hF

end Fin

end Z3SeqProofs
