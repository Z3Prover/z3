import Z3SeqProofs.Frames

/-
Finiteness of the cofactor closure, part 4: the refined frames invariant `FrP` and its
finiteness.

`Frames.lean` splits the spine of an atom into frames of strictly increasing height, each
optionally led by a head, a union whose atoms split into frames below the frame's height
(`Fr`). The derivative leaves unions in the middle of a spine that `Fr` does not cover: the
distribution `Σ*·(u₁|u₂) ↦ Σ*·u₁ | Σ*·u₂` of `appendFs`, and the derivative of a union
element, put a union between two frames, with nothing of its own frame after it. `FrP`
splits a spine into *blocks* of strictly increasing levels below `lim` (`FrB`), optionally
after one general head at the front:

* A frame block at level `h` with `u` unrolls is a prefix (`PreOK`: nothing, a constant, or
  `Σ*` then a constant) followed by a list read off the spine of a sub-term `g` of `r0` with
  `g.height ≤ h` (`Unr`, as in `Fr`). It occupies the levels `h, …, h + u`.
* A solo block at level `h` is a union `W` alone (or `Σ*` then `W`, the distribution that
  `appendFs` leaves blocked), whose atoms are all *flat* below `h` (`FlatA`: a constant, or
  one frame with a prefix read off a sub-term of height below `h`, without unrolls), or all
  start with `Σ*` and are flat or *nested* (`Nested`: `Σ*·V` with `V` a union of flat atoms
  below `h`) (`SoloOK`). It occupies the level `h`.
* A front head at level `h` is the first element: a regex whose union atoms are constants or
  split again below `h` (`HeadP`), followed by blocks at levels `≥ h`. It occupies no level.

An atom is good below `lim` if it is a constant or its spine has such a split (`GoodAP`), and
a state is good if it is in normal form and its union atoms are good below `r0.height + 1`
(`GoodP`). `FrP` neither contains nor is contained in `Fr`: heads occur only at the front, and
a front head shares no level with the blocks after it.

The good states are finitely many (`finS_goodP`), with no assumption on `Q` and none on the
depth of the states. The flat atoms are rebuilt (`rebuildC`) from lists of at most
`r0.size + 2` elements over the sub-terms of `r0` and the constants (`finS_flatA`), so the
nested atoms and the solo heads, rebuilt from duplicate-free union chains over them, are
finitely many at every level (`finS_nested`, `finS_solo`). A split below `lim` has at most
`lim * (r0.size + 2) + 1` elements (`FrP.length_le`), each a sub-term, a constant, a solo head
or a front head (`FrP.mem`), and the front heads below `lim` are rebuilt from atoms good below
`lim - 1`; so the good atoms are finitely many by induction on `lim` (`finS_goodAP`), as in
`finS_goodA`. The start state is good (`goodP_self`); that the good states are closed under
the cofactor targets is the next step.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-- A union node. -/
def RE.IsUnion (r : RE α) : Prop := ∃ a b, r = .union a b

theorem fullSeq_mem_fcList (Q : List α) : (RE.fullSeq : RE α) ∈ fcList Q :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem dotPlus_mem_fcList (Q : List α) : (RE.dotPlus : RE α) ∈ fcList Q :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## Blocks -/

/-- The prefix of a frame: nothing, a constant, or `Σ*` followed by a constant. -/
def PreOK (Q : List α) (P : List (RE α)) : Prop :=
  P = [] ∨ (∃ c ∈ fcList Q, P = [c]) ∨ ∃ c ∈ fcList Q, P = [RE.fullSeq, c]

theorem PreOK.nil (Q : List α) : PreOK Q ([] : List (RE α)) := .inl rfl

theorem PreOK.mem {Q : List α} {P : List (RE α)} (h : PreOK Q P) : ∀ x ∈ P, x ∈ fcList Q := by
  rcases h with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · intro _ hx
    cases hx
  · intro x hx
    rw [List.mem_singleton] at hx
    exact hx ▸ hc
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fullSeq_mem_fcList Q
    · rw [List.mem_singleton] at hx
      exact hx ▸ hc

theorem PreOK.length_le {Q : List α} {P : List (RE α)} (h : PreOK Q P) : P.length ≤ 2 := by
  rcases h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

section FramesP
variable [DecidableEq α]

/-- A flat atom below `h`: a constant, or a prefix followed by a list read off the spine of a
sub-term of `r0` of height below `h`, without unrolls. -/
def FlatA (r0 : RE α) (Q : List α) (h : Nat) (z : RE α) : Prop :=
  z ∈ fcList Q ∨ ∃ P G g, spine z = P ++ G ∧ PreOK Q P ∧ g ∈ r0.subterms ∧ g.height < h ∧
    Unr 0 G (spine g)

/-- A nested atom below `h`: `Σ*·V` with `V` a union of flat atoms below `h`. -/
def Nested (r0 : RE α) (Q : List α) (h : Nat) (x : RE α) : Prop :=
  ∃ V, spine x = [RE.fullSeq, V] ∧ V.IsUnion ∧ ∀ a ∈ flatU V, FlatA r0 Q h a

/-- A solo head at level `h`: a union whose atoms are all flat below `h`, or all start with
`Σ*` and are flat or nested below `h`. -/
def SoloOK (r0 : RE α) (Q : List α) (h : Nat) (W : RE α) : Prop :=
  W.IsUnion ∧ ((∀ a ∈ flatU W, FlatA r0 Q h a) ∨
    ∀ a ∈ flatU W, a.startsWithFs = true ∧ (FlatA r0 Q h a ∨ Nested r0 Q h a))

theorem FlatA.mono {r0 : RE α} {Q : List α} {h h' : Nat} {z : RE α} (hz : FlatA r0 Q h z)
    (hh : h ≤ h') : FlatA r0 Q h' z :=
  hz.imp_right fun ⟨P, G, g, he, hP, hg, hgh, hU⟩ => ⟨P, G, g, he, hP, hg, by omega, hU⟩

theorem Nested.mono {r0 : RE α} {Q : List α} {h h' : Nat} {x : RE α} (hx : Nested r0 Q h x)
    (hh : h ≤ h') : Nested r0 Q h' x :=
  let ⟨V, he, hV, ha⟩ := hx
  ⟨V, he, hV, fun a h => (ha a h).mono hh⟩

theorem SoloOK.mono {r0 : RE α} {Q : List α} {h h' : Nat} {W : RE α} (hW : SoloOK r0 Q h W)
    (hh : h ≤ h') : SoloOK r0 Q h' W :=
  ⟨hW.1, hW.2.imp (fun h1 a ha => (h1 a ha).mono hh)
    fun h2 a ha => ⟨(h2 a ha).1, (h2 a ha).2.imp (·.mono hh) (·.mono hh)⟩⟩

/-- `FrB r0 Q lo lim F`: `F` splits into blocks at strictly increasing levels in `[lo, lim)`:
frames (a prefix, then a list read off the spine of a sub-term `g` of `r0` with
`g.height ≤ h` and `u` unrolls, occupying the levels `h, …, h + u`) and solo heads (a union
`W` with `SoloOK`, or `Σ*` then `W`, occupying the level `h`). -/
inductive FrB (r0 : RE α) (Q : List α) : Nat → Nat → List (RE α) → Prop
  | nil (lo lim : Nat) : FrB r0 Q lo lim []
  | frame {lo lim h u : Nat} {g : RE α} {P G F : List (RE α)} :
      lo ≤ h → h + u < lim → g ∈ r0.subterms → g.height ≤ h → PreOK Q P →
      Unr u G (spine g) → FrB r0 Q (h + u + 1) lim F → FrB r0 Q lo lim (P ++ G ++ F)
  | solo {lo lim h : Nat} {W : RE α} {F : List (RE α)} :
      lo ≤ h → h < lim → SoloOK r0 Q h W → FrB r0 Q (h + 1) lim F →
      FrB r0 Q lo lim (W :: F)
  | soloFs {lo lim h : Nat} {W : RE α} {F : List (RE α)} :
      lo ≤ h → h < lim → SoloOK r0 Q h W → FrB r0 Q (h + 1) lim F →
      FrB r0 Q lo lim (RE.fullSeq :: W :: F)

/-- `FrP r0 Q lim F`: `F` splits into blocks below `lim`, optionally after a front head `d`
at a level `h < lim` whose union atoms are constants or split below `h`; the blocks after the
head are at levels `≥ h`. -/
inductive FrP (r0 : RE α) (Q : List α) : Nat → List (RE α) → Prop
  | body {lim : Nat} {F : List (RE α)} : FrB r0 Q 0 lim F → FrP r0 Q lim F
  | front {lim h : Nat} {d : RE α} {F : List (RE α)} :
      h < lim → (∀ z ∈ flatU d, z ∉ fcList Q → FrP r0 Q h (spine z)) →
      FrB r0 Q h lim F → FrP r0 Q lim (d :: F)

/-- A front head at level `h`: every union atom is a constant or splits below `h`. -/
def HeadP (r0 : RE α) (Q : List α) (h : Nat) (d : RE α) : Prop :=
  ∀ z ∈ flatU d, z ∉ fcList Q → FrP r0 Q h (spine z)

/-- An atom good below `lim`: a constant, or its spine splits below `lim`. -/
def GoodAP (r0 : RE α) (Q : List α) (lim : Nat) (a : RE α) : Prop :=
  a ∈ fcList Q ∨ FrP r0 Q lim (spine a)

theorem FrB.mono {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : FrB r0 Q lo lim F) {lim' : Nat} (hl : lim ≤ lim') : FrB r0 Q lo lim' F := by
  induction hF with
  | nil => exact .nil _ _
  | frame hlo hlt hg hgh hP hU _ ih => exact .frame hlo (by omega) hg hgh hP hU (ih hl)
  | solo hlo hlt hW _ ih => exact .solo hlo (by omega) hW (ih hl)
  | soloFs hlo hlt hW _ ih => exact .soloFs hlo (by omega) hW (ih hl)

/-- The lower bound of the levels may decrease. -/
theorem FrB.lower {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : FrB r0 Q lo lim F) {lo' : Nat} (hl : lo' ≤ lo) : FrB r0 Q lo' lim F := by
  cases hF with
  | nil => exact .nil _ _
  | frame hlo hlt hg hgh hP hU hF => exact .frame (by omega) hlt hg hgh hP hU hF
  | solo hlo hlt hW hF => exact .solo (by omega) hlt hW hF
  | soloFs hlo hlt hW hF => exact .soloFs (by omega) hlt hW hF

theorem FrP.mono {r0 : RE α} {Q : List α} {lim : Nat} {F : List (RE α)}
    (hF : FrP r0 Q lim F) {lim' : Nat} (hl : lim ≤ lim') : FrP r0 Q lim' F := by
  cases hF with
  | body hB => exact .body (hB.mono hl)
  | front hlt hd hB => exact .front (by omega) hd (hB.mono hl)

theorem HeadP.mono {r0 : RE α} {Q : List α} {h h' : Nat} {d : RE α}
    (hd : HeadP r0 Q h d) (hh : h ≤ h') : HeadP r0 Q h' d :=
  fun z hz hc => (hd z hz hc).mono hh

theorem GoodAP.mono {r0 : RE α} {Q : List α} {lim lim' : Nat} {a : RE α}
    (ha : GoodAP r0 Q lim a) (hl : lim ≤ lim') : GoodAP r0 Q lim' a :=
  ha.imp_right fun hF => hF.mono hl

/-- No block fits below `lo`. -/
theorem FrB.eq_nil {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : FrB r0 Q lo lim F) (hl : lim ≤ lo) : F = [] := by
  cases hF with
  | nil => rfl
  | frame hlo hlt _ _ _ _ _ =>
    exfalso
    omega
  | solo hlo hlt _ _ =>
    exfalso
    omega
  | soloFs hlo hlt _ _ =>
    exfalso
    omega

theorem FrP.eq_nil {r0 : RE α} {Q : List α} {F : List (RE α)} (hF : FrP r0 Q 0 F) :
    F = [] := by
  cases hF with
  | body hB => exact hB.eq_nil (Nat.le_refl 0)
  | front hlt _ _ => exact absurd hlt (Nat.not_lt_zero _)

/-- A flat atom below `h` is good below `h`: one frame at the height of its sub-term. -/
theorem FlatA.goodAP {r0 : RE α} {Q : List α} {h : Nat} {z : RE α} (hz : FlatA r0 Q h z) :
    GoodAP r0 Q h z := by
  rcases hz with hc | ⟨P, G, g, he, hP, hg, hgh, hU⟩
  · exact .inl hc
  · refine .inr (.body ?_)
    have hF := FrB.frame (r0 := r0) (lo := 0) (lim := h) (u := 0) (F := [])
      (Nat.zero_le g.height) (by omega) hg (Nat.le_refl _) hP hU (FrB.nil _ _)
    rwa [List.append_nil, ← he] at hF

/-! ## Elements and lengths -/

/-- The elements of a block split are sub-terms of `r0`, constants, or solo heads. -/
theorem FrB.mem {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : FrB r0 Q lo lim F) :
    ∀ x ∈ F, x ∈ r0.subterms ∨ x ∈ fcList Q ∨ SoloOK r0 Q lim x := by
  have hstar : ∀ a, RE.star a ∈ r0.subterms → ∀ y ∈ spine a, y ∈ r0.subterms :=
    fun _ ha _ hy => star_spine_subterms ha hy
  induction hF with
  | nil => intro _ hx; cases hx
  | frame _ _ hg _ hP hU _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inr (.inl (hP.mem x hx))
      · rcases hU.mem hstar (fun y hy => RE.subterms_trans hg (spine_subterms hy)) x hx with
          hs | rfl
        · exact .inl hs
        · exact .inr (.inl (dotPlus_mem_fcList Q))
    · exact ih x hx
  | solo _ hlt hW _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (.inr (hW.mono (Nat.le_of_lt hlt)))
    · exact ih x hx
  | soloFs _ hlt hW _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (.inl (fullSeq_mem_fcList Q))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inr (hW.mono (Nat.le_of_lt hlt)))
      · exact ih x hx

/-- The elements of a split are sub-terms of `r0`, constants, solo heads, or front heads. -/
theorem FrP.mem {r0 : RE α} {Q : List α} {lim : Nat} {F : List (RE α)}
    (hF : FrP r0 Q lim F) :
    ∀ x ∈ F, x ∈ r0.subterms ∨ x ∈ fcList Q ∨ SoloOK r0 Q lim x ∨
      ∃ h, h < lim ∧ HeadP r0 Q h x := by
  cases hF with
  | body hB => exact fun x hx => (hB.mem x hx).imp_right (·.imp_right .inl)
  | front hlt hd hB =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (.inr (.inr ⟨_, hlt, hd⟩))
    · exact (hB.mem x hx).imp_right (·.imp_right .inl)

/-- A block split has at most `r0.size + 2` elements per occupied level. -/
theorem FrB.length_le {r0 : RE α} {Q : List α} {lo lim : Nat} {F : List (RE α)}
    (hF : FrB r0 Q lo lim F) : F.length ≤ (lim - lo) * (r0.size + 2) := by
  have hstar : ∀ a, RE.star a ∈ r0.subterms →
      (∀ y ∈ spine a, y ∈ r0.subterms) ∧ (spine a).length ≤ r0.size := fun a ha =>
    ⟨fun _ hy => star_spine_subterms ha hy, Nat.le_trans (length_spine_le a)
      (RE.size_le_of_mem_subterms (RE.subterms_trans ha RE.mem_subterms_star))⟩
  induction hF with
  | nil => exact Nat.zero_le _
  | @frame lo lim h u g P G _ hlo hlt hg _ hP hU _ ih =>
    have h1 := hU.length_le hstar fun y hy => RE.subterms_trans hg (spine_subterms hy)
    have h2 := Nat.le_trans (length_spine_le g) (RE.size_le_of_mem_subterms hg)
    have h3 := hP.length_le
    have e : lim - lo = (lim - (h + u + 1)) + (u + 1) + (h - lo) := by omega
    rw [List.length_append, List.length_append, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at ih ⊢
    omega
  | @solo lo lim h _ _ hlo hlt _ _ ih =>
    have e : lim - lo = (lim - (h + 1)) + 1 + (h - lo) := by omega
    rw [List.length_cons, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at ih ⊢
    omega
  | @soloFs lo lim h _ _ hlo hlt _ _ ih =>
    have e : lim - lo = (lim - (h + 1)) + 1 + (h - lo) := by omega
    rw [List.length_cons, List.length_cons, e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at ih ⊢
    omega

theorem FrP.length_le {r0 : RE α} {Q : List α} {lim : Nat} {F : List (RE α)}
    (hF : FrP r0 Q lim F) : F.length ≤ lim * (r0.size + 2) + 1 := by
  cases hF with
  | body hB =>
    have := hB.length_le
    rw [Nat.sub_zero] at this
    omega
  | @front _ h _ _ _ _ hB =>
    have h1 := hB.length_le
    have h2 : (lim - h) * (r0.size + 2) ≤ lim * (r0.size + 2) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [List.length_cons]
    omega

end FramesP

/-! ## Finiteness -/

section FinP
variable [DecidableEq α] [TotalOrder (RE α)]

omit [TotalOrder (RE α)] in
/-- The flat atoms are finitely many: their spines are short lists over the sub-terms of `r0`
and the constants. -/
theorem finS_flatA (r0 : RE α) (Q : List α) (h : Nat) : FinS (FlatA r0 Q h) := by
  have hstar : ∀ a, RE.star a ∈ r0.subterms →
      (∀ y ∈ spine a, y ∈ r0.subterms) ∧ (spine a).length ≤ r0.size := fun a ha =>
    ⟨fun _ hy => star_spine_subterms ha hy, Nat.le_trans (length_spine_le a)
      (RE.size_le_of_mem_subterms (RE.subterms_trans ha RE.mem_subterms_star))⟩
  have hL := FinS.image rebuildC
    (FinS.lists (FinS.ofList (r0.subterms ++ fcList Q)) (r0.size + 2))
    (T := fun z : RE α => (spine z).length ≤ r0.size + 2 ∧
      ∀ x ∈ spine z, x ∈ r0.subterms ++ fcList Q)
    fun z hz => ⟨spine z, hz, rebuildC_spine z⟩
  refine (FinS.union (FinS.ofList (fcList Q)) hL).mono fun z hz => ?_
  rcases hz with hc | ⟨P, G, g, he, hP, hg, _, hU⟩
  · exact .inl hc
  · have hc : ∀ y ∈ spine g, y ∈ r0.subterms := fun y hy => RE.subterms_trans hg (spine_subterms hy)
    refine .inr ⟨?_, fun x hx => ?_⟩
    · have h1 := hU.length_le hstar hc
      have h2 := Nat.le_trans (length_spine_le g) (RE.size_le_of_mem_subterms hg)
      have h3 := hP.length_le
      rw [he, List.length_append]
      rw [Nat.zero_mul, Nat.add_zero] at h1
      omega
    · rw [he] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (hP.mem x hx)
      · rcases hU.mem (fun a ha => (hstar a ha).1) hc x hx with hs | rfl
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ (dotPlus_mem_fcList Q)

/-- The nested atoms with sorted chains are finitely many at every level. -/
theorem finS_nested (r0 : RE α) (Q : List α) (h : Nat) :
    FinS (fun x : RE α => x.SSC ∧ Nested r0 Q h x) := by
  refine FinS.image (fun l => rebuildC [RE.fullSeq, rebuildU l])
    (finS_flatA r0 Q h).nodupLists ?_
  rintro x ⟨hs, V, he, _, hV⟩
  have hVs : V.SSC :=
    SSC_spine hs (by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨flatU V, ⟨?_, hV⟩, ?_⟩
  · rw [SSC_flatU hVs]
    exact SSC_chainU_nodup hVs
  · show rebuildC [RE.fullSeq, rebuildU (flatU V)] = x
    rw [SSC_flatU hVs, rebuildU_chainU, ← he, rebuildC_spine]

/-- The solo heads with sorted chains are finitely many at every level. -/
theorem finS_solo (r0 : RE α) (Q : List α) (h : Nat) :
    FinS (fun W : RE α => W.SSC ∧ SoloOK r0 Q h W) := by
  refine FinS.image rebuildU
    (FinS.union (finS_flatA r0 Q h) (finS_nested r0 Q h)).nodupLists ?_
  rintro W ⟨hs, _, hW⟩
  refine ⟨flatU W, ⟨?_, fun a ha => ?_⟩, ?_⟩
  · rw [SSC_flatU hs]
    exact SSC_chainU_nodup hs
  · have has : a.SSC := flatU_P nodeClosed_SSC W hs a ha
    rcases hW with hW | hW
    · exact .inl (hW a ha)
    · exact (hW a ha).2.imp id fun hn => ⟨has, hn⟩
  · rw [SSC_flatU hs]
    exact rebuildU_chainU W

/-- The good states: in normal form, with every union atom good below `r0.height + 1`. -/
def GoodP (r0 : RE α) (Q : List α) (x : RE α) : Prop :=
  x.NF ∧ ∀ a ∈ flatU x, GoodAP r0 Q (r0.height + 1) a

/-- The atoms with sorted chains that are good below `lim` are finitely many. -/
theorem finS_goodAP (r0 : RE α) (Q : List α) (lim : Nat) :
    FinS (fun a : RE α => a.SSC ∧ GoodAP r0 Q lim a) := by
  induction lim with
  | zero =>
    refine (FinS.ofList (fcList Q)).mono fun a ha => ?_
    rcases ha.2 with hc | hF
    · exact hc
    · exact absurd hF.eq_nil (spine_ne_nil a)
  | succ n ih =>
    have hH : FinS (fun d : RE α => d.SSC ∧ HeadP r0 Q n d) := by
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
    have hE := FinS.union
      (FinS.union (FinS.ofList (r0.subterms ++ fcList Q)) (finS_solo r0 Q (n + 1))) hH
    have hL := FinS.image rebuildC (FinS.lists hE ((n + 1) * (r0.size + 2) + 1))
      (T := fun a : RE α => (spine a).length ≤ (n + 1) * (r0.size + 2) + 1 ∧
        ∀ x ∈ spine a, (x ∈ r0.subterms ++ fcList Q ∨ (x.SSC ∧ SoloOK r0 Q (n + 1) x)) ∨
          (x.SSC ∧ HeadP r0 Q n x))
      fun a ha => ⟨spine a, ha, rebuildC_spine a⟩
    refine (FinS.union (FinS.ofList (fcList Q)) hL).mono fun a ha => ?_
    rcases ha.2 with hc | hF
    · exact .inl hc
    · refine .inr ⟨hF.length_le, fun x hx => ?_⟩
      have hxs := SSC_spine ha.1 hx
      rcases hF.mem x hx with hs | hc | hW | ⟨h, hh, hok⟩
      · exact .inl (.inl (List.mem_append_left _ hs))
      · exact .inl (.inl (List.mem_append_right _ hc))
      · exact .inl (.inr ⟨hxs, hW⟩)
      · exact .inr ⟨hxs, hok.mono (Nat.le_of_lt_succ hh)⟩

/-- The good states are finitely many. -/
theorem finS_goodP (r0 : RE α) (Q : List α) : FinS (GoodP r0 Q) := by
  refine FinS.image rebuildU (finS_goodAP r0 Q (r0.height + 1)).nodupLists fun x hx => ?_
  have hs := hx.1.2
  refine ⟨flatU x, ⟨?_, fun a ha => ⟨flatU_P nodeClosed_SSC x hs a ha, hx.2 a ha⟩⟩, ?_⟩
  · rw [SSC_flatU hs]
    exact SSC_chainU_nodup hs
  · rw [SSC_flatU hs]
    exact rebuildU_chainU x

/-- A regex in normal form is good for itself: each union atom is one frame, read off its own
spine at its own height. -/
theorem goodP_self {r0 : RE α} (Q : List α) (h0 : r0.NF) : GoodP r0 Q r0 := by
  refine ⟨h0, fun a ha => Or.inr (.body ?_)⟩
  have hsub := flatU_subterms ha
  have hlt : a.height + 0 < r0.height + 1 := by
    have := RE.height_le_of_mem_subterms hsub
    omega
  have hF := FrB.frame (r0 := r0) (lo := 0) (F := []) (Nat.zero_le a.height) hlt hsub
    (Nat.le_refl _) (PreOK.nil Q) (Unr.refl 0 (spine a)) (FrB.nil _ _)
  rwa [List.nil_append, List.append_nil] at hF

end FinP

end Z3SeqProofs
