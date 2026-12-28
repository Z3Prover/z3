/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The array step is right: where the function symbols `sel` and `sto` satisfy the read-over-write
axioms (`ReadOverWrite`, the meaning of the asserted `Node.arr` the step names), a read of a
written array is the value written at its index and the array below at any other.
-/
import Z3Checker.Proof.Congr

namespace Z3Checker

/-- An `arr` node holds exactly where its two symbols satisfy read-over-write. -/
theorem holds_arr {g : Array Node} {n sel sto : Nat} (h : g[n]? = some (.arr sel sto))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    holds g ρ σ β φ n = true ↔ ReadOverWrite φ sel sto := by
  unfold holds
  rw [value]
  simp only [h]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Arguments that `argsDiff` accepts are not equal, as the two applications read them, in
every model of the premises. -/
theorem argsDiff_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ)) (na nb : Nat) :
    ∀ (xs ys : List Nat), argsDiff inf ps na nb xs ys = true →
      xs.map (fun a => if a < na then value g ρ σ β φ a else (0, false)) ≠
        ys.map (fun a => if a < nb then value g ρ σ β φ a else (0, false)) := by
  intro xs
  induction xs with
  | nil => intro ys h; simp [argsDiff] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [argsDiff] at h
    | cons y ys =>
      simp only [argsDiff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      intro heq
      simp only [List.map_cons, List.cons.injEq] at heq
      rcases h with ⟨⟨hx, hy⟩, hm⟩ | h
      · split at hm
        · rename_i lx ly hlx hly
          have hk := Bool.or_eq_true_iff.mp hm
          simp only [Option.bind_eq_some_iff] at hlx hly
          obtain ⟨ix, hix, hlx⟩ := hlx
          obtain ⟨iy, hiy, hly⟩ := hly
          have hxs : x < inf.size := (Array.getElem?_eq_some_iff.mp hix).1
          have hys : y < inf.size := (Array.getElem?_eq_some_iff.mp hiy).1
          have rx := hi.lin_eval x hxs lx (by rw [(Array.getElem?_eq_some_iff.mp hix).2]; exact hlx) ρ σ β φ
          have ry := hi.lin_eval y hys ly (by rw [(Array.getElem?_eq_some_iff.mp hiy).2]; exact hly) ρ σ β φ
          have hev : (normEq (lx.diff ly) false).evalWith (av g ρ σ β φ) β (holds g ρ σ β φ) (fun _ => false) = true := by
            rcases hk with hk | hk
            · rw [beq_iff_eq.mp hk]; rfl
            · obtain ⟨sub, hsub⟩ := hps _ (List.contains_iff_mem.mp hk)
              exact (KNode.evalWith_congr (av g ρ σ β φ) β _ (normEq (lx.diff ly) false) _ sub (by simp)).trans hsub
          rw [normEq_eval] at hev
          have h1 : (value g ρ σ β φ x).1 = (value g ρ σ β φ y).1 := by
            have := heq.1
            simp only [hx, hy, ↓reduceIte] at this
            rw [this]
          have h0 := (Frac.cmp_signs rx ry).2.2.1.mpr h1
          simp [h0] at hev
        · simp at hm
      · exact ih ys h heq.2

/-- A node that `intValued` accepts has an integer value. -/
theorem intValued_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {y : Nat}
    (h : intValued inf y = true) : ∃ z : Int, (value g ρ σ β φ y).1 = z := by
  unfold intValued at h
  split at h
  · rename_i l hl
    simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨iy, hiy, hly⟩ := hl
    have hys : y < inf.size := (Array.getElem?_eq_some_iff.mp hiy).1
    exact Frac.rep_int
      (hi.lin_eval y hys l (by rw [(Array.getElem?_eq_some_iff.mp hiy).2]; exact hly) ρ σ β φ) h
  · simp at h

/-- What `readOfStore` returns are the parts of a read of a written array. -/
theorem readOfStore_spec {g : Array Node} {sel sto x s a v : Nat} {isInt : Bool} {js is : List Nat}
    (h : readOfStore g sel sto x = some (isInt, s, js, a, is, v)) :
    ∃ xs ys, g[x]? = some (.app sel isInt xs) ∧ xs.toList = s :: js ∧ s < x ∧
      g[s]? = some (.app sto true ys) ∧ ys.toList = a :: (is ++ [v]) := by
  unfold readOfStore at h
  split at h
  · rename_i f i xs hx
    split at h
    · rename_i s' js' hxs
      split at h
      · rename_i f' ys hs
        split at h
        · rename_i a' rest hys
          split at h
          · rename_i v' hv
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨⟨rfl, rfl⟩, hlt⟩ := hc
              exact ⟨xs, ys, hx, hxs, hlt, hs, by
                obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp hv
                rw [hys]; simp⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- Sides that `readOk` accepts have one number in every model of the premises in which `sel`
and `sto` satisfy read-over-write. -/
theorem readOk_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true)
    {sel sto : Nat} (hrw : ReadOverWrite φ sel sto) {e x y : Nat} (hy : y < e)
    (h : readOk g inf tab ps ts sel sto e x y = true) :
    (value g ρ σ β φ x).1 = (value g ρ σ β φ y).1 := by
  unfold readOk at h
  split at h
  · rename_i isInt s js a is v hr
    obtain ⟨xs, ys, hx, hxs, hsx, hs, hys⟩ := readOfStore_spec hr
    have vx := value_app hx ρ σ β φ
    have vs := value_app hs ρ σ β φ
    rw [hxs] at vx
    rw [hys] at vs
    simp only [List.map_cons, List.map_append, List.map_nil, hsx, ↓reduceIte] at vx vs
    rw [vs] at vx
    have hax := hrw (if a < s then value g ρ σ β φ a else (0, false))
      (is.map fun a => if a < s then value g ρ σ β φ a else (0, false))
      (if v < s then value g ρ σ β φ v else (0, false))
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨hidx, hval⟩, hint⟩ := h1
      have e1 := argsEq_sound hg hi ρ σ β φ hps hts s x _ _ hidx
      have e2 := argsEq_sound hg hi ρ σ β φ hps hts e s _ _ hval
      simp only [List.map_cons, List.map_nil, hy, ↓reduceIte, List.cons.injEq, and_true] at e2
      rw [← e1, hax.1, ← e2] at vx
      rw [vx]
      cases isInt with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or] at hint
        obtain ⟨z, hz⟩ := intValued_sound hi ρ σ β φ hint
        simp [hz, Rat.floor_intCast]
    · split at h2
      · rename_i f2 isInt2 zs hgy
        split at h2
        · rename_i a2 js2 hzs
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨⟨⟨rfl, rfl⟩, harr⟩, hjs⟩, hdiff⟩ := h2
          have vy := value_app hgy ρ σ β φ
          rw [hzs] at vy
          simp only [List.map_cons] at vy
          have e1 := argsEq_sound hg hi ρ σ β φ hps hts y s _ _ harr
          have e2 := argsEq_sound hg hi ρ σ β φ hps hts y x _ _ hjs
          have d := argsDiff_sound hi ρ σ β φ hps s x _ _ hdiff
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e1
          rw [e1, e2] at vy
          rw [vx, vy, hax.2 _ (Ne.symm d)]
        · simp at h2
      · simp at h2
  · simp at h

/-- A literal that `storeLit` accepts holds in every model of the premises in which `sel` and
`sto` satisfy read-over-write. -/
theorem storeLit_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true)
    {sel sto : Nat} (hrw : ReadOverWrite φ sel sto) {l : Int}
    (h : storeLit g inf tab ps ts sel sto l = true) : litTrue (holds g ρ σ β φ) l = true := by
  simp only [storeLit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  split at h
  · rename_i a b he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    have hval : (value g ρ σ β φ a).1 = (value g ρ σ β φ b).1 := by
      rcases h with h | h
      · exact readOk_sound hg hi ρ σ β φ hps hts hrw hb h
      · exact (readOk_sound hg hi ρ σ β φ hps hts hrw ha h).symm
    simp only [litTrue, hl, decide_true, beq_true, holds]
    rw [value]
    simp only [he, ha, hb, ↓reduceIte, hval, decide_true]
  · simp at h

end Z3Checker
