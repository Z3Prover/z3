/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The congruence step is right: two applications of one function symbol to arguments that are
equal under the premises have one value.
-/
import Z3Checker.Proof.Rup
import Z3Checker.Proof.Node

namespace Z3Checker

/-- The number part of the value of a formula node that is not an `ite` is 0. -/
theorem isProp_fst {g : Array Node} {n : Nat} {node : Node} (h : g[n]? = some node)
    (hp : node.isProp = true) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    (value g ρ σ β φ n).1 = 0 := by
  cases node <;> simp [Node.isProp] at hp <;> rw [value] <;> simp only [h]

/-- A key that `keyTrue` accepts is true where the keys `ts` are. -/
theorem keyTrue_sound {tab : Tab} {ts : List Nat} (ν : IVal) (β nv : Nat → Bool)
    (hts : ∀ k ∈ ts, keyEval tab.nodes ν β nv k = true) {k : Nat} (h : keyTrue tab ts k = true) :
    keyEval tab.nodes ν β nv k = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [keyEval_unfold, beq_iff_eq.mp h]; rfl
  · exact hts k (List.contains_iff_mem.mp h)

/-- Formula nodes that `propsEq` accepts have one value where the keys `ts` are true. -/
theorem propsEq_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ts : List Nat}
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true) {x y : Nat}
    (h : propsEq g inf tab ts x y = true) : value g ρ σ β φ x = value g ρ σ β φ y := by
  unfold propsEq at h
  split at h
  · rename_i nx ny ix iy hnx hny hix hiy
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpx, hpy⟩, hk⟩ := h
    have hxs : x < inf.size := (Array.getElem?_eq_some_iff.mp hix).1
    have hys : y < inf.size := (Array.getElem?_eq_some_iff.mp hiy).1
    have kx := hi.key_eval x hxs ρ σ β φ
    have ky := hi.key_eval y hys ρ σ β φ
    have lx := hi.key_lt x hxs
    have ly := hi.key_lt y hys
    rw [(Array.getElem?_eq_some_iff.mp hix).2] at kx lx
    rw [(Array.getElem?_eq_some_iff.mp hiy).2] at ky ly
    have hh : holds g ρ σ β φ x = holds g ρ σ β φ y := by
      rw [← kx, ← ky]
      rcases hk with (hk | hk) | hk
      · rw [hk]
      · rw [keyTrue_sound _ β _ hts hk.1, keyTrue_sound _ β _ hts hk.2]
      · have ex := hg.neg_eval (av g ρ σ β φ) β (holds g ρ σ β φ) ix.key lx
        have ey := hg.neg_eval (av g ρ σ β φ) β (holds g ρ σ β φ) iy.key ly
        rw [keyTrue_sound _ β _ hts hk.1] at ex
        rw [keyTrue_sound _ β _ hts hk.2] at ey
        rw [show keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) ix.key = false by simpa using ex.symm,
          show keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) iy.key = false by simpa using ey.symm]
    exact Prod.ext ((isProp_fst hnx hpx ρ σ β φ).trans (isProp_fst hny hpy ρ σ β φ).symm) hh
  · simp at h

theorem iteBranch_sound (g : Array Node) (n : Nat)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    value g ρ σ β φ n = value g ρ σ β φ (iteBranch g n) := by
  unfold iteBranch
  split
  · rename_i m hn
    split
    · rename_i p hm
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hmn, hpm⟩, hp⟩ := h
        cases he : g[p]? with
        | none => simp [he] at hp
        | some node =>
          simp only [he, Option.any_some] at hp
          have hnot (a b : Nat) (hab : b < a) (ha : g[a]? = some (.not b)) :
              value g ρ σ β φ a = (0, !(value g ρ σ β φ b).2) := by
            rw [value]
            simp [ha, hab]
          rw [hnot n m hmn hn, hnot m p hpm hm]
          exact Prod.ext (isProp_fst he hp ρ σ β φ).symm (by simp)
      · rfl
    · rfl
  · rfl

/-- The spelling denotes the original `ite` value, including any numeric component. -/
theorem iteSpelling_sound {g : Array Node} {n c a b : Nat}
    (h : iteSpelling g n = some (c, a, b))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    value g ρ σ β φ n =
      if (value g ρ σ β φ c).2 = true then value g ρ σ β φ a else value g ρ σ β φ b := by
  unfold iteSpelling at h
  split at h
  · rename_i guard yes no hn
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨hc, ha⟩, hb⟩ := hb
      rw [value_ite hn]
      simp only [hc, ha, hb, ↓reduceIte]
      split at h
      · rename_i p hp
        split at h
        · rename_i hpc
          cases h
          have hnot : (value g ρ σ β φ guard).2 = !(value g ρ σ β φ c).2 := by
            rw [value]
            simp [hp, hpc]
          rw [hnot, ← iteBranch_sound g yes ρ σ β φ, ← iteBranch_sound g no ρ σ β φ]
          cases (value g ρ σ β φ c).2 <;> rfl
        · simp at h
      · cases h
        rw [← iteBranch_sound g yes ρ σ β φ, ← iteBranch_sound g no ρ σ β φ]
    · simp at h
  · simp at h

theorem iteArgsEq_sound {g : Array Node} {x y : Nat} (h : iteArgsEq g x y = true)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    value g ρ σ β φ x = value g ρ σ β φ y := by
  unfold iteArgsEq at h
  split at h
  · rename_i s hx
    obtain ⟨c, a, b⟩ := s
    rw [iteSpelling_sound hx ρ σ β φ, iteSpelling_sound (beq_iff_eq.mp h) ρ σ β φ]
  · simp at h

/-- Arguments that `argsEq` accepts have equal values, as the two applications read them, in
every model of the premises. -/
theorem argsEq_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true) (na nb : Nat) :
    ∀ (xs ys : List Nat), argsEq g inf tab ps ts na nb xs ys = true →
      xs.map (fun a => if a < na then value g ρ σ β φ a else (0, false)) =
        ys.map (fun a => if a < nb then value g ρ σ β φ a else (0, false)) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => rfl
    | cons y ys => simp [argsEq] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [argsEq] at h
    | cons y ys =>
      simp only [argsEq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hx, hy⟩, hxy⟩, hrest⟩ := h
      simp only [List.map_cons, hx, hy, ↓reduceIte, ih ys hrest, List.cons.injEq, and_true]
      rcases Bool.or_eq_true_iff.mp hxy with he | hm
      · rw [beq_iff_eq.mp he]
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
          have hev : (normEq (lx.diff ly) true).evalWith (av g ρ σ β φ) β (holds g ρ σ β φ) (fun _ => false) = true := by
            rcases hk with hk | hk
            · rw [beq_iff_eq.mp hk]; rfl
            · obtain ⟨sub, hsub⟩ := hps _ (List.contains_iff_mem.mp hk)
              exact (KNode.evalWith_congr (av g ρ σ β φ) β _ (normEq (lx.diff ly) true) _ sub (by simp)).trans hsub
          rw [normEq_eval] at hev
          have h1 : (value g ρ σ β φ x).1 = (value g ρ σ β φ y).1 :=
            (Frac.cmp_signs rx ry).2.2.1.mp (by simpa using hev)
          exact Prod.ext h1 ((hi.lin_snd x hxs lx (by rw [(Array.getElem?_eq_some_iff.mp hix).2]; exact hlx) ρ σ β φ).trans
            (hi.lin_snd y hys ly (by rw [(Array.getElem?_eq_some_iff.mp hiy).2]; exact hly) ρ σ β φ).symm)
        · rcases Bool.or_eq_true_iff.mp hm with hp | hs
          · exact propsEq_sound hg hi ρ σ β φ hts hp
          · exact iteArgsEq_sound hs ρ σ β φ

/-- A conclusion that `congrLit` accepts holds in every model of the premises. -/
theorem congrLit_sound {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf)
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) {ps : List KNode} {ts : List Nat}
    (hps : ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ))
    (hts : ∀ k ∈ ts, keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = true) {l : Int}
    (h : congrLit g inf tab ps ts l = true) : litTrue (holds g ρ σ β φ) l = true := by
  simp only [congrLit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  split at h
  · rename_i a b he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    split at h
    · rename_i f i xs f' i' ys hga hgb
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hargs⟩ := h
      have hval : value g ρ σ β φ a = value g ρ σ β φ b := by
        rw [value_app hga, value_app hgb, argsEq_sound hg hi ρ σ β φ hps hts a b _ _ hargs]
      simp only [litTrue, hl, decide_true, beq_true, holds]
      rw [value]
      simp only [he, ha, hb, ↓reduceIte, hval, decide_true]
    · simp at h
  · simp at h

end Z3Checker
