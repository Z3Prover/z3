/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

Evaluation of linear forms and fractions over the rationals, the normal forms of comparisons,
and soundness of the Farkas and split checks.
-/
import Z3Checker.Check

namespace Z3Checker

/-- A valuation of linear-form variables whose even variables are integers. -/
structure IVal where
  f : Nat → Rat
  int : ∀ v, v % 2 = 0 → ∃ z : Int, f v = z

instance : CoeFun IVal (fun _ => Nat → Rat) := ⟨IVal.f⟩

/-! ## Signs -/

theorem pos_mul_sign {k : Rat} (hk : 0 < k) (z : Rat) :
    (k * z ≤ 0 ↔ z ≤ 0) ∧ (k * z < 0 ↔ z < 0) ∧ (k * z = 0 ↔ z = 0) := by
  rcases (show z < 0 ∨ z = 0 ∨ 0 < z by grind) with h | h | h
  · have : k * z < k * 0 := Rat.mul_lt_mul_of_pos_left h hk
    rw [Rat.mul_zero] at this
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro _ <;> grind
  · subst h; simp
  · have : 0 < k * z := Rat.mul_pos hk h
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro _ <;> grind

theorem intCast_lt_iff_add_one_le (z : Int) : (z : Rat) < 0 ↔ (z : Rat) + 1 ≤ 0 := by
  constructor <;> intro h
  · have : z < 0 := by exact_mod_cast h
    have : z + 1 ≤ 0 := by omega
    exact_mod_cast this
  · have : z + 1 ≤ 0 := by exact_mod_cast h
    have : z < 0 := by omega
    exact_mod_cast this

theorem den_mul_self (k : Rat) : (k.den : Rat) * k = k.num := by
  have hk : k = (k.num : Rat) / (k.den : Rat) := by
    conv => lhs; rw [← Rat.num_divInt_den k]
    rw [Rat.divInt_eq_div]; rfl
  have hd : (k.den : Rat) ≠ 0 := by
    have := Rat.den_pos k
    intro h; have : k.den = 0 := by exact_mod_cast h
    omega
  have := Rat.div_mul_cancel (a := (k.num : Rat)) hd
  rw [← hk] at this; rw [Rat.mul_comm]; exact this

namespace Lin

@[simp] theorem evalC_nil (ν : Nat → Rat) : evalC ν [] = 0 := rfl
@[simp] theorem evalC_cons (ν : Nat → Rat) (v : Nat) (c : Int) (t : List (Nat × Int)) :
    evalC ν ((v, c) :: t) = (c : Rat) * ν v + evalC ν t := rfl

theorem evalC_mergeC (ν : Nat → Rat) (a b : List (Nat × Int)) :
    evalC ν (mergeC a b) = evalC ν a + evalC ν b := by
  fun_induction mergeC a b
  all_goals simp only [evalC, *]
  all_goals try grind
  rename_i v c _ w d _ h1 h2 h _
  have hvw : v = w := by omega
  subst hvw
  have : (c : Rat) + (d : Rat) = 0 := by exact_mod_cast h
  grind

theorem evalC_scaleC (ν : Nat → Rat) (k : Int) (l : List (Nat × Int)) :
    evalC ν (scaleC k l) = (k : Rat) * evalC ν l := by
  unfold scaleC
  split
  · simp_all
  · induction l with
    | nil => simp
    | cons p t ih => obtain ⟨v, c⟩ := p; simp [ih]; push_cast; grind

@[simp] theorem eval_add (ν : Nat → Rat) (a b : Lin) : (a.add b).eval ν = a.eval ν + b.eval ν := by
  simp [add, eval, evalC_mergeC]; push_cast; grind
@[simp] theorem eval_smul (ν : Nat → Rat) (k : Int) (a : Lin) :
    (a.smul k).eval ν = (k : Rat) * a.eval ν := by
  simp [smul, eval, evalC_scaleC]; push_cast; grind
@[simp] theorem eval_neg (ν : Nat → Rat) (a : Lin) : a.neg.eval ν = - a.eval ν := by
  simp [neg]; grind
@[simp] theorem eval_addConst (ν : Nat → Rat) (a : Lin) (k : Int) :
    (a.addConst k).eval ν = a.eval ν + (k : Rat) := by
  simp [addConst, eval]; push_cast; grind
@[simp] theorem eval_var (ν : Nat → Rat) (v : Nat) : (var v).eval ν = ν v := by simp [var, eval]; grind
@[simp] theorem eval_num (ν : Nat → Rat) (k : Int) : (num k).eval ν = (k : Rat) := by simp [num, eval]; grind
@[simp] theorem eval_sub (ν : Nat → Rat) (a b : Lin) : (a.sub b).eval ν = a.eval ν - b.eval ν := by
  simp [sub]; grind

theorem eval_of_coefs_nil (ν : Nat → Rat) (a : Lin) (h : a.coefs = []) : a.eval ν = (a.const : Rat) := by
  simp [eval, h]; grind

/-- Reducing multiplies the value by a positive number. -/
theorem eval_reduce (ν : Nat → Rat) (l : Lin) : ∃ g : Rat, 0 < g ∧ l.eval ν = g * l.reduce.eval ν := by
  unfold reduce
  dsimp only
  split
  · exact ⟨1, by decide, by simp⟩
  · rename_i hg
    split
    · rename_i h
      refine ⟨((l.content : Int) : Rat), ?_, ?_⟩
      · have : (0 : Int) < (l.content : Int) := by omega
        exact_mod_cast this
      · conv => lhs; rw [← (beq_iff_eq.mp h)]
        rw [eval_smul]
    · exact ⟨1, by decide, by simp⟩

theorem reduce_le (ν : Nat → Rat) (l : Lin) : l.reduce.eval ν ≤ 0 ↔ l.eval ν ≤ 0 := by
  obtain ⟨g, hg, h⟩ := eval_reduce ν l; rw [h]; exact ((pos_mul_sign hg _).1).symm
theorem reduce_lt (ν : Nat → Rat) (l : Lin) : l.reduce.eval ν < 0 ↔ l.eval ν < 0 := by
  obtain ⟨g, hg, h⟩ := eval_reduce ν l; rw [h]; exact ((pos_mul_sign hg _).2.1).symm
theorem reduce_eq (ν : Nat → Rat) (l : Lin) : l.reduce.eval ν = 0 ↔ l.eval ν = 0 := by
  obtain ⟨g, hg, h⟩ := eval_reduce ν l; rw [h]; exact ((pos_mul_sign hg _).2.2).symm

/-- An integer-valued form has an integer value. -/
theorem evalC_int (ν : IVal) : ∀ (l : List (Nat × Int)), l.all (fun p => p.1 % 2 == 0) = true →
    ∃ z : Int, evalC ν l = z := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp⟩
  | cons p t ih =>
    obtain ⟨v, c⟩ := p
    intro h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨zv, hv⟩ := ν.int v h.1
    obtain ⟨zt, ht⟩ := ih h.2
    refine ⟨c * zv + zt, ?_⟩
    simp only [evalC_cons, ht]
    rw [show ν v = ν.f v from rfl, hv]; push_cast; rfl

theorem eval_int (ν : IVal) (l : Lin) (h : l.isInt = true) : ∃ z : Int, l.eval ν = z := by
  obtain ⟨z, hz⟩ := evalC_int ν l.coefs h
  exact ⟨z + l.const, by simp [eval, hz]⟩

/-- The coefficients of an integer-valued form are `g` times a list with an integer value. -/
theorem intContent_spec (ν : IVal) {l : Lin} {g : Int} {q : List (Nat × Int)}
    (h : l.intContent = some (g, q)) :
    0 < g ∧ ∃ z : Int, evalC ν q = z ∧ evalC ν l.coefs = (g : Rat) * z := by
  unfold intContent at h
  dsimp only at h
  generalize ((l.coefs.foldl (fun g p => Nat.gcd g p.2.natAbs) 0 : Nat) : Int) = g' at h
  split at h
  · simp at h
  · rename_i hg
    split at h
    · rename_i hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
      have hint : (l.coefs.map (fun p => (p.1, p.2 / g'))).all (fun p => p.1 % 2 == 0) = true := by
        rw [List.all_map]; exact hg.2
      obtain ⟨z, hz⟩ := evalC_int ν _ hint
      refine ⟨by omega, z, hz, ?_⟩
      rw [← beq_iff_eq.mp hq, evalC_scaleC, hz]
    · simp at h

/-- Dividing `g * z + k ≤ 0` by `g > 0` over the integers: the constant is rounded up. -/
theorem int_ceil_le {g c k z : Int} (hg : 0 < g) (h1 : g * (c - 1) < k) (h2 : k ≤ g * c) :
    z + c ≤ 0 ↔ g * z + k ≤ 0 := by
  rw [Int.mul_sub, Int.mul_one] at h1
  constructor
  · intro h
    have := Int.mul_nonneg (Int.le_of_lt hg) (show 0 ≤ -(z + c) by omega)
    rw [Int.mul_neg, Int.mul_add] at this
    omega
  · intro h
    apply Classical.byContradiction
    intro hn
    have := Int.mul_nonneg (Int.le_of_lt hg) (show 0 ≤ z + c - 1 by omega)
    rw [Int.mul_sub, Int.mul_add, Int.mul_one] at this
    omega

/-- Tightening keeps the sign of a form at every valuation whose even variables are integers. -/
theorem tighten_le (ν : IVal) (l : Lin) : l.tighten.eval ν ≤ 0 ↔ l.eval ν ≤ 0 := by
  unfold tighten
  split
  · exact Iff.rfl
  · rename_i g q h
    dsimp only
    split
    · rename_i hc
      obtain ⟨hg, z, hz, hl⟩ := intContent_spec ν h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      generalize -(-l.const / g) = c at hc
      simp only [eval, hz, hl]
      have := int_ceil_le (z := z) hg hc.1 hc.2
      exact_mod_cast this
    · exact Iff.rfl

/-- A form the gcd test refutes is zero at no valuation whose even variables are integers. -/
theorem noIntRoot_ne (ν : IVal) (l : Lin) (h : l.noIntRoot = true) : l.eval ν ≠ 0 := by
  unfold noIntRoot at h
  split at h
  · simp at h
  · rename_i g q hc
    obtain ⟨_, z, _, hl⟩ := intContent_spec ν hc
    intro e
    simp only [eval, hl] at e
    have e' : g * z + l.const = 0 := by exact_mod_cast e
    have : l.const = g * (-z) := by rw [Int.mul_neg]; omega
    rw [this, Int.mul_emod_right] at h
    simp at h

end Lin

/-! ## Fractions -/

namespace Frac

/-- `f` represents the number `x`: a positive denominator, and `lin = den * x`. -/
def Rep (ν : Nat → Rat) (f : Frac) (x : Rat) : Prop := 0 < f.den ∧ f.lin.eval ν = (f.den : Rat) * x

theorem rep_var (ν : Nat → Rat) (v : Nat) : (var v).Rep ν (ν v) := ⟨Nat.one_pos, by simp [var]⟩

theorem rep_num (ν : Nat → Rat) (k : Rat) : (num k).Rep ν k :=
  ⟨Rat.den_pos k, by simp [num, den_mul_self]⟩

theorem rep_neg {ν : Nat → Rat} {a : Frac} {x : Rat} (h : a.Rep ν x) : a.neg.Rep ν (-x) :=
  ⟨h.1, by simp [neg, h.2]; grind⟩

theorem rep_add {ν : Nat → Rat} {a b : Frac} {x y : Rat} (ha : a.Rep ν x) (hb : b.Rep ν y) :
    (a.add b).Rep ν (x + y) := by
  unfold add
  split
  · rename_i h
    refine ⟨ha.1, ?_⟩
    simp [ha.2, hb.2, h]; grind
  · refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
    simp [ha.2, hb.2]; push_cast; grind

theorem rep_sub {ν : Nat → Rat} {a b : Frac} {x y : Rat} (ha : a.Rep ν x) (hb : b.Rep ν y) :
    (a.sub b).Rep ν (x - y) := by
  have := rep_add ha (rep_neg hb)
  rw [show x - y = x + -y by grind]; exact this

theorem rep_smul {ν : Nat → Rat} {a : Frac} {x : Rat} (k : Rat) (ha : a.Rep ν x) :
    (a.smul k).Rep ν (k * x) := by
  refine ⟨Nat.mul_pos ha.1 (Rat.den_pos k), ?_⟩
  simp only [smul, Lin.eval_smul, ha.2]
  rw [← den_mul_self k]; push_cast; grind

theorem diff_eval {ν : Nat → Rat} {a b : Frac} {x y : Rat} (ha : a.Rep ν x) (hb : b.Rep ν y) :
    (a.diff b).eval ν = ((a.den : Rat) * (b.den : Rat)) * (x - y) := by
  simp [diff, ha.2, hb.2]; push_cast; grind

theorem diff_pos {a b : Frac} {ν : Nat → Rat} {x y : Rat} (ha : a.Rep ν x) (hb : b.Rep ν y) :
    (0 : Rat) < (a.den : Rat) * (b.den : Rat) := by
  have : 0 < a.den * b.den := Nat.mul_pos ha.1 hb.1
  have : (0 : Rat) < ((a.den * b.den : Nat) : Rat) := by exact_mod_cast this
  push_cast at this; exact this

theorem Rep.congr {ν : Nat → Rat} {f : Frac} {x y : Rat} (h : f.Rep ν x) (e : x = y) : f.Rep ν y :=
  e ▸ h

/-- The number a fraction denotes. -/
def val (ν : Nat → Rat) (f : Frac) : Rat := f.lin.eval ν / (f.den : Rat)

theorem den_ne {f : Frac} (h : 0 < f.den) : (f.den : Rat) ≠ 0 := by
  intro e; have : f.den = 0 := by exact_mod_cast e
  omega

theorem rep_self (ν : Nat → Rat) {f : Frac} (h : 0 < f.den) : f.Rep ν (f.val ν) := by
  refine ⟨h, ?_⟩
  have := Rat.div_mul_cancel (a := f.lin.eval ν) (den_ne h)
  unfold val; rw [Rat.mul_comm]; exact this.symm

theorem rep_val {ν : Nat → Rat} {f : Frac} {x : Rat} (h : f.Rep ν x) : f.val ν = x := by
  unfold val; rw [h.2, Rat.mul_comm]; exact Rat.mul_div_cancel (den_ne h.1)

/-- The normal forms of a comparison of two fractions have the comparison's sign. -/
theorem cmp_signs {ν : Nat → Rat} {a b : Frac} {x y : Rat} (ha : a.Rep ν x) (hb : b.Rep ν y) :
    ((a.diff b).eval ν ≤ 0 ↔ x ≤ y) ∧ ((a.diff b).eval ν < 0 ↔ x < y) ∧
    ((a.diff b).eval ν = 0 ↔ x = y) ∧ ((a.diff b).neg.eval ν ≤ 0 ↔ y ≤ x) ∧
    ((a.diff b).neg.eval ν < 0 ↔ y < x) := by
  have s := pos_mul_sign (diff_pos ha hb) (x - y)
  have s' := pos_mul_sign (diff_pos ha hb) (y - x)
  have e : ((a.den : Rat) * (b.den : Rat)) * (y - x) = -(((a.den : Rat) * (b.den : Rat)) * (x - y)) := by
    grind
  simp only [Lin.eval_neg, diff_eval ha hb]
  rw [e] at s'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [s.1]; grind
  · rw [s.2.1]; grind
  · rw [s.2.2]; grind
  · rw [s'.1]; grind
  · rw [s'.2.1]; grind

theorem rep_int {ν : IVal} {f : Frac} {x : Rat} (h : f.Rep ν x) (hi : f.isInt = true) :
    ∃ z : Int, x = z := by
  simp only [isInt, Bool.and_eq_true, beq_iff_eq] at hi
  obtain ⟨z, hz⟩ := Lin.eval_int ν f.lin hi.2
  refine ⟨z, ?_⟩
  have := h.2; rw [hi.1, hz] at this; simp at this; exact this.symm

end Frac

/-! ## Normal forms of comparisons -/

theorem normLe_eval (ν : IVal) (β nv s : Nat → Bool) (t : Lin) :
    (normLe t).evalWith ν β nv s = decide (t.eval ν ≤ 0) := by
  unfold normLe
  split
  · rename_i h
    simp [KNode.evalWith, Lin.eval_of_coefs_nil ν t (by simpa using h)]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · simp [KNode.evalWith, Lin.reduce_le, Lin.tighten_le]

theorem normLt_eval (ν : IVal) (β nv s : Nat → Bool) (t : Lin) :
    (normLt t).evalWith ν β nv s = decide (t.eval ν < 0) := by
  unfold normLt
  split
  · rename_i h
    simp [KNode.evalWith, Lin.eval_of_coefs_nil ν t (by simpa using h)]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · split
    · rename_i hi
      obtain ⟨z, hz⟩ := Lin.eval_int ν t hi
      simp only [KNode.evalWith, Lin.reduce_le, Lin.tighten_le, Lin.eval_addConst, hz]
      simp [intCast_lt_iff_add_one_le]
    · simp [KNode.evalWith, Lin.reduce_lt]

theorem normEq_eval (ν : IVal) (β nv s : Nat → Bool) (t : Lin) (p : Bool) :
    (normEq t p).evalWith ν β nv s = (decide (t.eval ν = 0) == p) := by
  unfold normEq
  split
  · rename_i h
    simp [KNode.evalWith, Lin.eval_of_coefs_nil ν t h]
  · split
    · rename_i h
      simp [KNode.evalWith, Lin.noIntRoot_ne ν t h]
    · split
      · simp [KNode.evalWith, Lin.reduce_eq]
        by_cases hz : Lin.eval ν t = 0 <;> simp [hz] <;> grind
      · simp [KNode.evalWith, Lin.reduce_eq]

/-- A key node holds, its members valued somehow. -/
def KNode.holds (ν : Nat → Rat) (β : Nat → Bool) (nodeVal : Nat → Bool) (k : KNode) : Prop :=
  ∃ sub, k.evalWith ν β nodeVal sub = true

/-! ## Farkas and split -/

theorem farkasGo_sound (ν : Nat → Rat) (β : Nat → Bool) (nodeVal : Nat → Bool) :
    ∀ (ps : List KNode) (cs : List Int) (acc : Lin) (strict : Bool), farkasGo ps cs acc strict = true →
      (∀ p ∈ ps, p.holds ν β nodeVal) → acc.eval ν ≤ 0 → (strict = true → acc.eval ν < 0) → False := by
  intro ps
  induction ps with
  | nil =>
    intro cs acc strict h _ hacc hs
    match cs, h with
    | [], h =>
      simp only [farkasGo, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have he := Lin.eval_of_coefs_nil ν acc (by simpa using h.1)
      rw [he] at hacc hs
      rcases h.2 with h2 | ⟨h2, h3⟩
      · have : ((acc.const : Int) : Rat) > 0 := by exact_mod_cast h2
        grind
      · have := hs h3; rw [h2] at this; simp at this
  | cons p ps ih =>
    intro cs acc strict h hps hacc hs
    match cs, h with
    | c :: cs, h =>
      obtain ⟨sub, hp⟩ := hps p (by simp)
      have hrest : ∀ q ∈ ps, q.holds ν β nodeVal := fun q hq => hps q (by simp [hq])
      have hcnn : ∀ (x : Rat), 0 ≤ c → x ≤ 0 → (c : Rat) * x ≤ 0 := by
        intro x hc hx
        have : (0 : Rat) ≤ (c : Rat) := by exact_mod_cast hc
        have := Rat.mul_nonneg this (show (0 : Rat) ≤ -x by grind)
        grind
      cases p with
      | const v =>
        simp only [farkasGo] at h
        by_cases hc : c != 0
        · simp [hc] at h; simp [KNode.evalWith, h] at hp
        · simp [hc] at h; exact ih cs acc strict h hrest hacc hs
      | le t =>
        simp only [farkasGo] at h
        by_cases hc : c < 0
        · simp [hc] at h
        · simp [hc] at h
          simp [KNode.evalWith] at hp
          have := hcnn _ (by omega) hp
          apply ih cs _ strict h hrest
          · simp; grind
          · intro hs'; have := hs hs'; simp; grind
      | lt t =>
        simp only [farkasGo] at h
        by_cases hc : c < 0
        · simp [hc] at h
        · simp [hc] at h
          simp [KNode.evalWith] at hp
          have h1 := hcnn _ (by omega) (Rat.le_of_lt hp)
          apply ih cs _ _ h hrest
          · simp; grind
          · intro hs'
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hs'
            simp
            rcases hs' with hs' | hc'
            · have := hs hs'; grind
            · have : (0 : Rat) < (c : Rat) := by exact_mod_cast hc'
              have := Rat.mul_pos this (show (0 : Rat) < -t.eval ν by grind)
              grind
      | eq t pos =>
        cases pos with
        | false => simp [farkasGo] at h
        | true =>
          simp only [farkasGo] at h
          simp [KNode.evalWith] at hp
          apply ih cs _ strict h hrest
          · simp [hp]; grind
          · intro hs'; have := hs hs'; simp [hp]; grind
      | b _ _ | atom _ _ | and _ | or _ => simp [farkasGo] at h

theorem farkasOk_sound (ν : Nat → Rat) (β : Nat → Bool) (nodeVal : Nat → Bool)
    (ps : List KNode) (cs : Array Int) (h : farkasOk ps cs = true)
    (hps : ∀ p ∈ ps, p.holds ν β nodeVal) : False :=
  farkasGo_sound ν β nodeVal ps cs.toList (Lin.num 0) false h hps (by simp) (by simp)

theorem splitOk_sound (ν : IVal) (β : Nat → Bool) (nodeVal : Nat → Bool)
    (ps : List KNode) (below above : Array Int) (h : splitOk ps below above = true)
    (hps : ∀ p ∈ ps, p.holds ν β nodeVal) : False := by
  unfold splitOk at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i i _
    split at h
    · simp at h
    · split at h
      · rename_i t hti
        simp only [Bool.and_eq_true] at h
        have hmem : KNode.eq t false ∈ ps := List.mem_of_getElem? hti
        obtain ⟨sub, ht⟩ := hps _ hmem
        simp [KNode.evalWith] at ht
        have hset : ∀ x, x.holds ν β nodeVal → ∀ q ∈ ps.set i x, q.holds ν β nodeVal := by
          intro x hx q hq
          rcases List.mem_or_eq_of_mem_set hq with hq | hq
          · exact hps q hq
          · rw [hq]; exact hx
        by_cases hlt : t.eval ν < 0
        · apply farkasOk_sound ν β nodeVal _ below h.1
          apply hset
          exact ⟨fun _ => false, by rw [normLt_eval]; simp [hlt]⟩
        · apply farkasOk_sound ν β nodeVal _ above h.2
          apply hset
          refine ⟨fun _ => false, ?_⟩
          rw [normLt_eval]; simp
          rcases (show t.eval ν < 0 ∨ t.eval ν = 0 ∨ 0 < t.eval ν by grind) with h1 | h1 | h1
          · exact absurd h1 hlt
          · exact absurd h1 ht
          · grind
      · simp at h

end Z3Checker
