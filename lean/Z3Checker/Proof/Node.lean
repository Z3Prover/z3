/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The forward pass is right: every node's key evaluates to the node's truth value, and its
linear form to its integer value.
-/
import Z3Checker.Proof.Flatten

namespace Z3Checker

-- the per-node cases share one simp set
set_option linter.unusedSimpArgs false

theorem internAll_builds {tab : Tab} (hg : tab.Good) :
    ∀ (ks : List KNode), (∀ k ∈ ks, k.members = []) →
      let r := internAll tab ks
      r.2.Good ∧ tab.Le r.2 ∧ (∀ i ∈ r.1, i < r.2.nodes.size) ∧
        ∀ (ρ : IVal) (β nv : Nat → Bool),
          r.1.map (keyEval r.2.nodes ρ β nv) = ks.map (fun k => k.evalWith ρ β nv (fun _ => false)) := by
  intro ks
  induction ks generalizing tab with
  | nil => intro _; exact ⟨hg, Tab.Le.refl _, by simp [internAll], fun _ _ _ => rfl⟩
  | cons k ks ih =>
    intro hm
    have hk : k.members = [] := hm k (by simp)
    obtain ⟨g1, le1, lt1, ev1⟩ := intern_spec hg k (by simp [hk])
    obtain ⟨g2, le2, lt2, ev2⟩ := ih g1 (fun k' hk' => hm k' (by simp [hk']))
    simp only [internAll]
    refine ⟨g2, le1.trans le2, ?_, fun ρ β nv => ?_⟩
    · intro i hi
      simp at hi
      rcases hi with hi | hi
      · subst hi; exact Nat.lt_of_lt_of_le lt1 le2.size
      · exact lt2 i hi
    · simp only [List.map_cons, ev2 ρ β nv]
      rw [le2.keyEval ρ β nv lt1, ev1]
      congr 1
      exact KNode.evalWith_congr ρ β nv k _ _ (by simp [hk])

theorem mapM_rep {α : Type} (f : α → Option Frac) (ν : Nat → Rat) (I : α → Rat)
    (hf : ∀ a l, f a = some l → l.Rep ν (I a)) :
    ∀ (xs : List α) (ls : List Frac), xs.mapM f = some ls →
      (∀ l ∈ ls, 0 < l.den) ∧ ls.map (Frac.val ν) = xs.map I := by
  intro xs
  induction xs with
  | nil => intro ls h; simp at h; subst h; simp
  | cons x xs ih =>
    intro ls h
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some l =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ls' =>
        simp [hx, hxs] at h
        subst h
        have hr := hf x l hx
        obtain ⟨hp, hm⟩ := ih ls' hxs
        refine ⟨?_, by simp [Frac.rep_val hr, hm]⟩
        intro l' hl'; simp at hl'; rcases hl' with rfl | hl'
        · exact hr.1
        · exact hp l' hl'

theorem rep_foldl_add (ν : Nat → Rat) :
    ∀ (ls : List Frac) (acc : Frac) (x : Rat), acc.Rep ν x → (∀ l ∈ ls, 0 < l.den) →
      (ls.foldl Frac.add acc).Rep ν (x + (ls.map (Frac.val ν)).foldr (· + ·) 0) := by
  intro ls
  induction ls with
  | nil => intro acc x h _; exact h.congr (Rat.add_zero x).symm
  | cons l ls ih =>
    intro acc x h hp
    have := ih (acc.add l) _ (Frac.rep_add h (Frac.rep_self ν (hp l (by simp))))
      (fun l' hl' => hp l' (by simp [hl']))
    exact this.congr (by simp; grind)

theorem rep_foldl_sub (ν : Nat → Rat) :
    ∀ (ls : List Frac) (acc : Frac) (x : Rat), acc.Rep ν x → (∀ l ∈ ls, 0 < l.den) →
      (ls.foldl Frac.sub acc).Rep ν ((ls.map (Frac.val ν)).foldl (· - ·) x) := by
  intro ls
  induction ls with
  | nil => intro acc x h _; exact h
  | cons l ls ih =>
    intro acc x h hp
    exact ih (acc.sub l) _ (Frac.rep_sub h (Frac.rep_self ν (hp l (by simp))))
      (fun l' hl' => hp l' (by simp [hl']))

/-- All pairs, in order: `P x y` for every `x` before `y`. -/
def pw {α : Type} (P : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (P x) && pw P xs

theorem zipIdx_all_drop {α : Type} (P : α → α → Bool) (L : List α) :
    ∀ (l : List α) (k : Nat), L.drop k = l →
      ((l.zipIdx k).all fun (x, i) => (L.drop (i + 1)).all (P x)) = pw P l := by
  intro l
  induction l with
  | nil => intro k _; rfl
  | cons x xs ih =>
    intro k hk
    have : L.drop (k + 1) = xs := by
      rw [← List.drop_drop, hk]; rfl
    simp only [List.zipIdx_cons, List.all_cons, pw, this, ih (k + 1) this]

theorem pw_map {α β : Type} (f : α → β) (P : β → β → Bool) :
    ∀ (l : List α), pw P (l.map f) = pw (fun x y => P (f x) (f y)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [pw, ih, List.all_map]; rfl

theorem pw_congr_mem {α : Type} (P Q : α → α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y ∈ l, P x y = Q x y) → pw P l = pw Q l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hall : ∀ ys : List α, (∀ y ∈ ys, P x y = Q x y) → ys.all (P x) = ys.all (Q x) := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons y ys ihy => intro hy; simp only [List.all_cons, hy y (by simp), ihy (fun z hz => hy z (by simp [hz]))]
    simp only [pw]
    rw [hall xs (fun y hy => h x (by simp) y (by simp [hy])),
      ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))]

theorem distinct_pairs (ν : IVal) (β nv s : Nat → Bool) (ls : List Frac) (hp : ∀ l ∈ ls, 0 < l.den) :
    ((ls.zipIdx.flatMap fun (x, i) => (ls.drop (i + 1)).map fun y => normEq (x.diff y) false).map
        (fun k => k.evalWith ν β nv s)).all id =
      ((ls.map (Frac.val ν)).zipIdx.all fun (x, i) => ((ls.map (Frac.val ν)).drop (i + 1)).all fun y => x != y) := by
  rw [zipIdx_all_drop (fun x y => x != y) _ _ 0 (by simp), pw_map]
  rw [List.all_map, List.all_flatMap]
  have := zipIdx_all_drop (fun x y => (normEq (x.diff y) false).evalWith ν β nv s) ls ls 0 (by simp)
  simp only [List.all_map, Function.comp_def, id] at this ⊢
  rw [this]
  apply pw_congr_mem
  intro x hx y hy
  rw [normEq_eval]
  have h := (Frac.cmp_signs (Frac.rep_self ν (hp x hx)) (Frac.rep_self ν (hp y hy))).2.2.1
  by_cases e : x.val ν = y.val ν
  · simp [e, h.mpr e]
  · have : ¬ (x.diff y).eval ν = 0 := fun h' => e (h.mp h')
    simp [e, this]

/-- The valuation of linear-form variables that a model of the graph induces. -/
noncomputable def av (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) : IVal :=
  ⟨arith g ρ σ β φ, fun v hv => ⟨(value g ρ σ β φ (v / 2)).1.floor, by simp [arith, hv]⟩⟩

theorem av_even (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n : Nat) :
    (av g ρ σ β φ) (2 * n) = ((value g ρ σ β φ n).1.floor : Rat) := by
  show arith g ρ σ β φ (2 * n) = _
  simp [arith, show 2 * n / 2 = n by omega]

theorem av_odd (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n : Nat) :
    (av g ρ σ β φ) (2 * n + 1) = (value g ρ σ β φ n).1 := by
  show arith g ρ σ β φ (2 * n + 1) = _
  simp [arith, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem value_ite {g : Array Node} {n c a b : Nat} (h : g[n]? = some (.ite c a b))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    value g ρ σ β φ n =
      if (if c < n then value g ρ σ β φ c else (0, false)).2 = true
      then (if a < n then value g ρ σ β φ a else (0, false))
      else (if b < n then value g ρ σ β φ b else (0, false)) := by
  rw [value]; simp only [h]

/-- An application is valued by its function symbol and the values of its arguments. -/
theorem value_app {g : Array Node} {n f : Nat} {isInt : Bool} {xs : Array Nat}
    (h : g[n]? = some (.app f isInt xs)) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    value g ρ σ β φ n =
      let v := φ f (xs.toList.map fun a => if a < n then value g ρ σ β φ a else (0, false))
      (if isInt then (v.floor : Rat) else v, false) := by
  rw [value]; simp only [h]

/-- A quotient is valued by Euclidean division of the value of its argument, rounded down. -/
theorem value_idiv {g : Array Node} {n a : Nat} {k : Int} (h : g[n]? = some (.idiv a k))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    (value g ρ σ β φ n).1 = (((if a < n then value g ρ σ β φ a else (0, false)).1.floor / k : Int) : Rat) := by
  rw [value]; simp only [h]; rfl

/-- A remainder is valued by Euclidean division of the value of its argument, rounded down. -/
theorem value_imod {g : Array Node} {n a d : Nat} {k : Int} (h : g[n]? = some (.imod a k d))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    (value g ρ σ β φ n).1 = (((if a < n then value g ρ σ β φ a else (0, false)).1.floor % k : Int) : Rat) := by
  rw [value]; simp only [h]; rfl

/-- A product is valued by the product of the values of its factors. -/
theorem value_prod {g : Array Node} {n : Nat} {xs : Array Nat} (h : g[n]? = some (.prod xs))
    (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    (value g ρ σ β φ n).1 =
      (xs.toList.map fun a => (if a < n then value g ρ σ β φ a else (0, false)).1).foldr (· * ·) 1 := by
  rw [value]; simp only [h]

/-- A product of integers is an integer. -/
theorem foldr_mul_int : ∀ (l : List Rat), (∀ x ∈ l, ∃ z : Int, x = z) →
    ∃ z : Int, l.foldr (· * ·) (1 : Rat) = (z : Rat)
  | [], _ => ⟨1, by simp⟩
  | x :: l, h => by
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := foldr_mul_int l (fun y hy => h y (by simp [hy]))
    exact ⟨a * b, by rw [List.foldr_cons, ha, hb]; push_cast; rfl⟩

/-- Euclidean division by `k ≠ 0`, in the rationals: `k * (z / k) ≤ z ≤ k * (z / k) + (|k| - 1)`. -/
theorem ediv_bounds (z : Int) {k : Int} (hk : k ≠ 0) :
    (k : Rat) * ((z / k : Int) : Rat) ≤ (z : Rat) ∧
      (z : Rat) ≤ (k : Rat) * ((z / k : Int) : Rat) + ((((k.natAbs : Int) - 1 : Int)) : Rat) := by
  have h1 := Int.emod_nonneg z hk
  have h2 := Int.emod_lt z hk
  have h3 := Int.emod_def z k
  have lo : k * (z / k) ≤ z := by omega
  have hi : z ≤ k * (z / k) + ((k.natAbs : Int) - 1) := by omega
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- A node whose value is a number whatever is below it: every kind of term but `ite`, whose
value is that of a branch. -/
def Node.isTerm : Node → Bool
  | .iv | .rv | .app .. | .prod _ | .idiv .. | .imod .. | .num _ | .add _ | .sub _ | .neg _ | .mul _ _ => true
  | _ => false

/-- The truth-value part of the value of such a node is `false`. -/
theorem isTerm_snd {g : Array Node} {n : Nat} {node : Node} (h : g[n]? = some node)
    (ht : node.isTerm = true) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    (value g ρ σ β φ n).2 = false := by
  cases node <;> simp [Node.isTerm] at ht <;> rw [value] <;> simp only [h]
  split <;> rfl

/-- The variable of a term node denotes the node's value (an integer when `isInt`). -/
theorem rep_termVar (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n : Nat)
    (isInt : Bool) (h : isInt = true → ∃ z : Int, (value g ρ σ β φ n).1 = z) :
    (termVar n isInt).Rep (av g ρ σ β φ) (value g ρ σ β φ n).1 := by
  cases isInt with
  | true =>
    obtain ⟨z, hz⟩ := h rfl
    have := Frac.rep_var (av g ρ σ β φ) (2 * n)
    simp only [termVar, ↓reduceIte, Nat.add_zero]
    exact this.congr (by rw [av_even, hz, Rat.floor_intCast])
  | false =>
    have := Frac.rep_var (av g ρ σ β φ) (2 * n + 1)
    simp only [termVar, Bool.false_eq_true, ↓reduceIte]
    exact this.congr (av_odd g ρ σ β φ n)

/-- The infos of the nodes so far are right in table `tab`: keys evaluate to the nodes' truth
values (atoms read the nodes' own values), linear forms to their numeric values, definitions
to true; a node with a linear form is a term, whose value has no truth-value part. -/
structure InfoOk (g : Array Node) (tab : Tab) (infos : Array Info) : Prop where
  key_lt : ∀ a (h : a < infos.size), infos[a].key < tab.nodes.size
  key_eval : ∀ a (h : a < infos.size) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
    keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) infos[a].key = holds g ρ σ β φ a
  lin_eval : ∀ a (h : a < infos.size) l, infos[a].lin = some l →
    ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs), l.Rep (av g ρ σ β φ) (value g ρ σ β φ a).1
  lin_snd : ∀ a (h : a < infos.size) l, infos[a].lin = some l →
    ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs), (value g ρ σ β φ a).2 = false
  defn_lt : ∀ a (h : a < infos.size), infos[a].defn < tab.nodes.size
  defn_eval : ∀ a (h : a < infos.size) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
    keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) infos[a].defn = true

/-- Keys 0 and 1 are the constants. -/
def HasConsts (tab : Tab) : Prop :=
  tab.nodes[0]? = some (.const false) ∧ tab.nodes[1]? = some (.const true)

theorem HasConsts.mono {t t' : Tab} (h : HasConsts t) (le : t.Le t') : HasConsts t' := by
  have h0 : 0 < t.nodes.size := (Array.getElem?_eq_some_iff.mp h.1).1
  have h1 : 1 < t.nodes.size := (Array.getElem?_eq_some_iff.mp h.2).1
  exact ⟨by rw [le.nodes 0 h0, h.1], by rw [le.nodes 1 h1, h.2]⟩

theorem HasConsts.one_lt {t : Tab} (h : HasConsts t) : 1 < t.nodes.size :=
  (Array.getElem?_eq_some_iff.mp h.2).1

theorem HasConsts.eval_one {t : Tab} (h : HasConsts t) (ν : IVal) (β nv : Nat → Bool) :
    keyEval t.nodes ν β nv 1 = true := by
  rw [keyEval_unfold, h.2]; rfl

theorem InfoOk.mono {g : Array Node} {t t' : Tab} {infos : Array Info} (h : InfoOk g t infos)
    (le : t.Le t') : InfoOk g t' infos where
  key_lt a ha := Nat.lt_of_lt_of_le (h.key_lt a ha) le.size
  key_eval a ha ρ σ β φ := by rw [le.keyEval _ β _ (h.key_lt a ha)]; exact h.key_eval a ha ρ σ β φ
  lin_eval := h.lin_eval
  lin_snd := h.lin_snd
  defn_lt a ha := Nat.lt_of_lt_of_le (h.defn_lt a ha) le.size
  defn_eval a ha ρ σ β φ := by rw [le.keyEval _ β _ (h.defn_lt a ha)]; exact h.defn_eval a ha ρ σ β φ

theorem InfoOk.push {g : Array Node} {t : Tab} {infos : Array Info} (h : InfoOk g t infos)
    (i : Info) (hlt : i.key < t.nodes.size)
    (hev : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      keyEval t.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) i.key = holds g ρ σ β φ infos.size)
    (hlin : ∀ l, i.lin = some l → ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      l.Rep (av g ρ σ β φ) (value g ρ σ β φ infos.size).1)
    (hsnd : ∀ l, i.lin = some l → ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      (value g ρ σ β φ infos.size).2 = false)
    (hdlt : i.defn < t.nodes.size)
    (hdev : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      keyEval t.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) i.defn = true) :
    InfoOk g t (infos.push i) where
  key_lt a ha := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt']; exact h.key_lt a hlt'
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq]; exact hlt
  key_eval a ha ρ σ β φ := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt']; exact h.key_eval a hlt' ρ σ β φ
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq]; exact hev ρ σ β φ
  lin_eval a ha l hl ρ σ β φ := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt'] at hl; exact h.lin_eval a hlt' l hl ρ σ β φ
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq] at hl; exact hlin l hl ρ σ β φ
  lin_snd a ha l hl ρ σ β φ := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt'] at hl; exact h.lin_snd a hlt' l hl ρ σ β φ
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq] at hl; exact hsnd l hl ρ σ β φ
  defn_lt a ha := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt']; exact h.defn_lt a hlt'
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq]; exact hdlt
  defn_eval a ha ρ σ β φ := by
    simp only [Array.size_push] at ha
    by_cases hlt' : a < infos.size
    · rw [Array.getElem_push_lt hlt']; exact h.defn_eval a hlt' ρ σ β φ
    · have : a = infos.size := by omega
      subst this; rw [Array.getElem_push_eq]; exact hdev ρ σ β φ

/-- A formula node whose key `r` builds denotes the node. -/
theorem finish_formula {g : Array Node} {tab : Tab} {infos : Array Info} {r : Nat × Tab} {f}
    (hc : HasConsts tab) (hi : InfoOk g tab infos) (hb : Builds tab r f)
    (hf : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      f (av g ρ σ β φ) β (holds g ρ σ β φ) = holds g ρ σ β φ infos.size) :
    r.2.Good ∧ tab.Le r.2 ∧ InfoOk g r.2 (infos.push { lin := none, key := r.1 }) :=
  have hc' := hc.mono hb.2.1
  ⟨hb.1, hb.2.1, (hi.mono hb.2.1).push _ hb.2.2.1
    (fun ρ σ β φ => (hb.2.2.2 _ β _).trans (hf ρ σ β φ)) (fun _ h => by simp at h) (fun _ h => by simp at h)
    hc'.one_lt (fun _ _ β _ => hc'.eval_one _ β _)⟩

/-- A term node: its key is the atom of the node. -/
theorem finish_arith {g : Array Node} {tab : Tab} {infos : Array Info} (hg : tab.Good)
    (hc : HasConsts tab) (hi : InfoOk g tab infos)
    (hsnd : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs), (value g ρ σ β φ infos.size).2 = false)
    (lin : Option Frac)
    (hlin : ∀ l, lin = some l → ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      l.Rep (av g ρ σ β φ) (value g ρ σ β φ infos.size).1) :
    let r := tab.intern (.atom infos.size true)
    r.2.Good ∧ tab.Le r.2 ∧ InfoOk g r.2 (infos.push { lin := lin, key := r.1 }) := by
  obtain ⟨g', le, lt, ev⟩ := intern_spec hg (.atom infos.size true) (by simp [KNode.members])
  have hc' := hc.mono le
  exact ⟨g', le, (hi.mono le).push _ lt (fun ρ σ β φ => by rw [ev]; simp [KNode.evalWith]) hlin
    (fun _ _ => hsnd) hc'.one_lt (fun _ _ β _ => hc'.eval_one _ β _)⟩

theorem builds_same {tab : Tab} (hg : tab.Good) {i : Nat} (hi : i < tab.nodes.size) :
    Builds tab (i, tab) (fun ρ β nv => keyEval tab.nodes ρ β nv i) :=
  ⟨hg, Tab.Le.refl _, hi, fun _ _ _ => rfl⟩

theorem iteInfo_spec {tab : Tab} (hg : tab.Good) (n : Nat) (la lb : Frac) {nc kc ka kb : Nat}
    (h : nc < tab.nodes.size ∧ kc < tab.nodes.size ∧ ka < tab.nodes.size ∧ kb < tab.nodes.size) :
    let r := iteInfo tab n nc kc ka kb la lb
    r.2.Good ∧ tab.Le r.2 ∧ r.1.key < r.2.nodes.size ∧ r.1.defn < r.2.nodes.size ∧
      r.1.lin = some (termVar n (la.isInt && lb.isInt)) ∧
      (∀ (ν : IVal) (β nv : Nat → Bool), keyEval r.2.nodes ν β nv r.1.key =
        let e := keyEval tab.nodes ν β nv
        ((e nc || e ka) && (e kc || e kb))) ∧
      (∀ (ν : IVal) (β nv : Nat → Bool), keyEval r.2.nodes ν β nv r.1.defn =
        let e := keyEval tab.nodes ν β nv
        let v := termVar n (la.isInt && lb.isInt)
        ((e nc || (normEq (v.diff la) true).evalWith ν β nv (fun _ => false)) &&
          (e kc || (normEq (v.diff lb) true).evalWith ν β nv (fun _ => false)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold iteInfo
  dsimp only
  generalize termVar n (la.isInt && lb.isInt) = v
  have br := andOfOrs_builds hg nc ka kc kb ⟨h1, h3, h2, h4⟩
  generalize andOfOrs tab nc ka kc kb = r at br ⊢
  have ea := intern_builds br.1 (normEq (v.diff la) true) (by simp)
  generalize r.2.intern (normEq (v.diff la) true) = A at ea ⊢
  have eb := intern_builds ea.1 (normEq (v.diff lb) true) (by simp)
  generalize A.2.intern (normEq (v.diff lb) true) = B at eb ⊢
  have l1 := br.2.1
  have l2 := ea.2.1
  have l3 := eb.2.1
  have l123 := l1.trans (l2.trans l3)
  have bd := andOfOrs_builds eb.1 nc A.1 kc B.1
    ⟨Nat.lt_of_lt_of_le h1 l123.size, Nat.lt_of_lt_of_le ea.2.2.1 l3.size,
     Nat.lt_of_lt_of_le h2 l123.size, eb.2.2.1⟩
  generalize andOfOrs B.2 nc A.1 kc B.1 = D at bd ⊢
  have l4 := bd.2.1
  refine ⟨bd.1, l123.trans l4, Nat.lt_of_lt_of_le br.2.2.1 (l2.trans (l3.trans l4)).size, bd.2.2.1,
    rfl, ?_, ?_⟩
  · intro ν β nv
    rw [(l2.trans (l3.trans l4)).keyEval ν β nv br.2.2.1, br.2.2.2]
  · intro ν β nv
    rw [bd.2.2.2]
    dsimp only
    rw [l123.keyEval ν β nv h1, l123.keyEval ν β nv h2, l3.keyEval ν β nv ea.2.2.1, ea.2.2.2, eb.2.2.2]
    simp [normEq_members, KNode.evalWith_congr ν β nv (normEq (v.diff la) true)
      (keyEval r.2.nodes ν β nv) (fun _ => false) (by simp),
      KNode.evalWith_congr ν β nv (normEq (v.diff lb) true)
      (keyEval A.2.nodes ν β nv) (fun _ => false) (by simp)]

theorem divInfo_spec {tab : Tab} (hg : tab.Good) (n : Nat) (k : Int) (la : Frac) :
    let r := divInfo tab n k la
    let kq := (termVar n true).smul k
    r.2.Good ∧ tab.Le r.2 ∧ r.1.key < r.2.nodes.size ∧ r.1.defn < r.2.nodes.size ∧
      r.1.lin = some (termVar n true) ∧
      (∀ (ν : IVal) (β nv : Nat → Bool), keyEval r.2.nodes ν β nv r.1.key = nv n) ∧
      (∀ (ν : IVal) (β nv : Nat → Bool), keyEval r.2.nodes ν β nv r.1.defn =
        ((normLe (kq.diff la)).evalWith ν β nv (fun _ => false) &&
          (normLe (la.diff (kq.add (Frac.num (((k.natAbs : Int) - 1 : Int) : Rat))))).evalWith ν β nv
            (fun _ => false))) := by
  unfold divInfo
  dsimp only
  generalize ((termVar n true).smul k).diff la = t1
  generalize la.diff (((termVar n true).smul k).add (Frac.num (((k.natAbs : Int) - 1 : Int) : Rat))) = t2
  have br := intern_builds hg (.atom n true) (by simp [KNode.members])
  generalize tab.intern (.atom n true) = r at br ⊢
  have bl := intern_builds br.1 (normLe t1) (by simp)
  generalize r.2.intern (normLe t1) = lo at bl ⊢
  have bh := intern_builds bl.1 (normLe t2) (by simp)
  generalize lo.2.intern (normLe t2) = hi at bh ⊢
  have bd := flatten_builds bh.1 true [lo.1, hi.1] (by
    intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact Nat.lt_of_lt_of_le bl.2.2.1 bh.2.1.size
    · exact bh.2.2.1)
  generalize flatten hi.2 true [lo.1, hi.1] = d at bd ⊢
  have l234 := bl.2.1.trans (bh.2.1.trans bd.2.1)
  refine ⟨bd.1, br.2.1.trans l234, Nat.lt_of_lt_of_le br.2.2.1 l234.size, bd.2.2.1, rfl, ?_, ?_⟩
  · intro ν β nv
    rw [l234.keyEval ν β nv br.2.2.1, br.2.2.2]
    simp [KNode.evalWith]
  · intro ν β nv
    rw [bd.2.2.2]
    simp only [comb, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte]
    rw [bh.2.1.keyEval ν β nv bl.2.2.1, bl.2.2.2, bh.2.2.2]
    dsimp only
    rw [KNode.evalWith_congr ν β nv (normLe t1) (keyEval r.2.nodes ν β nv) (fun _ => false) (by simp),
      KNode.evalWith_congr ν β nv (normLe t2) (keyEval lo.2.nodes ν β nv) (fun _ => false) (by simp)]

theorem nodeInfo_spec {g : Array Node} {tab : Tab} {infos : Array Info} {node : Node}
    (hg : tab.Good) (hc : HasConsts tab) (hi : InfoOk g tab infos) (hgn : g[infos.size]? = some node) :
    let r := nodeInfo g infos infos.size node tab
    r.2.Good ∧ tab.Le r.2 ∧ InfoOk g r.2 (infos.push r.1) := by
  -- the children, as `value` reads them
  have h0 : 0 < tab.nodes.size := (Array.getElem?_eq_some_iff.mp hc.1).1
  have hkey_lt : ∀ a, (if a < infos.size then (infos[a]?.map (·.key)).getD 0 else 0) < tab.nodes.size := by
    intro a; split
    · rename_i ha; simp [Array.getElem?_eq_getElem ha, hi.key_lt a ha]
    · exact h0
  have hkey_ev : ∀ a (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) (if a < infos.size then (infos[a]?.map (·.key)).getD 0 else 0) =
        (if a < infos.size then value g ρ σ β φ a else (0, false)).2 := by
    intro a ρ σ β φ; split
    · rename_i ha; simp [Array.getElem?_eq_getElem ha]; exact hi.key_eval a ha ρ σ β φ
    · rw [keyEval_of_get _ _ β _ hc.1 (by simp [KNode.members])]; rfl
  have hneg_ev : ∀ a (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) (tab.negOf (if a < infos.size then (infos[a]?.map (·.key)).getD 0 else 0)) =
        !(if a < infos.size then value g ρ σ β φ a else (0, false)).2 := by
    intro a ρ σ β φ; rw [hg.neg_eval _ β _ _ (hkey_lt a), hkey_ev]
  have hlin : ∀ a l, (if a < infos.size then (infos[a]?.bind (·.lin)) else some (Frac.num 0)) = some l →
      ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
        l.Rep (av g ρ σ β φ) (if a < infos.size then value g ρ σ β φ a else (0, false)).1 := by
    intro a l h ρ σ β φ; split at h
    · rename_i ha; simp [Array.getElem?_eq_getElem ha] at h; simp [ha]; exact hi.lin_eval a ha l h ρ σ β φ
    · rename_i ha; simp at h; subst h; simp [ha]; exact (Frac.rep_num _ 0).congr (by simp)
  have hsnd : ∀ a l, (if a < infos.size then (infos[a]?.bind (·.lin)) else some (Frac.num 0)) = some l →
      ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
        (if a < infos.size then value g ρ σ β φ a else (0, false)).2 = false := by
    intro a l h ρ σ β φ; split at h
    · rename_i ha; simp [Array.getElem?_eq_getElem ha] at h; simp [ha]; exact hi.lin_snd a ha l h ρ σ β φ
    · rename_i ha; simp [ha]
  have hholds : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      holds g ρ σ β φ infos.size = (value g ρ σ β φ infos.size).2 := fun _ _ _ _ => rfl
  have h1 : 1 < tab.nodes.size := hc.one_lt
  cases node with
  | iv =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ; simp at hl; subst hl
    apply rep_termVar
    intro _; refine ⟨ρ infos.size, ?_⟩; rw [value]; simp [hgn]
  | rv =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ; simp at hl; subst hl
    exact rep_termVar _ _ _ _ _ _ _ (by simp)
  | app f isInt xs =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ; simp at hl; subst hl
    apply rep_termVar
    intro hint; subst hint
    rw [value_app hgn]
    exact ⟨_, rfl⟩
  | idiv a k =>
    have hval := value_idiv hgn
    -- a variable of its own, whatever the divisor and the argument are
    have hown : ∀ l, some (termVar infos.size true) = some l → ∀ (ρ : Nat → Int) (σ : Nat → Rat)
        (β : Nat → Bool) (φ : Funs), l.Rep (av g ρ σ β φ) (value g ρ σ β φ infos.size).1 := by
      intro l hl ρ σ β φ; cases hl
      exact rep_termVar _ _ _ _ _ _ _ (fun _ => ⟨_, hval ρ σ β φ⟩)
    simp only [nodeInfo]
    split
    · rename_i la hla
      split
      · -- a divisor that is not 0 and an integer-valued argument: the definition holds
        rename_i hk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
        obtain ⟨g', le, klt, dlt, hl, kev, dev⟩ := divInfo_spec hg infos.size k la
        refine ⟨g', le, (hi.mono le).push _ klt ?_ ?_ ?_ dlt ?_⟩
        · intro ρ σ β φ; rw [kev]
        · intro l hl' ρ σ β φ; rw [hl] at hl'; exact hown l hl' ρ σ β φ
        · intro l _ ρ σ β φ; exact isTerm_snd hgn rfl ρ σ β φ
        · intro ρ σ β φ
          have ha := hlin a la hla ρ σ β φ
          obtain ⟨z, hz⟩ := Frac.rep_int ha hk.2
          have hq := hown _ rfl ρ σ β φ
          rw [hval, hz, Rat.floor_intCast] at hq
          rw [hz] at ha
          have hkq := Frac.rep_smul (k : Rat) hq
          have hb := ediv_bounds z hk.1
          rw [dev, normLe_eval, normLe_eval, decide_eq_true ((Frac.cmp_signs hkq ha).1.mpr hb.1),
            decide_eq_true ((Frac.cmp_signs ha (Frac.rep_add hkq (Frac.rep_num _ _))).1.mpr hb.2)]
          rfl
      · exact finish_arith hg hc hi (isTerm_snd hgn rfl) _ hown
    · exact finish_arith hg hc hi (isTerm_snd hgn rfl) _ hown
  | imod a k d =>
    have hval := value_imod hgn
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ; cases hl
    have hown : (termVar infos.size true).Rep (av g ρ σ β φ) (value g ρ σ β φ infos.size).1 :=
      rep_termVar _ _ _ _ _ _ _ (fun _ => ⟨_, hval ρ σ β φ⟩)
    unfold modLin
    split
    · rename_i la a' k' hla hgd
      split
      · -- `d` is the quotient of the same argument by the same divisor: `a % k = a - k * (a / k)`
        rename_i hk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hk
        obtain ⟨⟨⟨⟨⟨hk0, hint⟩, rfl⟩, rfl⟩, had⟩, hdn⟩ := hk
        have han : a' < infos.size := Nat.lt_trans had hdn
        have ha := hlin a' la hla ρ σ β φ
        obtain ⟨z, hz⟩ := Frac.rep_int ha hint
        have hvd := value_idiv hgd ρ σ β φ
        have hvn := hval ρ σ β φ
        simp only [han, had, ↓reduceIte] at ha hz hvd hvn
        rw [hz] at ha
        rw [hz, Rat.floor_intCast] at hvd hvn
        have hd := rep_termVar g ρ σ β φ d true (fun _ => ⟨_, hvd⟩)
        rw [hvd] at hd
        refine (Frac.rep_sub ha (Frac.rep_smul (k' : Rat) hd)).congr ?_
        rw [hvn, Int.emod_def]
        push_cast; rfl
      · exact hown
    · exact hown
  | num k =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ; simp at hl; subst hl
    exact (Frac.rep_num _ k).congr (by rw [value]; simp [hgn])
  | add xs =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ
    simp only [Option.map_eq_some_iff] at hl
    obtain ⟨ls, hls, rfl⟩ := hl
    obtain ⟨hp, hm⟩ := mapM_rep _ _ _ (fun a l h => hlin a l h ρ σ β φ) _ ls hls
    refine (rep_foldl_add _ ls _ 0 ((Frac.rep_num _ 0).congr (by simp)) hp).congr ?_
    rw [hm, value]; simp only [hgn]; exact Rat.zero_add _
  | sub xs =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ
    simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨ls, hls, hl⟩ := hl
    obtain ⟨hp, hm⟩ := mapM_rep _ _ _ (fun a l h => hlin a l h ρ σ β φ) _ ls hls
    cases ls with
    | nil => simp at hl
    | cons l0 rest =>
      simp at hl; subst hl
      have h0 := Frac.rep_self (av g ρ σ β φ) (hp l0 (by simp))
      refine (rep_foldl_sub _ rest _ _ h0 (fun l h => hp l (by simp [h]))).congr ?_
      rw [value]
      simp only [hgn]
      rw [← hm]
      simp
  | neg a =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ
    simp only [Option.map_eq_some_iff] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    refine (Frac.rep_neg (hlin a l' hl' ρ σ β φ)).congr ?_
    conv => rhs; rw [value]
    simp [hgn]
  | mul k a =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ
    simp only [Option.map_eq_some_iff] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    refine (Frac.rep_smul k (hlin a l' hl' ρ σ β φ)).congr ?_
    conv => rhs; rw [value]
    simp [hgn]
  | prod xs =>
    apply finish_arith hg hc hi (isTerm_snd hgn rfl)
    intro l hl ρ σ β φ
    split at hl
    · -- every factor is integer-valued: an integer variable of its own
      rename_i hall
      cases hl
      apply rep_termVar
      intro _
      rw [value_prod hgn]
      apply foldr_mul_int
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hla := List.all_eq_true.mp hall a ha
      split at hla
      · rename_i la hla'
        exact Frac.rep_int (ν := av g ρ σ β φ) (hlin a la hla' ρ σ β φ) hla
      · simp at hla
    · simp at hl
  | bv =>
    apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
    intro ρ σ β φ; rw [hholds, value]; simp [hgn, KNode.evalWith]
  | pred _ _ | arr _ _ =>
    apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
    intro ρ σ β φ; simp [KNode.evalWith]
  | tt =>
    apply finish_formula hc hi (builds_same hg h1)
    intro ρ σ β φ; rw [hholds, value, keyEval_of_get _ _ β _ hc.2 (by simp [KNode.members])]; simp [hgn, KNode.evalWith]
  | ff =>
    apply finish_formula hc hi (builds_same hg h0)
    intro ρ σ β φ; rw [hholds, value, keyEval_of_get _ _ β _ hc.1 (by simp [KNode.members])]; simp [hgn, KNode.evalWith]
  | not a =>
    apply finish_formula hc hi (builds_same hg (hg.neg_lt _ (hkey_lt a)))
    intro ρ σ β φ; rw [hneg_ev, hholds]; conv => rhs; rw [value]
    simp [hgn]
  | and xs =>
    apply finish_formula hc hi (flatten_builds hg true _ (by simp; intro a _; exact hkey_lt a))
    intro ρ σ β φ; rw [hholds, value]; simp [hgn, comb, List.all_map, Function.comp_def, hkey_ev]
  | or xs =>
    apply finish_formula hc hi (flatten_builds hg false _ (by simp; intro a _; exact hkey_lt a))
    intro ρ σ β φ; rw [hholds, value]; simp [hgn, comb, List.any_map, Function.comp_def, hkey_ev]
  | imp a b =>
    apply finish_formula hc hi (flatten_builds hg false _ (by
      simp; exact ⟨hg.neg_lt _ (hkey_lt a), hkey_lt b⟩))
    intro ρ σ β φ; rw [hholds, value]; simp [hgn, comb, hkey_ev, hneg_ev]
  | iff a b =>
    apply finish_formula hc hi (andOfOrs_builds hg _ _ _ _
      ⟨hg.neg_lt _ (hkey_lt a), hkey_lt b, hkey_lt a, hg.neg_lt _ (hkey_lt b)⟩)
    intro ρ σ β φ; rw [hholds, value]; simp only [hgn, hkey_ev, hneg_ev]
    cases (if a < infos.size then value g ρ σ β φ a else (0, false)).2 <;>
      cases (if b < infos.size then value g ρ σ β φ b else (0, false)).2 <;> rfl
  | xor a b =>
    apply finish_formula hc hi (andOfOrs_builds hg _ _ _ _
      ⟨hkey_lt a, hkey_lt b, hg.neg_lt _ (hkey_lt a), hg.neg_lt _ (hkey_lt b)⟩)
    intro ρ σ β φ; rw [hholds, value]; simp only [hgn, hkey_ev, hneg_ev]
    cases (if a < infos.size then value g ρ σ β φ a else (0, false)).2 <;>
      cases (if b < infos.size then value g ρ σ β φ b else (0, false)).2 <;> rfl
  | ite c a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      -- an arithmetic `ite`: a variable of its own, with its definition
      obtain ⟨g', le, klt, dlt, hl, kev, dev⟩ := iteInfo_spec hg infos.size la lb
        ⟨hg.neg_lt _ (hkey_lt c), hkey_lt c, hkey_lt a, hkey_lt b⟩
      have hval := value_ite hgn
      have hrep : ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
          (termVar infos.size (la.isInt && lb.isInt)).Rep (av g ρ σ β φ) (value g ρ σ β φ infos.size).1 := by
        intro ρ σ β φ
        apply rep_termVar
        intro hint
        simp only [Bool.and_eq_true] at hint
        obtain ⟨za, hza⟩ := Frac.rep_int (ν := av g ρ σ β φ) (hlin a la hla ρ σ β φ) hint.1
        obtain ⟨zb, hzb⟩ := Frac.rep_int (ν := av g ρ σ β φ) (hlin b lb hlb ρ σ β φ) hint.2
        rw [hval]
        cases (if c < infos.size then value g ρ σ β φ c else (0, false)).2
        · exact ⟨zb, hzb⟩
        · exact ⟨za, hza⟩
      refine ⟨g', le, (hi.mono le).push _ klt ?_ ?_ ?_ dlt ?_⟩
      · intro ρ σ β φ
        rw [kev]; dsimp only
        rw [hneg_ev, hkey_ev, hkey_ev, hkey_ev, hholds, hval]
        cases (if c < infos.size then value g ρ σ β φ c else (0, false)).2 <;> simp
      · intro l hl' ρ σ β φ; rw [hl] at hl'; cases hl'; exact hrep ρ σ β φ
      · intro l _ ρ σ β φ
        rw [hval]
        cases (if c < infos.size then value g ρ σ β φ c else (0, false)).2
        · exact hsnd b lb hlb ρ σ β φ
        · exact hsnd a la hla ρ σ β φ
      · intro ρ σ β φ
        rw [dev]; dsimp only
        rw [hneg_ev, hkey_ev, normEq_eval, normEq_eval]
        have sa := (Frac.cmp_signs (hrep ρ σ β φ) (hlin a la hla ρ σ β φ)).2.2.1
        have sb := (Frac.cmp_signs (hrep ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.2.1
        have hv := hval ρ σ β φ
        cases hcv : (if c < infos.size then value g ρ σ β φ c else (0, false)).2
        · rw [hcv] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
          rw [hv] at sb
          simp [sb.mpr rfl]
        · rw [hcv] at hv; simp only [↓reduceIte] at hv
          rw [hv] at sa
          simp [sa.mpr rfl]
    · apply finish_formula hc hi (andOfOrs_builds hg _ _ _ _
        ⟨hg.neg_lt _ (hkey_lt c), hkey_lt a, hkey_lt c, hkey_lt b⟩)
      intro ρ σ β φ; rw [hholds, value_ite hgn]; simp only [hkey_ev, hneg_ev]
      cases (if c < infos.size then value g ρ σ β φ c else (0, false)).2 <;> simp
  | le a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      apply finish_formula hc hi (intern_builds hg _ (by simp))
      intro ρ σ β φ
      rw [normLe_eval, hholds]
      conv => rhs; rw [value]
      simp only [hgn, decide_eq_decide]
      exact (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).1
    · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
      intro ρ σ β φ; simp [KNode.evalWith]
  | lt a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      apply finish_formula hc hi (intern_builds hg _ (by simp))
      intro ρ σ β φ
      rw [normLt_eval, hholds]
      conv => rhs; rw [value]
      simp only [hgn, decide_eq_decide]
      exact (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.1
    · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
      intro ρ σ β φ; simp [KNode.evalWith]
  | ge a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      apply finish_formula hc hi (intern_builds hg _ (by simp))
      intro ρ σ β φ
      rw [normLe_eval, hholds]
      conv => rhs; rw [value]
      simp only [hgn, decide_eq_decide, ge_iff_le]
      exact (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.2.2.1
    · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
      intro ρ σ β φ; simp [KNode.evalWith]
  | gt a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      apply finish_formula hc hi (intern_builds hg _ (by simp))
      intro ρ σ β φ
      rw [normLt_eval, hholds]
      conv => rhs; rw [value]
      simp only [hgn, decide_eq_decide, gt_iff_lt]
      exact (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.2.2.2
    · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
      intro ρ σ β φ; simp [KNode.evalWith]
  | eq a b =>
    simp only [nodeInfo]
    split
    · rename_i la lb hla hlb
      apply finish_formula hc hi (intern_builds hg _ (by simp))
      intro ρ σ β φ
      rw [normEq_eval, hholds]
      conv => rhs; rw [value]
      simp only [hgn, beq_true, decide_eq_decide]
      exact (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.2.1
    · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
      intro ρ σ β φ; simp [KNode.evalWith]
  | distinct xs =>
    simp only [nodeInfo]
    split
    · rename_i a b hab
      split
      · rename_i la lb hla hlb
        apply finish_formula hc hi (intern_builds hg _ (by simp))
        intro ρ σ β φ
        rw [normEq_eval, hholds]
        conv => rhs; rw [value]
        simp only [hgn, hab]
        have s := (Frac.cmp_signs (hlin a la hla ρ σ β φ) (hlin b lb hlb ρ σ β φ)).2.2.1
        simp [List.zipIdx]
        generalize (if a < infos.size then value g ρ σ β φ a else (0, false)).fst = x at s
        generalize (if b < infos.size then value g ρ σ β φ b else (0, false)).fst = y at s
        by_cases h : x = y
        · simp [h, s.mpr h]
        · have h' : ¬ ((la.diff lb).eval (av g ρ σ β φ) = 0) := fun e => h (s.mp e)
          simp [h, h']
      · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
        intro ρ σ β φ; simp [KNode.evalWith]
    · split
      · apply finish_formula hc hi (intern_builds hg _ (by simp [KNode.members]))
        intro ρ σ β φ; simp [KNode.evalWith]
      · rename_i ls hls
        obtain ⟨g1, le1, lt1, ev1⟩ := internAll_builds hg
          (ls.zipIdx.flatMap fun (x, i) => (ls.drop (i + 1)).map fun y => normEq (x.diff y) false)
          (by
            intro k hk
            simp only [List.mem_flatMap, List.mem_map] at hk
            obtain ⟨_, _, _, _, rfl⟩ := hk
            simp)
        have fb := flatten_builds g1 true _ lt1
        apply finish_formula hc hi ⟨fb.1, le1.trans fb.2.1, fb.2.2.1, fb.2.2.2⟩
        intro ρ σ β φ
        rw [hholds]
        conv => rhs; rw [value]
        simp only [hgn]
        obtain ⟨hp, hm⟩ := mapM_rep _ _ _ (fun a l h => hlin a l h ρ σ β φ) _ ls hls
        rw [← hm, ← distinct_pairs _ β (holds g ρ σ β φ) (fun _ => false) ls hp, ← ev1 _ β (holds g ρ σ β φ)]
        simp [comb, List.all_map, Function.comp_def]

end Z3Checker
