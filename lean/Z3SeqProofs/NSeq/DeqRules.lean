import Z3SeqProofs.NSeq.EqRules

/-!
# Disequation rules of the word-equation facet

The disequation facet (`deq_facet`, `seq_eq_facet.cpp`) holds the word
disequations of a node. It reacts to the substitutions of the other facets
but never makes one itself (the closing comment of `deq_facet::simplify`):
it simplifies its disequations, reduces an empty side to a length
constraint, and splits on lengths. This module proves its steps sound for
the walk invariant of `Constraint.lean` and the node invariant of
`EqRules.lean`.

* **Entry** (`theory_nseq::new_diseq_eh`). Both sides are tokenized through
  the substitution log of the root (`theory_nseq::tokenize`, which calls
  `eq_facet::eliminate`), which joins the dependencies of the substitutions
  it uses, and added as a disequation (`seq-deq-tokenize`):
  `NodeInv.elimNeq`. If one side is the empty sequence, the other side `w`
  gets `len(w) > 0` under the input dependency alone (`seq-deq-nonempty`)
  and, for strings, the membership of its eliminated tokens in `Σ⁺`
  (`seq-deq-nonempty-language`): `NodeInv.deqEmptySide`. For other
  sequences `NodeInv.mono` drops the membership.
* **Substitution.** `deq_facet::apply_subst` rewrites both sides and joins
  the dependency of the substitution into each disequation it touches
  (`seq-deq-substitute`): `walkInv_substFacts`, where a null dependency is
  the empty join.
* **`deq_facet::simplify`**:
  - If `reduce_eq` finds a clash, the equation is false, so the
    disequation holds (`neq_of_reduce_clash`) and is removed.
  - Common prefixes and suffixes are cancelled (`seq-deq-cancel`,
    `cancelDeq`). The cancelled disequation is equivalent to the original
    (`cancelDeq_neq_iff`, `WalkInv.deqCancel`).
  - Two empty sides are a conflict (`seq-deq-identical`);
    `WalkInv.deqIdentical` covers any two identical sides.
  - Distinct leading units prove the disequation (`neq_of_dist_heads`),
    which is removed.
* **`deq_propagation::propagate`** runs `simplify` and reports its
  conflict. A disequation with an empty side is replaced by `len > 0` of
  the other side (`seq-deq-nonempty`, `WalkInv.deqNonempty`), where the
  static `mk_side_len` is `lenW`. The quantifier pre-check of
  `theory_nseq::propagate` runs the same `simplify`.
* **`deq_split::split`** takes the first disequation `L ≠ R`. Two units
  become a character disequality (`seq-deq-char`, `WalkInv.deqChar`), which
  `ambient_ref::add_assumption` also hands to the SMT core. Otherwise there
  are three branches (`deqSplit`): `len(L) < len(R)`
  (`seq-deq-length-less`) and, in `deq_split::iterator::next`,
  `len(R) < len(L)` (`seq-deq-length-greater`) and the equal-length case
  (`seq-deq-length-equal`): `L = w·a·u'`, `R = w·b·v'`, `len(u') = len(v')`
  and `a ≠ b`. Each branch removes the disequation
  (`deq_facet::remove_disequation_trailed`). Some branch holds whenever the
  disequation does (`deqSplit_exhaustive`, which cuts at the first
  difference, `deqCut`), and every branch entails it (`deqSplit_sound`).
  The split keeps the walk and the node invariant (`WalkInv.deqSplit`,
  `NodeInv.deqSplit`); it does not substitute, so the log is kept.
* **Skolems.** The `w`, `a`, `b`, `u'` and `v'` of the equal-length case
  (callers `diseq.w` to `diseq.v'`) are fresh constants that
  `ambient_context_i::mk_fresh_var` memoizes by their caller and the two
  sides, so each has one definition: its part of the first difference of
  the two sides (`deqSks`). The five symbols are distinct, since their
  callers differ, and fresh for the two sides, which are older than the
  constants they key. So they form a well-ordered table
  (`deqSks_wellOrdered`), and a valuation that meets their definitions
  agrees with the cut (`deqSks_agrees`).

Modelling choices:

* Removing a disequation is `WalkInv.mono`. A replacement entails the fact
  it replaces (`cancelDeq_neq_iff`, `neq_nil_left_iff`, `neq_units_iff`),
  and a disequation that is removed as proved holds whenever the oracles
  are sound (`neq_of_reduce_clash`, `neq_of_dist_heads`).
* `reduce_eq` is covered by its contract `ReduceSound`, and `are_distinct`
  is the oracle `dist`, as in `EqRules.lean`.
* Token identity in the cancellation of `deq_facet::simplify` (pointer
  equality of hash-consed terms) is `DecidableEq` on tokens.
* `deq_facet::disequation::equals` identifies `L ≠ R` with `R ≠ L`
  (`Cstr.holds_neq_comm`).
* Outside the equal-length case the skolems are unconstrained; there the
  cut fills the characters with a default `dflt`.
* Powers (`deq_facet::merge_adjacent`, called by
  `deq_propagation::propagate`: `seq-deq-merge-powers`) are not modelled,
  nor are disequations of regexes (`seq-regex-input` in
  `theory_nseq::new_diseq_eh`).
-/

namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

/-! ## Cancellation and the first difference -/

/-- A common prefix `P`, then a common suffix `Q` of the rests. -/
theorem cancel_frame {β : Type} {l r P p₁ p₂ Q s₁ s₂ : List β} (h1 : l = P ++ p₁)
    (h2 : r = P ++ p₂) (h3 : p₁.reverse = Q ++ s₁) (h4 : p₂.reverse = Q ++ s₂) :
    l = P ++ s₁.reverse ++ Q.reverse ∧ r = P ++ s₂.reverse ++ Q.reverse := by
  have e1 : p₁ = s₁.reverse ++ Q.reverse := by
    rw [← List.reverse_reverse p₁, h3, List.reverse_append]
  have e2 : p₂ = s₂.reverse ++ Q.reverse := by
    rw [← List.reverse_reverse p₂, h4, List.reverse_append]
  exact ⟨by rw [h1, e1, List.append_assoc], by rw [h2, e2, List.append_assoc]⟩

/-- The first difference of two lists: the common prefix `w`, the two
elements `a` and `b` that differ, and the two rests `u` and `v`. -/
structure DeqCut (β : Type) where
  w : List β
  a : β
  b : β
  u : List β
  v : List β

/-- One more element of common prefix. -/
def DeqCut.cons {β : Type} (x : β) (c : DeqCut β) : DeqCut β := { c with w := x :: c.w }

section Lists
variable {β : Type} [DecidableEq β]

/-- Drop the longest common prefix of two lists (the prefix loop of
`seq-deq-cancel`). -/
def dropCommon : List β → List β → List β × List β
  | x :: l, y :: r => if x = y then dropCommon l r else (x :: l, y :: r)
  | l, r => (l, r)

theorem dropCommon_cons (x y : β) (l r : List β) :
    dropCommon (x :: l) (y :: r) = if x = y then dropCommon l r else (x :: l, y :: r) := rfl

theorem dropCommon_spec : ∀ l r : List β,
    ∃ P, l = P ++ (dropCommon l r).1 ∧ r = P ++ (dropCommon l r).2
  | x :: l, y :: r => by
    by_cases hxy : x = y
    · have e := (dropCommon_cons x y l r).trans (ite_eq_left hxy)
      rw [e]
      obtain ⟨P, h1, h2⟩ := dropCommon_spec l r
      refine ⟨x :: P, congrArg (x :: ·) h1, ?_⟩
      rw [← hxy]
      exact congrArg (x :: ·) h2
    · have e := (dropCommon_cons x y l r).trans (ite_eq_right hxy)
      rw [e]
      exact ⟨[], rfl, rfl⟩
  | [], _ => ⟨[], rfl, rfl⟩
  | _ :: _, [] => ⟨[], rfl, rfl⟩

/-- Cancel the common prefix and then the common suffix of two lists
(`seq-deq-cancel`). -/
def cancelDeq (l r : List β) : List β × List β :=
  let p := dropCommon l r
  let s := dropCommon p.1.reverse p.2.reverse
  (s.1.reverse, s.2.reverse)

theorem cancelDeq_spec (l r : List β) :
    ∃ P Q, l = P ++ (cancelDeq l r).1 ++ Q ∧ r = P ++ (cancelDeq l r).2 ++ Q := by
  obtain ⟨P, h1, h2⟩ := dropCommon_spec l r
  obtain ⟨Q, h3, h4⟩ := dropCommon_spec (dropCommon l r).1.reverse (dropCommon l r).2.reverse
  exact ⟨P, Q.reverse, cancel_frame h1 h2 h3 h4⟩

/-- The first position where two lists differ. If one list is a prefix of
the other, the elements of the cut are `dflt`. -/
def deqCut (dflt : β) : List β → List β → DeqCut β
  | x :: l, y :: r => if x = y then (deqCut dflt l r).cons x else ⟨[], x, y, l, r⟩
  | l, r => ⟨[], dflt, dflt, l, r⟩

theorem deqCut_cons (dflt x y : β) (l r : List β) :
    deqCut dflt (x :: l) (y :: r) =
      if x = y then (deqCut dflt l r).cons x else ⟨[], x, y, l, r⟩ := rfl

/-- Two different lists of the same length differ at their cut. -/
theorem deqCut_spec (dflt : β) : ∀ l r : List β, l.length = r.length → l ≠ r →
    l = (deqCut dflt l r).w ++ (deqCut dflt l r).a :: (deqCut dflt l r).u ∧
      r = (deqCut dflt l r).w ++ (deqCut dflt l r).b :: (deqCut dflt l r).v ∧
      (deqCut dflt l r).a ≠ (deqCut dflt l r).b
  | [], [], _, hne => absurd rfl hne
  | [], _ :: r, hl, _ => by
    have h : 0 = r.length + 1 := hl
    omega
  | _ :: l, [], hl, _ => by
    have h : l.length + 1 = 0 := hl
    omega
  | x :: l, y :: r, hl, hne => by
    by_cases hxy : x = y
    · have e := (deqCut_cons dflt x y l r).trans (ite_eq_left hxy)
      rw [e]
      have hl' : l.length = r.length := by
        have h : l.length + 1 = r.length + 1 := hl
        omega
      have hne' : l ≠ r := fun h => hne (by rw [hxy, h])
      obtain ⟨h1, h2, h3⟩ := deqCut_spec dflt l r hl' hne'
      refine ⟨congrArg (x :: ·) h1, ?_, h3⟩
      rw [← hxy]
      exact congrArg (x :: ·) h2
    · have e := (deqCut_cons dflt x y l r).trans (ite_eq_right hxy)
      rw [e]
      exact ⟨rfl, rfl, hxy⟩

end Lists

/-! ## Disequations of words -/

/-- A common frame does not change whether two words differ. -/
theorem neq_iff_of_frame (V : Asg σ S C I) (P Q l r : Word σ S C) :
    evalW V (P ++ l ++ Q) ≠ evalW V (P ++ r ++ Q) ↔ evalW V l ≠ evalW V r :=
  not_congr ((evalW_append_right_iff V Q (P ++ l) (P ++ r)).trans (evalW_append_left_iff V P l r))

/-- A word differs from `ε` iff its length is positive (`seq-deq-nonempty`). -/
theorem neq_nil_left_iff (V : Asg σ S C I) (w : Word σ S C) :
    evalW V [] ≠ evalW V w ↔ 0 < lenW V w := by
  show ([] : List σ) ≠ evalW V w ↔ 0 < (evalW V w).length
  exact ne_comm.trans List.length_pos_iff.symm

theorem neq_nil_right_iff (V : Asg σ S C I) (w : Word σ S C) :
    evalW V w ≠ evalW V [] ↔ 0 < lenW V w := by
  show evalW V w ≠ ([] : List σ) ↔ 0 < (evalW V w).length
  exact List.length_pos_iff.symm

/-- Two units differ iff their characters do (`seq-deq-char`). -/
theorem neq_units_iff (V : Asg σ S C I) (a b : CharTerm σ C) :
    evalW V [.ch a] ≠ evalW V [.ch b] ↔ a.eval V ≠ b.eval V :=
  not_congr ⟨fun h => ((evalW_ch_cons_eq_iff V a b [] []).mp h).1,
    fun h => (evalW_ch_cons_eq_iff V a b [] []).mpr ⟨h, rfl⟩⟩

/-- A clash of `reduce_eq` proves the disequation (`deq_facet::simplify`). -/
theorem neq_of_reduce_clash {V : Asg σ S C I}
    {reduce : Word σ S C → Word σ S C → Option (Reduced σ S C I)} (hred : ReduceSound V reduce)
    {L R : Word σ S C} (hnone : reduce L R = none) : evalW V L ≠ evalW V R := fun he => by
  obtain ⟨_, hr, _⟩ := hred L R he
  exact Option.some_ne_none _ (hr.symm.trans hnone)

/-- Distinct leading units prove the disequation (`deq_facet::simplify`). -/
theorem neq_of_dist_heads {V : Asg σ S C I} {dist : CharTerm σ C → CharTerm σ C → Bool}
    (hdist : ∀ a b, dist a b = true → a.eval V ≠ b.eval V) {a b : CharTerm σ C}
    (hd : dist a b = true) (L R : Word σ S C) : evalW V (.ch a :: L) ≠ evalW V (.ch b :: R) :=
  fun he => hdist a b hd ((evalW_ch_cons_eq_iff V a b L R).mp he).1

/-- The value of `w·a·u` for a string `w`, a character `a` and a string `u`. -/
theorem evalW_cut (V : Asg σ S C I) (w u : S) (a : C) :
    evalW V ([.var w, .ch (.cvar a), .var u] : Word σ S C) = V.str w ++ V.ch a :: V.str u := by
  show V.str w ++ ([V.ch a] ++ (V.str u ++ [])) = _
  rw [List.append_nil, List.singleton_append]

/-- `deq_facet::disequation::equals` identifies a disequation with its mirror. -/
theorem Cstr.holds_neq_comm [EBA α σ] (T : Transitions α) (V : Asg σ S C I) (L R : Word σ S C) :
    (Cstr.neq L R : Cstr α σ S C I).Holds T V ↔ (Cstr.neq R L : Cstr α σ S C I).Holds T V := by
  show evalW V L ≠ evalW V R ↔ evalW V R ≠ evalW V L
  exact ne_comm

/-- Cancelling a common prefix and suffix does not change whether two words
differ (`seq-deq-cancel`). -/
theorem cancelDeq_neq_iff [DecidableEq σ] [DecidableEq S] [DecidableEq C] (V : Asg σ S C I)
    (L R : Word σ S C) :
    evalW V (cancelDeq L R).1 ≠ evalW V (cancelDeq L R).2 ↔ evalW V L ≠ evalW V R := by
  obtain ⟨P, Q, hl, hr⟩ := cancelDeq_spec L R
  have h := neq_iff_of_frame V P Q (cancelDeq L R).1 (cancelDeq L R).2
  rw [← hl, ← hr] at h
  exact h.symm

/-! ## The skolems of the equal-length case -/

/-- The skolems `w`, `a`, `b`, `u'` and `v'` have the values of the cut `c`. -/
def DeqCut.Agrees (c : DeqCut σ) (V : Asg σ S C I) (w : S) (a b : C) (u v : S) : Prop :=
  V.str w = c.w ∧ V.ch a = c.a ∧ V.ch b = c.b ∧ V.str u = c.u ∧ V.str v = c.v

section Skolems
variable [DecidableEq σ]

/-- The cut of two words reads only their variables. -/
theorem deqCut_congr (dflt : σ) {V V' : Asg σ S C I} {L R : Word σ S C}
    (h : ∀ v ∈ (varsW L ++ varsW R : List (Var S C I)), V.AgreeOn V' v) :
    deqCut dflt (evalW V L) (evalW V R) = deqCut dflt (evalW V' L) (evalW V' R) := by
  have hL : evalW V L = evalW V' L :=
    evalW_congr_vars fun v hv => h v (List.mem_append_left _ hv)
  have hR : evalW V R = evalW V' R :=
    evalW_congr_vars fun v hv => h v (List.mem_append_right _ hv)
  rw [hL, hR]

/-- A string skolem of the equal-length case: its part `f` of the cut of
the two sides. -/
def deqSkStr [DecidableEq S] (dflt : σ) (L R : Word σ S C) (x : S) (f : DeqCut σ → List σ)
    (hx : Var.str x ∉ (varsW L ++ varsW R : List (Var S C I))) : Skolem σ S C I :=
  Skolem.ofStr x (varsW L ++ varsW R) (fun V => f (deqCut dflt (evalW V L) (evalW V R))) hx
    fun _ _ hr => congrArg f (deqCut_congr dflt hr)

/-- A character skolem of the equal-length case. -/
def deqSkCh [DecidableEq C] (dflt : σ) (L R : Word σ S C) (x : C) (f : DeqCut σ → σ)
    (hx : Var.ch x ∉ (varsW L ++ varsW R : List (Var S C I))) : Skolem σ S C I :=
  Skolem.ofCh x (varsW L ++ varsW R) (fun V => f (deqCut dflt (evalW V L) (evalW V R))) hx
    fun _ _ hr => congrArg f (deqCut_congr dflt hr)

/-- The skolems `w`, `a`, `b`, `u'` and `v'` of the disequation `L ≠ R`
(`deq_split::iterator::next`), keyed by its two sides. -/
def deqSks [DecidableEq S] [DecidableEq C] (dflt : σ) (L R : Word σ S C) (w : S) (a b : C)
    (u v : S)
    (hfresh : ∀ x ∈ ([.str w, .ch a, .ch b, .str u, .str v] : List (Var S C I)),
      x ∉ (varsW L ++ varsW R : List (Var S C I))) : List (Skolem σ S C I) :=
  [deqSkStr dflt L R w DeqCut.w (hfresh _ List.mem_cons_self),
    deqSkCh dflt L R a DeqCut.a (hfresh _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    deqSkCh dflt L R b DeqCut.b
      (hfresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    deqSkStr dflt L R u DeqCut.u (hfresh _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
    deqSkStr dflt L R v DeqCut.v (hfresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))]

/-- A valuation that meets the definitions of the skolems agrees with the
cut of the two sides. -/
theorem deqSks_agrees [DecidableEq S] [DecidableEq C] {dflt : σ} {L R : Word σ S C} {w : S}
    {a b : C} {u v : S}
    {hfresh : ∀ x ∈ ([.str w, .ch a, .ch b, .str u, .str v] : List (Var S C I)),
      x ∉ (varsW L ++ varsW R : List (Var S C I))}
    {ks : List (Skolem σ S C I)} (hk : deqSks dflt L R w a b u v hfresh ⊆ ks)
    {V : Asg σ S C I} (hV : SkSat ks V) :
    (deqCut dflt (evalW V L) (evalW V R)).Agrees V w a b u v :=
  ⟨hV _ (hk List.mem_cons_self), hV _ (hk (List.mem_cons_of_mem _ List.mem_cons_self)),
    hV _ (hk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    hV _ (hk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))),
    hV _ (hk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩

/-- The skolems form a well-ordered table: their symbols are distinct, and
none of them is read by a definition. -/
theorem deqSks_wellOrdered [DecidableEq S] [DecidableEq C] (dflt : σ) (L R : Word σ S C)
    {w : S} {a b : C} {u v : S}
    (hfresh : ∀ x ∈ ([.str w, .ch a, .ch b, .str u, .str v] : List (Var S C I)),
      x ∉ (varsW L ++ varsW R : List (Var S C I)))
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) (hab : a ≠ b) :
    SkWellOrdered (deqSks dflt L R w a b u v hfresh) := by
  have hvars : (deqSks dflt L R w a b u v hfresh).map Skolem.var =
      [.str w, .ch a, .ch b, .str u, .str v] := rfl
  have hreads : (deqSks dflt L R w a b u v hfresh).map Skolem.reads =
      List.replicate 5 (varsW L ++ varsW R) := rfl
  refine skWellOrdered_of_nodup ?_ fun k hk k' hk' hm => ?_
  · rw [hvars]
    simp [hwu, hwv, huv, hab]
  · have hk1 := List.mem_map_of_mem (f := Skolem.reads) hk
    rw [hreads] at hk1
    have hr := List.eq_of_mem_replicate hk1
    have hk2 := List.mem_map_of_mem (f := Skolem.var) hk'
    rw [hvars] at hk2
    rw [hr] at hm
    exact hfresh _ hk2 hm

end Skolems

/-! ## The split -/

/-- The three branches of `deq_split` for `L ≠ R` (`seq-deq-length-less`,
`seq-deq-length-greater` and `seq-deq-length-equal`). None of them
substitutes. -/
def deqSplit (L R : Word σ S C) (w : S) (a b : C) (u v : S) : List (Branch α σ S C I) :=
  [⟨none, [.lenLt L R]⟩, ⟨none, [.lenLt R L]⟩,
    ⟨none, [.eq L [.var w, .ch (.cvar a), .var u], .eq R [.var w, .ch (.cvar b), .var v],
      .lenEq [.var u] [.var v], .neq [.ch (.cvar a)] [.ch (.cvar b)]]⟩]

theorem deqSplit_subst {L R : Word σ S C} {w u v : S} {a b : C} {br : Branch α σ S C I}
    (hbr : br ∈ deqSplit L R w a b u v) : br.subst = none := by
  rcases List.mem_cons.mp hbr with rfl | hbr
  · rfl
  rcases List.mem_cons.mp hbr with rfl | hbr
  · rfl
  rcases List.mem_singleton.mp hbr with rfl
  rfl

section Steps
variable [EBA α σ]

/-- Some branch of the split holds whenever the disequation does, with the
skolems at the cut of the two sides. -/
theorem deqSplit_exhaustive [DecidableEq σ] (T : Transitions α) {V : Asg σ S C I}
    {L R : Word σ S C} {dflt : σ} {w u v : S} {a b : C}
    (hk : (deqCut dflt (evalW V L) (evalW V R)).Agrees V w a b u v)
    (hne : evalW V L ≠ evalW V R) :
    ∃ br ∈ deqSplit (α := α) (I := I) L R w a b u v, br.Holds T V := by
  rcases Nat.lt_trichotomy (lenW V L) (lenW V R) with hlt | heq | hgt
  · refine ⟨_, List.mem_cons_self, trivial, fun c hc => ?_⟩
    rcases List.mem_singleton.mp hc with rfl
    exact hlt
  · obtain ⟨h1, h2, h3⟩ := deqCut_spec dflt (evalW V L) (evalW V R) heq hne
    obtain ⟨hw, ha, hb, hu, hv⟩ := hk
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), trivial,
      fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · show evalW V L = evalW V [.var w, .ch (.cvar a), .var u]
      rw [evalW_cut, hw, ha, hu]
      exact h1
    rcases List.mem_cons.mp hc with rfl | hc
    · show evalW V R = evalW V [.var w, .ch (.cvar b), .var v]
      rw [evalW_cut, hw, hb, hv]
      exact h2
    rcases List.mem_cons.mp hc with rfl | hc
    · show lenW V [.var u] = lenW V [.var v]
      rw [lenW_var, lenW_var, hu, hv]
      have l1 := congrArg List.length h1
      have l2 := congrArg List.length h2
      simp only [List.length_append, List.length_cons] at l1 l2
      have : (evalW V L).length = (evalW V R).length := heq
      omega
    rcases List.mem_singleton.mp hc with rfl
    exact (neq_units_iff V _ _).mpr fun e => h3 (ha.symm.trans (e.trans hb))
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, trivial, fun c hc => ?_⟩
    rcases List.mem_singleton.mp hc with rfl
    exact hgt

/-- Every branch of the split entails the disequation. -/
theorem deqSplit_sound {T : Transitions α} {V : Asg σ S C I} {L R : Word σ S C} {w u v : S}
    {a b : C} {br : Branch α σ S C I} (hbr : br ∈ deqSplit L R w a b u v)
    (hh : br.Holds T V) : evalW V L ≠ evalW V R := by
  rcases List.mem_cons.mp hbr with rfl | hbr
  · have h : lenW V L < lenW V R := hh.2 _ List.mem_cons_self
    exact fun he => Nat.ne_of_lt h (congrArg List.length he)
  rcases List.mem_cons.mp hbr with rfl | hbr
  · have h : lenW V R < lenW V L := hh.2 _ List.mem_cons_self
    exact fun he => Nat.ne_of_lt h (congrArg List.length he).symm
  rcases List.mem_singleton.mp hbr with rfl
  have h1 : evalW V L = evalW V [.var w, .ch (.cvar a), .var u] := hh.2 _ List.mem_cons_self
  have h2 : evalW V R = evalW V [.var w, .ch (.cvar b), .var v] :=
    hh.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h4 : evalW V [.ch (.cvar a)] ≠ evalW V [.ch (.cvar b)] :=
    hh.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  rw [evalW_cut] at h1
  rw [evalW_cut] at h2
  intro he
  have e := List.append_cancel_left (h1.symm.trans (he.trans h2))
  exact (neq_units_iff V _ _).mp h4 (List.cons.inj e).1

/-! ## Steps that keep the walk invariant -/

/-- Two identical sides are a conflict (`seq-deq-identical`). -/
theorem WalkInv.deqIdentical {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {L : Word σ S C} {d : List Λ}
    (hf : (⟨.neq L L, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D) : False :=
  h _ hf hdD rfl

/-- A disequation with an empty side becomes `len > 0` of the other side
(`seq-deq-nonempty` in `deq_propagation::propagate`). -/
theorem WalkInv.deqNonempty {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {d : List Λ}
    (hf : (⟨.neq [] w, d⟩ : DFact α σ S C I Λ) ∈ fs ∨
      (⟨.neq w [], d⟩ : DFact α σ S C I Λ) ∈ fs) :
    WalkInv T V D (⟨.lenPos w, d⟩ :: fs) := by
  refine h.cons fun hdD => ?_
  rcases hf with hf | hf
  · exact (neq_nil_left_iff V w).mp (h _ hf hdD)
  · exact (neq_nil_right_iff V w).mp (h _ hf hdD)

/-- Two units become a character disequality (`seq-deq-char`). -/
theorem WalkInv.deqChar {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {a b : CharTerm σ C} {d : List Λ}
    (hf : (⟨.neq [.ch a] [.ch b], d⟩ : DFact α σ S C I Λ) ∈ fs) :
    WalkInv T V D (⟨.chNe a b, d⟩ :: fs) :=
  h.cons fun hdD => (neq_units_iff V a b).mp (h _ hf hdD)

section NodeWalk
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- Cancelling a common prefix and suffix (`seq-deq-cancel`) keeps the walk
invariant. -/
theorem WalkInv.deqCancel {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.neq L R, d⟩ : DFact α σ S C I Λ) ∈ fs) :
    WalkInv T V D (⟨.neq (cancelDeq L R).1 (cancelDeq L R).2, d⟩ :: fs) :=
  h.cons fun hdD => (cancelDeq_neq_iff V L R).mpr (h _ hf hdD)

/-- The split (`deq_split::split`, `deq_split::iterator::next`) keeps the
walk invariant: with the skolems at the cut of the two sides, the walk can
enter a branch, after dropping any facts. -/
theorem WalkInv.deqSplit {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.neq L R, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D) {dflt : σ} {w u v : S}
    {a b : C} (hk : (deqCut dflt (evalW V L) (evalW V R)).Agrees V w a b u v) :
    ∃ br ∈ deqSplit (α := α) (I := I) L R w a b u v,
      ∀ fs', fs' ⊆ fs → WalkInv T V D (br.apply d fs') := by
  obtain ⟨br, hbr, hB⟩ := deqSplit_exhaustive T hk (h _ hf hdD)
  exact ⟨br, hbr, fun _ hsub => walkInv_apply (h.mono hsub) fun _ => hB⟩

/-- The split keeps the node invariant. It does not substitute, so the log
is kept. -/
theorem NodeInv.deqSplit {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {L R : Word σ S C} {d : List Λ}
    (hf : (⟨.neq L R, d⟩ : DFact α σ S C I Λ) ∈ fs) (hdD : d ⊆ D) {dflt : σ} {w u v : S}
    {a b : C} (hk : (deqCut dflt (evalW V L) (evalW V R)).Agrees V w a b u v) :
    ∃ br ∈ deqSplit (α := α) (I := I) L R w a b u v,
      ∀ fs', fs' ⊆ fs → NodeInv T V D (br.apply d fs') log := by
  obtain ⟨br, hbr, hB⟩ := deqSplit_exhaustive T hk (h.walk _ hf hdD)
  refine ⟨br, hbr, fun _ hsub => ?_⟩
  have h' := h.apply (d := d) (fun _ => hB) hsub
  rw [deqSplit_subst hbr] at h'
  exact h'

/-- An empty side at entry (`theory_nseq::new_diseq_eh`): the other side `w`
gets `len(w) > 0` (`seq-deq-nonempty`) and, eliminated through the log, the
membership in `Σ⁺` (`seq-deq-nonempty-language`). -/
theorem NodeInv.deqEmptySide {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} {log : List (SubstEntry σ S C Λ)}
    (h : NodeInv T V D fs log) {w : Word σ S C} {d : List Λ}
    (hc : d ⊆ D → evalW V w ≠ []) (n : Nat) :
    NodeInv T V D (⟨.lenPos w, d⟩ ::
      ⟨.mem (elim log n w).1 (.memb RE.dotPlus), d ++ (elim log n w).2⟩ :: fs) log := by
  have h' := h.elimMem (w := w) (v := .memb RE.dotPlus) (d := d)
    (fun hdD => (View.holds_memb T RE.dotPlus _).mpr ((L_dotPlus _).mpr (hc hdD))) n
  exact h'.withWalk (h'.walk.cons fun hdD => List.length_pos_iff.mpr (hc hdD))

end NodeWalk

end Steps

/-! ## Examples -/

section Examples

/-- Cancelling the common prefix `1` and the common suffix `4`. -/
example : cancelDeq [1, 2, 3, 4] [1, 5, 4] = ([2, 3], [5]) := rfl

/-- The first difference of `1·2·3` and `1·2·4`. -/
example : deqCut 0 [1, 2, 3] [1, 2, 4] = ⟨[1, 2], 3, 4, [], []⟩ := rfl

/-- `x·1·y ≠ x·2·y` cancels to `1 ≠ 2`. -/
example :
    cancelDeq (β := Tok Nat Nat Nat) [.var 0, .ch (.lit 1), .var 1]
      [.var 0, .ch (.lit 2), .var 1] = ([.ch (.lit 1)], [.ch (.lit 2)]) := rfl

end Examples

end Z3SeqProofs.NSeq
