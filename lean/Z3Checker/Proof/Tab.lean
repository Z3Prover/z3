/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The key table's invariants: members below their key, and the complement id of every key
evaluates to the negation of the key, in every model. `intern` and `flatten` keep them.
-/
import Z3Checker.Proof.Lin

namespace Z3Checker

def KNode.members : KNode → List Nat
  | .and ks => ks.toList
  | .or ks => ks.toList
  | _ => []

theorem KNode.evalWith_congr (ρ : IVal) (β nv : Nat → Bool) (k : KNode) (s s' : Nat → Bool)
    (h : ∀ c ∈ k.members, s c = s' c) : k.evalWith ρ β nv s = k.evalWith ρ β nv s' := by
  cases k <;> simp_all [KNode.evalWith, KNode.members, Array.all_eq, Array.any_eq] <;>
    first
    | (apply congrArg; funext i; split <;> simp_all)
    | skip

theorem keyEval_unfold (ks : Array KNode) (ρ : IVal) (β nv : Nat → Bool) (i : Nat) :
    keyEval ks ρ β nv i = match ks[i]? with
      | none => false
      | some k => k.evalWith ρ β nv (fun c => if c < i then keyEval ks ρ β nv c else false) := by
  rw [keyEval]; split <;> simp_all

/-- `b` extends `a`. -/
def Prefix (a b : Array KNode) : Prop := ∀ i, i < a.size → b[i]? = a[i]?

theorem keyEval_prefix (ρ : IVal) (β nv : Nat → Bool) {a b : Array KNode} (h : Prefix a b) :
    ∀ i, i < a.size → keyEval b ρ β nv i = keyEval a ρ β nv i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [keyEval_unfold b, keyEval_unfold a, h i hi]
    split
    · rfl
    · apply KNode.evalWith_congr
      intro c _
      by_cases hc : c < i
      · simp [hc, ih c hc (by omega)]
      · simp [hc]

/-- With members below `i`, key `i` evaluates through `keyEval` itself. -/
theorem keyEval_of_get (ks : Array KNode) (ρ : IVal) (β nv : Nat → Bool) {i : Nat} {k : KNode}
    (hk : ks[i]? = some k) (hm : ∀ c ∈ k.members, c < i) :
    keyEval ks ρ β nv i = k.evalWith ρ β nv (keyEval ks ρ β nv) := by
  rw [keyEval_unfold, hk]
  simp only
  apply KNode.evalWith_congr
  intro c hc
  simp [hm c hc]

/-- The invariants of a key table. -/
structure Tab.Good (tab : Tab) : Prop where
  size_eq : tab.neg.size = tab.nodes.size
  wf : ∀ (i : Nat) (k : KNode), tab.nodes[i]? = some k → ∀ c ∈ k.members, c < i
  neg_lt : ∀ i, i < tab.nodes.size → tab.negOf i < tab.nodes.size
  neg_eval : ∀ (ρ : IVal) (β nv : Nat → Bool) i, i < tab.nodes.size →
    keyEval tab.nodes ρ β nv (tab.negOf i) = !keyEval tab.nodes ρ β nv i

/-- `t'` extends `t`. -/
structure Tab.Le (t t' : Tab) : Prop where
  nodes : Prefix t.nodes t'.nodes
  size : t.nodes.size ≤ t'.nodes.size
  negOf : ∀ i, i < t.nodes.size → t'.negOf i = t.negOf i

theorem Tab.Le.refl (t : Tab) : t.Le t := ⟨fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem Tab.Le.trans {a b c : Tab} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun i hi => by rw [h2.nodes i (by have := h1.size; omega), h1.nodes i hi],
   Nat.le_trans h1.size h2.size,
   fun i hi => by rw [h2.negOf i (by have := h1.size; omega), h1.negOf i hi]⟩

theorem Tab.Le.keyEval {t t' : Tab} (h : t.Le t') (ρ : IVal) (β nv : Nat → Bool) {i : Nat}
    (hi : i < t.nodes.size) : keyEval t'.nodes ρ β nv i = keyEval t.nodes ρ β nv i :=
  keyEval_prefix ρ β nv h.nodes i hi

@[simp] theorem normLe_members (t : Lin) : (normLe t).members = [] := by
  unfold normLe; split <;> rfl
@[simp] theorem normLt_members (t : Lin) : (normLt t).members = [] := by
  unfold normLt; repeat (first | rfl | split)
@[simp] theorem normEq_members (t : Lin) (p : Bool) : (normEq t p).members = [] := by
  unfold normEq; repeat (first | rfl | split)

theorem negNode_members {tab : Tab} (hg : tab.Good) (k : KNode)
    (hk : ∀ c ∈ k.members, c < tab.nodes.size) :
    ∀ c ∈ (tab.negNode k).members, c < tab.nodes.size := by
  cases k with
  | and ks | or ks =>
    simp only [KNode.members] at hk
    simp only [Tab.negNode, KNode.members, Array.toList_map, List.mem_map]
    rintro c ⟨a, ha, rfl⟩
    exact hg.neg_lt a (hk a ha)
  | le t => simp [Tab.negNode]
  | lt t => simp [Tab.negNode]
  | _ => simp [Tab.negNode, KNode.members]

theorem List.any_eq_not_all_of {l : List Nat} {f g : Nat → Bool} {P : Nat → Prop}
    (_ : ∀ c ∈ l, P c) (h : ∀ c ∈ l, f c = !g c) : (l.any (f ∘ id)) = !(l.all g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp_all

theorem List.all_eq_not_any_of {l : List Nat} {f g : Nat → Bool} {P : Nat → Prop}
    (_ : ∀ c ∈ l, P c) (h : ∀ c ∈ l, f c = !g c) : (l.all (f ∘ id)) = !(l.any g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp_all

theorem negNode_eval {tab : Tab} (hg : tab.Good) (ρ : IVal) (β nv : Nat → Bool) (k : KNode)
    (hk : ∀ c ∈ k.members, c < tab.nodes.size) :
    (tab.negNode k).evalWith ρ β nv (keyEval tab.nodes ρ β nv) =
      !(k.evalWith ρ β nv (keyEval tab.nodes ρ β nv)) := by
  cases k with
  | le t =>
    simp only [Tab.negNode]; rw [normLt_eval]; simp only [KNode.evalWith, Lin.eval_neg]
    by_cases h : t.eval ρ ≤ 0 <;> simp [h] <;> grind
  | lt t =>
    simp only [Tab.negNode]; rw [normLe_eval]; simp only [KNode.evalWith, Lin.eval_neg]
    by_cases h : t.eval ρ < 0 <;> simp [h] <;> grind
  | eq t p => cases p <;> simp [Tab.negNode, KNode.evalWith]
  | b v p => cases p <;> simp [Tab.negNode, KNode.evalWith]
  | atom n p => cases p <;> simp [Tab.negNode, KNode.evalWith]
  | const v => simp [Tab.negNode, KNode.evalWith]
  | and ks =>
    simp only [KNode.members] at hk
    simp only [Tab.negNode, KNode.evalWith]
    rw [← Array.any_toList, ← Array.all_toList, Array.toList_map, List.any_map]
    exact List.any_eq_not_all_of hk (fun c hc => hg.neg_eval ρ β nv c (hk c hc))
  | or ks =>
    simp only [KNode.members] at hk
    simp only [Tab.negNode, KNode.evalWith]
    rw [← Array.any_toList, ← Array.all_toList, Array.toList_map, List.all_map]
    exact List.all_eq_not_any_of hk (fun c hc => hg.neg_eval ρ β nv c (hk c hc))

theorem Tab.find?_spec {tab : Tab} {k : KNode} {i : Nat} (h : tab.find? k = some i) :
    tab.nodes[i]? = some k := by
  unfold Tab.find? at h
  split at h
  · split at h
    · rename_i hk; simp at h; subst h; simpa using hk
    · simp at h
  · simp at h

theorem Tab.find?_lt {tab : Tab} {k : KNode} {i : Nat} (h : tab.find? k = some i) :
    i < tab.nodes.size := by
  have := Tab.find?_spec h
  exact (Array.getElem?_eq_some_iff.mp this).1

/-- A table that extends a good one is good when its new keys are. -/
theorem Tab.Good.extend {tab tab' : Tab} (hg : tab.Good) (hle : tab.Le tab')
    (hsize : tab'.neg.size = tab'.nodes.size)
    (hwf : ∀ i, tab.nodes.size ≤ i → ∀ (k : KNode), tab'.nodes[i]? = some k → ∀ c ∈ k.members, c < i)
    (hlt : ∀ i, tab.nodes.size ≤ i → i < tab'.nodes.size → tab'.negOf i < tab'.nodes.size)
    (heval : ∀ (ρ : IVal) (β nv : Nat → Bool) i, tab.nodes.size ≤ i → i < tab'.nodes.size →
      keyEval tab'.nodes ρ β nv (tab'.negOf i) = !keyEval tab'.nodes ρ β nv i) : tab'.Good where
  size_eq := hsize
  wf := by
    intro i k hk
    by_cases hi : i < tab.nodes.size
    · rw [hle.nodes i hi] at hk; exact hg.wf i k hk
    · exact hwf i (by omega) k hk
  neg_lt := by
    intro i hi
    by_cases hi' : i < tab.nodes.size
    · rw [hle.negOf i hi']; have := hg.neg_lt i hi'; have := hle.size; omega
    · exact hlt i (by omega) hi
  neg_eval := by
    intro ρ β nv i hi
    by_cases hi' : i < tab.nodes.size
    · rw [hle.negOf i hi', hle.keyEval ρ β nv (hg.neg_lt i hi'), hle.keyEval ρ β nv hi']
      exact hg.neg_eval ρ β nv i hi'
    · exact heval ρ β nv i (by omega) hi

theorem getD_push_size (a : Array Nat) (x d : Nat) : (a.push x).getD a.size d = x := by
  simp [Array.getD_eq_getD_getElem?]

theorem getD_push_lt (a : Array Nat) (x d i : Nat) (h : i < a.size) : (a.push x).getD i d = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

theorem prefix_push (a : Array KNode) (x : KNode) : Prefix a (a.push x) := by
  intro i hi; simp [Array.getElem?_push, show i ≠ a.size by omega]

theorem negOf_push (t : Tab) (hs : t.neg.size = t.nodes.size) (j : Nat) (nodes : Array KNode)
    (idx : Std.HashMap KNode Nat) (i : Nat) (hi : i < t.nodes.size) :
    ({ nodes := nodes, neg := t.neg.push j, idx := idx } : Tab).negOf i = t.negOf i := by
  simp [Tab.negOf, Array.getD_eq_getD_getElem?, Array.getElem?_push, show i ≠ t.neg.size by omega]

theorem evalWith_le {t t' : Tab} (h : t.Le t') (ρ : IVal) (β nv : Nat → Bool) (k : KNode)
    (hk : ∀ c ∈ k.members, c < t.nodes.size) :
    k.evalWith ρ β nv (keyEval t'.nodes ρ β nv) = k.evalWith ρ β nv (keyEval t.nodes ρ β nv) :=
  KNode.evalWith_congr ρ β nv k _ _ fun c hc => h.keyEval ρ β nv (hk c hc)

/-- What `intern` returns: a good table extending the old one, and an id denoting `k`. -/
def InternSpec (tab : Tab) (k : KNode) (r : Nat × Tab) : Prop :=
  r.2.Good ∧ tab.Le r.2 ∧ r.1 < r.2.nodes.size ∧
    ∀ (ρ : IVal) (β nv : Nat → Bool),
      keyEval r.2.nodes ρ β nv r.1 = k.evalWith ρ β nv (keyEval r.2.nodes ρ β nv)

theorem intern_spec {tab : Tab} (hg : tab.Good) (k : KNode)
    (hk : ∀ c ∈ k.members, c < tab.nodes.size) : InternSpec tab k (tab.intern k) := by
  unfold Tab.intern
  split
  · rename_i i hf
    have hget := Tab.find?_spec hf
    exact ⟨hg, Tab.Le.refl _, Tab.find?_lt hf,
      fun ρ β nv => keyEval_of_get _ ρ β nv hget (hg.wf i k hget)⟩
  · rename_i hnone
    dsimp only
    have hs := hg.size_eq
    have hnm := negNode_members hg k hk
    split
    · -- the complement is already present at `j`
      rename_i j hj
      have hjn := Tab.find?_lt hj
      have hjget := Tab.find?_spec hj
      let t' : Tab := { nodes := tab.nodes.push k, neg := tab.neg.push j, idx := tab.idx.insert k tab.nodes.size }
      have hle : tab.Le t' := ⟨prefix_push _ _, by simp [t'], fun i hi => negOf_push tab hs j _ _ i hi⟩
      have hget : t'.nodes[tab.nodes.size]? = some k := by simp [t']
      have hden : ∀ (ρ : IVal) (β nv : Nat → Bool), keyEval t'.nodes ρ β nv tab.nodes.size =
          k.evalWith ρ β nv (keyEval tab.nodes ρ β nv) := fun ρ β nv => by
        rw [keyEval_of_get _ ρ β nv hget hk, evalWith_le hle ρ β nv k hk]
      have hneg : t'.negOf tab.nodes.size = j := by
        show (tab.neg.push j).getD tab.nodes.size tab.nodes.size = j
        rw [← hs]; simp
      have hsz : t'.nodes.size = tab.nodes.size + 1 := by simp [t']
      refine ⟨?_, hle, show tab.nodes.size < t'.nodes.size by omega, fun ρ β nv => by rw [hden, evalWith_le hle ρ β nv k hk]⟩
      apply hg.extend hle (by simp [t', hs])
      · intro i hi k' hk'
        have : i = tab.nodes.size := by
          have := (Array.getElem?_eq_some_iff.mp hk').1; omega
        subst this; rw [hget] at hk'; cases hk'; exact hk
      · intro i hi hi'
        have : i = tab.nodes.size := by omega
        subst this; rw [hneg]; omega
      · intro ρ β nv i hi hi'
        have : i = tab.nodes.size := by omega
        subst this
        rw [hneg, hden, hle.keyEval ρ β nv hjn, keyEval_of_get _ ρ β nv hjget (hg.wf j _ hjget),
          negNode_eval hg ρ β nv k hk]
    · -- both new
      rename_i hnone'
      let t' : Tab := { nodes := (tab.nodes.push k).push (tab.negNode k),
                        neg := (tab.neg.push (tab.nodes.size + 1)).push tab.nodes.size,
                        idx := (tab.idx.insert k tab.nodes.size).insert (tab.negNode k) (tab.nodes.size + 1) }
      have hpre : Prefix tab.nodes t'.nodes := by
        intro i hi
        have h1 : i ≠ tab.nodes.size + 1 := by omega
        have h2 : i ≠ tab.nodes.size := by omega
        simp [t', Array.getElem?_push, h1, h2]
      have hnegold : ∀ i, i < tab.nodes.size → t'.negOf i = tab.negOf i := by
        intro i hi
        simp [t', Tab.negOf, Array.getD_eq_getD_getElem?, Array.getElem?_push,
          show i ≠ tab.neg.size by omega, show i ≠ tab.neg.size + 1 by omega]
      have hsz : t'.nodes.size = tab.nodes.size + 2 := by simp [t']
      have hle : tab.Le t' := ⟨hpre, by omega, hnegold⟩
      have hg1 : t'.nodes[tab.nodes.size]? = some k := by simp [t', Array.getElem?_push]
      have hg2 : t'.nodes[tab.nodes.size + 1]? = some (tab.negNode k) := by
        have : tab.nodes.size + 1 = (tab.nodes.push k).size := by simp
        show ((tab.nodes.push k).push _)[tab.nodes.size + 1]? = _
        rw [this, Array.getElem?_push_size]
      have hn1 : t'.negOf tab.nodes.size = tab.nodes.size + 1 := by
        show ((tab.neg.push (tab.nodes.size + 1)).push tab.nodes.size).getD tab.nodes.size tab.nodes.size = _
        rw [getD_push_lt _ _ _ _ (by simp [hs]), ← hs, getD_push_size]
      have hn2 : t'.negOf (tab.nodes.size + 1) = tab.nodes.size := by
        have : tab.nodes.size + 1 = (tab.neg.push (tab.nodes.size + 1)).size := by simp [hs]
        show ((tab.neg.push (tab.nodes.size + 1)).push tab.nodes.size).getD (tab.nodes.size + 1) (tab.nodes.size + 1) = _
        conv => lhs; arg 2; rw [this]
        rw [getD_push_size]
      have hden1 : ∀ (ρ : IVal) (β nv : Nat → Bool), keyEval t'.nodes ρ β nv tab.nodes.size =
          k.evalWith ρ β nv (keyEval tab.nodes ρ β nv) := fun ρ β nv => by
        rw [keyEval_of_get _ ρ β nv hg1 hk, evalWith_le hle ρ β nv k hk]
      have hden2 : ∀ (ρ : IVal) (β nv : Nat → Bool), keyEval t'.nodes ρ β nv (tab.nodes.size + 1) =
          !k.evalWith ρ β nv (keyEval tab.nodes ρ β nv) := fun ρ β nv => by
        rw [keyEval_of_get _ ρ β nv hg2 (fun c hc => by have := hnm c hc; omega),
          evalWith_le hle ρ β nv _ hnm, negNode_eval hg ρ β nv k hk]
      refine ⟨?_, hle, show tab.nodes.size < t'.nodes.size by omega, fun ρ β nv => by rw [hden1, evalWith_le hle ρ β nv k hk]⟩
      apply hg.extend hle (by simp [t', hs])
      · intro i hi k' hk'
        have := (Array.getElem?_eq_some_iff.mp hk').1
        by_cases h : i = tab.nodes.size
        · subst h; rw [hg1] at hk'; cases hk'; exact hk
        · have : i = tab.nodes.size + 1 := by omega
          subst this; rw [hg2] at hk'; cases hk'; intro c hc; have := hnm c hc; omega
      · intro i hi hi'
        by_cases h : i = tab.nodes.size
        · subst h; rw [hn1]; omega
        · have : i = tab.nodes.size + 1 := by omega
          subst this; rw [hn2]; omega
      · intro ρ β nv i hi hi'
        by_cases h : i = tab.nodes.size
        · subst h; rw [hn1, hden1, hden2]
        · have : i = tab.nodes.size + 1 := by omega
          subst this; rw [hn2, hden1, hden2]; simp

end Z3Checker
