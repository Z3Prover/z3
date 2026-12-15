/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

Soundness of the structural checks on keys: `implies` (a formula implies a clause) and
`valid` (a clause is a tautology), in every model.
-/
import Z3Checker.Proof.Tab
import Std.Data.HashSet.Lemmas

namespace Z3Checker

section
variable {tab : Tab} (hg : tab.Good) (ρ : IVal) (β nv : Nat → Bool)
include hg

theorem keyEval_and {k : Nat} {ms : Array Nat} (h : tab.nodes[k]? = some (.and ms)) :
    keyEval tab.nodes ρ β nv k = ms.toList.all (keyEval tab.nodes ρ β nv) := by
  rw [keyEval_of_get _ ρ β nv h (hg.wf k _ h)]
  simp [KNode.evalWith, Array.all_toList]

theorem keyEval_or {k : Nat} {ms : Array Nat} (h : tab.nodes[k]? = some (.or ms)) :
    keyEval tab.nodes ρ β nv k = ms.toList.any (keyEval tab.nodes ρ β nv) := by
  rw [keyEval_of_get _ ρ β nv h (hg.wf k _ h)]
  simp [KNode.evalWith, Array.any_toList]

end

theorem smallestAnd_spec (tab : Tab) (flat : List Nat) {best : Nat} {ms : Array Nat}
    (h : smallestAnd tab flat = some (best, ms)) :
    best ∈ flat ∧ tab.nodes[best]? = some (.and ms) := by
  unfold smallestAnd at h
  suffices H : ∀ (l : List Nat) (init : Option (Nat × Array Nat)),
      (∀ b bs, init = some (b, bs) → b ∈ flat ∧ tab.nodes[b]? = some (.and bs)) →
      (∀ x ∈ l, x ∈ flat) →
      ∀ b bs, l.foldl (fun best k =>
        match (tab.nodes[k]? : Option KNode) with
        | some (.and ms) =>
          match best with
          | some (_, bs) => if ms.size < bs.size then some (k, ms) else best
          | none => some (k, ms)
        | _ => best) init = some (b, bs) → b ∈ flat ∧ tab.nodes[b]? = some (.and bs) by
    exact H flat none (by simp) (fun _ hx => hx) best ms h
  intro l
  induction l with
  | nil => intro init hinit _ b bs hb; exact hinit b bs hb
  | cons x xs ih =>
    intro init hinit hsub b bs hb
    simp only [List.foldl_cons] at hb
    apply ih _ _ (fun y hy => hsub y (by simp [hy])) b bs hb
    intro b' bs' hb'
    have hx : x ∈ flat := hsub x (by simp)
    split at hb'
    · rename_i ms' hms
      split at hb'
      · split at hb'
        · cases hb'; exact ⟨hx, hms⟩
        · exact hinit b' bs' hb'
      · cases hb'; exact ⟨hx, hms⟩
    · exact hinit b' bs' hb'

theorem valid_sound {tab : Tab} (hg : tab.Good) (ρ : IVal) (β nv : Nat → Bool) :
    ∀ (fuel : Nat) (ks : List Nat), (∀ k ∈ ks, k < tab.nodes.size) → valid tab fuel ks = true →
      ks.any (keyEval tab.nodes ρ β nv) = true := by
  intro fuel
  induction fuel with
  | zero => intro ks _ h; simp [valid] at h
  | succ fuel ih =>
    intro ks hks h
    let E := keyEval tab.nodes ρ β nv
    let flat := ks.flatMap fun k => match (tab.nodes[k]? : Option KNode) with
      | some (.or ms) => ms.toList
      | _ => [k]
    -- the spliced clause has the same value and its members are in range
    have hflat : flat.any E = ks.any E ∧ ∀ x ∈ flat, x < tab.nodes.size := by
      clear h
      induction ks with
      | nil => simp [flat]
      | cons k rest ihk =>
        have hk := hks k (by simp)
        have := ihk (fun x hx => hks x (by simp [hx]))
        simp only [flat, List.flatMap_cons, List.any_append, List.mem_append, List.any_cons] at this ⊢
        refine ⟨?_, ?_⟩
        · rw [this.1]
          split
          · rename_i ms hms
            rw [show E k = _ from keyEval_or hg ρ β nv hms]
          · simp
        · intro x hx
          rcases hx with hx | hx
          · split at hx
            · rename_i ms hms
              have := hg.wf k _ hms x (by simpa [KNode.members] using hx)
              omega
            · simp at hx; omega
          · exact this.2 x hx
    rw [← hflat.1]
    have hmem : ∀ x ∈ flat, x < tab.nodes.size := hflat.2
    simp only [valid] at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, List.any_eq_true] at hc
      rcases hc with ⟨k, hk, hkt⟩ | ⟨k, hk, hkc⟩
      · -- a true constant
        refine List.any_eq_true.mpr ⟨k, hk, ?_⟩
        have hkt' : tab.nodes[k]? = some (.const true) := by simpa using hkt
        show keyEval tab.nodes ρ β nv k = true
        rw [keyEval_unfold, hkt']
        rfl
      · -- a complemented member
        have hklt := hmem k hk
        have hneg := hg.neg_eval ρ β nv k hklt
        simp only [Std.HashSet.contains_ofList] at hkc
        cases hEk : E k
        · have hEn : E (tab.negOf k) = true := by
            show keyEval tab.nodes ρ β nv (tab.negOf k) = true
            rw [hneg]; simpa [E] using hEk
          split at hkc
          · rename_i ms hms
            rw [show E (tab.negOf k) = _ from keyEval_or hg ρ β nv hms] at hEn
            obtain ⟨m, hm, hEm⟩ := List.any_eq_true.mp hEn
            have : m ∈ flat := by
              have h2 : ms.toList.all (fun x => flat.contains x) = true := by
                rw [Array.all_toList]; exact hkc
              exact List.elem_iff.mp (List.all_eq_true.mp h2 m hm)
            exact List.any_eq_true.mpr ⟨m, this, hEm⟩
          · exact List.any_eq_true.mpr ⟨_, List.elem_iff.mp hkc, hEn⟩
        · exact List.any_eq_true.mpr ⟨k, hk, hEk⟩
    · split at h
      · simp at h
      · rename_i best ms hsa
        obtain ⟨hbest, hbget⟩ := smallestAnd_spec tab flat hsa
        cases hany : flat.any E
        · exfalso
          have hrest : (flat.erase best).any E = false := by
            rw [List.any_eq_false] at hany ⊢
            intro x hx; exact hany x (List.mem_of_mem_erase hx)
          have hall : ms.toList.all E = true := by
            rw [List.all_eq_true]
            intro m hm
            have hv := List.all_eq_true.mp h m hm
            have hmlt : m < tab.nodes.size := by
              have := hg.wf best _ hbget m (by simpa [KNode.members] using hm)
              have := hmem best hbest; omega
            have := ih (m :: flat.erase best)
              (by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hmlt
                · exact hmem x (List.mem_of_mem_erase hx)) hv
            simp only [List.any_cons, Bool.or_eq_true] at this
            rcases this with h1 | h1
            · exact h1
            · rw [show (flat.erase best).any (keyEval tab.nodes ρ β nv) = false from hrest] at h1
              simp at h1
          have hb : E best = true := by
            show keyEval tab.nodes ρ β nv best = true
            rw [keyEval_and hg ρ β nv hbget]; exact hall
          have : flat.any E = true := List.any_eq_true.mpr ⟨best, hbest, hb⟩
          simp_all
        · rfl

/-! ## `implies` -/

section
variable (tab : Tab) (target : List Nat) (ρ : IVal) (β nv : Nat → Bool)

/-- Key `x` implies the target clause in the model. -/
def Imp (x : Nat) : Prop :=
  keyEval tab.nodes ρ β nv x = true → target.any (keyEval tab.nodes ρ β nv) = true

/-- Every memoized success is an implication. -/
def MemoOk (s : Std.HashMap Nat Bool) : Prop := ∀ x, s[x]? = some true → Imp tab target ρ β nv x

def GoSpec (k : Nat) : Prop :=
  ∀ s, MemoOk tab target ρ β nv s →
    MemoOk tab target ρ β nv ((impliesGo tab target k).run s).2 ∧
      (((impliesGo tab target k).run s).1 = true → Imp tab target ρ β nv k)

end

theorem id_bind' {α γ : Type} (x : Id α) (f : α → Id γ) : x >>= f = f x := rfl

theorem memoOk_insert {tab : Tab} {target : List Nat} {ρ : IVal} {β nv : Nat → Bool}
    {s : Std.HashMap Nat Bool} (hs : MemoOk tab target ρ β nv s) {k : Nat} {r : Bool}
    (h : r = true → Imp tab target ρ β nv k) : MemoOk tab target ρ β nv (s.insert k r) := by
  intro x hx
  rw [Std.HashMap.getElem?_insert] at hx
  by_cases hkx : k = x
  · subst hkx; simp at hx; exact h hx
  · have : (k == x) = false := by simpa using hkx
    rw [this] at hx; exact hs x hx

theorem impliesList_spec {tab : Tab} {target : List Nat} {ρ : IVal} {β nv : Nat → Bool}
    (bound : Nat) (isAny : Bool) (ih : ∀ c, c < bound → GoSpec tab target ρ β nv c) :
    ∀ (ms : List Nat) (s : Std.HashMap Nat Bool), MemoOk tab target ρ β nv s →
      MemoOk tab target ρ β nv ((impliesList tab target bound isAny ms).run s).2 ∧
      (((impliesList tab target bound isAny ms).run s).1 = true →
        (isAny = true → ∃ c ∈ ms, Imp tab target ρ β nv c) ∧
        (isAny = false → ∀ c ∈ ms, Imp tab target ρ β nv c)) := by
  intro ms
  induction ms with
  | nil =>
    intro s hs
    rw [impliesList]
    refine ⟨hs, fun h => ⟨fun ha => ?_, fun _ => by simp⟩⟩
    subst ha; simp at h
  | cons m ms ihm =>
    intro s hs
    rw [impliesList]
    split
    · rename_i hm
      rw [StateT.run_bind, id_bind']
      obtain ⟨hs1, himp⟩ := ih m hm s hs
      generalize (impliesGo tab target m).run s = p at hs1 himp
      dsimp only
      split
      · rename_i heq
        refine ⟨hs1, fun h => ⟨fun ha => ⟨m, by simp, himp (by simp_all)⟩, fun ha => ?_⟩⟩
        subst ha; simp at h
      · rename_i hne
        obtain ⟨hs2, hrest⟩ := ihm p.2 hs1
        refine ⟨hs2, fun h => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · obtain ⟨c, hc, hic⟩ := (hrest h).1 ha
          exact ⟨c, by simp [hc], hic⟩
        · have hp : p.1 = true := by subst ha; simpa using hne
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact himp hp
          · exact (hrest h).2 ha c hc
    · rw [StateT.run_bind, StateT.run_pure, id_bind']
      dsimp only
      split
      · rename_i heq
        refine ⟨hs, fun h => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · subst ha; simp at heq
        · subst ha; simp at h
      · rename_i hne
        obtain ⟨hs2, hrest⟩ := ihm s hs
        refine ⟨hs2, fun h => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · obtain ⟨c, hc, hic⟩ := (hrest h).1 ha
          exact ⟨c, by simp [hc], hic⟩
        · subst ha; simp at hne

theorem impliesGo_spec {tab : Tab} (hg : tab.Good) (target : List Nat) (ρ : IVal)
    (β nv : Nat → Bool) : ∀ k, GoSpec tab target ρ β nv k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hs
    rw [impliesGo]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · rename_i r hr
      refine ⟨hs, fun h => hs k ?_⟩
      rw [hr]; exact congrArg some h
    · have htarget : target.contains k = true → Imp tab target ρ β nv k := by
        intro hc hk
        exact List.any_eq_true.mpr ⟨k, List.elem_iff.mp hc, hk⟩
      split
      · rename_i ms hms
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, id_bind']
        obtain ⟨hs1, himp⟩ := impliesList_spec k true ih ms.toList s hs
        generalize (impliesList tab target k true ms.toList).run s = p at hs1 himp
        have hres : (p.1 || target.contains k) = true → Imp tab target ρ β nv k := by
          intro h
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨c, hc, hic⟩ := (himp h).1 rfl
            intro hk
            rw [keyEval_and hg ρ β nv hms] at hk
            exact hic (List.all_eq_true.mp hk c hc)
          · exact htarget h
        exact ⟨memoOk_insert hs1 hres, hres⟩
      · rename_i ms hms
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, id_bind']
        obtain ⟨hs1, himp⟩ := impliesList_spec k false ih ms.toList s hs
        generalize (impliesList tab target k false ms.toList).run s = p at hs1 himp
        have hres : (p.1 || target.contains k) = true → Imp tab target ρ β nv k := by
          intro h
          rcases Bool.or_eq_true_iff.mp h with h | h
          · have hall := (himp h).2 rfl
            intro hk
            rw [keyEval_or hg ρ β nv hms] at hk
            obtain ⟨c, hc, hEc⟩ := List.any_eq_true.mp hk
            exact hall c hc hEc
          · exact htarget h
        exact ⟨memoOk_insert hs1 hres, hres⟩
      · rename_i hfalse
        have hres : true = true → Imp tab target ρ β nv k := by
          intro _ hk
          rw [keyEval_unfold, hfalse] at hk
          simp [KNode.evalWith] at hk
        simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, id_bind']
        exact ⟨memoOk_insert hs hres, hres⟩
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, id_bind']
        exact ⟨memoOk_insert hs htarget, htarget⟩

/-- A key that `implies` accepts implies the target clause, in every model. -/
theorem implies_sound {tab : Tab} (hg : tab.Good) {target : List Nat} {k : Nat}
    (h : implies tab target k = true) (ρ : IVal) (β nv : Nat → Bool)
    (hk : keyEval tab.nodes ρ β nv k = true) : target.any (keyEval tab.nodes ρ β nv) = true :=
  (impliesGo_spec hg target ρ β nv k {} (by intro x hx; simp at hx)).2 h hk

end Z3Checker
