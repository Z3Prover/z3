/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

Soundness of the checker: when `check` derives the empty clause, no assignment of the
variables and interpretation of the function symbols satisfies all assertions of the
certificate together with its obligations.
-/
import Z3Checker.Proof.Rup
import Z3Checker.Proof.Implies
import Z3Checker.Proof.Node
import Z3Checker.Proof.Congr
import Z3Checker.Proof.Chain
import Z3Checker.Proof.Store
import Z3Checker.Proof.Prod

namespace Z3Checker

set_option linter.unusedSimpArgs false

theorem init_good : Tab.init.Good where
  size_eq := rfl
  wf := by
    intro i k hk c hc
    have : i < 2 := (Array.getElem?_eq_some_iff.mp hk).1
    match i, hk with
    | 0, hk => simp [Tab.init] at hk; subst hk; simp [KNode.members] at hc
    | 1, hk => simp [Tab.init] at hk; subst hk; simp [KNode.members] at hc
  neg_lt := by
    intro i hi
    match i, hi with
    | 0, _ => decide
    | 1, _ => decide
  neg_eval := by
    intro ρ β nv i hi
    have e0 : keyEval Tab.init.nodes ρ β nv 0 = false := by
      rw [keyEval_of_get _ ρ β nv (k := .const false) rfl (by simp [KNode.members])]; rfl
    have e1 : keyEval Tab.init.nodes ρ β nv 1 = true := by
      rw [keyEval_of_get _ ρ β nv (k := .const true) rfl (by simp [KNode.members])]; rfl
    match i, hi with
    | 0, _ => show keyEval _ ρ β nv 1 = !keyEval _ ρ β nv 0; rw [e0, e1]; rfl
    | 1, _ => show keyEval _ ρ β nv 0 = !keyEval _ ρ β nv 1; rw [e0, e1]; rfl

theorem init_consts : HasConsts Tab.init := ⟨rfl, rfl⟩

/-- The forward pass over all nodes. -/
theorem infos_spec (g : Array Node) :
    (infos g).2.Good ∧ (infos g).1.size = g.size ∧ InfoOk g (infos g).2 (infos g).1 := by
  unfold infos
  let motive := fun (i : Nat) (acc : Array Info × Tab) =>
    acc.1.size = i ∧ acc.2.Good ∧ HasConsts acc.2 ∧ InfoOk g acc.2 acc.1
  have h := Array.foldl_induction (as := g) motive (init := ((#[] : Array Info), Tab.init))
    (f := fun (acc : Array Info × Tab) node =>
      let r := nodeInfo g acc.1 acc.1.size node acc.2
      (acc.1.push r.1, r.2))
    ⟨rfl, init_good, init_consts,
      ⟨fun a h => absurd h (by simp), fun a h => absurd h (by simp), fun a h => absurd h (by simp),
        fun a h => absurd h (by simp), fun a h => absurd h (by simp), fun a h => absurd h (by simp)⟩⟩
    (by
      intro i acc ⟨hs, hg, hc, hi⟩
      have hgn : g[acc.1.size]? = some g[i] := by rw [hs]; simp
      obtain ⟨g', le, hi'⟩ := nodeInfo_spec hg hc hi hgn
      exact ⟨by simp [hs], g', hc.mono le, hi'⟩)
  exact ⟨h.2.1, h.1, h.2.2.2⟩

/-- The key of a literal evaluates to the literal. -/
theorem litKey_spec {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf) {l : Int} {k : Nat} (h : litKey inf tab l = some k) :
    k < tab.nodes.size ∧ ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
      keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) k = litTrue (holds g ρ σ β φ) l := by
  unfold litKey at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨info, hinfo, rfl⟩ := h
  have ha : l.natAbs - 1 < inf.size := (Array.getElem?_eq_some_iff.mp hinfo).1
  have hget : inf[l.natAbs - 1] = info := (Array.getElem?_eq_some_iff.mp hinfo).2
  have hlt := hi.key_lt _ ha
  rw [hget] at hlt
  split
  · rename_i hl
    refine ⟨hlt, fun ρ σ β φ => ?_⟩
    have := hi.key_eval _ ha ρ σ β φ
    rw [hget] at this
    rw [this]; simp [litTrue, hl]
  · rename_i hl
    refine ⟨hg.neg_lt _ hlt, fun ρ σ β φ => ?_⟩
    have := hi.key_eval _ ha ρ σ β φ
    rw [hget] at this
    rw [hg.neg_eval _ β _ _ hlt, this]; simp [litTrue, hl]

theorem mapM_litKey {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf) :
    ∀ (lits : List Int) (ks : List Nat), lits.mapM (litKey inf tab) = some ks →
      (∀ k ∈ ks, k < tab.nodes.size) ∧ ∀ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs),
        ks.any (keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ)) = lits.any (litTrue (holds g ρ σ β φ)) := by
  intro lits
  induction lits with
  | nil => intro ks h; simp at h; subst h; simp
  | cons l ls ih =>
    intro ks h
    rw [List.mapM_cons] at h
    cases hl : litKey inf tab l with
    | none => simp [hl] at h
    | some k =>
      cases hls : ls.mapM (litKey inf tab) with
      | none => simp [hl, hls] at h
      | some ks' =>
        simp [hl, hls] at h
        subst h
        obtain ⟨klt, kev⟩ := litKey_spec hg hi hl
        obtain ⟨klt', kev'⟩ := ih ks' hls
        refine ⟨fun x hx => ?_, fun ρ σ β φ => ?_⟩
        · simp at hx; rcases hx with rfl | hx
          · exact klt
          · exact klt' x hx
        · simp only [List.any_cons, kev ρ σ β φ, kev' ρ σ β φ]

/-- The premises of a lemma hold when its clause is false. -/
theorem premisesOf_holds {g : Array Node} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk g tab inf) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) :
    ∀ (lits : List Int) (ps : List KNode),
      lits.mapM (fun l => (litKey inf tab l).bind fun k => tab.nodes[tab.negOf k]?) = some ps →
      lits.any (litTrue (holds g ρ σ β φ)) = false → ∀ p ∈ ps, p.holds (av g ρ σ β φ) β (holds g ρ σ β φ) := by
  intro lits
  induction lits with
  | nil => intro ps h _; simp at h; subst h; simp
  | cons l ls ih =>
    intro ps h hf
    simp only [List.any_cons, Bool.or_eq_false_iff] at hf
    rw [List.mapM_cons] at h
    cases hl : litKey inf tab l with
    | none => simp [hl] at h
    | some k =>
      cases hp : tab.nodes[tab.negOf k]? with
      | none => simp [hl, hp] at h
      | some p =>
        cases hls : ls.mapM (fun l => (litKey inf tab l).bind fun k => tab.nodes[tab.negOf k]?) with
        | none => simp [hl, hp, hls] at h
        | some ps' =>
          simp [hl, hp, hls] at h
          subst h
          intro q hq
          simp at hq
          rcases hq with rfl | hq
          · obtain ⟨klt, kev⟩ := litKey_spec hg hi hl
            refine ⟨fun c => if c < tab.negOf k then keyEval tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) c else false, ?_⟩
            have hu := keyEval_unfold tab.nodes (av g ρ σ β φ) β (holds g ρ σ β φ) (tab.negOf k)
            rw [hp] at hu
            simp only at hu
            rw [← hu, hg.neg_eval _ β _ _ klt, kev ρ σ β φ, hf.1]
            rfl
          · exact ih ps' hls hf.2 q hq

/-- The disjunction of a clause's target holds only if the clause does: a member of a disjunction
key implies the key. -/
theorem target_sound (tab : Tab) (ν : IVal) (β nv : Nat → Bool) (ks : List Nat)
    (h : (target tab ks).any (keyEval tab.nodes ν β nv) = true) : ks.any (keyEval tab.nodes ν β nv) = true := by
  unfold target at h
  simp only [List.any_append, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h
  · simp only [List.any_flatMap, List.any_eq_true] at h ⊢
    obtain ⟨k, hk, hm⟩ := h
    refine ⟨k, hk, ?_⟩
    split at hm
    · rename_i ms hms
      obtain ⟨m, hm, hmv⟩ := hm
      simp only [List.mem_filter, decide_eq_true_eq] at hm
      rw [keyEval_unfold, hms]
      simp only [KNode.evalWith, Array.any_eq_true]
      obtain ⟨i, hi, hmi⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hm.1)
      exact ⟨i, hi, by rw [hmi]; simp [hm.2, hmv]⟩
    · simp at hm

/-- A key that a way leads up from holds when the key it leads to does: a conjunction's members
hold with it. -/
theorem conjunctOf_sound {tab : Tab} (hg : tab.Good) (ν : IVal) (β nv : Nat → Bool) (root : Nat)
    (hroot : keyEval tab.nodes ν β nv root = true) :
    ∀ (way : Way) (m : Nat), conjunctOf tab root m way = true → keyEval tab.nodes ν β nv m = true := by
  intro way
  induction way with
  | nil =>
    intro m h
    simp only [conjunctOf, beq_iff_eq] at h
    rw [h]; exact hroot
  | cons e way ih =>
    intro m h
    obtain ⟨p, j⟩ := e
    simp only [conjunctOf] at h
    split at h
    · rename_i ms hms
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hp := ih p h.2
      rw [keyEval_and hg ν β nv hms] at hp
      exact List.all_eq_true.mp hp m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h.1))
    · simp at h

/-- The conjunct lookup is sound whatever the index holds: a key that `viaConjunct` accepts
implies the target clause, in every model. -/
theorem viaConjunct_sound {idx : Conjuncts} {tab : Tab} (hg : tab.Good) {tgt : List Nat} {k : Nat}
    (h : viaConjunct idx tab tgt k = true) (ν : IVal) (β nv : Nat → Bool)
    (hk : keyEval tab.nodes ν β nv k = true) : tgt.any (keyEval tab.nodes ν β nv) = true := by
  unfold viaConjunct at h
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
  obtain ⟨⟨m, way⟩, _, hm⟩ := List.any_eq_true.mp he
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
  have hmv := conjunctOf_sound hg ν β nv k hk way m hm.2
  rcases hm.1 with hc | hi
  · exact List.any_eq_true.mpr ⟨m, List.elem_iff.mp hc, hmv⟩
  · exact implies_sound hg hi ν β nv hmv

/-- A checked step other than an obligation holds in every model of the assertions where the
database's clauses hold. -/
theorem stepOk_sound {idx : Conjuncts} {c : Cert} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk c.nodes tab inf) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs)
    (hA : ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true)
    {db : Array (Option (Array Int))} (hdb : DbHolds (holds c.nodes ρ σ β φ) db)
    (s : Step) (hs : stepOk idx c inf tab db s = true) (hno : ∀ i lits, s ≠ .obligation i lits) :
    s.lits.toList.any (litTrue (holds c.nodes ρ σ β φ)) = true := by
  cases s with
  | assume id i lits =>
    simp only [stepOk, clauseKeys] at hs
    split at hs
    · rename_i a ks ha hks
      simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨ai, hai, hinf⟩ := ha
      have hlt : ai < inf.size := (Array.getElem?_eq_some_iff.mp hinf).1
      have hget : inf[ai] = a := (Array.getElem?_eq_some_iff.mp hinf).2
      have hkey := hi.key_eval ai hlt ρ σ β φ
      rw [hget] at hkey
      have hhold : holds c.nodes ρ σ β φ ai = true := hA ai (by
        simp only [Array.mem_toList_iff]; exact Array.mem_of_getElem? hai)
      have hroot : keyEval tab.nodes (av c.nodes ρ σ β φ) β (holds c.nodes ρ σ β φ) a.key = true := by
        rw [hkey, hhold]
      have := target_sound tab _ β _ ks (by
        rcases Bool.or_eq_true_iff.mp hs with h | h
        · exact viaConjunct_sound hg h _ β _ hroot
        · exact implies_sound hg h _ β _ hroot)
      rw [(mapM_litKey hg hi lits.toList ks hks).2 ρ σ β φ] at this
      exact this
    · simp at hs
  | defn id n lits =>
    simp only [stepOk, clauseKeys] at hs
    split at hs
    · rename_i a ks hinf hks
      have hlt : n < inf.size := (Array.getElem?_eq_some_iff.mp hinf).1
      have hget : inf[n] = a := (Array.getElem?_eq_some_iff.mp hinf).2
      have hdef := hi.defn_eval n hlt ρ σ β φ
      rw [hget] at hdef
      have := target_sound tab _ β _ ks (implies_sound hg hs _ β (holds c.nodes ρ σ β φ) hdef)
      rw [(mapM_litKey hg hi lits.toList ks hks).2 ρ σ β φ] at this
      exact this
    · simp at hs
  | taut id lits =>
    simp only [stepOk, clauseKeys] at hs
    split at hs
    · rename_i ks hks
      obtain ⟨hlt, hev⟩ := mapM_litKey hg hi lits.toList ks hks
      have := valid_sound hg (av c.nodes ρ σ β φ) β (holds c.nodes ρ σ β φ) _ ks hlt hs
      rw [hev ρ σ β φ] at this; exact this
    · simp at hs
  | farkas id lits cs =>
    simp only [stepOk, premisesOf] at hs
    split at hs
    · rename_i ps hps
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · exact (farkasOk_sound _ β _ ps cs hs (premisesOf_holds hg hi ρ σ β φ _ ps hps hf)).elim
      · exact hf
    · simp at hs
  | split id lits b a =>
    simp only [stepOk, premisesOf] at hs
    split at hs
    · rename_i ps hps
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · exact (splitOk_sound (av c.nodes ρ σ β φ) β _ ps b a hs (premisesOf_holds hg hi ρ σ β φ _ ps hps hf)).elim
      · exact hf
    · simp at hs
  | rup id lits hints =>
    simp only [stepOk] at hs
    exact rupOk_sound hdb hs
  | congr id lits =>
    simp only [stepOk, premisesOf, clauseKeys] at hs
    split at hs
    · rename_i ps ks hps hks
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hs
        -- the complements of the clause's keys are true where the clause is false
        have hts : ∀ k ∈ ks.map tab.negOf,
            keyEval tab.nodes (av c.nodes ρ σ β φ) β (holds c.nodes ρ σ β φ) k = true := by
          obtain ⟨hlt, hev⟩ := mapM_litKey hg hi lits.toList ks hks
          intro k hk
          obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
          have hall := hev ρ σ β φ
          rw [hf] at hall
          rw [hg.neg_eval _ β _ k0 (hlt k0 hk0), Bool.eq_false_iff.mpr (List.any_eq_false.mp hall k0 hk0)]
          rfl
        have := congrLit_sound hg hi ρ σ β φ (premisesOf_holds hg hi ρ σ β φ _ ps hps hf) hts hc
        exact (Bool.false_ne_true (hf.symm.trans (List.any_eq_true.mpr ⟨l, hl, this⟩))).elim
      · exact hf
    · simp at hs
  | chain id lits =>
    simp only [stepOk, premisesOf, clauseKeys] at hs
    split at hs
    · rename_i ps ks hps hks
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hs
        -- the complements of the clause's keys are true where the clause is false
        have hts : ∀ k ∈ ks.map tab.negOf,
            keyEval tab.nodes (av c.nodes ρ σ β φ) β (holds c.nodes ρ σ β φ) k = true := by
          obtain ⟨hlt, hev⟩ := mapM_litKey hg hi lits.toList ks hks
          intro k hk
          obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
          have hall := hev ρ σ β φ
          rw [hf] at hall
          rw [hg.neg_eval _ β _ k0 (hlt k0 hk0), Bool.eq_false_iff.mpr (List.any_eq_false.mp hall k0 hk0)]
          rfl
        have := chainLit_sound hg hi ρ σ β φ (premisesOf_holds hg hi ρ σ β φ _ ps hps hf) hts hc
        exact (Bool.false_ne_true (hf.symm.trans (List.any_eq_true.mpr ⟨l, hl, this⟩))).elim
      · exact hf
    · simp at hs
  | store id i lits =>
    simp only [stepOk, premisesOf, clauseKeys] at hs
    split at hs
    · rename_i sel sto ps ks ha hps hks
      simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨n, hn, hnode⟩ := ha
      -- the assertion the step names holds: its symbols satisfy read-over-write
      have hrw := (holds_arr hnode ρ σ β φ).mp (hA n (by
        simp only [Array.mem_toList_iff]; exact Array.mem_of_getElem? hn))
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hs
        -- the complements of the clause's keys are true where the clause is false
        have hts : ∀ k ∈ ks.map tab.negOf,
            keyEval tab.nodes (av c.nodes ρ σ β φ) β (holds c.nodes ρ σ β φ) k = true := by
          obtain ⟨hlt, hev⟩ := mapM_litKey hg hi lits.toList ks hks
          intro k hk
          obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
          have hall := hev ρ σ β φ
          rw [hf] at hall
          rw [hg.neg_eval _ β _ k0 (hlt k0 hk0), Bool.eq_false_iff.mpr (List.any_eq_false.mp hall k0 hk0)]
          rfl
        have := storeLit_sound hg hi ρ σ β φ (premisesOf_holds hg hi ρ σ β φ _ ps hps hf) hts hrw hc
        exact (Bool.false_ne_true (hf.symm.trans (List.any_eq_true.mpr ⟨l, hl, this⟩))).elim
      · exact hf
    · simp at hs
  | prod id lits t ws =>
    simp only [stepOk, premisesOf, clauseKeys] at hs
    split at hs
    · rename_i ps ks hps hks
      cases hf : lits.toList.any (litTrue (holds c.nodes ρ σ β φ))
      · have := prodOk_sound hi ρ σ β φ (premisesOf_holds hg hi ρ σ β φ _ ps hps hf) hs
        rw [(mapM_litKey hg hi lits.toList ks hks).2 ρ σ β φ, hf] at this
        exact (Bool.false_ne_true this).elim
      · exact hf
    · simp at hs
  | obligation id lits => exact (hno id lits rfl).elim
  | unjustified id lits => simp [stepOk] at hs

theorem DbHolds.push {val : Nat → Bool} {db : Array (Option (Array Int))} (h : DbHolds val db)
    {x : Option (Array Int)} (hx : ∀ c, x = some c → c.toList.any (litTrue val) = true) :
    DbHolds val (db.push x) := by
  intro i c hi
  rw [Array.getElem?_push] at hi
  split at hi
  · exact hx c (by simpa using hi)
  · exact h i c hi

/-- Obligations are only ever added. -/
theorem checkGo_obligations (idx : Conjuncts) (c : Cert) (inf : Array Info) (tab : Tab) :
    ∀ (ss : List Step) (db : Array (Option (Array Int))) (r : Result),
      ∀ o ∈ r.obligations.toList, o ∈ (checkGo idx c inf tab ss db r).obligations.toList := by
  intro ss
  induction ss with
  | nil => intro db r o ho; exact ho
  | cons s ss ih =>
    intro db r o ho
    simp only [checkGo]
    split
    · exact ho
    · split
      · have ho' : o ∈ (match s with
            | .obligation _ lits => r.obligations.push lits
            | _ => r.obligations).toList := by
          split <;> simp [ho]
        split
        · exact ho'
        · exact ih _ _ o ho'
      · exact ih _ _ o ho

theorem checkGo_sound (idx : Conjuncts) {c : Cert} {inf : Array Info} {tab : Tab} (hg : tab.Good)
    (hi : InfoOk c.nodes tab inf) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs)
    (hA : ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true) :
    ∀ (ss : List Step) (db : Array (Option (Array Int))) (r : Result),
      DbHolds (holds c.nodes ρ σ β φ) db → r.empty = false →
      (∀ o ∈ (checkGo idx c inf tab ss db r).obligations.toList,
        o.toList.any (litTrue (holds c.nodes ρ σ β φ)) = true) →
      (checkGo idx c inf tab ss db r).empty = false := by
  intro ss
  induction ss with
  | nil => intro db r _ he _; exact he
  | cons s ss ih =>
    intro db r hdb he hO
    simp only [checkGo] at hO ⊢
    by_cases hid : (s.id != db.size) = true
    · simp only [hid, ↓reduceIte] at hO ⊢; exact he
    · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hO ⊢
      by_cases hok : stepOk idx c inf tab db s = true
      · simp only [hok, ↓reduceIte] at hO ⊢
        have hsl : s.lits.toList.any (litTrue (holds c.nodes ρ σ β φ)) = true := by
          by_cases hob : ∃ i lits, s = .obligation i lits
          · obtain ⟨i, lits, rfl⟩ := hob
            apply hO
            simp only [Step.lits]
            by_cases hemp : lits.isEmpty = true
            · simp only [hemp, ↓reduceIte]; simp
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
              exact checkGo_obligations idx c inf tab ss _ _ lits (by simp)
          · exact stepOk_sound hg hi ρ σ β φ hA hdb s hok (fun i lits h => hob ⟨i, lits, h⟩)
        by_cases hemp : s.lits.isEmpty = true
        · have : s.lits.toList = [] := by simpa using hemp
          rw [this] at hsl; simp at hsl
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hO ⊢
          exact ih _ _ (hdb.push (fun c' hc' => by simp at hc'; subst hc'; exact hsl)) (by simpa using he) hO
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hO ⊢
        exact ih _ _ (hdb.push (fun c' hc' => by simp at hc')) (by simpa using he) hO

/-- **Soundness.** If the checker derives the empty clause, then no assignment of integers,
rationals and truth values to the certificate's variables and interpretation `φ` of its function
symbols satisfies all of its assertions together with the obligations the checker reports. -/
theorem check_sound (c : Cert) (h : (check c).empty = true) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs)
    (hA : ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true)
    (hO : ∀ o ∈ (check c).obligations.toList, clauseHolds c.nodes ρ σ β φ o = true) : False := by
  obtain ⟨hg, _, hi⟩ := infos_spec c.nodes
  simp only [check] at h hO
  split at h
  · rename_i hp
    simp only [hp, ↓reduceIte] at hO
    have hO' : ∀ o ∈ (checkGo (conjunctIndex c (infos c.nodes).1 (infos c.nodes).2) c (infos c.nodes).1
        (infos c.nodes).2 c.steps.toList #[]
        { empty := false, checked := 0, failed := 0, obligations := #[] }).obligations.toList,
        o.toList.any (litTrue (holds c.nodes ρ σ β φ)) = true := by
      intro o ho
      have := hO o ho
      simpa [clauseHolds, litHolds, litTrue, Array.any_eq] using this
    have := checkGo_sound (conjunctIndex c (infos c.nodes).1 (infos c.nodes).2) hg hi ρ σ β φ hA c.steps.toList #[]
      { empty := false, checked := 0, failed := 0, obligations := #[] }
      (fun i c' hc' => by simp at hc') rfl hO'
    rw [this] at h
    exact Bool.false_ne_true h
  · exact Bool.false_ne_true h

/-- Without obligations, the assertions are unsatisfiable. -/
theorem check_unsat (c : Cert) (h : (check c).empty = true) (hO : (check c).obligations = #[]) :
    ¬ ∃ (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs), ∀ a ∈ c.assertions.toList, holds c.nodes ρ σ β φ a = true := by
  rintro ⟨ρ, σ, β, φ, hA⟩
  exact check_sound c h ρ σ β φ hA (by simp [hO])

end Z3Checker
