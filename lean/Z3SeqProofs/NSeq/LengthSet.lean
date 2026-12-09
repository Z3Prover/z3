import Z3SeqProofs.NSeq.Constraint
import Z3SeqProofs.SeqRegular.ZRE

/-!
# The visit-count length encoding of a membership

`seq::parikh::encode_length_set` (`seq_parikh.cpp:833-846`) describes the
lengths of the words of a regex by how often each node is visited. `rec`
(`seq_parikh.cpp:725-831`) walks the regex with the number of visits of the
current node, `count`, and returns the node's length contribution. A node
that repeats or chooses gets a fresh counter `seq.rc(s, R, id(R), j)`
(`mk_count_var`, `seq_parikh.cpp:704-717`), keyed by the membership's
sequence `s`, its regex term `R`, the id of that term and a DFS index `j`,
with `c_j ≥ 0`. The guard `count = 0 → c_j = 0` is `push_zero_guard`
(`seq_parikh.cpp:719-723`).

* `re.empty`: `count = 0`, contribution `0`.
* `str.to_re` of a literal of length `n`: `n·count`, and `0` for ε. `rec`
  bails on `str.to_re` of a non-literal.
* a `re.range` or `re.allchar`: `count`.
* `re.all` and `(re.* re.allchar)` (`is_full_seq`, checked before `re.*`): a
  counter `c` with the guard; contribution `c`.
* `re.++`: both sides are visited `count` times; the contributions add.
* `re.union`: counters `c₁, c₂` with `count = c₁ + c₂`; the sides are visited
  `c₁` and `c₂` times.
* `re.*`: a counter `c` with the guard; the body is visited `c` times.
* `re.+`: as `re.*`, with `c ≥ count`. `re.opt`: a counter `c ≤ count`.
* `(_ re.loop lo hi)`: `c ≥ lo·count` and `c ≤ hi·count`. `(_ re.loop lo)`:
  `c ≥ lo·count` and the guard.
* Any other node bails, and `encode_length_set` drops the constraints of the
  partial walk.

From the root, visited once, `encode_length_set` adds `len(s) = contrib`
last. The mem facet (`seq_mem_facet.cpp:710-728`) encodes each active plain
membership and adds each lemma with the membership's dependency, under the
tag `seq-mem-length-set`.

This file models the encoding on `ZRE` and shows it sound.

* `LTerm` and `LCstr` are the integer terms and constraints of the encoding,
  over counters indexed by `Nat`. `enc z t i` is `rec` on `z` visited `t`
  times, with `i` the next free counter index. It returns the constraints in
  the order the C++ pushes them, the contribution and the next free index;
  `none` is a bail. `encodeLengthSet z` is the call from the root.
* `enc_sound`: if the visits of a node are words `ws` of its language, then
  values of the node's own counters, those in `[i, i')`, meet its
  constraints and make the contribution the total length of `ws`, whatever
  the other counters are. `encodeLengthSet_sound` is the case of one visit
  by a word `u`.
* `wit z u` chooses such values for `u`, and `wit_good` says they work.
* `counterSkolem` is the counter `j` of the membership `w ∈ z` as an integer
  skolem, whose definitional value is `wit z (value of w) j`; it reads only
  the variables of `w`. `counters_wellOrdered`: counters with distinct
  symbols form a well-ordered skolem table, so the first step of the walk
  argument (`satDeps_skExt`) extends a model of the input to one that meets
  their definitions. `counterSkolems_nodup`: the counters of one encoding
  are distinct if `rc` is injective on its indices. `counterSkolems_append`:
  the counters of a new encoding can join a well-ordered table if their
  symbols are fresh.
* `WalkInv.mem_length_set`: the lemmas of the mem facet keep the walk
  invariant (O1) under a valuation in which the counters have their
  definitional values (`counter_def_of_skSat`).

Modelling choices:

* `cls` covers the `re.range` nodes with constant bounds, on which `rec`
  gives `count`, and the `re.of_pred` nodes that `regex_to_range_predicate`
  reads, on which it bails. A bail adds nothing, so only regexes without
  `re.of_pred` reach the lemmas. A `re.range` with symbolic bounds is outside
  `ZRE`; its words also have length 1, so the same argument covers it.
* `(re.* re.allchar)` takes the `re.*` case of `enc`, which gives what
  `is_full_seq` gives (`enc_star_allchar`).
* The arithmetic is over `Int`, as in the arithmetic solver. The C++ keeps
  the counter index in an `unsigned`; the model assumes that it does not
  wrap.
* The model names the counter `seq.rc(s, R, id(R), j)` by `rc j`, for an
  `rc : Nat → I` per membership, and needs different counters to have
  different symbols. The C++ keys are terms, normalized by `th_rewriter`
  before the encoding (`seq_mem_facet.cpp:714-717`): the normal form of the
  membership fixes its encoding, so equal keys name counters of the same
  role. The arithmetic solver also receives the regex equalities of the
  input, and congruence over `R₁ = R₂` would identify `seq.rc(s, R₁, j)`
  with `seq.rc(s, R₂, j)`; the ids of the terms keep them apart. A
  counter's definition reads only the value of `s`, so any term with that
  value can stand for `s`.
* The C++ rewrites each lemma with `th_rewriter` and skips the lemmas that
  become `true`. A rewritten lemma is equivalent, and skipping a lemma is
  dropping a fact (`WalkInv.mono`).
* A membership is read twice, as in `LengthAbs.lean`: its fact is
  `w ∈ memb q`, while the encoding reads the Z3 regex `z` of the view. The
  caller vouches that `L(q) ⊆ L(z)`.

For certification: the lemma `seq-mem-length-set` cites only the
membership's proof, but it holds only under the counters' definitions, which
a certificate has to introduce as a skolem extension (`exists_skExt`). The
last two examples show that counters shared between the encodings of two
regexes with the same language refute satisfiable memberships: they are
shared when lemmas are rewritten after the counters are assigned, and when
the counters are keyed by terms that the input equates.
-/
namespace Z3SeqProofs.NSeq

variable {α σ S C I Λ : Type}

namespace LengthSet

open Z3SeqProofs.SeqRegular

/-! ## Terms and constraints -/

/-- An integer term of the encoding: a numeral, the counter `c_j`, a product
with a numeral, or a sum. -/
inductive LTerm where
  | num (n : Nat)
  | ctr (j : Nat)
  | mul (n : Nat) (t : LTerm)
  | add (s t : LTerm)
  deriving DecidableEq, Repr

/-- The value of a term when the counter `c_j` has the value `κ j`. -/
def LTerm.eval (κ : Nat → Int) : LTerm → Int
  | .num n => (n : Int)
  | .ctr j => κ j
  | .mul n t => (n : Int) * t.eval κ
  | .add s t => s.eval κ + t.eval κ

/-- A constraint of the encoding. -/
inductive LCstr where
  /-- `c_j ≥ 0` (`mk_count_var`). -/
  | ge0 (j : Nat)
  /-- `t = 0` (`re.empty`). -/
  | eqZero (t : LTerm)
  /-- `t = 0 → c_j = 0` (`push_zero_guard`). -/
  | guard (t : LTerm) (j : Nat)
  /-- `t = c_j + c_k` (`re.union`). -/
  | eqSum (t : LTerm) (j k : Nat)
  /-- `c_j ≥ t`. -/
  | ge (j : Nat) (t : LTerm)
  /-- `c_j ≤ t`. -/
  | le (j : Nat) (t : LTerm)
  deriving DecidableEq, Repr

def LCstr.Holds (κ : Nat → Int) : LCstr → Prop
  | .ge0 j => 0 ≤ κ j
  | .eqZero t => t.eval κ = 0
  | .guard t j => t.eval κ = 0 → κ j = 0
  | .eqSum t j k => t.eval κ = κ j + κ k
  | .ge j t => t.eval κ ≤ κ j
  | .le j t => κ j ≤ t.eval κ

/-! ## The encoding -/

/-- The result of `rec`: the constraints, the contribution and the next free
counter index, or `none` for a bail. -/
abbrev Res := Option (List LCstr × LTerm × Nat)

/-- Go on after a recursive call that did not bail. -/
def cont (o : Res) (f : List LCstr → LTerm → Nat → Res) : Res :=
  match o with
  | some (cs, l, i) => f cs l i
  | none => none

theorem cont_eq_some {o : Res} {f : List LCstr → LTerm → Nat → Res}
    {p : List LCstr × LTerm × Nat} :
    cont o f = some p ↔ ∃ cs l i, o = some (cs, l, i) ∧ f cs l i = some p := by
  rcases o with _ | ⟨cs, l, i⟩
  · simp [cont]
  · constructor
    · intro h
      exact ⟨cs, l, i, rfl, h⟩
    · rintro ⟨cs', l', i', he, h⟩
      cases he
      exact h

/-- `rec` (`seq_parikh.cpp:725-831`) on the regex `z`, visited `t` times, with
`i` the next free counter index. -/
def enc : ZRE α σ → LTerm → Nat → Res
  | .empty, t, i => some ([.eqZero t], .num 0, i)
  | .all, t, i => some ([.ge0 i, .guard t i], .ctr i, i + 1)
  | .allchar, t, i => some ([], t, i)
  | .cls _, t, i => some ([], t, i)
  | .lit w, t, i => some ([], if w.length = 0 then .num 0 else .mul w.length t, i)
  | .concat r s, t, i =>
    cont (enc r t i) fun cs₁ l₁ i₁ =>
      cont (enc s t i₁) fun cs₂ l₂ i₂ => some (cs₁ ++ cs₂, .add l₁ l₂, i₂)
  | .union r s, t, i =>
    cont (enc r (.ctr i) (i + 2)) fun cs₁ l₁ i₁ =>
      cont (enc s (.ctr (i + 1)) i₁) fun cs₂ l₂ i₂ =>
        some (.ge0 i :: .ge0 (i + 1) :: .eqSum t i (i + 1) :: (cs₁ ++ cs₂), .add l₁ l₂, i₂)
  | .star r, t, i =>
    cont (enc r (.ctr i) (i + 1)) fun cs l i' => some (.ge0 i :: .guard t i :: cs, l, i')
  | .plus r, t, i =>
    cont (enc r (.ctr i) (i + 1)) fun cs l i' =>
      some (.ge0 i :: .ge i t :: .guard t i :: cs, l, i')
  | .opt r, t, i =>
    cont (enc r (.ctr i) (i + 1)) fun cs l i' => some (.ge0 i :: .le i t :: cs, l, i')
  | .loop r lo (some hi), t, i =>
    cont (enc r (.ctr i) (i + 1)) fun cs l i' =>
      some (.ge0 i :: .ge i (.mul lo t) :: .le i (.mul hi t) :: cs, l, i')
  | .loop r lo none, t, i =>
    cont (enc r (.ctr i) (i + 1)) fun cs l i' =>
      some (.ge0 i :: .ge i (.mul lo t) :: .guard t i :: cs, l, i')
  | .inter _ _, _, _ => none
  | .diff _ _, _, _ => none
  | .comp _, _, _ => none
  | .reverse _, _, _ => none

/-- `encode_length_set` (`seq_parikh.cpp:833-846`): `rec` from the root,
visited once, from counter `0`. -/
def encodeLengthSet (z : ZRE α σ) : Res := enc z (.num 1) 0

/-- `(re.* re.allchar)` gets the encoding that `is_full_seq` gives it: that of
`re.all`. -/
theorem enc_star_allchar (t : LTerm) (i : Nat) :
    enc (.star .allchar : ZRE α σ) t i = enc (.all : ZRE α σ) t i := rfl

/-! ## Pieces -/

/-- The total length of a list of words. -/
def total (ws : List (List σ)) : Nat := (ws.map List.length).sum

theorem total_nil : total ([] : List (List σ)) = 0 := rfl

theorem total_cons (w : List σ) (ws : List (List σ)) :
    total (w :: ws) = w.length + total ws := by
  unfold total
  rw [List.map_cons, List.sum_cons]

theorem total_append (ws ws' : List (List σ)) : total (ws ++ ws') = total ws + total ws' := by
  unfold total
  rw [List.map_append, List.sum_append]

theorem total_const {n : Nat} : ∀ {ws : List (List σ)}, (∀ w ∈ ws, w.length = n) →
    total ws = n * ws.length
  | [], _ => rfl
  | w :: ws, h => by
    rw [total_cons, total_const fun u hu => h u (List.mem_cons_of_mem _ hu),
      h w List.mem_cons_self, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Split each visit of a concatenation into its two parts. -/
theorem split_concat {R Q : List σ → Prop} : ∀ (ws : List (List σ)),
    (∀ w ∈ ws, ∃ w₁ w₂, w = w₁ ++ w₂ ∧ R w₁ ∧ Q w₂) →
    ∃ ws₁ ws₂ : List (List σ), ws₁.length = ws.length ∧ ws₂.length = ws.length ∧
      (∀ w ∈ ws₁, R w) ∧ (∀ w ∈ ws₂, Q w) ∧ total ws₁ + total ws₂ = total ws
  | [], _ => ⟨[], [], rfl, rfl, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, rfl⟩
  | w :: ws, h => by
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := h w List.mem_cons_self
    obtain ⟨ws₁, ws₂, e₁, e₂, hr, hq, ht⟩ :=
      split_concat ws fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨w₁ :: ws₁, w₂ :: ws₂, by rw [List.length_cons, List.length_cons, e₁],
      by rw [List.length_cons, List.length_cons, e₂], fun u hu => ?_, fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h₁
      · exact hr u hu
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h₂
      · exact hq u hu
    · rw [total_cons, total_cons, total_cons, List.length_append]
      omega

/-- Send each visit of a union to a side whose language has it. -/
theorem split_union {R Q : List σ → Prop} : ∀ (ws : List (List σ)), (∀ w ∈ ws, R w ∨ Q w) →
    ∃ ws₁ ws₂ : List (List σ), ws₁.length + ws₂.length = ws.length ∧
      (∀ w ∈ ws₁, R w) ∧ (∀ w ∈ ws₂, Q w) ∧ total ws₁ + total ws₂ = total ws
  | [], _ => ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, rfl⟩
  | w :: ws, h => by
    obtain ⟨ws₁, ws₂, e, hr, hq, ht⟩ :=
      split_union ws fun u hu => h u (List.mem_cons_of_mem _ hu)
    rcases h w List.mem_cons_self with hw | hw
    · refine ⟨w :: ws₁, ws₂, ?_, fun u hu => ?_, hq, ?_⟩
      · rw [List.length_cons, List.length_cons]
        omega
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hw
        · exact hr u hu
      · rw [total_cons, total_cons]
        omega
    · refine ⟨ws₁, w :: ws₂, ?_, hr, fun u hu => ?_, ?_⟩
      · rw [List.length_cons, List.length_cons]
        omega
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hw
        · exact hq u hu
      · rw [total_cons, total_cons]
        omega

/-- A word of `P*` is a concatenation of words of `P`. -/
theorem starL_pieces {P : List σ → Prop} {w : List σ} (h : starL P w) :
    ∃ ps : List (List σ), (∀ p ∈ ps, P p) ∧ total ps = w.length := by
  induction h with
  | nil => exact ⟨[], fun _ hp => absurd hp List.not_mem_nil, rfl⟩
  | @step w1 w2 _ h1 _ ih =>
    obtain ⟨ps, hps, ht⟩ := ih
    refine ⟨w1 :: ps, fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact hps p hp
    · rw [total_cons, ht, List.length_append]

/-- A word of `Pᵏ` is a concatenation of `k` words of `P`. -/
theorem powL_pieces {P : List σ → Prop} : ∀ (k : Nat) {w : List σ}, powL P k w →
    ∃ ps : List (List σ), ps.length = k ∧ (∀ p ∈ ps, P p) ∧ total ps = w.length
  | 0, w, h => by
    have hw : w = [] := h
    subst hw
    exact ⟨[], rfl, fun _ hp => absurd hp List.not_mem_nil, rfl⟩
  | k + 1, _, h => by
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    obtain ⟨ps, hlen, hps, ht⟩ := powL_pieces k h2
    refine ⟨w1 :: ps, by rw [List.length_cons, hlen], fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact hps p hp
    · rw [total_cons, ht, List.length_append]

/-- The iterations of all visits of a repetition, one after the other: if
each visit is split into between `lo` and `hi` pieces, all the pieces
together number between `lo` and `hi` times the visits, and none if there is
no visit. -/
theorem flat_pieces {R : List σ → Prop} {lo : Nat} {hi : Option Nat} : ∀ (ws : List (List σ)),
    (∀ w ∈ ws, ∃ ps : List (List σ), (∀ p ∈ ps, R p) ∧ total ps = w.length ∧
      lo ≤ ps.length ∧ ∀ n, hi = some n → ps.length ≤ n) →
    ∃ P : List (List σ), (∀ p ∈ P, R p) ∧ total P = total ws ∧ (ws = [] → P = []) ∧
      lo * ws.length ≤ P.length ∧ ∀ n, hi = some n → P.length ≤ n * ws.length
  | [], _ => ⟨[], fun _ hp => absurd hp List.not_mem_nil, rfl, fun _ => rfl,
      Nat.le_of_eq (Nat.mul_zero lo), fun _ _ => Nat.zero_le _⟩
  | w :: ws, h => by
    obtain ⟨ps, hps, ht, hlo, hhi⟩ := h w List.mem_cons_self
    obtain ⟨P, hP, hT, _, hlo', hhi'⟩ :=
      flat_pieces ws fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨ps ++ P, fun p hp => ?_, ?_, fun he => absurd he (List.cons_ne_nil _ _), ?_,
      fun n hn => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact hps p hp
      · exact hP p hp
    · rw [total_append, total_cons, ht, hT]
    · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · have := hhi n hn
      have := hhi' n hn
      rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-! ## Soundness -/

/-- `W` gives the counters `[i, i')` of an encoding values for the visits
`ws`: whatever the other counters are, if `t` is the number of visits, the
constraints hold and the contribution is the total length of the visits. -/
def Wit (t : LTerm) (i i' : Nat) (cs : List LCstr) (l : LTerm) (ws : List (List σ))
    (W : Nat → Int) : Prop :=
  ∀ κ : Nat → Int, (∀ j, i ≤ j → j < i' → κ j = W j) → t.eval κ = (ws.length : Int) →
    (∀ c ∈ cs, c.Holds κ) ∧ l.eval κ = (total ws : Int)

/-- The guard of a counter that counts the pieces `P` of the visits `ws`. -/
theorem guard_holds {κ : Nat → Int} {t : LTerm} {i : Nat} {ws P : List (List σ)}
    (k₀ : κ i = (P.length : Int)) (ht : t.eval κ = (ws.length : Int))
    (hnil : ws = [] → P = []) : (LCstr.guard t i).Holds κ := fun h0 => by
  obtain rfl : P = [] := hnil (List.eq_nil_of_length_eq_zero (by omega))
  exact k₀

/-- The unary nodes: the counter `c_i` counts the pieces `P` of the visits
`ws`, and the body's encoding, from `i + 1`, takes the pieces as its
visits. -/
theorem wit_counter {t : LTerm} {i i₁ : Nat} {cs : List LCstr} {l : LTerm}
    (hle : i + 1 ≤ i₁) {ws P : List (List σ)} (hT : total P = total ws) {W₁ : Nat → Int}
    (hW₁ : Wit (.ctr i) (i + 1) i₁ cs l P W₁) (extra : List LCstr)
    (hextra : ∀ κ : Nat → Int, κ i = (P.length : Int) → t.eval κ = (ws.length : Int) →
      ∀ c ∈ extra, c.Holds κ) :
    ∃ W, Wit t i i₁ (.ge0 i :: (extra ++ cs)) l ws W := by
  refine ⟨fun j => if j = i then (P.length : Int) else W₁ j, fun κ hκ ht => ?_⟩
  have k₀ : κ i = P.length := (hκ i (Nat.le_refl _) (by omega)).trans (ite_eq_left (rfl : i = i))
  obtain ⟨hc₁, hl₁⟩ := hW₁ κ (fun j hj hj' =>
    (hκ j (by omega) hj').trans (ite_eq_right (show j ≠ i by omega))) k₀
  refine ⟨fun c hc => ?_, by rw [hl₁, hT]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · show 0 ≤ κ i
    rw [k₀]
    exact Int.natCast_nonneg _
  rcases List.mem_append.mp hc with hc | hc
  · exact hextra κ k₀ ht c hc
  · exact hc₁ c hc

/-- The encoding is sound: if the visits of `z` are words `ws` of its
language, values of the counters `[i, i')` meet the constraints and make the
contribution the total length of `ws`. -/
theorem enc_sound [EBA α σ] (z : ZRE α σ) {t : LTerm} {i : Nat} {cs : List LCstr} {l : LTerm}
    {i' : Nat} (h : enc z t i = some (cs, l, i')) :
    i ≤ i' ∧ ∀ ws : List (List σ), (∀ w ∈ ws, z.L w) → ∃ W, Wit t i i' cs l ws W := by
  induction z generalizing t i cs l i' with
  | empty =>
    simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, fun ws hws => ⟨fun _ => 0, fun κ _ ht => ?_⟩⟩
    obtain rfl : ws = [] := by
      cases ws with
      | nil => rfl
      | cons w _ => exact False.elim (hws w List.mem_cons_self)
    refine ⟨fun c hc => ?_, rfl⟩
    obtain rfl := List.mem_singleton.mp hc
    exact ht
  | all =>
    simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_succ _, fun ws _ => ⟨fun _ => (total ws : Int), fun κ hκ ht => ?_⟩⟩
    have k₀ : κ i = total ws := hκ i (Nat.le_refl _) (Nat.lt_succ_self _)
    refine ⟨fun c hc => ?_, k₀⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · show 0 ≤ κ i
      rw [k₀]
      exact Int.natCast_nonneg _
    · obtain rfl := List.mem_singleton.mp hc
      intro h0
      obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact k₀
  | allchar =>
    simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, fun ws hws => ⟨fun _ => 0, fun κ _ ht =>
      ⟨fun c hc => absurd hc List.not_mem_nil, ?_⟩⟩⟩
    have h1 : total ws = 1 * ws.length := total_const fun w hw => by
      obtain ⟨c, rfl⟩ := hws w hw
      rfl
    rw [ht, h1, Nat.one_mul]
  | cls p =>
    simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, fun ws hws => ⟨fun _ => 0, fun κ _ ht =>
      ⟨fun c hc => absurd hc List.not_mem_nil, ?_⟩⟩⟩
    have h1 : total ws = 1 * ws.length := total_const fun w hw => by
      obtain ⟨c, rfl, _⟩ := hws w hw
      rfl
    rw [ht, h1, Nat.one_mul]
  | lit w =>
    simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, fun ws hws => ⟨fun _ => 0, fun κ _ ht =>
      ⟨fun c hc => absurd hc List.not_mem_nil, ?_⟩⟩⟩
    have h1 : total ws = w.length * ws.length := total_const fun u hu => by
      rw [show u = w from hws u hu]
    by_cases hw : w.length = 0
    · rw [ite_eq_left hw, h1, hw, Nat.zero_mul]
      rfl
    · rw [ite_eq_right hw, h1]
      show (w.length : Int) * t.eval κ = _
      rw [ht, Int.natCast_mul]
  | concat r s ihr ihs =>
    simp only [enc] at h
    obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
    obtain ⟨cs₂, l₂, i₂, h₂, h⟩ := cont_eq_some.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨le₁, hr⟩ := ihr h₁
    obtain ⟨le₂, hs⟩ := ihs h₂
    refine ⟨Nat.le_trans le₁ le₂, fun ws hws => ?_⟩
    obtain ⟨ws₁, ws₂, e₁, e₂, hw₁, hw₂, htot⟩ := split_concat (R := r.L) (Q := s.L) ws hws
    obtain ⟨W₁, hW₁⟩ := hr ws₁ hw₁
    obtain ⟨W₂, hW₂⟩ := hs ws₂ hw₂
    refine ⟨fun j => if j < i₁ then W₁ j else W₂ j, fun κ hκ ht => ?_⟩
    obtain ⟨hc₁, hl₁⟩ := hW₁ κ (fun j hj hj' =>
      (hκ j hj (by omega)).trans (ite_eq_left hj')) (by rw [ht, e₁])
    obtain ⟨hc₂, hl₂⟩ := hW₂ κ (fun j hj hj' =>
      (hκ j (by omega) hj').trans (ite_eq_right (show ¬j < i₁ by omega))) (by rw [ht, e₂])
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact hc₁ c hc
      · exact hc₂ c hc
    · show l₁.eval κ + l₂.eval κ = _
      rw [hl₁, hl₂, ← htot, Int.natCast_add]
  | union r s ihr ihs =>
    simp only [enc] at h
    obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
    obtain ⟨cs₂, l₂, i₂, h₂, h⟩ := cont_eq_some.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨le₁, hr⟩ := ihr h₁
    obtain ⟨le₂, hs⟩ := ihs h₂
    refine ⟨by omega, fun ws hws => ?_⟩
    obtain ⟨ws₁, ws₂, e, hw₁, hw₂, htot⟩ := split_union (R := r.L) (Q := s.L) ws hws
    obtain ⟨W₁, hW₁⟩ := hr ws₁ hw₁
    obtain ⟨W₂, hW₂⟩ := hs ws₂ hw₂
    refine ⟨fun j => if j = i then (ws₁.length : Int) else if j = i + 1 then (ws₂.length : Int)
      else if j < i₁ then W₁ j else W₂ j, fun κ hκ ht => ?_⟩
    have k₀ : κ i = ws₁.length :=
      (hκ i (Nat.le_refl _) (by omega)).trans (ite_eq_left (rfl : i = i))
    have k₁ : κ (i + 1) = ws₂.length := (hκ (i + 1) (by omega) (by omega)).trans
      ((ite_eq_right (show i + 1 ≠ i by omega)).trans (ite_eq_left (rfl : i + 1 = i + 1)))
    obtain ⟨hc₁, hl₁⟩ := hW₁ κ (fun j hj hj' => (hκ j (by omega) (by omega)).trans
      ((ite_eq_right (show j ≠ i by omega)).trans ((ite_eq_right (show j ≠ i + 1 by omega)).trans
        (ite_eq_left hj')))) k₀
    obtain ⟨hc₂, hl₂⟩ := hW₂ κ (fun j hj hj' => (hκ j (by omega) hj').trans
      ((ite_eq_right (show j ≠ i by omega)).trans ((ite_eq_right (show j ≠ i + 1 by omega)).trans
        (ite_eq_right (show ¬j < i₁ by omega))))) k₁
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · show 0 ≤ κ i
        rw [k₀]
        exact Int.natCast_nonneg _
      rcases List.mem_cons.mp hc with rfl | hc
      · show 0 ≤ κ (i + 1)
        rw [k₁]
        exact Int.natCast_nonneg _
      rcases List.mem_cons.mp hc with rfl | hc
      · show t.eval κ = κ i + κ (i + 1)
        rw [ht, k₀, k₁]
        omega
      rcases List.mem_append.mp hc with hc | hc
      · exact hc₁ c hc
      · exact hc₂ c hc
    · show l₁.eval κ + l₂.eval κ = _
      rw [hl₁, hl₂, ← htot, Int.natCast_add]
  | inter _ _ _ _ => simp [enc] at h
  | diff _ _ _ _ => simp [enc] at h
  | comp _ _ => simp [enc] at h
  | star r ihr =>
    simp only [enc] at h
    obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨le₁, hr⟩ := ihr h₁
    refine ⟨by omega, fun ws hws => ?_⟩
    obtain ⟨P, hP, hT, hnil, _, _⟩ := flat_pieces (R := r.L) (lo := 0) (hi := none) ws
      fun w hw => by
        obtain ⟨ps, hps, ht⟩ := starL_pieces (P := r.L) (hws w hw)
        exact ⟨ps, hps, ht, Nat.zero_le _, fun _ h => by cases h⟩
    obtain ⟨W₁, hW₁⟩ := hr P hP
    exact wit_counter le₁ hT hW₁ [.guard t i] fun κ k₀ ht c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact guard_holds k₀ ht hnil
  | plus r ihr =>
    simp only [enc] at h
    obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨le₁, hr⟩ := ihr h₁
    refine ⟨by omega, fun ws hws => ?_⟩
    obtain ⟨P, hP, hT, hnil, hlo, _⟩ := flat_pieces (R := r.L) (lo := 1) (hi := none) ws
      fun w hw => by
        obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hws w hw
        obtain ⟨ps, hps, ht⟩ := starL_pieces (P := r.L) h₂
        refine ⟨w₁ :: ps, fun p hp => ?_, by rw [total_cons, ht, List.length_append],
          by rw [List.length_cons]; omega, fun _ h => by cases h⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h₁
        · exact hps p hp
    obtain ⟨W₁, hW₁⟩ := hr P hP
    exact wit_counter le₁ hT hW₁ [.ge i t, .guard t i] fun κ k₀ ht c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · show t.eval κ ≤ κ i
        rw [ht, k₀]
        omega
      obtain rfl := List.mem_singleton.mp hc
      exact guard_holds k₀ ht hnil
  | opt r ihr =>
    simp only [enc] at h
    obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨le₁, hr⟩ := ihr h₁
    refine ⟨by omega, fun ws hws => ?_⟩
    obtain ⟨P, hP, hT, _, _, hhi⟩ := flat_pieces (R := r.L) (lo := 0) (hi := some 1) ws
      fun w hw => by
        rcases hws w hw with rfl | h₁
        · exact ⟨[], fun _ hp => absurd hp List.not_mem_nil, rfl, Nat.le_refl _,
            fun _ _ => Nat.zero_le _⟩
        · refine ⟨[w], fun p hp => ?_, by rw [total_cons, total_nil, Nat.add_zero],
            Nat.zero_le _, fun n hn => ?_⟩
          · obtain rfl := List.mem_singleton.mp hp
            exact h₁
          · cases hn
            exact Nat.le_refl _
    obtain ⟨W₁, hW₁⟩ := hr P hP
    exact wit_counter le₁ hT hW₁ [.le i t] fun κ k₀ ht c hc => by
      obtain rfl := List.mem_singleton.mp hc
      show κ i ≤ t.eval κ
      have := hhi 1 rfl
      rw [ht, k₀]
      omega
  | loop r lo hi ihr =>
    have pieces : ∀ ws : List (List σ), (∀ w ∈ ws, (ZRE.loop r lo hi).L w) →
        ∃ P : List (List σ), (∀ p ∈ P, r.L p) ∧ total P = total ws ∧ (ws = [] → P = []) ∧
          lo * ws.length ≤ P.length ∧ ∀ n, hi = some n → P.length ≤ n * ws.length :=
      fun ws hws => flat_pieces ws fun w hw => by
        obtain ⟨k, hlo, hhi, hk⟩ := hws w hw
        obtain ⟨ps, hlen, hps, ht⟩ := powL_pieces (P := r.L) k hk
        exact ⟨ps, hps, ht, by omega, fun n hn => by have := hhi n hn; omega⟩
    cases hi with
    | some hi =>
      simp only [enc] at h
      obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨le₁, hr⟩ := ihr h₁
      refine ⟨by omega, fun ws hws => ?_⟩
      obtain ⟨P, hP, hT, _, hlo, hhi⟩ := pieces ws hws
      obtain ⟨W₁, hW₁⟩ := hr P hP
      exact wit_counter le₁ hT hW₁ [.ge i (.mul lo t), .le i (.mul hi t)]
        fun κ k₀ ht c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · show (lo : Int) * t.eval κ ≤ κ i
            rw [ht, k₀, ← Int.natCast_mul]
            exact Int.ofNat_le.mpr hlo
          obtain rfl := List.mem_singleton.mp hc
          show κ i ≤ (hi : Int) * t.eval κ
          rw [ht, k₀, ← Int.natCast_mul]
          exact Int.ofNat_le.mpr (hhi hi rfl)
    | none =>
      simp only [enc] at h
      obtain ⟨cs₁, l₁, i₁, h₁, h⟩ := cont_eq_some.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨le₁, hr⟩ := ihr h₁
      refine ⟨by omega, fun ws hws => ?_⟩
      obtain ⟨P, hP, hT, hnil, hlo, _⟩ := pieces ws hws
      obtain ⟨W₁, hW₁⟩ := hr P hP
      exact wit_counter le₁ hT hW₁ [.ge i (.mul lo t), .guard t i] fun κ k₀ ht c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · show (lo : Int) * t.eval κ ≤ κ i
          rw [ht, k₀, ← Int.natCast_mul]
          exact Int.ofNat_le.mpr hlo
        obtain rfl := List.mem_singleton.mp hc
        exact guard_holds k₀ ht hnil
  | reverse _ _ => simp [enc] at h

/-- The encoding from the root is sound: for a word `u` of the regex, values
of the counters `0 … n-1` meet the constraints and make the contribution the
length of `u`. -/
theorem encodeLengthSet_sound [EBA α σ] {z : ZRE α σ} {cs : List LCstr} {l : LTerm} {n : Nat}
    (h : encodeLengthSet z = some (cs, l, n)) {u : List σ} (hu : z.L u) :
    ∃ W : Nat → Int, ∀ κ : Nat → Int, (∀ j, j < n → κ j = W j) →
      (∀ c ∈ cs, c.Holds κ) ∧ l.eval κ = (u.length : Int) := by
  obtain ⟨_, hs⟩ := enc_sound z h
  obtain ⟨W, hW⟩ := hs [u] fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    exact hu
  refine ⟨W, fun κ hκ => ?_⟩
  obtain ⟨hc, hl⟩ := hW κ (fun j _ hj => hκ j hj) rfl
  exact ⟨hc, by rw [hl, total_cons, total_nil, Nat.add_zero]⟩

/-! ## Counters -/

/-- `W` gives the counters of `z`'s encoding values for the word `u`. -/
def Good (z : ZRE α σ) (u : List σ) (W : Nat → Int) : Prop :=
  ∀ cs l n, encodeLengthSet z = some (cs, l, n) → ∀ κ : Nat → Int,
    (∀ j, j < n → κ j = W j) → (∀ c ∈ cs, c.Holds κ) ∧ l.eval κ = (u.length : Int)

open Classical in
/-- The definitional values of the counters of `z`'s encoding for the word
`u`: chosen values that work, if there are any. -/
noncomputable def wit (z : ZRE α σ) (u : List σ) : Nat → Int :=
  if h : ∃ W, Good z u W then Classical.choose h else fun _ => 0

theorem wit_good [EBA α σ] {z : ZRE α σ} {u : List σ} (hu : z.L u) : Good z u (wit z u) := by
  have hex : ∃ W, Good z u W := by
    rcases he : encodeLengthSet z with _ | ⟨cs, l, n⟩
    · exact ⟨fun _ => 0, fun _ _ _ h => by rw [he] at h; cases h⟩
    · obtain ⟨W, hW⟩ := encodeLengthSet_sound he hu
      refine ⟨W, fun cs' l' n' h => ?_⟩
      rw [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hW
  rw [wit, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem int_not_mem_varsW (x : I) (w : Word σ S C) : Var.int x ∉ (varsW w : List (Var S C I)) := by
  intro h
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp h
  rcases t with c | y
  · rcases c with a | y
    · exact absurd ht List.not_mem_nil
    · cases List.mem_singleton.mp ht
  · cases List.mem_singleton.mp ht

section Skolems
variable [DecidableEq I]

/-- The counter `j` of the membership `w ∈ z`, named `rc j`, as an integer
skolem: its definitional value is the `j`-th chosen value for the value of
`w`, so it reads only the variables of `w`. -/
noncomputable def counterSkolem (z : ZRE α σ) (w : Word σ S C) (rc : Nat → I) (j : Nat) :
    Skolem σ S C I :=
  Skolem.ofInt (rc j) (varsW w) (fun V => wit z (evalW V w) j) (int_not_mem_varsW _ _)
    fun _ _ h => by rw [evalW_congr_vars h]

/-- The counters `0 … n-1` of the membership `w ∈ z`. -/
noncomputable def counterSkolems (z : ZRE α σ) (w : Word σ S C) (rc : Nat → I) (n : Nat) :
    List (Skolem σ S C I) :=
  (List.range n).map (counterSkolem z w rc)

theorem counterSkolem_var (z : ZRE α σ) (w : Word σ S C) (rc : Nat → I) (j : Nat) :
    (counterSkolem z w rc j).var = .int (rc j) := rfl

theorem counterSkolem_reads (z : ZRE α σ) (w : Word σ S C) (rc : Nat → I) (j : Nat) :
    (counterSkolem z w rc j).reads = varsW w := rfl

/-- Counters of any memberships form a well-ordered skolem table if their
symbols are distinct: no counter reads an integer variable. -/
theorem counters_wellOrdered {ks : List (Skolem σ S C I)}
    (hks : ∀ k ∈ ks, ∃ (z : ZRE α σ) (w : Word σ S C) (rc : Nat → I) (j : Nat),
      k = counterSkolem z w rc j)
    (hnd : (ks.map Skolem.var).Nodup) : SkWellOrdered ks :=
  skWellOrdered_of_nodup hnd fun k hk k' hk' => by
    obtain ⟨_, w, _, _, rfl⟩ := hks k hk
    obtain ⟨_, _, _, _, rfl⟩ := hks k' hk'
    rw [counterSkolem_var, counterSkolem_reads]
    exact int_not_mem_varsW _ w

/-- The counters of one encoding have distinct symbols if `rc` is injective
on its indices. -/
theorem counterSkolems_nodup {z : ZRE α σ} {w : Word σ S C} {rc : Nat → I} {n : Nat}
    (hrc : ∀ j k, j < n → k < n → rc j = rc k → j = k) :
    ((counterSkolems z w rc n).map Skolem.var).Nodup := by
  unfold counterSkolems
  rw [List.map_map]
  exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ha hb hne he =>
    hne (hrc _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) (Var.int.inj he)))
    List.nodup_range)

theorem counterSkolems_wellOrdered {z : ZRE α σ} {w : Word σ S C} {rc : Nat → I} {n : Nat}
    (hrc : ∀ j k, j < n → k < n → rc j = rc k → j = k) :
    SkWellOrdered (counterSkolems z w rc n) :=
  counters_wellOrdered (fun k hk => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
    exact ⟨z, w, rc, j, rfl⟩) (counterSkolems_nodup hrc)

/-- The counters of a new encoding can join a well-ordered table if their
symbols are fresh: no older skolem has or reads one of them. -/
theorem counterSkolems_append {ks : List (Skolem σ S C I)} (hw : SkWellOrdered ks)
    {z : ZRE α σ} {w : Word σ S C} {rc : Nat → I} {n : Nat}
    (hrc : ∀ j k, j < n → k < n → rc j = rc k → j = k)
    (hfresh : ∀ k ∈ ks, ∀ j, j < n → Var.int (rc j) ≠ k.var ∧ Var.int (rc j) ∉ k.reads) :
    SkWellOrdered (ks ++ counterSkolems z w rc n) :=
  hw.append (counterSkolems_wellOrdered hrc) fun k hk k' hk' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk'
    exact hfresh k hk j (List.mem_range.mp hj)

/-- A valuation that meets the counter definitions gives the counters their
definitional values. -/
theorem counter_def_of_skSat {z : ZRE α σ} {w : Word σ S C} {rc : Nat → I} {n : Nat}
    {ks : List (Skolem σ S C I)} (hsub : counterSkolems z w rc n ⊆ ks) {V : Asg σ S C I}
    (hV : SkSat ks V) : ∀ j, j < n → V.int (rc j) = wit z (evalW V w) j :=
  fun j hj => hV _ (hsub (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

end Skolems

/-- The lemmas that the mem facet adds for the encoding `(cs, l)` of the
membership of `w`, over the counters `rc j`: each constraint, then
`len(w) = l`. -/
def lemmas (w : Word σ S C) (rc : Nat → I) (cs : List LCstr) (l : LTerm) (dep : List Λ) :
    List (DFact α σ S C I Λ) :=
  cs.map (fun c => ⟨.ari fun V => c.Holds fun j => V.int (rc j), dep⟩) ++
    [⟨.ari fun V => (lenW V w : Int) = l.eval fun j => V.int (rc j), dep⟩]

end LengthSet

/-- The length-set lemmas of the mem facet (O1, `seq_mem_facet.cpp:710-728`):
a membership `w ∈ memb q` whose Z3 regex `z` has the encoding `(cs, l, n)`
gives each constraint of `cs` and `len(w) = l`, with the membership's
dependency, under a valuation in which the counters `rc j` have their
definitional values. -/
theorem WalkInv.mem_length_set [EBA α σ] {T : Transitions α} {V : Asg σ S C I} {D : List Λ}
    {fs : List (DFact α σ S C I Λ)} (h : WalkInv T V D fs) {w : Word σ S C} {q : RE α}
    {z : SeqRegular.ZRE α σ} {dep : List Λ}
    (hmem : (⟨.mem w (.memb q), dep⟩ : DFact α σ S C I Λ) ∈ fs)
    (hqz : ∀ u, L q u → z.L u) {cs : List LengthSet.LCstr} {l : LengthSet.LTerm} {n : Nat}
    (henc : LengthSet.encodeLengthSet z = some (cs, l, n)) {rc : Nat → I}
    (hdef : ∀ j, j < n → V.int (rc j) = LengthSet.wit z (evalW V w) j) :
    WalkInv T V D (LengthSet.lemmas w rc cs l dep ++ fs) := by
  intro f hf hfD
  rcases List.mem_append.mp hf with hf | hf
  · have key : dep ⊆ D → (∀ c ∈ cs, c.Holds fun j => V.int (rc j)) ∧
        l.eval (fun j => V.int (rc j)) = (lenW V w : Int) := fun hd =>
      LengthSet.wit_good (hqz _ ((View.holds_memb (m := .brz) T q _).mp (h _ hmem hd)))
        cs l n henc (fun j => V.int (rc j)) hdef
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      exact (key hfD).1 c hc
    · obtain rfl := List.mem_singleton.mp hf
      exact (key hfD).2.symm
  · exact h f hf hfD

/-! ## Examples -/

namespace LengthSet

open Z3SeqProofs.SeqRegular

section Examples

/-- The lemmas of an encoding hold under `κ` for a word of length `len`. -/
def Meets (e : Res) (len : Int) (κ : Nat → Int) : Prop :=
  match e with
  | some (cs, l, _) => (∀ c ∈ cs, c.Holds κ) ∧ l.eval κ = len
  | none => True

/-- `(aa)*`: a counter for the star, with its guard; the contribution is
`2·c₀`. -/
example : encodeLengthSet (.star (.lit [0, 0]) : ZRE Nat Nat) =
    some ([.ge0 0, .guard (.num 1) 0], .mul 2 (.ctr 0), 1) := rfl

/-- `(aa)* ∪ (bbb)*`: the union's counters `c₀, c₁` split the visit, and
the stars' counters `c₂, c₃` count the iterations. -/
example : encodeLengthSet (.union (.star (.lit [0, 0])) (.star (.lit [1, 1, 1])) : ZRE Nat Nat) =
    some ([.ge0 0, .ge0 1, .eqSum (.num 1) 0 1, .ge0 2, .guard (.ctr 0) 2, .ge0 3,
      .guard (.ctr 1) 3], .add (.mul 2 (.ctr 2)) (.mul 3 (.ctr 3)), 4) := rfl

/-- `x ∈ (aa)* ∪ (bbb)*` with `len(x) = 5` is refuted
(`tst_regex_length_union`). -/
example (κ : Nat → Int) :
    ¬Meets (encodeLengthSet (.union (.star (.lit [0, 0])) (.star (.lit [1, 1, 1])) :
      ZRE Nat Nat)) 5 κ := by
  intro hm
  rw [show encodeLengthSet (.union (.star (.lit [0, 0])) (.star (.lit [1, 1, 1])) :
      ZRE Nat Nat) = some ([.ge0 0, .ge0 1, .eqSum (.num 1) 0 1, .ge0 2, .guard (.ctr 0) 2,
        .ge0 3, .guard (.ctr 1) 3], .add (.mul 2 (.ctr 2)) (.mul 3 (.ctr 3)), 4) from rfl] at hm
  simp [Meets, LCstr.Holds, LTerm.eval] at hm
  omega

/-- `x ∈ (abc)*` with `len(x) = 2` is refuted (`tst_regex_length_scopes`). -/
example (κ : Nat → Int) :
    ¬Meets (encodeLengthSet (.star (.lit [0, 1, 2]) : ZRE Nat Nat)) 2 κ := by
  intro hm
  rw [show encodeLengthSet (.star (.lit [0, 1, 2]) : ZRE Nat Nat) =
      some ([.ge0 0, .guard (.num 1) 0], .mul 3 (.ctr 0), 1) from rfl] at hm
  simp [Meets, LCstr.Holds, LTerm.eval] at hm
  omega

/-- Why counters need distinct symbols (`tst_regex_length_equivalent_keys`):
`aaaa` is in `(aa)*` and in `(aa)* ∪ (aa)*`, so each encoding admits length 4
(`encodeLengthSet_sound`), but no values of counters shared between the two
encodings meet both. -/
example (κ : Nat → Int) :
    ¬(Meets (encodeLengthSet (.star (.lit [0, 0]) : ZRE Nat Nat)) 4 κ ∧
      Meets (encodeLengthSet (.union (.star (.lit [0, 0])) (.star (.lit [0, 0])) :
        ZRE Nat Nat)) 4 κ) := by
  intro ⟨hm₁, hm₂⟩
  rw [show encodeLengthSet (.star (.lit [0, 0]) : ZRE Nat Nat) =
      some ([.ge0 0, .guard (.num 1) 0], .mul 2 (.ctr 0), 1) from rfl] at hm₁
  rw [show encodeLengthSet (.union (.star (.lit [0, 0])) (.star (.lit [0, 0])) :
      ZRE Nat Nat) = some ([.ge0 0, .ge0 1, .eqSum (.num 1) 0 1, .ge0 2, .guard (.ctr 0) 2,
        .ge0 3, .guard (.ctr 1) 3], .add (.mul 2 (.ctr 2)) (.mul 2 (.ctr 3)), 4) from rfl] at hm₂
  simp [Meets, LCstr.Holds, LTerm.eval] at hm₁ hm₂
  omega

/-- Why counters of terms that the input equates need distinct symbols
(`tst_regex_length_equated_keys`): `a*` and `(aa)* ∪ a(aa)*` have the same
language, so an input may equate them, and `aaaa` is in both, but no values
of counters shared between the two encodings meet both. Counter 0 counts the
iterations of the star in the first encoding and the visits of a union side
in the second. -/
example (κ : Nat → Int) :
    ¬(Meets (encodeLengthSet (.star (.lit [0]) : ZRE Nat Nat)) 4 κ ∧
      Meets (encodeLengthSet (.union (.star (.lit [0, 0]))
        (.concat (.lit [0]) (.star (.lit [0, 0]))) : ZRE Nat Nat)) 4 κ) := by
  intro ⟨hm₁, hm₂⟩
  rw [show encodeLengthSet (.star (.lit [0]) : ZRE Nat Nat) =
      some ([.ge0 0, .guard (.num 1) 0], .mul 1 (.ctr 0), 1) from rfl] at hm₁
  rw [show encodeLengthSet (.union (.star (.lit [0, 0]))
      (.concat (.lit [0]) (.star (.lit [0, 0]))) : ZRE Nat Nat) =
      some ([.ge0 0, .ge0 1, .eqSum (.num 1) 0 1, .ge0 2, .guard (.ctr 0) 2, .ge0 3,
        .guard (.ctr 1) 3], .add (.mul 2 (.ctr 2)) (.add (.mul 1 (.ctr 1)) (.mul 2 (.ctr 3))),
        4) from rfl] at hm₂
  simp [Meets, LCstr.Holds, LTerm.eval] at hm₁ hm₂
  omega

end Examples

end LengthSet

end Z3SeqProofs.NSeq
