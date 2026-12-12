import Z3SeqProofs.Loops

/-
The syntactic regex inclusion test `seq_subset::is_subset`
(`src/ast/rewriter/seq_subset.cpp`). The rewriter's union and
intersection normalization (`SeqRewriter.lean`) and the union and
intersection of the derivative engine (`SmartDerivative.lean`) consult
it before they build a node.

`subsetStep` is one iteration of the `while` loop of `is_subset_rec`: its
rules in the same order, each a disjunct of a Boolean `||` chain, with
the recursive calls delegated to its argument. `isSubsetAux` ties the
knot with fuel. Every recursive call is on a pair of strictly smaller
total size, so the fuel `size a + size b` of `isSubset` never runs out,
and as in Z3 the depth bound `m_max_depth = 3` is the only cut-off. The
tail call of the concatenation rule (`a = a2; b = b2; continue`) is a
recursive call at the same depth. `isSubset_sound` proves that a `true`
verdict is a language inclusion.

Z3 has nodes that `RE` lacks, and recognizers that tell them apart. The
model reads them as follows.

* `re.all` (`OP_RE_FULL_SEQ_SET`) is `RE.fullSeq`, i.e. `(pred ⊤)*`. Z3's
  constructors build `Σ*` as `re.all`, which `is_star` does not match, so
  `RE.asStarZ` does not match `RE.fullSeq`.
* `re.+ re.allchar`, the only `re.+` node that `mk_re_plus` builds (it
  gives up on `full_char` and rewrites every other argument), is
  `RE.dotPlus`, i.e. `Σ·Σ*`. `is_concat` does not match it, so neither
  does `RE.asConcat`, and `RE.asPlus` recognizes it with argument `Σ`. A
  raw `Σ·Σ*` is read as `Σ⁺` too; Z3's constructors never build it.
* `is_dot_plus` also matches `Σ*·Σ`, and so does `RE.isDotPlus`.
* `pred` stands for `re.range`, `re.allchar` and `re.of.pred`. The range
  rules (range containment and `to_re(c) ⊆ range`) are not modeled, nor
  is the rule for `re.diff`, which has no `RE` counterpart. The rule
  `R1+ ⊆ R2+` is dead: both sides can only be `Σ⁺`, which the rule
  `a == b` already covers.
* `RE.loop r lo (some hi)` is the two-parameter `((_ re.loop lo hi) r)`,
  the only loop that `is_loop(a, a1, la, ua)` matches, and so the only one
  that `RE.asLoop` matches.

Dropping a rule loses inclusions, never soundness.
-/
namespace Z3SeqProofs

variable {α σ : Type} [EBA α σ]

/-! ## Recognizers -/

/-- `Σ⁺`: `re.+ re.allchar`, as `Σ·Σ*`. -/
def RE.dotPlus : RE α := .concat (.pred EBA.top) RE.fullSeq

theorem L_dotPlus (w : List σ) : L (RE.dotPlus : RE α) w ↔ w ≠ [] := by
  constructor
  · rintro ⟨w1, w2, rfl, ⟨c, rfl, _⟩, _⟩
    simp
  · intro hw
    obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    exact ⟨[c], w', rfl, ⟨c, rfl, EBA.models_top c⟩, L_fullSeq w'⟩

/-- `seq_util::rex::is_dot_plus`: `Σ⁺`, or `Σ*·Σ`. -/
def RE.isDotPlus [DecidableEq α] (r : RE α) : Bool :=
  r == RE.dotPlus || r == .concat RE.fullSeq (.pred EBA.top)

theorem RE.isDotPlus_lang [DecidableEq α] {r : RE α} (h : r.isDotPlus = true) (w : List σ) :
    L r w ↔ w ≠ [] := by
  simp only [RE.isDotPlus, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact L_dotPlus w
  · constructor
    · rintro ⟨w1, w2, rfl, _, ⟨c, rfl, _⟩⟩
      simp
    · intro hw
      rcases List.eq_nil_or_concat w with rfl | ⟨u, c, rfl⟩
      · exact absurd rfl hw
      · exact ⟨u, [c], List.concat_eq_append .., L_fullSeq u, ⟨c, rfl, EBA.models_top c⟩⟩

/-- `is_star` on the regexes Z3's constructors build, in which `Σ*` is the
`re.all` node rather than a star. -/
def RE.asStarZ [DecidableEq α] : RE α → Option (RE α)
  | .star r => if r.isFullChar then none else some r
  | _ => none

theorem RE.asStarZ_eq_some [DecidableEq α] {r r1 : RE α} (h : r.asStarZ = some r1) :
    r = .star r1 := by
  cases r <;> simp only [RE.asStarZ, reduceCtorEq] at h
  split at h
  · cases h
  · cases h; rfl

/-- `is_concat` on the regexes Z3's constructors build, in which `Σ⁺` is a
`re.+` node rather than a concatenation. -/
def RE.asConcat [DecidableEq α] : RE α → Option (RE α × RE α)
  | .concat r1 r2 => if r1.isFullChar && r2.isFullSeq then none else some (r1, r2)
  | _ => none

theorem RE.asConcat_eq_some [DecidableEq α] {r r1 r2 : RE α}
    (h : r.asConcat = some (r1, r2)) : r = .concat r1 r2 := by
  cases r <;> simp only [RE.asConcat, reduceCtorEq] at h
  split at h
  · cases h
  · cases h; rfl

/-- `is_plus`: only `Σ⁺` is a `re.+` node (see the module docstring). -/
def RE.asPlus [DecidableEq α] (r : RE α) : Option (RE α) :=
  if r = RE.dotPlus then some (.pred EBA.top) else none

theorem RE.asPlus_eq_some [DecidableEq α] {r r1 : RE α} (h : r.asPlus = some r1) :
    r = RE.dotPlus ∧ r1 = .pred EBA.top := by
  unfold RE.asPlus at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- `is_intersection`; `is_union` is `RE.asUnion` (`SmartUnion.lean`). -/
def RE.asInter : RE α → Option (RE α × RE α)
  | .inter r1 r2 => some (r1, r2)
  | _ => none

theorem RE.asInter_eq_some_iff {r r1 r2 : RE α} :
    r.asInter = some (r1, r2) ↔ r = .inter r1 r2 := by
  cases r <;> simp [RE.asInter]

/-- `is_loop(r, r1, lo, hi)`, which matches only two-parameter loops. -/
def RE.asLoop : RE α → Option (RE α × Nat × Nat)
  | .loop r lo (some hi) => some (r, lo, hi)
  | _ => none

theorem RE.asLoop_eq_some {r r1 : RE α} {lo hi : Nat} (h : r.asLoop = some (r1, lo, hi)) :
    r = .loop r1 lo (some hi) := by
  unfold RE.asLoop at h
  split at h
  · cases h; rfl
  · cases h

/-! ## Concatenation factors -/

/-- The language of a list of concatenation factors. -/
def LList : List (RE α) → List σ → Prop
  | [], w => w = []
  | r :: rs, w => ∃ w1 w2, w = w1 ++ w2 ∧ L r w1 ∧ LList rs w2

theorem LList_singleton (r : RE α) (w : List σ) : LList [r] w ↔ L r w := by
  constructor
  · rintro ⟨w1, w2, rfl, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨w, [], by simp, h, rfl⟩

theorem LList_append (l1 l2 : List (RE α)) (w : List σ) :
    LList (l1 ++ l2) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ LList l1 w1 ∧ LList l2 w2 := by
  induction l1 generalizing w with
  | nil =>
    constructor
    · intro h
      exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩
      exact h
  | cons r rs ih =>
    simp only [List.cons_append, LList]
    constructor
    · rintro ⟨u1, u2, rfl, hr, hu2⟩
      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := (ih u2).mp hu2
      exact ⟨u1 ++ v1, v2, by simp, ⟨u1, v1, rfl, hr, hv1⟩, hv2⟩
    · rintro ⟨w1, w2, rfl, ⟨x1, x2, rfl, hr, hx2⟩, hw2⟩
      exact ⟨x1, x2 ++ w2, by simp, hr, (ih _).mpr ⟨x2, w2, rfl, hx2, hw2⟩⟩

/-- `seq_subset::flatten_concat`: the factors along the `is_concat`
spine. -/
def RE.flatConcat [DecidableEq α] : RE α → List (RE α)
  | .concat r1 r2 =>
    if r1.isFullChar && r2.isFullSeq then [.concat r1 r2] else r1.flatConcat ++ r2.flatConcat
  | r => [r]

theorem RE.flatConcat_lang [DecidableEq α] (r : RE α) (w : List σ) :
    LList r.flatConcat w ↔ L r w := by
  induction r generalizing w with
  | concat r1 r2 ih1 ih2 =>
    simp only [RE.flatConcat]
    split
    · exact LList_singleton _ w
    · rw [LList_append]
      simp only [ih1, ih2, L]
  | _ => exact LList_singleton _ w

/-- `seq_subset::ends_with`: the factors of `suf` are a suffix of the
factors of `a`. -/
def endsWith [DecidableEq α] (a suf : RE α) : Bool :=
  a == suf ||
    (decide (suf.flatConcat.length ≤ a.flatConcat.length) &&
      a.flatConcat.drop (a.flatConcat.length - suf.flatConcat.length) == suf.flatConcat)

theorem endsWith_sound [DecidableEq α] {a suf : RE α} (h : endsWith a suf = true)
    (w : List σ) (ha : L a w) : L (.concat RE.fullSeq suf) w := by
  simp only [endsWith, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨_, hd⟩
  · exact ⟨[], w, rfl, L_fullSeq [], ha⟩
  · have hsplit := List.take_append_drop
      (a.flatConcat.length - suf.flatConcat.length) a.flatConcat
    rw [hd] at hsplit
    have hl : LList (List.take (a.flatConcat.length - suf.flatConcat.length) a.flatConcat ++
        suf.flatConcat) w := by
      rw [hsplit]
      exact (RE.flatConcat_lang a w).mpr ha
    obtain ⟨w1, w2, rfl, _, h2⟩ := (LList_append _ _ w).mp hl
    exact ⟨w1, w2, rfl, L_fullSeq w1, (RE.flatConcat_lang suf w2).mp h2⟩

/-! ## The inclusion test -/

/-- `m_max_depth`. -/
def subsetMaxDepth : Nat := 3

/-- One iteration of the `while` loop of `seq_subset::is_subset_rec`;
`rec d a b` is the recursive call `is_subset_rec(a, b, d)`. -/
def subsetStep [DecidableEq α] (rec : Nat → RE α → RE α → Bool) (d : Nat) (a b : RE α) :
    Bool :=
  a == b || a.isEmpty || b.isFullSeq || (a.isEpsilon && null b) ||
  (decide (d < subsetMaxDepth) && (
    -- a ⊆ .+ iff a is non-nullable
    (b.isDotPlus && !null a) ||
    -- e ⊆ a*
    (a.isEpsilon && b.asStarZ.isSome) ||
    -- a ⊆ b1* if a ⊆ b1
    (match b.asStarZ with
     | some b1 => rec d a b1
     | none => false) ||
    -- R1* ⊆ R2* if R1 ⊆ R2
    (match a.asStarZ, b.asStarZ with
     | some a1, some b1 => rec (d + 1) a1 b1
     | _, _ => false) ||
    -- R ⊆ R+
    (match b.asPlus with
     | some b1 => rec d a b1
     | none => false) ||
    -- R+ ⊆ R*
    (match a.asPlus, b.asStarZ with
     | some a1, some b1 => rec (d + 1) a1 b1
     | _, _ => false) ||
    -- a ⊆ b1 ∪ b2 if a ⊆ b1 or a ⊆ b2
    (match b.asUnion with
     | some (b1, b2) => rec (d + 1) a b1 || rec (d + 1) a b2
     | none => false) ||
    -- a1 ∪ a2 ⊆ b if a1 ⊆ b and a2 ⊆ b
    (match a.asUnion with
     | some (a1, a2) => rec (d + 1) a1 b && rec (d + 1) a2 b
     | none => false) ||
    -- a1 ∩ a2 ⊆ b if a1 ⊆ b or a2 ⊆ b
    (match a.asInter with
     | some (a1, a2) => rec (d + 1) a1 b || rec (d + 1) a2 b
     | none => false) ||
    -- a ⊆ b1 ∩ b2 if a ⊆ b1 and a ⊆ b2
    (match b.asInter with
     | some (b1, b2) => rec (d + 1) a b1 && rec (d + 1) a b2
     | none => false) ||
    -- R{la,ua} ⊆ R'{lb,ub} if R ⊆ R', lb ≤ la, ua ≤ ub
    (match a.asLoop, b.asLoop with
     | some (a1, la, ua), some (b1, lb, ub) =>
       decide (lb ≤ la) && decide (ua ≤ ub) && rec (d + 1) a1 b1
     | _, _ => false) ||
    -- R ⊆ Σ*·R' if R ⊆ R'; P·R' ⊆ Σ*·R'; R ⊆ R'·Σ* if R ⊆ R'
    (match b.asConcat with
     | some (b1, b2) =>
       (b1.isFullSeq && rec d a b2) || (b1.isFullSeq && endsWith a b2) ||
         (b2.isFullSeq && rec d a b1)
     | none => false) ||
    -- star absorption: R·R* ⊆ R*, R*·R ⊆ R*
    (match a.asConcat, b.asStarZ with
     | some (a1, a2), some b1 =>
       (rec (d + 1) a1 b1 && rec (d + 1) a2 b) || (rec (d + 1) a2 b1 && rec (d + 1) a1 b)
     | _, _ => false) ||
    -- concat monotonicity, the tail call `a = a2; b = b2; continue`
    (match a.asConcat, b.asConcat with
     | some (a1, a2), some (b1, b2) => rec (d + 1) a1 b1 && rec d a2 b2
     | _, _ => false) ||
    -- complement: ~a ⊆ ~b if b ⊆ a
    (match a.asCompl, b.asCompl with
     | some a1, some b1 => rec (d + 1) b1 a1
     | _, _ => false)))

/-- `is_subset_rec`, with fuel. -/
def isSubsetAux [DecidableEq α] : Nat → Nat → RE α → RE α → Bool
  | 0, _, _, _ => false
  | n + 1, d, a, b => subsetStep (isSubsetAux n) d a b

/-- `seq_subset::is_subset`. -/
def isSubset [DecidableEq α] (a b : RE α) : Bool :=
  isSubsetAux (a.size + b.size) 0 a b

/-- `Σ⁺ ⊆ R*` whenever `Σ ⊆ R`. -/
theorem starL_of_singletons {P : List σ → Prop} (h : ∀ c, P [c]) : ∀ w, starL P w
  | [] => .nil
  | c :: w => by
    simpa using starL.step (w1 := [c]) (by simp) (h c) (starL_of_singletons h w)

theorem subsetStep_sound [DecidableEq α] {rec : Nat → RE α → RE α → Bool}
    (hrec : ∀ d a b, rec d a b = true → ∀ w : List σ, L a w → L b w)
    {d : Nat} {a b : RE α} (h : subsetStep rec d a b = true) (w : List σ) (ha : L a w) :
    L b w := by
  unfold subsetStep at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | h | h | ⟨h1, h2⟩ |
    ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h⟩
  · exact ha
  · rw [RE.isEmpty_true_iff] at h
    subst h
    exact ha.elim
  · rw [RE.isFullSeq_true_iff] at h
    subst h
    exact L_fullSeq w
  · rw [RE.isEpsilon_true_iff] at h1
    subst h1
    obtain rfl : w = [] := ha
    exact (null_correct b).mp h2
  -- a ⊆ .+
  · rw [Bool.not_eq_true'] at h2
    refine (RE.isDotPlus_lang h1 w).mpr ?_
    rintro rfl
    rw [(null_correct a).mpr ha] at h2
    cases h2
  -- e ⊆ a*
  · rw [RE.isEpsilon_true_iff] at h1
    subst h1
    obtain rfl : w = [] := ha
    obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h2
    rw [RE.asStarZ_eq_some hb1]
    exact starL.nil
  -- a ⊆ b1*
  · rcases hb : b.asStarZ with _ | b1 <;> simp only [hb, Bool.false_eq_true] at h
    rw [RE.asStarZ_eq_some hb]
    exact starL_single (hrec _ _ _ h w ha)
  -- R1* ⊆ R2*
  · rcases ha1 : a.asStarZ with _ | a1 <;> rcases hb1 : b.asStarZ with _ | b1 <;>
      simp only [ha1, hb1, Bool.false_eq_true] at h
    rw [RE.asStarZ_eq_some ha1] at ha
    rw [RE.asStarZ_eq_some hb1]
    exact starL_mono (fun v hv => hrec _ _ _ h v hv) ha
  -- R ⊆ R+
  · rcases hb : b.asPlus with _ | b1 <;> simp only [hb, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl⟩ := RE.asPlus_eq_some hb
    obtain ⟨c, rfl, -⟩ := hrec _ _ _ h w ha
    exact (L_dotPlus _).mpr (List.cons_ne_nil c [])
  -- R+ ⊆ R*
  · rcases ha1 : a.asPlus with _ | a1 <;> rcases hb1 : b.asStarZ with _ | b1 <;>
      simp only [ha1, hb1, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl⟩ := RE.asPlus_eq_some ha1
    rw [RE.asStarZ_eq_some hb1]
    exact starL_of_singletons (fun c => hrec _ _ _ h [c] ⟨c, rfl, EBA.models_top c⟩) w
  -- a ⊆ b1 ∪ b2
  · rcases hb : b.asUnion with _ | ⟨b1, b2⟩ <;>
      simp only [hb, Bool.or_eq_true, Bool.false_eq_true] at h
    rw [RE.asUnion_eq_some_iff.mp hb]
    rcases h with h | h
    · exact Or.inl (hrec _ _ _ h w ha)
    · exact Or.inr (hrec _ _ _ h w ha)
  -- a1 ∪ a2 ⊆ b
  · rcases ha1 : a.asUnion with _ | ⟨a1, a2⟩ <;>
      simp only [ha1, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [RE.asUnion_eq_some_iff.mp ha1] at ha
    rcases ha with ha | ha
    · exact hrec _ _ _ h.1 w ha
    · exact hrec _ _ _ h.2 w ha
  -- a1 ∩ a2 ⊆ b
  · rcases ha1 : a.asInter with _ | ⟨a1, a2⟩ <;>
      simp only [ha1, Bool.or_eq_true, Bool.false_eq_true] at h
    rw [RE.asInter_eq_some_iff.mp ha1] at ha
    rcases h with h | h
    · exact hrec _ _ _ h w ha.1
    · exact hrec _ _ _ h w ha.2
  -- a ⊆ b1 ∩ b2
  · rcases hb : b.asInter with _ | ⟨b1, b2⟩ <;>
      simp only [hb, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [RE.asInter_eq_some_iff.mp hb]
    exact ⟨hrec _ _ _ h.1 w ha, hrec _ _ _ h.2 w ha⟩
  -- R{la,ua} ⊆ R'{lb,ub}
  · rcases ha1 : a.asLoop with _ | ⟨a1, la, ua⟩ <;>
      rcases hb1 : b.asLoop with _ | ⟨b1, lb, ub⟩ <;>
      simp only [ha1, hb1, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    rw [RE.asLoop_eq_some ha1] at ha
    rw [RE.asLoop_eq_some hb1]
    obtain ⟨⟨hl, hu⟩, h⟩ := h
    exact loopL_subset (fun v hv => hrec _ _ _ h v hv) hl hu ha
  -- R ⊆ Σ*·R', P·R' ⊆ Σ*·R', R ⊆ R'·Σ*
  · rcases hb : b.asConcat with _ | ⟨b1, b2⟩ <;>
      simp only [hb, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, or_assoc] at h
    rw [RE.asConcat_eq_some hb]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [RE.isFullSeq_true_iff] at h1 <;>
      subst h1
    · exact ⟨[], w, rfl, L_fullSeq [], hrec _ _ _ h2 w ha⟩
    · exact endsWith_sound h2 w ha
    · exact ⟨w, [], by simp, hrec _ _ _ h2 w ha, L_fullSeq []⟩
  -- R·R* ⊆ R*, R*·R ⊆ R*
  · rcases ha1 : a.asConcat with _ | ⟨a1, a2⟩ <;> rcases hb1 : b.asStarZ with _ | b1 <;>
      simp only [ha1, hb1, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [RE.asConcat_eq_some ha1] at ha
    obtain ⟨w1, w2, rfl, h1, h2⟩ := ha
    obtain rfl := RE.asStarZ_eq_some hb1
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact starL_append (starL_single (hrec _ _ _ h3 w1 h1)) (hrec _ _ _ h4 w2 h2)
    · exact starL_append (hrec _ _ _ h4 w1 h1) (starL_single (hrec _ _ _ h3 w2 h2))
  -- concat monotonicity
  · rcases ha1 : a.asConcat with _ | ⟨a1, a2⟩ <;> rcases hb1 : b.asConcat with _ | ⟨b1, b2⟩ <;>
      simp only [ha1, hb1, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [RE.asConcat_eq_some ha1] at ha
    rw [RE.asConcat_eq_some hb1]
    obtain ⟨w1, w2, rfl, h1, h2⟩ := ha
    exact ⟨w1, w2, rfl, hrec _ _ _ h.1 w1 h1, hrec _ _ _ h.2 w2 h2⟩
  -- ~a ⊆ ~b if b ⊆ a
  · rcases ha1 : a.asCompl with _ | a1 <;> rcases hb1 : b.asCompl with _ | b1 <;>
      simp only [ha1, hb1, Bool.false_eq_true] at h
    rw [RE.asCompl_eq_some_iff.mp ha1] at ha
    rw [RE.asCompl_eq_some_iff.mp hb1]
    exact fun hb1w => ha (hrec _ _ _ h w hb1w)

theorem isSubsetAux_sound [DecidableEq α] :
    ∀ (n d : Nat) (a b : RE α), isSubsetAux n d a b = true → ∀ w : List σ, L a w → L b w
  | 0, _, _, _, h => by simp [isSubsetAux] at h
  | n + 1, _, _, _, h => subsetStep_sound (isSubsetAux_sound n) (by rw [isSubsetAux] at h; exact h)

/-- `is_subset(a, b)` implies `L a ⊆ L b`. -/
theorem isSubset_sound [DecidableEq α] {a b : RE α} (h : isSubset a b = true) (w : List σ)
    (ha : L a w) : L b w :=
  isSubsetAux_sound _ _ a b h w ha

end Z3SeqProofs
