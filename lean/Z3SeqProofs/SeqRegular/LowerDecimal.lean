import Z3SeqProofs.SeqRegular.Decimal

/-
`regular_compiler::lower_decimal`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) is the step of
`regular_compiler::normalize` in its decimal mode
(`normalization_kind::decimal`). On a comparison `x ⋈ y` of integers it
calls `regular_compiler::decimal_comparison` on `x - y ⋈ 0`. When the sum
`x - y` has one term, `c·t + k`, the comparison is `t ⋈' b` for the bound
`b = -k / c`, rounded for `⋈'`, where `⋈'` is `⋈`, reversed when `c` is
negative (the `reverse_comparison` call and the computation of `bound` in
`decimal_comparison`). For `t = str.to_int s` this is the membership of `s`
in `decimal_language(⋈', b)` (the `is_stoi` branch, `Decimal.lean`), and for
`t = ite(cnd, y, n)` it goes on into the two branches (the `ite` case, with
the lambda `branch`). This file proves that the formula that `lower_decimal`
builds has the value of the comparison (`lowerDecimal_sound`).

* `CmpKind.round` and `CmpKind.bound?` are the division and the rounding.
  `bound_spec` says that `c·v + k ⋈ 0` holds exactly when `v ⋈' b` does.
* `DOps.comparison` is `regular_compiler::comparison`, and `DOps.memb` is
  `regular_compiler::membership`, as `Ops.memb` is in `Translate.lean`.
* `DOps.decimalCall` is one call of `decimal_comparison`, with `rec` for its
  recursive calls, and `DOps.decimalComparison` is the recursion. An answer
  is `none` for a throw, `some none` for `nullptr`, and else the formula with
  the flags `changed` and `magnitude` that the call sets. The C++ sets the
  flags through references; the model returns them and joins them with `||`
  over the two branches. This is the same, since a call that returns
  `nullptr` sets no flag.
* `NOps.CmpSound` says that the answers of such a recursion are right: the
  formula for `l ⋈ 0` has the value of `l ⋈ 0`. Its argument `res` picks
  the formula of an answer, `Prod.fst` here, so that recursions whose
  answers have no flags can use it as well. One call keeps it so
  (`decimalCall_sound`), and so the recursion is right
  (`decimalComparison_sound`).
* `DOps.lowerDecimal` is `lower_decimal`: the new formula and, when
  `changed` is set, `some magnitude` for the record
  `{e, result, magnitude}` that it pushes to `decimal_rewrites`.
  `DOps.decimalStep` is the step of `normalize`, which pushes the record. It
  is a right step (`decimalStep_sound`), so that `CacheSound.insert` keeps
  the cache `regular_compiler::decimal_normalized` right. `RewritesSound`
  says that each record in `regular_compiler::decimal_rewrites` (a
  `regular_compiler::decimal_rewrite`) replaces a comparison by a formula
  with its value, and `RewritesSound.push` and `RewritesSound.decimalStep`
  that `lower_decimal` and the step keep it so (`DOps.lowerDecimal_bool`).
  `regular_compiler::retain_shared_conversions` (`Retain.lean`) later puts
  back the comparisons that some of these records replace.
* `CmpKind.magnitude` is the flag of one `str.to_int` (the update of
  `magnitude` in the `is_stoi` branch of `decimal_comparison`). When it is
  not set, the comparison only asks whether `str.to_int s` is `-1`, that is,
  whether `s` is a number, as the comment above `decimal_comparison` says
  (`holds_of_magnitude`, `Digits.holds_toInt_of_magnitude`).

What the model leaves out:

* `tick` and `keep`, as in `Decimal.lean`.
* `regular_compiler::affine` is an oracle `aff` whose answers are right
  (`AffSound`), as in `Normalize.lean`, where `affineGo_sound` and
  `AffSound.insert` show that `affine` and its memo give such answers.
* The memo `regular_compiler::decimal_languages`, since with a right memo
  `decimal_language` answers as `decimalLanguage` does
  (`decimalLanguageMemo_eq`).
* The bound is a rational in the C++. The coefficients and the constant of
  the sums are integers (`AffineForm`), and the model divides integers:
  `p / d` on `Int` rounds down for `d > 0` (`floor`), and `p / d + 1` rounds
  up when `d` does not divide `p` (`ceil`).
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Bounds -/

namespace CmpKind

/-- The bound `p / d` for a divisor `d > 0` (the computation of `bound` in
`regular_compiler::decimal_comparison`): `p / d` when it is an integer, and
else rounded down for `≤` and `>`, up for `<` and `≥`, and `none` (`nullptr`)
for `=` and `≠`. For `d > 0`, `p / d` on `Int` rounds down. -/
def round (op : CmpKind) (p d : Int) : Option Int :=
  if p % d = 0 then some (p / d)
  else
    match op with
    | .le | .gt => some (p / d)
    | .lt | .ge => some (p / d + 1)
    | .eq | .ne => none

/-- `bound = -l.constant / coefficient` in
`regular_compiler::decimal_comparison` for the sum `c·t + k`, rounded for
`op` (the `switch` on `op` that follows it). -/
def bound? (op : CmpKind) (c k : Int) : Option Int :=
  if c < 0 then op.round k (-c) else op.round (-k) c

/-- The rounding is right: `v·d ⋈ p` holds exactly when `v ⋈ b` does. -/
theorem round_spec {op : CmpKind} {p d b : Int} (hd : 0 < d) (h : op.round p d = some b)
    (v : Int) : op.holds (v * d) p ↔ op.holds v b := by
  have h1 : v ≤ p / d ↔ v * d ≤ p := Int.le_ediv_iff_mul_le hd
  have h2 : p / d < v ↔ p < v * d := Int.ediv_lt_iff_lt_mul hd
  unfold round at h
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    have h3 : v < p / d ↔ v * d < p := Int.lt_ediv_iff_mul_lt hd (Int.dvd_of_emod_eq_zero hp)
    cases op <;> simp only [holds] <;> omega
  · rename_i hp
    have hne : v * d ≠ p := fun he => hp (by rw [← he]; exact Int.mul_emod_left v d)
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [holds] <;> omega

/-- The `reverse_comparison` call and the bound of
`regular_compiler::decimal_comparison`: `c·v + k ⋈ 0` holds exactly when
`v ⋈' b` does, for the comparison `⋈'` after the coefficient `c` and the
bound `b`. -/
theorem bound_spec {op : CmpKind} {c k b : Int} (hc : c ≠ 0)
    (h : (op.orient c).bound? c k = some b) (v : Int) :
    op.holds (c * v + k) 0 ↔ (op.orient c).holds v b := by
  rcases (show c < 0 ∨ 0 < c by omega) with hneg | hpos
  · have ho : op.orient c = op.reverse := ite_eq_left hneg
    rw [ho] at h ⊢
    rw [bound?, ite_eq_left hneg] at h
    rw [← round_spec (by omega) h v, Int.mul_neg, Int.mul_comm v c]
    generalize c * v = x
    cases op <;> simp only [holds, reverse] <;> omega
  · have hnn : ¬ c < 0 := by omega
    have ho : op.orient c = op := ite_eq_right hnn
    rw [ho] at h ⊢
    rw [bound?, ite_eq_right hnn] at h
    rw [← round_spec hpos h v, Int.mul_comm v c]
    generalize c * v = x
    cases op <;> simp only [holds] <;> omega

/-- The flag of `str.to_int s ⋈ b` (the update of `magnitude` in the `is_stoi`
branch of `regular_compiler::decimal_comparison`):
`bound >= 0 && !(bound.is_zero() && (op == ge || op == lt))`. -/
def magnitude (op : CmpKind) (b : Int) : Bool :=
  decide (0 ≤ b ∧ ¬ (b = 0 ∧ (op = .ge ∨ op = .lt)))

/-- Without `magnitude`, `x ⋈ b` for `x ≥ -1` only asks whether `x` is
`-1`. -/
theorem holds_of_magnitude {op : CmpKind} {b : Int} (hm : magnitude op b = false) {x y : Int}
    (hx : -1 ≤ x) (hy : -1 ≤ y) (hxy : 0 ≤ x ↔ 0 ≤ y) : op.holds x b ↔ op.holds y b := by
  cases op <;> simp [magnitude] at hm <;> simp only [holds] <;> omega

end CmpKind

namespace Digits

variable {σ : Type} {Dg : Digits σ}

/-- Without `magnitude`, `str.to_int w ⋈ b` only asks whether `w` is a
number (the comment above `regular_compiler::decimal_comparison`): two words
that both are numbers, or both are not, agree on it. -/
theorem holds_toInt_of_magnitude {op : CmpKind} {b : Int} (hm : op.magnitude b = false)
    {w w' : List σ} (h : 0 ≤ Dg.toInt w ↔ 0 ≤ Dg.toInt w') :
    op.holds (Dg.toInt w) b ↔ op.holds (Dg.toInt w') b :=
  CmpKind.holds_of_magnitude hm (neg_one_le_toInt w) (neg_one_le_toInt w') h

end Digits

/-! ## `decimal_comparison` and `lower_decimal` -/

namespace NOps

variable {E R σ Ω : Type} (O : NOps E R σ)

/-- The answers of a recursion `rec` on the comparisons `l ⋈ 0` are right:
the formula `res a` of an answer `a` has the value of `l ⋈ 0` when the terms
of `l` are integers. -/
def CmpSound {α : Type} (val : E → Val σ Ω) (res : α → E)
    (rec : CmpKind → AffineForm E → Option (Option α)) : Prop :=
  ∀ {op l a}, rec op l = some (some a) → (∀ p ∈ l.terms, O.isInt p.1 = true) →
    val (res a) = .prop (op.holds (l.value fun x => (val x).num) 0)

end NOps

namespace AffineForm

variable {E : Type}

/-- `value.constant -= bound` (in the lambda `branch` of
`regular_compiler::decimal_comparison`). -/
theorem value_shift (l : AffineForm E) (b : Int) (v : E → Int) :
    (⟨l.terms, l.const - b⟩ : AffineForm E).value v = l.value v - b := by
  simp only [value]
  omega

/-- The value of a sum whose only term is `c·t`. -/
theorem value_monomial {l : AffineForm E} {t : E} {c : Int} (h : l.terms = [(t, c)])
    (v : E → Int) : l.value v = c * v t + l.const := by
  simp [value, h, termValue]

end AffineForm

namespace DOps

section Lowering

variable {E R σ : Type} (D : DOps E R σ) (O : NOps E R σ) (A : ReAlg R σ) (Dg : Digits σ)

/-- `comparison(op, term, bound)` (`regular_compiler::comparison`):
`term ⋈ bound`, where `≠` is the negation of `=`. -/
def comparison (op : CmpKind) (e : E) (b : Int) : E :=
  if op = .ne then O.neg (D.mkRel .eq e (O.mkNum b)) else D.mkRel op e (O.mkNum b)

/-- `membership(source, language)` (`regular_compiler::membership`), with
`none` for a throw. -/
def memb (s : E) (r : R) : Option E :=
  if A.isEmpty r then some (D.boolVal false)
  else if A.isFullSeq r then some (D.boolVal true)
  else
    match O.lit? s with
    | some u => (D.accepts? r u).map D.boolVal
    | none => some (O.mkInRe s r)

/-- The lambda `branch` of `regular_compiler::decimal_comparison` on the
branch `x` of an `ite`: the recursive call `rec` on `affine(x)` minus `b`,
and `comparison` when it gives `nullptr`. -/
def decimalBranch (aff : E → Option (AffineForm E))
    (rec : CmpKind → AffineForm E → Option (Option (E × Bool × Bool))) (op : CmpKind) (b : Int)
    (x : E) : Option (E × Bool × Bool) :=
  match aff x with
  | none => none
  | some lx =>
    match rec op ⟨lx.terms, lx.const - b⟩ with
    | none => none
    | some (some res) => some res
    | some none => some (D.comparison O op x b, false, false)

/-- One call of `regular_compiler::decimal_comparison` on `l ⋈ 0`, with `rec`
for its recursive calls: `none` for a throw, `some none` for `nullptr`, and
else the formula with the flags `changed` and `magnitude` that the call
sets. -/
def decimalCall (aff : E → Option (AffineForm E))
    (rec : CmpKind → AffineForm E → Option (Option (E × Bool × Bool))) (op : CmpKind)
    (l : AffineForm E) : Option (Option (E × Bool × Bool)) :=
  match l.terms with
  | [(t, c)] =>
    if c = 0 ∨ O.isInt t = false then some none
    else
      match (op.orient c).bound? c l.const with
      | none => some none
      | some b =>
        match D.stoi? t with
        | some s =>
          (D.decimalLanguage A Dg (op.orient c) b).bind fun r =>
            (D.memb O A s r).map fun x => some (x, true, (op.orient c).magnitude b)
        | none =>
          match O.view t with
          | .ite cnd y n =>
            match D.decimalBranch O aff rec (op.orient c) b y,
                D.decimalBranch O aff rec (op.orient c) b n with
            | some (ry, cy, my), some (rn, cn, mn) =>
              some (some (O.bool false [O.bool true [cnd, ry], O.bool true [O.neg cnd, rn]],
                cy || cn, my || mn))
            | _, _ => none
          | _ => some none
  | _ => some none

/-- `decimal_comparison`, with the depth counted down in `fuel`, which is
`257 - depth` (the depth check of `regular_compiler::decimal_comparison`). -/
def decimalComparison (aff : E → Option (AffineForm E)) :
    Nat → CmpKind → AffineForm E → Option (Option (E × Bool × Bool))
  | 0, _, _ => none
  | fuel + 1, op, l => D.decimalCall O A Dg aff (decimalComparison aff fuel) op l

/-- `lower_decimal(e)` (`regular_compiler::lower_decimal`), with `none` for a
throw: the new formula, and `some m` when it pushes the record
`{e, result, m}` to `decimal_rewrites`. -/
def lowerDecimal [DecidableEq E] (aff : E → Option (AffineForm E)) (e : E) :
    Option (E × Option Bool) :=
  match D.cmp? e with
  | none => some (e, none)
  | some (op, x, y) =>
    match aff x, aff y with
    | some lx, some ly =>
      match D.decimalComparison O A Dg aff 257 op (lx.add ly (-1)) with
      | none => none
      | some (some (r, true, mg)) => some (r, some mg)
      | some _ => some (e, none)
    | _, _ => none

/-- `cache[cur] = lower_decimal(rebuilt)`: the step of
`regular_compiler::normalize` in its decimal mode, with the records `rws` of
`decimal_rewrites`, to which `lower_decimal` pushes the record
`{rebuilt, result, magnitude}` when it changes `rebuilt`. -/
def decimalStep [DecidableEq E] (aff : E → Option (AffineForm E)) (t : E) (xs : List E)
    (rws : List (E × E × Bool)) : Option (E × List (E × E × Bool)) :=
  (D.lowerDecimal O A Dg aff (O.rebuild t xs)).map fun p =>
    (p.1, match p.2 with
      | some m => rws ++ [(O.rebuild t xs, p.1, m)]
      | none => rws)

end Lowering

section Proofs

variable {E R σ Ω : Type} [DecidableEq σ] {D : DOps E R σ} {O : NOps E R σ} {A : ReAlg R σ}
  {Dg : Digits σ} {val : E → Val σ Ω}

/-- `comparison(op, e, b)` has the value of `e ⋈ b`. -/
theorem comparison_val (hO : O.Sound A val) (hD : D.Sound O A Dg val) {e : E}
    (he : O.isInt e = true) (op : CmpKind) (b : Int) :
    val (D.comparison O op e b) = .prop (op.holds (val e).num b) := by
  obtain ⟨hn, hv⟩ := hO.mkNum_val b
  unfold comparison
  split
  · rename_i hop
    subst hop
    rw [hO.neg_val, hD.mkRel_val (op := .eq) (by decide) he hn, hv]
    rfl
  · rename_i hop
    rw [hD.mkRel_val hop he hn, hv]
    rfl

/-- `membership(s, r)` has the value of `s ∈ r`. -/
theorem memb_val (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val) {s : E} {r : R}
    {x : E} (hs : O.isStr s = true) (h : D.memb O A s r = some x) :
    val x = .prop (A.L r (val s).word) := by
  unfold memb at h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    rw [hD.boolVal_val]
    exact congrArg Val.prop (propext (iff_of_false (by simp) (hA.L_isEmpty he _)))
  · split at h
    · rename_i hf
      obtain rfl := Option.some.inj h
      rw [hD.boolVal_val]
      exact congrArg Val.prop (propext (iff_of_true rfl (hA.L_isFullSeq hf _)))
    · split at h
      · rename_i u hu
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hD.boolVal_val, (hO.lit_val hu).2]
        exact congrArg Val.prop (propext (hD.accepts_sound hb))
      · obtain rfl := Option.some.inj h
        exact hO.mkInRe_val r hs

/-- `branch(x)` has the value of `x ⋈ b`. -/
theorem decimalBranch_sound (hO : O.Sound A val) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rec : CmpKind → AffineForm E → Option (Option (E × Bool × Bool))}
    (hrec : O.CmpSound val Prod.fst rec) {op : CmpKind} {b : Int} {x : E}
    {res : E × Bool × Bool} (hx : O.isInt x = true)
    (h : D.decimalBranch O aff rec op b x = some res) :
    val res.1 = .prop (op.holds (val x).num b) := by
  unfold decimalBranch at h
  split at h
  · cases h
  · rename_i lx hlx
    obtain ⟨hk, hv⟩ := haff hlx hx
    split at h
    · cases h
    · rename_i res' hres
      obtain rfl := Option.some.inj h
      rw [hrec hres hk, AffineForm.value_shift lx b, ← hv]
      exact congrArg Val.prop (propext (CmpKind.holds_sub op _ _))
    · obtain rfl := Option.some.inj h
      exact comparison_val hO hD hx op b

/-- One call of `decimal_comparison` over right recursive calls is right. -/
theorem decimalCall_sound (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {rec : CmpKind → AffineForm E → Option (Option (E × Bool × Bool))}
    (hrec : O.CmpSound val Prod.fst rec) :
    O.CmpSound val Prod.fst (D.decimalCall O A Dg aff rec) := by
  intro op l a h hl
  unfold decimalCall at h
  split at h
  · rename_i t c hterms
    rw [AffineForm.value_monomial hterms]
    split at h
    · cases h
    · rename_i hct
      have hc : c ≠ 0 := fun h0 => hct (.inl h0)
      have ht : O.isInt t = true := by
        cases hti : O.isInt t
        · exact absurd (.inr hti) hct
        · rfl
      split at h
      · cases h
      · rename_i b hb
        rw [show op.holds (c * (val t).num + l.const) 0 = (op.orient c).holds (val t).num b from
          propext (CmpKind.bound_spec hc hb _)]
        split at h
        · rename_i s hs
          obtain ⟨hss, hst⟩ := hD.stoi_val hs
          obtain ⟨lang, hlang, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
          cases hxe
          dsimp only
          rw [memb_val hO hA hD hss hx, hst]
          exact congrArg Val.prop (propext (L_decimalLanguage hA hD.range_L hlang _))
        · split at h
          · rename_i cnd y n hv
            obtain ⟨-, hcy, hcn⟩ := hO.ite_val hv
            obtain ⟨hyi, hni⟩ := hO.ite_sort hv
            rw [ht] at hyi hni
            split at h
            · rename_i ry cy my rn cn mn hby hbn
              cases h
              have hy := decimalBranch_sound hO hD haff hrec hyi hby
              have hn := decimalBranch_sound hO hD haff hrec hni hbn
              have hprop : ∀ p : Prop, (Val.prop p : Val σ Ω).holds = p := fun _ => rfl
              dsimp only at hy hn ⊢
              rw [hO.bool_or]
              refine congrArg Val.prop (propext ?_)
              simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
                exists_eq_left, hO.bool_and, hO.neg_val, hy, hn, hprop, forall_eq_or_imp,
                forall_eq]
              by_cases hp : (val cnd).holds
              · rw [hcy hp]
                simp [hp]
              · rw [hcn hp]
                simp [hp]
            · cases h
          · cases h
  · cases h

/-- `decimal_comparison` is right at each depth. -/
theorem decimalComparison_sound (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) :
    ∀ fuel, O.CmpSound val Prod.fst (D.decimalComparison O A Dg aff fuel)
  | 0 => fun h _ => by simp [decimalComparison] at h
  | fuel + 1 => decimalCall_sound hO hA hD haff (decimalComparison_sound hO hA hD haff fuel)

/-- `lower_decimal(e)` has the value of `e`. -/
theorem lowerDecimal_sound [DecidableEq E] (hO : O.Sound A val) (hA : A.Sound)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    {e r : E} {m : Option Bool} (h : D.lowerDecimal O A Dg aff e = some (r, m)) :
    val r = val e := by
  unfold lowerDecimal at h
  split at h
  · cases h
    rfl
  · rename_i op x y hcmp
    obtain ⟨hx, hy, he⟩ := hD.cmp_val hcmp
    split at h
    · rename_i lx ly hlx hly
      obtain ⟨hkx, hvx⟩ := haff hlx hx
      obtain ⟨hky, hvy⟩ := haff hly hy
      split at h
      · cases h
      · rename_i r' mg hdc
        cases h
        have hr := decimalComparison_sound hO hA hD haff 257 hdc
          (AffineForm.add_keys (P := fun x => O.isInt x = true) _ hkx hky)
        dsimp only at hr
        rw [hr, AffineForm.value_add, ← hvx, ← hvy, he,
          show (val x).num + -1 * (val y).num = (val x).num - (val y).num by omega]
        exact congrArg Val.prop (propext (CmpKind.holds_sub op _ _))
      · cases h
        rfl
    · cases h

/-- `cache[cur] = lower_decimal(rebuilt)` (in `regular_compiler::normalize`) is
a right step of `normalize`, from any records. -/
theorem decimalStep_sound [DecidableEq E] (hO : O.Sound A val) (hA : A.Sound)
    (hD : D.Sound O A Dg val) {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff)
    (rws : List (E × E × Bool)) :
    O.StepSound val fun t xs => (D.decimalStep O A Dg aff t xs rws).map Prod.fst := by
  intro t ts xs r ht hxs h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨r', g⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact (lowerDecimal_sound hO hA hD haff hl).trans (hO.rebuild_val ht hxs)

omit [DecidableEq σ] in
/-- A formula that `lower_decimal` changes is a comparison (the
`regular_compiler::comparison_operator` test that starts `lower_decimal`),
and so has the value of its truth. -/
theorem lowerDecimal_bool [DecidableEq E] (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} {e r : E} {m : Bool}
    (h : D.lowerDecimal O A Dg aff e = some (r, some m)) : val e = .prop (val e).holds := by
  unfold lowerDecimal at h
  split at h
  · cases h
  · rename_i op x y hcmp
    rw [(hD.cmp_val hcmp).2.2]
    rfl

end Proofs

end DOps

/-- The records `{original, replacement, magnitude}` of
`regular_compiler::decimal_rewrites` (`regular_compiler::decimal_rewrite`), as
triples `(o, r, m)`, are right: the formula `o` that each record replaces is
a comparison, which has the value of its truth, and the new formula `r` has
the value of `o`. -/
def RewritesSound {E σ Ω : Type} (val : E → Val σ Ω) (rws : List (E × E × Bool)) : Prop :=
  ∀ {o r m}, (o, r, m) ∈ rws → val o = .prop (val o).holds ∧ val r = val o

namespace RewritesSound

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {D : DOps E R σ} {O : NOps E R σ}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}

omit [DecidableEq E] [DecidableEq σ] in
/-- No records are right records. -/
theorem nil : RewritesSound val ([] : List (E × E × Bool)) := by
  intro _ _ _ h
  cases h

/-- `decimal_rewrites.push_back({e, result, magnitude})` (in
`regular_compiler::lower_decimal`) keeps the records right. -/
theorem push (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {rws : List (E × E × Bool)}
    (hrws : RewritesSound val rws) {e r : E} {m : Bool}
    (h : D.lowerDecimal O A Dg aff e = some (r, some m)) :
    RewritesSound val (rws ++ [(e, r, m)]) := by
  intro o r' m' hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hrws hmem
  · rw [List.mem_singleton] at hmem
    cases hmem
    exact ⟨DOps.lowerDecimal_bool hD h, DOps.lowerDecimal_sound hO hA hD haff h⟩

/-- The step of the decimal mode keeps the records right. -/
theorem decimalStep (hO : O.Sound A val) (hA : A.Sound) (hD : D.Sound O A Dg val)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {t : E} {xs : List E}
    {rws : List (E × E × Bool)} {p : E × List (E × E × Bool)}
    (h : D.decimalStep O A Dg aff t xs rws = some p) (hrws : RewritesSound val rws) :
    RewritesSound val p.2 := by
  obtain ⟨⟨r, g⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  cases g with
  | none => exact hrws
  | some m => exact push hO hA hD haff hrws hl

end RewritesSound

end Z3SeqProofs.SeqRegular.Compiler
