import Z3SeqProofs.SeqRewriter

/-!
# The length abstraction `len_abs`

`len_abs` (`src/util/len_abs.{h,cpp}`) over-approximates the set of lengths of
the words of a regex by a value `(lo, hi, period, residues)` that stands for

    { n : lo ≤ n, (hi = UINT_MAX ∨ n ≤ hi), (n mod period) ∈ residues }

(`Mem`). An upper bound of `UINT_MAX` means "unbounded": the bounds saturate at
`UINT_MAX` (`add_truncate`, `mul_truncate`). The residues are a 64-bit mask, so
the period is at most `max_period = 64`. `seq_util::rex::info` computes one
value per regex by structural recursion (`LengthAbs.lean`), and the mem facet
and the rewriter use it to refute memberships whose lengths cannot match.

Every operation is modelled and shown sound: its result contains the lengths it
should.

* `isEmpty`: an empty value has no members (`not_mem_of_isEmpty`).
* `residuesMod q`: the residues modulo `q` of the members
  (`residuesMod_sound`). It is sound for every modulus `1 ≤ q ≤ 64`, so the
  combinators are sound whichever modulus they pick; the choice only costs
  precision (`concatAt`, `uniteAt`, `meetAt`).
* `gcdA` (`gcd()`): divides every member (`gcdA_dvd`) and fits in `unsigned`
  (`gcdA_le_uintMax`).
* `concat`, `unite`, `meet`: sums, union and intersection (`concat_sound`,
  `unite_sound_left`, `unite_sound_right`, `meet_sound`).
* `star`, `plus`, `opt`, `loop`: sums of members (`star_sound`,
  `plus_sound`, `opt_sound`, `opt_zero`, `loop_sound`).
* `residueReachable`: if a length `cst + g·k` has a residue in the mask, it
  answers `true` (`residueReachable_sound`).
* `WF` (`lo, hi ≤ UINT_MAX`, `1 ≤ period ≤ 64`) holds for the constants and is
  preserved by every operation (`wf_concat`, …).

Modelling choices:

* The fields are `Nat`s, and `WF` records the ranges of the C++ `unsigned`
  fields. Under `WF`, `Nat` subtraction agrees with the C++ wherever it is used:
  `hi - lo` only after `lo ≤ hi` is known, and `UINT_MAX - lo` with
  `lo ≤ UINT_MAX`. The residue masks stay below `2^64`, because every bit that
  is set is below the period; the proofs do not need this.
* The bit-set loops (`residues_mod`, the sumsets of `concat` and `loop`) are
  modelled by the set of bits they set (`orBits`), not by their iteration
  order. The lifting branch of `residues_mod` sets, for each residue `r`, the
  bits `r, r + p, …` below `q`; these are the `t < q` with `t mod p = r`.
* `gcd()` scans the lengths `lo ..= hs`, where `span = lo + 2·period`, and
  `hs = span` if `hi = UINT_MAX` and `hs = min(hi, span)` otherwise. The
  window, the counter and the gcd are 64-bit, so nothing wraps
  (`span ≤ UINT_MAX + 128`), and the cast of the result back to `unsigned`
  loses nothing (`gcdA_le_uintMax`). The early exit at `g == 1` is not
  modelled: once the gcd is `1` it stays `1`, also after the final
  `gcd(g, period)`. Before #12053 the window was clamped at `UINT_MAX` and
  scanned with an `unsigned` counter, which wrapped around, so the loop did not
  terminate on `len_abs(UINT_MAX - 1, UINT_MAX, 2, 1)`, the value of
  `(a²)^{2³¹-1}·(a²)*`.
* `residue_reachable` computes `d = gcd(g, period)` (or `period` if `g = 0`)
  but uses `d` only when `g ≠ 0`; the model inlines it there.
-/
namespace Z3SeqProofs.NSeq

/-- A `len_abs` value (the fields `m_lo`, `m_hi`, `m_period` and `m_residues`
of the class `len_abs`): bounds, period and residue mask. -/
structure LenAbs where
  lo : Nat
  hi : Nat
  period : Nat
  res : Nat
  deriving DecidableEq, Repr

namespace LenAbs

/-! ## Values -/

theorem uintMax_eq : uintMax = 4294967295 := rfl

/-- `n ∈ γ(a)`: `n` is one of the lengths that `a` admits. `hi = UINT_MAX` is
unbounded. -/
def Mem (a : LenAbs) (n : Nat) : Prop :=
  a.lo ≤ n ∧ (a.hi = uintMax ∨ n ≤ a.hi) ∧ a.res.testBit (n % a.period) = true

theorem mem_mk {lo hi p r n : Nat} :
    Mem ⟨lo, hi, p, r⟩ n ↔ lo ≤ n ∧ (hi = uintMax ∨ n ≤ hi) ∧ r.testBit (n % p) = true :=
  Iff.rfl

/-- The ranges of the C++ fields: `unsigned` bounds and a period in
`[1, max_period]`. -/
structure WF (a : LenAbs) : Prop where
  lo_le : a.lo ≤ uintMax
  hi_le : a.hi ≤ uintMax
  one_le : 1 ≤ a.period
  le_64 : a.period ≤ 64

theorem wf_mk {lo hi p r : Nat} :
    WF ⟨lo, hi, p, r⟩ ↔ lo ≤ uintMax ∧ hi ≤ uintMax ∧ 1 ≤ p ∧ p ≤ 64 :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- `len_abs(lo, hi)` (the two-argument constructor `len_abs::len_abs`): the
bounds alone (period `1`, residue mask `1`). `len_abs()` is
`bounds 0 UINT_MAX`, `empty()` is `bounds 1 0` and `exact(n)` is
`bounds n n`. -/
def bounds (lo hi : Nat) : LenAbs := ⟨lo, hi, 1, 1⟩

theorem mem_bounds {lo hi n : Nat} : (bounds lo hi).Mem n ↔ lo ≤ n ∧ (hi = uintMax ∨ n ≤ hi) := by
  simp [bounds, mem_mk, Nat.mod_one]

theorem wf_bounds {lo hi : Nat} (hlo : lo ≤ uintMax) (hhi : hi ≤ uintMax) : (bounds lo hi).WF :=
  wf_mk.mpr ⟨hlo, hhi, Nat.le_refl 1, by decide⟩

/-! ## Bits -/

/-- `1ull << k`. -/
def bit (k : Nat) : Nat := 1 <<< k

theorem testBit_bit (k i : Nat) : (bit k).testBit i = decide (k = i) := by
  rw [bit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- The bits of an or-fold (as `ProfileAbs.testBit_foldl`). -/
theorem testBit_foldl {β : Type} (f : Nat → β → Nat) (g : β → Nat → Bool)
    (hf : ∀ acc x i, (f acc x).testBit i = (acc.testBit i || g x i)) :
    ∀ (l : List β) (init i : Nat),
      (l.foldl f init).testBit i = (init.testBit i || l.any fun x => g x i)
  | [], init, i => by simp
  | x :: l, init, i => by
    rw [List.foldl_cons, testBit_foldl f g hf l, hf, List.any_cons, Bool.or_assoc]

/-- The mask with bit `pos x` for every `x ∈ l` with `P x`: a loop
`for x in l: if P x: res |= 1ull << pos x` of the C++. -/
def orBits {β : Type} (l : List β) (P : β → Bool) (pos : β → Nat) : Nat :=
  l.foldl (fun acc x => if P x then acc ||| bit (pos x) else acc) 0

theorem testBit_orBits {β : Type} (l : List β) (P : β → Bool) (pos : β → Nat) (i : Nat) :
    (orBits l P pos).testBit i = l.any fun x => P x && decide (pos x = i) := by
  rw [orBits, testBit_foldl _ (fun x i => P x && decide (pos x = i)), Nat.zero_testBit,
    Bool.false_or]
  intro acc x i
  by_cases h : P x
  · simp [h, Nat.testBit_or, testBit_bit]
  · simp [h]

theorem testBit_orBits_of_mem {β : Type} {l : List β} {P : β → Bool} {pos : β → Nat}
    {x : β} (hx : x ∈ l) (hP : P x = true) : (orBits l P pos).testBit (pos x) = true := by
  rw [testBit_orBits, List.any_eq_true]
  exact ⟨x, hx, by simp [hP]⟩

/-- `full_mask(q)` (static in `len_abs.cpp`): all residues modulo `q`. -/
def fullMask (q : Nat) : Nat := if 64 ≤ q then 2 ^ 64 - 1 else 2 ^ q - 1

theorem testBit_fullMask {q i : Nat} (hq : q ≤ 64) (hi : i < q) :
    (fullMask q).testBit i = true := by
  unfold fullMask
  split <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] <;> omega

/-! ## Periods -/

/-- `bounded_lcm` (static in `len_abs.cpp`): the lcm of two effective periods,
`0` if it exceeds `max_period`; a period `0` adapts to the other. -/
def boundedLcm (a b : Nat) : Nat :=
  if a = 0 then b
  else if b = 0 then a
  else if 64 < a / Nat.gcd a b * b then 0
  else a / Nat.gcd a b * b

/-- `common_period` (static in `len_abs.cpp`): the bounded lcm, else the gcd,
else `1`. -/
def commonPeriod (a b : Nat) : Nat :=
  if boundedLcm a b = 0 then (if Nat.gcd a b = 0 then 1 else Nat.gcd a b)
  else boundedLcm a b

/-- `len_abs::eff_period`: a single length adapts to any period. -/
def effPeriod (a : LenAbs) : Nat := if a.lo = a.hi then 0 else a.period

theorem gcd_le_64 {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 64) : Nat.gcd a b ≤ 64 := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · rwa [Nat.gcd_zero_left]
  · exact Nat.le_trans (Nat.gcd_le_left b h) ha

theorem boundedLcm_le {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 64) : boundedLcm a b ≤ 64 := by
  unfold boundedLcm
  split
  · exact hb
  · split
    · exact ha
    · split
      · exact Nat.zero_le _
      · exact Nat.le_of_not_lt ‹_›

theorem commonPeriod_le {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 64) : commonPeriod a b ≤ 64 := by
  have hl := boundedLcm_le ha hb
  have hg := gcd_le_64 ha hb
  unfold commonPeriod
  split
  · split <;> omega
  · exact hl

theorem effPeriod_le {a : LenAbs} (wf : a.WF) : a.effPeriod ≤ 64 := by
  have := wf.le_64
  unfold effPeriod
  split <;> omega

/-! ## Emptiness -/

/-- The lengths `lo ..= hi`. -/
def window (lo hi : Nat) : List Nat := List.range' lo (hi + 1 - lo)

theorem mem_window {lo hi n : Nat} : n ∈ window lo hi ↔ lo ≤ n ∧ n ≤ hi := by
  rw [window, List.mem_range'_1]
  omega

/-- `len_abs::is_empty`. -/
def isEmpty (a : LenAbs) : Bool :=
  if a.hi < a.lo ∨ a.res = 0 then true
  else if a.period ≤ 1 then false
  else if a.hi = uintMax ∨ a.period - 1 ≤ a.hi - a.lo then false
  else !(window a.lo a.hi).any fun n => a.res.testBit (n % a.period)

theorem not_mem_of_isEmpty {a : LenAbs} {n : Nat} (hlo : a.lo ≤ uintMax)
    (he : a.isEmpty = true) : ¬ a.Mem n := by
  rintro ⟨h1, h2, h3⟩
  unfold isEmpty at he
  split at he
  · rename_i h4
    rcases h4 with h4 | h4
    · omega
    · rw [h4, Nat.zero_testBit] at h3
      exact Bool.false_ne_true h3
  · split at he
    · exact Bool.false_ne_true he
    · split at he
      · exact Bool.false_ne_true he
      · rename_i h6
        have hany : ((window a.lo a.hi).any fun n => a.res.testBit (n % a.period)) = true :=
          List.any_eq_true.mpr ⟨n, mem_window.mpr ⟨h1, by omega⟩, h3⟩
        rw [hany] at he
        exact Bool.false_ne_true he

/-! ## Residues modulo `q` -/

/-- `residues_mod(q)` (`len_abs::residues_mod`): the residues modulo `q` of
the members. -/
def residuesMod (a : LenAbs) (q : Nat) : Nat :=
  if q = 0 ∨ a.isEmpty = true then 0
  else if 64 ≤ q then fullMask q
  else if a.hi ≠ uintMax ∧ a.hi - a.lo < 64 then
    orBits (window a.lo a.hi) (fun n => a.res.testBit (n % a.period)) (· % q)
  else if q ≤ a.period ∧ a.period % q = 0 then
    orBits (List.range a.period) a.res.testBit (· % q)
  else if a.period < q ∧ q % a.period = 0 then
    orBits (List.range q) (fun t => a.res.testBit (t % a.period)) id
  else fullMask q

theorem residuesMod_sound {a : LenAbs} {q n : Nat} (wf : a.WF) (hq1 : 1 ≤ q) (hq : q ≤ 64)
    (hn : a.Mem n) : (a.residuesMod q).testBit (n % q) = true := by
  have hp := wf.one_le
  obtain ⟨h1, h2, h3⟩ := hn
  unfold residuesMod
  split
  · rename_i c1
    exfalso
    rcases c1 with c1 | c1
    · omega
    · exact not_mem_of_isEmpty wf.lo_le c1 ⟨h1, h2, h3⟩
  · split
    · exact testBit_fullMask hq (Nat.mod_lt _ (by omega))
    · split
      · rename_i c3
        exact testBit_orBits_of_mem (pos := (· % q)) (mem_window.mpr ⟨h1, by omega⟩) h3
      · split
        · rename_i c4
          have hd : q ∣ a.period := Nat.dvd_of_mod_eq_zero c4.2
          have := testBit_orBits_of_mem (l := List.range a.period) (P := a.res.testBit)
            (pos := (· % q)) (List.mem_range.mpr (Nat.mod_lt n (by omega))) h3
          simpa [Nat.mod_mod_of_dvd n hd] using this
        · split
          · rename_i c5
            have hd : a.period ∣ q := Nat.dvd_of_mod_eq_zero c5.2
            have := testBit_orBits_of_mem (l := List.range q)
              (P := fun t => a.res.testBit (t % a.period)) (pos := id)
              (List.mem_range.mpr (Nat.mod_lt n (by omega)))
              (by simpa [Nat.mod_mod_of_dvd n hd] using h3)
            simpa using this
          · exact testBit_fullMask hq (Nat.mod_lt _ (by omega))

/-! ## The gcd of the members -/

/-- The end of the window that `len_abs::gcd` scans (its local `span`): two
periods past the minimum. -/
def span (a : LenAbs) : Nat := a.lo + 2 * a.period

/-- The gcd of the members in `lo ..= hs` (the scan loop of `len_abs::gcd`). -/
def gcdScan (a : LenAbs) (hs : Nat) : Nat :=
  ((window a.lo hs).filter fun n => a.res.testBit (n % a.period)).foldl Nat.gcd 0

/-- `len_abs::gcd`. The scan ends at `span` if the value is unbounded and at
`min(hi, span)` otherwise (its local `hi`). -/
def gcdA (a : LenAbs) : Nat :=
  if a.isEmpty then 0
  else if a.hi = uintMax then Nat.gcd (gcdScan a a.span) a.period
  else gcdScan a (min a.hi a.span)

theorem foldl_gcd_dvd : ∀ (l : List Nat) (init : Nat),
    l.foldl Nat.gcd init ∣ init ∧ ∀ x ∈ l, l.foldl Nat.gcd init ∣ x
  | [], init => ⟨Nat.dvd_refl _, by simp⟩
  | x :: l, init => by
    obtain ⟨h1, h2⟩ := foldl_gcd_dvd l (Nat.gcd init x)
    rw [List.foldl_cons]
    refine ⟨Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)
    · exact h2 y hy

theorem foldl_gcd_le {B : Nat} : ∀ (l : List Nat) (init : Nat), (∀ x ∈ l, x ≤ B) →
    l.foldl Nat.gcd init ≤ max init B
  | [], init, _ => Nat.le_max_left init B
  | x :: l, init, h => by
    rw [List.foldl_cons]
    have ih := foldl_gcd_le l (Nat.gcd init x) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    have hg : Nat.gcd init x ≤ max init B := by
      rcases Nat.eq_zero_or_pos init with h0 | h0
      · rw [h0, Nat.gcd_zero_left]
        omega
      · exact Nat.le_trans (Nat.gcd_le_left x h0) (Nat.le_max_left _ _)
    omega

theorem gcdScan_dvd {a : LenAbs} {hs n : Nat} (h1 : a.lo ≤ n) (h2 : n ≤ hs)
    (h3 : a.res.testBit (n % a.period) = true) : gcdScan a hs ∣ n :=
  (foldl_gcd_dvd _ 0).2 n (List.mem_filter.mpr ⟨mem_window.mpr ⟨h1, h2⟩, h3⟩)

/-- `gcd()` divides every member. Past the scanned window, a member `m` agrees
modulo the period with `n₀ = lo + (m - lo) mod period`, and both `n₀` and
`n₀ + period` are scanned. -/
theorem gcdA_dvd {a : LenAbs} {m : Nat} (wf : a.WF) (hm : a.Mem m) : a.gcdA ∣ m := by
  have hp := wf.one_le
  obtain ⟨h1, h2, h3⟩ := hm
  have key : ∀ hs, a.span ≤ hs ∨ m ≤ hs → gcdScan a hs ∣ m := by
    intro hs hhs
    by_cases hle : m ≤ hs
    · exact gcdScan_dvd h1 hle h3
    · have hw : a.lo + 2 * a.period ≤ hs := by
        unfold span at hhs
        omega
      obtain ⟨n0, hn0⟩ : ∃ n0, n0 = a.lo + (m - a.lo) % a.period := ⟨_, rfl⟩
      have hlt : (m - a.lo) % a.period < a.period := Nat.mod_lt _ (by omega)
      have hm' : m = n0 + a.period * ((m - a.lo) / a.period) := by
        have := Nat.mod_add_div (m - a.lo) a.period
        omega
      have hmod : n0 % a.period = m % a.period := by
        rw [hm', Nat.add_mul_mod_self_left]
      have hmod' : (n0 + a.period) % a.period = m % a.period := by
        rw [Nat.add_mod_right, hmod]
      have d0 : gcdScan a hs ∣ n0 :=
        gcdScan_dvd (by omega) (by omega) (by rw [hmod]; exact h3)
      have d1 : gcdScan a hs ∣ n0 + a.period :=
        gcdScan_dvd (by omega) (by omega) (by rw [hmod']; exact h3)
      have dp : gcdScan a hs ∣ a.period := (Nat.dvd_add_right d0).mp d1
      rw [hm']
      exact Nat.dvd_add d0 (Nat.dvd_trans dp (Nat.dvd_mul_right _ _))
  unfold gcdA
  split
  · rename_i c1
    exact absurd ⟨h1, h2, h3⟩ (not_mem_of_isEmpty wf.lo_le c1)
  · split
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (key _ (.inl (Nat.le_refl _)))
    · rename_i c2
      exact key _ (by unfold span; omega)

/-- `gcd()` fits in `unsigned`, so its final cast loses nothing (the
`static_cast` that ends `len_abs::gcd`, and the comment before it): for an
unbounded value it divides the period, and otherwise it is at most `hi`. -/
theorem gcdA_le_uintMax {a : LenAbs} (wf : a.WF) : a.gcdA ≤ uintMax := by
  have hp := wf.one_le
  have h64 := wf.le_64
  have hhi := wf.hi_le
  unfold gcdA
  split
  · exact Nat.zero_le _
  · split
    · have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (gcdScan a a.span) a.period)
      rw [uintMax_eq]
      omega
    · have : gcdScan a (min a.hi a.span) ≤ max 0 (min a.hi a.span) :=
        foldl_gcd_le _ 0 fun x hx => (mem_window.mp (List.mem_filter.mp hx).1).2
      omega

/-- The value `(a²)^{2³¹-1}·(a²)*` of #12053: the scan crosses `UINT_MAX`, and
the gcd is `2`. -/
example : gcdA ⟨uintMax - 1, uintMax, 2, 1⟩ = 2 := by decide

/-! ## Sums of lengths -/

/-- The pairs `(i, j)` with `i, j < q`. -/
def pairs (q : Nat) : List (Nat × Nat) :=
  (List.range q).flatMap fun i => (List.range q).map fun j => (i, j)

theorem mem_pairs {q : Nat} {ij : Nat × Nat} : ij ∈ pairs q ↔ ij.1 < q ∧ ij.2 < q := by
  obtain ⟨i, j⟩ := ij
  simp [pairs, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The sumset of two residue masks modulo `q`: the double loops of
`len_abs::concat` and of the bounded branch of `len_abs::loop`. -/
def sumset (q x y : Nat) : Nat :=
  orBits (pairs q) (fun ij => x.testBit ij.1 && y.testBit ij.2) (fun ij => (ij.1 + ij.2) % q)

theorem sumset_sound {q x y n m : Nat} (hq : 0 < q) (hx : x.testBit (n % q) = true)
    (hy : y.testBit (m % q) = true) : (sumset q x y).testBit ((n + m) % q) = true := by
  have := testBit_orBits_of_mem (l := pairs q) (P := fun ij => x.testBit ij.1 && y.testBit ij.2)
    (pos := fun ij => (ij.1 + ij.2) % q) (x := (n % q, m % q))
    (mem_pairs.mpr ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩) (by simp [hx, hy])
  rw [Nat.add_mod]
  exact this

theorem sum_le_of_le {c : Nat} : ∀ {ns : List Nat}, (∀ n ∈ ns, n ≤ c) → ns.sum ≤ c * ns.length
  | [], _ => by simp
  | n :: ns, h => by
    have := sum_le_of_le (ns := ns) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hn := h n (by simp)
    rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem le_sum_of_le {c : Nat} : ∀ {ns : List Nat}, (∀ n ∈ ns, c ≤ n) → c * ns.length ≤ ns.sum
  | [], _ => by simp
  | n :: ns, h => by
    have := le_sum_of_le (ns := ns) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hn := h n (by simp)
    rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem dvd_sum_of_dvd {g : Nat} : ∀ {ns : List Nat}, (∀ n ∈ ns, g ∣ n) → g ∣ ns.sum
  | [], _ => by simp
  | n :: ns, h => by
    rw [List.sum_cons]
    exact Nat.dvd_add (h n (by simp)) (dvd_sum_of_dvd fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Combinators -/

/-- `add_truncate` (`util.cpp`). -/
def addTrunc (a b : Nat) : Nat := min (a + b) uintMax

/-- `mul_truncate` (`util.cpp`). -/
def mulTrunc (a b : Nat) : Nat := min (a * b) uintMax

/-- `len_abs::concat` with its modulus `g` as a parameter. -/
def concatAt (g : Nat) (a b : LenAbs) : LenAbs :=
  if 1 < g then
    ⟨addTrunc a.lo b.lo, addTrunc a.hi b.hi, g, sumset g (a.residuesMod g) (b.residuesMod g)⟩
  else ⟨addTrunc a.lo b.lo, addTrunc a.hi b.hi, 1, 1⟩

/-- `concat`: the modulus is `gcd(eff_period(), other.eff_period())`. -/
def concat (a b : LenAbs) : LenAbs := concatAt (Nat.gcd a.effPeriod b.effPeriod) a b

/-- `len_abs::unite` with its modulus `q` as a parameter. -/
def uniteAt (q : Nat) (a b : LenAbs) : LenAbs :=
  if 1 < q then ⟨min a.lo b.lo, max a.hi b.hi, q, a.residuesMod q ||| b.residuesMod q⟩
  else ⟨min a.lo b.lo, max a.hi b.hi, 1, 1⟩

/-- `unite`: the modulus is `common_period(eff_period(), other.eff_period())`. -/
def unite (a b : LenAbs) : LenAbs := uniteAt (commonPeriod a.effPeriod b.effPeriod) a b

/-- `len_abs::meet` with its modulus `q` as a parameter. -/
def meetAt (q : Nat) (a b : LenAbs) : LenAbs :=
  if 1 < q then ⟨max a.lo b.lo, min a.hi b.hi, q, a.residuesMod q &&& b.residuesMod q⟩
  else ⟨max a.lo b.lo, min a.hi b.hi, 1, 1⟩

/-- `meet`: the modulus is `common_period(eff_period(), other.eff_period())`. -/
def meet (a b : LenAbs) : LenAbs := meetAt (commonPeriod a.effPeriod b.effPeriod) a b

/-- The period of `star`, `plus` and a wide `loop`: the gcd when
`1 < g ≤ max_period`, else `1`. Both come with the residue mask `1`. -/
def gcdPeriod (g : Nat) : Nat := if 1 < g ∧ g ≤ 64 then g else 1

/-- `len_abs::star`. -/
def star (a : LenAbs) : LenAbs := ⟨0, if a.hi = 0 then 0 else uintMax, gcdPeriod a.gcdA, 1⟩

/-- `len_abs::plus`. -/
def plus (a : LenAbs) : LenAbs := ⟨a.lo, if a.hi = 0 then 0 else uintMax, gcdPeriod a.gcdA, 1⟩

/-- `len_abs::opt`. -/
def opt (a : LenAbs) : LenAbs := ⟨0, a.hi, a.period, a.res ||| 1⟩

/-- One round `k` of the loop over `k` in the bounded branch of
`len_abs::loop`: the state is `(acc, cur)`. -/
def loopStep (q base lower : Nat) (st : Nat × Nat) (k : Nat) : Nat × Nat :=
  (if lower ≤ k then st.1 ||| st.2 else st.1, sumset q st.2 base)

/-- The residues of a bounded `loop`: rounds `k = 0 ..= upper` from
`acc = 0`, `cur = 1`. -/
def loopRes (q base lower upper : Nat) : Nat :=
  ((List.range (upper + 1)).foldl (loopStep q base lower) (0, 1)).1

/-- The modulus `q` of a bounded `len_abs::loop`. -/
def loopPeriod (a : LenAbs) : Nat := if 1 < a.period then a.period else a.gcdA

/-- `loop(lower, upper)` (`len_abs::loop`). -/
def loop (a : LenAbs) (lower upper : Nat) : LenAbs :=
  if upper = uintMax ∨ 64 < upper then
    ⟨mulTrunc a.lo lower, mulTrunc a.hi upper, gcdPeriod a.gcdA, 1⟩
  else if 1 < a.loopPeriod ∧ a.loopPeriod ≤ 64 then
    ⟨mulTrunc a.lo lower, mulTrunc a.hi upper, a.loopPeriod,
      loopRes a.loopPeriod (a.residuesMod a.loopPeriod) lower upper⟩
  else ⟨mulTrunc a.lo lower, mulTrunc a.hi upper, 1, 1⟩

/-- `residue_reachable(period, residues, cst, g)`
(`len_abs::residue_reachable`): whether some length `cst + g·k` has its
residue in the mask. -/
def residueReachable (p res cst g : Nat) : Bool :=
  if p = 0 then true
  else (List.range p).any fun i => res.testBit i &&
    (if g = 0 then i == cst % p else (i + p - cst % p) % Nat.gcd g p == 0)

/-! ## Soundness -/

theorem testBit_one_mod_one (n : Nat) : (1 : Nat).testBit (n % 1) = true := by
  rw [Nat.mod_one]
  exact Nat.testBit_one_zero

theorem concatAt_sound {g : Nat} {a b : LenAbs} {n m : Nat} (wa : a.WF) (wb : b.WF)
    (hg : g ≤ 64) (hn : a.Mem n) (hm : b.Mem m) : (concatAt g a b).Mem (n + m) := by
  have ha := wa.hi_le
  have hb := wb.hi_le
  obtain ⟨n1, n2, n3⟩ := hn
  obtain ⟨m1, m2, m3⟩ := hm
  have hlo : addTrunc a.lo b.lo ≤ n + m := by unfold addTrunc; omega
  have hhi : addTrunc a.hi b.hi = uintMax ∨ n + m ≤ addTrunc a.hi b.hi := by
    unfold addTrunc; omega
  unfold concatAt
  split
  · exact mem_mk.mpr ⟨hlo, hhi, sumset_sound (by omega)
      (residuesMod_sound wa (by omega) hg ⟨n1, n2, n3⟩)
      (residuesMod_sound wb (by omega) hg ⟨m1, m2, m3⟩)⟩
  · exact mem_mk.mpr ⟨hlo, hhi, testBit_one_mod_one _⟩

theorem concat_sound {a b : LenAbs} {n m : Nat} (wa : a.WF) (wb : b.WF) (hn : a.Mem n)
    (hm : b.Mem m) : (a.concat b).Mem (n + m) :=
  concatAt_sound wa wb (gcd_le_64 (effPeriod_le wa) (effPeriod_le wb)) hn hm

theorem uniteAt_sound_left {q : Nat} {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF)
    (hq : q ≤ 64) (hn : a.Mem n) : (uniteAt q a b).Mem n := by
  have ha := wa.hi_le
  have hb := wb.hi_le
  obtain ⟨n1, n2, n3⟩ := hn
  unfold uniteAt
  split
  · refine mem_mk.mpr ⟨by omega, by omega, ?_⟩
    rw [Nat.testBit_or, residuesMod_sound wa (by omega) hq ⟨n1, n2, n3⟩, Bool.true_or]
  · exact mem_mk.mpr ⟨by omega, by omega, testBit_one_mod_one _⟩

theorem uniteAt_sound_right {q : Nat} {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF)
    (hq : q ≤ 64) (hn : b.Mem n) : (uniteAt q a b).Mem n := by
  have ha := wa.hi_le
  have hb := wb.hi_le
  obtain ⟨n1, n2, n3⟩ := hn
  unfold uniteAt
  split
  · refine mem_mk.mpr ⟨by omega, by omega, ?_⟩
    rw [Nat.testBit_or, residuesMod_sound wb (by omega) hq ⟨n1, n2, n3⟩, Bool.or_true]
  · exact mem_mk.mpr ⟨by omega, by omega, testBit_one_mod_one _⟩

theorem unite_sound_left {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF) (hn : a.Mem n) :
    (a.unite b).Mem n :=
  uniteAt_sound_left wa wb (commonPeriod_le (effPeriod_le wa) (effPeriod_le wb)) hn

theorem unite_sound_right {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF) (hn : b.Mem n) :
    (a.unite b).Mem n :=
  uniteAt_sound_right wa wb (commonPeriod_le (effPeriod_le wa) (effPeriod_le wb)) hn

theorem meetAt_sound {q : Nat} {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF)
    (hq : q ≤ 64) (hna : a.Mem n) (hnb : b.Mem n) : (meetAt q a b).Mem n := by
  have ha := wa.hi_le
  have hb := wb.hi_le
  obtain ⟨n1, n2, n3⟩ := hna
  obtain ⟨m1, m2, m3⟩ := hnb
  unfold meetAt
  split
  · refine mem_mk.mpr ⟨by omega, by omega, ?_⟩
    rw [Nat.testBit_and, residuesMod_sound wa (by omega) hq ⟨n1, n2, n3⟩,
      residuesMod_sound wb (by omega) hq ⟨m1, m2, m3⟩, Bool.and_self]
  · exact mem_mk.mpr ⟨by omega, by omega, testBit_one_mod_one _⟩

theorem meet_sound {a b : LenAbs} {n : Nat} (wa : a.WF) (wb : b.WF) (hna : a.Mem n)
    (hnb : b.Mem n) : (a.meet b).Mem n :=
  meetAt_sound wa wb (commonPeriod_le (effPeriod_le wa) (effPeriod_le wb)) hna hnb

theorem testBit_one_gcdPeriod {g s : Nat} (h : g ∣ s) :
    (1 : Nat).testBit (s % gcdPeriod g) = true := by
  unfold gcdPeriod
  split
  · rw [Nat.mod_eq_zero_of_dvd h]
    exact Nat.testBit_one_zero
  · exact testBit_one_mod_one _

/-- If `hi = 0`, every member is `0`. -/
theorem sum_eq_zero_of_hi {a : LenAbs} {ns : List Nat} (h0 : a.hi = 0)
    (hns : ∀ n ∈ ns, a.Mem n) : ns.sum = 0 := by
  have := sum_le_of_le (c := 0) (ns := ns) fun n hn => by
    rcases (hns n hn).2.1 with h | h
    · rw [h0, uintMax_eq] at h
      exact absurd h (by decide)
    · omega
  omega

theorem star_sound {a : LenAbs} {ns : List Nat} (wf : a.WF) (hns : ∀ n ∈ ns, a.Mem n) :
    a.star.Mem ns.sum := by
  refine mem_mk.mpr ⟨Nat.zero_le _, ?_,
    testBit_one_gcdPeriod (dvd_sum_of_dvd fun n hn => gcdA_dvd wf (hns n hn))⟩
  by_cases h0 : a.hi = 0
  · rw [ite_eq_left h0, sum_eq_zero_of_hi h0 hns]
    exact Or.inr (Nat.le_refl 0)
  · rw [ite_eq_right h0]
    exact Or.inl rfl

theorem plus_sound {a : LenAbs} {m : Nat} {ns : List Nat} (wf : a.WF) (hm : a.Mem m)
    (hns : ∀ n ∈ ns, a.Mem n) : a.plus.Mem (m + ns.sum) := by
  have hall : ∀ n ∈ m :: ns, a.Mem n := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact hm
    · exact hns n hn
  have hsum : (m :: ns).sum = m + ns.sum := List.sum_cons
  refine mem_mk.mpr ⟨Nat.le_trans hm.1 (Nat.le_add_right _ _), ?_, ?_⟩
  · by_cases h0 : a.hi = 0
    · rw [ite_eq_left h0, ← hsum, sum_eq_zero_of_hi h0 hall]
      exact Or.inr (Nat.le_refl 0)
    · rw [ite_eq_right h0]
      exact Or.inl rfl
  · rw [← hsum]
    exact testBit_one_gcdPeriod (dvd_sum_of_dvd fun n hn => gcdA_dvd wf (hall n hn))

theorem opt_sound {a : LenAbs} {n : Nat} (hn : a.Mem n) : a.opt.Mem n := by
  obtain ⟨n1, n2, n3⟩ := hn
  refine mem_mk.mpr ⟨Nat.zero_le _, n2, ?_⟩
  rw [Nat.testBit_or, n3, Bool.true_or]

theorem opt_zero (a : LenAbs) : a.opt.Mem 0 := by
  refine mem_mk.mpr ⟨Nat.le_refl 0, Or.inr (Nat.zero_le _), ?_⟩
  rw [Nat.zero_mod, Nat.testBit_or, Nat.testBit_one_zero, Bool.or_true]

/-- The `k`-fold sumset of `base`, starting from `{0}`. -/
def powRes (q base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => sumset q (powRes q base k) base

theorem powRes_sound {q base : Nat} (hq : 0 < q) : ∀ (ns : List Nat),
    (∀ n ∈ ns, base.testBit (n % q) = true) →
      (powRes q base ns.length).testBit (ns.sum % q) = true
  | [], _ => by simp [powRes]
  | n :: ns, h => by
    rw [List.length_cons, List.sum_cons, Nat.add_comm n ns.sum, powRes]
    exact sumset_sound hq (powRes_sound hq ns fun x hx => h x (List.mem_cons_of_mem _ hx))
      (h n (by simp))

theorem loopFold_snd (q base lower : Nat) : ∀ k,
    ((List.range k).foldl (loopStep q base lower) (0, 1)).2 = powRes q base k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, loopStep,
      loopFold_snd q base lower k]
    rfl

theorem loopFold_fst (q base lower i : Nat) : ∀ k,
    ((List.range k).foldl (loopStep q base lower) (0, 1)).1.testBit i =
      (List.range k).any fun j => decide (lower ≤ j) && (powRes q base j).testBit i
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, ← loopFold_fst q base lower i k]
    simp only [loopStep]
    rw [loopFold_snd]
    by_cases h : lower ≤ k <;> simp [h, Nat.testBit_or]

theorem loopRes_testBit {q base lower upper i j : Nat} (hl : lower ≤ j) (hu : j ≤ upper)
    (h : (powRes q base j).testBit i = true) : (loopRes q base lower upper).testBit i = true := by
  rw [loopRes, loopFold_fst, List.any_eq_true]
  exact ⟨j, List.mem_range.mpr (by omega), by simp [hl, h]⟩

theorem mulTrunc_hi {hi upper : Nat} {ns : List Nat} (hn : ∀ n ∈ ns, hi = uintMax ∨ n ≤ hi)
    (hu : upper = uintMax ∨ ns.length ≤ upper) :
    mulTrunc hi upper = uintMax ∨ ns.sum ≤ mulTrunc hi upper := by
  unfold mulTrunc
  by_cases hbig : uintMax ≤ hi * upper
  · left
    omega
  · right
    rw [Nat.min_eq_left (by omega)]
    rcases Nat.eq_zero_or_pos hi with h0 | hpos
    · have := sum_le_of_le (c := 0) (ns := ns) fun n hn' => by
        rcases hn n hn' with h | h
        · rw [h0, uintMax_eq] at h
          exact absurd h (by decide)
        · omega
      rw [h0, Nat.zero_mul]
      omega
    · rcases hu with hu | hu
      · exfalso
        have : uintMax ≤ hi * upper := by
          rw [hu]
          exact Nat.le_mul_of_pos_left _ hpos
        omega
      · by_cases hM : hi = uintMax
        · have hu0 : upper = 0 := by
            rcases Nat.eq_zero_or_pos upper with h | h
            · exact h
            · exfalso
              have : uintMax ≤ hi * upper := by
                rw [hM]
                exact Nat.le_mul_of_pos_right _ h
              omega
          have : ns = [] := List.length_eq_zero_iff.mp (by omega)
          subst this
          simp
        · have h1 : ns.sum ≤ hi * ns.length := sum_le_of_le fun n hn' => by
            rcases hn n hn' with h | h
            · exact absurd h hM
            · exact h
          exact Nat.le_trans h1 (Nat.mul_le_mul_left hi hu)

/-- `loop(lower, upper)` contains the sum of any `k` members with
`lower ≤ k ≤ upper`; `upper = UINT_MAX` is unbounded. -/
theorem loop_sound {a : LenAbs} {lower upper : Nat} {ns : List Nat} (wf : a.WF)
    (hns : ∀ n ∈ ns, a.Mem n) (hl : lower ≤ ns.length)
    (hu : upper = uintMax ∨ ns.length ≤ upper) : (a.loop lower upper).Mem ns.sum := by
  have hlo : mulTrunc a.lo lower ≤ ns.sum := by
    have h1 : a.lo * ns.length ≤ ns.sum := le_sum_of_le fun n hn => (hns n hn).1
    have h2 : a.lo * lower ≤ a.lo * ns.length := Nat.mul_le_mul_left a.lo hl
    unfold mulTrunc
    omega
  have hhi := mulTrunc_hi (ns := ns) (fun n hn => (hns n hn).2.1) hu
  have hdvd : a.gcdA ∣ ns.sum := dvd_sum_of_dvd fun n hn => gcdA_dvd wf (hns n hn)
  unfold loop
  split
  · exact mem_mk.mpr ⟨hlo, hhi, testBit_one_gcdPeriod hdvd⟩
  · rename_i hb
    split
    · rename_i hq
      refine mem_mk.mpr ⟨hlo, hhi, ?_⟩
      have hlen : ns.length ≤ upper := by
        rcases hu with hu | hu
        · exact absurd (Or.inl hu) hb
        · exact hu
      exact loopRes_testBit hl hlen (powRes_sound (by omega) ns fun n hn =>
        residuesMod_sound wf (by omega) hq.2 (hns n hn))
    · exact mem_mk.mpr ⟨hlo, hhi, testBit_one_mod_one _⟩

theorem mod_add_of_dvd {a b d : Nat} (h : d ∣ b) : (a + b) % d = a % d := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

/-- If a length `cst + g·k` has its residue in the mask, `residue_reachable`
answers `true`: the residues of `cst + g·k` modulo `p` are those congruent to
`cst` modulo `gcd(g, p)`. -/
theorem residueReachable_sound {p res cst g k : Nat} (hp : 0 < p)
    (h : res.testBit ((cst + g * k) % p) = true) : residueReachable p res cst g = true := by
  unfold residueReachable
  rw [ite_eq_right (by omega), List.any_eq_true]
  refine ⟨(cst + g * k) % p, List.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  rw [h, Bool.true_and]
  split
  · rename_i hg
    subst hg
    simp
  · have hd : Nat.gcd g p ∣ p := Nat.gcd_dvd_right g p
    have hdg : Nat.gcd g p ∣ g * k := Nat.dvd_trans (Nat.gcd_dvd_left g p) (Nat.dvd_mul_right g k)
    have e : ((cst + g * k) % p + p) % Nat.gcd g p = cst % p % Nat.gcd g p := by
      rw [mod_add_of_dvd hd, Nat.mod_mod_of_dvd _ hd, mod_add_of_dvd hdg, Nat.mod_mod_of_dvd _ hd]
    rw [Nat.sub_mod_eq_zero_of_mod_eq e]
    rfl

/-! ## Well-formedness -/

theorem wf_concatAt {g : Nat} {a b : LenAbs} (hg : g ≤ 64) : (concatAt g a b).WF := by
  unfold concatAt addTrunc
  split <;> exact wf_mk.mpr ⟨by omega, by omega, by omega, by omega⟩

theorem wf_concat {a b : LenAbs} (wa : a.WF) (wb : b.WF) : (a.concat b).WF :=
  wf_concatAt (gcd_le_64 (effPeriod_le wa) (effPeriod_le wb))

theorem wf_uniteAt {q : Nat} {a b : LenAbs} (wa : a.WF) (wb : b.WF) (hq : q ≤ 64) :
    (uniteAt q a b).WF := by
  have := wa.lo_le; have := wa.hi_le; have := wb.lo_le; have := wb.hi_le
  unfold uniteAt
  split <;> exact wf_mk.mpr ⟨by omega, by omega, by omega, by omega⟩

theorem wf_unite {a b : LenAbs} (wa : a.WF) (wb : b.WF) : (a.unite b).WF :=
  wf_uniteAt wa wb (commonPeriod_le (effPeriod_le wa) (effPeriod_le wb))

theorem wf_meetAt {q : Nat} {a b : LenAbs} (wa : a.WF) (wb : b.WF) (hq : q ≤ 64) :
    (meetAt q a b).WF := by
  have := wa.lo_le; have := wa.hi_le; have := wb.lo_le; have := wb.hi_le
  unfold meetAt
  split <;> exact wf_mk.mpr ⟨by omega, by omega, by omega, by omega⟩

theorem wf_meet {a b : LenAbs} (wa : a.WF) (wb : b.WF) : (a.meet b).WF :=
  wf_meetAt wa wb (commonPeriod_le (effPeriod_le wa) (effPeriod_le wb))

theorem gcdPeriod_one_le (g : Nat) : 1 ≤ gcdPeriod g := by
  unfold gcdPeriod; split <;> omega

theorem gcdPeriod_le (g : Nat) : gcdPeriod g ≤ 64 := by
  unfold gcdPeriod; split <;> omega

theorem wf_star (a : LenAbs) : a.star.WF :=
  wf_mk.mpr ⟨by rw [uintMax_eq]; omega, by split <;> rw [uintMax_eq] <;> omega,
    gcdPeriod_one_le _, gcdPeriod_le _⟩

theorem wf_plus {a : LenAbs} (wf : a.WF) : a.plus.WF :=
  wf_mk.mpr ⟨wf.lo_le, by split <;> rw [uintMax_eq] <;> omega, gcdPeriod_one_le _,
    gcdPeriod_le _⟩

theorem wf_opt {a : LenAbs} (wf : a.WF) : a.opt.WF :=
  wf_mk.mpr ⟨by rw [uintMax_eq]; omega, wf.hi_le, wf.one_le, wf.le_64⟩

theorem wf_loop {a : LenAbs} (lower upper : Nat) : (a.loop lower upper).WF := by
  unfold loop mulTrunc
  split
  · exact wf_mk.mpr ⟨by omega, by omega, gcdPeriod_one_le _, gcdPeriod_le _⟩
  · split
    · rename_i hq
      exact wf_mk.mpr ⟨by omega, by omega, by omega, hq.2⟩
    · exact wf_mk.mpr ⟨by omega, by omega, by omega, by omega⟩

end LenAbs

end Z3SeqProofs.NSeq
