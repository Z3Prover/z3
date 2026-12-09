import Z3SeqProofs.SeqRegular.ZRE
import Z3SeqProofs.Loops

/-!
# The letter-count abstraction of a regex

For a modulus `m` and a letter `σ`, `seq::profile_abs`
(`src/ast/seq/seq_profile_abs.{h,cpp}`) over-approximates the residues
`#σ(w) mod m` of the words `w` of a regex. The letter-count refutation of the
mem facet (`check_letter_conflict`, `seq_mem_facet.cpp:131-280`) turns each
membership into a constraint modulo `m` with these residues
(`LetterCount.lean`).

The abstraction works with *profiles* `(#σ(w) mod m, min(|w|, 2))` (`prof`).
A mask is a set of profiles, as a bit vector in which bit `3c + l` stands for
`(c, l)` (`pbit`). A pass computes two masks per regex:

* `profiles(R)` contains the profile of every word of `R` (`PSound`);
* `forced(R)` contains only profiles all of whose words are in `R`
  (`FSound`).

Complement and difference swap the two. The length component makes `forced`
useful: `ε` is the only word of profile `(0, 0)`, and for `m ≥ 2` the word
`σ` is the only word of profile `(1, 1)`.

* The mask operations mirror `prof_cat`, `prof_pow`, `prof_star`,
  `prof_loop` and `prof_chars`, each with its soundness lemma
  (`psound_cat`, `psound_pow`, `psound_star`, `psound_loopMask`, …).
  `loopOpt` is `profiles` of a loop with or without an upper bound;
  `forcedLit`, `forcedCls` and `profCls` are the cases for literals and
  character classes.
* `run` is `profiles` (flag `false`) and `forced` (flag `true`), case by
  case, with their memo tables and their shared work budget (`memo`).
  `run_sound`: every mask it returns is sound, provided the entries of the
  memo tables are (`MemoOK`), and the tables stay sound. `begin_pass`
  starts with empty tables (`St.init`, `memoOK_init`).
* `residuesIn` is `residues_in_pass`. `residuesIn_sound`: if `w ∈ L(R)`,
  then bit `#σ(w) mod m` of `residuesIn R` is set, and the tables stay
  sound, so the lemma applies to every membership of a pass in turn.

Modelling choices:

* A regex is a `ZRE` node. The memo tables are keyed by structural
  equality, which hash-consing makes the same as pointer equality.
* `re.++`, `re.union`, `re.inter` and `re.diff` are left-associative, and
  `ast_manager::mk_app` builds them as nested binary terms, as in `ZRE`;
  so the loops of the C++ over their arguments have two rounds.
* `re.to_re` of a non-literal sequence is not a `ZRE`. The C++ answers
  `top` (`profiles`) and `0` (`forced`) for it, which are sound.
* `ci` stands for `is_range`. It tells, for a character class, whether the
  class contains `σ` and whether it contains another character (`rangeInfo`
  for a range `lo..hi`). Any `ci` that is sound for the classes
  (`ClassInfoSound`) will do. A class that `ci` does not know (an
  `re.of_pred`, or a range whose bounds are not single characters) is
  opaque: `top` for `profiles`, `0` for `forced`.
* The C++ evaluates the operands of `profiles(x) & (top & ~forced(y))` for
  `re.diff` in an unspecified order. The model evaluates `profiles(x)`
  first; the soundness argument does not depend on the order.
* `prof_star` iterates to a fixed point. The model allows `3m + 1` rounds
  and answers `top` if they run out (they do not: every round but the last
  adds a profile, and there are `3m` profiles; the soundness proof does not
  need this). `prof_pow` is binary exponentiation; the model gives it fuel
  `n`, which suffices because each round halves `n`.
* Masks are `Nat`s; `andNot a b` is `a & ~b`. The C++ masks are 32-bit
  `unsigned`s. They agree because `m ≤ max_modulus = 10` keeps every
  profile bit below bit 30, and every complement is taken under `top`.
-/
namespace Z3SeqProofs.NSeq.ProfileAbs

open Z3SeqProofs.SeqRegular

/-! ## Bits -/

/-- `pbit(c, l) = 1 << (3c + l)`, the bit of the profile `(c, l)`. -/
def pbit (c l : Nat) : Nat := 1 <<< (c * 3 + l)

/-- Whether the mask `M` contains the profile `p`. -/
def has (M : Nat) (p : Nat × Nat) : Bool := M.testBit (p.1 * 3 + p.2)

theorem testBit_pbit (c l i : Nat) : (pbit c l).testBit i = decide (c * 3 + l = i) := by
  rw [pbit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem has_pbit (c l : Nat) (p : Nat × Nat) :
    has (pbit c l) p = decide (c * 3 + l = p.1 * 3 + p.2) :=
  testBit_pbit c l _

theorem has_pbit_self (p : Nat × Nat) : has (pbit p.1 p.2) p = true := by
  simp [has_pbit]

theorem has_zero (p : Nat × Nat) : has 0 p = false := Nat.zero_testBit _

theorem has_or (a b : Nat) (p : Nat × Nat) : has (a ||| b) p = (has a p || has b p) :=
  Nat.testBit_or ..

theorem has_and (a b : Nat) (p : Nat × Nat) : has (a &&& b) p = (has a p && has b p) :=
  Nat.testBit_and ..

/-- `a & ~b`. -/
def andNot (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem has_andNot (a b : Nat) (p : Nat × Nat) : has (andNot a b) p = (has a p && !has b p) := by
  simp only [has, andNot, Nat.testBit_xor, Nat.testBit_and]
  cases Nat.testBit a (p.1 * 3 + p.2) <;> cases Nat.testBit b (p.1 * 3 + p.2) <;> rfl

/-- The bits of an or-fold. -/
theorem testBit_foldl {β : Type} (f : Nat → β → Nat) (g : β → Nat → Bool)
    (hf : ∀ acc x i, (f acc x).testBit i = (acc.testBit i || g x i)) :
    ∀ (l : List β) (init i : Nat),
      (l.foldl f init).testBit i = (init.testBit i || l.any fun x => g x i)
  | [], init, i => by simp
  | x :: l, init, i => by
    rw [List.foldl_cons, testBit_foldl f g hf l, hf, List.any_cons, Bool.or_assoc]

/-! ## Profiles -/

/-- The profiles of modulus `m`: residues below `m`, lengths `0`, `1` and
`2` (two or more). -/
def dom (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun c => (List.range 3).map fun l => (c, l)

theorem mem_dom {m : Nat} {p : Nat × Nat} : p ∈ dom m ↔ p.1 < m ∧ p.2 < 3 := by
  obtain ⟨c, l⟩ := p
  simp only [dom, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, l', hl, rfl, rfl⟩
    exact ⟨hc, hl⟩
  · rintro ⟨hc, hl⟩
    exact ⟨c, hc, l, hl, rfl, rfl⟩

/-- A profile of a concatenation from the profiles of its parts. -/
def comb (m : Nat) (p q : Nat × Nat) : Nat × Nat :=
  ((p.1 + q.1) % m, min (p.2 + q.2) 2)

theorem comb_comm (m : Nat) (p q : Nat × Nat) : comb m p q = comb m q p := by
  simp only [comb, Nat.add_comm p.1, Nat.add_comm p.2]

section Profiles

variable {σ : Type} [DecidableEq σ]

/-- The profile of a word: `(#σ(w) mod m, min(|w|, 2))`. -/
def prof (m : Nat) (sig : σ) (w : List σ) : Nat × Nat :=
  (w.count sig % m, min w.length 2)

theorem prof_append (m : Nat) (sig : σ) (u v : List σ) :
    prof m sig (u ++ v) = comb m (prof m sig u) (prof m sig v) := by
  simp only [prof, comb, List.count_append, List.length_append]
  rw [Nat.add_mod (u.count sig)]
  congr 1
  omega

theorem prof_mem_dom {m : Nat} (hm : 0 < m) (sig : σ) (w : List σ) : prof m sig w ∈ dom m :=
  mem_dom.mpr ⟨Nat.mod_lt _ hm, by simp only [prof]; omega⟩

theorem prof_nil (m : Nat) (sig : σ) : prof m sig [] = (0, 0) := by
  simp [prof]

theorem prof_single (m : Nat) (sig c : σ) :
    prof m sig [c] = ((if c = sig then 1 else 0) % m, 1) := by
  simp [prof, List.count_singleton]

end Profiles

/-! ## Masks -/

/-- `m_pk_top`: every profile. -/
def top (m : Nat) : Nat := (dom m).foldl (fun acc p => acc ||| pbit p.1 p.2) 0

/-- The mask `{(0, 0)}` of `ε`, the unit of `cat`. -/
def unit : Nat := pbit 0 0

/-- `prof_chars`: the one-letter words, `σ` if `hs`, others if `ho`. -/
def chars (m : Nat) (hs ho : Bool) : Nat :=
  (if hs then pbit (1 % m) 1 else 0) ||| (if ho then pbit 0 1 else 0)

/-- `forced(re.allchar)`: every profile of length one. -/
def allLen1 (m : Nat) : Nat := (List.range m).foldl (fun acc c => acc ||| pbit c 1) 0

/-- One product of `prof_cat`. -/
def catTerm (m a b : Nat) (p q : Nat × Nat) : Nat :=
  if has a p && has b q then pbit ((p.1 + q.1) % m) (min (p.2 + q.2) 2) else 0

/-- The inner loop of `prof_cat`. -/
def catRow (m a b : Nat) (r : Nat) (p : Nat × Nat) : Nat :=
  (dom m).foldl (fun r q => r ||| catTerm m a b p q) r

/-- `prof_cat`: the profiles of the concatenations. -/
def cat (m a b : Nat) : Nat :=
  if a = 0 ∨ b = 0 then 0 else (dom m).foldl (catRow m a b) 0

/-- `prof_star`, with `fuel` rounds. -/
def starIter (m a : Nat) : Nat → Nat → Nat
  | 0, _ => top m
  | fuel + 1, r =>
    if r ||| cat m r a = r then r else starIter m a fuel (r ||| cat m r a)

/-- `prof_star`. -/
def star (m a : Nat) : Nat := starIter m a (3 * m + 1) unit

/-- The loop of `prof_pow`: `r · baseⁿ`, squaring `base` and halving `n`. -/
def powAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, r, _, _ => r
  | fuel + 1, r, base, n =>
    if n = 0 then r
    else
      powAux m fuel (if n % 2 = 1 then cat m r base else r)
        (if n / 2 > 0 then cat m base base else base) (n / 2)

/-- `prof_pow`. -/
def pow (m a n : Nat) : Nat := powAux m n unit a n

/-- The enumeration of `prof_loop`: `r ∪ cur ∪ cur·a ∪ … ∪ cur·aᵏ⁻¹`. -/
def loopEnum (m a : Nat) : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | k + 1, r, cur => loopEnum m a k (r ||| cur) (cat m cur a)

/-- `prof_loop`. -/
def loopMask (m a lo hi : Nat) : Nat :=
  if lo > hi then 0
  else if hi - lo > 3 * m then cat m (pow m a lo) (star m a)
  else loopEnum m a (hi - lo + 1) 0 (pow m a lo)

/-- `residues_in_pass`: the residues of the profiles of a mask. -/
def residues (m M : Nat) : Nat :=
  (List.range m).foldl
    (fun res c => res ||| if (List.range 3).any (fun l => has M (c, l)) then 1 <<< c else 0) 0

/-! ### Bits of the mask operations -/

theorem has_top {m : Nat} {p : Nat × Nat} (hp : p ∈ dom m) : has (top m) p = true := by
  unfold has top
  rw [testBit_foldl _ (fun q i => (pbit q.1 q.2).testBit i) (fun _ _ _ => Nat.testBit_or ..),
    Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  exact ⟨p, hp, has_pbit_self p⟩

theorem has_unit_iff (p : Nat × Nat) : has unit p = true ↔ p.1 * 3 + p.2 = 0 := by
  rw [unit, has_pbit, decide_eq_true_eq]
  omega

theorem len_of_has_allLen1 {m : Nat} {p : Nat × Nat} (hp : p.2 < 3)
    (h : has (allLen1 m) p = true) : p.2 = 1 := by
  unfold has allLen1 at h
  rw [testBit_foldl _ (fun c i => (pbit c 1).testBit i) (fun _ _ _ => Nat.testBit_or ..),
    Nat.zero_testBit, Bool.false_or, List.any_eq_true] at h
  obtain ⟨c, -, hc⟩ := h
  rw [testBit_pbit, decide_eq_true_eq] at hc
  omega

theorem testBit_catRow (m a b r : Nat) (p : Nat × Nat) (i : Nat) :
    (catRow m a b r p).testBit i =
      (r.testBit i || (dom m).any fun q => (catTerm m a b p q).testBit i) :=
  testBit_foldl _ (fun q i => (catTerm m a b p q).testBit i) (fun _ _ _ => Nat.testBit_or ..) _ _ _

/-- `prof_cat` contains the profile of each concatenation. -/
theorem cat_intro {m a b : Nat} {p q : Nat × Nat} (hp : p ∈ dom m) (hq : q ∈ dom m)
    (ha : has a p = true) (hb : has b q = true) : has (cat m a b) (comb m p q) = true := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [has_zero] at ha
    exact Bool.false_ne_true ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [has_zero] at hb
    exact Bool.false_ne_true hb
  unfold cat
  rw [ite_eq_right (by omega)]
  unfold has
  rw [testBit_foldl (catRow m a b) (fun p i => (dom m).any fun q => (catTerm m a b p q).testBit i)
    (testBit_catRow m a b), Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  refine ⟨p, hp, List.any_eq_true.mpr ⟨q, hq, ?_⟩⟩
  simp only [catTerm]
  rw [ha, hb, Bool.and_self, ite_eq_left rfl, testBit_pbit]
  simp [comb]

theorem testBit_residues (m M i : Nat) :
    (residues m M).testBit i =
      (List.range m).any fun c => ((List.range 3).any fun l => has M (c, l)) && decide (c = i) := by
  unfold residues
  rw [testBit_foldl _ (fun c i => ((List.range 3).any fun l => has M (c, l)) && decide (c = i)) ?_,
    Nat.zero_testBit, Bool.false_or]
  intro acc c j
  rw [Nat.testBit_or]
  split
  · rename_i h
    rw [h, Bool.true_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [h, Bool.false_and, Nat.zero_testBit]

theorem testBit_residues_of_has {m M : Nat} {p : Nat × Nat} (hp : p ∈ dom m)
    (h : has M p = true) : (residues m M).testBit p.1 = true := by
  obtain ⟨hc, hl⟩ := mem_dom.mp hp
  rw [testBit_residues, List.any_eq_true]
  refine ⟨p.1, List.mem_range.mpr hc, ?_⟩
  rw [Bool.and_eq_true, List.any_eq_true]
  exact ⟨⟨p.2, List.mem_range.mpr hl, h⟩, decide_eq_true rfl⟩

theorem has_pbit_mk (c l : Nat) : has (pbit c l) (c, l) = true := has_pbit_self (c, l)

theorem starIter_succ (m a fuel r : Nat) :
    starIter m a (fuel + 1) r =
      if r ||| cat m r a = r then r else starIter m a fuel (r ||| cat m r a) :=
  rfl

/-- `prof_star` answers `top`, or a mask that contains its start and is
closed under `· a`. -/
theorem starIter_spec (m a : Nat) : ∀ fuel r,
    starIter m a fuel r = top m ∨
      ((∀ p, has r p = true → has (starIter m a fuel r) p = true) ∧
        (starIter m a fuel r ||| cat m (starIter m a fuel r) a) = starIter m a fuel r)
  | 0, _ => Or.inl rfl
  | fuel + 1, r => by
    rw [starIter_succ]
    by_cases h : (r ||| cat m r a) = r
    · rw [ite_eq_left h]
      exact Or.inr ⟨fun _ hp => hp, h⟩
    · rw [ite_eq_right h]
      rcases starIter_spec m a fuel (r ||| cat m r a) with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨fun p hp => h1 p ?_, h2⟩
        rw [has_or, hp, Bool.true_or]

theorem powAux_zero (m r base n : Nat) : powAux m 0 r base n = r := rfl

theorem powAux_succ (m fuel r base n : Nat) :
    powAux m (fuel + 1) r base n =
      if n = 0 then r
      else
        powAux m fuel (if n % 2 = 1 then cat m r base else r)
          (if n / 2 > 0 then cat m base base else base) (n / 2) :=
  rfl

/-- One round of `prof_pow` keeps `r · baseⁿ`. -/
theorem pow_exp_eq (kr kb n : Nat) : kr + n % 2 * kb + n / 2 * (kb + kb) = kr + n * kb := by
  conv => rhs; rw [← Nat.mod_add_div n 2]
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem loopEnum_succ (m a k r cur : Nat) :
    loopEnum m a (k + 1) r cur = loopEnum m a k (r ||| cur) (cat m cur a) := rfl

/-- `prof_loop` with an optional upper bound: `re.loop` with an upper bound
and with none. -/
def loopOpt (m a lo : Nat) : Option Nat → Nat
  | some hi => loopMask m a lo hi
  | none => cat m (pow m a lo) (star m a)

/-- `forced` of the literal `str.to_re t`: `ε` is the only word of profile
`(0, 0)` and, for `m ≥ 2`, `σ` is the only word of profile `(1, 1)`. -/
def forcedLit {σ : Type} [DecidableEq σ] (m : Nat) (sig : σ) : List σ → Nat
  | [] => unit
  | [c] => if c = sig then pbit (1 % m) 1 else 0
  | _ :: _ :: _ => 0

/-- `forced` of a character class whose class information is `ci`. -/
def forcedCls (m : Nat) : Option (Bool × Bool) → Nat
  | some (hs, _) => bif hs then pbit (1 % m) 1 else 0
  | none => 0

/-- `profiles` of a character class whose class information is `ci`. -/
def profCls (m : Nat) : Option (Bool × Bool) → Nat
  | some (hs, ho) => chars m hs ho
  | none => top m

/-! ## Soundness of the mask operations -/

section Sound

variable {σ : Type} [DecidableEq σ]

/-- `M` contains the profile of every word of `Q`: the specification of
`profiles`. -/
def PSound (m : Nat) (sig : σ) (Q : List σ → Prop) (M : Nat) : Prop :=
  ∀ w, Q w → has M (prof m sig w) = true

/-- Every word whose profile `M` contains is a word of `Q`: the
specification of `forced`. -/
def FSound (m : Nat) (sig : σ) (Q : List σ → Prop) (M : Nat) : Prop :=
  ∀ w, has M (prof m sig w) = true → Q w

variable {m : Nat} {sig : σ} {Q Q' : List σ → Prop} {a b : Nat}

theorem PSound.mono (h : PSound m sig Q a) (hq : ∀ w, Q' w → Q w) : PSound m sig Q' a :=
  fun w hw => h w (hq w hw)

theorem FSound.mono (h : FSound m sig Q a) (hq : ∀ w, Q w → Q' w) : FSound m sig Q' a :=
  fun w hw => hq w (h w hw)

theorem psound_top (hm : 0 < m) (Q : List σ → Prop) : PSound m sig Q (top m) :=
  fun w _ => has_top (prof_mem_dom hm sig w)

theorem not_of_psound_zero (h : PSound m sig Q 0) (w : List σ) : ¬Q w := fun hw => by
  have h0 := h w hw
  rw [has_zero] at h0
  exact Bool.false_ne_true h0

theorem fsound_zero (Q : List σ → Prop) : FSound m sig Q 0 := fun w h => by
  rw [has_zero] at h
  exact absurd h Bool.false_ne_true

theorem psound_or (ha : PSound m sig Q a) (hb : PSound m sig Q' b) :
    PSound m sig (fun w => Q w ∨ Q' w) (a ||| b) := fun w hw => by
  rw [has_or]
  rcases hw with hw | hw
  · rw [ha w hw, Bool.true_or]
  · rw [hb w hw, Bool.or_true]

theorem fsound_or (ha : FSound m sig Q a) (hb : FSound m sig Q' b) :
    FSound m sig (fun w => Q w ∨ Q' w) (a ||| b) := fun w h => by
  rw [has_or, Bool.or_eq_true] at h
  exact h.imp (ha w) (hb w)

theorem psound_and (ha : PSound m sig Q a) (hb : PSound m sig Q' b) :
    PSound m sig (fun w => Q w ∧ Q' w) (a &&& b) := fun w hw => by
  rw [has_and, ha w hw.1, hb w hw.2, Bool.and_self]

theorem fsound_and (ha : FSound m sig Q a) (hb : FSound m sig Q' b) :
    FSound m sig (fun w => Q w ∧ Q' w) (a &&& b) := fun w h => by
  rw [has_and, Bool.and_eq_true] at h
  exact ⟨ha w h.1, hb w h.2⟩

theorem psound_andNot (ha : PSound m sig Q a) (hb : FSound m sig Q' b) :
    PSound m sig (fun w => Q w ∧ ¬Q' w) (andNot a b) := fun w hw => by
  rw [has_andNot, ha w hw.1, Bool.true_and]
  cases h : has b (prof m sig w)
  · rfl
  · exact absurd (hb w h) hw.2

theorem fsound_andNot (hb : PSound m sig Q b) : FSound m sig (fun w => ¬Q w) (andNot a b) :=
  fun w h hw => by
    rw [has_andNot, hb w hw, Bool.not_true, Bool.and_false] at h
    exact Bool.false_ne_true h

theorem has_unit_nil : has unit (prof m sig []) = true := by
  rw [prof_nil]
  rfl

theorem psound_unit : PSound m sig (fun w => w = []) unit := by
  rintro w rfl
  exact has_unit_nil

theorem fsound_unit : FSound m sig (fun w => w = []) unit := fun w h => by
  rw [has_unit_iff] at h
  simp only [prof] at h
  exact List.length_eq_zero_iff.mp (by omega)

/-- For `m ≥ 2`, `σ` is the only word of profile `(1, 1)`. -/
theorem fsound_sig (hm : 2 ≤ m) : FSound m sig (fun w => w = [sig]) (pbit (1 % m) 1) := by
  intro w h
  rw [has_pbit, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : 1 < m)] at h
  have hl : w.length = 1 := by
    simp only [prof] at h
    omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  by_cases hc : c = sig
  · rw [hc]
  · rw [prof_single, ite_eq_right hc, Nat.zero_mod] at h
    exact absurd h (by decide)

theorem psound_chars {hs ho : Bool} (hQ : ∀ w, Q w → ∃ c, w = [c])
    (hsig : Q [sig] → hs = true) (hoth : ∀ c, c ≠ sig → Q [c] → ho = true) :
    PSound m sig Q (chars m hs ho) := by
  intro w hw
  obtain ⟨c, rfl⟩ := hQ w hw
  unfold chars
  rw [has_or, prof_single]
  by_cases hc : c = sig
  · rw [ite_eq_left hc, hsig (hc ▸ hw), ite_eq_left rfl, has_pbit_mk, Bool.true_or]
  · rw [ite_eq_right hc, Nat.zero_mod, hoth c hc hw, ite_eq_left rfl, has_pbit_mk, Bool.or_true]

theorem fsound_allLen1 : FSound m sig (fun w => ∃ c, w = [c]) (allLen1 m) := fun w h => by
  have hl := len_of_has_allLen1 (by simp only [prof]; omega) h
  simp only [prof] at hl
  exact List.length_eq_one_iff.mp (by omega)

theorem psound_cat (hm : 0 < m) (ha : PSound m sig Q a) (hb : PSound m sig Q' b) :
    PSound m sig (fun w => ∃ u v, w = u ++ v ∧ Q u ∧ Q' v) (cat m a b) := by
  rintro w ⟨u, v, rfl, hu, hv⟩
  rw [prof_append]
  exact cat_intro (prof_mem_dom hm sig u) (prof_mem_dom hm sig v) (ha u hu) (hb v hv)

theorem psound_cat_pow (hm : 0 < m) {i j : Nat} (ha : PSound m sig (powL Q i) a)
    (hb : PSound m sig (powL Q j) b) : PSound m sig (powL Q (i + j)) (cat m a b) :=
  (psound_cat hm ha hb).mono fun w hw => (powL_add i j w).mp hw

theorem psound_star (hm : 0 < m) (ha : PSound m sig Q a) :
    PSound m sig (starL Q) (star m a) := by
  unfold star
  rcases starIter_spec m a (3 * m + 1) unit with htop | ⟨hsup, hcl⟩
  · rw [htop]
    exact psound_top hm _
  · intro w hw
    induction hw with
    | nil => exact hsup _ has_unit_nil
    | @step w1 w2 _ h1 _ ih =>
      rw [prof_append, comb_comm, ← hcl, has_or,
        cat_intro (prof_mem_dom hm sig w2) (prof_mem_dom hm sig w1) ih (ha w1 h1), Bool.or_true]

/-- The invariant of `prof_pow`: `r` covers `Qᵏʳ` and `base` covers `Qᵏᵇ`. -/
theorem powAux_sound (hm : 0 < m) : ∀ (fuel r base n kr kb : Nat), n ≤ fuel →
    PSound m sig (powL Q kr) r → PSound m sig (powL Q kb) base →
    PSound m sig (powL Q (kr + n * kb)) (powAux m fuel r base n)
  | 0, r, base, n, kr, kb, hn, hr, _ => by
    obtain rfl : n = 0 := by omega
    rw [powAux_zero, Nat.zero_mul, Nat.add_zero]
    exact hr
  | fuel + 1, r, base, n, kr, kb, hn, hr, hb => by
    rw [powAux_succ]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      subst h0
      rw [Nat.zero_mul, Nat.add_zero]
      exact hr
    · rw [ite_eq_right h0]
      have hr' : PSound m sig (powL Q (kr + n % 2 * kb))
          (if n % 2 = 1 then cat m r base else r) := by
        by_cases h1 : n % 2 = 1
        · rw [ite_eq_left h1, h1, Nat.one_mul]
          exact psound_cat_pow hm hr hb
        · rw [ite_eq_right h1, (by omega : n % 2 = 0), Nat.zero_mul, Nat.add_zero]
          exact hr
      by_cases h2 : n / 2 > 0
      · rw [ite_eq_left h2]
        have h := powAux_sound hm fuel _ _ (n / 2) _ (kb + kb) (by omega) hr'
          (psound_cat_pow hm hb hb)
        rwa [pow_exp_eq] at h
      · rw [ite_eq_right h2]
        have h := powAux_sound hm fuel _ _ (n / 2) _ kb (by omega) hr' hb
        have he : kr + n % 2 * kb + n / 2 * kb = kr + n * kb := by
          obtain rfl : n = 1 := by omega
          omega
        rwa [he] at h

theorem psound_pow (hm : 0 < m) (ha : PSound m sig Q a) (n : Nat) :
    PSound m sig (powL Q n) (pow m a n) := by
  have h := powAux_sound hm n unit a n 0 1 (Nat.le_refl n) psound_unit
    (ha.mono fun _ hw => powL_one.mp hw)
  rw [Nat.zero_add, Nat.mul_one] at h
  exact h

/-- The invariant of the enumeration of `prof_loop`: `r` covers the powers
`lo, …, i - 1` and `cur` covers the power `i`. -/
theorem loopEnum_sound (hm : 0 < m) (ha : PSound m sig Q a) (lo : Nat) :
    ∀ (k r cur i : Nat), lo ≤ i →
      PSound m sig (fun w => ∃ j, lo ≤ j ∧ j < i ∧ powL Q j w) r →
      PSound m sig (powL Q i) cur →
      PSound m sig (fun w => ∃ j, lo ≤ j ∧ j < i + k ∧ powL Q j w) (loopEnum m a k r cur)
  | 0, _, _, _, _, hr, _ => hr
  | k + 1, r, cur, i, hi, hr, hc => by
    rw [loopEnum_succ]
    have h := loopEnum_sound hm ha lo k (r ||| cur) (cat m cur a) (i + 1) (by omega)
      ((psound_or hr hc).mono fun w ⟨j, hj1, hj2, hj3⟩ => by
        by_cases hj : j < i
        · exact Or.inl ⟨j, hj1, hj, hj3⟩
        · obtain rfl : j = i := by omega
          exact Or.inr hj3)
      (psound_cat_pow hm hc (ha.mono fun _ hw => powL_one.mp hw))
    exact h.mono fun w ⟨j, hj1, hj2, hj3⟩ => ⟨j, hj1, by omega, hj3⟩

/-- `A^lo · A*` covers every power from `lo` on. -/
theorem psound_powStar (hm : 0 < m) (ha : PSound m sig Q a) (lo : Nat) :
    PSound m sig (fun w => ∃ k, lo ≤ k ∧ powL Q k w) (cat m (pow m a lo) (star m a)) :=
  (psound_cat hm (psound_pow hm ha lo) (psound_star hm ha)).mono fun w ⟨k, hk, hw⟩ => by
    obtain ⟨u, v, rfl, hu, hv⟩ :=
      (powL_add (P := Q) lo (k - lo) w).mp (by rwa [Nat.add_sub_cancel' hk])
    exact ⟨u, v, rfl, hu, starL_iff_powL.mpr ⟨_, hv⟩⟩

theorem psound_loopMask (hm : 0 < m) (ha : PSound m sig Q a) (lo hi : Nat) :
    PSound m sig (loopL Q lo (some hi)) (loopMask m a lo hi) := by
  unfold loopMask
  by_cases h1 : lo > hi
  · rw [ite_eq_left h1]
    rintro w ⟨k, hk1, hk2, -⟩
    have := hk2 hi rfl
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : hi - lo > 3 * m
    · rw [ite_eq_left h2]
      exact (psound_powStar hm ha lo).mono fun w ⟨k, hk, _, hw⟩ => ⟨k, hk, hw⟩
    · rw [ite_eq_right h2]
      refine (loopEnum_sound hm ha lo (hi - lo + 1) 0 (pow m a lo) lo (Nat.le_refl lo)
        (fun w ⟨j, hj1, hj2, _⟩ => absurd hj2 (by omega)) (psound_pow hm ha lo)).mono ?_
      rintro w ⟨k, hk1, hk2, hw⟩
      exact ⟨k, hk1, by have := hk2 hi rfl; omega, hw⟩

theorem psound_loopOpt (hm : 0 < m) (ha : PSound m sig Q a) (lo : Nat) :
    ∀ hi, PSound m sig (loopL Q lo hi) (loopOpt m a lo hi)
  | some hi => psound_loopMask hm ha lo hi
  | none => (psound_powStar hm ha lo).mono fun _ ⟨k, hk, _, hw⟩ => ⟨k, hk, hw⟩

theorem fsound_forcedLit (hm : 2 ≤ m) :
    ∀ t : List σ, FSound m sig (fun w => w = t) (forcedLit m sig t)
  | [] => fsound_unit
  | [c] => by
    show FSound m sig (fun w => w = [c]) (if c = sig then pbit (1 % m) 1 else 0)
    by_cases hc : c = sig
    · rw [ite_eq_left hc, hc]
      exact fsound_sig hm
    · rw [ite_eq_right hc]
      exact fsound_zero _
  | _ :: _ :: _ => fsound_zero _

end Sound

/-! ## The pass -/

/-- The state of a pass: the remaining work budget and the memo tables of
`profiles` and `forced`. -/
structure St (α σ : Type) where
  budget : Nat
  memoP : List (ZRE α σ × Nat)
  memoF : List (ZRE α σ × Nat)

/-- The state after `begin_pass`. -/
def St.init {α σ : Type} : St α σ := ⟨1 <<< 14, [], []⟩

section Run

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]

/-- A lookup in a memo table. -/
def find (r : ZRE α σ) : List (ZRE α σ × Nat) → Option Nat
  | [] => none
  | (r', M) :: t => if r' = r then some M else find r t

theorem find_mem {r : ZRE α σ} : ∀ {l : List (ZRE α σ × Nat)} {M : Nat},
    find r l = some M → (r, M) ∈ l
  | [], _, h => by simp [find] at h
  | (r', M') :: t, M, h => by
    rw [find] at h
    by_cases hr : r' = r
    · rw [ite_eq_left hr, Option.some.injEq] at h
      subst hr
      subst h
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [ite_eq_right hr] at h
      exact List.mem_cons.mpr (Or.inr (find_mem h))

/-- The memo and budget handling of `profiles` (`b = false`) and `forced`
(`b = true`): the memoized mask if there is one; otherwise, if the budget
is exhausted, the trivially sound mask (`top` for `profiles`, `0` for
`forced`), not memoized; otherwise `body`, with one unit of budget less,
and its mask is memoized. -/
def memo (m : Nat) (b : Bool) (r : ZRE α σ) (st : St α σ) (body : St α σ → Nat × St α σ) :
    Nat × St α σ :=
  match find r (bif b then st.memoF else st.memoP) with
  | some M => (M, st)
  | none =>
    if st.budget = 0 then (bif b then 0 else top m, st)
    else
      let res := body { st with budget := st.budget - 1 }
      (res.1, bif b then { res.2 with memoF := (r, res.1) :: res.2.memoF }
        else { res.2 with memoP := (r, res.1) :: res.2.memoP })

/-- `profiles` (`b = false`) and `forced` (`b = true`) of `profile_abs`, for
the modulus `m`, the letter `sig` and the class information `ci`. -/
def run (m : Nat) (sig : σ) (ci : α → Option (Bool × Bool)) (r : ZRE α σ) (b : Bool)
    (st : St α σ) : Nat × St α σ :=
  memo m b r st fun st0 =>
    match r, b with
    | .empty, _ => (0, st0)
    | .all, _ => (top m, st0)
    | .allchar, true => (allLen1 m, st0)
    | .allchar, false => (chars m true true, st0)
    | .cls p, true => (forcedCls m (ci p), st0)
    | .cls p, false => (profCls m (ci p), st0)
    | .lit t, true => (forcedLit m sig t, st0)
    | .lit t, false => (pbit (t.count sig % m) (min t.length 2), st0)
    | .concat _ _, true => (0, st0)
    | .concat x y, false =>
      let rx := run m sig ci x false st0
      let r1 := cat m unit rx.1
      if r1 = 0 then (0, rx.2)
      else
        let ry := run m sig ci y false rx.2
        (cat m r1 ry.1, ry.2)
    | .union x y, b =>
      let rx := run m sig ci x b st0
      let ry := run m sig ci y b rx.2
      (rx.1 ||| ry.1, ry.2)
    | .inter x y, b =>
      let rx := run m sig ci x b st0
      let ry := run m sig ci y b rx.2
      (top m &&& rx.1 &&& ry.1, ry.2)
    | .diff _ _, true => (0, st0)
    | .diff x y, false =>
      let rx := run m sig ci x false st0
      let ry := run m sig ci y true rx.2
      (rx.1 &&& andNot (top m) ry.1, ry.2)
    | .comp x, b =>
      let rx := run m sig ci x (!b) st0
      (andNot (top m) rx.1, rx.2)
    | .star x, b =>
      if (ZRE.star x).isFullSeq then (top m, st0)
      else
        let rx := run m sig ci x b st0
        (bif b then rx.1 ||| unit else star m rx.1, rx.2)
    | .plus _, true => (0, st0)
    | .plus x, false =>
      let rx := run m sig ci x false st0
      (cat m rx.1 (star m rx.1), rx.2)
    | .opt x, b =>
      let rx := run m sig ci x b st0
      (rx.1 ||| unit, rx.2)
    | .loop _ _ _, true => (0, st0)
    | .loop x lo hi, false =>
      let rx := run m sig ci x false st0
      (loopOpt m rx.1 lo hi, rx.2)
    | .reverse _, true => (0, st0)
    | .reverse _, false => (top m, st0)
termination_by structural r

/-- `residues_in_pass`: the residues of `profiles(r)`, within a pass. -/
def residuesIn (m : Nat) (sig : σ) (ci : α → Option (Bool × Bool)) (r : ZRE α σ)
    (st : St α σ) : Nat × St α σ :=
  let res := run m sig ci r false st
  (residues m res.1, res.2)

end Run

/-! Modulo 2 and counting the letter `0`: `allchar ∖ {0}` has only words
without `0`; `(00)*` only words with an even number of `0`s; and `0{1,3}`
words with either parity. -/

example : (residuesIn 2 (0 : Nat) (fun _ : Unit => none)
    (.inter .allchar (.comp (.lit [0]))) St.init).1 = 1 := by decide

example : (residuesIn 2 (0 : Nat) (fun _ : Unit => none)
    (.star (.lit [0, 0])) St.init).1 = 1 := by decide

example : (residuesIn 2 (0 : Nat) (fun _ : Unit => none)
    (.loop (.lit [0]) 1 (some 3)) St.init).1 = 3 := by decide

/-! ## Soundness of the pass -/

section Spec

variable {α σ : Type} [DecidableEq σ] [EBA α σ]

/-- The specification of `run`: `profiles` (`b = false`) and `forced`
(`b = true`) of `r`. -/
def Good (m : Nat) (sig : σ) : Bool → ZRE α σ → Nat → Prop
  | true, r, M => FSound m sig r.L M
  | false, r, M => PSound m sig r.L M

/-- Every memoized mask meets its specification. -/
def MemoOK (m : Nat) (sig : σ) (st : St α σ) : Prop :=
  (∀ e ∈ st.memoP, PSound m sig e.1.L e.2) ∧ ∀ e ∈ st.memoF, FSound m sig e.1.L e.2

theorem memoOK_init (m : Nat) (sig : σ) : MemoOK m sig (St.init : St α σ) :=
  ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩

/-- The class information is sound: when `ci` knows a class `p`, it tells
whether `p` contains `σ`, and it reports another character of `p` if there
is one. -/
def ClassInfoSound (sig : σ) (ci : α → Option (Bool × Bool)) : Prop :=
  ∀ p hs ho, ci p = some (hs, ho) →
    EBA.models p sig = hs ∧ ∀ c, c ≠ sig → EBA.models p c = true → ho = true

theorem fsound_forcedCls {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)} (hm : 2 ≤ m)
    (hci : ClassInfoSound sig ci) (p : α) :
    FSound m sig (fun w => ∃ c, w = [c] ∧ EBA.models p c = true) (forcedCls m (ci p)) := by
  cases h : ci p with
  | none => exact fsound_zero _
  | some v =>
    obtain ⟨hs, ho⟩ := v
    have hsig := (hci p hs ho h).1
    cases hs with
    | false => exact fsound_zero _
    | true =>
      refine (fsound_sig hm).mono ?_
      rintro w rfl
      exact ⟨sig, rfl, hsig⟩

theorem psound_profCls {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)} (hm : 0 < m)
    (hci : ClassInfoSound sig ci) (p : α) :
    PSound m sig (fun w => ∃ c, w = [c] ∧ EBA.models p c = true) (profCls m (ci p)) := by
  cases h : ci p with
  | none => exact psound_top hm _
  | some v =>
    obtain ⟨hs, ho⟩ := v
    obtain ⟨hsig, hoth⟩ := hci p hs ho h
    show PSound m sig _ (chars m hs ho)
    refine psound_chars (fun w ⟨c, hc, _⟩ => ⟨c, hc⟩) ?_ ?_
    · rintro ⟨c, hc, hmc⟩
      rw [List.singleton_inj] at hc
      subst hc
      exact hsig.symm.trans hmc
    · rintro c hc ⟨c', hc', hmc⟩
      rw [List.singleton_inj] at hc'
      subst hc'
      exact hoth c hc hmc

end Spec

section RunSound

variable {α σ : Type} [DecidableEq α] [DecidableEq σ] [EBA α σ]

theorem memo_sound {m : Nat} {sig : σ} {b : Bool} {r : ZRE α σ} {st : St α σ}
    {body : St α σ → Nat × St α σ} (hm : 0 < m) (hst : MemoOK m sig st)
    (hbody : ∀ st0 : St α σ, MemoOK m sig st0 →
      Good m sig b r (body st0).1 ∧ MemoOK m sig (body st0).2) :
    Good m sig b r (memo m b r st body).1 ∧ MemoOK m sig (memo m b r st body).2 := by
  unfold memo
  split
  · rename_i M hM
    refine ⟨?_, hst⟩
    have hmem := find_mem hM
    cases b
    · exact hst.1 _ hmem
    · exact hst.2 _ hmem
  · split
    · refine ⟨?_, hst⟩
      cases b
      · exact psound_top hm _
      · exact fsound_zero _
    · obtain ⟨hgood, hok⟩ := hbody { st with budget := st.budget - 1 } hst
      cases b
      · refine ⟨hgood, fun e he => ?_, hok.2⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hgood
        · exact hok.1 e he
      · refine ⟨hgood, hok.1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hgood
        · exact hok.2 e he

/-- Every mask of `run` meets its specification, and the memo tables stay
sound. -/
theorem run_sound {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)} (hm : 2 ≤ m)
    (hci : ClassInfoSound sig ci) (r : ZRE α σ) :
    ∀ (b : Bool) (st : St α σ), MemoOK m sig st →
      Good m sig b r (run m sig ci r b st).1 ∧ MemoOK m sig (run m sig ci r b st).2 := by
  have hm0 : 0 < m := by omega
  induction r with
  | empty =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ⟨?_, h0⟩
    cases b
    · exact fun _ h => False.elim h
    · exact fsound_zero _
  | all =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ⟨?_, h0⟩
    cases b
    · exact psound_top hm0 _
    · exact fun _ _ => trivial
  | allchar =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · exact ⟨psound_chars (fun _ h => h) (fun _ => rfl) (fun _ _ _ => rfl), h0⟩
    · exact ⟨fsound_allLen1, h0⟩
  | cls p =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · exact ⟨psound_profCls hm0 hci p, h0⟩
    · exact ⟨fsound_forcedCls hm hci p, h0⟩
  | lit t =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · refine ⟨fun w hw => ?_, h0⟩
      have hw' : w = t := hw
      rw [hw']
      exact has_pbit_self (prof m sig t)
    · exact ⟨fsound_forcedLit hm t, h0⟩
  | concat x y ihx ihy =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · obtain ⟨hx, hx'⟩ := ihx false st0 h0
      have hc := psound_cat hm0 psound_unit hx
      dsimp only
      split
      · rename_i h1
        rw [h1] at hc
        exact ⟨fun _ ⟨u, _, _, hu, _⟩ => (not_of_psound_zero hc u ⟨[], u, rfl, rfl, hu⟩).elim,
          hx'⟩
      · obtain ⟨hy, hy'⟩ := ihy false _ hx'
        exact ⟨(psound_cat hm0 hc hy).mono fun _ ⟨u, v, he, hu, hv⟩ =>
          ⟨u, v, he, ⟨[], u, rfl, rfl, hu⟩, hv⟩, hy'⟩
    · exact ⟨fsound_zero _, h0⟩
  | union x y ihx ihy =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    obtain ⟨hx, hx'⟩ := ihx b st0 h0
    obtain ⟨hy, hy'⟩ := ihy b _ hx'
    refine ⟨?_, hy'⟩
    cases b
    · exact psound_or hx hy
    · exact fsound_or hx hy
  | inter x y ihx ihy =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    obtain ⟨hx, hx'⟩ := ihx b st0 h0
    obtain ⟨hy, hy'⟩ := ihy b _ hx'
    refine ⟨?_, hy'⟩
    cases b
    · exact (psound_and (psound_and (psound_top hm0 fun _ => True) hx) hy).mono
        fun _ ⟨h1, h2⟩ => ⟨⟨trivial, h1⟩, h2⟩
    · have ht : FSound m sig (fun _ => True) (top m) := fun _ _ => trivial
      exact (fsound_and (fsound_and ht hx) hy).mono fun _ ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩
  | diff x y ihx ihy =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · obtain ⟨hx, hx'⟩ := ihx false st0 h0
      obtain ⟨hy, hy'⟩ := ihy true _ hx'
      exact ⟨(psound_and hx (psound_andNot (psound_top hm0 fun _ => True) hy)).mono
        fun _ ⟨h1, h2⟩ => ⟨h1, trivial, h2⟩, hy'⟩
    · exact ⟨fsound_zero _, h0⟩
  | comp x ihx =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · obtain ⟨hx, hx'⟩ := ihx true st0 h0
      exact ⟨(psound_andNot (psound_top hm0 fun _ => True) hx).mono fun _ h => ⟨trivial, h⟩,
        hx'⟩
    · obtain ⟨hx, hx'⟩ := ihx false st0 h0
      exact ⟨fsound_andNot hx, hx'⟩
  | star x ihx =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    dsimp only
    split
    · rename_i hf
      refine ⟨?_, h0⟩
      cases b
      · exact psound_top hm0 _
      · exact fun w _ => ZRE.L_of_isFullSeq hf w
    · obtain ⟨hx, hx'⟩ := ihx b st0 h0
      refine ⟨?_, hx'⟩
      cases b
      · exact psound_star hm0 hx
      · refine (fsound_or hx fsound_unit).mono fun w h => ?_
        rcases h with h | rfl
        · exact starL_single h
        · exact starL.nil
  | plus x ihx =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · obtain ⟨hx, hx'⟩ := ihx false st0 h0
      exact ⟨psound_cat hm0 hx (psound_star hm0 hx), hx'⟩
    · exact ⟨fsound_zero _, h0⟩
  | opt x ihx =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    obtain ⟨hx, hx'⟩ := ihx b st0 h0
    refine ⟨?_, hx'⟩
    cases b
    · exact (psound_or hx psound_unit).mono fun _ h => Or.symm h
    · exact (fsound_or hx fsound_unit).mono fun _ h => Or.symm h
  | loop x lo hi ihx =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · obtain ⟨hx, hx'⟩ := ihx false st0 h0
      exact ⟨psound_loopOpt hm0 hx lo hi, hx'⟩
    · exact ⟨fsound_zero _, h0⟩
  | reverse x =>
    intro b st hst
    rw [run]
    refine memo_sound hm0 hst fun st0 h0 => ?_
    cases b
    · exact ⟨psound_top hm0 _, h0⟩
    · exact ⟨fsound_zero _, h0⟩

/-- `residues_in_pass` is sound: if `w ∈ L(r)`, then bit `#σ(w) mod m` of
the residues is set. The memo tables stay sound, so that the pass can go on
with the next regex. -/
theorem residuesIn_sound {m : Nat} {sig : σ} {ci : α → Option (Bool × Bool)} (hm : 2 ≤ m)
    (hci : ClassInfoSound sig ci) (r : ZRE α σ) {st : St α σ} (hst : MemoOK m sig st) :
    (∀ w, r.L w → (residuesIn m sig ci r st).1.testBit (w.count sig % m) = true) ∧
      MemoOK m sig (residuesIn m sig ci r st).2 := by
  obtain ⟨hg, hok⟩ := run_sound hm hci r false st hst
  exact ⟨fun w hw => testBit_residues_of_has (prof_mem_dom (by omega) sig w) (hg w hw), hok⟩

end RunSound

/-! ## Ranges -/

/-- `is_range` for the range `lo..hi` of character codes: whether it
contains `σ`, and whether it contains another character, as `profiles`
passes them to `prof_chars`. An inverted range is empty. -/
def rangeInfo (lo hi sig : Nat) : Bool × Bool :=
  if hi < lo then (false, false)
  else (decide (lo ≤ sig ∧ sig ≤ hi), decide (lo < hi) || !decide (lo ≤ sig ∧ sig ≤ hi))

theorem rangeInfo_sound {α : Type} [EBA α Nat] {p : α} {lo hi sig : Nat}
    (hp : ∀ c, EBA.models p c = true ↔ lo ≤ c ∧ c ≤ hi) :
    EBA.models p sig = (rangeInfo lo hi sig).1 ∧
      ∀ c, c ≠ sig → EBA.models p c = true → (rangeInfo lo hi sig).2 = true := by
  unfold rangeInfo
  by_cases h : hi < lo
  · rw [ite_eq_left h]
    refine ⟨?_, fun c _ hc => absurd ((hp c).mp hc) (by omega)⟩
    cases hs : EBA.models p sig
    · rfl
    · exact absurd ((hp sig).mp hs) (by omega)
  · rw [ite_eq_right h]
    dsimp only
    refine ⟨?_, fun c hc hmc => ?_⟩
    · rw [Bool.eq_iff_iff, hp, decide_eq_true_eq]
    · have hl := (hp c).mp hmc
      by_cases hs : lo ≤ sig ∧ sig ≤ hi
      · rw [decide_eq_true (by omega : lo < hi), Bool.true_or]
      · rw [decide_eq_false hs, Bool.not_false, Bool.or_true]

end Z3SeqProofs.NSeq.ProfileAbs
