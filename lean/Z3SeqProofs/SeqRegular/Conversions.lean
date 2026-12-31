import Z3SeqProofs.SeqRegular.Prepare

/-
The conversions of `regular_compiler::prepare_conversions`
(`src/ast/simplifiers/seq_regular_simplifier.cpp`) replace each term
`str.to_int s` of the formulas whose string `s` is not a literal and has a
`max_length` of at most one by `ite`s over the digits. `Prepare.lean` covers
the phases before them, and this file the conversions and
`prepare_conversions` as a whole.

The lambda `digit_mask(r, depth)` of `prepare_conversions` gives a mask that
has the digits of the words of the regex `r`: none for `re.none`, the digits
of the literal of `str.to_re` and those between the two letters of a range,
the masks of the arguments of `re.++` and `re.union` joined and those of
`re.inter` intersected, the mask of the body of `re.*`, `re.+`, `re.opt` and
`re.loop`, and all ten for the other regexes. It keeps its masks in the memo
`masks`. The loop that fills `alphabets` goes down through the conjunctions
of the outputs, and for each membership `str.in_re s r` that it meets, it
intersects the alphabet of `s` with the mask of `r`.

The loop that fills `conversions` then visits each subterm of the outputs
once. For a term `str.to_int s` as above, it follows the chain of `str.at`
and `str.substr` from `s` to the strings that they take their letters from,
and intersects the alphabets of the terms on the chain into a mask (the loop
on `root`). It sets `contextual` when the mask leaves out a digit, and pairs
the term with `ite(s = "0", 0, ite(s = "1", 1, …, -1))` over the digits of
the mask (`conversions.insert`). Last, when there are pairs,
`expr_safe_replace` replaces their sources by their targets in each output,
which is then simplified.

A target has the value of its source unless `s` is a digit that the mask
leaves out. This cannot happen when the memberships that the alphabets come
from hold, as the strings on the chain of `s` have the letters of `s`, and
the digits of the words of a regex are in its mask. When the mask has all
the digits, the target has the value of its source outright. So the new
outputs hold exactly when the outputs do, and they keep the values of the
outputs when no mask leaves out a digit, which leaves `contextual` alone:

* When the outputs hold, so do the memberships that the loop that fills
  `alphabets` reaches through their conjunctions, and each target has the
  value of its source.
* When the new outputs hold, so do the memberships with the pairs replaced.
  The replacement keeps the shape of a regex down to the regexes that
  `digit_mask` does not look into (`Skel`), so that the mask of the regex is
  still right (`MaskOk`). It keeps the value of a string when the targets of
  the pairs among its subterms have the values of their sources. This holds
  for all the pairs by well-founded induction on the terms (`KeysOk`,
  `keysOk_all`), as the strings on the chain of a pair are subterms of its
  source.

The file:

* `All2` relates two lists element by element, as `mapM` does
  (`mapM_all2`).
* `VOps` is what the conversions ask of the terms besides `NOps`, `DOps`,
  `SOps` and `POps`. `VOps.Sound` says that it agrees with the values of
  the terms, that the terms are finite (`wf`), and that the oracle `lang`
  gives the language of each regex, also when it is rebuilt with new
  arguments.
* `VOps.digitMask` is `digit_mask`. Its masks are right for the regexes
  with the shapes of theirs (`MaskOk`, `digitMask_sound`).
* `VOps.alphaLoop` is the loop that fills `alphabets`. Its alphabets leave
  out only digits that the masks of the memberships that it reaches
  (`Reach`) leave out (`AlOk`, `alphaLoop_sound`).
* `VOps.chainMask` is the `mask` of the loop on `root`. Its mask leaves out
  only digits that the alphabet of a term on the chain (`Chain`) leaves out
  (`chainMask_sound`).
* `VOps.iteChain` is the target `value` that the loop over the digits
  builds, which has the value of `str.to_int s` when the mask has the digit
  of `s` (`iteChain_val`).
* `VOps.convLoop` is the loop that fills `conversions`, whose pairs are
  right (`PairOk`, `convLoop_pairs`).
* `pair_val` is the argument above for one pair, from the memberships that
  hold in either direction (`hmem_of_holds`, `hmem_of_replaced`), and
  `pair_val_plain` the one for a mask with all the digits.
* `VOps.conversions` is the rest of `prepare_conversions` from the
  declaration of `alphabets` on, and a phase (`conversions_sound`).
* `POps.prepareConversions` is `prepare_conversions`, and a phase
  (`prepareConversions_sound`).

What the model leaves out:

* `tick` and the counter `finite`.
* The maps `masks` and `alphabets` and the set `seen` have the addresses of
  the terms as keys, which are the same exactly for equal terms, as the
  terms are hash-consed. The model keeps the maps as functions and `seen` as
  a list.
* `u.str.max_length` (`seq_util::str::max_length`) is trusted, as in
  `LowerScalar.lean` (`SOps.Sound.maxLen_le`), and `th_rewriter` is the
  oracle `POps.simp`, as in `Prepare.lean`.
* The languages of the regexes, which are the oracle `lang`.
* The loops have no bound in the C++. The model counts their rounds down in
  `fuel`, and the depth of `digit_mask` down from `257` (its `depth > 256`
  budget check), and `none` stands for a `fuel` that is too small, and for
  a throw. `seq_regular_simplifier::reduce` catches the throws of
  `prepare_conversions` and keeps its formulas (its first
  `catch (failure why)`).
* Quantifiers, as in `SafeReplace.lean`.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

open Z3SeqProofs.Str

/-! ## Lists -/

/-- Two lists of the same length whose elements are related pairwise. -/
inductive All2 {α β : Type} (Rel : α → β → Prop) : List α → List β → Prop
  | nil : All2 Rel [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      Rel a b → All2 Rel as bs → All2 Rel (a :: as) (b :: bs)

namespace All2

variable {α β : Type} {Rel : α → β → Prop}

theorem length_eq : ∀ {xs : List α} {ys : List β}, All2 Rel xs ys → ys.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.length_cons, length_eq h]

theorem mem_left : ∀ {xs : List α} {ys : List β} {x : α}, All2 Rel xs ys → x ∈ xs →
    ∃ y ∈ ys, Rel x y
  | _, _, _, .nil, hx => nomatch hx
  | _, _, _, .cons hab h, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := mem_left h hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem mem_right : ∀ {xs : List α} {ys : List β} {y : β}, All2 Rel xs ys → y ∈ ys →
    ∃ x ∈ xs, Rel x y
  | _, _, _, .nil, hy => nomatch hy
  | _, _, _, .cons hab h, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hxy⟩ := mem_right h hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem refl {Rel : α → α → Prop} : ∀ {xs : List α}, (∀ x ∈ xs, Rel x x) → All2 Rel xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self)
      (refl fun y hy => h y (List.mem_cons_of_mem x hy))

theorem imp {Rel' : α → β → Prop} (h : ∀ {x y}, Rel x y → Rel' x y) :
    ∀ {xs : List α} {ys : List β}, All2 Rel xs ys → All2 Rel' xs ys
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h hab) (imp h hl)

theorem cons_inv {a : α} {as : List α} {ys : List β} (h : All2 Rel (a :: as) ys) :
    ∃ b bs, ys = b :: bs ∧ Rel a b ∧ All2 Rel as bs := by
  cases h with
  | cons hab h => exact ⟨_, _, rfl, hab, h⟩

theorem nil_inv {ys : List β} (h : All2 Rel [] ys) : ys = [] := by
  cases h
  rfl

/-- The second list is the first when each element is the only one that is
related to itself. -/
theorem eq_of {Rel : α → α → Prop} : ∀ {xs ys : List α}, All2 Rel xs ys →
    (∀ x ∈ xs, ∀ y, Rel x y → y = x) → ys = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons hab hl, hf => by
    rw [hf _ List.mem_cons_self _ hab, eq_of hl fun x hx => hf x (List.mem_cons_of_mem _ hx)]

end All2

/-- `mapM` in `Option` relates each element to its answer. -/
theorem mapM_all2 {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → All2 (fun x y => f x = some y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | _ :: _, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    exact .cons hy (mapM_all2 hys)

/-- `mapM` with answers that have the values of the elements, as
`CacheSound.mapM_vals`, but only for the elements of the list. -/
theorem mapM_vals_of {E σ Ω : Type} {val : E → Val σ Ω} {f : E → Option E} :
    ∀ {ts xs : List E}, (∀ t ∈ ts, ∀ {r}, f t = some r → val r = val t) →
      ts.mapM f = some xs → xs.map val = ts.map val
  | [], xs, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, xs, hf, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    simp only [List.map_cons, hf t List.mem_cons_self hr,
      mapM_vals_of (fun t' ht' => hf t' (List.mem_cons_of_mem t ht')) hrs]

/-- The letters of `str.substr w i n` are letters of `w`. -/
theorem mem_of_mem_substr {σ : Type} {w : List σ} {i n : Int} {c : σ} (h : c ∈ substr w i n) :
    c ∈ w := by
  unfold substr at h
  split at h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact nomatch h

/-! ## Regexes -/

/-- The operators whose masks `digit_mask` folds over their arguments:
`re.++`, `re.union` and `re.inter`. -/
inductive NaryKind where
  | cat
  | union
  | inter
  deriving DecidableEq

/-- `all_digits` (in `prepare_conversions`): the mask of the ten digits. -/
def allDigits : Nat := (1 <<< 10) - 1

namespace NaryKind

/-- The mask before the arguments (`intersection ? all_digits : 0`). -/
def init : NaryKind → Nat
  | .inter => allDigits
  | _ => 0

/-- The mask with the mask of one more argument (`&=` for `re.inter`, and
`|=` for the others). -/
def join : NaryKind → Nat → Nat → Nat
  | .inter, m, c => m &&& c
  | _, m, c => m ||| c

/-- The words of the operator applied to regexes whose languages are
`lang`. -/
def L {E σ : Type} (lang : E → List σ → Prop) : NaryKind → List E → List σ → Prop
  | .cat, xs, w => ∃ ws, All2 lang xs ws ∧ w = ws.flatten
  | .union, xs, w => ∃ x ∈ xs, lang x w
  | .inter, xs, w => ∀ x ∈ xs, lang x w

end NaryKind

/-- The words of `x*` when `lang x` is the language of `x`: the
concatenations of words of `x`. -/
def StarL {E σ : Type} (lang : E → List σ → Prop) (x : E) (w : List σ) : Prop :=
  ∃ ws : List (List σ), (∀ v ∈ ws, lang x v) ∧ w = ws.flatten

/-- The regexes that `digit_mask` tells apart. -/
inductive ReShape (E σ : Type) where
  /-- `u.re.is_empty`: `re.none`. -/
  | empty
  /-- `re.to_re x` of a string literal `x` with the word `u` (`u.re.is_to_re`
  and `u.str.is_string`). -/
  | toRe (x : E) (u : List σ)
  /-- `re.range x y` of two literals of one letter each, `a` and `b`
  (`u.re.is_range`, with `lo.length() == 1` and `hi.length() == 1`). -/
  | range (x y : E) (a b : σ)
  /-- `re.++`, `re.union` and `re.inter` of the regexes `xs`. -/
  | nary (k : NaryKind) (xs : List E)
  /-- `re.*`, `re.+`, `re.opt` and `re.loop`, whose first argument is the
  regex `x` (`to_app(r)->get_arg(0)`). -/
  | body (x : E)
  /-- The other regexes, whose mask is `all_digits` (the value that `mask`
  starts with). -/
  | other

/-- What the conversions ask of the terms besides `NOps`, `DOps`, `SOps` and
`POps`. -/
structure VOps (E σ : Type) where
  /-- `u.str.is_in_re` (in the loop that fills `alphabets`): the string and
  the regex of `str.in_re s r`. -/
  inRe? : E → Option (E × E)
  /-- The shape of a regex for `digit_mask`. -/
  reView : E → ReShape E σ
  /-- `u.str.is_at` (in the loop on `root`): the sequence and the index of
  `str.at s i`. -/
  at? : E → Option (E × E)
  /-- The code of a letter, which `digit_mask` compares with the codes of
  the digits. -/
  code : σ → Nat
  /-- `m.mk_eq` (the `guard` of a conversion). -/
  mkEq : E → E → E
  /-- `u.str.mk_string` (the `word` of a conversion). -/
  mkStr : List σ → E

/-- The oracles and the builders of `V` agree with the values `val` of the
terms, and `lang` is the language of each regex. The terms are finite
(`wf`). A membership and a regex that are rebuilt with new arguments have
the languages of these arguments where `digit_mask` looks at them
(`inRe_rebuild`, `nary_rebuild` and `body_rebuild`). -/
structure VOps.Sound {E R σ Ω : Type} (V : VOps E σ) (O : NOps E R σ) (D : DOps E R σ)
    (Dg : Digits σ) (val : E → Val σ Ω) (lang : E → List σ → Prop) : Prop where
  wf : WellFounded fun t e => ∃ ts, O.args e = some ts ∧ t ∈ ts
  at_args : ∀ {e s i}, V.at? e = some (s, i) → O.args e = some [s, i]
  at_sort : ∀ {e s i}, V.at? e = some (s, i) → O.isStr e = O.isStr s
  at_val : ∀ {e s i}, V.at? e = some (s, i) → O.isStr s = true →
    (val e).word = strAt (val s).word (val i).num
  extract_args : ∀ {e s b n}, O.view e = .extract s b n → O.args e = some [s, b, n]
  stoi_args : ∀ {e s}, D.stoi? e = some s → O.args e = some [s]
  lit_args : ∀ {x u}, O.lit? x = some u → O.args x = some []
  and_rebuild : ∀ {t ts xs}, O.view t = .and → O.args t = some ts → xs.length = ts.length →
    val (O.rebuild t xs) = .prop (∀ x ∈ xs, (val x).holds)
  inRe_args : ∀ {e s r}, V.inRe? e = some (s, r) → O.args e = some [s, r]
  inRe_sort : ∀ {e s r}, V.inRe? e = some (s, r) → O.isStr s = true
  inRe_rebuild : ∀ {e s r s' r' w}, V.inRe? e = some (s, r) → val s' = .str w →
    val (O.rebuild e [s', r']) = .prop (lang r' w)
  re_int : ∀ {r}, V.reView r ≠ .other → O.isInt r = false
  empty_args : ∀ {r}, V.reView r = .empty → O.args r = some []
  empty_lang : ∀ {r w}, V.reView r = .empty → ¬ lang r w
  toRe_args : ∀ {r x u}, V.reView r = .toRe x u → O.args r = some [x] ∧ O.lit? x = some u
  toRe_lang : ∀ {r x u w}, V.reView r = .toRe x u → lang r w → w = u
  range_args : ∀ {r x y a b}, V.reView r = .range x y a b →
    O.args r = some [x, y] ∧ O.lit? x = some [a] ∧ O.lit? y = some [b]
  range_lang : ∀ {r x y a b w}, V.reView r = .range x y a b → lang r w →
    ∃ c, w = [c] ∧ V.code a ≤ V.code c ∧ V.code c ≤ V.code b
  nary_args : ∀ {r k xs}, V.reView r = .nary k xs → O.args r = some xs
  nary_lang : ∀ {r k xs w}, V.reView r = .nary k xs → lang r w → k.L lang xs w
  nary_rebuild : ∀ {r k xs ys w}, V.reView r = .nary k xs → ys.length = xs.length →
    lang (O.rebuild r ys) w → k.L lang ys w
  body_args : ∀ {r x}, V.reView r = .body x → ∃ rest, O.args r = some (x :: rest)
  body_lang : ∀ {r x w}, V.reView r = .body x → lang r w → StarL lang x w
  body_rebuild : ∀ {r x y rest rest' w}, V.reView r = .body x →
    O.args r = some (x :: rest) → rest'.length = rest.length →
    lang (O.rebuild r (y :: rest')) w → StarL lang y w
  code_digit : ∀ {d}, d < 10 → V.code (Dg.digit d) = 48 + d
  mkEq_val : ∀ x y, val (V.mkEq x y) = .prop (val x = val y)
  mkStr_val : ∀ u, val (V.mkStr u) = .str u

/-! ## Masks -/

theorem testBit_allDigits (d : Nat) : allDigits.testBit d = decide (d < 10) := by
  show ((1 <<< 10) - 1).testBit d = decide (d < 10)
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem testBit_bit (d i : Nat) : (1 <<< d).testBit i = decide (d = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- `mask & (1u << d)` (in the loop over the digits) is zero exactly when the
mask leaves out the digit `d`. -/
theorem and_bit_eq_zero (m d : Nat) : m &&& (1 <<< d) = 0 ↔ m.testBit d = false := by
  constructor
  · intro h
    have := congrArg (fun x => x.testBit d) h
    simpa [Nat.testBit_and, testBit_bit] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, testBit_bit, Nat.zero_testBit]
    by_cases hi : d = i
    · subst hi
      simp [h]
    · simp [hi]

/-- `mask |= 1u << (ch - '0')` for the digits `ch` of the word `u` (the
`str.to_re` case of `digit_mask`). -/
def litMask {σ : Type} (code : σ → Nat) (u : List σ) : Nat :=
  u.foldl (fun m c => if 48 ≤ code c ∧ code c ≤ 57 then m ||| (1 <<< (code c - 48)) else m) 0

/-- `mask |= 1u << d` for the digits `d` from the letter `a` to the letter
`b` (the range case of `digit_mask`). -/
def rangeMask {σ : Type} (code : σ → Nat) (a b : σ) : Nat :=
  (List.range 10).foldl
    (fun m d => if code a ≤ 48 + d ∧ 48 + d ≤ code b then m ||| (1 <<< d) else m) 0

/-- A fold that sets bits keeps the bits that it starts with. -/
theorem foldl_orIf_keep {α : Type} (P : α → Prop) [DecidablePred P] (g : α → Nat) (d : Nat) :
    ∀ (l : List α) (a : Nat), a.testBit d = true →
      (l.foldl (fun m c => if P c then m ||| g c else m) a).testBit d = true
  | [], _, h => h
  | c :: l, a, h => by
    apply foldl_orIf_keep P g d l
    dsimp only
    split
    · rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

/-- A fold that sets bits sets those of each element that passes the
test. -/
theorem foldl_orIf_set {α : Type} (P : α → Prop) [DecidablePred P] (g : α → Nat) (d : Nat) :
    ∀ (l : List α) (a : Nat) (c : α), c ∈ l → P c → (g c).testBit d = true →
      (l.foldl (fun m c => if P c then m ||| g c else m) a).testBit d = true
  | [], _, _, hc, _, _ => nomatch hc
  | c' :: l, a, c, hc, hp, hg => by
    rcases List.mem_cons.mp hc with rfl | hc
    · apply foldl_orIf_keep P g d l
      dsimp only
      split
      · rw [Nat.testBit_or, hg, Bool.or_true]
      · contradiction
    · exact foldl_orIf_set P g d l _ c hc hp hg

theorem litMask_testBit {σ : Type} {code : σ → Nat} {u : List σ} {c : σ} {d : Nat}
    (hc : c ∈ u) (hcode : code c = 48 + d) (hd : d < 10) : (litMask code u).testBit d = true :=
  foldl_orIf_set (fun c => 48 ≤ code c ∧ code c ≤ 57) (fun c => 1 <<< (code c - 48)) d u 0 c
    hc ⟨by omega, by omega⟩ (by simp [hcode])

theorem rangeMask_testBit {σ : Type} {code : σ → Nat} {a b : σ} {d : Nat} (hd : d < 10)
    (ha : code a ≤ 48 + d) (hb : 48 + d ≤ code b) : (rangeMask code a b).testBit d = true :=
  foldl_orIf_set (fun d => code a ≤ 48 + d ∧ 48 + d ≤ code b) (fun d => 1 <<< d) d
    (List.range 10) 0 d (List.mem_range.mpr hd) ⟨ha, hb⟩ (by simp)

namespace NaryKind

theorem join_or {k : NaryKind} (hk : k ≠ .inter) (m c : Nat) : k.join m c = m ||| c := by
  cases k
  · rfl
  · rfl
  · exact absurd rfl hk

theorem foldl_join_keep {k : NaryKind} (hk : k ≠ .inter) (d : Nat) :
    ∀ (ms : List Nat) (a : Nat), a.testBit d = true → (ms.foldl k.join a).testBit d = true
  | [], _, h => h
  | x :: ms, a, h => by
    apply foldl_join_keep hk d ms
    rw [join_or hk, Nat.testBit_or, h, Bool.true_or]

theorem foldl_join_mem {k : NaryKind} (hk : k ≠ .inter) (d : Nat) :
    ∀ (ms : List Nat) (a x : Nat), x ∈ ms → x.testBit d = true →
      (ms.foldl k.join a).testBit d = true
  | [], _, _, hx, _ => nomatch hx
  | y :: ms, a, x, hx, hb => by
    rcases List.mem_cons.mp hx with rfl | hx
    · apply foldl_join_keep hk d ms
      rw [join_or hk, Nat.testBit_or, hb, Bool.or_true]
    · exact foldl_join_mem hk d ms _ x hx hb

theorem foldl_inter (d : Nat) :
    ∀ (ms : List Nat) (a : Nat), a.testBit d = true → (∀ x ∈ ms, x.testBit d = true) →
      (ms.foldl NaryKind.inter.join a).testBit d = true
  | [], _, h, _ => h
  | x :: ms, a, h, hms => by
    apply foldl_inter d ms
    · show (a &&& x).testBit d = true
      rw [Nat.testBit_and, h, hms x List.mem_cons_self, Bool.and_self]
    · exact fun y hy => hms y (List.mem_cons_of_mem x hy)

end NaryKind

/-- The digits of the word `w` are in the mask `m`. -/
def Digs {σ : Type} (Dg : Digits σ) (m : Nat) (w : List σ) : Prop :=
  ∀ c ∈ w, ∀ d, Dg.value? c = some d → m.testBit d = true

theorem digs_allDigits {σ : Type} {Dg : Digits σ} {w : List σ} : Digs Dg allDigits w := by
  intro c _ d hd
  rw [testBit_allDigits]
  exact decide_eq_true ((Dg.value?_iff c d).mp hd).1

theorem Digs.flatten {σ : Type} {Dg : Digits σ} {m : Nat} {ws : List (List σ)}
    (h : ∀ v ∈ ws, Digs Dg m v) : Digs Dg m ws.flatten := by
  intro c hc d hd
  obtain ⟨v, hv, hcv⟩ := List.mem_flatten.mp hc
  exact h v hv c hcv d hd

/-! ## `digit_mask` -/

/-- `r'` is `r` with new arguments, which keep their shapes down to the
regexes that `digit_mask` does not look into. -/
inductive Skel {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) : E → E → Prop
  | refl (r : E) : Skel V O r r
  | other {r : E} (r' : E) : V.reView r = .other → Skel V O r r'
  | nary {r : E} {k : NaryKind} {xs ys : List E} : V.reView r = .nary k xs →
      All2 (Skel V O) xs ys → Skel V O r (O.rebuild r ys)
  | body {r x y : E} {rest rest' : List E} : V.reView r = .body x →
      O.args r = some (x :: rest) → rest'.length = rest.length → Skel V O x y →
      Skel V O r (O.rebuild r (y :: rest'))

/-- The mask `m` of `r` is right: the digits of the words of `r`, and of
each regex that has the shape of `r`, are in `m`. -/
def MaskOk {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) (Dg : Digits σ)
    (lang : E → List σ → Prop) (r : E) (m : Nat) : Prop :=
  ∀ r', Skel V O r r' → ∀ w, lang r' w → Digs Dg m w

/-- The memo `masks` (in `prepare_conversions`) is right. -/
def MemoOk {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) (Dg : Digits σ)
    (lang : E → List σ → Prop) (memo : E → Option Nat) : Prop :=
  ∀ {r m}, memo r = some m → MaskOk V O Dg lang r m

/-- `masks.emplace(r, m)` (`masks.emplace(r, mask)` in `digit_mask`): `m` for
`r`, unless the memo has a mask for `r` already. -/
def memoPut {E : Type} [DecidableEq E] (memo : E → Option Nat) (r : E) (m : Nat) (x : E) :
    Option Nat :=
  if x = r ∧ memo x = none then some m else memo x

namespace VOps

variable {E σ : Type} [DecidableEq E] (V : VOps E σ)

/-- `digit_mask(r, depth)` (the lambda of `prepare_conversions`) with the memo
`masks`, and the depth counted down from `257` in `fuel`: the mask and the
new memo, with `none` for a throw. -/
def digitMask : Nat → (E → Option Nat) → E → Option (Nat × (E → Option Nat))
  | 0, _, _ => none
  | fuel + 1, memo, r =>
    match memo r with
    | some m => some (m, memo)
    | none =>
      let res : Option (Nat × (E → Option Nat)) :=
        match V.reView r with
        | .empty => some (0, memo)
        | .toRe _ u => some (litMask V.code u, memo)
        | .range _ _ a b => some (rangeMask V.code a b, memo)
        | .nary k xs =>
          xs.foldlM (fun acc x => (digitMask fuel acc.2 x).map fun p => (k.join acc.1 p.1, p.2))
            (k.init, memo)
        | .body x => digitMask fuel memo x
        | .other => some (allDigits, memo)
      res.map fun p => (p.1, memoPut p.2 r p.1)

end VOps

section DigitMaskProofs

variable {E R σ Ω : Type} [DecidableEq E] {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ}
  {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop}

theorem MemoOk.put {memo : E → Option Nat} {r : E} {m : Nat} (hm : MemoOk V O Dg lang memo)
    (hr : MaskOk V O Dg lang r m) : MemoOk V O Dg lang (memoPut memo r m) := by
  intro x m' hx
  unfold memoPut at hx
  split at hx
  · rename_i h
    obtain ⟨rfl, _⟩ := h
    cases hx
    exact hr
  · exact hm hx

/-- The loop of `digit_mask` over the arguments of an operator gives the fold
of the masks of the arguments. -/
theorem foldMask_spec {k : NaryKind} {fuel : Nat}
    (hg : ∀ x, ∀ {memo memo' : E → Option Nat} {m : Nat}, MemoOk V O Dg lang memo →
      V.digitMask fuel memo x = some (m, memo') →
        MaskOk V O Dg lang x m ∧ MemoOk V O Dg lang memo') :
    ∀ {xs : List E} {a m : Nat} {memo memo' : E → Option Nat}, MemoOk V O Dg lang memo →
      xs.foldlM (fun acc x => (V.digitMask fuel acc.2 x).map fun p => (k.join acc.1 p.1, p.2))
        (a, memo) = some (m, memo') →
      MemoOk V O Dg lang memo' ∧ ∃ ms, All2 (MaskOk V O Dg lang) xs ms ∧ m = ms.foldl k.join a
  | [], a, m, memo, memo', hm, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, [], .nil, rfl⟩
  | x :: xs, a, m, memo, memo', hm, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', memo1⟩, h1, h⟩ := h
    obtain ⟨⟨mx, memo1'⟩, hx, hp⟩ := Option.map_eq_some_iff.mp h1
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨hmx, hm1⟩ := hg x hm hx
    obtain ⟨hm', ms, hall, rfl⟩ := foldMask_spec hg hm1 h
    exact ⟨hm', mx :: ms, .cons hmx hall, rfl⟩

omit [DecidableEq E] in
/-- The digits of the words of `re.++`, `re.union` and `re.inter` are in the
fold of the masks of their arguments. -/
theorem nary_digs {k : NaryKind} {xs ys : List E} {ms : List Nat} {w : List σ}
    (hms : All2 (MaskOk V O Dg lang) xs ms) (hsk : All2 (Skel V O) xs ys)
    (hL : k.L lang ys w) : Digs Dg (ms.foldl k.join k.init) w := by
  cases k with
  | cat =>
    obtain ⟨ws, hws, rfl⟩ := hL
    apply Digs.flatten
    intro v hv c hc d hd
    obtain ⟨y, hy, hyv⟩ := hws.mem_right hv
    obtain ⟨x, hx, hxy⟩ := hsk.mem_right hy
    obtain ⟨mx, hmx, hok⟩ := hms.mem_left hx
    exact NaryKind.foldl_join_mem (by decide) d ms _ mx hmx (hok y hxy v hyv c hc d hd)
  | union =>
    obtain ⟨y, hy, hyw⟩ := hL
    intro c hc d hd
    obtain ⟨x, hx, hxy⟩ := hsk.mem_right hy
    obtain ⟨mx, hmx, hok⟩ := hms.mem_left hx
    exact NaryKind.foldl_join_mem (by decide) d ms _ mx hmx (hok y hxy w hyw c hc d hd)
  | inter =>
    intro c hc d hd
    apply NaryKind.foldl_inter d ms
    · show allDigits.testBit d = true
      rw [testBit_allDigits]
      exact decide_eq_true ((Dg.value?_iff c d).mp hd).1
    · intro mx hmx
      obtain ⟨x, hx, hok⟩ := hms.mem_right hmx
      obtain ⟨y, hy, hxy⟩ := hsk.mem_left hx
      exact hok y hxy w (hL y hy) c hc d hd

omit [DecidableEq E] in
/-- The digits of the words of `x*` are in the mask of `x`. -/
theorem star_digs {x y : E} {m : Nat} {w : List σ} (hm : MaskOk V O Dg lang x m)
    (hxy : Skel V O x y) (hw : StarL lang y w) : Digs Dg m w := by
  obtain ⟨ws, hws, rfl⟩ := hw
  exact Digs.flatten fun v hv => hm y hxy v (hws v hv)

/-- `digit_mask` gives right masks and keeps its memo right. -/
theorem digitMask_sound (hV : V.Sound O D Dg val lang) :
    ∀ {fuel : Nat} {memo memo' : E → Option Nat} {r : E} {m : Nat}, MemoOk V O Dg lang memo →
      V.digitMask fuel memo r = some (m, memo') →
        MaskOk V O Dg lang r m ∧ MemoOk V O Dg lang memo'
  | 0, _, _, _, _, _, h => by simp [VOps.digitMask] at h
  | fuel + 1, memo, memo', r, m, hm, h => by
    simp only [VOps.digitMask] at h
    split at h
    · rename_i m0 hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm hr, hm⟩
    · obtain ⟨⟨m1, memo1⟩, h1, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have key : MaskOk V O Dg lang r m1 ∧ MemoOk V O Dg lang memo1 := by
        split at h1
        · rename_i hv
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          refine ⟨fun r' hs w hw => ?_, hm⟩
          cases hs with
          | refl => exact absurd hw (hV.empty_lang hv)
          | other _ h' => rw [hv] at h'; cases h'
          | nary h' _ => rw [hv] at h'; cases h'
          | body h' _ _ _ => rw [hv] at h'; cases h'
        · rename_i x u hv
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          refine ⟨fun r' hs w hw => ?_, hm⟩
          cases hs with
          | refl =>
            obtain rfl := hV.toRe_lang hv hw
            intro c hc d hd
            obtain ⟨hd10, rfl⟩ := (Dg.value?_iff c d).mp hd
            exact litMask_testBit hc (hV.code_digit hd10) hd10
          | other _ h' => rw [hv] at h'; cases h'
          | nary h' _ => rw [hv] at h'; cases h'
          | body h' _ _ _ => rw [hv] at h'; cases h'
        · rename_i x y a b hv
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          refine ⟨fun r' hs w hw => ?_, hm⟩
          cases hs with
          | refl =>
            obtain ⟨c, rfl, hac, hcb⟩ := hV.range_lang hv hw
            intro c' hc' d hd
            obtain rfl := List.mem_singleton.mp hc'
            obtain ⟨hd10, rfl⟩ := (Dg.value?_iff _ d).mp hd
            rw [hV.code_digit hd10] at hac hcb
            exact rangeMask_testBit hd10 hac hcb
          | other _ h' => rw [hv] at h'; cases h'
          | nary h' _ => rw [hv] at h'; cases h'
          | body h' _ _ _ => rw [hv] at h'; cases h'
        · rename_i k xs hv
          obtain ⟨hm1, ms, hms, rfl⟩ :=
            foldMask_spec (fun x _ _ _ hm' hx => digitMask_sound hV hm' hx) hm h1
          refine ⟨fun r' hs w hw => ?_, hm1⟩
          cases hs with
          | refl =>
            exact nary_digs hms (All2.refl fun x _ => Skel.refl x) (hV.nary_lang hv hw)
          | other _ h' => rw [hv] at h'; cases h'
          | nary h' hall =>
            rw [hv] at h'
            cases h'
            exact nary_digs hms hall (hV.nary_rebuild hv hall.length_eq hw)
          | body h' _ _ _ => rw [hv] at h'; cases h'
        · rename_i x hv
          obtain ⟨hmx, hm1⟩ := digitMask_sound hV hm h1
          refine ⟨fun r' hs w hw => ?_, hm1⟩
          cases hs with
          | refl => exact star_digs hmx (Skel.refl x) (hV.body_lang hv hw)
          | other _ h' => rw [hv] at h'; cases h'
          | nary h' _ => rw [hv] at h'; cases h'
          | body h' ha hl hxy =>
            rw [hv] at h'
            cases h'
            exact star_digs hmx hxy (hV.body_rebuild hv ha hl hw)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨fun _ _ _ _ => digs_allDigits, hm⟩
      obtain ⟨hk1, hk2⟩ := key
      exact ⟨hk1, MemoOk.put hk2 hk1⟩

end DigitMaskProofs

/-! ## Subterms -/

/-- `t` is a subterm of `e`. -/
inductive Within {E R σ : Type} (O : NOps E R σ) (t : E) : E → Prop
  | refl : Within O t t
  | arg {e a : E} {ts : List E} : O.args e = some ts → a ∈ ts → Within O t a → Within O t e

theorem Within.trans {E R σ : Type} {O : NOps E R σ} {t a e : E} (h₁ : Within O t a)
    (h₂ : Within O a e) : Within O t e := by
  induction h₂ with
  | refl => exact h₁
  | arg hts ha _ ih => exact .arg hts ha ih

/-- The targets of the cache `keys` for the subterms of `e` have the values
of their sources. -/
def KeysOk {E R σ Ω : Type} (O : NOps E R σ) (val : E → Val σ Ω) (keys : E → Option E)
    (e : E) : Prop :=
  ∀ t, Within O t e → ∀ {d}, keys t = some d → val d = val t

namespace NOps

section ReplaceLemmas

variable {E R σ : Type} [DecidableEq E] {O : NOps E R σ} {keys : E → Option E}

/-- The answer of the loop of `expr_safe_replace` for an application that is
not in the cache: the term rebuilt with the answers of its arguments, or the
term itself when these are its arguments. -/
theorem replaceGo_app {fuel : Nat} {e r : E} {ts : List E} (hk : keys e = none)
    (hts : O.args e = some ts) (h : O.replaceGo keys (fuel + 1) e = some r) :
    ∃ xs, All2 (fun t x => O.replaceGo keys fuel t = some x) ts xs ∧
      r = if xs = ts then e else O.rebuild e xs := by
  simp only [replaceGo, hk, hts] at h
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨xs, mapM_all2 hxs, rfl⟩

/-- A term that is not in the cache, and whose arguments are their own
answers, is its own answer. -/
theorem replaceGo_fixed {fuel : Nat} {e r : E} {ts : List E} (hk : keys e = none)
    (hts : O.args e = some ts)
    (hf : ∀ t ∈ ts, ∀ {t'}, O.replaceGo keys fuel t = some t' → t' = t)
    (h : O.replaceGo keys (fuel + 1) e = some r) : r = e := by
  obtain ⟨xs, hall, rfl⟩ := replaceGo_app hk hts h
  rw [hall.eq_of fun t ht t' h' => hf t ht h']
  simp

omit [DecidableEq E] in
/-- A cache that only has integers has no answer for the other terms. -/
theorem keys_none (hint : ∀ {e d}, keys e = some d → O.isInt e = true) {x : E}
    (hx : O.isInt x = false) : keys x = none := by
  cases h : keys x with
  | none => rfl
  | some d => rw [hint h] at hx; cases hx

end ReplaceLemmas

section ReplaceProofs

variable {E R σ Ω : Type} [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω}

/-- A string is not an integer. -/
theorem isInt_false_of_str (hO : O.Sound A val) {x : E} (hx : O.isStr x = true) :
    O.isInt x = false := by
  cases h : O.isInt x
  · rfl
  · have := (hO.int_val h).symm.trans (hO.str_val hx)
    cases this

/-- A formula is not an integer. -/
theorem isInt_false_of_prop (hO : O.Sound A val) {x : E} {p : Prop} (hx : val x = .prop p) :
    O.isInt x = false := by
  cases h : O.isInt x
  · rfl
  · have := (hO.int_val h).symm.trans hx
    cases this

variable [DecidableEq E] {keys : E → Option E}

/-- `replaceGo_val`, with targets that have the values of their sources only
for the subterms of the term. -/
theorem replaceGo_val_within (hO : O.Sound A val) :
    ∀ {fuel : Nat} {e r : E}, KeysOk O val keys e → O.replaceGo keys fuel e = some r →
      val r = val e
  | 0, _, _, _, h => by simp [replaceGo] at h
  | fuel + 1, e, r, hk, h => by
    simp only [replaceGo] at h
    split at h
    · rename_i d hd
      obtain rfl := Option.some.inj h
      exact hk e .refl hd
    · split at h
      · obtain rfl := Option.some.inj h
        rfl
      · rename_i ts hts
        obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
        split
        · rfl
        · exact hO.rebuild_val hts (mapM_vals_of (fun t ht _ hr =>
            replaceGo_val_within hO (fun t' ht' _ hd => hk t' (.arg hts ht ht') hd) hr) hxs)

end ReplaceProofs

end NOps

/-! ## The regexes after the replacement -/

section SkelProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {V : VOps E σ} {O : NOps E R σ}
  {D : DOps E R σ} {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω}
  {lang : E → List σ → Prop} {keys : E → Option E}

/-- A literal is its own answer when the cache only has integers. -/
theorem replaceGo_lit (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hint : ∀ {e d}, keys e = some d → O.isInt e = true) {fuel : Nat} {x x' : E}
    {u : List σ} (hx : O.lit? x = some u) (h : O.replaceGo keys fuel x = some x') : x' = x := by
  cases fuel with
  | zero => simp [NOps.replaceGo] at h
  | succ fuel =>
    exact NOps.replaceGo_fixed
      (NOps.keys_none hint (NOps.isInt_false_of_str hO (hO.lit_val hx).1)) (hV.lit_args hx)
      (fun _ ht => nomatch ht) h

/-- When the cache only has integers, the answer of a regex has its shape
down to the regexes that `digit_mask` does not look into. -/
theorem replaceGo_skel (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hint : ∀ {e d}, keys e = some d → O.isInt e = true) :
    ∀ {fuel : Nat} {r r' : E}, O.replaceGo keys fuel r = some r' → Skel V O r r'
  | 0, _, _, h => by simp [NOps.replaceGo] at h
  | fuel + 1, r, r', h => by
    by_cases ho : V.reView r = .other
    · exact .other r' ho
    have hk := NOps.keys_none hint (hV.re_int ho)
    cases hv : V.reView r with
    | empty =>
      rw [NOps.replaceGo_fixed hk (hV.empty_args hv) (fun _ ht => nomatch ht) h]
      exact .refl r
    | toRe x u =>
      obtain ⟨hargs, hx⟩ := hV.toRe_args hv
      have hf : ∀ t ∈ [x], ∀ {t'}, O.replaceGo keys fuel t = some t' → t' = t := by
        intro t ht t' h'
        rw [List.mem_singleton.mp ht] at h' ⊢
        exact replaceGo_lit hV hO hint hx h'
      rw [NOps.replaceGo_fixed hk hargs hf h]
      exact .refl r
    | range x y a b =>
      obtain ⟨hargs, hx, hy⟩ := hV.range_args hv
      have hf : ∀ t ∈ [x, y], ∀ {t'}, O.replaceGo keys fuel t = some t' → t' = t := by
        intro t ht t' h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact replaceGo_lit hV hO hint hx h'
        · exact replaceGo_lit hV hO hint hy h'
      rw [NOps.replaceGo_fixed hk hargs hf h]
      exact .refl r
    | nary k xs =>
      obtain ⟨ys, hall, rfl⟩ := NOps.replaceGo_app hk (hV.nary_args hv) h
      split
      · exact .refl r
      · exact .nary hv (hall.imp fun h' => replaceGo_skel hV hO hint h')
    | body x =>
      obtain ⟨rest, hargs⟩ := hV.body_args hv
      obtain ⟨ys, hall, rfl⟩ := NOps.replaceGo_app hk hargs h
      obtain ⟨y, rest', rfl, hxy, hrest⟩ := hall.cons_inv
      split
      · exact .refl r
      · exact .body hv hargs hrest.length_eq (replaceGo_skel hV hO hint hxy)
    | other => exact absurd hv ho

end SkelProofs

/-! ## Alphabets -/

/-- The formulas that the loop that fills `alphabets` reaches from the
formulas `F`: these, and the arguments of the conjunctions that it
reaches. -/
inductive Reach {E R σ : Type} (O : NOps E R σ) (F : List E) : E → Prop
  | top {f : E} : f ∈ F → Reach O F f
  | arg {e t : E} {ts : List E} : Reach O F e → O.view e = .and → O.args e = some ts →
      t ∈ ts → Reach O F t

/-- `alphabets.emplace(s, mask)`, and `it->second &= mask` when `s` has an
alphabet already. -/
def alInsert {E : Type} [DecidableEq E] (al : E → Option Nat) (s : E) (m : Nat) (x : E) :
    Option Nat :=
  if x = s then some ((al s).elim m (· &&& m)) else al x

/-- The alphabets `al` are right: a digit that the alphabet of `x` leaves out
is left out by the mask of the regex `r` of a membership `str.in_re x r` that
the loop reaches. -/
def AlOk {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) (Dg : Digits σ)
    (lang : E → List σ → Prop) (F : List E) (al : E → Option Nat) : Prop :=
  ∀ {x a d}, al x = some a → a.testBit d = false →
    ∃ f r m, Reach O F f ∧ V.inRe? f = some (x, r) ∧ MaskOk V O Dg lang r m ∧
      m.testBit d = false

namespace VOps

variable {E R σ : Type} [DecidableEq E] (V : VOps E σ) (O : NOps E R σ)

/-- The loop that fills `alphabets`, with the memo `masks` and the alphabets
`al`, from the stack `todo` whose top is its head, and with its rounds
counted down in `fuel`: the alphabets, with `none` for a throw. -/
def alphaLoop : Nat → (E → Option Nat) → (E → Option Nat) → List E → Option (E → Option Nat)
  | _, _, al, [] => some al
  | 0, _, _, _ :: _ => none
  | fuel + 1, memo, al, e :: todo =>
    match O.view e with
    | .and => alphaLoop fuel memo al (((O.args e).getD []).reverse ++ todo)
    | _ =>
      match V.inRe? e with
      | none => alphaLoop fuel memo al todo
      | some (s, r) =>
        (V.digitMask 257 memo r).bind fun p => alphaLoop fuel p.2 (alInsert al s p.1) todo

end VOps

section AlphaProofs

variable {E R σ Ω : Type} [DecidableEq E] {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ}
  {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop} {F : List E}

omit [DecidableEq E] in
theorem AlOk.empty : AlOk V O Dg lang F fun _ => none := fun h => nomatch h

theorem AlOk.insert {al : E → Option Nat} {f s r : E} {m : Nat}
    (hal : AlOk V O Dg lang F al) (hf : Reach O F f) (hsr : V.inRe? f = some (s, r))
    (hm : MaskOk V O Dg lang r m) : AlOk V O Dg lang F (alInsert al s m) := by
  intro x a d hx hd
  unfold alInsert at hx
  split at hx
  · rename_i hxs
    subst hxs
    cases hs : al x with
    | none =>
      rw [hs] at hx
      obtain rfl := Option.some.inj hx
      exact ⟨f, r, m, hf, hsr, hm, hd⟩
    | some a0 =>
      rw [hs] at hx
      obtain rfl := Option.some.inj hx
      have hd' : (a0 &&& m).testBit d = false := hd
      rw [Nat.testBit_and, Bool.and_eq_false_iff] at hd'
      rcases hd' with hd' | hd'
      · exact hal hs hd'
      · exact ⟨f, r, m, hf, hsr, hm, hd'⟩
  · exact hal hx hd

/-- The loop that fills `alphabets` gives right alphabets. -/
theorem alphaLoop_sound (hV : V.Sound O D Dg val lang) :
    ∀ {fuel : Nat} {memo al al' : E → Option Nat} {todo : List E}, MemoOk V O Dg lang memo →
      AlOk V O Dg lang F al → (∀ e ∈ todo, Reach O F e) →
      V.alphaLoop O fuel memo al todo = some al' → AlOk V O Dg lang F al'
  | _, _, _, _, [], _, hal, _, h => by
    simp only [VOps.alphaLoop, Option.some.injEq] at h
    subst h
    exact hal
  | 0, _, _, _, _ :: _, _, _, _, h => by simp [VOps.alphaLoop] at h
  | fuel + 1, memo, al, al', e :: todo, hm, hal, hr, h => by
    have hr' : ∀ t ∈ todo, Reach O F t := fun t ht => hr t (List.mem_cons_of_mem e ht)
    simp only [VOps.alphaLoop] at h
    split at h
    · rename_i hv
      refine alphaLoop_sound hV hm hal (fun t ht => ?_) h
      rcases List.mem_append.mp ht with ht | ht
      · cases hargs : O.args e with
        | none => simp [hargs] at ht
        | some ts =>
          rw [hargs, Option.getD_some, List.mem_reverse] at ht
          exact .arg (hr e List.mem_cons_self) hv hargs ht
      · exact hr' t ht
    · split at h
      · exact alphaLoop_sound hV hm hal hr' h
      · rename_i s r hsr
        obtain ⟨⟨m, memo'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hmr, hm'⟩ := digitMask_sound hV hm hp
        exact alphaLoop_sound hV hm' (AlOk.insert hal (hr e List.mem_cons_self) hsr hmr) hr' h

end AlphaProofs

/-! ## Chains -/

namespace VOps

variable {E R σ : Type} (V : VOps E σ) (O : NOps E R σ)

/-- A step of the loop on `root` (`root = parent`): the sequence `s` of
`str.at s i` and of `str.substr s b n`. -/
def parent? (x : E) : Option E :=
  match V.at? x with
  | some (p, _) => some p
  | none =>
    match O.view x with
    | .extract p _ _ => some p
    | _ => none

/-- The mask of the chain (the loop on `root`) from the term `x` and the mask
`acc`, with the rounds of the loop counted down in `fuel`: the mask with the
alphabets of `x` and of the terms that the steps reach from it, and `none`
for a `fuel` that is too small. -/
def chainMask (al : E → Option Nat) : Nat → E → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, x, acc =>
    match V.parent? O x with
    | some p => chainMask al fuel p ((al x).elim acc (acc &&& ·))
    | none => some ((al x).elim acc (acc &&& ·))

end VOps

/-- The terms that the steps of `VOps.parent?` reach from `x`. -/
inductive Chain {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) : E → E → Prop
  | refl (x : E) : Chain V O x x
  | step {x p y : E} : V.parent? O x = some p → Chain V O p y → Chain V O x y

section ChainProofs

variable {E R σ Ω : Type} {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ} {A : ReAlg R σ}
  {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop}

/-- A digit that the mask of `chainMask` leaves out is left out by the mask
that it starts from, or by the alphabet of a term on the chain. -/
theorem chainMask_sound {al : E → Option Nat} {d : Nat} :
    ∀ {fuel : Nat} {x : E} {acc m : Nat}, V.chainMask O al fuel x acc = some m →
      m.testBit d = false →
        acc.testBit d = false ∨ ∃ y a, Chain V O x y ∧ al y = some a ∧ a.testBit d = false
  | 0, _, _, _, h, _ => by simp [VOps.chainMask] at h
  | fuel + 1, x, acc, m, h, hm => by
    have hacc : ((al x).elim acc (acc &&& ·)).testBit d = false →
        acc.testBit d = false ∨ ∃ y a, Chain V O x y ∧ al y = some a ∧ a.testBit d = false := by
      intro h'
      cases hx : al x with
      | none =>
        rw [hx] at h'
        exact .inl h'
      | some a =>
        rw [hx] at h'
        have h'' : (acc &&& a).testBit d = false := h'
        rw [Nat.testBit_and, Bool.and_eq_false_iff] at h''
        rcases h'' with h'' | h''
        · exact .inl h''
        · exact .inr ⟨x, a, .refl x, hx, h''⟩
    simp only [VOps.chainMask] at h
    split at h
    · rename_i p hp
      rcases chainMask_sound h hm with h' | ⟨y, a, hc, hy, ha⟩
      · exact hacc h'
      · exact .inr ⟨y, a, .step hp hc, hy, ha⟩
    · obtain rfl := Option.some.inj h
      exact hacc hm

/-- The step of a chain is an argument of the term. -/
theorem parent_args (hV : V.Sound O D Dg val lang) {x p : E} (h : V.parent? O x = some p) :
    ∃ ts, O.args x = some ts ∧ p ∈ ts := by
  unfold VOps.parent? at h
  split at h
  · rename_i p' i hat
    obtain rfl := Option.some.inj h
    exact ⟨_, hV.at_args hat, List.mem_cons_self⟩
  · split at h
    · rename_i p' b n hv
      obtain rfl := Option.some.inj h
      exact ⟨_, hV.extract_args hv, List.mem_cons_self⟩
    · cases h

/-- A chain goes down through the arguments of the terms. -/
theorem Chain.within (hV : V.Sound O D Dg val lang) {x y : E} (h : Chain V O x y) :
    Within O y x := by
  induction h with
  | refl => exact .refl
  | step hp _ ih =>
    obtain ⟨ts, hts, hmem⟩ := parent_args hV hp
    exact .arg hts hmem ih

variable [DecidableEq σ]

/-- The letters of `str.at s i` and of `str.substr s b n` are letters of
`s`. -/
theorem parent_word (hV : V.Sound O D Dg val lang) (hO : O.Sound A val) {x p : E}
    (h : V.parent? O x = some p) (hx : O.isStr x = true) :
    O.isStr p = true ∧ ∀ c ∈ (val x).word, c ∈ (val p).word := by
  unfold VOps.parent? at h
  split at h
  · rename_i p' i hat
    obtain rfl := Option.some.inj h
    have hp : O.isStr p' = true := (hV.at_sort hat).symm.trans hx
    refine ⟨hp, fun c hc => ?_⟩
    rw [hV.at_val hat hp] at hc
    exact mem_of_mem_substr hc
  · split at h
    · rename_i p' b n hv
      obtain rfl := Option.some.inj h
      have hp : O.isStr p' = true := (hO.extract_sort hv).2.2.symm.trans hx
      refine ⟨hp, fun c hc => ?_⟩
      rw [hO.extract_val hv hp] at hc
      exact mem_of_mem_substr hc
    · cases h

/-- The letters of a string are letters of the terms on its chain. -/
theorem Chain.word (hV : V.Sound O D Dg val lang) (hO : O.Sound A val) {x y : E}
    (h : Chain V O x y) : O.isStr x = true → ∀ c ∈ (val x).word, c ∈ (val y).word := by
  induction h with
  | refl => exact fun _ _ hc => hc
  | step hp _ ih =>
    intro hx c hc
    obtain ⟨hps, hsub⟩ := parent_word hV hO hp hx
    exact ih hps c (hsub c hc)

end ChainProofs

/-! ## The values of the conversions -/

namespace Digits

variable {σ : Type} {Dg : Digits σ}

/-- Two digits with the same letter are the same. -/
theorem digit_inj {a b : Nat} (ha : a < 10) (hb : b < 10) (h : Dg.digit a = Dg.digit b) :
    a = b := by
  have h1 : Dg.value? (Dg.digit a) = some a := (Dg.value?_iff _ _).mpr ⟨ha, rfl⟩
  have h2 : Dg.value? (Dg.digit b) = some b := (Dg.value?_iff _ _).mpr ⟨hb, rfl⟩
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-- `str.to_int` of the letter of a digit is the digit. -/
theorem toInt_digit {d : Nat} (hd : d < 10) : Dg.toInt [Dg.digit d] = d := by
  have h := toInt_map (Dg := Dg) (dig_cons.mpr ⟨hd, dig_nil⟩) (List.cons_ne_nil d [])
  simpa [decVal] using h

/-- `str.to_int` of a letter that is not a digit is `-1`. -/
theorem toInt_single_none {c : σ} (hc : Dg.value? c = none) : Dg.toInt [c] = -1 := by
  have hm : [c].mapM Dg.value? = none := by simp [List.mapM_cons, hc]
  simp only [toInt, hm]

end Digits

/-- A value that is a formula is the formula of its truth. -/
theorem Val.eq_prop_holds {σ Ω : Type} {x : Val σ Ω} {p : Prop} (h : x = .prop p) :
    x = .prop x.holds := by
  subst h
  rfl

namespace VOps

variable {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) (S : SOps E) (Dg : Digits σ)

/-- A round of the loop over the digits on the value `v`: `ite(s = "d", d, v)`
when the mask `m` has the digit `d`, and `v` when it does not. -/
def iteStep (s : E) (m d : Nat) (v : E) : E :=
  if m &&& (1 <<< d) = 0 then v else S.mkIte (V.mkEq s (V.mkStr [Dg.digit d])) (O.mkNum d) v

/-- The `value` of a conversion for the string `s` and the mask `m`: the
rounds for `d = 9, …, 0` from `-1`, so that the round for `0` is the
outermost. -/
def iteChain (s : E) (m : Nat) : E :=
  (List.range 10).foldr (V.iteStep O S Dg s m) (O.mkNum (-1))

end VOps

section IteProofs

variable {E R σ Ω : Type} {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ} {S : SOps E}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop}
  {vlen : Val σ Ω → Nat}

/-- The guard `s = "d"` (`m.mk_eq(s, word)`) is a formula. -/
theorem guard_val (hV : V.Sound O D Dg val lang) (s : E) (u : List σ) :
    val (V.mkEq s (V.mkStr u)) = .prop (val s = .str u) := by
  rw [hV.mkEq_val, hV.mkStr_val]

/-- A round for a digit whose letter is not the string keeps the value. -/
theorem iteStep_miss (hV : V.Sound O D Dg val lang) (hS : S.Sound O val vlen) {s v : E}
    {m d : Nat} (hs : val s ≠ .str [Dg.digit d]) :
    val (V.iteStep O S Dg s m d v) = val v := by
  unfold VOps.iteStep
  split
  · rfl
  · have hg := guard_val hV s [Dg.digit d]
    exact (hS.mkIte_val (Val.eq_prop_holds hg)).2 (by rw [hg]; exact hs)

/-- Rounds for digits whose letters are not the string keep the value. -/
theorem iteFold_miss (hV : V.Sound O D Dg val lang) (hS : S.Sound O val vlen) {s v : E}
    {m : Nat} : ∀ {l : List Nat}, (∀ d ∈ l, val s ≠ .str [Dg.digit d]) →
      val (l.foldr (V.iteStep O S Dg s m) v) = val v
  | [], _ => rfl
  | d :: l, hs => by
    rw [List.foldr_cons, iteStep_miss hV hS (hs d List.mem_cons_self),
      iteFold_miss hV hS fun x hx => hs x (List.mem_cons_of_mem d hx)]

variable [DecidableEq σ]

/-- The round for the digit of the string gives the digit when the mask has
it. -/
theorem iteStep_hit (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hS : S.Sound O val vlen) {s v : E} {m d : Nat} (hb : m.testBit d = true)
    (hs : val s = .str [Dg.digit d]) : val (V.iteStep O S Dg s m d v) = .int d := by
  unfold VOps.iteStep
  split
  · rename_i h0
    rw [(and_bit_eq_zero m d).mp h0] at hb
    cases hb
  · have hg := guard_val hV s [Dg.digit d]
    have hc : (val (V.mkEq s (V.mkStr [Dg.digit d]))).holds := by
      rw [hg]
      exact hs
    rw [(hS.mkIte_val (Val.eq_prop_holds hg)).1 hc, (hO.mkNum_val _).2]

/-- The rounds give the digit of the string when the mask has it. -/
theorem iteFold_hit (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hS : S.Sound O val vlen) {s v : E} {m dd : Nat} (hdd : dd < 10)
    (hs : val s = .str [Dg.digit dd]) (hb : m.testBit dd = true) :
    ∀ {l : List Nat}, (∀ d ∈ l, d < 10) → dd ∈ l →
      val (l.foldr (V.iteStep O S Dg s m) v) = .int dd
  | [], _, hmem => nomatch hmem
  | d :: l, hl, hmem => by
    rw [List.foldr_cons]
    by_cases hd : d = dd
    · rw [hd]
      exact iteStep_hit hV hO hS hb hs
    · have hne : val s ≠ .str [Dg.digit d] := by
        rw [hs]
        intro h
        injection h with h
        injection h with h
        exact hd (Digits.digit_inj hdd (hl d List.mem_cons_self) h).symm
      rw [iteStep_miss hV hS hne]
      exact iteFold_hit hV hO hS hdd hs hb (fun x hx => hl x (List.mem_cons_of_mem d hx))
        ((List.mem_cons.mp hmem).resolve_left (Ne.symm hd))

/-- The `value` of a conversion is `str.to_int s` when `s` has at most one
letter, and the mask has the digit of `s` when `s` is a digit. -/
theorem iteChain_val (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (hS : S.Sound O val vlen) {e s : E} {m : Nat}
    (hs : D.stoi? e = some s) (hlen : S.maxLen s ≤ 1)
    (hbit : ∀ d, d < 10 → (val s).word = [Dg.digit d] → m.testBit d = true) :
    val (V.iteChain O S Dg s m) = val e := by
  obtain ⟨hstr, hnum⟩ := hD.stoi_val hs
  have he : val e = .int (Dg.toInt (val s).word) := by
    rw [hO.int_val (hD.stoi_int hs), hnum]
  have hwl : (val s).word.length ≤ 1 := by
    have h1 := hS.maxLen_le s
    have h2 := lt_uintMax
    have h3 := hS.vlen_of_str hO hstr
    have h4 := h1.2 (by omega)
    omega
  have hsv := hO.str_val hstr
  rw [he]
  unfold VOps.iteChain
  cases hw : (val s).word with
  | nil =>
    have hmiss : ∀ d ∈ List.range 10, val s ≠ .str [Dg.digit d] := by
      intro d _ h'
      rw [h'] at hw
      simp [Val.word] at hw
    rw [iteFold_miss hV hS hmiss, (hO.mkNum_val _).2, Digits.toInt_nil]
  | cons c rest =>
    cases rest with
    | nil =>
      cases hc : Dg.value? c with
      | none =>
        have hmiss : ∀ d ∈ List.range 10, val s ≠ .str [Dg.digit d] := by
          intro d hd h'
          rw [h'] at hw
          simp [Val.word] at hw
          have h3 : Dg.value? c = some d :=
            (Dg.value?_iff c d).mpr ⟨List.mem_range.mp hd, hw⟩
          rw [hc] at h3
          cases h3
        rw [iteFold_miss hV hS hmiss, (hO.mkNum_val _).2, Digits.toInt_single_none hc]
      | some d =>
        obtain ⟨hd, rfl⟩ := (Dg.value?_iff c d).mp hc
        have hs' : val s = .str [Dg.digit d] := by rw [hsv, hw]
        rw [iteFold_hit hV hO hS hd hs' (hbit d hd hw) (fun x hx => List.mem_range.mp hx)
          (List.mem_range.mpr hd), Digits.toInt_digit hd]
    | cons c' rest' =>
      rw [hw] at hwl
      simp only [List.length_cons] at hwl
      omega

end IteProofs

/-! ## The conversions -/

namespace VOps

variable {E R σ : Type} [DecidableEq E] (V : VOps E σ) (O : NOps E R σ) (D : DOps E R σ)
  (S : SOps E) (Dg : Digits σ)

/-- The loop that fills `conversions`, with the alphabets `al`, from the
stack `todo` whose top is its head, the terms `seen` that it has visited, the
pairs `subs` of `conversions` so far, and `ctx` for `contextual`. Its rounds
are counted down in `fuel`, and those of each chain in `cf`. The pairs and
`contextual`, with `none` for a `fuel` or a `cf` that is too small. -/
def convLoop (al : E → Option Nat) (cf : Nat) :
    Nat → List E → List E → List (E × E) → Bool → Option (List (E × E) × Bool)
  | _, [], _, subs, ctx => some (subs, ctx)
  | 0, _ :: _, _, _, _ => none
  | fuel + 1, e :: todo, seen, subs, ctx =>
    if e ∈ seen then convLoop al cf fuel todo seen subs ctx
    else
      let todo' := ((O.args e).getD []).reverse ++ todo
      match D.stoi? e with
      | some s =>
        if (O.lit? s).isNone ∧ S.maxLen s ≤ 1 then
          (V.chainMask O al cf s allDigits).bind fun m =>
            convLoop al cf fuel todo' (e :: seen) (subs ++ [(e, V.iteChain O S Dg s m)])
              (ctx || m != allDigits)
        else convLoop al cf fuel todo' (e :: seen) subs ctx
      | none => convLoop al cf fuel todo' (e :: seen) subs ctx

end VOps

/-- The pair `(e, d)` of `conversions` is right for the alphabets `al`: `e`
is `str.to_int s` for a string `s` of at most one letter, and `d` is the
`value` of a conversion for `s` and a mask `m` that leaves out only digits
that the alphabet of a term on the chain of `s` leaves out. The mask is
`all_digits` when `contextual` (`ctx`) is `false`. -/
def PairOk {E R σ : Type} (V : VOps E σ) (O : NOps E R σ) (D : DOps E R σ) (S : SOps E)
    (Dg : Digits σ) (al : E → Option Nat) (ctx : Bool) (e d : E) : Prop :=
  ∃ s m, D.stoi? e = some s ∧ S.maxLen s ≤ 1 ∧ d = V.iteChain O S Dg s m ∧
    (∀ dd, dd < 10 → m.testBit dd = false →
      ∃ y a, Chain V O s y ∧ al y = some a ∧ a.testBit dd = false) ∧
    (ctx = false → m = allDigits)

/-- A pair stays right when `contextual` is set. -/
theorem PairOk.mono {E R σ : Type} {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ}
    {S : SOps E} {Dg : Digits σ} {al : E → Option Nat} {ctx ctx' : Bool} {e d : E}
    (hc : ctx' = false → ctx = false) (h : PairOk V O D S Dg al ctx e d) :
    PairOk V O D S Dg al ctx' e d := by
  obtain ⟨s, m, hs, hlen, hd, hch, hall⟩ := h
  exact ⟨s, m, hs, hlen, hd, hch, fun h' => hall (hc h')⟩

section ConvLoopProofs

variable {E R σ : Type} [DecidableEq E] {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ}
  {S : SOps E} {Dg : Digits σ} {al : E → Option Nat} {cf : Nat}

/-- The loop that fills `conversions` gives right pairs, and sets
`contextual` only when a mask leaves out a digit. -/
theorem convLoop_pairs :
    ∀ {fuel : Nat} {todo seen : List E} {subs subs' : List (E × E)} {ctx ctx' : Bool},
      (∀ p ∈ subs, PairOk V O D S Dg al ctx p.1 p.2) →
      V.convLoop O D S Dg al cf fuel todo seen subs ctx = some (subs', ctx') →
      (ctx' = false → ctx = false) ∧ ∀ p ∈ subs', PairOk V O D S Dg al ctx' p.1 p.2
  | _, [], _, _, _, _, _, hp, h => by
    simp only [VOps.convLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, hp⟩
  | 0, _ :: _, _, _, _, _, _, _, h => by simp [VOps.convLoop] at h
  | fuel + 1, e :: todo, seen, subs, subs', ctx, ctx', hp, h => by
    simp only [VOps.convLoop] at h
    split at h
    · exact convLoop_pairs hp h
    · split at h
      · rename_i s hs
        split at h
        · rename_i hc
          obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
          have hp' : ∀ p ∈ subs ++ [(e, V.iteChain O S Dg s m)],
              PairOk V O D S Dg al (ctx || m != allDigits) p.1 p.2 := by
            intro p hq
            rcases List.mem_append.mp hq with hq | hq
            · exact PairOk.mono (fun h' => (Bool.or_eq_false_iff.mp h').1) (hp p hq)
            · rw [List.mem_singleton.mp hq]
              refine ⟨s, m, hs, hc.2, rfl, fun dd hdd hmd => ?_, fun h' => ?_⟩
              · rcases chainMask_sound hm hmd with h'' | h''
                · rw [testBit_allDigits, decide_eq_false_iff_not] at h''
                  exact absurd hdd h''
                · exact h''
              · have h'' := (Bool.or_eq_false_iff.mp h').2
                simpa using h''
          obtain ⟨hc', hq⟩ := convLoop_pairs hp' h
          exact ⟨fun h' => (Bool.or_eq_false_iff.mp (hc' h')).1, hq⟩
        · exact convLoop_pairs hp h
      · exact convLoop_pairs hp h

end ConvLoopProofs

/-- The pair of `keysOf` for a term is one of the pairs. -/
theorem keysOf_mem {E : Type} [DecidableEq E] {subs : List (E × E)} {x d : E}
    (h : keysOf subs x = some d) : (x, d) ∈ subs := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hpx : p.1 = x := by simpa using List.find?_some hp
  rw [← hpx]
  exact hmem

/-! ## The replacement -/

section ConvProofs

variable {E R σ Ω : Type} {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ} {S : SOps E}
  {A : ReAlg R σ} {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop}
  {vlen : Val σ Ω → Nat}

/-- The empty memo `masks` is right. -/
theorem MemoOk.empty : MemoOk V O Dg lang fun _ => none := fun h => nomatch h

/-- The targets of the cache `keys` have the values of their sources for the
subterms of every term, when each target has the value of its source as
soon as this holds for the subterms of the arguments of the source. -/
theorem keysOk_all (hV : V.Sound O D Dg val lang) {keys : E → Option E}
    (hgood : ∀ {t d}, keys t = some d →
      (∀ {ts a}, O.args t = some ts → a ∈ ts → KeysOk O val keys a) → val d = val t)
    (e : E) : KeysOk O val keys e := by
  refine hV.wf.induction (C := fun e => KeysOk O val keys e) e fun e ih => ?_
  intro t ht d hd
  cases ht with
  | refl => exact hgood hd fun {ts a} hts ha => ih a ⟨ts, hts, ha⟩
  | @arg _ a ts hts ha hw => exact ih a ⟨ts, hts, ha⟩ t hw hd

/-- A cache whose targets have the values of their sources for the subterms
of every term is right. -/
theorem cache_of {keys : E → Option E} (hk : ∀ e, KeysOk O val keys e) :
    CacheSound val keys := fun {t _} h => hk t t .refl h

variable [DecidableEq σ]

/-- The formulas that the loop that fills `alphabets` reaches from formulas
that hold hold. -/
theorem reach_holds (hO : O.Sound A val) {F : List E} (hF : AllHold val F) {f : E}
    (h : Reach O F f) : (val f).holds := by
  induction h with
  | top hf => exact hF _ hf
  | arg _ hv hts ht ih =>
    rw [hO.and_val hv hts] at ih
    exact ih _ ht

/-- The membership `str.in_re y r` is the formula that the word of `y` is in
the language of `r`. -/
theorem inRe_val (hV : V.Sound O D Dg val lang) (hO : O.Sound A val) {f y r : E}
    (hf : V.inRe? f = some (y, r)) : val f = .prop (lang r (val y).word) :=
  (hO.rebuild_val (xs := [y, r]) (hV.inRe_args hf) rfl).symm.trans
    (hV.inRe_rebuild hf (hO.str_val (hV.inRe_sort hf)))

/-- The memberships that the loop reaches from formulas that hold hold. -/
theorem hmem_of_holds (hV : V.Sound O D Dg val lang) (hO : O.Sound A val) {F : List E}
    (hF : AllHold val F) {f y r : E} (hr : Reach O F f) (hf : V.inRe? f = some (y, r)) :
    ∃ r', Skel V O r r' ∧ lang r' (val y).word := by
  have h := reach_holds hO hF hr
  rw [inRe_val hV hO hf] at h
  exact ⟨r, .refl r, h⟩

/-- A pair keeps the value of its source when the memberships that the loop
reaches from the formulas `F` hold for regexes with the shapes of theirs, at
least for the strings whose subterms the cache keeps. -/
theorem pair_val (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (hS : S.Sound O val vlen) {F : List E}
    {al : E → Option Nat} (hal : AlOk V O Dg lang F al) {keys : E → Option E}
    (hmem : ∀ {f y r : E}, Reach O F f → V.inRe? f = some (y, r) → KeysOk O val keys y →
      ∃ r', Skel V O r r' ∧ lang r' (val y).word)
    {ctx : Bool} {e d : E} (hp : PairOk V O D S Dg al ctx e d)
    (hk : ∀ {ts a}, O.args e = some ts → a ∈ ts → KeysOk O val keys a) :
    val d = val e := by
  obtain ⟨s, m, hs, hlen, rfl, hchain, -⟩ := hp
  have hks := hk (hV.stoi_args hs) List.mem_cons_self
  refine iteChain_val hV hO hD hS hs hlen fun dd hdd hw => ?_
  cases hb : m.testBit dd with
  | true => rfl
  | false =>
    obtain ⟨y, a, hc, hy, ha⟩ := hchain dd hdd hb
    obtain ⟨f, r, m', hr, hf, hm', hm'd⟩ := hal hy ha
    have hky : KeysOk O val keys y := fun t ht => hks t (ht.trans (hc.within hV))
    obtain ⟨r', hsk, hlang⟩ := hmem hr hf hky
    have hds : Dg.digit dd ∈ (val s).word := by
      rw [hw]
      exact List.mem_singleton_self _
    have hcy := hc.word hV hO (hD.stoi_val hs).1 _ hds
    have h1 := hm' r' hsk _ hlang _ hcy dd ((Dg.value?_iff _ _).mpr ⟨hdd, rfl⟩)
    rw [hm'd] at h1
    cases h1

/-- A pair whose mask is `all_digits` keeps the value of its source. -/
theorem pair_val_plain (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (hS : S.Sound O val vlen) {al : E → Option Nat} {e d : E}
    (hp : PairOk V O D S Dg al false e d) : val d = val e := by
  obtain ⟨s, m, hs, hlen, rfl, -, hall⟩ := hp
  obtain rfl := hall rfl
  refine iteChain_val hV hO hD hS hs hlen fun dd hdd _ => ?_
  rw [testBit_allDigits]
  exact decide_eq_true hdd

variable [DecidableEq E]

/-- The answers of the loop of `expr_safe_replace` for the formulas `F`
hold, and the cache only has integers: the answers for the formulas that
the loop that fills `alphabets` reaches hold. -/
theorem reach_replaced (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    {keys : E → Option E} (hint : ∀ {e d}, keys e = some d → O.isInt e = true)
    {F : List E}
    (htop : ∀ f ∈ F, ∃ fuel f', O.replaceGo keys fuel f = some f' ∧ (val f').holds)
    {t : E} (h : Reach O F t) :
    ∃ fuel t', O.replaceGo keys fuel t = some t' ∧ (val t').holds := by
  induction h with
  | top hf => exact htop _ hf
  | @arg e t ts _ hv hts ht ih =>
    obtain ⟨fuel, e', he', hholds⟩ := ih
    have hk : keys e = none :=
      NOps.keys_none hint (NOps.isInt_false_of_prop hO (hO.and_val hv hts))
    cases fuel with
    | zero => simp [NOps.replaceGo] at he'
    | succ fuel =>
      obtain ⟨xs, hall, rfl⟩ := NOps.replaceGo_app hk hts he'
      obtain ⟨x, hx, htx⟩ := hall.mem_left ht
      refine ⟨fuel, x, htx, ?_⟩
      split at hholds
      · rename_i heq
        rw [hO.and_val hv hts] at hholds
        rw [heq] at hx
        exact hholds x hx
      · rw [hV.and_rebuild hv hts hall.length_eq] at hholds
        exact hholds x hx

/-- The memberships that the loop that fills `alphabets` reaches hold after
the replacement for regexes with the shapes of theirs, when the cache keeps
the subterms of their strings. -/
theorem hmem_of_replaced (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    {keys : E → Option E} (hint : ∀ {e d}, keys e = some d → O.isInt e = true)
    {F : List E}
    (htop : ∀ f ∈ F, ∃ fuel f', O.replaceGo keys fuel f = some f' ∧ (val f').holds)
    {f y r : E} (hr : Reach O F f) (hf : V.inRe? f = some (y, r))
    (hky : KeysOk O val keys y) : ∃ r', Skel V O r r' ∧ lang r' (val y).word := by
  obtain ⟨fuel, f', hf', hholds⟩ := reach_replaced hV hO hint htop hr
  have hfs := hV.inRe_sort hf
  have hk : keys f = none :=
    NOps.keys_none hint (NOps.isInt_false_of_prop hO (inRe_val hV hO hf))
  cases fuel with
  | zero => simp [NOps.replaceGo] at hf'
  | succ fuel =>
    obtain ⟨xs, hall, rfl⟩ := NOps.replaceGo_app hk (hV.inRe_args hf) hf'
    obtain ⟨y', rest, rfl, hy, hall⟩ := hall.cons_inv
    obtain ⟨r', rest', rfl, hr', hall⟩ := hall.cons_inv
    obtain rfl := hall.nil_inv
    have hyv := NOps.replaceGo_val_within hO hky hy
    split at hholds
    · rw [inRe_val hV hO hf] at hholds
      exact ⟨r, .refl r, hholds⟩
    · rw [hV.inRe_rebuild hf (hyv.trans (hO.str_val hfs))] at hholds
      exact ⟨r', replaceGo_skel hV hO hint hr', hholds⟩

end ConvProofs

/-! ## The alphabets, the conversions and the replacement -/

namespace VOps

variable {E R σ : Type} [DecidableEq E] (V : VOps E σ) (O : NOps E R σ) (D : DOps E R σ)
  (S : SOps E) (P : POps E) (Dg : Digits σ)

/-- The rest of `prepare_conversions` from the declaration of `alphabets` on,
for the outputs `outs` of the phases before them, with the rounds of each
loop counted down in `fuel`: the alphabets from the empty memo `masks`, the
pairs of `conversions`, and the outputs with the pairs replaced and
simplified when there are pairs. The outputs, and whether a mask leaves out
a digit (`contextual |= mask != all_digits`), with `none` for a throw or a
`fuel` that is too small. -/
def conversions (fuel : Nat) (outs : List E) : Option (List E × Bool) :=
  (V.alphaLoop O fuel (fun _ => none) (fun _ => none) outs.reverse).bind fun al =>
    (V.convLoop O D S Dg al fuel fuel outs.reverse [] [] false).bind fun q =>
      if q.1.isEmpty then some (outs, q.2)
      else (outs.mapM fun f => (O.safeReplace q.1 fuel f).map P.simp).map fun o => (o, q.2)

end VOps

section ConversionsProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {V : VOps E σ} {O : NOps E R σ}
  {D : DOps E R σ} {S : SOps E} {P : POps E} {A : ReAlg R σ} {Dg : Digits σ}
  {val : E → Val σ Ω} {lang : E → List σ → Prop} {vlen : Val σ Ω → Nat}

/-- The outputs of the replacement have the values of their inputs when the
targets of the pairs have the values of their sources. -/
theorem replaced_vals (hO : O.Sound A val) (hP : P.Sound val) {subs : List (E × E)}
    {fuel : Nat} (hk : CacheSound val (keysOf subs)) {outs outs' : List E}
    (h : outs.mapM (fun f => (O.safeReplace subs fuel f).map P.simp) = some outs') :
    outs'.map val = outs.map val := by
  refine mapM_vals_of (fun t _ _ hr => ?_) h
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [hP.simp_val]
  unfold NOps.safeReplace at ht'
  split at ht'
  · obtain rfl := Option.some.inj ht'
    rfl
  · exact NOps.replaceGo_val hO hk ht'

/-- The conversions are a phase: the outputs hold exactly when the inputs
do, and they keep the value, and so the truth, of each formula unless a mask
leaves out a digit. -/
theorem VOps.conversions_sound (hV : V.Sound O D Dg val lang) (hO : O.Sound A val)
    (hD : D.Sound O A Dg val) (hS : S.Sound O val vlen) (hP : P.Sound val) {fuel : Nat}
    {outs outs' : List E} {ctx : Bool}
    (h : V.conversions O D S P Dg fuel outs = some (outs', ctx)) :
    Rewrites val outs outs' ctx := by
  unfold VOps.conversions at h
  obtain ⟨al, hal, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨subs, c⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
  have hal' : AlOk V O Dg lang outs al :=
    alphaLoop_sound hV MemoOk.empty AlOk.empty (fun e he => .top (List.mem_reverse.mp he)) hal
  have hpairs := (convLoop_pairs (fun _ hp => by cases hp) hq).2
  have hpair : ∀ {e d}, keysOf subs e = some d → PairOk V O D S Dg al c e d :=
    fun hd => hpairs _ (keysOf_mem hd)
  have hint : ∀ {e d}, keysOf subs e = some d → O.isInt e = true := by
    intro e d hd
    obtain ⟨s, _, hs, _⟩ := hpair hd
    exact hD.stoi_int hs
  split at h
  · cases h
    exact ⟨Iff.rfl, rfl, fun _ => rfl⟩
  · rename_i hne
    have hne' : subs ≠ [] := by
      rintro rfl
      exact hne rfl
    obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.mp h
    have e1 : outs' = o := (congrArg Prod.fst h).symm
    have e2 : ctx = c := (congrArg Prod.snd h).symm
    rw [e1, e2]
    have hkeys : (∀ {f y r : E}, Reach O outs f → V.inRe? f = some (y, r) →
        KeysOk O val (keysOf subs) y → ∃ r', Skel V O r r' ∧ lang r' (val y).word) →
        o.map val = outs.map val := fun hmem =>
      replaced_vals hO hP (cache_of (keysOk_all hV fun hd hk =>
        pair_val hV hO hD hS hal' hmem (hpair hd) hk)) ho
    refine ⟨⟨fun hF => ?_, fun hF => ?_⟩, mapM_length ho, fun hc => ?_⟩
    · exact allHold_of_map (hkeys fun hr hf _ => hmem_of_holds hV hO hF hr hf).symm hF
    · have htop : ∀ f ∈ outs, ∃ fuel f', O.replaceGo (keysOf subs) fuel f = some f' ∧
          (val f').holds := by
        intro f hf
        obtain ⟨fo, hfo, hrep⟩ := (mapM_all2 ho).mem_left hf
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hrep
        unfold NOps.safeReplace at hg
        split at hg
        · rename_i h0
          exact absurd h0 hne'
        · refine ⟨fuel, g, hg, ?_⟩
          have hg' := hF _ hfo
          rwa [hP.simp_val] at hg'
      exact allHold_of_map (hkeys fun hr hf hky => hmem_of_replaced hV hO hint htop hr hf hky)
        hF
    · exact Rewrites.holds_of_map (replaced_vals hO hP (keysOf_sound fun p hp =>
        pair_val_plain hV hO hD hS (PairOk.mono (fun _ => hc) (hpairs p hp))) ho)

end ConversionsProofs

/-! ## `prepare_conversions` -/

namespace POps

section Whole

variable {E R σ : Type} [DecidableEq E] (P : POps E) (C : COps E) (V : VOps E σ)
  (O : NOps E R σ) (D : DOps E R σ) (S : SOps E)

/-- `regular_compiler::prepare_conversions`: the inputs themselves when the
test that sets `bounded` fails, and else the phases of `Prepare.lean`
(`POps.arithPhases`) followed by the conversions (`VOps.conversions`). The
outputs, and whether they are contextual, with `none` for a throw or a
`fuel` that is too small. -/
def prepareConversions (Dg : Digits σ) (aff : E → Option (AffineForm E))
    (rg : E → Option ScalarRange) (bl : E → Option Nat) (fuel : Nat) (inputs : List E) :
    Option (List E × Bool) :=
  (O.bounded D bl fuel inputs).bind fun b =>
    if b then
      (P.arithPhases C O D S Dg aff rg bl fuel inputs).bind fun q =>
        (V.conversions O D S P Dg fuel q.1).map fun r => (r.1, q.2 || r.2)
    else some (inputs, false)

end Whole

section WholeProofs

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {P : POps E} {C : COps E}
  {V : VOps E σ} {O : NOps E R σ} {D : DOps E R σ} {S : SOps E} {A : ReAlg R σ}
  {Dg : Digits σ} {val : E → Val σ Ω} {lang : E → List σ → Prop} {vlen : Val σ Ω → Nat}
  {aff : E → Option (AffineForm E)} {rg : E → Option ScalarRange} {bl : E → Option Nat}

/-- `prepare_conversions` is a phase: its outputs hold exactly when its
inputs do, there are as many outputs as inputs, and each output holds exactly
when its input does when `contextual` is left alone. -/
theorem prepareConversions_sound (hP : P.Sound val) (hS : S.Sound O val vlen)
    (hO : O.Sound A val) (hC : C.Sound O Dg val) (hD : D.Sound O A Dg val)
    (hV : V.Sound O D Dg val lang) (haff : O.AffSound val aff) (hrg : O.RangeSound val rg)
    (hbl : BoundSound val vlen bl) {fuel : Nat} {inputs outs : List E} {ctx : Bool}
    (h : P.prepareConversions C V O D S Dg aff rg bl fuel inputs = some (outs, ctx)) :
    Rewrites val inputs outs ctx := by
  unfold prepareConversions at h
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨⟨o1, c1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨o2, c2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact (arithPhases_sound hP hS hO hC hD haff hrg hbl h1).trans
      (VOps.conversions_sound hV hO hD hS hP h2)
  · cases h
    exact Rewrites.refl inputs

end WholeProofs

end POps

end Z3SeqProofs.SeqRegular.Compiler
