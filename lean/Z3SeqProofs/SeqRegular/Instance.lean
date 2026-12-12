import Z3SeqProofs.SeqRegular.Reduce

/-
The theorems of `Reduce.lean`, and those of the stages that `reduce` runs,
take oracles for the terms of Z3 and assume that they are sound
(`Pass.Sound`). This file gives terms on which all these hypotheses hold
together, so that the theorems are not vacuous: formulas over Booleans,
integers and 8-bit strings (`Tm`), with memberships in the regexes of Z3
(`ZRE` with range predicates as the classes), and with the digits `'0'` to
`'9'`. The values of the terms (`val`) come from an assignment of the
variables (`Asg`). Each oracle reads the terms as the C++ reads its
expressions, and its theorem says that it is sound. `pass_sound` puts them
together, and `compile_ok`, `compileDefinitions_ok` and `reduce_ok` are
`compile_sound`, `compileDefinitions_sound` and `reduce_sound` on these
terms. The runs at the end show what `reduce` does with a few formulas.

* `Tm`, `srt` and `val` are the terms, their sorts and their values, which
  have the shapes of their sorts (`fits`).
* `nops` is what `normalize` reads of the terms and builds (`nops_sound`),
  and `ops` is what `translate` reads (`ops_sound`, `ops_boolSound`).
* `dops`, `vops`, `cops`, `sops`, `kops`, `pops`, `qops` and `gops` are the
  oracles of `decimal_comparison` and `lower_decimal`, of the conversions,
  of `arithmetic_conflict`, of `bounded_length` and `range`, of
  `retain_shared_conversions`, of `prepare_conversions`, of `preimage` on
  the terms, and of `compile` and `reduce`, each with its theorem. `pre` is
  `preimage` on the regexes (`pre_sound`) with the memo
  `regular_compiler::occurrence_languages` empty, as each pass starts it,
  and threading the memo through the calls of a pass changes no result
  (`pre_run`). `sched` gives the choices of `translate`.
* `pass` is `reduce` on these terms, with lists of assumptions as the
  dependencies, and `pass_sound` says that its hypotheses hold together.

What the model leaves out:

* The terms have no `str.at`, `str.substr`, `str.indexof`,
  `str.contains`, `str.prefixof`, `str.suffixof`, `str.replace_all` or
  multiplication.
* The regexes of the memberships are values, not terms, so the conversions
  see no membership and no regex (`noLang`), and the `digit_mask` of
  `regular_compiler::prepare_conversions` does not run. `u.str.max_length`
  knows no bound (`UINT_MAX`), so the conversions turn no `str.to_int` into
  an `ite` (the `max_length(s) <= 1` branch of `prepare_conversions`).
* The conjunctions and disjunctions of the terms are binary. `br.mk_and`
  and `br.mk_or` do not simplify, `th_rewriter` is the identity, and the
  builders of `zreAlg` do not simplify the regexes.
* `translate` picks the first pending subject, not the deepest one, takes
  the groups in the order in which they come, and gives up after 8 rounds
  of its loops (`rounds`).
* `is_root_regular` and `has_nonregular_arithmetic` follow the C++ on
  these terms, but the theorems hold whatever they answer.
-/
namespace Z3SeqProofs.SeqRegular.Compiler.Instance

/-! ## Letters, regexes and digits -/

/-- The letters: the codes of the 8-bit strings. -/
abbrev Ch : Type := Alphabet 255

/-- The regexes: `ZRE` with range predicates as the classes. -/
abbrev Re : Type := ZRE (RangePred 255) Ch

/-- The digits `'0'` to `'9'`, with the codes `48` to `57`. -/
def digits : Digits Ch where
  digit d := ⟨min (48 + d) 255, by omega⟩
  value? c := if 48 ≤ c.val ∧ c.val < 58 then some (c.val - 48) else none
  value?_iff c d := by
    show (if 48 ≤ c.val ∧ c.val < 58 then some (c.val - 48) else none) = some d ↔
      d < 10 ∧ (⟨min (48 + d) 255, by omega⟩ : Ch) = c
    by_cases h : 48 ≤ c.val ∧ c.val < 58
    · rw [ite_eq_left h, Option.some.injEq]
      constructor
      · intro hd
        exact ⟨by omega, Fin.ext (by show min (48 + d) 255 = c.val; omega)⟩
      · rintro ⟨hd, rfl⟩
        show min (48 + d) 255 - 48 = d
        omega
    · rw [ite_eq_right h]
      refine iff_of_false (fun h' => nomatch h') ?_
      rintro ⟨hd, rfl⟩
      exact h ⟨by show 48 ≤ min (48 + d) 255; omega, by show min (48 + d) 255 < 58; omega⟩

theorem digit_val {d : Nat} (hd : d < 10) : (digits.digit d).val = 48 + d := by
  show min (48 + d) 255 = 48 + d
  omega

/-! ## Terms -/

/-- The sorts of the terms. -/
inductive Srt where
  | bool
  | int
  | str
  | other
  deriving DecidableEq

/-- The terms. -/
inductive Tm where
  | var (s : Srt) (n : Nat)
  | tt
  | ff
  | and (x y : Tm)
  | or (x y : Tm)
  | not (x : Tm)
  | eq (x y : Tm)
  | ite (c y n : Tm)
  | inRe (s : Tm) (r : Re)
  | slit (u : List Ch)
  | concat (x y : Tm)
  | len (s : Tm)
  | num (k : Int)
  | add (x y : Tm)
  | cmp (op : CmpKind) (x y : Tm)
  | stoi (s : Tm)
  | replace (s u v : Tm)
  deriving DecidableEq

/-- The sort of a term. -/
def srt : Tm → Srt
  | .var s _ => s
  | .ite _ y n => if srt y = srt n then srt y else .other
  | .slit _ | .concat .. | .replace .. => .str
  | .len _ | .num _ | .add .. | .stoi _ => .int
  | _ => .bool

/-- `a.is_int` of the sort of a term. -/
def isInt (e : Tm) : Bool := srt e = .int

/-- `u.is_string` of the sort of a term. -/
def isStr (e : Tm) : Bool := srt e = .str

/-! ## Values -/

/-- The values of the variables of the sorts `Bool`, `Int` and `String`. -/
structure Asg where
  b : Nat → Prop
  i : Nat → Int
  w : Nat → List Ch

/-- `if p then a else b` for a proposition `p` that need not be decidable. -/
noncomputable def ifv (p : Prop) (a b : Val Ch Unit) : Val Ch Unit :=
  @ite _ p (Classical.propDecidable p) a b

theorem ifv_pos {p : Prop} (h : p) (a b : Val Ch Unit) : ifv p a b = a := by
  simp [ifv, h]

theorem ifv_neg {p : Prop} (h : ¬ p) (a b : Val Ch Unit) : ifv p a b = b := by
  simp [ifv, h]

/-- The value of a term. -/
noncomputable def val (ρ : Asg) : Tm → Val Ch Unit
  | .var .bool n => .prop (ρ.b n)
  | .var .int n => .int (ρ.i n)
  | .var .str n => .str (ρ.w n)
  | .var .other _ => .other ()
  | .tt => .prop True
  | .ff => .prop False
  | .and x y => .prop ((val ρ x).holds ∧ (val ρ y).holds)
  | .or x y => .prop ((val ρ x).holds ∨ (val ρ y).holds)
  | .not x => .prop ¬ (val ρ x).holds
  | .eq x y => .prop (val ρ x = val ρ y)
  | .ite c y n => ifv (val ρ c).holds (val ρ y) (val ρ n)
  | .inRe s r => .prop (r.L (val ρ s).word)
  | .slit u => .str u
  | .concat x y => .str ((val ρ x).word ++ (val ρ y).word)
  | .len s => .int (val ρ s).word.length
  | .num k => .int k
  | .add x y => .int ((val ρ x).num + (val ρ y).num)
  | .cmp op x y => .prop (op.holds (val ρ x).num (val ρ y).num)
  | .stoi s => .int (digits.toInt (val ρ s).word)
  | .replace s u v => .str (Str.replace (val ρ s).word (val ρ u).word (val ρ v).word)

/-- A value has the shape of a sort. -/
def Srt.Fits : Srt → Val Ch Unit → Prop
  | .bool, v => v = .prop v.holds
  | .int, v => v = .int v.num
  | .str, v => v = .str v.word
  | .other, _ => True

theorem fits (ρ : Asg) (e : Tm) : (srt e).Fits (val ρ e) := by
  induction e with
  | var s n => cases s <;> first | exact rfl | trivial
  | ite c y n _ ihy ihn =>
    show (if srt y = srt n then srt y else .other).Fits (ifv (val ρ c).holds (val ρ y) (val ρ n))
    split
    · rename_i hyn
      by_cases hc : (val ρ c).holds
      · rw [ifv_pos hc]
        exact ihy
      · rw [ifv_neg hc, hyn]
        exact ihn
    · trivial
  | tt => exact rfl
  | ff => exact rfl
  | and => exact rfl
  | or => exact rfl
  | not => exact rfl
  | eq => exact rfl
  | inRe => exact rfl
  | slit => exact rfl
  | concat => exact rfl
  | len => exact rfl
  | num => exact rfl
  | add => exact rfl
  | cmp => exact rfl
  | stoi => exact rfl
  | replace => exact rfl

theorem val_bool (ρ : Asg) {e : Tm} (h : srt e = .bool) : val ρ e = .prop (val ρ e).holds := by
  have := fits ρ e
  rw [h] at this
  exact this

theorem val_int (ρ : Asg) {e : Tm} (h : isInt e = true) : val ρ e = .int (val ρ e).num := by
  have := fits ρ e
  rw [of_decide_eq_true h] at this
  exact this

theorem val_str (ρ : Asg) {e : Tm} (h : isStr e = true) : val ρ e = .str (val ρ e).word := by
  have := fits ρ e
  rw [of_decide_eq_true h] at this
  exact this

/-! ## The terms for `normalize` -/

/-- The arguments of a term. The regex of a membership is part of its
function, as the model has no regex terms. -/
def args : Tm → Option (List Tm)
  | .and x y | .or x y | .eq x y | .concat x y | .add x y | .cmp _ x y => some [x, y]
  | .not x | .inRe x _ | .len x | .stoi x => some [x]
  | .ite c y n => some [c, y, n]
  | .replace s u v => some [s, u, v]
  | _ => some []

/-- The function of a term applied to new arguments. -/
def rebuild : Tm → List Tm → Tm
  | .and _ _, [x, y] => .and x y
  | .or _ _, [x, y] => .or x y
  | .not _, [x] => .not x
  | .eq _ _, [x, y] => .eq x y
  | .ite _ _ _, [c, y, n] => .ite c y n
  | .inRe _ r, [s] => .inRe s r
  | .concat _ _, [x, y] => .concat x y
  | .len _, [s] => .len s
  | .add _ _, [x, y] => .add x y
  | .cmp op _ _, [x, y] => .cmp op x y
  | .stoi _, [s] => .stoi s
  | .replace _ _ _, [s, u, v] => .replace s u v
  | t, _ => t

theorem rebuild_val (ρ : Asg) {t : Tm} {ts xs : List Tm} (ht : args t = some ts)
    (hx : xs.map (val ρ) = ts.map (val ρ)) : val ρ (rebuild t xs) = val ρ t := by
  cases t <;> simp only [args, Option.some.injEq] at ht <;> subst ht <;>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩ <;> simp at hx <;>
    simp [rebuild, val, hx]

theorem args_lt {t e : Tm} (h : ∃ ts, args e = some ts ∧ t ∈ ts) : sizeOf t < sizeOf e := by
  obtain ⟨ts, he, ht⟩ := h
  cases e <;> simp only [args, Option.some.injEq] at he <;> subst he <;> simp at ht <;>
    (try rcases ht with rfl | rfl | rfl) <;> simp <;> omega

/-- The string literals. -/
def litOf : Tm → Option (List Ch)
  | .slit u => some u
  | _ => none

/-- The integer numerals. -/
def numOf : Tm → Option Int
  | .num k => some k
  | _ => none

/-- The shape of a term for `normalize`: the sorts of the arguments must fit. -/
def nview : Tm → Shape Tm
  | .and _ _ => .and
  | .or _ _ => .or
  | .not _ => .not
  | .eq x y => if isInt x = isInt y then .eq x y else .other
  | .ite c y n => if srt c = .bool ∧ srt y = srt n then .ite c y n else .other
  | .add x y => if isInt x && isInt y then .arith .add [x, y] else .other
  | .concat x y => if isStr x && isStr y then .concat [x, y] else .other
  | .replace s u v => if isStr s && isStr u && isStr v then .replace s u v else .other
  | _ => .other

theorem nview_and {t : Tm} (h : nview t = .and) : ∃ x y, t = .and x y := by
  cases t <;> simp only [nview] at h <;> (try split at h) <;> first
    | exact ⟨_, _, rfl⟩
    | cases h

theorem nview_or {t : Tm} (h : nview t = .or) : ∃ x y, t = .or x y := by
  cases t <;> simp only [nview] at h <;> (try split at h) <;> first
    | exact ⟨_, _, rfl⟩
    | cases h

theorem nview_not {t : Tm} (h : nview t = .not) : ∃ x, t = .not x := by
  cases t <;> simp only [nview] at h <;> (try split at h) <;> first
    | exact ⟨_, rfl⟩
    | cases h

theorem nview_eq {e x y : Tm} (h : nview e = .eq x y) : e = .eq x y ∧ isInt x = isInt y := by
  cases e <;> simp only [nview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨rfl, ‹_›⟩

theorem nview_ite {e c y n : Tm} (h : nview e = .ite c y n) :
    e = .ite c y n ∧ srt c = .bool ∧ srt y = srt n := by
  cases e <;> simp only [nview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨rfl, ‹_›⟩

theorem nview_arith {e : Tm} {op : ArithOp} {xs : List Tm} (h : nview e = .arith op xs) :
    ∃ x y, e = .add x y ∧ op = .add ∧ xs = [x, y] ∧ isInt x = true ∧ isInt y = true := by
  cases e <;> simp only [nview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨_, _, rfl, rfl, rfl, by simp_all⟩

theorem nview_concat {e : Tm} {xs : List Tm} (h : nview e = .concat xs) :
    ∃ x y, e = .concat x y ∧ xs = [x, y] ∧ isStr x = true ∧ isStr y = true := by
  cases e <;> simp only [nview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨_, _, rfl, rfl, by simp_all⟩

theorem nview_replace {e s u v : Tm} (h : nview e = .replace s u v) :
    e = .replace s u v ∧ isStr s = true ∧ isStr u = true ∧ isStr v = true := by
  cases e <;> simp only [nview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨rfl, by simp_all⟩

theorem nview_mul {e : Tm} {xs : List Tm} : nview e ≠ .mul xs := by
  intro h
  cases e <;> simp only [nview] at h <;> (try split at h) <;> cases h

theorem nview_extract {e s b n : Tm} : nview e ≠ .extract s b n := by
  intro h
  cases e <;> simp only [nview] at h <;> (try split at h) <;> cases h

theorem nview_replaceAll {e s u v : Tm} : nview e ≠ .replaceAll s u v := by
  intro h
  cases e <;> simp only [nview] at h <;> (try split at h) <;> cases h

theorem nview_index {e s y i : Tm} : nview e ≠ .index s y i := by
  intro h
  cases e <;> simp only [nview] at h <;> (try split at h) <;> cases h

theorem litOf_some {x : Tm} {u : List Ch} (h : litOf x = some u) : x = .slit u := by
  cases x <;> simp only [litOf, Option.some.injEq] at h <;> first | (subst h; rfl) | cases h

theorem numOf_some {x : Tm} {n : Int} (h : numOf x = some n) : x = .num n := by
  cases x <;> simp only [numOf, Option.some.injEq] at h <;> first | (subst h; rfl) | cases h

/-- `br.mk_and` and `br.mk_or`, without their simplifications. -/
def boolOf : Bool → List Tm → Tm
  | true, xs => xs.foldr Tm.and Tm.tt
  | false, xs => xs.foldr Tm.or Tm.ff

theorem foldr_and_val (ρ : Asg) (xs : List Tm) :
    val ρ (xs.foldr Tm.and Tm.tt) = .prop (∀ x ∈ xs, (val ρ x).holds) := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih => simp [val, ih, Val.holds]

theorem foldr_or_val (ρ : Asg) (xs : List Tm) :
    val ρ (xs.foldr Tm.or Tm.ff) = .prop (∃ x ∈ xs, (val ρ x).holds) := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih => simp [val, ih, Val.holds]

theorem val_ite (ρ : Asg) (c y n : Tm) :
    val ρ (.ite c y n) = ifv (val ρ c).holds (val ρ y) (val ρ n) := rfl

theorem srt_ite {c y n : Tm} (h : srt y = srt n) : srt (.ite c y n) = srt y := by
  simp [srt, h]

/-- The regexes of Z3, over the 8-bit letters. -/
abbrev regexes : ReAlg Re Ch := zreAlg (rangeSingle 255)

/-- The oracles of `normalize`. -/
def nops : NOps Tm Re Ch where
  args := args
  rebuild := rebuild
  view := nview
  num? := numOf
  lit? := litOf
  isInt := isInt
  isStr := isStr
  setOf := id
  bool := boolOf
  neg := .not
  mkTrue := .tt
  mkNum := .num
  mkLen := .len
  mkReplace := .replace
  mkInRe := .inRe

theorem nops_sound (ρ : Asg) : nops.Sound regexes (val ρ) where
  int_val h := val_int ρ h
  str_val h := val_str ρ h
  rebuild_val ht hx := rebuild_val ρ ht hx
  and_val {t ts} hv ha := by
    obtain ⟨x, y, rfl⟩ := nview_and hv
    cases (show some [x, y] = some ts from ha)
    simp [val, Val.holds]
  or_val {t ts} hv ha := by
    obtain ⟨x, y, rfl⟩ := nview_or hv
    cases (show some [x, y] = some ts from ha)
    simp [val, Val.holds]
  not_val {t ts} hv ha := by
    obtain ⟨x, rfl⟩ := nview_not hv
    cases (show some [x] = some ts from ha)
    exact ⟨x, rfl, rfl⟩
  eq_val hv := by
    obtain ⟨rfl, -⟩ := nview_eq hv
    rfl
  eq_sort hv := (nview_eq hv).2
  ite_val {e c y n} hv := by
    obtain ⟨rfl, hc, -⟩ := nview_ite hv
    refine ⟨val_bool ρ hc, fun h => ?_, fun h => ?_⟩
    · rw [val_ite]
      exact ifv_pos h _ _
    · rw [val_ite]
      exact ifv_neg h _ _
  ite_sort {e c y n} hv := by
    obtain ⟨rfl, -, hyn⟩ := nview_ite hv
    have hs := srt_ite (c := c) hyn
    exact ⟨by simp [nops, isInt, hs], by simp [nops, isInt, hs, hyn]⟩
  num_val hx _ := by
    obtain rfl := numOf_some hx
    rfl
  num_eq hx hy _ := by
    obtain rfl := numOf_some hx
    obtain rfl := numOf_some hy
    exact ⟨fun h => Val.int.inj h, fun h => by rw [h]⟩
  lit_val hx := by
    obtain rfl := litOf_some hx
    exact ⟨rfl, rfl⟩
  arith_val {e op xs} hv _ := by
    obtain ⟨x, y, rfl, rfl, rfl, hx, hy⟩ := nview_arith hv
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · simp [val, Val.num, ArithOp.eval]
  mul_val hv := absurd hv nview_mul
  extract_sort hv := absurd hv nview_extract
  extract_val hv := absurd hv nview_extract
  extract_whole hv := absurd hv nview_extract
  concat_sort {e xs} hv := by
    obtain ⟨x, y, rfl, rfl, hx, hy⟩ := nview_concat hv
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have he : isStr (.concat x y) = true := rfl
    rcases hz with rfl | rfl
    · exact hx.trans he.symm
    · exact hy.trans he.symm
  concat_val {e xs} hv _ := by
    obtain ⟨x, y, rfl, rfl, -, -⟩ := nview_concat hv
    simp [val, Val.word]
  replace_sort {e s u v} h := by
    obtain ⟨rfl, hs, hu, hv⟩ := nview_replace h
    have he : isStr (.replace s u v) = true := rfl
    exact ⟨hs.trans hu.symm, hv.trans hu.symm, he.trans hu.symm⟩
  replace_val {e s u v} hv _ := by
    obtain ⟨rfl, -⟩ := nview_replace hv
    rfl
  replaceAll_sort hv := absurd hv nview_replaceAll
  replaceAll_val hv := absurd hv nview_replaceAll
  index_sort hv := absurd hv nview_index
  index_val hv := absurd hv nview_index
  mem_setOf := Iff.rfl
  bool_and xs := foldr_and_val ρ xs
  bool_or xs := foldr_or_val ρ xs
  neg_val _ := rfl
  mkTrue_val := rfl
  mkNum_val _ := ⟨rfl, rfl⟩
  mkLen_val _ := ⟨rfl, fun _ => rfl⟩
  mkReplace_val _ _ _ := ⟨rfl, rfl⟩
  mkInRe_val _ _ := rfl

/-! ## The terms for `translate` -/

/-- A comparison of `arith_util` as a `Cmp` on the difference of its sides.
`≠` has none: `atom` does not read it. -/
def cmpOf : CmpKind → Cmp
  | .eq | .ne => .eq
  | .le => .le
  | .ge => .ge
  | .lt => .lt
  | .gt => .gt

theorem cmpOf_holds {op : CmpKind} (h : op ≠ .ne) (a b : Int) :
    op.holds a b ↔ (cmpOf op).holds (a - b) := by
  cases op <;> first
    | exact absurd rfl h
    | (simp only [CmpKind.holds, cmpOf, Cmp.holds]; omega)

/-- The shape of a formula for `translate`. -/
def oview : Tm → Node Tm Re
  | .tt => .tt
  | .ff => .ff
  | .and x y => .and [x, y]
  | .or x y => .or [x, y]
  | .not x => .not x
  | .ite c y n => .ite c y n
  | .inRe s r => .inRe s r
  | .eq x y => if srt x = srt y then .rel .eq x y else .other
  | .cmp op x y =>
    if op ≠ .ne ∧ isInt x = true ∧ isInt y = true then .rel (cmpOf op) x y else .other
  | _ => .other

theorem oview_tt {e : Tm} (h : oview e = .tt) : e = .tt := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem oview_ff {e : Tm} (h : oview e = .ff) : e = .ff := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem oview_and {e : Tm} {xs : List Tm} (h : oview e = .and xs) :
    ∃ x y, e = .and x y ∧ xs = [x, y] := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨_, _, rfl, rfl⟩

theorem oview_or {e : Tm} {xs : List Tm} (h : oview e = .or xs) :
    ∃ x y, e = .or x y ∧ xs = [x, y] := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨_, _, rfl, rfl⟩

theorem oview_not {e x : Tm} (h : oview e = .not x) : e = .not x := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem oview_ite {e c y n : Tm} (h : oview e = .ite c y n) : e = .ite c y n := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem oview_inRe {e s : Tm} {r : Re} (h : oview e = .inRe s r) : e = .inRe s r := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem oview_rel {e x y : Tm} {k : Cmp} (h : oview e = .rel k x y) :
    (e = .eq x y ∧ k = .eq ∧ srt x = srt y) ∨
      ∃ op, e = .cmp op x y ∧ op ≠ .ne ∧ k = cmpOf op ∧ isInt x = true ∧ isInt y = true := by
  cases e <;> simp only [oview] at h <;> (try split at h) <;> (try cases h)
  · exact Or.inl ⟨rfl, rfl, ‹_›⟩
  · rename_i hc
    exact Or.inr ⟨_, rfl, hc.1, rfl, hc.2⟩

theorem oview_contains {e x y : Tm} : oview e ≠ .contains x y := by
  intro h
  cases e <;> simp only [oview] at h <;> (try split at h) <;> cases h

theorem oview_prefixOf {e x y : Tm} : oview e ≠ .prefixOf x y := by
  intro h
  cases e <;> simp only [oview] at h <;> (try split at h) <;> cases h

theorem oview_suffixOf {e x y : Tm} : oview e ≠ .suffixOf x y := by
  intro h
  cases e <;> simp only [oview] at h <;> (try split at h) <;> cases h

/-- The integer terms for `translate`: the lengths. -/
def oterm : Tm → Term Tm
  | .len s => .len s
  | _ => .other

theorem oterm_len {t s : Tm} (h : oterm t = .len s) : t = .len s := by
  cases t <;> simp only [oterm] at h <;> (try cases h) <;> rfl

theorem oterm_index {t s y i : Tm} : oterm t ≠ .index s y i := by
  intro h
  cases t <;> simp only [oterm] at h <;> cases h

/-- The string variables. -/
def strVar : Tm → Bool
  | .var .str _ => true
  | _ => false

/-- `regular_compiler::is_literal_binding`: an equation of a string variable
and a string literal. -/
def isBinding : Tm → Bool
  | .eq x y => if (litOf x).isSome then strVar y else strVar x && (litOf y).isSome
  | _ => false

/-- `regular_compiler::affine`, with its depth bound. -/
abbrev aff : Tm → Option (AffineForm Tm) := nops.affineGo 257

/-- `affine(x)` minus `affine(y)` (in the integer comparisons of
`regular_compiler::atom`), for an integer `y`. -/
def lin (x y : Tm) : Option (AffineForm Tm) :=
  if isInt y then (aff x).bind fun lx => (aff y).map fun ly => lx.add ly (-1) else none

/-- What `translate` reads of the terms. The regexes are all ground, and no
string has a known bound on its length. -/
def ops : Ops Tm Re Ch where
  view := oview
  term := oterm
  lit? := litOf
  num? := numOf
  isStr := isStr
  isInt := isInt
  isBinding := isBinding
  ground _ := true
  maxLen _ := none
  lin := lin
  mkStr := .slit
  mkLen := .len

theorem srt_isStr {x y : Tm} (h : srt x = srt y) : isStr y = isStr x := by
  simp only [isStr, h]

theorem srt_isInt {x y : Tm} (h : srt x = srt y) : isInt y = isInt x := by
  simp only [isInt, h]

theorem int_not_str {x : Tm} (hi : isInt x = true) (hs : isStr x = true) : False := by
  simp only [isInt, isStr, decide_eq_true_eq] at hi hs
  rw [hi] at hs
  cases hs

theorem model_str (ρ : Asg) {e : Tm} (h : isStr e = true) :
    (nops.model (val ρ)).str e = (val ρ e).word :=
  NOps.word_of_str (O := nops) h

theorem ops_sound (ρ : Asg) : ops.Sound regexes (nops.model (val ρ)) where
  not_holds h := by
    obtain rfl := oview_not h
    exact Iff.rfl
  inRe_holds {e s r} h hs _ := by
    obtain rfl := oview_inRe h
    rw [model_str ρ hs]
    exact Iff.rfl
  contains_sort h := absurd h oview_contains
  contains_holds h := absurd h oview_contains
  prefix_sort h := absurd h oview_prefixOf
  prefix_holds h := absurd h oview_prefixOf
  suffix_sort h := absurd h oview_suffixOf
  suffix_holds h := absurd h oview_suffixOf
  eq_holds {e x y} h hx := by
    rcases oview_rel h with ⟨rfl, -, hxy⟩ | ⟨op, -, -, -, hi, -⟩
    · have hy : isStr y = true := (srt_isStr hxy).trans hx
      rw [model_str ρ hx, model_str ρ hy]
      show val ρ x = val ρ y ↔ _
      constructor
      · intro h
        rw [h]
      · intro h
        rw [val_str ρ hx, val_str ρ hy, h]
    · exact (int_not_str hi hx).elim
  rel_holds {e k x y} h hx := by
    rcases oview_rel h with ⟨rfl, rfl, hxy⟩ | ⟨op, rfl, hop, rfl, -, -⟩
    · have hy : isInt y = true := (srt_isInt hxy).trans hx
      show val ρ x = val ρ y ↔ (val ρ x).num - (val ρ y).num = 0
      constructor
      · intro h
        rw [h]
        omega
      · intro h
        rw [val_int ρ hx, val_int ρ hy]
        congr 1
        omega
    · exact cmpOf_holds hop (val ρ x).num (val ρ y).num
  lin_value {x y l} h hx := by
    have h' : lin x y = some l := h
    unfold lin at h'
    split at h'
    · rename_i hy
      obtain ⟨lx, hlx, h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨ly, hly, rfl⟩ := Option.map_eq_some_iff.mp h'
      have haff : nops.AffSound (val ρ) aff := NOps.affineGo_sound (nops_sound ρ) 257
      have ex := (haff hlx hx).2
      have ey := (haff hly hy).2
      show (val ρ x).num - (val ρ y).num = (lx.add ly (-1)).value fun z => (val ρ z).num
      rw [AffineForm.value_add, ← ex, ← ey]
      omega
    · cases h'
  lit_str h := by
    obtain rfl := litOf_some h
    exact ⟨rfl, model_str ρ rfl⟩
  num_int h := by
    obtain rfl := numOf_some h
    rfl
  maxLen_bound h := by cases h
  len_int {t s} h hs := by
    obtain rfl := oterm_len h
    rw [model_str ρ hs]
    rfl
  index_sort h := absurd h oterm_index
  index_int h := absurd h oterm_index
  mkStr_str u := ⟨rfl, model_str ρ (e := .slit u) rfl⟩
  mkLen_term _ := rfl

theorem ops_boolSound (ρ : Asg) : ops.BoolSound regexes (nops.model (val ρ)) where
  tt_holds h := by
    obtain rfl := oview_tt h
    trivial
  ff_holds h := by
    obtain rfl := oview_ff h
    exact id
  and_holds h := by
    obtain ⟨x, y, rfl, rfl⟩ := oview_and h
    show (val ρ x).holds ∧ (val ρ y).holds ↔ ∀ z ∈ [x, y], (val ρ z).holds
    simp
  or_holds h := by
    obtain ⟨x, y, rfl, rfl⟩ := oview_or h
    show (val ρ x).holds ∨ (val ρ y).holds ↔ ∃ z ∈ [x, y], (val ρ z).holds
    simp
  ite_holds {e c y n} h := by
    obtain rfl := oview_ite h
    show (ifv (val ρ c).holds (val ρ y) (val ρ n)).holds ↔
      ((val ρ c).holds ∧ (val ρ y).holds) ∨ (¬ (val ρ c).holds ∧ (val ρ n).holds)
    by_cases hc : (val ρ c).holds
    · rw [ifv_pos hc]
      exact ⟨fun h => Or.inl ⟨hc, h⟩, fun h => h.elim (·.2) fun h' => absurd hc h'.1⟩
    · rw [ifv_neg hc]
      exact ⟨fun h => Or.inr ⟨hc, h⟩, fun h => h.elim (fun h' => absurd h'.1 hc) (·.2)⟩
  inRe_sem {e s r} h hs := by
    obtain rfl := oview_inRe h
    rw [model_str ρ hs]
    exact Iff.rfl

/-! ## The terms for the other stages -/

/-- `regular_compiler::comparison_operator` on the comparisons of two integers:
`=`, `distinct` and the orders. -/
def cmpView : Tm → Option (CmpKind × Tm × Tm)
  | .eq x y => if isInt x && isInt y then some (.eq, x, y) else none
  | .cmp op x y => if isInt x && isInt y then some (op, x, y) else none
  | _ => none

theorem cmpView_some {e x y : Tm} {op : CmpKind} (h : cmpView e = some (op, x, y)) :
    isInt x = true ∧ isInt y = true ∧ (e = .cmp op x y ∨ (e = .eq x y ∧ op = .eq)) := by
  cases e <;> simp only [cmpView] at h <;> (try split at h) <;> (try cases h)
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2, Or.inr ⟨rfl, rfl⟩⟩
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2, Or.inl rfl⟩

/-- `u.str.is_stoi` (in `regular_compiler::decimal_comparison`) on the
strings. -/
def stoiView : Tm → Option Tm
  | .stoi s => if isStr s then some s else none
  | _ => none

theorem stoiView_some {t s : Tm} (h : stoiView t = some s) : t = .stoi s ∧ isStr s = true := by
  cases t <;> simp only [stoiView] at h <;> (try split at h) <;> (try cases h) <;>
    exact ⟨rfl, ‹_›⟩

/-- `m.mk_bool_val`: the formulas `true` and `false`. -/
def boolTm : Bool → Tm
  | true => .tt
  | false => .ff

theorem boolTm_val (ρ : Asg) (b : Bool) : val ρ (boolTm b) = .prop (b = true) := by
  cases b <;> simp [boolTm, val]

/-- The memo `regular_compiler::occurrence_languages`, empty, as each pass
starts it (each `seq_regular_simplifier::reduce` constructs a fresh
`regular_compiler`). -/
def known : Known (RangePred 255) Ch := fun _ => none

theorem known_sound : KnownSound known := by
  intro _ _ _ _ h
  cases h

/-- The oracles of `preimage` on the regexes. -/
abbrev pre : PreAlg Re Ch := zrePre (rangeSingle 255) known

theorem pre_sound : pre.Sound regexes := zrePre_sound (rangeSingle_correct 255) known_sound

/-- The calls `replace_preimage(r, u, v)` of a pass, with the memo threaded
through them from empty (the fresh `regular_compiler` of `reduce`), give the
results of `pre`. -/
theorem pre_run (calls : List (List Ch × List Ch × Re)) :
    (replacePreRun ZRE.dchar (rangeSingle 255) calls fun _ => none).2 =
      calls.map fun c => pre.replacePre? c.2.2 c.1 c.2.1 :=
  replacePreRun_plain ZRE.dchar (rangeSingle 255) calls

/-- The oracles of the decimal mode. A word is in a regex when the
derivatives by its letters end in a nullable regex. -/
def dops : DOps Tm Re Ch where
  cmp? := cmpView
  stoi? := stoiView
  mkRel := .cmp
  boolVal := boolTm
  accepts? r u := (u.foldlM pre.dchar? r).bind pre.nullable?
  range lo hi := .cls (RangePred.range 255 (48 + lo) (48 + hi))

theorem dops_sound (ρ : Asg) : dops.Sound nops regexes digits (val ρ) where
  cmp_val {e op x y} h := by
    obtain ⟨hx, hy, rfl | ⟨rfl, rfl⟩⟩ := cmpView_some h
    · exact ⟨hx, hy, rfl⟩
    · refine ⟨hx, hy, ?_⟩
      show Val.prop (val ρ x = val ρ y) = .prop ((val ρ x).num = (val ρ y).num)
      congr 1
      apply propext
      constructor
      · intro h
        rw [h]
      · intro h
        rw [val_int ρ hx, val_int ρ hy, h]
  stoi_val h := by
    obtain ⟨rfl, hs⟩ := stoiView_some h
    exact ⟨hs, rfl⟩
  stoi_int h := by
    obtain ⟨rfl, -⟩ := stoiView_some h
    rfl
  mkRel_val _ _ _ := rfl
  boolVal_val b := boolTm_val ρ b
  accepts_sound {r u b} h := by
    have h' : (u.foldlM pre.dchar? r).bind pre.nullable? = some b := h
    obtain ⟨r', hr', hb⟩ := Option.bind_eq_some_iff.mp h'
    rw [pre_sound.nullable_sound hb, pre_sound.foldlM_dchar u r r' hr' [], List.append_nil]
  range_L := by
    intro lo hi hhi w
    show (∃ c, w = [c] ∧ (RangePred.range 255 (48 + lo) (48 + hi)).modelsB c = true) ↔ _
    simp only [RangePred.range_correct]
    constructor
    · rintro ⟨c, rfl, h1, h2⟩
      have hd := digit_val (d := c.val - 48) (by omega)
      exact ⟨c.val - 48, by omega, by omega, congrArg (fun a => [a]) (Fin.ext (by omega))⟩
    · rintro ⟨d, h1, h2, rfl⟩
      have hd := digit_val (d := d) (by omega)
      exact ⟨_, rfl, by omega, by omega⟩

/-- The oracles of the conversions. No term is a membership, a `str.at` or a
regex for them. -/
def vops : VOps Tm Ch where
  inRe? _ := none
  reView _ := .other
  at? _ := none
  code := Fin.val
  mkEq := .eq
  mkStr := .slit

/-- The languages of the regex terms, of which there are none. -/
abbrev noLang : Tm → List Ch → Prop := fun _ _ => False

theorem vops_sound (ρ : Asg) : vops.Sound nops dops digits (val ρ) noLang where
  wf := Subrelation.wf (fun h => args_lt h) (measure (sizeOf : Tm → Nat)).wf
  at_args h := by cases h
  at_sort h := by cases h
  at_val h := by cases h
  extract_args h := absurd h nview_extract
  stoi_args h := by
    obtain ⟨rfl, -⟩ := stoiView_some h
    rfl
  lit_args h := by
    obtain rfl := litOf_some h
    rfl
  and_rebuild {t ts xs} hv ha hl := by
    obtain ⟨a, b, rfl⟩ := nview_and hv
    cases (show some [a, b] = some ts from ha)
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩ <;> simp at hl
    show val ρ (.and x y) = _
    simp [val, Val.holds]
  inRe_args h := by cases h
  inRe_sort h := by cases h
  inRe_rebuild h := by cases h
  re_int h := (h rfl).elim
  empty_args h := by cases h
  empty_lang h := by cases h
  toRe_args h := by cases h
  toRe_lang h := by cases h
  range_args h := by cases h
  range_lang h := by cases h
  nary_args h := by cases h
  nary_lang h := by cases h
  nary_rebuild h := by cases h
  body_args h := by cases h
  body_lang h := by cases h
  body_rebuild h := by cases h
  code_digit h := digit_val h
  mkEq_val _ _ := rfl
  mkStr_val _ := rfl

/-- `m.is_true` and `m.is_false`. -/
def boolLit : Tm → Option Bool
  | .tt => some true
  | .ff => some false
  | _ => none

theorem boolLit_some {e : Tm} {b : Bool} (h : boolLit e = some b) : e = boolTm b := by
  cases e <;> simp only [boolLit, Option.some.injEq] at h <;> first | (subst h; rfl) | cases h

/-- The oracles of `arithmetic_conflict` and `consequence_implied`. No term
is a comparison of reals or an occurrence. -/
def cops : COps Tm where
  bool? := boolLit
  realCmp _ := false
  occurs? _ := none
  mkStoi := .stoi

theorem cops_sound (ρ : Asg) : cops.Sound nops digits (val ρ) where
  bool_val {e b} h := by
    obtain rfl := boolLit_some h
    exact boolTm_val ρ b
  occurs_val h := by cases h
  mkStoi_val _ := ⟨rfl, fun _ => rfl⟩

/-- `u.str.is_length`. -/
def lenView : Tm → Option Tm
  | .len s => some s
  | _ => none

theorem lenView_some {t s : Tm} (h : lenView t = some s) : t = .len s := by
  cases t <;> simp only [lenView, Option.some.injEq] at h <;> first | (subst h; rfl) | cases h

/-- The oracles of `bounded_length` and `range`. No string has a known bound
on its length. -/
def sops : SOps Tm where
  len? := lenView
  maxLen _ := uintMax
  mkIte := .ite

/-- The length of the value of a sequence: the length of its word. -/
abbrev vlen (v : Val Ch Unit) : Nat := v.word.length

theorem sops_sound (ρ : Asg) : sops.Sound nops (val ρ) vlen where
  vlen_str _ := rfl
  len_val h := by
    obtain rfl := lenView_some h
    rfl
  extract_len h := absurd h nview_extract
  concat_len hv hs := by
    obtain ⟨x, y, rfl, -⟩ := nview_concat hv
    cases hs
  maxLen_le _ := ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  mkIte_val {c y n} _ :=
    ⟨fun h => (val_ite ρ c y n).trans (ifv_pos h _ _),
      fun h => (val_ite ρ c y n).trans (ifv_neg h _ _)⟩

/-- `m.mk_and` of `retain_shared_conversions`. -/
def kops : KOps Tm := ⟨.and⟩

theorem kops_sound (ρ : Asg) : kops.Sound (val ρ) := ⟨fun _ _ => rfl⟩

/-- `th_rewriter` as the identity, and the keys of `guarded` in the order in
which they come. -/
def pops : POps Tm := ⟨id, id⟩

theorem pops_sound (ρ : Asg) : pops.Sound (val ρ) := ⟨fun _ => rfl, fun l => List.Perm.refl l⟩

/-- The oracles of `preimage` on the terms: no `str.at`, and `th_rewriter` as
the identity. -/
def qops : PreOps Tm := ⟨fun _ => none, id⟩

theorem qops_sound (ρ : Asg) : qops.Sound nops (val ρ) where
  at_sort h := by cases h
  at_val h := by cases h
  simp_sort _ := rfl
  simp_val _ := rfl

/-- `regular_compiler::is_root_regular`, where the regexes are all ground. -/
def rootReg : Tm → Bool
  | .tt | .ff => true
  | .and x y | .or x y => rootReg x && rootReg y
  | .not x => rootReg x
  | .inRe s _ => strVar s
  | e => isBinding e

/-- `u.str.is_length`, as a test. -/
def isLen : Tm → Bool
  | .len _ => true
  | _ => false

/-- The test of `regular_compiler::has_nonregular_arithmetic` on the sides
`x` and `y` of a comparison: whether `affine(x) - affine(y)` has a term that
is not a length, and `true` for a throw. The C++ also accepts the terms
`str.indexof`, which `Tm` does not have. -/
def arithNonreg (x y : Tm) : Bool :=
  match aff x, aff y with
  | some lx, some ly => (lx.add ly (-1)).terms.any fun p => !isLen p.1
  | _, _ => true

/-- `regular_compiler::has_nonregular_arithmetic`. -/
def nonreg : Tm → Bool
  | .and x y | .or x y => nonreg x || nonreg y
  | .not x => nonreg x
  | .ite c y n => nonreg c || nonreg y || nonreg n
  | e =>
    match cmpView e with
    | some (_, x, y) => arithNonreg x y
    | none => false

/-- `mk_and` (`src/ast/ast_util.cpp`), with a conjunction of two formulas
for `m.mk_and`. -/
def mkAndL : List Tm → Tm
  | [] => .tt
  | [x] => x
  | x :: y :: ys => .and x (mkAndL (y :: ys))

theorem mkAndL_holds (ρ : Asg) : ∀ xs, (val ρ (mkAndL xs)).holds ↔ AllHold (val ρ) xs
  | [] => by simp [mkAndL, val, Val.holds, AllHold]
  | [x] => by simp [mkAndL, AllHold]
  | x :: y :: ys => by
    show (val ρ x).holds ∧ (val ρ (mkAndL (y :: ys))).holds ↔ _
    rw [mkAndL_holds ρ (y :: ys)]
    simp only [AllHold, List.forall_mem_cons]

/-- `is_uninterp_const`: the variables. -/
def isVar : Tm → Bool
  | .var _ _ => true
  | _ => false

/-- What `compile`, `compile_definitions` and `reduce` ask of the terms. -/
def gops : GOps Tm where
  rootRegular := rootReg
  nonregular := nonreg
  mkAnd := mkAndL
  isConst := isVar

theorem gops_sound (ρ : Asg) : gops.Sound (val ρ) := ⟨mkAndL_holds ρ⟩

/-- The choices of `translate`: the first pending subject, and the groups in
the order in which they come. -/
def sched : Sched Tm Re where
  pick xs := xs.headD .tt
  order := id
  order_perm gs := List.Perm.refl gs
  rounds := 8

/-! ## The pass -/

/-- `regular_compiler::bounded_length`, with its depth bound. -/
abbrev blen : Tm → Option Nat := sops.boundedLength nops aff 257

/-- `regular_compiler::range` of a term, with its depth bound. -/
abbrev rng : Tm → Option ScalarRange := sops.rangeGo nops dops aff blen 257

/-- `reduce` on these terms, with lists of assumptions as the
dependencies. -/
def pass : Pass Tm Re Ch (List Nat) where
  P := pops
  C := cops
  V := vops
  N := nops
  D := dops
  S := sops
  K := kops
  G := gops
  O := ops
  T := sched
  A := regexes
  Pre := pre
  Q := qops
  Dg := digits
  aff := aff
  rg := rng
  bl := blen
  bv := boolTm
  nil := []
  join := (· ++ ·)

theorem aff_sound (ρ : Asg) : nops.AffSound (val ρ) aff :=
  NOps.affineGo_sound (nops_sound ρ) 257

theorem blen_sound (ρ : Asg) : BoundSound (val ρ) vlen blen :=
  SOps.boundedLength_sound (sops_sound ρ) (nops_sound ρ) (aff_sound ρ) 257

theorem rng_sound (ρ : Asg) : nops.RangeSound (val ρ) rng :=
  SOps.rangeGo_sound (sops_sound ρ) (nops_sound ρ) (dops_sound ρ) (aff_sound ρ) (blen_sound ρ)
    257

/-- The hypotheses of `reduce_sound` hold together. -/
theorem pass_sound (ρ : Asg) : pass.Sound (val ρ) vlen noLang where
  P := pops_sound ρ
  C := cops_sound ρ
  V := vops_sound ρ
  N := nops_sound ρ
  D := dops_sound ρ
  S := sops_sound ρ
  K := kops_sound ρ
  G := gops_sound ρ
  O := ops_sound ρ
  OBool := ops_boolSound ρ
  A := rangeAlg_sound 255
  Pre := pre_sound
  Q := qops_sound ρ
  aff := aff_sound ρ
  rg := rng_sound ρ
  bl := blen_sound ρ
  str _ := rfl
  bv := boolTm_val ρ
  join_nil := rfl

/-- `regular_compiler::compile` on these terms, from the empty cache
`normalized` of the fresh `regular_compiler` of `reduce`, keeps what a
formula means. -/
theorem compile_ok (ρ : Asg) {fuel : Nat} {e : Tm} {r : Tm × (Tm → Option Tm)}
    (h : gops.compile nops ops regexes pass.B sched aff fuel (fun _ => none) e = some r) :
    (val ρ r.1).holds ↔ (val ρ e).holds :=
  (GOps.compile_sound (nops_sound ρ) (rangeAlg_sound 255) (aff_sound ρ) (ops_sound ρ)
    (ops_boolSound ρ) (pass_sound ρ).B CacheSound.empty h).1

/-- `compile_definitions` on these terms keeps what a formula means. -/
theorem compileDefinitions_ok (ρ : Asg) {fuel : Nat} {e r : Tm}
    (h : gops.compileDefinitions nops ops regexes pass.B sched aff fuel e = some r) :
    (val ρ r).holds ↔ (val ρ e).holds :=
  GOps.compileDefinitions_sound (nops_sound ρ) (rangeAlg_sound 255) (aff_sound ρ)
    (ops_sound ρ) (ops_boolSound ρ) (pass_sound ρ).B h

/-- `reduce()` on these terms keeps to the contract of a pass. -/
theorem reduce_ok (ρ : Asg) (env : Env) (fuel : Nat) (olds : List (Tm × List Nat)) :
    PassOk (val ρ) (joinAll [] (· ++ ·) (olds.map Prod.snd)) olds (pass.reduce env fuel olds) :=
  Pass.reduce_sound (pass_sound ρ) env fuel olds

/-! ## Runs

`reduce` on a few formulas about a string `x`, each with an assumption of its
own, and on two formulas without one, and two calls of `replace_preimage`
that share the memo. `#guard` runs the compiled code, so these are tests, not
theorems. The builders of `zreAlg` do not simplify, so `Σ*&r`, `""·r` and
`"9"·∅` stay. -/

/-- The string variable `x`. -/
def sx : Tm := .var .str 0

/-- The class of the letters with the codes `lo` to `hi`. -/
def span (lo hi : Nat) : Re := .cls (RangePred.range 255 lo hi)

/-- `reduce` when it is on and not automatic, without proofs or quantifiers,
on a consistent state, with each throw `unsupported`. -/
def runEnv : Env where
  enabled := true
  automatic := false
  strings := true
  skip := false
  noPreimage := false
  why := .unsupported
  why' := .unsupported
  inconsistent := false

-- `compile` turns `|x| ≥ 3` into `x ∈ Σ{3,3}·Σ*`.
#guard pass.reduce runEnv 1000
    [(.inRe sx (.star (span 97 98)), [0]), (.cmp .ge (.len sx) (.num 3), [1])] =
  [(.inRe sx (.star (span 97 98)), [0]),
    (.inRe sx (.concat (.loop .allchar 3 (some 3)) .all), [1])]

-- `arithmetic_conflict` refutes `|x| < 2` and `|x| > 5`.
#guard pass.reduce runEnv 1000
    [(.cmp .lt (.len sx) (.num 2), [0]), (.cmp .gt (.len sx) (.num 5), [1])] =
  [(.ff, [0, 1]), (.cmp .gt (.len sx) (.num 5), [1])]

-- The decimal stage turns `str.to_int(x) ≥ 10` into a membership.
#guard pass.reduce runEnv 1000 [(.cmp .ge (.stoi sx) (.num 10), [0])] =
  [(.inRe sx (.concat (.star (.lit [48])) (.union (.concat (.lit [57]) .empty)
    (.concat (.concat (.concat (.lit []) (span 49 57)) (.concat (span 48 57) (.lit [])))
      (.star (span 48 57))))), [0])]

-- Without assumptions, `compile` takes the conjunction, and `true` follows.
#guard pass.reduce runEnv 1000
    [(.or (.cmp .le (.len sx) (.num 1)) (.inRe sx (.star (span 97 98))), []),
      (.not (.cmp .lt (.len sx) (.num 4)), [])] =
  [(.inRe sx (.inter .all (.inter (.union (.loop .allchar 0 (some 1)) (.star (span 97 98)))
      (.comp (.loop .allchar 0 (some 3))))), []), (.tt, [])]

-- `|x| ≥ n` is not regular, so `reduce` leaves the formulas alone.
#guard pass.reduce runEnv 1000
    [(.cmp .ge (.len sx) (.var .int 0), [0]), (.inRe sx (.star (span 97 98)), [1])] =
  [(.cmp .ge (.len sx) (.var .int 0), [0]), (.inRe sx (.star (span 97 98)), [1])]

-- `replace_preimage` with the needle `a` and the replacement `b` turns
-- `[b-z]*` into `[b-z]* (a [b-z]*){0,1}` and records it in the memo
-- `regular_compiler::occurrence_languages` (`insert_or_assign`), and the
-- next call finds it there (`occurrence_languages.find`).
#guard
  let C := span 98 122
  let calls : List (List Ch × List Ch × Re) :=
    [([97], [98], .star C), ([97], [98], occ C [97] 1)]
  knownCounts (replacePreRun ZRE.dchar (rangeSingle 255) (calls.take 1) fun _ => none).1
      [97] (occ C [97] 1) = some (C, 1) ∧
    (replacePreRun ZRE.dchar (rangeSingle 255) calls fun _ => none).2 =
      [some (occ C [97] 1), some (occ C [97] 2)]

end Z3SeqProofs.SeqRegular.Compiler.Instance
