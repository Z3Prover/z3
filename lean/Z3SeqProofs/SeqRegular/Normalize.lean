import Z3SeqProofs.SeqRegular.Atom
import Z3SeqProofs.SeqRegular.Preimage
import Z3SeqProofs.SeqRegular.Morphism

/-
`regular_compiler::normalize` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
rewrites a formula bottom up before `translate` reads it. In its structural
mode, which `regular_compiler::compile` runs, it answers each application
`cur` with `normalize_node(cur, args)` on the answers `args` for its
arguments, and keeps the answers in the cache `normalized`.
`NOps.normalizeNode` follows `regular_compiler::normalize_node` case by case,
with `none` for a throw. `normalizeNode_sound`: when the new arguments have
the values of the arguments of `t`, the answer has the value of `t`. The
rewrites, in the order in which the C++ tries them:

* N1: `and`, `or` and `not` are rebuilt with `bool_rewriter`
  (`regular_compiler::boolean` and `regular_compiler::neg`).
* Every other application is rebuilt with `mk_app` on the new arguments, as
  `e`, and then rewritten (`rewriteApp`):
  * N2: `x = x` is `true`.
  * N3: `x = y`, for chains `x` and `y` of `str.replace_all _ "a" v` over one
    source `s` (`regular_compiler::replacement_chain`) with at least one
    needle between them, is `s ∈ (Σ ∖ D)*`, where `D` holds the letters whose
    images under the two chains differ. The C++ gives up unless the two
    images of each needle have the same length
    (`regular_compiler::replacement_equality`, `replEq_sound`).
  * N4: `ite(c, 1, 0) = 1` is `c` and `ite(c, 1, 0) = 0` is `¬c`, in both
    orders (`iteEq_sound`).
  * N5: an integer `+`, `-` or unary `-` is its constant when `affine` finds
    no term in it, and its term `t` when `affine` finds `1·t + 0`.
  * N6: `str.substr s 0 n` is `s` when `affine` finds the same sum for `n`
    and for `str.len s`.
  * N7 and N8 (`concatReplace_sound`): let `x` be the cut of `s` through its
    first `c` and `y` the cut after it, as `regular_compiler::first_cut`
    reads them (`firstCut_sound`). Then `str.replace x "c" v ++ y` is
    `str.replace s "c" v` (N7, `replace_cut_once`), and
    `str.replace x "c" v ++ str.replace y "c" v` is
    `str.replace (str.replace s "c" v) "c" v` when `v` is a literal with no
    `c` (N8, `replace_cut_twice`).
  * Otherwise `e`.

`CacheSound` says that each answer in a cache has the value of its term. The
cache `normalized` starts empty, with each `regular_compiler`, which
`seq_regular_simplifier::reduce` creates, and without definitions its only
insertion is `cache[cur] = normalize_node(to_app(cur), args)` in
`regular_compiler::normalize`. `CacheSound.insert` shows that this insertion
keeps the cache right, since the arguments of `cur` are in the cache by then
(the `ready` test), and `normalizeNode_step` that `normalize_node` is a right
step. So without definitions `normalize` answers each formula with a formula
of the same value (its result `cache[e]`).

`NOps` gives what `normalize_node` asks of the terms: their arguments and
shapes, `mk_app`, literals, numerals, sorts, and the terms that it builds.
`Val` gives the values of the terms: the truth of formulas, the words of
strings and the numbers of integers. `NOps.Sound` says that the values agree
with the shapes, the oracles and the builders.

What the model leaves out:

* The step budget and the cancellation checks (`regular_compiler::tick`)
  only make the rewrite fail, so the model has none of them.
  `regular_compiler::keep` only keeps terms alive.
* `regular_compiler::affine` is the oracle `aff`. Its memo `linears` keeps
  every answer, and `linears.emplace` never overwrites one, so `affine` gives
  a term the same answer each time. `AffSound` says that the answers are
  right, and `AffSound.insert` that the memo stays right: an answer that it
  adds is one step of `affine` (`affStep`) over the answers in the memo.
  `affineGo` is `affine` without the memo, and throws past the depth limit of
  `affine` (the test `depth > 256`). `affine` only meets integer terms here,
  whose sums have integer coefficients and constants, so `Int` stands for
  `rational`. The terms of a sum are a `std::map`. The model lists them, each
  once, in some order, and compares two sums up to that order (`Same`).
* `replacement_chain` stops at the bottom of the chain, and `chainGo` throws
  when `fuel` runs out. They agree for `fuel` above the depth of the term,
  and `normalizeNode_sound` holds for every `fuel`.
* The candidates of `regular_compiler::first_cut` are a `std::set`, which
  the loop goes through in the order of their addresses. The model goes
  through the terms of the sum of `b` and then of `n`. At most one candidate
  passes a test: the prefixes need `b = 0`, whose sum has no terms, and the
  only term of the sum of `n`, and the tails need the only term of the sum of
  `b`. `affine(slen)` (in the test of the tails) only throws in `tick`, so
  the order does not change the answer, and `cutLoop_sound` holds for every
  order anyway.
* The C++ reads the operands `args[0]` and `args[1]` (in N7 and N8 of
  `regular_compiler::normalize_node`) of a concatenation `e` with two
  arguments. `ast_manager::mk_app` (`src/ast/ast.cpp`) builds `e` as
  `f(args[0], args[1])` (through `ast_manager::mk_app_core`), so these are
  the arguments of `e`, and the test `es = [a0, a1]` of `rewriteApp` always
  passes.
* `repl.contains(n)` in N8 (`zstring::contains`, `src/util/zstring.cpp`)
  searches `repl` for the factor `n`, which for `n = "c"` is `c ∈ repl`.
* `bool_rewriter`, `mk_app`, `mk_numeral`, `mk_length`, `mk_replace`,
  `mk_in_re` and the regex builders of `replacement_equality` are trusted
  (`NOps.Sound` and `ReAlg.Sound`).
* `not` has one argument, so the `[]` case of `normalizeNode` never happens.
* `regular_compiler::compile_definitions` sets up definitions and clears the
  cache (`normalized.clear()`). With definitions (the `expand` branch of
  `regular_compiler::normalize`), `normalize` also answers the definition
  formulas with `true` and the defined constants with the answers for their
  definitions. These keep the values only where the definitions hold, and are
  left out here. The decimal and the scalar modes
  (`normalization_kind::decimal` and `normalization_kind::scalar`) have
  caches of their own, and rewrite with `regular_compiler::lower_decimal` and
  `regular_compiler::lower_scalar` instead of `normalize_node`.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

open Z3SeqProofs.Str

/-! ## Values -/

/-- The value of a term: the truth of a formula, the word of a string, the
number of an integer, and `other` for the terms of the other sorts. -/
inductive Val (σ Ω : Type) where
  | prop (p : Prop)
  | str (w : List σ)
  | int (n : Int)
  | other (o : Ω)

namespace Val

variable {σ Ω : Type}

/-- The truth of a formula, and `False` for the other values. -/
def holds : Val σ Ω → Prop
  | .prop p => p
  | _ => False

/-- The word of a string, and `ε` for the other values. -/
def word : Val σ Ω → List σ
  | .str w => w
  | _ => []

/-- The number of an integer, and `0` for the other values. -/
def num : Val σ Ω → Int
  | .int n => n
  | _ => 0

end Val

/-! ## Sums -/

/-- The operators that `regular_compiler::affine` adds up: `a.is_add`,
`a.is_sub` and `a.is_uminus`. -/
inductive ArithOp where
  | add
  | sub
  | neg
  deriving DecidableEq

namespace ArithOp

/-- The value of an application of the operator. -/
def eval : ArithOp → List Int → Int
  | .add, vs => vs.sum
  | .sub, [] => 0
  | .sub, v :: vs => v - vs.sum
  | .neg, vs => -vs.sum

/-- The sign of argument `i` (`sign` in `regular_compiler::affine`). -/
def sign (op : ArithOp) (i : Nat) : Int :=
  if op = .neg ∨ (op = .sub ∧ 0 < i) then -1 else 1

/-- The arguments from `i` on, each with its sign. -/
def signedSum (op : ArithOp) : Nat → List Int → Int
  | _, [] => 0
  | i, v :: vs => op.sign i * v + signedSum op (i + 1) vs

theorem signedSum_add (i : Nat) (vs : List Int) : ArithOp.add.signedSum i vs = vs.sum := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih => simp [signedSum, sign, ih]

theorem signedSum_neg (i : Nat) (vs : List Int) : ArithOp.neg.signedSum i vs = -vs.sum := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [signedSum, sign, ih, List.sum_cons]
    simp
    omega

theorem signedSum_sub_succ (i : Nat) (vs : List Int) :
    ArithOp.sub.signedSum (i + 1) vs = -vs.sum := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [signedSum, sign, ih, List.sum_cons]
    simp
    omega

theorem eval_eq_signedSum (op : ArithOp) (vs : List Int) : op.eval vs = op.signedSum 0 vs := by
  cases op with
  | add => exact (signedSum_add 0 vs).symm
  | neg => exact (signedSum_neg 0 vs).symm
  | sub =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [eval, signedSum, signedSum_sub_succ 0 vs]
      simp [sign]
      omega

end ArithOp

/-! ## Terms -/

/-- The shapes of the terms that `normalize_node` and `affine` read. -/
inductive Shape (E : Type) where
  /-- `m.is_and`. The conjuncts are the arguments of the term. -/
  | and
  /-- `m.is_or` -/
  | or
  /-- `m.is_not` -/
  | not
  /-- `m.is_eq`: an equation `x = y` of any sort. -/
  | eq (x y : E)
  /-- `m.is_ite` -/
  | ite (c y n : E)
  /-- `a.is_add`, `a.is_sub` and `a.is_uminus` -/
  | arith (op : ArithOp) (xs : List E)
  /-- `a.is_mul` -/
  | mul (xs : List E)
  /-- `u.str.is_extract`: `str.substr s b n`, of any sequence sort. -/
  | extract (s b n : E)
  /-- `u.str.is_concat` -/
  | concat (xs : List E)
  /-- `u.str.is_replace`: `str.replace s u v`. -/
  | replace (s u v : E)
  /-- `u.str.is_replace_all`: `str.replace_all s u v`. -/
  | replaceAll (s u v : E)
  /-- The ternary `u.str.is_index`: `str.indexof s y i`. -/
  | index (s y i : E)
  | other

/-- What `normalize` asks of the terms. -/
structure NOps (E R σ : Type) where
  /-- The arguments of an application, and `none` for the terms that are not
  applications (the `is_app` test of `regular_compiler::normalize`). -/
  args : E → Option (List E)
  /-- `m.mk_app(t->get_decl(), args)`: the function of `t` applied to new
  arguments. -/
  rebuild : E → List E → E
  /-- The shape of a term. -/
  view : E → Shape E
  /-- `a.is_numeral`, for the numerals of sort `Int` or `Real` whose value is
  an integer. -/
  num? : E → Option Int
  /-- `u.str.is_string`: the string literals. -/
  lit? : E → Option (List σ)
  /-- `a.is_int` of the sort of a term. -/
  isInt : E → Bool
  /-- `u.is_string` of the sort of a term. -/
  isStr : E → Bool
  /-- The letters of a word as a `std::set<unsigned>`: each once, in the
  order of the set. -/
  setOf : List σ → List σ
  /-- `regular_compiler::boolean`: `br.mk_and` and `br.mk_or`. -/
  bool : Bool → List E → E
  /-- `regular_compiler::neg`: `br.mk_not`. -/
  neg : E → E
  /-- `m.mk_true` -/
  mkTrue : E
  /-- `a.mk_numeral(n, true)` -/
  mkNum : Int → E
  /-- `u.str.mk_length` -/
  mkLen : E → E
  /-- `u.str.mk_replace` -/
  mkReplace : E → E → E → E
  /-- `u.re.mk_in_re` -/
  mkInRe : E → R → E

/-- The shapes and the oracles of `O` agree with the values `val` of the
terms, and the memberships that `O` builds have the languages of `A`. -/
structure NOps.Sound {E R σ Ω : Type} [DecidableEq σ] (O : NOps E R σ) (A : ReAlg R σ)
    (val : E → Val σ Ω) : Prop where
  int_val : ∀ {x}, O.isInt x = true → val x = .int (val x).num
  str_val : ∀ {x}, O.isStr x = true → val x = .str (val x).word
  rebuild_val : ∀ {t ts xs}, O.args t = some ts → xs.map val = ts.map val →
    val (O.rebuild t xs) = val t
  and_val : ∀ {t ts}, O.view t = .and → O.args t = some ts →
    val t = .prop (∀ x ∈ ts, (val x).holds)
  or_val : ∀ {t ts}, O.view t = .or → O.args t = some ts →
    val t = .prop (∃ x ∈ ts, (val x).holds)
  not_val : ∀ {t ts}, O.view t = .not → O.args t = some ts →
    ∃ x, ts = [x] ∧ val t = .prop ¬ (val x).holds
  eq_val : ∀ {e x y}, O.view e = .eq x y → val e = .prop (val x = val y)
  eq_sort : ∀ {e x y}, O.view e = .eq x y → O.isInt x = O.isInt y
  ite_val : ∀ {e c y n}, O.view e = .ite c y n →
    val c = .prop (val c).holds ∧ ((val c).holds → val e = val y) ∧
      (¬ (val c).holds → val e = val n)
  ite_sort : ∀ {e c y n}, O.view e = .ite c y n →
    O.isInt y = O.isInt e ∧ O.isInt n = O.isInt e
  num_val : ∀ {x n}, O.num? x = some n → O.isInt x = true → val x = .int n
  num_eq : ∀ {x y m n}, O.num? x = some m → O.num? y = some n → O.isInt x = O.isInt y →
    (val x = val y ↔ m = n)
  lit_val : ∀ {x u}, O.lit? x = some u → O.isStr x = true ∧ val x = .str u
  arith_val : ∀ {e op xs}, O.view e = .arith op xs → O.isInt e = true →
    (∀ x ∈ xs, O.isInt x = true) ∧ (val e).num = op.eval (xs.map fun x => (val x).num)
  mul_val : ∀ {e x y}, O.view e = .mul [x, y] → O.isInt e = true →
    O.isInt x = true ∧ O.isInt y = true ∧ (val e).num = (val x).num * (val y).num
  extract_sort : ∀ {e s b n}, O.view e = .extract s b n →
    O.isInt b = true ∧ O.isInt n = true ∧ O.isStr e = O.isStr s
  extract_val : ∀ {e s b n}, O.view e = .extract s b n → O.isStr s = true →
    (val e).word = substr (val s).word (val b).num (val n).num
  extract_whole : ∀ {e s b n}, O.view e = .extract s b n → val b = .int 0 →
    val n = val (O.mkLen s) → val e = val s
  concat_sort : ∀ {e xs}, O.view e = .concat xs → ∀ x ∈ xs, O.isStr x = O.isStr e
  concat_val : ∀ {e xs}, O.view e = .concat xs → O.isStr e = true →
    (val e).word = (xs.map fun x => (val x).word).flatten
  replace_sort : ∀ {e s u v}, O.view e = .replace s u v →
    O.isStr s = O.isStr u ∧ O.isStr v = O.isStr u ∧ O.isStr e = O.isStr u
  replace_val : ∀ {e s u v}, O.view e = .replace s u v → O.isStr u = true →
    (val e).word = replace (val s).word (val u).word (val v).word
  replaceAll_sort : ∀ {e s u v}, O.view e = .replaceAll s u v →
    O.isStr s = O.isStr u ∧ O.isStr v = O.isStr u ∧ O.isStr e = O.isStr u
  replaceAll_val : ∀ {e s u v a}, O.view e = .replaceAll s u v → O.isStr u = true →
    (val u).word = [a] → (val e).word = replaceAllChar (val s).word a (val v).word
  index_sort : ∀ {t s y i}, O.view t = .index s y i →
    O.isStr s = O.isStr y ∧ O.isInt i = true ∧ O.isInt t = true
  index_val : ∀ {t s y i}, O.view t = .index s y i → O.isStr s = true →
    (val t).num = indexOf (val s).word (val y).word (val i).num
  mem_setOf : ∀ {c l}, c ∈ O.setOf l ↔ c ∈ l
  bool_and : ∀ xs, val (O.bool true xs) = .prop (∀ x ∈ xs, (val x).holds)
  bool_or : ∀ xs, val (O.bool false xs) = .prop (∃ x ∈ xs, (val x).holds)
  neg_val : ∀ x, val (O.neg x) = .prop ¬ (val x).holds
  mkTrue_val : val O.mkTrue = .prop True
  mkNum_val : ∀ n, O.isInt (O.mkNum n) = true ∧ val (O.mkNum n) = .int n
  mkLen_val : ∀ s, O.isInt (O.mkLen s) = true ∧
    (O.isStr s = true → (val (O.mkLen s)).num = (val s).word.length)
  mkReplace_val : ∀ {s u v}, O.isStr s = true → O.isStr u = true → O.isStr v = true →
    O.isStr (O.mkReplace s u v) = true ∧
      (val (O.mkReplace s u v)).word = replace (val s).word (val u).word (val v).word
  mkInRe_val : ∀ {s} r, O.isStr s = true → val (O.mkInRe s r) = .prop (A.L r (val s).word)

/-! ## `linear` -/

namespace AffineForm

variable {E : Type} [DecidableEq E]

/-- The value of a list of terms. -/
def sumT (v : E → Int) (ts : List (E × Int)) : Int := (ts.map (termValue v)).sum

/-- `terms[e]`: the coefficient of `e`. -/
def coeff (ts : List (E × Int)) (e : E) : Int := ((ts.filter fun p => p.1 = e).map (·.2)).sum

/-- `terms[e] = c`, which erases `e` when `c` is zero (in
`regular_compiler::linear::add`). -/
def upd (ts : List (E × Int)) (e : E) (c : Int) : List (E × Int) :=
  ts.filter (fun p => p.1 ≠ e) ++ if c = 0 then [] else [(e, c)]

/-- The loop of `regular_compiler::linear::add` over the terms of `b`. -/
def addTerms (s : Int) : List (E × Int) → List (E × Int) → List (E × Int)
  | ts, [] => ts
  | ts, b :: bs => addTerms s (upd ts b.1 (coeff ts b.1 + s * b.2)) bs

/-- `l.add(b, s)` (`regular_compiler::linear::add`): `l + s·b`. -/
def add (l b : AffineForm E) (s : Int) : AffineForm E :=
  ⟨addTerms s l.terms b.terms, l.const + s * b.const⟩

/-- `l == l'` (`operator==` of `regular_compiler::linear`). The C++ compares
two `std::map`s, the model the lists of their terms up to order. -/
def Same (l l' : AffineForm E) : Prop := l.const = l'.const ∧ l.terms.Perm l'.terms

instance (l l' : AffineForm E) : Decidable (l.Same l') :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq E] in
theorem sumT_nil (v : E → Int) : sumT v [] = 0 := rfl

omit [DecidableEq E] in
theorem sumT_cons (v : E → Int) (p : E × Int) (ts : List (E × Int)) :
    sumT v (p :: ts) = p.2 * v p.1 + sumT v ts := by
  simp [sumT, termValue]

omit [DecidableEq E] in
theorem sumT_append (v : E → Int) (ts us : List (E × Int)) :
    sumT v (ts ++ us) = sumT v ts + sumT v us := by
  simp [sumT]

theorem sumT_split (v : E → Int) (ts : List (E × Int)) (e : E) :
    sumT v ts = sumT v (ts.filter fun p => p.1 ≠ e) + coeff ts e * v e := by
  induction ts with
  | nil => simp [sumT, coeff]
  | cons p ts ih =>
    by_cases h : p.1 = e
    · have hf : (p :: ts).filter (fun p => p.1 ≠ e) = ts.filter fun p => p.1 ≠ e := by
        simp [h]
      have hc : coeff (p :: ts) e = p.2 + coeff ts e := by
        simp [coeff, h]
      rw [hf, hc, sumT_cons, ih, h, Int.add_mul]
      omega
    · have hf : (p :: ts).filter (fun p => p.1 ≠ e) = p :: ts.filter fun p => p.1 ≠ e := by
        simp [h]
      have hc : coeff (p :: ts) e = coeff ts e := by
        simp [coeff, h]
      rw [hf, hc, sumT_cons, sumT_cons, ih]
      omega

theorem sumT_upd (v : E → Int) (ts : List (E × Int)) (e : E) (c : Int) :
    sumT v (upd ts e c) = sumT v ts + (c - coeff ts e) * v e := by
  have hx : sumT v (if c = 0 then [] else [(e, c)]) = c * v e := by
    by_cases hc : c = 0
    · simp [hc, sumT]
    · simp [hc, sumT, termValue]
  rw [upd, sumT_append, hx, sumT_split v ts e, Int.sub_mul]
  omega

theorem sumT_addTerms (v : E → Int) (s : Int) :
    ∀ (ts bs : List (E × Int)), sumT v (addTerms s ts bs) = sumT v ts + s * sumT v bs
  | ts, [] => by simp [addTerms, sumT]
  | ts, b :: bs => by
    rw [addTerms, sumT_addTerms v s _ bs, sumT_upd, sumT_cons,
      show coeff ts b.1 + s * b.2 - coeff ts b.1 = s * b.2 by omega, Int.mul_add,
      Int.mul_assoc]
    omega

omit [DecidableEq E] in
theorem value_eq_sumT (l : AffineForm E) (v : E → Int) : l.value v = sumT v l.terms + l.const :=
  rfl

/-- `add` adds the values: `l + s·b`. -/
theorem value_add (l b : AffineForm E) (s : Int) (v : E → Int) :
    (l.add b s).value v = l.value v + s * b.value v := by
  simp only [value_eq_sumT, add, sumT_addTerms, Int.mul_add]
  omega

omit [DecidableEq E] in
theorem value_same {l l' : AffineForm E} (h : l.Same l') (v : E → Int) :
    l.value v = l'.value v := by
  rw [value_of_perm h.2 v, h.1]
  rfl

theorem upd_keys {P : E → Prop} {ts : List (E × Int)} {e : E} (c : Int)
    (hts : ∀ p ∈ ts, P p.1) (he : P e) : ∀ p ∈ upd ts e c, P p.1 := by
  intro p hp
  rw [upd, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hts p (List.mem_filter.mp hp).1
  · split at hp
    · cases hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact he

theorem addTerms_keys {P : E → Prop} (s : Int) :
    ∀ {ts bs : List (E × Int)}, (∀ p ∈ ts, P p.1) → (∀ p ∈ bs, P p.1) →
      ∀ p ∈ addTerms s ts bs, P p.1
  | _, [], hts, _ => hts
  | _, b :: _, hts, hbs => by
    simp only [addTerms]
    exact addTerms_keys s (upd_keys _ hts (hbs b List.mem_cons_self))
      fun p hp => hbs p (List.mem_cons_of_mem b hp)

theorem add_keys {P : E → Prop} {l b : AffineForm E} (s : Int) (hl : ∀ p ∈ l.terms, P p.1)
    (hb : ∀ p ∈ b.terms, P p.1) : ∀ p ∈ (l.add b s).terms, P p.1 :=
  addTerms_keys s hl hb

end AffineForm

/-! ## `affine` -/

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] (O : NOps E R σ)

/-- `result.add(affine(xᵢ), signᵢ)` for the arguments `xᵢ` from `i` on (the
loop over the arguments in `regular_compiler::affine`), with `rec` for the
recursive calls. -/
def sumArgs (rec : E → Option (AffineForm E)) (op : ArithOp) :
    Nat → List E → AffineForm E → Option (AffineForm E)
  | _, [], acc => some acc
  | i, x :: xs, acc =>
    match rec x with
    | some l => sumArgs rec op (i + 1) xs (acc.add l (op.sign i))
    | none => none

/-- One call of `regular_compiler::affine` that the memo does not answer,
with `rec` for its recursive calls. -/
def affStep (rec : E → Option (AffineForm E)) (e : E) : Option (AffineForm E) :=
  match O.num? e with
  | some n => some ⟨[], n⟩
  | none =>
    match O.view e with
    | .arith op xs => sumArgs rec op 0 xs ⟨[], 0⟩
    | .mul [x, y] =>
      match O.num? x, O.num? y with
      | some n, _ => (rec y).map fun l => AffineForm.add ⟨[], 0⟩ l n
      | none, some n => (rec x).map fun l => AffineForm.add ⟨[], 0⟩ l n
      | none, none => some ⟨[(e, 1)], 0⟩
    | _ => some ⟨[(e, 1)], 0⟩

/-- `regular_compiler::affine` without the memo, with the depth counted down
in `fuel`, which is `257 - depth` (the test `depth > 256`). -/
def affineGo : Nat → E → Option (AffineForm E)
  | 0, _ => none
  | fuel + 1, e => O.affStep (affineGo fuel) e

/-- The answers of `aff` are right: the sum for an integer term has integer
terms and the value of the term. -/
def AffSound (val : E → Val σ Ω) (aff : E → Option (AffineForm E)) : Prop :=
  ∀ {e l}, aff e = some l → O.isInt e = true →
    (∀ p ∈ l.terms, O.isInt p.1 = true) ∧ (val e).num = l.value fun x => (val x).num

variable {O}

theorem sumArgs_sound {val : E → Val σ Ω} {rec : E → Option (AffineForm E)}
    (hrec : O.AffSound val rec) (op : ArithOp) :
    ∀ {i : Nat} {xs : List E} {acc l : AffineForm E}, sumArgs rec op i xs acc = some l →
      (∀ x ∈ xs, O.isInt x = true) → (∀ p ∈ acc.terms, O.isInt p.1 = true) →
      (∀ p ∈ l.terms, O.isInt p.1 = true) ∧
        l.value (fun x => (val x).num) =
          acc.value (fun x => (val x).num) + op.signedSum i (xs.map fun x => (val x).num)
  | _, [], acc, l, h, _, hacc => by
    cases h
    exact ⟨hacc, by simp [ArithOp.signedSum]⟩
  | i, x :: xs, acc, l, h, hxs, hacc => by
    simp only [sumArgs] at h
    split at h
    · rename_i lx hx
      have hxi := hxs x List.mem_cons_self
      obtain ⟨hk, hv⟩ := hrec hx hxi
      obtain ⟨hk', hv'⟩ := sumArgs_sound hrec op h (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        (AffineForm.add_keys (P := fun x => O.isInt x = true) _ hacc hk)
      refine ⟨hk', ?_⟩
      rw [hv', AffineForm.value_add, ← hv, List.map_cons, ArithOp.signedSum]
      omega
    · cases h

variable [DecidableEq σ] {A : ReAlg R σ} {val : E → Val σ Ω}

/-- One step of `affine` over sound answers is sound. -/
theorem affStep_sound (hO : O.Sound A val) {rec : E → Option (AffineForm E)}
    (hrec : O.AffSound val rec) : O.AffSound val (O.affStep rec) := by
  intro e l h he
  have leaf : ∀ {l : AffineForm E}, some ⟨[(e, 1)], 0⟩ = some l →
      (∀ p ∈ l.terms, O.isInt p.1 = true) ∧ (val e).num = l.value fun x => (val x).num := by
    intro l h
    cases h
    refine ⟨fun p hp => ?_, by simp [AffineForm.value, AffineForm.termValue]⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact he
  unfold affStep at h
  split at h
  · rename_i n hn
    cases h
    refine ⟨fun p hp => (nomatch hp), ?_⟩
    rw [hO.num_val hn he]
    simp [AffineForm.value, Val.num]
  · split at h
    · rename_i op xs hv
      obtain ⟨hxs, hval⟩ := hO.arith_val hv he
      obtain ⟨hk, hl⟩ := sumArgs_sound hrec op h hxs fun p hp => nomatch hp
      refine ⟨hk, ?_⟩
      rw [hval, hl, ArithOp.eval_eq_signedSum]
      simp [AffineForm.value]
    · rename_i x y hv
      obtain ⟨hx, hy, hval⟩ := hO.mul_val hv he
      split at h
      · rename_i n hn
        obtain ⟨ly, hly, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hk, hl⟩ := hrec hly hy
        refine ⟨AffineForm.add_keys (P := fun x => O.isInt x = true) _
          (fun p hp => nomatch hp) hk, ?_⟩
        rw [AffineForm.value_add, ← hl, hval, hO.num_val hn hx]
        simp [AffineForm.value, Val.num]
      · rename_i n hn
        obtain ⟨lx, hlx, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hk, hl⟩ := hrec hlx hx
        refine ⟨AffineForm.add_keys (P := fun x => O.isInt x = true) _
          (fun p hp => nomatch hp) hk, ?_⟩
        rw [AffineForm.value_add, ← hl, hval, hO.num_val hn hy]
        simp [AffineForm.value, Val.num, Int.mul_comm]
      · exact leaf h
    · exact leaf h

/-- `affine` without the memo is sound. -/
theorem affineGo_sound (hO : O.Sound A val) : ∀ k, O.AffSound val (O.affineGo k)
  | 0 => fun h _ => by simp [affineGo] at h
  | k + 1 => affStep_sound hO (affineGo_sound hO k)

/-- `linears.emplace(e, result)` (in `regular_compiler::affine`) keeps the
memo sound. `affine` computes `result` from the answers of its recursive
calls, which are in the memo by then and are never overwritten: `result` is
one step of `affine` over the memo. -/
theorem AffSound.insert (hO : O.Sound A val) {memo : E → Option (AffineForm E)}
    (hmemo : O.AffSound val memo) {e : E} {l : AffineForm E} (h : O.affStep memo e = some l) :
    O.AffSound val fun x => if x = e then some l else memo x := by
  intro x l' hx hxi
  dsimp only at hx
  split at hx
  · rename_i hxe
    subst hxe
    cases hx
    exact affStep_sound hO hmemo h hxi
  · exact hmemo hx hxi

end NOps

/-! ## `replacement_equality` -/

namespace ReAlg

variable {R σ : Type} [DecidableEq σ] (A : ReAlg R σ)

/-- The loop of `regular_compiler::replacement_equality` over the letters
`cs` of the alphabet, with the images `left c` and `right c` of each: `none`
when two images differ in length, and else the join onto `d` of the letters
whose images differ. -/
def differ (left right : σ → List σ) : List σ → R → Option R
  | [], d => some d
  | c :: cs, d =>
    if (left c).length = (right c).length then
      differ left right cs (if left c = right c then d else A.join d (A.lit [c]))
    else none

end ReAlg

namespace ReAlg.Sound

variable {R σ : Type} [DecidableEq σ] {A : ReAlg R σ}

/-- `differ` succeeds when the images of each letter have the same length,
and it adds the letters whose images differ. -/
theorem L_differ (hA : A.Sound) (left right : σ → List σ) :
    ∀ {cs : List σ} {d D : R}, A.differ left right cs d = some D →
      (∀ c ∈ cs, (left c).length = (right c).length) ∧
        ∀ w, A.L D w ↔ A.L d w ∨ ∃ c ∈ cs, w = [c] ∧ left c ≠ right c
  | [], d, D, h => by
    simp only [ReAlg.differ, Option.some.injEq] at h
    subst h
    exact ⟨fun c hc => (nomatch hc), fun w => by simp⟩
  | c :: cs, d, D, h => by
    simp only [ReAlg.differ] at h
    split at h
    · rename_i hlen
      obtain ⟨h1, h2⟩ := L_differ hA left right h
      have hd : ∀ w, A.L (if left c = right c then d else A.join d (A.lit [c])) w ↔
          A.L d w ∨ (w = [c] ∧ left c ≠ right c) := by
        intro w
        split
        · rename_i heq
          simp [heq]
        · rename_i hne
          rw [hA.L_join, hA.L_lit]
          simp [hne]
      refine ⟨fun c' hc' => ?_, fun w => ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hlen
        · exact h1 c' hc'
      · rw [h2 w, hd w]
        constructor
        · rintro ((h | ⟨rfl, hne⟩) | ⟨c', hc', rfl, hne⟩)
          · exact .inl h
          · exact .inr ⟨c, List.mem_cons.mpr (.inl rfl), rfl, hne⟩
          · exact .inr ⟨c', List.mem_cons.mpr (.inr hc'), rfl, hne⟩
        · rintro (h | ⟨c', hc', rfl, hne⟩)
          · exact .inl (.inl h)
          · rcases List.mem_cons.mp hc' with rfl | hc'
            · exact .inl (.inr ⟨rfl, hne⟩)
            · exact .inr ⟨c', hc', rfl, hne⟩
    · cases h

end ReAlg.Sound

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] (O : NOps E R σ)

/-- `regular_compiler::replacement_chain`: the pairs `(a, v)` of the
`str.replace_all _ "a" v` around `e`, from the outside in, and the source under
them. The C++ loop ends because terms are finite, the model when `fuel` runs
out (`none`). -/
def chainGo : Nat → E → Option (List (σ × List σ) × E)
  | 0, _ => none
  | fuel + 1, e =>
    match O.view e with
    | .replaceAll s u v =>
      match O.lit? u, O.lit? v with
      | some [a], some w => (chainGo fuel s).map fun p => ((a, w) :: p.1, p.2)
      | _, _ => some ([], e)
    | _ => some ([], e)

/-- `alphabet` (in `regular_compiler::replacement_equality`): the needles of
both chains, as a `std::set`. -/
def alphabet (left right : List (σ × List σ)) : List σ :=
  O.setOf (left.map Prod.fst ++ right.map Prod.fst)

/-- `regular_compiler::replacement_equality` on `x = y`: `none` when `fuel`
runs out, `some none` for `nullptr`, and else the membership that it
builds. -/
def replEq (A : ReAlg R σ) (fuel : Nat) (x y : E) : Option (Option E) :=
  match O.chainGo fuel x, O.chainGo fuel y with
  | some (left, src), some (right, src') =>
    if src = src' ∧ O.alphabet left right ≠ [] then
      match A.differ (fun c => characterImage c left) (fun c => characterImage c right)
          (O.alphabet left right) A.empty with
      | some d => some (some (O.mkInRe src (A.star (A.meet A.character (A.complement d)))))
      | none => some none
    else some none
  | _, _ => none

/-- One round of the loop of `regular_compiler::normalize_node` over the two
orders of an equation: `x` is `ite(c, 1, 0)` and `y` the numeral `1` or
`0`. -/
def iteEq (x y : E) : Option E :=
  match O.view x with
  | .ite c yes no =>
    if O.num? yes = some 1 ∧ O.num? no = some 0 then
      if O.num? y = some 1 then some c
      else if O.num? y = some 0 then some (O.neg c)
      else none
    else none
  | _ => none

variable {O} {A : ReAlg R σ} {val : E → Val σ Ω}

omit [DecidableEq E] in
/-- A chain `[(a₁, v₁), …]` over `src` gives the word
`replace_all(… replace_all(src, a₂, v₂) …, a₁, v₁)`. -/
theorem chainGo_sound (hO : O.Sound A val) :
    ∀ {fuel : Nat} {e : E} {p : List (σ × List σ) × E}, O.chainGo fuel e = some p →
      (O.isStr p.2 = true → val e = .str (chainApply p.1 (val p.2).word)) ∧
        (p.1 ≠ [] → O.isStr p.2 = true) ∧ (p.1 = [] → p.2 = e)
  | 0, _, _, h => by simp [chainGo] at h
  | fuel + 1, e, p, h => by
    have triv : some ([], e) = some p →
        (O.isStr p.2 = true → val e = .str (chainApply p.1 (val p.2).word)) ∧
          (p.1 ≠ [] → O.isStr p.2 = true) ∧ (p.1 = [] → p.2 = e) := by
      intro h
      cases h
      exact ⟨fun hs => hO.str_val hs, fun h => absurd rfl h, fun _ => rfl⟩
    simp only [chainGo] at h
    split at h
    · rename_i s u v hv
      split at h
      · rename_i a w hu hw
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hqv, hqs, hqe⟩ := chainGo_sound hO hq
        have huS := (hO.lit_val hu).1
        have hsort := hO.replaceAll_sort hv
        have hqS : O.isStr q.2 = true := by
          by_cases hq1 : q.1 = []
          · rw [hqe hq1]
            exact hsort.1.trans huS
          · exact hqs hq1
        refine ⟨fun _ => ?_, fun _ => hqS, fun h => nomatch h⟩
        have hval := hO.replaceAll_val (a := a) hv huS (congrArg Val.word (hO.lit_val hu).2)
        rw [hO.str_val (hsort.2.2.trans huS), hval, hqv hqS, (hO.lit_val hw).2]
        rfl
      · exact triv h
    · exact triv h

/-- `replacement_equality` is right: the source is in `(Σ ∖ D)*`, for the
letters `D` whose images differ, exactly when the two chains agree on it. -/
theorem replEq_sound (hO : O.Sound A val) (hA : A.Sound) {fuel : Nat} {x y r : E}
    (h : O.replEq A fuel x y = some (some r)) : val r = .prop (val x = val y) := by
  unfold replEq at h
  split at h
  · rename_i left src right src' hx hy
    split at h
    · rename_i hc
      obtain ⟨hsrc, hne⟩ := hc
      subst hsrc
      split at h
      · rename_i d hd
        cases h
        have hmem : ∀ {c}, c ∈ O.alphabet left right ↔
            c ∈ left.map Prod.fst ∨ c ∈ right.map Prod.fst := by
          intro c
          rw [alphabet, hO.mem_setOf, List.mem_append]
        obtain ⟨hlx, hcx, -⟩ := chainGo_sound hO hx
        obtain ⟨hly, hcy, -⟩ := chainGo_sound hO hy
        dsimp only at hlx hcx hly hcy
        have hsS : O.isStr src = true := by
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
          rcases hmem.mp hc with hc | hc
          · exact hcx fun h => by simp [h] at hc
          · exact hcy fun h => by simp [h] at hc
        obtain ⟨hlen, hL⟩ := hA.L_differ _ _ hd
        have hletters : ∀ v, A.L (A.meet A.character (A.complement d)) v ↔
            ∃ c, v = [c] ∧ ¬ A.L d [c] := by
          intro v
          rw [hA.L_meet, hA.L_character, hA.L_complement]
          constructor
          · rintro ⟨⟨c, rfl⟩, hn⟩
            exact ⟨c, rfl, hn⟩
          · rintro ⟨c, rfl, hn⟩
            exact ⟨⟨c, rfl⟩, hn⟩
        rw [hO.mkInRe_val _ hsS, hlx hsS, hly hsS, Val.str.injEq, hA.L_star,
          starL_letters hletters,
          chainApply_eq_iff (fun c hc => hmem.mpr (.inl hc)) (fun c hc => hmem.mpr (.inr hc))
            fun c hc => by rw [← characterImage_eq, ← characterImage_eq]; exact hlen c hc]
        congr 1
        apply propext
        apply forall_congr'
        intro c
        apply imp_congr_right
        intro _
        rw [hL [c], ← characterImage_eq, ← characterImage_eq]
        constructor
        · intro hn ha
          exact Classical.byContradiction fun hne' => hn (.inr ⟨c, ha, rfl, hne'⟩)
        · rintro hall (he | ⟨c', hc', hcc, hne'⟩)
          · exact hA.L_empty _ he
          · obtain rfl := List.singleton_inj.mp hcc
            exact hne' (hall hc')
      · cases h
    · cases h
  · cases h

omit [DecidableEq E] in
/-- `ite(c, 1, 0) = 1` is `c`, and `ite(c, 1, 0) = 0` is `¬c`. -/
theorem iteEq_sound (hO : O.Sound A val) {x y r : E} (hxy : O.isInt x = O.isInt y)
    (h : O.iteEq x y = some r) : val r = .prop (val x = val y) := by
  unfold iteEq at h
  split at h
  · rename_i c yes no hv
    split at h
    · rename_i hyn
      obtain ⟨hyes, hno⟩ := hyn
      obtain ⟨hc, hcy, hcn⟩ := hO.ite_val hv
      obtain ⟨hsy, hsn⟩ := hO.ite_sort hv
      have key : ∀ {m : Int}, O.num? y = some m →
          (val x = val y ↔ ((val c).holds ∧ 1 = m ∨ ¬ (val c).holds ∧ 0 = m)) := by
        intro m hm
        by_cases hh : (val c).holds
        · rw [hcy hh, hO.num_eq hyes hm (hsy.trans hxy)]
          simp [hh]
        · rw [hcn hh, hO.num_eq hno hm (hsn.trans hxy)]
          simp [hh]
      split at h
      · rename_i hy
        cases h
        rw [hc, key hy]
        congr 1
        apply propext
        simp
      · split at h
        · rename_i hy
          cases h
          rw [hO.neg_val, key hy]
          congr 1
          apply propext
          simp
        · cases h
    · cases h
  · cases h

end NOps

/-! ## Cuts at the first letter -/

deriving instance DecidableEq for Cut

namespace AffineForm

variable {E : Type}

/-- The value of a sum whose only term is `1·t`. -/
theorem value_single {l : AffineForm E} {t : E} (h : l.terms = [(t, 1)]) (v : E → Int) :
    l.value v = v t + l.const := by
  simp [value, h, termValue]

end AffineForm

section Cuts

variable {σ : Type} [DecidableEq σ]

theorem replace_of_not_mem {c : σ} {w : List σ} (v : List σ) (h : c ∉ w) :
    replace w [c] v = w := by
  rcases replace_single_cases w c v with ⟨-, hw⟩ | ⟨x, y, rfl, -, -⟩
  · exact hw
  · simp at h

theorem replace_split {c : σ} {x : List σ} (y v : List σ) (hx : c ∉ x) :
    replace (x ++ c :: y) [c] v = x ++ v ++ y := by
  rcases replace_single_cases (x ++ c :: y) c v with ⟨h, -⟩ | ⟨x', y', h, hx', hw⟩
  · simp at h
  · obtain ⟨rfl, rfl⟩ := split_single_unique h hx hx'
    exact hw

theorem replace_append_of_not_mem {c : σ} {u : List σ} (w v : List σ) (hu : c ∉ u) :
    replace (u ++ w) [c] v = u ++ replace w [c] v := by
  rcases replace_single_cases w c v with ⟨hw, hr⟩ | ⟨x, y, rfl, hx, hr⟩
  · rw [hr, replace_of_not_mem v (by simp [hu, hw])]
  · rw [hr, show u ++ (x ++ c :: y) = (u ++ x) ++ c :: y by simp,
      replace_split y v (by simp [hu, hx])]
    simp

/-- The cut of `s` through its first `c` and the cut after it: `ε` and `s`
when `s` has no `c`, and `x·c` and `y` when `s = x·c·y` with no `c` in `x`. -/
theorem cuts_cases (c : σ) (s : List σ) :
    (c ∉ s ∧ cutTerm c s .prefixIncluding = [] ∧ cutTerm c s .tailExcluding = s) ∨
      ∃ x y, s = x ++ c :: y ∧ c ∉ x ∧ cutTerm c s .prefixIncluding = x ++ [c] ∧
        cutTerm c s .tailExcluding = y := by
  simp only [cutTerm]
  rcases indexOf_single_cases c s with ⟨hc, hp⟩ | ⟨x, y, rfl, hx, hp⟩
  · refine .inl ⟨hc, ?_, ?_⟩
    · rw [hp, substr_of_nonpos _ _ (by omega)]
    · rw [hp, substr_eq_of_eq (i' := 0) (n' := s.length) (by omega) (by omega),
        List.drop_zero, List.take_length]
  · refine .inr ⟨x, y, rfl, hx, ?_, ?_⟩
    · rw [hp, substr_eq_of_eq (i' := 0) (n' := x.length + 1) (by omega) (by omega),
        List.drop_zero, take_split_cons]
    · rw [hp, substr_eq_of_eq (i' := x.length + 1) (n' := y.length) (by omega)
        (by simp <;> omega), drop_split_cons, List.take_length]

/-- N7: replacing the first `c` of the cut through the first `c`, followed by
the cut after it, replaces the first `c` of `s`. -/
theorem replace_cut_once (c : σ) (s v : List σ) :
    replace (cutTerm c s .prefixIncluding) [c] v ++ cutTerm c s .tailExcluding =
      replace s [c] v := by
  rcases cuts_cases c s with ⟨hc, hp, ht⟩ | ⟨x, y, rfl, hx, hp, ht⟩
  · rw [hp, ht, replace_of_not_mem v hc, replace_of_not_mem (w := []) v (by simp),
      List.nil_append]
  · rw [hp, ht, replace_split [] v hx, replace_split y v hx]
    simp

/-- N8: when `v` has no `c`, replacing the first `c` of both cuts replaces
the first two `c`s of `s`. -/
theorem replace_cut_twice {c : σ} (s : List σ) {v : List σ} (hv : c ∉ v) :
    replace (cutTerm c s .prefixIncluding) [c] v ++ replace (cutTerm c s .tailExcluding) [c] v =
      replace (replace s [c] v) [c] v := by
  rcases cuts_cases c s with ⟨hc, hp, ht⟩ | ⟨x, y, rfl, hx, hp, ht⟩
  · rw [hp, ht, replace_of_not_mem v hc, replace_of_not_mem (w := []) v (by simp),
      List.nil_append, replace_of_not_mem v hc]
  · rw [hp, ht, replace_split [] v hx, replace_split y v hx,
      replace_append_of_not_mem (u := x ++ v) y v (by simp [hx, hv])]
    simp

end Cuts

/-! ## `first_cut` -/

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] (O : NOps E R σ)

/-- One round of the loop of `regular_compiler::first_cut` at the candidate
`t`, for `str.substr s b n` with the sums `lb` of `b` and `ln` of `n`.
`some none` is `continue`: for a candidate that is not `str.indexof s "c" 0`,
and for one that passes neither test. `some (some (kind, c))` is
`return true`, from the test of the prefixes or of the tails, and `none` is a
throw of `affine(slen)` (in the test of the tails). -/
def cutAt (aff : E → Option (AffineForm E)) (s b : E) (lb ln : AffineForm E) (t : E) :
    Option (Option (Cut × σ)) :=
  match O.view t with
  | .index src needle off =>
    match O.lit? needle with
    | some [c] =>
      if src = s ∧ O.num? off = some 0 then
        if O.num? b = some 0 ∧ ln.terms = [(t, 1)] ∧ (ln.const = 0 ∨ ln.const = 1) then
          some (some (if ln.const = 0 then .prefixExcluding else .prefixIncluding, c))
        else
          match aff (O.mkLen s) with
          | some ls =>
            if (ln.add lb 1).Same ls ∧ lb.terms = [(t, 1)] ∧
                (lb.const = 0 ∨ lb.const = 1) then
              some (some (if lb.const = 0 then .tailIncluding else .tailExcluding, c))
            else some none
          | none => none
      else some none
    | _ => some none
  | _ => some none

/-- The loop of `regular_compiler::first_cut` over the candidates `ts`. -/
def cutLoop (aff : E → Option (AffineForm E)) (s b : E) (lb ln : AffineForm E) :
    List E → Option (Option (Cut × σ))
  | [] => some none
  | t :: ts =>
    match O.cutAt aff s b lb ln t with
    | some none => cutLoop aff s b lb ln ts
    | some (some r) => some (some r)
    | none => none

/-- `regular_compiler::first_cut`: `some (some (kind, s, c))` when it reads
`e` as the cut `kind` of `s` at its first `c`, `some none` for `false`, and
`none` for a throw. The candidates are the terms of the sums of `b` and `n`
(the set `candidates`). -/
def firstCut (aff : E → Option (AffineForm E)) (e : E) : Option (Option (Cut × E × σ)) :=
  match O.view e with
  | .extract s b n =>
    match aff b, aff n with
    | some lb, some ln =>
      match O.cutLoop aff s b lb ln (lb.terms.map Prod.fst ++ ln.terms.map Prod.fst) with
      | some (some (k, c)) => some (some (k, s, c))
      | some none => some none
      | none => none
    | _, _ => none
  | _ => some none

variable {O} [DecidableEq σ] {A : ReAlg R σ} {val : E → Val σ Ω}

/-- A candidate that passes a test of `first_cut` gives the cut that the
extract `e` is. -/
theorem cutAt_sound (hO : O.Sound A val) {aff : E → Option (AffineForm E)}
    (haff : O.AffSound val aff) {e s b n : E} (hv : O.view e = .extract s b n)
    {lb ln : AffineForm E} (hb : (val b).num = lb.value fun x => (val x).num)
    (hn : (val n).num = ln.value fun x => (val x).num) {t : E} {k : Cut} {c : σ}
    (h : O.cutAt aff s b lb ln t = some (some (k, c))) :
    O.isStr s = true ∧ val e = .str (cutTerm c (val s).word k) := by
  unfold cutAt at h
  split at h
  · rename_i src needle off ht
    split at h
    · rename_i c' hc
      split at h
      · rename_i hso
        obtain ⟨hsrc, hoff⟩ := hso
        rw [hsrc] at ht
        obtain ⟨hlit, hneedle⟩ := hO.lit_val hc
        obtain ⟨hsy, hoffI, -⟩ := hO.index_sort ht
        have hsS : O.isStr s = true := hsy.trans hlit
        have hidx : (val t).num = indexOf (val s).word [c'] 0 := by
          rw [hO.index_val ht hsS, hneedle, hO.num_val hoff hoffI]
          rfl
        obtain ⟨hbI, -, heS⟩ := hO.extract_sort hv
        refine ⟨hsS, ?_⟩
        rw [hO.str_val (heS.trans hsS), hO.extract_val hv hsS]
        split at h
        · rename_i hpre
          obtain ⟨hb0, hln, hconst⟩ := hpre
          cases h
          have hb' : (val b).num = 0 := congrArg Val.num (hO.num_val hb0 hbI)
          have hn' : (val n).num = (val t).num + ln.const :=
            hn.trans (AffineForm.value_single hln _)
          rcases hconst with h0 | h1
          · rw [ite_eq_left h0]
            simp only [cutTerm]
            congr 2 <;> omega
          · rw [ite_eq_right (by omega)]
            simp only [cutTerm]
            congr 2 <;> omega
        · split at h
          · rename_i ls hls
            split at h
            · rename_i htail
              obtain ⟨hsame, hlb, hconst⟩ := htail
              cases h
              have hb' : (val b).num = (val t).num + lb.const :=
                hb.trans (AffineForm.value_single hlb _)
              have hsum : (val n).num + 1 * (val b).num = ((val s).word.length : Int) := by
                rw [hn, hb, ← AffineForm.value_add, AffineForm.value_same hsame,
                  ← (haff hls (hO.mkLen_val s).1).2, (hO.mkLen_val s).2 hsS]
              rcases hconst with h0 | h1
              · rw [ite_eq_left h0]
                simp only [cutTerm]
                congr 2 <;> omega
              · rw [ite_eq_right (by omega)]
                simp only [cutTerm]
                congr 2 <;> omega
            · cases h
          · cases h
      · cases h
    · cases h
  · cases h

/-- Every candidate that the loop of `first_cut` accepts gives the cut that
`e` is, whatever the order of the candidates. -/
theorem cutLoop_sound (hO : O.Sound A val) {aff : E → Option (AffineForm E)}
    (haff : O.AffSound val aff) {e s b n : E} (hv : O.view e = .extract s b n)
    {lb ln : AffineForm E} (hb : (val b).num = lb.value fun x => (val x).num)
    (hn : (val n).num = ln.value fun x => (val x).num) :
    ∀ {ts : List E} {k : Cut} {c : σ}, O.cutLoop aff s b lb ln ts = some (some (k, c)) →
      O.isStr s = true ∧ val e = .str (cutTerm c (val s).word k)
  | [], _, _, h => by simp [cutLoop] at h
  | t :: ts, k, c, h => by
    simp only [cutLoop] at h
    split at h
    · exact cutLoop_sound hO haff hv hb hn h
    · rename_i r hr
      cases h
      exact cutAt_sound hO haff hv hb hn hr
    · cases h

/-- `first_cut` is right: when it reads `e` as the cut `kind` of `s` at its
first `c`, then `s` is a string and `e` is that cut. -/
theorem firstCut_sound (hO : O.Sound A val) {aff : E → Option (AffineForm E)}
    (haff : O.AffSound val aff) {e s : E} {k : Cut} {c : σ}
    (h : O.firstCut aff e = some (some (k, s, c))) :
    O.isStr s = true ∧ val e = .str (cutTerm c (val s).word k) := by
  unfold firstCut at h
  split at h
  · rename_i s' b n hv
    obtain ⟨hbI, hnI, -⟩ := hO.extract_sort hv
    split at h
    · rename_i lb ln hlb hln
      split at h
      · rename_i k' c' hl
        cases h
        exact cutLoop_sound hO haff hv (haff hlb hbI).2 (haff hln hnI).2 hl
      · cases h
      · cases h
    · cases h
  · cases h

end NOps

/-! ## `normalize_node` -/

section Congr

variable {E σ Ω : Type} {val : E → Val σ Ω} {xs ts : List E}

/-- Lists of terms with the same values agree on `∀`. -/
theorem forall_val_congr (P : Val σ Ω → Prop) (h : xs.map val = ts.map val) :
    (∀ x ∈ xs, P (val x)) ↔ ∀ x ∈ ts, P (val x) := by
  have key : ∀ l : List E, (∀ x ∈ l, P (val x)) ↔ ∀ v ∈ l.map val, P v := by simp
  rw [key xs, h, ← key ts]

/-- Lists of terms with the same values agree on `∃`. -/
theorem exists_val_congr (P : Val σ Ω → Prop) (h : xs.map val = ts.map val) :
    (∃ x ∈ xs, P (val x)) ↔ ∃ x ∈ ts, P (val x) := by
  have key : ∀ l : List E, (∃ x ∈ l, P (val x)) ↔ ∃ v ∈ l.map val, P v := by
    intro l
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨val x, List.mem_map_of_mem hx, hp⟩
    · rintro ⟨v, hv, hp⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ⟨x, hx, hp⟩
  rw [key xs, h, ← key ts]

end Congr

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] (O : NOps E R σ)

/-- The test with `first_cut` in N7 and N8 of
`regular_compiler::normalize_node`, on the operand `source` of the left
replace and the right operand `right`: `first_cut` reads `source` as the cut
of some `s` through its first `c` and `right` as the cut after it, and
`needle` is the literal `"c"`. `some (some (s, c))` when the test passes,
`some none` when it fails, and `none` for a throw of `first_cut`, which `&&`
runs on `right` only when it accepts `source`. -/
def splitCuts (aff : E → Option (AffineForm E)) (source right needle : E) :
    Option (Option (E × σ)) :=
  match O.firstCut aff source with
  | some (some (k, s, c)) =>
    match O.firstCut aff right with
    | some (some (k', s', c')) =>
      if k = .prefixIncluding ∧ k' = .tailExcluding ∧ s = s' ∧ c = c' ∧
          O.lit? needle = some [c] then some (some (s, c))
      else some none
    | some none => some none
    | none => none
  | some none => some none
  | none => none

/-- The rewrites of `str.replace(source, needle, repl) ++ a1` in
`regular_compiler::normalize_node` for the two arguments `a0` and `a1` of a
concatenation: N7 when `source` is the cut through the first `c` and `a1` the
cut after it, and N8 when `a1` replaces `needle` by `repl` in the cut after it
and the literal `repl` has no `c`. `some (some r)` for a rewrite to `r`,
`some none` for none, and `none` for a throw. -/
def concatReplace (aff : E → Option (AffineForm E)) (a0 a1 : E) : Option (Option E) :=
  match O.view a0 with
  | .replace source needle repl =>
    match O.view a1 with
    | .replace rs rn rr =>
      match O.splitCuts aff source rs needle with
      | some (some (s, c)) =>
        if rn = needle ∧ rr = repl then
          match O.lit? repl with
          | some v =>
            if c ∉ v then some (some (O.mkReplace (O.mkReplace s needle repl) needle repl))
            else some none
          | none => some none
        else some none
      | some none => some none
      | none => none
    | _ =>
      match O.splitCuts aff source a1 needle with
      | some (some (s, _)) => some (some (O.mkReplace s needle repl))
      | some none => some none
      | none => none
  | _ => some none

/-- `regular_compiler::normalize_node` after `mk_app`, on the rebuilt term `e`
with the normalized arguments `xs`: N2 `x = x`, N3 the chains of
`replacement_equality`, N4 `ite(c, 1, 0) = 1` and `= 0` in both orders, N5
the sums with no term or one term, N6 the extract of the whole string, and N7
and N8 on the concatenations of two arguments. `none` is a throw. -/
def rewriteApp (A : ReAlg R σ) (aff : E → Option (AffineForm E)) (fuel : Nat) (e : E)
    (xs : List E) : Option E :=
  match O.view e with
  | .eq x y =>
    if x = y then some O.mkTrue
    else
      match O.replEq A fuel x y with
      | some (some r) => some r
      | some none =>
        match O.iteEq x y with
        | some r => some r
        | none => some ((O.iteEq y x).getD e)
      | none => none
  | .arith _ _ =>
    if O.isInt e then
      match aff e with
      | some l =>
        match l.terms with
        | [] => some (O.mkNum l.const)
        | [(t, k)] => if l.const = 0 ∧ k = 1 then some t else some e
        | _ => some e
      | none => none
    else some e
  | .extract s b n =>
    if O.num? b = some 0 then
      match aff n, aff (O.mkLen s) with
      | some ln, some ls => if ln.Same ls then some s else some e
      | _, _ => none
    else some e
  | .concat es =>
    match xs with
    | [a0, a1] =>
      if es = [a0, a1] then
        match O.concatReplace aff a0 a1 with
        | some (some r) => some r
        | some none => some e
        | none => none
      else some e
    | _ => some e
  | _ => some e

/-- `regular_compiler::normalize_node` on the application `t` with the
normalized arguments `xs` (`args`): N1 rebuilds `and`, `or` and `not` with
`bool_rewriter`, and the other applications are rebuilt with `mk_app` and
rewritten. `none` is a throw. -/
def normalizeNode (A : ReAlg R σ) (aff : E → Option (AffineForm E)) (fuel : Nat) (t : E)
    (xs : List E) : Option E :=
  match O.view t with
  | .and => some (O.bool true xs)
  | .or => some (O.bool false xs)
  | .not =>
    match xs with
    | x :: _ => some (O.neg x)
    | [] => none
  | _ => O.rewriteApp A aff fuel (O.rebuild t xs) xs

variable {O} {A : ReAlg R σ} {val : E → Val σ Ω}

/-- The test with `first_cut` in N7 and N8 of
`regular_compiler::normalize_node` is right: `s` is a string, `needle` is
`"c"`, `source` is the cut of `s` through its first `c`, and `right` the cut
after it. -/
theorem splitCuts_sound (hO : O.Sound A val) {aff : E → Option (AffineForm E)}
    (haff : O.AffSound val aff) {source right needle s : E} {c : σ}
    (h : O.splitCuts aff source right needle = some (some (s, c))) :
    O.isStr s = true ∧ O.lit? needle = some [c] ∧
      val source = .str (cutTerm c (val s).word .prefixIncluding) ∧
      val right = .str (cutTerm c (val s).word .tailExcluding) := by
  unfold splitCuts at h
  split at h
  · rename_i k s₁ c₁ h₁
    split at h
    · rename_i k' s₂ c₂ h₂
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, rfl, hlit⟩ := hc
        cases h
        obtain ⟨hsS, hsrc⟩ := firstCut_sound hO haff h₁
        exact ⟨hsS, hlit, hsrc, (firstCut_sound hO haff h₂).2⟩
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

/-- N7 and N8 are right: the rewrite of `a0 ++ a1` is a string with the word
of `a0 ++ a1`. -/
theorem concatReplace_sound (hO : O.Sound A val) {aff : E → Option (AffineForm E)}
    (haff : O.AffSound val aff) {a0 a1 r : E} (h : O.concatReplace aff a0 a1 = some (some r)) :
    O.isStr a0 = true ∧ O.isStr r = true ∧ (val r).word = (val a0).word ++ (val a1).word := by
  unfold concatReplace at h
  split at h
  · rename_i source needle repl h0
    obtain ⟨-, hvN, h0N⟩ := hO.replace_sort h0
    split at h
    · rename_i rs rn rr h1
      split at h
      · rename_i s c hsplit
        obtain ⟨hsS, hlit, hsrc, hrs⟩ := splitCuts_sound hO haff hsplit
        obtain ⟨hnS, hnv⟩ := hO.lit_val hlit
        have hvS : O.isStr repl = true := hvN.trans hnS
        split at h
        · rename_i hrnr
          obtain ⟨hrn, hrr⟩ := hrnr
          rw [hrn, hrr] at h1
          split at h
          · rename_i v hv
            split at h
            · rename_i hcv
              cases h
              have hm := hO.mkReplace_val hsS hnS hvS
              have hm' := hO.mkReplace_val hm.1 hnS hvS
              refine ⟨h0N.trans hnS, hm'.1, ?_⟩
              rw [hm'.2, hm.2, hO.replace_val h0 hnS, hO.replace_val h1 hnS, hsrc, hrs, hnv,
                (hO.lit_val hv).2]
              exact (replace_cut_twice _ hcv).symm
            · cases h
          · cases h
        · cases h
      · cases h
      · cases h
    · split at h
      · rename_i s c hsplit
        obtain ⟨hsS, hlit, hsrc, hrs⟩ := splitCuts_sound hO haff hsplit
        obtain ⟨hnS, hnv⟩ := hO.lit_val hlit
        cases h
        have hm := hO.mkReplace_val hsS hnS (hvN.trans hnS)
        refine ⟨h0N.trans hnS, hm.1, ?_⟩
        rw [hm.2, hO.replace_val h0 hnS, hsrc, hrs, hnv]
        exact (replace_cut_once _ _ _).symm
      · cases h
      · cases h
  · cases h

/-- The rewrites of `normalize_node` after `mk_app` keep the value of `e`. -/
theorem rewriteApp_sound (hO : O.Sound A val) (hA : A.Sound)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {fuel : Nat} {e r : E}
    {xs : List E} (h : O.rewriteApp A aff fuel e xs = some r) : val r = val e := by
  unfold rewriteApp at h
  split at h
  · rename_i x y hv
    have hval := hO.eq_val hv
    split at h
    · rename_i hxy
      cases h
      subst hxy
      rw [hO.mkTrue_val, hval]
      simp
    · split at h
      · rename_i r' hr
        cases h
        exact (replEq_sound hO hA hr).trans hval.symm
      · split at h
        · rename_i r' hr
          cases h
          exact (iteEq_sound hO (hO.eq_sort hv) hr).trans hval.symm
        · cases hyx : O.iteEq y x with
          | none =>
            simp only [hyx, Option.getD_none, Option.some.injEq] at h
            subst h
            rfl
          | some r' =>
            simp only [hyx, Option.getD_some, Option.some.injEq] at h
            subst h
            rw [iteEq_sound hO (hO.eq_sort hv).symm hyx, hval]
            exact congrArg Val.prop (propext eq_comm)
      · cases h
  · split at h
    · rename_i heI
      split at h
      · rename_i l hl
        obtain ⟨hk, hlv⟩ := haff hl heI
        split at h
        · rename_i hnil
          cases h
          rw [(hO.mkNum_val l.const).2, hO.int_val heI, hlv, AffineForm.value_eq_sumT, hnil,
            AffineForm.sumT_nil, Int.zero_add]
        · rename_i t k h1
          split at h
          · rename_i hc
            obtain ⟨hc0, rfl⟩ := hc
            obtain rfl := Option.some.inj h
            have htI : O.isInt t = true := hk (t, 1) (by simp [h1])
            have hv' : (val e).num = (val t).num + l.const :=
              hlv.trans (AffineForm.value_single h1 _)
            rw [hO.int_val htI, hO.int_val heI, hv', hc0, Int.add_zero]
          · cases h
            rfl
        · cases h
          rfl
      · cases h
    · cases h
      rfl
  · rename_i s b n hv
    split at h
    · rename_i hb0
      split at h
      · rename_i ln ls hln hls
        split at h
        · rename_i hsame
          obtain rfl := Option.some.inj h
          obtain ⟨hbI, hnI, -⟩ := hO.extract_sort hv
          have hlI := (hO.mkLen_val s).1
          refine (hO.extract_whole hv (hO.num_val hb0 hbI) ?_).symm
          rw [hO.int_val hnI, hO.int_val hlI, (haff hln hnI).2, (haff hls hlI).2,
            AffineForm.value_same hsame]
        · cases h
          rfl
      · cases h
    · cases h
      rfl
  · rename_i es hv
    split at h
    · rename_i a0 a1
      split at h
      · rename_i hes
        subst hes
        split at h
        · rename_i r' hr
          cases h
          obtain ⟨h0S, hrS, hw⟩ := concatReplace_sound hO haff hr
          have heS : O.isStr e = true := (hO.concat_sort hv a0 (by simp)).symm.trans h0S
          rw [hO.str_val hrS, hO.str_val heS, hw, hO.concat_val hv heS]
          simp
        · cases h
          rfl
        · cases h
      · cases h
        rfl
    · cases h
      rfl
  · cases h
    rfl

/-- `normalize_node` keeps the value of `t` when the values of `xs` are those
of the arguments of `t`. -/
theorem normalizeNode_sound (hO : O.Sound A val) (hA : A.Sound)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) {fuel : Nat} {t r : E}
    {ts xs : List E} (hts : O.args t = some ts) (hxs : xs.map val = ts.map val)
    (h : O.normalizeNode A aff fuel t xs = some r) : val r = val t := by
  unfold normalizeNode at h
  split at h
  · rename_i hv
    cases h
    rw [hO.bool_and, hO.and_val hv hts]
    exact congrArg Val.prop (propext (forall_val_congr Val.holds hxs))
  · rename_i hv
    cases h
    rw [hO.bool_or, hO.or_val hv hts]
    exact congrArg Val.prop (propext (exists_val_congr Val.holds hxs))
  · rename_i hv
    obtain ⟨x, rfl, hval⟩ := hO.not_val hv hts
    cases xs with
    | nil => simp at hxs
    | cons x' xs' =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hxs
      dsimp only at h
      cases h
      rw [hO.neg_val, hval, hxs.1]
  · exact (rewriteApp_sound hO hA haff h).trans (hO.rebuild_val hts hxs)

end NOps

/-! ## The cache of `normalize` -/

namespace NOps

variable {E R σ Ω : Type} (O : NOps E R σ)

/-- A step of `normalize` is right: on an application `t` whose new arguments
`xs` have the values of its arguments, it keeps the value of `t`. -/
def StepSound (val : E → Val σ Ω) (step : E → List E → Option E) : Prop :=
  ∀ {t ts xs r}, O.args t = some ts → xs.map val = ts.map val → step t xs = some r →
    val r = val t

end NOps

/-- The cache of `normalize` is right: each answer `cache t = some r`
(`cache[t] = r`) has the value of `t`. -/
def CacheSound {E σ Ω : Type} (val : E → Val σ Ω) (cache : E → Option E) : Prop :=
  ∀ {t r}, cache t = some r → val r = val t

namespace CacheSound

variable {E R σ Ω : Type} {O : NOps E R σ} {val : E → Val σ Ω} {cache : E → Option E}

/-- `args.push_back(cache[arg])` (in `regular_compiler::normalize`): the
answers of a right cache for the arguments have their values. -/
theorem mapM_vals (hc : CacheSound val cache) :
    ∀ {ts xs : List E}, ts.mapM cache = some xs → xs.map val = ts.map val
  | [], xs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, xs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    simp only [List.map_cons, hc hr, mapM_vals hc hrs]

/-- `cache[cur] = normalize_node(cur, args)` (in `regular_compiler::normalize`)
keeps the cache right: by then the arguments of `cur` are in the cache (the
`ready` test), and `args` holds their answers. -/
theorem insert [DecidableEq E] {step : E → List E → Option E} (hstep : O.StepSound val step)
    (hc : CacheSound val cache) {t r : E} {ts xs : List E} (ht : O.args t = some ts)
    (hxs : ts.mapM cache = some xs) (hr : step t xs = some r) :
    CacheSound val fun x => if x = t then some r else cache x := by
  intro x r' hx
  dsimp only at hx
  split at hx
  · rename_i hxt
    subst hxt
    cases hx
    exact hstep ht (mapM_vals hc hxs) hr
  · exact hc hx

end CacheSound

namespace NOps

variable {E R σ Ω : Type} [DecidableEq E] [DecidableEq σ] {O : NOps E R σ} {A : ReAlg R σ}
  {val : E → Val σ Ω}

/-- `normalize_node` is a right step of `normalize`. -/
theorem normalizeNode_step (hO : O.Sound A val) (hA : A.Sound)
    {aff : E → Option (AffineForm E)} (haff : O.AffSound val aff) (fuel : Nat) :
    O.StepSound val (O.normalizeNode A aff fuel) :=
  fun hts hxs h => normalizeNode_sound hO hA haff hts hxs h

end NOps

end Z3SeqProofs.SeqRegular.Compiler
