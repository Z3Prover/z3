import Z3SeqProofs.SeqRegular.Atom

/-
`regular_compiler::translate` (`src/ast/simplifiers/seq_regular_simplifier.cpp`)
is the compiler of the simplifier. It rewrites a formula into one that holds
exactly when it does, in which the memberships of each subject are merged into
one, and pulled back by `preimage` from a term over a string `s`, such as
`str.at s 0`, to `s` itself. `regular_compiler::regular_boolean` builds the
conjunction or the disjunction of a list of formulas, as one membership when
they are all memberships of one string subject or their negations. Both read
only the memberships of strings (`regular_compiler::is_string_membership`,
`Ops.strIn?`), and treat the others like any other formula. `Ops.translate`
and `Ops.regularBoolean` follow the C++ case by case, with `none` for a throw.
`translate_correct`: when `Ops.translate` turns `e` into `t`, then `t` holds
exactly when `e` does. `regularBoolean_correct`: when `Ops.regularBoolean`
turns a list of formulas into `t`, then `t` holds exactly when their
conjunction (or disjunction) does. `regular_compiler::compile` calls
`translate` with depth 0, which is `Ops.translate A B S 257 false`. The cases
of `translate`, in the order in which the C++ tries them:

* Past a depth of 256: a throw.
* `true` and `false`: themselves.
* `ite c y n`: with `c'`, `y'` and `n'` the translations of `c`, `y` and `n`
  (without `defer`), `regular_boolean` of the conjunctions `c' ∧ y'` and
  `neg c' ∧ n'`, and then of the disjunction of the two.
* A conjunction or a disjunction (`andOr`):
  * The loop over the arguments (`collect`) translates them with `defer`. A
    unit (`true` in a conjunction, `false` in a disjunction) drops out, and
    a zero (`false` in a conjunction, `true` in a disjunction) is the result.
    A membership `s ∈ r` of a string `s` joins the group of `s`, which merges
    the languages with `meet` in a conjunction and `join` in a disjunction,
    and `s` becomes pending. The other results are the rest.
  * The main loop (`while (!pending.empty())`, `drain`) runs while a subject
    is pending. When the caller defers and there is one group and no rest,
    the result is the membership of the group (the `groups.size() == 1`
    short-circuit, `stop`). Otherwise a pass (`Builders.round`) picks the
    deepest pending subject `s` (by `term_depth`) and its group `r`. A zero
    (`∅` in a conjunction, `Σ*` in a disjunction) makes the result `false`
    or `true`, and a unit (`Σ*` in a conjunction, `∅` in a disjunction)
    drops out. Otherwise, when `preimage` pulls `s ∈ r` back to `p ∈ r'`,
    `r'` joins the group of `p`, and `p` becomes pending.
  * After the main loop (`finish`): `regular_boolean` of the rest and of the
    memberships of the groups.
* A leaf that `regular_compiler::atom` reads as `s ∈ r` (`leaf`): when the
  caller does not defer, `preimage` pulls `s ∈ r` back for as long as the
  language is neither empty nor full and `preimage` succeeds (a `while`
  loop, `Builders.pullback`). Then `regular_compiler::membership` (`memb`):
  `false` for `∅`, `true` for `Σ*`, whether `r` accepts `s` for a string
  literal `s`, and `s ∈ r` otherwise.
* `¬ x`: when the translation of `x` with `defer` is a membership `s ∈ r` of
  a string `s`, the leaf `s ∈ complement r`, and otherwise `neg` of the
  translation.
* Every other formula: itself.

`regular_compiler::regular_boolean` reads its arguments in turn. A unit drops
out, a zero is the result, and `s ∈ r` and `¬ (s ∈ r)` for a string `s` give
the languages `r` and `complement r` of `s`. Any other argument, or a second
subject, makes the result `boolean` of all the arguments. Without
memberships, the result is the unit, and otherwise the membership of the
subject in the merged languages. `Ops.scan` merges each language as it reads
it, from the unit (`re.all` in a conjunction, `re.empty` in a disjunction),
which builds the same regex as the loop of `regular_boolean` over
`languages`.

`Builders` gives what `translate` builds besides regexes and the oracles that
it asks, and `Builders.Sound` says that they agree with the model. It asks
this of a membership `s ∈ r` only when `s` is a string, since the word that
`Model.str` gives a term of another sort means nothing (`NOps.word` makes it
`ε`), and it asks `preimage` to pull a string back to a string. `translate`
builds memberships only of strings: each subject comes from `atom`, from
`is_string_membership` or from `preimage` (`strIn_str`, `literal_str`,
`scan_str`, `collect_str`, `Builders.round_str`, `drain_str` and
`Builders.pullback_str`). `Ops.BoolSound` says that the connectives have
their meanings, and so do the memberships of strings. `Sched` gives the
choices of the main loop of `translate`: the subject of each pass, the order
of the groups after the loop, and the number of passes. `Groups` is the state
of the loop, and `Groups.Mean` its meaning: the conjunction (or the
disjunction, `Jct`) of the rest and of the memberships of the groups.
`Outcome A M conj P res` says that `res`, a formula or a state, holds or
means exactly what `P` does. `collect_correct`, `Builders.round_correct`,
`drain_correct` and `finish_correct` show that each step of `andOr` keeps
the meaning. `translate_correct_range` states `translate_correct` for the
regexes of Z3.

What the model leaves out:

* `regular_compiler::boolean` and `regular_compiler::neg` are `mk_and`,
  `mk_or` and `mk_not` of `bool_rewriter`, which `Builders.Sound` trusts to
  keep the truth.
* `regular_compiler::preimage` is the oracle `pre`, which `Builders.Sound`
  asks to keep the meaning of a membership. `Preimage.lean` proves this for
  the terms that it handles (`PreTerm.preimage_correct`), and `Replace.lean`
  for `str.replace` (`replacePre_correct`). `Dispatch.lean` follows the C++
  case by case (`NOps.preimage`) and proves that it keeps the meaning
  (`NOps.preimage_pre_sound`) and the sort (`NOps.preimage_sort`).
* `nullable(derivative(r, u))` (in `regular_compiler::membership`) is the
  oracle `accepts?`. On `ZRE` it is `zreAccepts?`, which is sound
  (`zreAccepts_sound`).
* `Ops.BoolSound.inRe_sem` asks that every membership `s ∈ r` of a string `s`
  hold exactly when the word of `s` is in the language of `r`, while `atom`
  reads only the ones where `r` is ground (`Ops.Sound.inRe_holds`).
  `translate` also reads memberships that `atom` has not read: `neg` turns
  `(¬ X) = true` and `X = false` into `X` (`mk_not` and `mk_eq` of
  `bool_rewriter`), and such an equation can be the guard of an `ite`, or what
  is left of a conjunction `(str.in_re s re.all) ∧ ((¬ X) = true)` under a
  negation. `translate_correct` holds for every sound `A`, so also for one in
  which the regexes that are not ground have their languages in `M`; the
  regexes of `ZRE` in `translate_correct_range` are all ground.
  `regular_compiler::compile` rejects a result unless the subject of each of
  its memberships is an uninterpreted string constant and the regex is ground
  (`regular_compiler::is_root_regular`).
* The model counts the depth down in `fuel`, which is `257 - depth`, and
  calls `atom` with the fuel 257 of its depth 0 (the call of `atom` in
  `regular_compiler::translate`). `regular_compiler::tick` only makes the
  rewrite fail, and `regular_compiler::keep` only keeps terms alive, so the
  model has neither.
* The model gives up after `Sched.rounds` passes of the main loop of
  `translate`, and after `Sched.rounds` steps of the `preimage` loops of its
  leaf and negation cases. The theorems hold for every bound, so they cover
  every run of the C++ that ends, but they do not show that the loops end.
* `Sched.pick` picks the subject of a pass, and `Sched.order` orders the
  groups after the main loop. The theorems hold for every choice, so also for
  the deepest subject (the lambda `term_depth` of
  `regular_compiler::translate`) and the order of `ast_lt_proc`. The model
  gives up when the subject that it picks has no group, which does not happen
  in the C++: every pending subject has one.
* The `std::map`s `groups` and `pending` are lists (`findGroup`,
  `eraseGroup`, `mergeGroup`, `List.erase` and `List.insert`).
* `ite c y n` is the Boolean `ite`, since `translate` only reads formulas.
-/
namespace Z3SeqProofs.SeqRegular.Compiler

/-! ## Junctions -/

/-- `Jct2 c p q`: `p ∧ q` for a conjunction (`c = true`) and `p ∨ q` for a
disjunction (`c = false`). -/
def Jct2 : Bool → Prop → Prop → Prop
  | true, p, q => p ∧ q
  | false, p, q => p ∨ q

/-- `Jct c f xs`: `f` holds for every member of `xs` in a conjunction, and for
some member in a disjunction. -/
def Jct {α : Type} : Bool → (α → Prop) → List α → Prop
  | true, f, xs => ∀ x ∈ xs, f x
  | false, f, xs => ∃ x ∈ xs, f x

section Jct2

variable {c : Bool} {p q r p' q' : Prop}

theorem jct2_congr (hp : p ↔ p') (hq : q ↔ q') : Jct2 c p q ↔ Jct2 c p' q' := by
  cases c
  · exact or_congr hp hq
  · exact and_congr hp hq

theorem jct2_comm : Jct2 c p q ↔ Jct2 c q p := by
  cases c
  · exact or_comm
  · exact and_comm

theorem jct2_assoc : Jct2 c (Jct2 c p q) r ↔ Jct2 c p (Jct2 c q r) := by
  cases c
  · exact or_assoc
  · exact and_assoc

theorem jct2_left_comm : Jct2 c p (Jct2 c q r) ↔ Jct2 c q (Jct2 c p r) :=
  jct2_assoc.symm.trans ((jct2_congr jct2_comm Iff.rfl).trans jct2_assoc)

theorem jct2_right_comm : Jct2 c (Jct2 c p q) r ↔ Jct2 c (Jct2 c p r) q :=
  jct2_assoc.trans ((jct2_congr Iff.rfl jct2_comm).trans jct2_assoc.symm)

/-- A unit (`true` in a conjunction, `false` in a disjunction) drops out. -/
theorem jct2_of_unit_left (hp : p ↔ c = true) : Jct2 c p q ↔ q := by
  cases c
  · exact ⟨fun h => Or.resolve_left h (fun h' => Bool.false_ne_true (hp.mp h')), Or.inr⟩
  · exact ⟨fun h => And.right h, fun h => And.intro (hp.mpr rfl) h⟩

/-- A zero (`false` in a conjunction, `true` in a disjunction) decides. -/
theorem jct2_of_zero_left (hp : p ↔ c = false) : Jct2 c p q ↔ c = false := by
  cases c
  · exact iff_of_true (Or.inl (hp.mpr rfl)) rfl
  · exact iff_of_false (fun h => Bool.false_ne_true (hp.mp (And.left h)).symm)
      (fun h => Bool.false_ne_true h.symm)

theorem jct2_of_unit_right (hq : q ↔ c = true) : Jct2 c p q ↔ p :=
  jct2_comm.trans (jct2_of_unit_left hq)

theorem jct2_of_zero_right (hq : q ↔ c = false) : Jct2 c p q ↔ c = false :=
  jct2_comm.trans (jct2_of_zero_left hq)

end Jct2

section Jct

variable {α : Type} {c : Bool} {f : α → Prop}

theorem jct_nil : Jct c f [] ↔ c = true := by
  cases c <;> simp [Jct]

theorem jct_cons (x : α) (xs : List α) : Jct c f (x :: xs) ↔ Jct2 c (f x) (Jct c f xs) := by
  cases c
  · show (∃ y ∈ x :: xs, f y) ↔ f x ∨ ∃ y ∈ xs, f y
    constructor
    · rintro ⟨y, hy, hfy⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hfy
      · exact Or.inr ⟨y, hy, hfy⟩
    · rintro (hfx | ⟨y, hy, hfy⟩)
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hfx⟩
      · exact ⟨y, List.mem_cons.mpr (Or.inr hy), hfy⟩
  · show (∀ y ∈ x :: xs, f y) ↔ f x ∧ ∀ y ∈ xs, f y
    exact List.forall_mem_cons

theorem jct_append (xs ys : List α) :
    Jct c f (xs ++ ys) ↔ Jct2 c (Jct c f xs) (Jct c f ys) := by
  induction xs with
  | nil => rw [List.nil_append]; exact (jct2_of_unit_left jct_nil).symm
  | cons x xs ih => rw [List.cons_append, jct_cons, jct_cons, ih]; exact jct2_assoc.symm

theorem jct_singleton {x : α} : Jct c f [x] ↔ f x :=
  (jct_cons x []).trans (jct2_of_unit_right jct_nil)

theorem jct_pair {x y : α} : Jct c f [x, y] ↔ Jct2 c (f x) (f y) :=
  (jct_cons x [y]).trans (jct2_congr Iff.rfl jct_singleton)

theorem jct_perm {xs ys : List α} (h : xs.Perm ys) : Jct c f xs ↔ Jct c f ys := by
  cases c
  · show (∃ x ∈ xs, f x) ↔ ∃ x ∈ ys, f x
    exact ⟨fun ⟨x, hx, hfx⟩ => ⟨x, h.mem_iff.mp hx, hfx⟩,
      fun ⟨x, hx, hfx⟩ => ⟨x, h.mem_iff.mpr hx, hfx⟩⟩
  · show (∀ x ∈ xs, f x) ↔ ∀ x ∈ ys, f x
    exact ⟨fun hall x hx => hall x (h.mem_iff.mpr hx),
      fun hall x hx => hall x (h.mem_iff.mp hx)⟩

theorem jct_of_mem_zero {x : α} {xs : List α} (hx : x ∈ xs) (hz : f x ↔ c = false) :
    Jct c f xs ↔ c = false := by
  cases c
  · show (∃ y ∈ xs, f y) ↔ false = false
    exact iff_of_true ⟨x, hx, hz.mpr rfl⟩ rfl
  · show (∀ y ∈ xs, f y) ↔ true = false
    exact iff_of_false (fun hall => Bool.false_ne_true (hz.mp (hall x hx)).symm)
      (fun h => Bool.false_ne_true h.symm)

theorem jct_shift {a b : Prop} {x : α} {xs : List α} (hf : b ↔ f x) :
    Jct2 c (Jct2 c a b) (Jct c f xs) ↔ Jct2 c a (Jct c f (x :: xs)) :=
  jct2_assoc.trans
    (jct2_congr Iff.rfl ((jct2_congr hf Iff.rfl).trans (jct_cons x xs).symm))

end Jct

/-! ## Merging languages -/

namespace ReAlg

variable {R σ : Type} (A : ReAlg R σ)

/-- `meet` in a conjunction and `join` in a disjunction. -/
def merge : Bool → R → R → R
  | true => A.meet
  | false => A.join

/-- The unit of `merge`: `re.all` in a conjunction and `re.empty` in a
disjunction. -/
def unit : Bool → R
  | true => A.all
  | false => A.empty

end ReAlg

namespace ReAlg.Sound

variable {R σ : Type} {A : ReAlg R σ}

theorem L_merge (hA : A.Sound) (c : Bool) (x y : R) (w : List σ) :
    A.L (A.merge c x y) w ↔ Jct2 c (A.L x w) (A.L y w) := by
  cases c
  · exact hA.L_join x y w
  · exact hA.L_meet x y w

theorem L_unit (hA : A.Sound) (c : Bool) (w : List σ) : A.L (A.unit c) w ↔ c = true := by
  cases c
  · exact iff_of_false (hA.L_empty w) Bool.false_ne_true
  · exact iff_of_true (hA.L_all w) rfl

end ReAlg.Sound

/-! ## Builders, schedules and states -/

/-- What `translate` and `regular_boolean` build besides regexes, and the
oracles that they ask. -/
structure Builders (E R σ : Type) where
  /-- `m.mk_bool_val`: `true` and `false`. -/
  val : Bool → E
  /-- `regular_compiler::boolean`: the conjunction (`true`) or the
  disjunction (`false`) of a list of formulas. -/
  bool : Bool → List E → E
  /-- `regular_compiler::neg`: the negation of a formula. -/
  neg : E → E
  /-- `u.re.mk_in_re` (in `regular_compiler::membership`): `s ∈ r`. -/
  inRe : E → R → E
  /-- `nullable(derivative(r, u))` (in `regular_compiler::membership`):
  whether the word `u` is in `r`, with `none` for a throw. -/
  accepts? : R → List σ → Option Bool
  /-- `regular_compiler::preimage`: `some (some (p, r'))` when it pulls
  `s ∈ r` back to `p ∈ r'`, `some none` when it does not, and `none` for a
  throw. -/
  pre : E → R → Option (Option (E × R))

/-- The builders and the oracles of `B` agree with the model `M`, where `O`
tells the strings. -/
structure Builders.Sound {E R σ : Type} (B : Builders E R σ) (O : Ops E R σ) (A : ReAlg R σ)
    (M : Model E σ) : Prop where
  val_holds : ∀ b, M.holds (B.val b) ↔ b = true
  bool_and : ∀ xs, M.holds (B.bool true xs) ↔ ∀ x ∈ xs, M.holds x
  bool_or : ∀ xs, M.holds (B.bool false xs) ↔ ∃ x ∈ xs, M.holds x
  neg_holds : ∀ x, M.holds (B.neg x) ↔ ¬ M.holds x
  /-- A membership of a string holds exactly when the word is in the
  language. `translate` builds no other (`memb_correct`). -/
  inRe_holds : ∀ {s} r, O.isStr s = true → (M.holds (B.inRe s r) ↔ A.L r (M.str s))
  accepts_sound : ∀ {r u b}, B.accepts? r u = some b → (b = true ↔ A.L r u)
  /-- `preimage` pulls a string back to a string. -/
  pre_str : ∀ {s r p r'}, B.pre s r = some (some (p, r')) → O.isStr s = true →
    O.isStr p = true
  pre_sound : ∀ {s r p r'}, B.pre s r = some (some (p, r')) →
    (A.L r' (M.str p) ↔ A.L r (M.str s))

theorem Builders.Sound.bool_jct {E R σ : Type} {B : Builders E R σ} {O : Ops E R σ}
    {A : ReAlg R σ} {M : Model E σ} (hB : B.Sound O A M) (c : Bool) (xs : List E) :
    M.holds (B.bool c xs) ↔ Jct c M.holds xs := by
  cases c
  · exact hB.bool_or xs
  · exact hB.bool_and xs

/-- The connectives have their meanings in `M`, and so do the memberships of
strings that `translate` and `regular_boolean` read, whose regexes they do not
check. -/
structure Ops.BoolSound {E R σ : Type} (O : Ops E R σ) (A : ReAlg R σ) (M : Model E σ) :
    Prop where
  tt_holds : ∀ {e}, O.view e = .tt → M.holds e
  ff_holds : ∀ {e}, O.view e = .ff → ¬ M.holds e
  and_holds : ∀ {e xs}, O.view e = .and xs → (M.holds e ↔ ∀ x ∈ xs, M.holds x)
  or_holds : ∀ {e xs}, O.view e = .or xs → (M.holds e ↔ ∃ x ∈ xs, M.holds x)
  ite_holds : ∀ {e c y n}, O.view e = .ite c y n →
    (M.holds e ↔ (M.holds c ∧ M.holds y) ∨ (¬ M.holds c ∧ M.holds n))
  /-- Every membership `s ∈ r` of a string `s` holds exactly when `s` is in
  `r`, also when `r` is not ground (see the header). -/
  inRe_sem : ∀ {e s r}, O.view e = .inRe s r → O.isStr s = true →
    (M.holds e ↔ A.L r (M.str s))

/-- The choices of the main loop of `regular_compiler::translate` and of the
order in which it then visits the groups. -/
structure Sched (E R : Type) where
  /-- The subject that a pass picks among the pending ones: the deepest
  (by `term_depth`). -/
  pick : List E → E
  /-- The order of the groups after the main loop (a `std::map` with
  `ast_lt_proc`). -/
  order : List (E × R) → List (E × R)
  order_perm : ∀ gs, (order gs).Perm gs
  /-- The number of passes before the model gives up. -/
  rounds : Nat

/-- The state of the main loop of `regular_compiler::translate`: the merged
language of each subject (`groups`), the subjects still to pull back
(`pending`), and the results that are not memberships (`rest`). -/
structure Groups (E R : Type) where
  groups : List (E × R)
  pending : List E
  rest : List E

section Mean

variable {E R σ : Type} (A : ReAlg R σ) (M : Model E σ)

/-- `p.1 ∈ p.2`. -/
def InL (p : E × R) : Prop := A.L p.2 (M.str p.1)

/-- What a state means: the junction of the rest and of the groups. -/
def Groups.Mean (conj : Bool) (st : Groups E R) : Prop :=
  Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups)

/-- A formula that holds, or a state that means, exactly when `P` does. -/
def Outcome (conj : Bool) (P : Prop) : E ⊕ Groups E R → Prop
  | .inl t => M.holds t ↔ P
  | .inr st => st.Mean A M conj ↔ P

end Mean

theorem Outcome.congr {E R σ : Type} {A : ReAlg R σ} {M : Model E σ} {conj : Bool}
    {P Q : Prop} {res : E ⊕ Groups E R} (h : Outcome A M conj P res) (hPQ : P ↔ Q) :
    Outcome A M conj Q res := by
  cases res <;> exact Iff.trans h hPQ

/-! ## Lists of groups -/

section GroupList

variable {E R : Type} [DecidableEq E]

/-- `groups.find(s)`. -/
def findGroup (s : E) : List (E × R) → Option R
  | [] => none
  | (a, b) :: gs => if a = s then some b else findGroup s gs

/-- `groups.erase(s)`. -/
def eraseGroup (s : E) : List (E × R) → List (E × R)
  | [] => []
  | (a, b) :: gs => if a = s then gs else (a, b) :: eraseGroup s gs

/-- `groups[s] = it == groups.end() ? r : f(it->second, r)`, in the loop over
the arguments and in the main loop of `regular_compiler::translate`. -/
def mergeGroup (f : R → R → R) (s : E) (r : R) : List (E × R) → List (E × R)
  | [] => [(s, r)]
  | (a, b) :: gs => if a = s then (s, f b r) :: gs else (a, b) :: mergeGroup f s r gs

theorem find_perm {s : E} : ∀ {gs : List (E × R)} {r : R},
    findGroup s gs = some r → gs.Perm ((s, r) :: eraseGroup s gs)
  | [], _, h => by cases h
  | (a, b) :: gs, r, h => by
    rw [findGroup] at h
    split at h
    · rename_i ha
      cases h
      rw [eraseGroup, ite_eq_left ha, ha]
      all_goals exact List.Perm.refl _
    · rename_i ha
      rw [eraseGroup, ite_eq_right ha]
      exact (List.Perm.cons (a, b) (find_perm h)).trans (List.Perm.swap (s, r) (a, b) _)

theorem findGroup_mem {s : E} {gs : List (E × R)} {r : R} (h : findGroup s gs = some r) :
    (s, r) ∈ gs :=
  (find_perm h).mem_iff.mpr (List.mem_cons.mpr (Or.inl rfl))

theorem mem_eraseGroup {s : E} : ∀ {gs : List (E × R)} {p : E × R},
    p ∈ eraseGroup s gs → p ∈ gs
  | [], _, h => by
    rw [eraseGroup] at h
    exact h
  | (a, b) :: gs, p, h => by
    rw [eraseGroup] at h
    split at h
    · exact List.mem_cons.mpr (Or.inr h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (mem_eraseGroup h))

theorem mem_mergeGroup {f : R → R → R} {s : E} {r : R} : ∀ {gs : List (E × R)} {p : E × R},
    p ∈ mergeGroup f s r gs → p.1 = s ∨ p ∈ gs
  | [], _, h => by
    rw [mergeGroup] at h
    rcases List.mem_singleton.mp h with rfl
    exact Or.inl rfl
  | (a, b) :: gs, p, h => by
    rw [mergeGroup] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · exact (mem_mergeGroup h).imp_right fun h => List.mem_cons.mpr (Or.inr h)

theorem jct_mergeGroup {σ : Type} {A : ReAlg R σ} {M : Model E σ} (hA : A.Sound) (c : Bool)
    (s : E) (r : R) : ∀ gs, Jct c (InL A M) (mergeGroup (A.merge c) s r gs) ↔
      Jct2 c (Jct c (InL A M) gs) (A.L r (M.str s))
  | [] => by
    rw [mergeGroup]
    exact jct_singleton.trans (jct2_of_unit_left jct_nil).symm
  | (a, b) :: gs => by
    rw [mergeGroup]
    split
    · rename_i ha
      rw [jct_cons, jct_cons, ha]
      exact (jct2_congr (hA.L_merge c b r _) Iff.rfl).trans jct2_right_comm
    · rw [jct_cons, jct_cons, jct_mergeGroup hA c s r gs]
      exact jct2_assoc.symm

end GroupList

/-! ## What the states mean -/

namespace Groups

variable {E R σ : Type} {A : ReAlg R σ} {M : Model E σ} {conj : Bool}

theorem mean_push (st : Groups E R) (p : List E) (x : E) :
    Groups.Mean A M conj ⟨st.groups, p, st.rest ++ [x]⟩ ↔
      Jct2 conj (st.Mean A M conj) (M.holds x) := by
  show Jct2 conj (Jct conj M.holds (st.rest ++ [x])) (Jct conj (InL A M) st.groups) ↔
    Jct2 conj (Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups))
      (M.holds x)
  rw [jct_append, jct_singleton]
  exact jct2_right_comm

theorem mean_merge [DecidableEq E] (hA : A.Sound) (st : Groups E R) (p : List E) (s : E)
    (r : R) : Groups.Mean A M conj ⟨mergeGroup (A.merge conj) s r st.groups, p, st.rest⟩ ↔
      Jct2 conj (st.Mean A M conj) (A.L r (M.str s)) := by
  show Jct2 conj (Jct conj M.holds st.rest)
      (Jct conj (InL A M) (mergeGroup (A.merge conj) s r st.groups)) ↔
    Jct2 conj (Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups))
      (A.L r (M.str s))
  rw [jct_mergeGroup hA conj s r st.groups]
  exact jct2_assoc.symm

theorem mean_erase [DecidableEq E] {st : Groups E R} {s : E} {r : R}
    (hr : findGroup s st.groups = some r) (p : List E) :
    st.Mean A M conj ↔ Jct2 conj (A.L r (M.str s))
      (Groups.Mean A M conj ⟨eraseGroup s st.groups, p, st.rest⟩) := by
  show Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups) ↔
    Jct2 conj (A.L r (M.str s))
      (Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) (eraseGroup s st.groups)))
  rw [jct_perm (find_perm hr), jct_cons]
  exact jct2_left_comm

/-- The membership that `regular_compiler::translate` returns in the
`groups.size() == 1` short-circuit of its main loop when its caller defers:
the only group, when there is no rest. -/
def deferred? (defer : Bool) (st : Groups E R) : Option (E × R) :=
  if defer then
    match st.rest, st.groups with
    | [], [p] => some p
    | _, _ => none
  else none

theorem mean_deferred {defer : Bool} {st : Groups E R} {p : E × R}
    (h : st.deferred? defer = some p) : st.Mean A M conj ↔ InL A M p := by
  unfold deferred? at h
  split at h
  · split at h
    · rename_i q hr hg
      cases h
      show Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups) ↔ _
      rw [hr, hg]
      exact (jct2_of_unit_left jct_nil).trans jct_singleton
    · cases h
  · cases h

theorem deferred_mem {defer : Bool} {st : Groups E R} {p : E × R}
    (h : st.deferred? defer = some p) : p ∈ st.groups := by
  unfold deferred? at h
  split at h
  · split at h
    · rename_i _ hg
      cases h
      rw [hg]
      exact List.mem_singleton.mpr rfl
    · cases h
  · cases h

end Groups

/-! ## Pulling memberships back -/

namespace Builders

section Defs

variable {E R σ : Type} (B : Builders E R σ) (A : ReAlg R σ)

/-- The `preimage` loops of the leaf and the negation cases of
`regular_compiler::translate`: pull `s ∈ r` back with `preimage` until the
language is empty or full or `preimage` fails, with `none` for a throw and
after `n` steps. -/
def pullback : Nat → E → R → Option (E × R)
  | 0, s, r => if A.isEmpty r || A.isFullSeq r then some (s, r) else none
  | n + 1, s, r =>
    if A.isEmpty r || A.isFullSeq r then some (s, r)
    else
      match B.pre s r with
      | none => none
      | some none => some (s, r)
      | some (some (p, r')) => pullback n p r'

/-- One pass of the main loop of `regular_compiler::translate` on the subject
`s` that it picks, with `none` for a throw. A zero (`∅` in a conjunction,
`Σ*` in a disjunction) ends the translation, a unit is dropped, and
otherwise, when `preimage` pulls the group back, the result joins the group
of the parent. -/
def round [DecidableEq E] (conj : Bool) (s : E) (st : Groups E R) :
    Option (E ⊕ Groups E R) :=
  match findGroup s st.groups with
  | none => none
  | some r =>
    if A.isEmpty r then
      if conj then some (.inl (B.val false))
      else some (.inr ⟨eraseGroup s st.groups, st.pending.erase s, st.rest⟩)
    else if A.isFullSeq r then
      if conj then some (.inr ⟨eraseGroup s st.groups, st.pending.erase s, st.rest⟩)
      else some (.inl (B.val true))
    else
      match B.pre s r with
      | none => none
      | some none => some (.inr ⟨st.groups, st.pending.erase s, st.rest⟩)
      | some (some (p, r')) =>
        some (.inr ⟨mergeGroup (A.merge conj) p r' (eraseGroup s st.groups),
          (st.pending.erase s).insert p, st.rest⟩)

end Defs

variable {E R σ : Type} {B : Builders E R σ} {O : Ops E R σ} {A : ReAlg R σ} {M : Model E σ}

theorem pullback_correct (hB : B.Sound O A M) : ∀ (n : Nat) {s s' : E} {r r' : R},
    B.pullback A n s r = some (s', r') → (A.L r' (M.str s') ↔ A.L r (M.str s))
  | 0, _, _, _, _, h => by
    rw [Builders.pullback] at h
    split at h
    · cases h
      exact Iff.rfl
    · cases h
  | n + 1, _, _, _, _, h => by
    rw [Builders.pullback] at h
    split at h
    · cases h
      exact Iff.rfl
    · split at h
      · cases h
      · cases h
        exact Iff.rfl
      · rename_i p r'' hp
        exact (pullback_correct hB n h).trans (hB.pre_sound hp)

/-- `pullback` pulls a string back to a string. -/
theorem pullback_str (hB : B.Sound O A M) : ∀ (n : Nat) {s s' : E} {r r' : R},
    B.pullback A n s r = some (s', r') → O.isStr s = true → O.isStr s' = true
  | 0, _, _, _, _, h, hs => by
    rw [Builders.pullback] at h
    split at h
    · cases h
      exact hs
    · cases h
  | n + 1, _, _, _, _, h, hs => by
    rw [Builders.pullback] at h
    split at h
    · cases h
      exact hs
    · split at h
      · cases h
      · cases h
        exact hs
      · rename_i _ _ hp
        exact pullback_str hB n h (hB.pre_str hp hs)

/-- A pass keeps the subjects of the groups strings. -/
theorem round_str [DecidableEq E] (hB : B.Sound O A M) {conj : Bool} {s : E}
    {st st' : Groups E R} (h : B.round A conj s st = some (.inr st'))
    (hst : ∀ p ∈ st.groups, O.isStr p.1 = true) : ∀ p ∈ st'.groups, O.isStr p.1 = true := by
  unfold Builders.round at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · split at h
      · cases h
      · cases h
        exact fun p hp => hst p (mem_eraseGroup hp)
    · split at h
      · split at h
        · cases h
          exact fun p hp => hst p (mem_eraseGroup hp)
        · cases h
      · split at h
        · cases h
        · cases h
          exact hst
        · rename_i _ _ hp
          cases h
          have hs : O.isStr s = true := hst _ (findGroup_mem hr)
          exact fun q hq => (mem_mergeGroup hq).elim (fun he => he ▸ hB.pre_str hp hs)
            fun hq => hst q (mem_eraseGroup hq)

/-- A pass keeps the meaning of the state, or ends with a formula that has
it. -/
theorem round_correct [DecidableEq E] (hA : A.Sound) (hB : B.Sound O A M) {conj : Bool}
    {s : E} {st : Groups E R} {res : E ⊕ Groups E R} (h : B.round A conj s st = some res) :
    Outcome A M conj (st.Mean A M conj) res := by
  unfold Builders.round at h
  split at h
  · cases h
  · rename_i r hr
    have hm := Groups.mean_erase (A := A) (M := M) (conj := conj) hr (st.pending.erase s)
    split at h
    · rename_i hL0
      have hL := hA.L_isEmpty hL0 (M.str s)
      split at h
      · rename_i hc
        cases h
        exact iff_of_false (fun h => Bool.false_ne_true ((hB.val_holds false).mp h))
          (fun h => absurd ((hm.trans (jct2_of_zero_left (iff_of_false hL (by simp [hc])))).mp h)
            (by simp [hc]))
      · rename_i hc
        cases h
        exact (hm.trans (jct2_of_unit_left (iff_of_false hL hc))).symm
    · split at h
      · rename_i hF
        have hL := hA.L_isFullSeq hF (M.str s)
        split at h
        · rename_i hc
          cases h
          exact (hm.trans (jct2_of_unit_left (iff_of_true hL hc))).symm
        · rename_i hc
          have hc' : conj = false := by simpa using hc
          cases h
          exact iff_of_true ((hB.val_holds true).mpr rfl)
            ((hm.trans (jct2_of_zero_left (iff_of_true hL hc'))).mpr hc')
      · split at h
        · cases h
        · cases h
          exact Iff.rfl
        · rename_i p r' hp
          cases h
          refine (Groups.mean_merge hA ⟨eraseGroup s st.groups, st.pending.erase s, st.rest⟩
            _ p r').trans ?_
          exact (jct2_congr Iff.rfl (hB.pre_sound hp)).trans (jct2_comm.trans hm.symm)

end Builders

/-! ## The translation -/

namespace Ops

section Defs

variable {E R σ : Type} (O : Ops E R σ) (A : ReAlg R σ) (B : Builders E R σ) (S : Sched E R)

/-- `regular_compiler::membership`, with `none` for a throw. -/
def memb (s : E) (r : R) : Option E :=
  if A.isEmpty r then some (B.val false)
  else if A.isFullSeq r then some (B.val true)
  else
    match O.lit? s with
    | some u => (B.accepts? r u).map B.val
    | none => some (B.inRe s r)

/-- `regular_compiler::is_string_membership`: `(s, r)` when `x` is a
membership `s ∈ r` of a string `s`. -/
def strIn? (x : E) : Option (E × R) :=
  match O.view x with
  | .inRe s r => if O.isStr s then some (s, r) else none
  | _ => none

/-- What `regular_compiler::regular_boolean` reads in an argument that is not
`true` or `false`: `s ∈ r`, and `¬ (s ∈ r)` as `s ∈ complement r`, for a
string `s`. -/
def literal? (x : E) : Option (E × R) :=
  match O.view x with
  | .not y =>
    match O.strIn? y with
    | some (s, r) => some (s, A.complement r)
    | none => none
  | _ => O.strIn? x

/-- `membership` of each group, after the main loop of
`regular_compiler::translate`. -/
def membs : List (E × R) → Option (List E)
  | [] => some []
  | (s, r) :: gs =>
    match O.memb A B s r, membs gs with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- A leaf `s ∈ r` (from `atom` or from a negated membership in
`regular_compiler::translate`): pulled back when the caller does not defer,
and then `membership`. -/
def leaf (defer : Bool) (s : E) (r : R) : Option E :=
  if defer then O.memb A B s r
  else
    match B.pullback A S.rounds s r with
    | none => none
    | some (s', r') => O.memb A B s' r'

/-- The tests at the top of a pass of the main loop of
`regular_compiler::translate`: `some (some (.inr st))` when nothing is
pending, the membership of the only group when the caller defers and there is
no rest, and `none` when the pass goes on. -/
def stop (defer : Bool) (st : Groups E R) : Option (Option (E ⊕ Groups E R)) :=
  if st.pending.isEmpty then some (some (.inr st))
  else
    match st.deferred? defer with
    | some (s, r) => some ((O.memb A B s r).map Sum.inl)
    | none => none

section Translate

variable [DecidableEq E]

/-- The loop of `regular_compiler::regular_boolean` over its arguments, which
merges the languages as it reads them: `.inl t` when `regular_boolean`
returns `t` from the loop, and `.inr (subject, language)` otherwise. `args`
are all the arguments, for `boolean`. -/
def scan (conj : Bool) (args : List E) : Option E → R → List E → E ⊕ (Option E × R)
  | subj, l, [] => .inr (subj, l)
  | subj, l, x :: xs =>
    match O.view x with
    | .tt => if conj then scan conj args subj l xs else .inl x
    | .ff => if conj then .inl x else scan conj args subj l xs
    | _ =>
      match O.literal? A x with
      | some (s, r) =>
        if subj = none ∨ subj = some s then scan conj args (some s) (A.merge conj l r) xs
        else .inl (B.bool conj args)
      | none => .inl (B.bool conj args)

/-- `regular_compiler::regular_boolean`, with `none` for a throw. -/
def regularBoolean (conj : Bool) (args : List E) : Option E :=
  match O.scan A B conj args none (A.unit conj) args with
  | .inl t => some t
  | .inr (none, _) => some (B.val conj)
  | .inr (some s, l) => O.memb A B s l

/-- The loop of `regular_compiler::translate` over the arguments of an and/or,
with `tr` for their translations: `.inl t` when the translation returns `t`
from the loop, and the state after the loop otherwise. -/
def collect (conj : Bool) (tr : E → Option E) :
    Groups E R → List E → Option (E ⊕ Groups E R)
  | st, [] => some (.inr st)
  | st, x :: xs =>
    match tr x with
    | none => none
    | some c =>
      match O.view c with
      | .tt => if conj then collect conj tr st xs else some (.inl c)
      | .ff => if conj then some (.inl c) else collect conj tr st xs
      | _ =>
        match O.strIn? c with
        | some (s, r) =>
          collect conj tr
            ⟨mergeGroup (A.merge conj) s r st.groups, st.pending.insert s, st.rest⟩ xs
        | none => collect conj tr ⟨st.groups, st.pending, st.rest ++ [c]⟩ xs

/-- The main loop of `regular_compiler::translate`, with `none` for a throw
and after `n` passes. -/
def drain (conj defer : Bool) : Nat → Groups E R → Option (E ⊕ Groups E R)
  | 0, st =>
    match O.stop A B defer st with
    | some res => res
    | none => none
  | n + 1, st =>
    match O.stop A B defer st with
    | some res => res
    | none =>
      match B.round A conj (S.pick st.pending) st with
      | none => none
      | some (.inl t) => some (.inl t)
      | some (.inr st') => drain conj defer n st'

/-- After the main loop of `regular_compiler::translate`, the memberships of
the groups join the rest in `regular_boolean`. -/
def finish (conj : Bool) (st : Groups E R) : Option E :=
  match O.membs A B (S.order st.groups) with
  | none => none
  | some ts => O.regularBoolean A B conj (st.rest ++ ts)

/-- `regular_compiler::translate` of a conjunction (`conj = true`) or a
disjunction, with `tr` for the translations of the arguments. -/
def andOr (conj defer : Bool) (tr : E → Option E) (xs : List E) : Option E :=
  match O.collect A conj tr ⟨[], [], []⟩ xs with
  | none => none
  | some (.inl t) => some t
  | some (.inr st) =>
    match O.drain A B S conj defer S.rounds st with
    | none => none
    | some (.inl t) => some t
    | some (.inr st') => O.finish A B S conj st'

/-- `regular_compiler::translate`, with `none` for a throw. `fuel` is
`257 - depth` (the test `depth > 256`). -/
def translate : Nat → Bool → E → Option E
  | 0, _, _ => none
  | fuel + 1, defer, e =>
    match O.view e with
    | .tt => some e
    | .ff => some e
    | .ite c y n =>
      match translate fuel false c, translate fuel false y, translate fuel false n with
      | some g, some y', some n' =>
        match O.regularBoolean A B true [g, y'], O.regularBoolean A B true [B.neg g, n'] with
        | some p, some q => O.regularBoolean A B false [p, q]
        | _, _ => none
      | _, _, _ => none
    | .and xs => O.andOr A B S true defer (translate fuel true) xs
    | .or xs => O.andOr A B S false defer (translate fuel true) xs
    | _ =>
      match O.atom A 257 e with
      | none => none
      | some (some (s, r)) => O.leaf A B S defer s r
      | some none =>
        match O.view e with
        | .not x =>
          match translate fuel true x with
          | none => none
          | some t =>
            match O.strIn? t with
            | some (s, r) => O.leaf A B S defer s (A.complement r)
            | none => some (B.neg t)
        | _ => some e

end Translate

end Defs

/-- What `scan` has read so far: the subject and the merged language, and the
unit of the junction before the first membership. -/
def scanMean {E R σ : Type} (A : ReAlg R σ) (M : Model E σ) (conj : Bool) :
    Option E → R → Prop
  | none, _ => conj = true
  | some s, l => A.L l (M.str s)

section Proofs

variable {E R σ : Type} {O : Ops E R σ} {A : ReAlg R σ} {B : Builders E R σ} {S : Sched E R}
  {M : Model E σ}

/-- `regular_compiler::membership` of a string is sound. -/
theorem memb_correct [DecidableEq σ] (hO : O.Sound A M) (hA : A.Sound) (hB : B.Sound O A M)
    {s : E} {r : R} {t : E} (hs : O.isStr s = true) (h : O.memb A B s r = some t) :
    M.holds t ↔ A.L r (M.str s) := by
  unfold Ops.memb at h
  split at h
  · rename_i he
    cases h
    exact iff_of_false (fun h => Bool.false_ne_true ((hB.val_holds false).mp h))
      (hA.L_isEmpty he _)
  · split at h
    · rename_i hf
      cases h
      exact iff_of_true ((hB.val_holds true).mpr rfl) (hA.L_isFullSeq hf _)
    · split at h
      · rename_i u hu
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hB.val_holds, hB.accepts_sound hb, (hO.lit_str hu).2]
      · cases h
        exact hB.inRe_holds r hs

theorem strIn_str {x s : E} {r : R} (h : O.strIn? x = some (s, r)) : O.isStr s = true := by
  unfold Ops.strIn? at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact hs
    · cases h
  · cases h

theorem literal_str {x s : E} {r : R} (h : O.literal? A x = some (s, r)) :
    O.isStr s = true := by
  unfold Ops.literal? at h
  split at h
  · split at h
    · rename_i hy
      cases h
      exact strIn_str hy
    · cases h
  · exact strIn_str h

/-- What `is_string_membership` reads in `x` means `x`. -/
theorem strIn_correct (hV : O.BoolSound A M) {x s : E} {r : R}
    (h : O.strIn? x = some (s, r)) : M.holds x ↔ A.L r (M.str s) := by
  unfold Ops.strIn? at h
  split at h
  · rename_i s' r' hx
    split at h
    · rename_i hs
      cases h
      exact hV.inRe_sem hx hs
    · cases h
  · cases h

theorem literal_correct [DecidableEq σ] (hO : O.Sound A M) (hV : O.BoolSound A M)
    (hA : A.Sound) {x s : E} {r : R} (h : O.literal? A x = some (s, r)) :
    M.holds x ↔ A.L r (M.str s) := by
  unfold Ops.literal? at h
  split at h
  · rename_i y hx
    split at h
    · rename_i s' r' hy
      cases h
      rw [hO.not_holds hx, strIn_correct hV hy, hA.L_complement]
    · cases h
  · exact strIn_correct hV h

theorem scanMean_of (hA : A.Sound) {conj : Bool} {subj : Option E} {s : E} {l r : R}
    (hs : subj = none ∨ subj = some s) (hinv : subj = none → ∀ w, A.L l w ↔ conj = true) :
    scanMean A M conj (some s) (A.merge conj l r) ↔
      Jct2 conj (scanMean A M conj subj l) (A.L r (M.str s)) := by
  rcases hs with rfl | rfl
  · exact (hA.L_merge conj l r _).trans (jct2_congr (hinv rfl _) Iff.rfl)
  · exact hA.L_merge conj l r _

/-- When `scan` reads to the end, the subject and the language mean the
junction of what it has read. Before the first membership, the language is
the unit (`re.all` or `re.empty`). -/
theorem scan_inr [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M) (hV : O.BoolSound A M)
    (hA : A.Sound) {conj : Bool} {args : List E} :
    ∀ {subj : Option E} {l : R} {xs : List E} {subj' : Option E} {l' : R},
      O.scan A B conj args subj l xs = .inr (subj', l') →
      (subj = none → ∀ w, A.L l w ↔ conj = true) →
      (Jct2 conj (scanMean A M conj subj l) (Jct conj M.holds xs) ↔
          scanMean A M conj subj' l') ∧
        (subj' = none → ∀ w, A.L l' w ↔ conj = true)
  | _, _, [], _, _, h, hinv => by
    rw [Ops.scan] at h
    cases h
    exact ⟨jct2_of_unit_right jct_nil, hinv⟩
  | _, _, x :: xs, _, _, h, hinv => by
    rw [Ops.scan] at h
    split at h
    · rename_i hx
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := scan_inr hO hV hA h hinv
        have hx' : M.holds x ↔ conj = true := iff_of_true (hV.tt_holds hx) hc
        exact ⟨(jct2_congr Iff.rfl ((jct_cons x xs).trans (jct2_of_unit_left hx'))).trans h1,
          h2⟩
      · cases h
    · rename_i hx
      split at h
      · cases h
      · rename_i hc
        obtain ⟨h1, h2⟩ := scan_inr hO hV hA h hinv
        have hx' : M.holds x ↔ conj = true := iff_of_false (hV.ff_holds hx) hc
        exact ⟨(jct2_congr Iff.rfl ((jct_cons x xs).trans (jct2_of_unit_left hx'))).trans h1,
          h2⟩
    · split at h
      · rename_i s r hlit
        split at h
        · rename_i hs
          obtain ⟨h1, h2⟩ := scan_inr hO hV hA h (fun hn => nomatch hn)
          exact ⟨(jct2_congr Iff.rfl (jct_cons x xs)).trans (jct2_assoc.symm.trans
            ((jct2_congr ((jct2_congr Iff.rfl (literal_correct hO hV hA hlit)).trans
              (scanMean_of hA hs hinv).symm) Iff.rfl).trans h1)), h2⟩
        · cases h
      · cases h

/-- The subject that `scan` reads is a string. -/
theorem scan_str [DecidableEq E] {conj : Bool} {args : List E} :
    ∀ {subj : Option E} {l : R} {xs : List E} {subj' : Option E} {l' : R},
      O.scan A B conj args subj l xs = .inr (subj', l') →
      (∀ s, subj = some s → O.isStr s = true) → ∀ s, subj' = some s → O.isStr s = true
  | _, _, [], _, _, h, hs => by
    rw [Ops.scan] at h
    cases h
    exact hs
  | _, _, _ :: _, _, _, h, hs => by
    rw [Ops.scan] at h
    split at h
    · split at h
      · exact scan_str h hs
      · cases h
    · split at h
      · cases h
      · exact scan_str h hs
    · split at h
      · rename_i hlit
        split at h
        · exact scan_str h fun _ he => by
            cases he
            exact literal_str hlit
        · cases h
      · cases h

/-- When `scan` returns early, its result is the junction of all the
arguments: a zero among them, or `boolean` of them. -/
theorem scan_inl [DecidableEq E] (hV : O.BoolSound A M) (hB : B.Sound O A M) {conj : Bool}
    {args : List E} : ∀ {subj : Option E} {l : R} {xs : List E} {t : E},
      O.scan A B conj args subj l xs = .inl t → (∀ x ∈ xs, x ∈ args) →
      (M.holds t ↔ Jct conj M.holds args)
  | _, _, [], _, h, _ => by
    rw [Ops.scan] at h
    cases h
  | _, _, x :: xs, _, h, hsub => by
    have hmem := hsub x (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ y ∈ xs, y ∈ args := fun y hy => hsub y (List.mem_cons.mpr (Or.inr hy))
    rw [Ops.scan] at h
    split at h
    · rename_i hx
      split at h
      · exact scan_inl hV hB h hrest
      · rename_i hc
        have hz : M.holds x ↔ conj = false := iff_of_true (hV.tt_holds hx) (by simpa using hc)
        cases h
        exact hz.trans (jct_of_mem_zero hmem hz).symm
    · rename_i hx
      split at h
      · rename_i hc
        have hz : M.holds x ↔ conj = false := iff_of_false (hV.ff_holds hx) (by simp [hc])
        cases h
        exact hz.trans (jct_of_mem_zero hmem hz).symm
      · exact scan_inl hV hB h hrest
    · split at h
      · split at h
        · exact scan_inl hV hB h hrest
        · cases h
          exact hB.bool_jct conj args
      · cases h
        exact hB.bool_jct conj args

/-- `regular_compiler::regular_boolean` is sound: its result holds exactly
when the junction of its arguments does. -/
theorem regularBoolean_correct [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M)
    (hV : O.BoolSound A M) (hA : A.Sound) (hB : B.Sound O A M) {conj : Bool} {args : List E}
    {t : E} (h : O.regularBoolean A B conj args = some t) :
    M.holds t ↔ Jct conj M.holds args := by
  unfold Ops.regularBoolean at h
  split at h
  · rename_i _ ht
    cases h
    exact scan_inl hV hB ht (fun _ hx => hx)
  · rename_i _ ht
    cases h
    have h1 := (scan_inr hO hV hA ht (fun _ w => hA.L_unit conj w)).1
    exact (hB.val_holds conj).trans ((jct2_of_unit_left Iff.rfl).symm.trans h1).symm
  · rename_i _ _ ht
    have h1 := (scan_inr hO hV hA ht (fun _ w => hA.L_unit conj w)).1
    have hs := scan_str ht (fun _ hn => nomatch hn) _ rfl
    exact (memb_correct hO hA hB hs h).trans ((jct2_of_unit_left Iff.rfl).symm.trans h1).symm

/-- The loop of `regular_compiler::translate` over the arguments of an and/or
keeps the meaning of the junction: it drops the units, stops at a zero, puts
each membership into the group of its subject, and keeps the other
results. -/
theorem collect_correct [DecidableEq E] (hV : O.BoolSound A M) (hA : A.Sound) {conj : Bool}
    {tr : E → Option E} (htr : ∀ {x t}, tr x = some t → (M.holds t ↔ M.holds x)) :
    ∀ {st : Groups E R} {xs : List E} {res : E ⊕ Groups E R},
      O.collect A conj tr st xs = some res →
      Outcome A M conj (Jct2 conj (st.Mean A M conj) (Jct conj M.holds xs)) res
  | _, [], _, h => by
    rw [Ops.collect] at h
    cases h
    exact (jct2_of_unit_right jct_nil).symm
  | st, x :: xs, _, h => by
    rw [Ops.collect] at h
    split at h
    · cases h
    · rename_i c hcx
      have hc := htr hcx
      split at h
      · rename_i hv
        split at h
        · rename_i hconj
          have hu : M.holds x ↔ conj = true :=
            hc.symm.trans (iff_of_true (hV.tt_holds hv) hconj)
          exact Outcome.congr (collect_correct hV hA htr h)
            (jct2_congr Iff.rfl ((jct_cons x xs).trans (jct2_of_unit_left hu)).symm)
        · rename_i hconj
          have hz : M.holds c ↔ conj = false :=
            iff_of_true (hV.tt_holds hv) (by simpa using hconj)
          cases h
          exact hz.trans (jct2_of_zero_right
            (jct_of_mem_zero (List.mem_cons.mpr (Or.inl rfl)) (hc.symm.trans hz))).symm
      · rename_i hv
        split at h
        · rename_i hconj
          have hz : M.holds c ↔ conj = false :=
            iff_of_false (hV.ff_holds hv) (by simp [hconj])
          cases h
          exact hz.trans (jct2_of_zero_right
            (jct_of_mem_zero (List.mem_cons.mpr (Or.inl rfl)) (hc.symm.trans hz))).symm
        · rename_i hconj
          have hu : M.holds x ↔ conj = true :=
            hc.symm.trans (iff_of_false (hV.ff_holds hv) hconj)
          exact Outcome.congr (collect_correct hV hA htr h)
            (jct2_congr Iff.rfl ((jct_cons x xs).trans (jct2_of_unit_left hu)).symm)
      · split at h
        · rename_i s r hv
          exact Outcome.congr (collect_correct hV hA htr h)
            ((jct2_congr (Groups.mean_merge hA st _ s r) Iff.rfl).trans
              (jct_shift ((strIn_correct hV hv).symm.trans hc)))
        · exact Outcome.congr (collect_correct hV hA htr h)
            ((jct2_congr (Groups.mean_push st st.pending c) Iff.rfl).trans (jct_shift hc))

/-- The loop of `regular_compiler::translate` over the arguments of an and/or
puts only strings into the groups. -/
theorem collect_str [DecidableEq E] {conj : Bool} {tr : E → Option E} :
    ∀ {st st' : Groups E R} {xs : List E}, O.collect A conj tr st xs = some (.inr st') →
      (∀ p ∈ st.groups, O.isStr p.1 = true) → ∀ p ∈ st'.groups, O.isStr p.1 = true
  | _, _, [], h, hst => by
    rw [Ops.collect] at h
    cases h
    exact hst
  | _, _, _ :: _, h, hst => by
    rw [Ops.collect] at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact collect_str h hst
        · cases h
      · split at h
        · cases h
        · exact collect_str h hst
      · split at h
        · rename_i hv
          refine collect_str h fun p hp => (mem_mergeGroup hp).elim ?_ (hst p)
          intro he
          rw [he]
          exact strIn_str hv
        · exact collect_str h hst

/-- The tests at the top of a pass of the main loop of
`regular_compiler::translate` keep the state when they return one. -/
theorem stop_inr {defer : Bool} {st st' : Groups E R}
    (h : O.stop A B defer st = some (some (.inr st'))) : st' = st := by
  unfold Ops.stop at h
  split at h
  · cases h
    rfl
  · split at h
    · obtain ⟨_, _, ht⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
      cases ht
    · cases h

/-- The tests at the top of a pass of the main loop of
`regular_compiler::translate` keep the meaning of the state, also when the
caller defers and the result is the membership of the only group. -/
theorem stop_correct [DecidableEq σ] (hO : O.Sound A M) (hA : A.Sound) (hB : B.Sound O A M)
    {conj defer : Bool} {st : Groups E R} {res : E ⊕ Groups E R}
    (hst : ∀ p ∈ st.groups, O.isStr p.1 = true) (h : O.stop A B defer st = some (some res)) :
    Outcome A M conj (st.Mean A M conj) res := by
  unfold Ops.stop at h
  split at h
  · cases h
    exact Iff.rfl
  · split at h
    · rename_i _ _ hd
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
      exact (memb_correct hO hA hB (hst _ (Groups.deferred_mem hd)) ht).trans
        (Groups.mean_deferred hd).symm
    · cases h

/-- The main loop of `regular_compiler::translate` keeps the meaning of the
state. -/
theorem drain_correct [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M) (hA : A.Sound)
    (hB : B.Sound O A M) {conj defer : Bool} : ∀ (n : Nat) {st : Groups E R}
      {res : E ⊕ Groups E R}, (∀ p ∈ st.groups, O.isStr p.1 = true) →
      O.drain A B S conj defer n st = some res → Outcome A M conj (st.Mean A M conj) res
  | 0, _, _, hst, h => by
    rw [Ops.drain] at h
    split at h
    · rename_i _ hs
      cases h
      exact stop_correct hO hA hB hst hs
    · cases h
  | n + 1, _, _, hst, h => by
    rw [Ops.drain] at h
    split at h
    · rename_i _ hs
      cases h
      exact stop_correct hO hA hB hst hs
    · split at h
      · cases h
      · rename_i _ hr
        cases h
        exact Builders.round_correct hA hB hr
      · rename_i _ hr
        exact Outcome.congr (drain_correct hO hA hB n (Builders.round_str hB hr hst) h)
          (Builders.round_correct hA hB hr)

/-- The main loop of `regular_compiler::translate` keeps the subjects of the
groups strings. -/
theorem drain_str [DecidableEq E] (hB : B.Sound O A M) {conj defer : Bool} :
    ∀ (n : Nat) {st st' : Groups E R}, (∀ p ∈ st.groups, O.isStr p.1 = true) →
      O.drain A B S conj defer n st = some (.inr st') → ∀ p ∈ st'.groups, O.isStr p.1 = true
  | 0, _, _, hst, h => by
    rw [Ops.drain] at h
    split at h
    · rename_i _ hs
      cases h
      rw [stop_inr hs]
      exact hst
    · cases h
  | n + 1, _, _, hst, h => by
    rw [Ops.drain] at h
    split at h
    · rename_i _ hs
      cases h
      rw [stop_inr hs]
      exact hst
    · split at h
      · cases h
      · cases h
      · rename_i _ hr
        exact drain_str hB n (Builders.round_str hB hr hst) h

/-- The memberships of the groups (after the main loop of
`regular_compiler::translate`) mean the groups. -/
theorem membs_correct [DecidableEq σ] (hO : O.Sound A M) (hA : A.Sound) (hB : B.Sound O A M)
    {conj : Bool} : ∀ {gs : List (E × R)} {ts : List E}, (∀ p ∈ gs, O.isStr p.1 = true) →
      O.membs A B gs = some ts → (Jct conj M.holds ts ↔ Jct conj (InL A M) gs)
  | [], _, _, h => by
    rw [Ops.membs] at h
    cases h
    exact jct_nil.trans jct_nil.symm
  | (_, _) :: _, _, hgs, h => by
    rw [Ops.membs] at h
    split at h
    · rename_i _ _ ht hts
      cases h
      rw [jct_cons, jct_cons]
      exact jct2_congr (memb_correct hO hA hB (hgs _ (List.mem_cons.mpr (Or.inl rfl))) ht)
        (membs_correct hO hA hB (fun p hp => hgs p (List.mem_cons.mpr (Or.inr hp))) hts)
    · cases h

/-- The end of the and/or case of `regular_compiler::translate`, after the
main loop, keeps the meaning of the state. -/
theorem finish_correct [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M)
    (hV : O.BoolSound A M) (hA : A.Sound) (hB : B.Sound O A M) {conj : Bool}
    {st : Groups E R} {t : E} (hst : ∀ p ∈ st.groups, O.isStr p.1 = true)
    (h : O.finish A B S conj st = some t) : M.holds t ↔ st.Mean A M conj := by
  unfold Ops.finish at h
  split at h
  · cases h
  · rename_i _ hts
    show M.holds t ↔ Jct2 conj (Jct conj M.holds st.rest) (Jct conj (InL A M) st.groups)
    rw [regularBoolean_correct hO hV hA hB h, jct_append,
      membs_correct hO hA hB (fun p hp => hst p ((S.order_perm st.groups).mem_iff.mp hp)) hts,
      jct_perm (S.order_perm st.groups)]

/-- `regular_compiler::translate` of a conjunction or a disjunction is sound
when the translations of the arguments are. -/
theorem andOr_correct [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M)
    (hV : O.BoolSound A M) (hA : A.Sound) (hB : B.Sound O A M) {conj defer : Bool}
    {tr : E → Option E} (htr : ∀ {x t}, tr x = some t → (M.holds t ↔ M.holds x))
    {xs : List E} {t : E} (h : O.andOr A B S conj defer tr xs = some t) :
    M.holds t ↔ Jct conj M.holds xs := by
  have hempty : Groups.Mean A M conj (⟨[], [], []⟩ : Groups E R) ↔ conj = true :=
    (jct2_of_unit_left jct_nil).trans jct_nil
  have hstart : Jct2 conj (Groups.Mean A M conj (⟨[], [], []⟩ : Groups E R))
      (Jct conj M.holds xs) ↔ Jct conj M.holds xs :=
    jct2_of_unit_left hempty
  unfold Ops.andOr at h
  split at h
  · cases h
  · rename_i _ hc
    cases h
    exact Iff.trans (collect_correct hV hA htr hc) hstart
  · rename_i st hc
    have hst : st.Mean A M conj ↔ Jct conj M.holds xs :=
      Iff.trans (collect_correct hV hA htr hc) hstart
    have hs : ∀ p ∈ st.groups, O.isStr p.1 = true :=
      collect_str hc fun _ hp => by cases hp
    split at h
    · cases h
    · rename_i _ hd
      cases h
      exact Iff.trans (drain_correct hO hA hB _ hs hd) hst
    · rename_i _ hd
      exact (finish_correct hO hV hA hB (drain_str hB _ hs hd) h).trans
        (Iff.trans (drain_correct hO hA hB _ hs hd) hst)

/-- A leaf `s ∈ r` of a string `s` (from `atom` or from a negated membership
in `regular_compiler::translate`) keeps its meaning, also when it is pulled
back. -/
theorem leaf_correct [DecidableEq σ] (hO : O.Sound A M) (hA : A.Sound) (hB : B.Sound O A M)
    {defer : Bool} {s : E} {r : R} {t : E} (hs : O.isStr s = true)
    (h : O.leaf A B S defer s r = some t) : M.holds t ↔ A.L r (M.str s) := by
  unfold Ops.leaf at h
  split at h
  · exact memb_correct hO hA hB hs h
  · split at h
    · cases h
    · rename_i _ _ hp
      exact (memb_correct hO hA hB (Builders.pullback_str hB _ hp hs) h).trans
        (Builders.pullback_correct hB _ hp)

/-- `regular_compiler::translate` is sound: its result holds exactly when its
input does. -/
theorem translate_correct [DecidableEq σ] [DecidableEq E] (hO : O.Sound A M)
    (hV : O.BoolSound A M) (hA : A.Sound) (hB : B.Sound O A M) :
    ∀ (fuel : Nat) (defer : Bool) {e t : E}, O.translate A B S fuel defer e = some t →
      (M.holds t ↔ M.holds e)
  | 0, _, _, _, h => by
    rw [Ops.translate] at h
    cases h
  | fuel + 1, _, _, _, h => by
    have htr : ∀ {x t : E}, O.translate A B S fuel true x = some t →
        (M.holds t ↔ M.holds x) := fun hx => translate_correct hO hV hA hB fuel true hx
    rw [Ops.translate] at h
    split at h
    · cases h
      exact Iff.rfl
    · cases h
      exact Iff.rfl
    · rename_i c y n he
      split at h
      · rename_i g _ _ hg hy hn
        split at h
        · rename_i p q hp hq
          have hg' := translate_correct hO hV hA hB fuel false hg
          have hP : M.holds p ↔ M.holds c ∧ M.holds y :=
            ((regularBoolean_correct hO hV hA hB hp).trans jct_pair).trans
              (and_congr hg' (translate_correct hO hV hA hB fuel false hy))
          have hQ : M.holds q ↔ ¬ M.holds c ∧ M.holds n :=
            ((regularBoolean_correct hO hV hA hB hq).trans jct_pair).trans
              (and_congr ((hB.neg_holds g).trans (not_congr hg'))
                (translate_correct hO hV hA hB fuel false hn))
          exact (((regularBoolean_correct hO hV hA hB h).trans jct_pair).trans
            (or_congr hP hQ)).trans (hV.ite_holds he).symm
        · cases h
      · cases h
    · rename_i _ he
      exact (andOr_correct hO hV hA hB htr h).trans (hV.and_holds he).symm
    · rename_i _ he
      exact (andOr_correct hO hV hA hB htr h).trans (hV.or_holds he).symm
    · split at h
      · cases h
      · rename_i _ _ hat
        have hat' := hO.atom_correct hA 257 hat
        exact (leaf_correct hO hA hB hat'.1 h).trans hat'.2.symm
      · split at h
        · rename_i _ hx
          split at h
          · cases h
          · rename_i t' hx'
            have ht' := htr hx'
            split at h
            · rename_i s r hv
              exact (leaf_correct hO hA hB (strIn_str hv) h).trans
                ((hA.L_complement r (M.str s)).trans
                  ((not_congr ((strIn_correct hV hv).symm.trans ht')).trans
                    (hO.not_holds hx).symm))
            · cases h
              exact (hB.neg_holds t').trans ((not_congr ht').trans (hO.not_holds hx).symm)
        · cases h
          exact Iff.rfl

end Proofs

end Ops

/-! ## Acceptance on `ZRE` -/

section ZREAccepts

variable {α σ : Type} [EBA α σ] [DecidableEq σ]

/-- `nullable(derivative(r, u))` (in `regular_compiler::membership`) on `ZRE`,
with `none` for a throw: `regular_compiler::derivative` takes the derivatives
by the letters of `u` in turn (`ZRE.dchar`), and `regular_compiler::nullable`
asks whether the result holds the empty word (`ZRE.nullable`). -/
def zreAccepts? (r : ZRE α σ) (u : List σ) : Option Bool :=
  (u.foldlM ZRE.dchar r).map ZRE.nullable

/-- `zreAccepts?` is sound, as `Builders.Sound` asks of `accepts?` for
`zreAlg`. -/
theorem zreAccepts_sound {r : ZRE α σ} {u : List σ} {b : Bool}
    (h : zreAccepts? r u = some b) : b = true ↔ r.L u := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ZRE.nullable_iff, foldlM_dchar_sound (fun _ _ _ h => ZRE.dchar_correct h) u r d hd,
    List.append_nil]

end ZREAccepts

/-- `translate_correct` for the regexes of Z3. -/
theorem translate_correct_range {E : Type} [DecidableEq E] {maxChar : Nat}
    {O : Ops E (ZRE (RangePred maxChar) (Alphabet maxChar)) (Alphabet maxChar)}
    {B : Builders E (ZRE (RangePred maxChar) (Alphabet maxChar)) (Alphabet maxChar)}
    {S : Sched E (ZRE (RangePred maxChar) (Alphabet maxChar))}
    {M : Model E (Alphabet maxChar)} (hO : O.Sound (zreAlg (rangeSingle maxChar)) M)
    (hV : O.BoolSound (zreAlg (rangeSingle maxChar)) M)
    (hB : B.Sound O (zreAlg (rangeSingle maxChar)) M) (fuel : Nat) (defer : Bool) {e t : E}
    (h : O.translate (zreAlg (rangeSingle maxChar)) B S fuel defer e = some t) :
    M.holds t ↔ M.holds e :=
  Ops.translate_correct hO hV (rangeAlg_sound maxChar) hB fuel defer h

end Z3SeqProofs.SeqRegular.Compiler
