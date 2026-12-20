/-!
# Deciding membership constraints by splitting

A membership constraint `u ∈ r` constrains a term `u`, a word over letters
and string variables, to a regex `r`: a substitution `θ` of words for the
variables solves it when the word `uθ` is in `L(r)`. The procedure `Decide`
decides a conjunction `Φ = ⋀ⱼ uⱼ ∈ rⱼ`, and, through a disjunctive normal
form, any Boolean combination, where a negated constraint `¬(u ∈ r)`
becomes `u ∈ ~r`.

The procedure is parametric in a split function `τ(r)`, a finite list of
pairs `(Δ, ∇)` such that

  `uv ∈ L(r)  ⟺  ∃ (Δ, ∇) ∈ τ(r), u ∈ L(Δ) ∧ v ∈ L(∇)`.

`∇` is a regex, and `Δ` is a regex, for the split algebra `τ = σ`
(Theorem [Factorization]), or a view `r/s`, for the view split
`σ̌(r) = {(r/s, s) | s ∈ δ*(r)}` (Theorem [View]; `ViewSplit.lean`).
`Reduce(u, r)` consumes `u` from the left:

* `Reduce(ε, r) = nullable(r)`, a constant;
* `Reduce(x, r) = (x ∈ r)`, a primitive constraint;
* `Reduce(a·v, r) = Reduce(v, δₐ(r))`;
* `Reduce(x·v, r) = ⋁ {x ∈ Δ ∧ Reduce(v, ∇) | (Δ, ∇) ∈ τ(r)}`, for `v ≠ ε`.

`Decide(Φ)` puts `⋀ⱼ Reduce(uⱼ, rⱼ)` in disjunctive normal form `⋁ₖ Dₖ`. It
answers sat iff some `Dₖ` has no `False` and, for every variable `x`, the
intersection `⊓ Rˣ` of `Rˣ = {Δ | x ∈ Δ occurs in Dₖ}` is not empty. A
solution is then read off: each variable takes any word of its `⊓ Rˣ`.

| Step | Lean |
| --- | --- |
| terms and `uθ` | `Term`, `Term.eval` |
| the operations of the procedure, and their laws | `Ops`, `Ops.Correct` |
| `Reduce` | `Ops.reduce` |
| Lemma [Reduction] | `Ops.reduce_correct` |
| the normal form `⋁ₖ Dₖ` | `Form.dnf`, `Form.holds_iff_dnf` |
| Lemma [Satisfiability of primitive constraints] | `Conj.prim_conj` |
| `L(μ ⊓ ν) = L(μ) ∩ L(ν)` for regexes and views | by definition: `⊓ ds` is the list `ds` |
| `Decide` | `Ops.decide` |
| Theorem [Decision procedure] | `Ops.decide_correct`; `Ops.decideB_correct` for Boolean combinations |
| the read-off of a solution | `Ops.readOff`, `Ops.solve_sound` |

`seq::monadic` runs the procedure with `σ̌` (`ViewSplit.lean`).

## Modelling choices

* The procedure is generic in the regexes `R`, in the right sides `D` of
  primitive constraints (regexes, or views), and in the operations on them
  (`Ops`). `Ops.Correct` states what the proofs use: the laws of the
  derivative and of nullability, the split law above, that a regex is a
  right side with its own language, and that the test of `⊓ ds` is exact.
  The law of the complement (`Ops.ComplCorrect`) matters only for negated
  constraints.
* The test of `⊓ ds` is an oracle that answers with a word of `⊓ ds`, or
  with emptiness. That emptiness is decidable (for views, as nonemptiness of
  an intersection of symbolic automata) is not formalized here.
* `Reduce` recurses on the term, so it terminates. `τ(r)` is a list, so it
  is finite (for `σ`, Lemma [Finiteness]). For `σ̌`, the list holds the live
  states of `δ*(r)`, which is finite modulo ACI of `⊔`; the instances take
  such a list as a hypothesis.
* The normal form drops the constants: `True` is the empty conjunction, and
  a disjunct with `False` does not occur, so `Decide` need not skip it.
* `Decide` tests the variables that occur in a disjunct. For any other
  variable `x`, `Rˣ` is empty, and `⊓ Rˣ` holds of every word.
-/
namespace Z3SeqProofs.Resplit

/-! ## Terms -/

/-- A symbol of a term: a letter or a variable. -/
inductive Sym (σ X : Type) where
  | ch (a : σ)
  | var (x : X)

/-- A term: a word over letters and variables. -/
abbrev Term (σ X : Type) := List (Sym σ X)

variable {σ X R D : Type}

/-- The word `uθ`. -/
def Term.eval (θ : X → List σ) : Term σ X → List σ
  | [] => []
  | .ch a :: u => a :: Term.eval θ u
  | .var x :: u => θ x ++ Term.eval θ u

/-! ## The operations -/

/-- The operations that the procedures use, over regexes `R` and right
sides `D` of primitive constraints. -/
structure Ops (σ R D : Type) where
  /-- The language of a regex. -/
  Lr : R → List σ → Prop
  /-- The language of a right side. -/
  Ld : D → List σ → Prop
  /-- The derivative `δₐ(r)`. -/
  der : σ → R → R
  /-- `nullable(r)`. -/
  null : R → Bool
  /-- The complement `~r`. -/
  compl : R → R
  /-- The split function `τ`. -/
  split : R → List (D × R)
  /-- The regex `r` as the right side of `x ∈ r`. -/
  ofR : R → D
  /-- The test of `⊓ ds`: a word of `⊓ ds`, or `none` when it is empty. -/
  witness : List D → Option (List σ)

/-- An exact test of `⊓ ds`. -/
structure WitnessExact (Ld : D → List σ → Prop) (witness : List D → Option (List σ)) :
    Prop where
  sound : ∀ ds w, witness ds = some w → ∀ d ∈ ds, Ld d w
  complete : ∀ ds, witness ds = none → ¬ ∃ w, ∀ d ∈ ds, Ld d w

/-- The laws of the operations. -/
structure Ops.Correct (O : Ops σ R D) : Prop where
  der : ∀ a r v, O.Lr (O.der a r) v ↔ O.Lr r (a :: v)
  null : ∀ r, O.null r = true ↔ O.Lr r []
  split : ∀ r u v, O.Lr r (u ++ v) ↔ ∃ p ∈ O.split r, O.Ld p.1 u ∧ O.Lr p.2 v
  ofR : ∀ r w, O.Ld (O.ofR r) w ↔ O.Lr r w
  witness : WitnessExact O.Ld O.witness

/-- The law of the complement. -/
def Ops.ComplCorrect (O : Ops σ R D) : Prop :=
  ∀ r w, O.Lr (O.compl r) w ↔ ¬ O.Lr r w

/-! ## Positive Boolean combinations of primitive constraints -/

/-- A positive Boolean combination of the constants and of primitive
constraints `x ∈ d`. -/
inductive Form (X D : Type) where
  | tt
  | ff
  | prim (x : X) (d : D)
  | and (f g : Form X D)
  | or (f g : Form X D)

namespace Form

/-- `θ` satisfies the combination. -/
def Holds (Ld : D → List σ → Prop) (θ : X → List σ) : Form X D → Prop
  | .tt => True
  | .ff => False
  | .prim x d => Ld d (θ x)
  | .and f g => Holds Ld θ f ∧ Holds Ld θ g
  | .or f g => Holds Ld θ f ∨ Holds Ld θ g

/-- The constant `b`. -/
def ofBool : Bool → Form X D
  | true => .tt
  | false => .ff

/-- `⋁ fs`. -/
def any (fs : List (Form X D)) : Form X D :=
  fs.foldr .or .ff

/-- `⋀ fs`. -/
def all (fs : List (Form X D)) : Form X D :=
  fs.foldr .and .tt

variable {Ld : D → List σ → Prop} {θ : X → List σ}

theorem holds_ofBool (b : Bool) : (ofBool b : Form X D).Holds Ld θ ↔ b = true := by
  cases b
  · exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩

theorem holds_any (fs : List (Form X D)) : (any fs).Holds Ld θ ↔ ∃ f ∈ fs, f.Holds Ld θ := by
  induction fs with
  | nil => exact ⟨False.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons f fs ih =>
    show f.Holds Ld θ ∨ (any fs).Holds Ld θ ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨g, hg, h⟩)
      · exact ⟨f, List.mem_cons_self, h⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, h⟩
    · rintro ⟨g, hg, h⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl h
      · exact Or.inr ⟨g, hg, h⟩

theorem holds_all (fs : List (Form X D)) : (all fs).Holds Ld θ ↔ ∀ f ∈ fs, f.Holds Ld θ := by
  induction fs with
  | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | cons f fs ih =>
    show f.Holds Ld θ ∧ (all fs).Holds Ld θ ↔ _
    rw [ih, List.forall_mem_cons]

end Form

/-! ## Disjunctive normal form -/

/-- A conjunction of primitive constraints `x ∈ d`. -/
abbrev Conj (X D : Type) := List (X × D)

/-- `θ` satisfies the conjunction. -/
def Conj.Holds (Ld : D → List σ → Prop) (θ : X → List σ) (c : Conj X D) : Prop :=
  ∀ l ∈ c, Ld l.2 (θ l.1)

/-- The conjunctions of a disjunct of `A` with a disjunct of `B`. -/
def prodDNF {β : Type} (A B : List (List β)) : List (List β) :=
  A.flatMap fun a => B.map fun b => a ++ b

theorem exists_prodDNF {β : Type} {P : β → Prop} {A B : List (List β)} :
    (∃ c ∈ prodDNF A B, ∀ x ∈ c, P x) ↔
      (∃ a ∈ A, ∀ x ∈ a, P x) ∧ (∃ b ∈ B, ∀ x ∈ b, P x) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨⟨a, ha, fun x hx => h x (List.mem_append_left _ hx)⟩,
      ⟨b, hb, fun x hx => h x (List.mem_append_right _ hx)⟩⟩
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    refine ⟨a ++ b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem exists_append {β : Type} {Q : β → Prop} {A B : List β} :
    (∃ c ∈ A ++ B, Q c) ↔ (∃ c ∈ A, Q c) ∨ (∃ c ∈ B, Q c) := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append_left _ hc, h⟩
    · exact ⟨c, List.mem_append_right _ hc, h⟩

/-- The disjunctive normal form, as a list of conjunctions. -/
def Form.dnf : Form X D → List (Conj X D)
  | .tt => [[]]
  | .ff => []
  | .prim x d => [[(x, d)]]
  | .and f g => prodDNF (Form.dnf f) (Form.dnf g)
  | .or f g => Form.dnf f ++ Form.dnf g

theorem Form.holds_iff_dnf {Ld : D → List σ → Prop} {θ : X → List σ} (f : Form X D) :
    f.Holds Ld θ ↔ ∃ c ∈ f.dnf, Conj.Holds Ld θ c := by
  induction f with
  | tt =>
    exact ⟨fun _ => ⟨[], List.mem_singleton.mpr rfl, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ => trivial⟩
  | ff => exact ⟨False.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | prim x d =>
    constructor
    · intro h
      refine ⟨[(x, d)], List.mem_singleton.mpr rfl, fun l hl => ?_⟩
      rw [List.mem_singleton.mp hl]
      exact h
    · rintro ⟨c, hc, h⟩
      rw [List.mem_singleton.mp hc] at h
      exact h (x, d) (List.mem_singleton.mpr rfl)
  | and f g ihf ihg =>
    show f.Holds Ld θ ∧ g.Holds Ld θ ↔ ∃ c ∈ prodDNF f.dnf g.dnf, ∀ l ∈ c, Ld l.2 (θ l.1)
    rw [ihf, ihg, exists_prodDNF]
    exact Iff.rfl
  | or f g ihf ihg =>
    show f.Holds Ld θ ∨ g.Holds Ld θ ↔ ∃ c ∈ f.dnf ++ g.dnf, Conj.Holds Ld θ c
    rw [ihf, ihg, exists_append]

/-! ## Groups and Lemma [Satisfiability of primitive constraints] -/

section Groups
variable [DecidableEq X]

/-- `Rˣ`: the right sides of the constraints on `x`. -/
def Conj.group (c : Conj X D) (x : X) : List D :=
  c.filterMap fun l => if l.1 = x then some l.2 else none

theorem Conj.mem_group {c : Conj X D} {x : X} {d : D} : d ∈ Conj.group c x ↔ (x, d) ∈ c := by
  unfold Conj.group
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, d'⟩, hl, he⟩
    by_cases hy : y = x
    · subst hy
      simp at he
      subst he
      exact hl
    · simp [hy] at he
  · intro h
    exact ⟨(x, d), h, by simp⟩

/-- `θ` satisfies a conjunction iff each variable's word is in `⊓ Rˣ`. -/
theorem Conj.holds_iff_group {Ld : D → List σ → Prop} {θ : X → List σ} {c : Conj X D} :
    Conj.Holds Ld θ c ↔ ∀ x, ∀ d ∈ Conj.group c x, Ld d (θ x) := by
  constructor
  · intro h x d hd
    exact h (x, d) (Conj.mem_group.mp hd)
  · intro h l hl
    exact h l.1 l.2 (Conj.mem_group.mpr hl)

/-- Lemma [Satisfiability of primitive constraints]: a conjunction of
primitive constraints is satisfiable iff `⊓ Rˣ` is not empty for every
variable `x`. -/
theorem Conj.prim_conj (Ld : D → List σ → Prop) (c : Conj X D) :
    (∃ θ, Conj.Holds Ld θ c) ↔ ∀ x, ∃ w, ∀ d ∈ Conj.group c x, Ld d w := by
  constructor
  · rintro ⟨θ, h⟩ x
    exact ⟨θ x, Conj.holds_iff_group.mp h x⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x),
      Conj.holds_iff_group.mpr fun x => Classical.choose_spec (h x)⟩

end Groups

/-! ## `Reduce` and Lemma [Reduction] -/

/-- `Reduce(u, r)`. -/
def Ops.reduce (O : Ops σ R D) : Term σ X → R → Form X D
  | [], r => .ofBool (O.null r)
  | .ch a :: v, r => O.reduce v (O.der a r)
  | [.var x], r => .prim x (O.ofR r)
  | .var x :: t :: v, r =>
    .any ((O.split r).map fun p => .and (.prim x p.1) (O.reduce (t :: v) p.2))

/-- Lemma [Reduction]: `uθ ∈ r` iff `θ` satisfies `Reduce(u, r)`. -/
theorem Ops.reduce_correct {O : Ops σ R D} (hO : O.Correct) (θ : X → List σ) (u : Term σ X)
    (r : R) : O.Lr r (Term.eval θ u) ↔ (O.reduce u r).Holds O.Ld θ := by
  induction u generalizing r with
  | nil =>
    show O.Lr r [] ↔ (Form.ofBool (O.null r)).Holds O.Ld θ
    rw [Form.holds_ofBool, hO.null]
  | cons s u ih =>
    cases s with
    | ch a =>
      show O.Lr r (a :: Term.eval θ u) ↔ (O.reduce u (O.der a r)).Holds O.Ld θ
      rw [← ih, hO.der]
    | var x =>
      cases u with
      | nil =>
        show O.Lr r (θ x ++ []) ↔ O.Ld (O.ofR r) (θ x)
        rw [List.append_nil, hO.ofR]
      | cons t v =>
        show O.Lr r (θ x ++ Term.eval θ (t :: v)) ↔
          (Form.any ((O.split r).map fun p =>
            Form.and (.prim x p.1) (O.reduce (t :: v) p.2))).Holds O.Ld θ
        rw [Form.holds_any, hO.split]
        constructor
        · rintro ⟨p, hp, h1, h2⟩
          exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, h1, (ih p.2).mp h2⟩
        · rintro ⟨f, hf, h⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
          exact ⟨p, hp, h.1, (ih p.2).mpr h.2⟩

/-- `⋀ⱼ Reduce(uⱼ, rⱼ)`. -/
def Ops.reduceAll (O : Ops σ R D) (Φ : List (Term σ X × R)) : Form X D :=
  Form.all (Φ.map fun m => O.reduce m.1 m.2)

/-- `θ` solves `Φ = ⋀ⱼ uⱼ ∈ rⱼ`. -/
def Ops.Sat (O : Ops σ R D) (θ : X → List σ) (Φ : List (Term σ X × R)) : Prop :=
  ∀ m ∈ Φ, O.Lr m.2 (Term.eval θ m.1)

theorem Ops.reduceAll_correct {O : Ops σ R D} (hO : O.Correct) {θ : X → List σ}
    {Φ : List (Term σ X × R)} : (O.reduceAll Φ).Holds O.Ld θ ↔ O.Sat θ Φ := by
  unfold Ops.reduceAll Ops.Sat
  rw [Form.holds_all]
  constructor
  · intro h m hm
    exact (O.reduce_correct hO θ m.1 m.2).mpr (h _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  · intro h f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
    exact (O.reduce_correct hO θ m.1 m.2).mp (h m hm)

/-! ## `Decide` and Theorem [Decision procedure] -/

section Decide
variable [DecidableEq X]

/-- The test of `⊓ ds`. -/
def Ops.nonempty (O : Ops σ R D) (ds : List D) : Bool :=
  (O.witness ds).isSome

/-- The test of a disjunct: `⊓ Rˣ` is not empty for every variable `x` of
it. -/
def Ops.conjOK (O : Ops σ R D) (c : Conj X D) : Bool :=
  c.all fun l => O.nonempty (Conj.group c l.1)

/-- `Decide(Φ)`. -/
def Ops.decide (O : Ops σ R D) (Φ : List (Term σ X × R)) : Bool :=
  (O.reduceAll Φ).dnf.any O.conjOK

/-- The solution of a disjunct: each variable takes the word of `⊓ Rˣ`
that the test finds. -/
def Ops.sol (O : Ops σ R D) (c : Conj X D) (x : X) : List σ :=
  (O.witness (Conj.group c x)).getD []

/-- `Decide(Φ)` with the solution that it reads off. -/
def Ops.solve (O : Ops σ R D) (Φ : List (Term σ X × R)) : Option (X → List σ) :=
  ((O.reduceAll Φ).dnf.find? O.conjOK).map O.sol

variable {O : Ops σ R D}

theorem Ops.nonempty_iff (hw : WitnessExact O.Ld O.witness) {ds : List D} :
    O.nonempty ds = true ↔ ∃ w, ∀ d ∈ ds, O.Ld d w := by
  unfold Ops.nonempty
  cases h : O.witness ds with
  | some w => exact ⟨fun _ => ⟨w, hw.sound ds w h⟩, fun _ => rfl⟩
  | none => exact ⟨fun e => Bool.noConfusion e, fun e => absurd e (hw.complete ds h)⟩

theorem Ops.conjOK_sol (hw : WitnessExact O.Ld O.witness) {c : Conj X D}
    (h : O.conjOK c = true) : Conj.Holds O.Ld (O.sol c) c := by
  intro l hl
  have hne : (O.witness (Conj.group c l.1)).isSome = true := List.all_eq_true.mp h l hl
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hne
  show O.Ld l.2 ((O.witness (Conj.group c l.1)).getD [])
  rw [hw']
  exact hw.sound _ w hw' l.2 (Conj.mem_group.mpr hl)

theorem Ops.conjOK_of_holds (hw : WitnessExact O.Ld O.witness) {c : Conj X D}
    {θ : X → List σ} (h : Conj.Holds O.Ld θ c) : O.conjOK c = true :=
  List.all_eq_true.mpr fun l _ =>
    (Ops.nonempty_iff hw).mpr ⟨θ l.1, Conj.holds_iff_group.mp h l.1⟩

/-- The test of a disjunct is exact. -/
theorem Ops.conjOK_iff (hw : WitnessExact O.Ld O.witness) {c : Conj X D} :
    O.conjOK c = true ↔ ∃ θ, Conj.Holds O.Ld θ c :=
  ⟨fun h => ⟨O.sol c, Ops.conjOK_sol hw h⟩, fun ⟨_, h⟩ => Ops.conjOK_of_holds hw h⟩

/-- Theorem [Decision procedure]: `Decide(Φ)` answers sat iff `Φ` is
satisfiable. -/
theorem Ops.decide_correct (hO : O.Correct) {Φ : List (Term σ X × R)} :
    O.decide Φ = true ↔ ∃ θ, O.Sat θ Φ := by
  unfold Ops.decide
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hok⟩
    obtain ⟨θ, hθ⟩ := (Ops.conjOK_iff hO.witness).mp hok
    exact ⟨θ, (Ops.reduceAll_correct hO).mp ((Form.holds_iff_dnf _).mpr ⟨c, hc, hθ⟩)⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨c, hc, hh⟩ := (Form.holds_iff_dnf _).mp ((Ops.reduceAll_correct hO).mpr hθ)
    exact ⟨c, hc, Ops.conjOK_of_holds hO.witness hh⟩

/-- The read-off: for a disjunct of the normal form, any `θ` that gives each
variable a word of its `⊓ Rˣ` solves `Φ`. -/
theorem Ops.readOff (hO : O.Correct) {Φ : List (Term σ X × R)} {c : Conj X D}
    (hc : c ∈ (O.reduceAll Φ).dnf) {θ : X → List σ}
    (h : ∀ x, ∀ d ∈ Conj.group c x, O.Ld d (θ x)) : O.Sat θ Φ :=
  (Ops.reduceAll_correct hO).mp ((Form.holds_iff_dnf _).mpr ⟨c, hc, Conj.holds_iff_group.mpr h⟩)

theorem Ops.decide_iff_solve {Φ : List (Term σ X × R)} :
    O.decide Φ = true ↔ (O.solve Φ).isSome = true := by
  unfold Ops.decide Ops.solve
  rw [Option.isSome_map, List.find?_isSome, List.any_eq_true]

/-- The solution that `Decide` reads off solves `Φ`. -/
theorem Ops.solve_sound (hO : O.Correct) {Φ : List (Term σ X × R)} {θ : X → List σ}
    (h : O.solve Φ = some θ) : O.Sat θ Φ := by
  unfold Ops.solve at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Ops.reduceAll_correct hO).mp ((Form.holds_iff_dnf _).mpr
    ⟨c, List.mem_of_find?_eq_some hc, Ops.conjOK_sol hO.witness (List.find?_some hc)⟩)

end Decide

/-! ## Boolean combinations -/

/-- A Boolean combination of membership constraints `u ∈ r`. -/
inductive MForm (σ X R : Type) where
  | mem (u : Term σ X) (r : R)
  | not (f : MForm σ X R)
  | and (f g : MForm σ X R)
  | or (f g : MForm σ X R)

/-- `θ` satisfies the combination. -/
def MForm.Holds (Lr : R → List σ → Prop) (θ : X → List σ) : MForm σ X R → Prop
  | .mem u r => Lr r (Term.eval θ u)
  | .not f => ¬ MForm.Holds Lr θ f
  | .and f g => MForm.Holds Lr θ f ∧ MForm.Holds Lr θ g
  | .or f g => MForm.Holds Lr θ f ∨ MForm.Holds Lr θ g

/-- `p` with the polarity `b`. -/
def pol : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬ p

/-- The disjunctive normal form of `f` (`b = true`) or of `¬f`
(`b = false`), as conjunctions of memberships. A negated membership
`¬(u ∈ r)` becomes `u ∈ ~r`. -/
def MForm.dnf (compl : R → R) : MForm σ X R → Bool → List (List (Term σ X × R))
  | .mem u r, true => [[(u, r)]]
  | .mem u r, false => [[(u, compl r)]]
  | .not f, b => MForm.dnf compl f (!b)
  | .and f g, true => prodDNF (MForm.dnf compl f true) (MForm.dnf compl g true)
  | .and f g, false => MForm.dnf compl f false ++ MForm.dnf compl g false
  | .or f g, true => MForm.dnf compl f true ++ MForm.dnf compl g true
  | .or f g, false => prodDNF (MForm.dnf compl f false) (MForm.dnf compl g false)

theorem MForm.dnf_correct {Lr : R → List σ → Prop} {compl : R → R}
    (hc : ∀ r w, Lr (compl r) w ↔ ¬ Lr r w) (θ : X → List σ) (f : MForm σ X R) (b : Bool) :
    (∃ Φ ∈ MForm.dnf compl f b, ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔
      pol b (f.Holds Lr θ) := by
  induction f generalizing b with
  | mem u r =>
    have single : ∀ r', (∃ Φ ∈ [[(u, r')]], ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔
        Lr r' (Term.eval θ u) := by
      intro r'
      constructor
      · rintro ⟨Φ, hΦ, h⟩
        rw [List.mem_singleton.mp hΦ] at h
        exact h (u, r') (List.mem_singleton.mpr rfl)
      · intro h
        refine ⟨[(u, r')], List.mem_singleton.mpr rfl, fun m hm => ?_⟩
        rw [List.mem_singleton.mp hm]
        exact h
    cases b
    · exact (single (compl r)).trans (hc r _)
    · exact single r
  | not f ih =>
    show (∃ Φ ∈ MForm.dnf compl f (!b), ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔
      pol b (¬ f.Holds Lr θ)
    rw [ih]
    cases b
    · exact Classical.not_not.symm
    · exact Iff.rfl
  | and f g ihf ihg =>
    cases b
    · show (∃ Φ ∈ MForm.dnf compl f false ++ MForm.dnf compl g false,
          ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔ ¬ (f.Holds Lr θ ∧ g.Holds Lr θ)
      rw [exists_append, ihf, ihg, Classical.not_and_iff_not_or_not]
      exact Iff.rfl
    · show (∃ Φ ∈ prodDNF (MForm.dnf compl f true) (MForm.dnf compl g true),
          ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔ f.Holds Lr θ ∧ g.Holds Lr θ
      rw [exists_prodDNF, ihf, ihg]
      exact Iff.rfl
  | or f g ihf ihg =>
    cases b
    · show (∃ Φ ∈ prodDNF (MForm.dnf compl f false) (MForm.dnf compl g false),
          ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔ ¬ (f.Holds Lr θ ∨ g.Holds Lr θ)
      rw [exists_prodDNF, ihf, ihg, not_or]
      exact Iff.rfl
    · show (∃ Φ ∈ MForm.dnf compl f true ++ MForm.dnf compl g true,
          ∀ m ∈ Φ, Lr m.2 (Term.eval θ m.1)) ↔ f.Holds Lr θ ∨ g.Holds Lr θ
      rw [exists_append, ihf, ihg]
      exact Iff.rfl

section DecideB
variable [DecidableEq X]

/-- A Boolean combination: `Decide` on the disjuncts of its normal form. -/
def Ops.decideB (O : Ops σ R D) (f : MForm σ X R) : Bool :=
  (MForm.dnf O.compl f true).any O.decide

/-- Theorem [Decision procedure], for Boolean combinations. -/
theorem Ops.decideB_correct {O : Ops σ R D} (hO : O.Correct) (hc : O.ComplCorrect)
    {f : MForm σ X R} : O.decideB f = true ↔ ∃ θ, f.Holds O.Lr θ := by
  unfold Ops.decideB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨Φ, hΦ, hd⟩
    obtain ⟨θ, hθ⟩ := (Ops.decide_correct hO).mp hd
    exact ⟨θ, (MForm.dnf_correct hc θ f true).mp ⟨Φ, hΦ, hθ⟩⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨Φ, hΦ, hs⟩ := (MForm.dnf_correct hc θ f true).mpr hθ
    exact ⟨Φ, hΦ, (Ops.decide_correct hO).mpr ⟨θ, hs⟩⟩

end DecideB

end Z3SeqProofs.Resplit
