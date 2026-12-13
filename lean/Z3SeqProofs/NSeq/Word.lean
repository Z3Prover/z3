/-!
# Words

The word-equation facets (the comment on flattened sides in
`seq_eq_facet.h`) flatten each side of an equation into a vector of
*tokens* with `get_concat_units`:
- a *unit* `seq.unit(c)`, whose character term `c` is a literal or an opaque
  character term; a string literal becomes one unit per character (`ofLit`);
- any other leaf, a variable or an opaque term (`str.substr …`, a skolem),
  as one token of variable length (`eq_split::token_has_variable_length`).

The value of an opaque term is whatever the valuation assigns it; the
constraints that relate it to its arguments are separate facts. Powers
(`seq.power`) are not modelled yet.

`seq::subst_in` (`seq_eq_facet.cpp`) replaces every occurrence of a token
by a word. The eq facet substitutes variable tokens (the Nielsen splits)
and unit tokens (`seq-eq-char` in `word_eq_split::split`). Both are
`substW`:
- `evalW_substW`: under the equation that justifies it, a substitution does
  not change the value of any word (the unsat direction);
- `evalW_setStr_substW`, `evalW_setCh_substW`: the substituted word under
  `V` is the original word under `V` updated with `x ↦ ⟦r⟧` (the sat
  direction: a solution extends to the eliminated token).

The backward rules mirror the forward ones on reversed words
(`evalW_reverse`, `reverse_substW`).
-/
namespace Z3SeqProofs.NSeq

/-- A character term: a literal, or an opaque character-valued term
(a character variable, `seq.nth_i(s, i)`, a skolem). -/
inductive CharTerm (σ C : Type) where
  | lit (c : σ)
  | cvar (x : C)
  deriving DecidableEq, Repr

/-- A token: a unit `seq.unit(c)`, or a token of variable length. -/
inductive Tok (σ S C : Type) where
  | ch (c : CharTerm σ C)
  | var (x : S)
  deriving DecidableEq, Repr

/-- A flattened side of a word equation. -/
abbrev Word (σ S C : Type) := List (Tok σ S C)

/-- A valuation of the string, character and integer variables. -/
structure Asg (σ S C I : Type) where
  str : S → List σ
  ch : C → σ
  int : I → Int

variable {σ S C I : Type}

def CharTerm.eval (V : Asg σ S C I) : CharTerm σ C → σ
  | .lit c => c
  | .cvar x => V.ch x

def Tok.eval (V : Asg σ S C I) : Tok σ S C → List σ
  | .ch c => [c.eval V]
  | .var x => V.str x

def evalW (V : Asg σ S C I) : Word σ S C → List σ
  | [] => []
  | t :: w => t.eval V ++ evalW V w

/-- A string literal, exploded into units. -/
def ofLit (s : List σ) : Word σ S C :=
  s.map fun c => .ch (.lit c)

/-! ## Evaluation -/

theorem evalW_nil (V : Asg σ S C I) : evalW V ([] : Word σ S C) = [] := rfl

theorem evalW_cons (V : Asg σ S C I) (t : Tok σ S C) (w : Word σ S C) :
    evalW V (t :: w) = t.eval V ++ evalW V w := rfl

theorem evalW_singleton (V : Asg σ S C I) (t : Tok σ S C) : evalW V [t] = t.eval V := by
  rw [evalW_cons, evalW_nil, List.append_nil]

theorem evalW_append (V : Asg σ S C I) (u w : Word σ S C) :
    evalW V (u ++ w) = evalW V u ++ evalW V w := by
  induction u with
  | nil => rfl
  | cons t u ih => rw [List.cons_append, evalW_cons, evalW_cons, ih, List.append_assoc]

theorem evalW_ofLit (V : Asg σ S C I) (s : List σ) : evalW V (ofLit (S := S) (C := C) s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih => exact congrArg (c :: ·) ih

/-- A word's value depends only on the values of its tokens. -/
theorem evalW_congr {V V' : Asg σ S C I} {w : Word σ S C} (h : ∀ t ∈ w, t.eval V = t.eval V') :
    evalW V w = evalW V' w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [evalW_cons, evalW_cons, h t (List.mem_cons_self ..),
      ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-! ## Lengths -/

theorem Tok.length_eval_ch (V : Asg σ S C I) (c : CharTerm σ C) :
    ((Tok.ch (S := S) c).eval V).length = 1 := rfl

theorem length_evalW_cons (V : Asg σ S C I) (t : Tok σ S C) (w : Word σ S C) :
    (evalW V (t :: w)).length = (t.eval V).length + (evalW V w).length :=
  List.length_append

theorem length_le_of_mem (V : Asg σ S C I) {t : Tok σ S C} {w : Word σ S C} (h : t ∈ w) :
    (t.eval V).length ≤ (evalW V w).length := by
  induction w with
  | nil => exact absurd h List.not_mem_nil
  | cons t' w ih =>
    rw [length_evalW_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-! ## Equations between words -/

/-- Levi's lemma on the head tokens: one head value is a prefix of the other.
This is the case split behind the Nielsen rules. -/
theorem evalW_cons_eq_cons_iff (V : Asg σ S C I) (t₁ t₂ : Tok σ S C) (w₁ w₂ : Word σ S C) :
    evalW V (t₁ :: w₁) = evalW V (t₂ :: w₂) ↔
      (∃ z, t₂.eval V = t₁.eval V ++ z ∧ evalW V w₁ = z ++ evalW V w₂) ∨
        ∃ z, t₁.eval V = t₂.eval V ++ z ∧ evalW V w₂ = z ++ evalW V w₁ := by
  rw [evalW_cons, evalW_cons]
  exact List.append_eq_append_iff

/-- Two unit heads: the characters agree and the tails are equal. -/
theorem evalW_ch_cons_eq_iff (V : Asg σ S C I) (c d : CharTerm σ C) (w₁ w₂ : Word σ S C) :
    evalW V (.ch c :: w₁) = evalW V (.ch d :: w₂) ↔
      c.eval V = d.eval V ∧ evalW V w₁ = evalW V w₂ :=
  ⟨fun h => List.cons.inj h, fun ⟨h₁, h₂⟩ => by
    show c.eval V :: evalW V w₁ = d.eval V :: evalW V w₂
    rw [h₁, h₂]⟩

theorem evalW_append_left_iff (V : Asg σ S C I) (u w₁ w₂ : Word σ S C) :
    evalW V (u ++ w₁) = evalW V (u ++ w₂) ↔ evalW V w₁ = evalW V w₂ := by
  rw [evalW_append, evalW_append]
  exact ⟨List.append_cancel_left, congrArg (evalW V u ++ ·)⟩

theorem evalW_append_right_iff (V : Asg σ S C I) (u w₁ w₂ : Word σ S C) :
    evalW V (w₁ ++ u) = evalW V (w₂ ++ u) ↔ evalW V w₁ = evalW V w₂ := by
  rw [evalW_append, evalW_append]
  exact ⟨List.append_cancel_right, congrArg (· ++ evalW V u)⟩

/-! ## Reversal -/

/-- Reverse the value of every string variable. Characters are their own
reversal. -/
def Asg.rev (V : Asg σ S C I) : Asg σ S C I :=
  { V with str := fun x => (V.str x).reverse }

theorem Asg.rev_rev (V : Asg σ S C I) : V.rev.rev = V := by
  cases V with
  | mk s c i =>
    show Asg.mk (fun x => (s x).reverse.reverse) c i = Asg.mk s c i
    simp only [List.reverse_reverse]

theorem Tok.eval_rev (V : Asg σ S C I) (t : Tok σ S C) : t.eval V.rev = (t.eval V).reverse := by
  cases t with
  | ch c => cases c <;> rfl
  | var x => rfl

theorem evalW_reverse (V : Asg σ S C I) (w : Word σ S C) :
    evalW V.rev w.reverse = (evalW V w).reverse := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.reverse_cons, evalW_append, ih, evalW_singleton, Tok.eval_rev, evalW_cons,
      List.reverse_append]

/-- An equation holds iff its reversal holds under the reversed valuation. -/
theorem evalW_rev_eq_iff (V : Asg σ S C I) (u w : Word σ S C) :
    evalW V.rev u.reverse = evalW V.rev w.reverse ↔ evalW V u = evalW V w := by
  rw [evalW_reverse, evalW_reverse, List.reverse_inj]

/-! ## Updating a valuation -/

section SetStr
variable [DecidableEq S]

def Asg.setStr (V : Asg σ S C I) (x : S) (v : List σ) : Asg σ S C I :=
  { V with str := fun y => if y = x then v else V.str y }

theorem Tok.eval_setStr_of_ne (V : Asg σ S C I) {x : S} (v : List σ) {t : Tok σ S C}
    (h : t ≠ .var x) : t.eval (V.setStr x v) = t.eval V := by
  cases t with
  | ch c => cases c <;> rfl
  | var y =>
    show (if y = x then v else V.str y) = V.str y
    rw [ite_eq_right fun hy => h (congrArg Tok.var hy)]

theorem evalW_setStr_of_not_mem (V : Asg σ S C I) {x : S} (v : List σ) {w : Word σ S C}
    (h : Tok.var x ∉ w) : evalW (V.setStr x v) w = evalW V w :=
  evalW_congr fun _ ht => Tok.eval_setStr_of_ne V v fun hx => h (hx ▸ ht)

end SetStr

section SetCh
variable [DecidableEq C]

def Asg.setCh (V : Asg σ S C I) (x : C) (c : σ) : Asg σ S C I :=
  { V with ch := fun y => if y = x then c else V.ch y }

theorem CharTerm.eval_setCh_of_ne (V : Asg σ S C I) {x : C} (a : σ) {c : CharTerm σ C}
    (h : c ≠ .cvar x) : c.eval (V.setCh x a) = c.eval V := by
  cases c with
  | lit b => rfl
  | cvar y =>
    show (if y = x then a else V.ch y) = V.ch y
    rw [ite_eq_right fun hy => h (congrArg CharTerm.cvar hy)]

theorem Tok.eval_setCh_of_ne (V : Asg σ S C I) {x : C} (a : σ) {t : Tok σ S C}
    (h : t ≠ .ch (.cvar x)) : t.eval (V.setCh x a) = t.eval V := by
  cases t with
  | ch c =>
    show [c.eval (V.setCh x a)] = [c.eval V]
    rw [CharTerm.eval_setCh_of_ne V a fun hc => h (congrArg Tok.ch hc)]
  | var y => rfl

theorem evalW_setCh_of_not_mem (V : Asg σ S C I) {x : C} (a : σ) {w : Word σ S C}
    (h : Tok.ch (.cvar x) ∉ w) : evalW (V.setCh x a) w = evalW V w :=
  evalW_congr fun _ ht => Tok.eval_setCh_of_ne V a fun hx => h (hx ▸ ht)

end SetCh

/-! ## Substitution -/

section Subst
variable [DecidableEq σ] [DecidableEq S] [DecidableEq C]

/-- `subst_in`: replace every occurrence of the token `x` by the tokens of
`r`, in order. Tokens are compared by AST identity, which is structural
equality of hash-consed terms. -/
def substW (x : Tok σ S C) (r : Word σ S C) : Word σ S C → Word σ S C
  | [] => []
  | t :: w => (if t = x then r else [t]) ++ substW x r w

theorem substW_cons (x : Tok σ S C) (r : Word σ S C) (t : Tok σ S C) (w : Word σ S C) :
    substW x r (t :: w) = (if t = x then r else [t]) ++ substW x r w := rfl

theorem substW_append (x : Tok σ S C) (r u w : Word σ S C) :
    substW x r (u ++ w) = substW x r u ++ substW x r w := by
  induction u with
  | nil => rfl
  | cons t u ih => rw [List.cons_append, substW_cons, substW_cons, ih, List.append_assoc]

theorem substW_of_not_mem (x : Tok σ S C) (r : Word σ S C) {w : Word σ S C} (h : x ∉ w) :
    substW x r w = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [substW_cons, ite_eq_right fun ht => h (List.mem_cons.mpr (Or.inl ht.symm)),
      ih fun hx => h (List.mem_cons_of_mem _ hx)]
    rfl

/-- The eliminated token is gone, unless the replacement reintroduces it. -/
theorem not_mem_substW (x : Tok σ S C) {r : Word σ S C} (hx : x ∉ r) (w : Word σ S C) :
    x ∉ substW x r w := by
  induction w with
  | nil => exact List.not_mem_nil
  | cons t w ih =>
    rw [substW_cons, List.mem_append, not_or]
    refine ⟨?_, ih⟩
    split
    · exact hx
    · rename_i ht
      rw [List.mem_singleton]
      exact fun h => ht h.symm

/-- Under the equation `x = r`, a substitution does not change the value of
a word. -/
theorem evalW_substW {V : Asg σ S C I} {x : Tok σ S C} {r : Word σ S C}
    (h : evalW V r = x.eval V) (w : Word σ S C) : evalW V (substW x r w) = evalW V w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [substW_cons, evalW_append, ih, evalW_cons]
    split
    · rename_i ht
      rw [h, ht]
    · rw [evalW_singleton]

theorem reverse_substW (x : Tok σ S C) (r w : Word σ S C) :
    (substW x r w).reverse = substW x r.reverse w.reverse := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [substW_cons, List.reverse_append, ih, List.reverse_cons, substW_append, substW_cons]
    split
    · rw [substW, List.append_nil]
    · rw [substW, List.append_nil]
      rfl

/-- The substitution lemma: the substituted word, under `V`, has the value of
the original word under `V` updated with `x ↦ ⟦r⟧`. So a solution of the
substituted words extends to the eliminated variable. -/
theorem evalW_setStr_substW (V : Asg σ S C I) (x : S) (r w : Word σ S C) :
    evalW (V.setStr x (evalW V r)) w = evalW V (substW (.var x) r w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [evalW_cons, ih, substW_cons, evalW_append]
    split
    · rename_i ht
      subst ht
      show (if x = x then evalW V r else V.str x) ++ _ = _
      rw [ite_eq_left rfl]
    · rename_i ht
      rw [Tok.eval_setStr_of_ne V _ ht, evalW_singleton]

/-- The substitution lemma for `seq-eq-char`: a solution of the substituted
words extends to the eliminated character term. -/
theorem evalW_setCh_substW (V : Asg σ S C I) (x : C) (d : CharTerm σ C) (w : Word σ S C) :
    evalW (V.setCh x (d.eval V)) w = evalW V (substW (.ch (.cvar x)) [.ch d] w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [evalW_cons, ih, substW_cons, evalW_append]
    split
    · rename_i ht
      subst ht
      show [if x = x then d.eval V else V.ch x] ++ _ = [d.eval V] ++ _
      rw [ite_eq_left rfl]
    · rename_i ht
      rw [Tok.eval_setCh_of_ne V _ ht, evalW_singleton]

end Subst

/-! ## Examples -/

section Examples

private def V₀ : Asg Nat Nat Nat Nat where
  str x := if x = 0 then [1, 2] else []
  ch _ := 7
  int _ := 0

example : evalW V₀ [.var 0, .ch (.lit 3), .ch (.cvar 0), .var 1] = [1, 2, 3, 7] := rfl

example : evalW V₀ (ofLit [4, 5] ++ [.var 0]) = [4, 5, 1, 2] := rfl

/-- The Nielsen substitution `x₀ := 5 · x₁` splices at every occurrence. -/
example :
    substW (σ := Nat) (S := Nat) (C := Nat) (.var 0) [.ch (.lit 5), .var 1]
        [.var 0, .ch (.lit 3), .var 0] =
      [.ch (.lit 5), .var 1, .ch (.lit 3), .ch (.lit 5), .var 1] := rfl

/-- `seq-eq-char`: a unit token is replaced by another unit. -/
example :
    substW (σ := Nat) (S := Nat) (C := Nat) (.ch (.cvar 2)) [.ch (.lit 9)]
        [.ch (.cvar 2), .var 0, .ch (.cvar 3)] =
      [.ch (.lit 9), .var 0, .ch (.cvar 3)] := rfl

end Examples

end Z3SeqProofs.NSeq
