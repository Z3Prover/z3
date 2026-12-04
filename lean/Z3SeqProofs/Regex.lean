import Z3SeqProofs.EBA

/-
Closed regex syntax over an abstract EBA, with reference (non-executable)
language semantics `L`.

No quantifier/existential constructor: matches the "n = 0" instance of
EREQ's `RE`/`RE_norm` and Z3's `OP_RE_*` core directly (UNION/INTERSECT/
CONCAT/STAR/COMPLEMENT/XOR/EMPTY_SET/epsilon, and character classes as
`pred`). `xor` is a
genuine primitive here, not a derived notion: Z3's `seq_decl_plugin`
has its own `OP_RE_XOR` node (`re.xor`), with its own direct symbolic
derivative and nullability laws in `seq_derive.cpp` (`δ(r xor s) =
δ(r) xor δ(s)`, `null(r xor s) = null(r) xor null(s)`) rather than
being pre-rewritten into a union/inter/compl encoding. `OP_RE_DIFF`
(`re.diff`), by contrast, has no such independent treatment (its
derivative immediately collapses to `inter`/`compl` of the operands'
own derivatives) and is deliberately left out as a genuinely derived
operator.

`loop r lo hi` is Z3's parameterized `OP_RE_LOOP` node: `(_ re.loop lo hi) r`
is `loop r lo (some hi)` and `(_ re.loop lo) r`, i.e. `r{lo,}`, is
`loop r lo none`. `(_ re.^ k) r` is not a separate `RE` node:
`mk_re_power` rewrites it to `(_ re.loop k k) r`. The legacy form that carries the
bounds as integer arguments is rewritten to the parameterized one by both
`mk_re_loop` and the derivative, so `RE` omits it. As in Z3, the bounds are
not normalized: `r{lo,hi}` with `hi < lo` denotes the empty language.

`pred p` is a character class: the one-character words whose character
satisfies `p`. Z3 has no single node for a class. It spells one as
`re.range` with constant bounds, `re.allchar`, `str.to_re` of a
one-character string, `re.of_pred`, or a union, intersection or
difference of these. `ClassSpelling.lean` relates these spellings to
`pred`.
-/
namespace Z3SeqProofs

inductive RE (α : Type) where
  | eps    : RE α
  | bot    : RE α
  | pred   : α → RE α
  | union  : RE α → RE α → RE α
  | inter  : RE α → RE α → RE α
  | concat : RE α → RE α → RE α
  | star   : RE α → RE α
  | compl  : RE α → RE α
  | xor    : RE α → RE α → RE α
  | loop   : RE α → Nat → Option Nat → RE α
  deriving DecidableEq

variable {α σ : Type} [EBA α σ]

-- Kleene-star closure of a word predicate, as a relation (avoids
-- existentials over `List (List σ)` and is the standard induction-friendly
-- formulation).
inductive starL (P : List σ → Prop) : List σ → Prop
  | nil  : starL P []
  | step : ∀ {w1 w2}, w1 ≠ [] → P w1 → starL P w2 → starL P (w1 ++ w2)

/-- The power `Pᵏ` of a word predicate: `k` consecutive pieces, each in
`P`. Unlike in `starL`, a piece may be empty. -/
def powL (P : List σ → Prop) : Nat → List σ → Prop
  | 0,     w => w = []
  | k + 1, w => ∃ w1 w2, w = w1 ++ w2 ∧ P w1 ∧ powL P k w2

/-- The repetition `P{lo,hi}`: the union of the powers `Pᵏ` with
`lo ≤ k ≤ hi`, where `hi = none` is unbounded. It is empty when `hi < lo`. -/
def loopL (P : List σ → Prop) (lo : Nat) (hi : Option Nat) (w : List σ) : Prop :=
  ∃ k, lo ≤ k ∧ (∀ n, hi = some n → k ≤ n) ∧ powL P k w

-- Reference language semantics (independent of null/derivative; the
-- ground truth `derivative_correct` in `Derivatives.lean` is checked
-- against).
def L : RE α → List σ → Prop
  | .eps,        w => w = []
  | .bot,        _ => False
  | .pred p,     w => ∃ c, w = [c] ∧ EBA.models p c = true
  | .union r s,  w => L r w ∨ L s w
  | .inter r s,  w => L r w ∧ L s w
  | .concat r s, w => ∃ w1 w2, w = w1 ++ w2 ∧ L r w1 ∧ L s w2
  | .star r,     w => starL (L r) w
  | .compl r,    w => ¬ L r w
  | .xor r s,    w => L r w ↔ ¬ L s w
  | .loop r lo hi, w => loopL (L r) lo hi w

end Z3SeqProofs
