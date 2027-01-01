/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The data of the Z3 proof checker and its meaning: linear forms, literal keys (a canonical form
of literals over linear atoms and Boolean variables), and the shared term and formula graph of
a certificate. Variables are graph nodes: an integer variable is valued by `ρ : Nat → Int`, a
real one by `σ : Nat → Rat`, a Boolean one by `β : Nat → Bool`, all indexed by node id. An
application of an uninterpreted function is valued by `φ : Funs`, from the function symbol and
the values of the arguments. Arrays are read through two such functions, a `select` and a `store`:
that `φ` makes them satisfy the read-over-write axioms is a formula of the graph (`Node.arr`,
`ReadOverWrite`), which a certificate asserts like any other. A product of terms is a node
valued by the product of its factors' values (`Node.prod`).
-/

namespace Z3Checker

/-! ## Linear forms -/

/-- `Σ c * x_v + const`, with integer coefficients. The variable of a term node `n` is `2n` if
the term is integer-valued and `2n + 1` otherwise (`arith`), so a form over even variables only
is integer-valued. `coefs` is sorted by variable without zero coefficients when built by the
functions below, so that equal forms are equal data; nothing relies on it for soundness. -/
structure Lin where
  coefs : List (Nat × Int)
  const : Int
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Lin

def evalC (ν : Nat → Rat) : List (Nat × Int) → Rat
  | [] => 0
  | (v, c) :: t => (c : Rat) * ν v + evalC ν t

def eval (ν : Nat → Rat) (l : Lin) : Rat := evalC ν l.coefs + (l.const : Rat)

/-- Sum of two coefficient lists sorted by variable. -/
def mergeC : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], b => b
  | a :: as, [] => a :: as
  | (v, c) :: as, (w, d) :: bs =>
    if v < w then (v, c) :: mergeC as ((w, d) :: bs)
    else if w < v then (w, d) :: mergeC ((v, c) :: as) bs
    else if c + d = 0 then mergeC as bs else (v, c + d) :: mergeC as bs
  termination_by a b => a.length + b.length

def scaleC (k : Int) (l : List (Nat × Int)) : List (Nat × Int) :=
  if k = 0 then [] else l.map (fun p => (p.1, k * p.2))

def add (a b : Lin) : Lin := ⟨mergeC a.coefs b.coefs, a.const + b.const⟩
def smul (k : Int) (a : Lin) : Lin := ⟨scaleC k a.coefs, k * a.const⟩
def neg (a : Lin) : Lin := smul (-1) a
def addConst (a : Lin) (k : Int) : Lin := ⟨a.coefs, a.const + k⟩
def var (v : Nat) : Lin := ⟨[(v, 1)], 0⟩
def num (k : Int) : Lin := ⟨[], k⟩
def sub (a b : Lin) : Lin := add a (neg b)

/-- Integer-valued: every variable is even (an integer one). -/
def isInt (l : Lin) : Bool := l.coefs.all (fun p => p.1 % 2 == 0)

/-- The gcd of the coefficients and the constant. -/
def content (l : Lin) : Nat := l.coefs.foldl (fun g p => Nat.gcd g p.2.natAbs) l.const.natAbs

/-- The form divided by its content: the same sign, smaller numbers, one form per ray. The
quotient is checked (multiplied back), so that its correctness needs no proof about `content`. -/
def reduce (l : Lin) : Lin :=
  let g := l.content
  if g ≤ 1 then l else
    let r : Lin := ⟨l.coefs.map (fun p => (p.1, p.2 / (g : Int))), l.const / (g : Int)⟩
    if r.smul g == l then r else l

/-- For an integer-valued form whose coefficients have a common divisor: their gcd `g ≥ 2` and
the coefficients divided by it. The quotient is checked (multiplied back), so that nothing has
to be proved about the gcd. -/
def intContent (l : Lin) : Option (Int × List (Nat × Int)) :=
  let g : Int := (l.coefs.foldl (fun g p => Nat.gcd g p.2.natAbs) 0 : Nat)
  if g ≤ 1 || !l.isInt then none else
    let q := l.coefs.map (fun p => (p.1, p.2 / g))
    if scaleC g q == l.coefs then some (g, q) else none

/-- An integer-valued form `g * s + c` as `s + ⌈c / g⌉`: over the integers the two are `≤ 0`
together (`3x - 3y - 2 ≤ 0` is `x - y ≤ 0`). Any other form is kept. The rounded constant is
checked against `c`, so that nothing has to be proved about the division. -/
def tighten (l : Lin) : Lin :=
  match l.intContent with
  | none => l
  | some (g, q) =>
    let c := -(-l.const / g)
    if g * (c - 1) < l.const && l.const ≤ g * c then ⟨q, c⟩ else l

/-- An integer-valued form that is zero at no integer point: the gcd of its coefficients does
not divide its constant (`2x + 6y - 5`). -/
def noIntRoot (l : Lin) : Bool :=
  match l.intContent with
  | none => false
  | some (g, _) => l.const % g != 0

end Lin

/-- A rational linear term: `lin / den`, with `den` positive when built by the functions below. -/
structure Frac where
  lin : Lin
  den : Nat
  deriving Inhabited

namespace Frac

def eval (ν : Nat → Rat) (f : Frac) : Rat := f.lin.eval ν / (f.den : Rat)

def var (v : Nat) : Frac := ⟨Lin.var v, 1⟩
def num (k : Rat) : Frac := ⟨Lin.num k.num, k.den⟩
def neg (a : Frac) : Frac := ⟨a.lin.neg, a.den⟩
def add (a b : Frac) : Frac :=
  if a.den = b.den then ⟨a.lin.add b.lin, a.den⟩
  else ⟨(a.lin.smul b.den).add (b.lin.smul a.den), a.den * b.den⟩
def sub (a b : Frac) : Frac := add a (neg b)
def smul (k : Rat) (a : Frac) : Frac := ⟨a.lin.smul k.num, a.den * k.den⟩

/-- A form with the sign of `a - b`: the denominators cleared. -/
def diff (a b : Frac) : Lin := (a.lin.smul b.den).sub (b.lin.smul a.den)

/-- Integer-valued: denominator 1 and integer variables only. -/
def isInt (f : Frac) : Bool := f.den == 1 && f.lin.isInt

end Frac

/-! ## Literal keys -/

/-- A node of the key table: the canonical form of a literal. `le t` is `t ≤ 0`, `lt t` is
`t < 0` (only for a `t` that is not integer-valued: integer ones are tightened to `le`), `eq t p`
is `t = 0` (p) or `t ≠ 0`, `b v p` a Boolean variable or its negation, `atom n p` a graph node
kept as it is (a formula the canonical form does not cover, true when the node's value is `p`),
`and`/`or` conjunctions and disjunctions of the keys with the given ids. Keys are hash-consed:
equal keys have equal ids, and shared subformulas are stored once. -/
inductive KNode where
  | le (t : Lin)
  | lt (t : Lin)
  | eq (t : Lin) (pos : Bool)
  | b (v : Nat) (pos : Bool)
  | atom (n : Nat) (pos : Bool)
  | const (val : Bool)
  | and (ks : Array Nat)
  | or (ks : Array Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The value of a key node, its linear variables valued by `ν`, its members by `sub`. -/
def KNode.evalWith (ν : Nat → Rat) (β : Nat → Bool) (nodeVal : Nat → Bool) (sub : Nat → Bool) :
    KNode → Bool
  | .le t => decide (t.eval ν ≤ 0)
  | .lt t => decide (t.eval ν < 0)
  | .eq t p => decide (t.eval ν = 0) == p
  | .b v p => β v == p
  | .atom n p => nodeVal n == p
  | .const v => v
  | .and ks => ks.all sub
  | .or ks => ks.any sub

/-- The value of key `i` of the table `ks`. A member that is not below its key reads as false,
so every table has a meaning. -/
def keyEval (ks : Array KNode) (ν : Nat → Rat) (β : Nat → Bool) (nodeVal : Nat → Bool)
    (i : Nat) : Bool :=
  match ks[i]? with
  | none => false
  | some k => k.evalWith ν β nodeVal (fun c => if c < i then keyEval ks ν β nodeVal c else false)
  termination_by i
  decreasing_by assumption

/-! ## The graph -/

/-- An interpretation of the uninterpreted function symbols: the value of symbol `f` at the
values of its arguments (a number and a truth value each, as `value` gives them). -/
abbrev Funs := Nat → List (Rat × Bool) → Rat

/-- The functions `sel` and `sto` of `φ` are the `select` and the `store` of arrays, that is, the
two read-over-write axioms hold of them: for an array `a`, indices `is` and a value `v` (values
as `value` gives them), the array `s = store a is v`, which is the integer `φ sto (a :: (is ++
[v]))` rounded down (an array is an element of a sort of its own, integer-valued like every such
element), has `select s is = v`, and `select s js = select a js` at every other index list
`js`. It holds of the arrays of a model: take for the arrays a countable set of functions from
index lists to numbers that is closed under writing one cell, number them, and let `φ sto`
write a cell of the array with the given number (of a fixed array when no array has it) and
`φ sel` read one. -/
def ReadOverWrite (φ : Funs) (sel sto : Nat) : Prop :=
  ∀ (a : Rat × Bool) (is : List (Rat × Bool)) (v : Rat × Bool),
    φ sel ((((φ sto (a :: (is ++ [v]))).floor : Rat), false) :: is) = v.1 ∧
    ∀ js, js ≠ is →
      φ sel ((((φ sto (a :: (is ++ [v]))).floor : Rat), false) :: js) = φ sel (a :: js)

/-- A node of the certificate's graph. Children are node ids smaller than the node's own.
`app f isInt xs` is the application of function symbol `f` to the nodes `xs`, integer-valued
when `isInt`. `pred f xs` is a Boolean application, true when the function returns 1.
`idiv a k` and `imod a k d` are the integer quotient and remainder of node `a` by
the integer `k` (SMT-LIB's `div` and `mod` by a numeral); `d` is a hint for the checker, the
node of the quotient, and has no part in the value. `arr sel sto` is the formula that the
function symbols `sel` and `sto` are the `select` and the `store` of arrays (`ReadOverWrite`);
it has no children. `prod xs` is the product of the term nodes `xs`. -/
inductive Node where
  | iv | rv | bv
  | app (f : Nat) (isInt : Bool) (xs : Array Nat)
  | pred (f : Nat) (xs : Array Nat)
  | prod (xs : Array Nat)
  | arr (sel sto : Nat)
  | idiv (a : Nat) (k : Int) | imod (a : Nat) (k : Int) (d : Nat)
  | num (k : Rat)
  | add (xs : Array Nat) | sub (xs : Array Nat) | neg (a : Nat) | mul (k : Rat) (a : Nat)
  | tt | ff
  | not (a : Nat) | and (xs : Array Nat) | or (xs : Array Nat)
  | imp (a b : Nat) | iff (a b : Nat) | xor (a b : Nat) | ite (c a b : Nat)
  | le (a b : Nat) | lt (a b : Nat) | ge (a b : Nat) | gt (a b : Nat) | eq (a b : Nat)
  | distinct (xs : Array Nat)
  deriving Repr, Inhabited

/-- The value of a node: a number and a truth value (the one of its sort is meaningful).
A child that is not below its parent reads as `(0, false)`, so ill-formed graphs still have
a value. An application takes its value from `φ` at its function symbol and the values of its
arguments, and from nothing else, so two applications of one symbol to equal arguments are
equal; an integer-valued one is rounded down, so that every `φ` gives it an integer (as `ρ`
does for a variable), and every integer-valued function is some `φ`. A quotient and a remainder
are those of Euclidean division (`Int.ediv`, `Int.emod`: `x = k * (x / k) + x % k` and
`0 ≤ x % k < |k|` for `k ≠ 0`, as SMT-LIB defines `div` and `mod`), of the argument's value
rounded down. For `k = 0` SMT-LIB leaves them open and Lean has `x / 0 = 0`: the checker uses
nothing about such a node (`nodeInfo`), and the parser refuses it. The formula `arr sel sto` is
true when `φ` makes `sel` and `sto` satisfy read-over-write. That is a property of all values of
two functions, which no program decides, so `value` is not computable (the checker computes no
value: `value` is what its soundness theorem is about). -/
noncomputable def value (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n : Nat) : Rat × Bool :=
  let child := fun (a : Nat) => if a < n then value g ρ σ β φ a else (0, false)
  let nums := fun (xs : Array Nat) => xs.toList.map (fun a => (child a).1)
  let bools := fun (xs : Array Nat) => xs.toList.map (fun a => (child a).2)
  match g[n]? with
  | none => (0, false)
  | some .iv => ((ρ n : Rat), false)
  | some .rv => (σ n, false)
  | some .bv => (0, β n)
  | some (.app f isInt xs) =>
    let v := φ f (xs.toList.map child)
    (if isInt then (v.floor : Rat) else v, false)
  | some (.pred f xs) => (0, decide (φ f (xs.toList.map child) = 1))
  | some (.arr sel sto) => (0, @decide (ReadOverWrite φ sel sto) (Classical.propDecidable _))
  | some (.idiv a k) => ((Int.ediv (child a).1.floor k : Rat), false)
  | some (.imod a k _) => ((Int.emod (child a).1.floor k : Rat), false)
  | some (.num k) => (k, false)
  | some (.add xs) => ((nums xs).foldr (· + ·) 0, false)
  | some (.sub xs) => match nums xs with
    | [] => (0, false)
    | x :: rest => (rest.foldl (· - ·) x, false)
  | some (.neg a) => (-(child a).1, false)
  | some (.mul k a) => (k * (child a).1, false)
  | some (.prod xs) => ((nums xs).foldr (· * ·) 1, false)
  | some .tt => (0, true)
  | some .ff => (0, false)
  | some (.not a) => (0, !(child a).2)
  | some (.and xs) => (0, (bools xs).all id)
  | some (.or xs) => (0, (bools xs).any id)
  | some (.imp a b) => (0, !(child a).2 || (child b).2)
  | some (.iff a b) => (0, (child a).2 == (child b).2)
  | some (.xor a b) => (0, (child a).2 != (child b).2)
  | some (.ite c a b) => if (child c).2 then child a else child b
  | some (.le a b) => (0, decide ((child a).1 ≤ (child b).1))
  | some (.lt a b) => (0, decide ((child a).1 < (child b).1))
  | some (.ge a b) => (0, decide ((child a).1 ≥ (child b).1))
  | some (.gt a b) => (0, decide ((child a).1 > (child b).1))
  | some (.eq a b) => (0, decide ((child a).1 = (child b).1))
  | some (.distinct xs) =>
    let vs := nums xs
    (0, (vs.zipIdx.all fun (x, i) => (vs.drop (i + 1)).all fun y => x != y))
  termination_by n
  decreasing_by all_goals assumption

/-- The truth value of a formula node. -/
noncomputable def holds (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (n : Nat) : Bool :=
  (value g ρ σ β φ n).2

/-- The values of the variables of linear forms: variable `v` is term node `v / 2`, its value
rounded down when `v` is even (so even variables are integers; for an integer-valued term the
rounding changes nothing). -/
noncomputable def arith (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (v : Nat) : Rat :=
  let x := (value g ρ σ β φ (v / 2)).1
  if v % 2 = 0 then (x.floor : Rat) else x

/-- A literal: a nonzero integer, node `|l| - 1`, positive or negative. -/
noncomputable def litHolds (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (l : Int) : Bool :=
  holds g ρ σ β φ (l.natAbs - 1) == decide (l > 0)

noncomputable def clauseHolds (g : Array Node) (ρ : Nat → Int) (σ : Nat → Rat) (β : Nat → Bool) (φ : Funs) (c : Array Int) :
    Bool :=
  c.any (litHolds g ρ σ β φ)

end Z3Checker
